/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Proofs.CharRingBasic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Irreducible Character Completeness, Artin's Theorem, Brauer's `p`-Local Theorem, Lemmas 2.1–2.2

This module proves:
- Schur orthogonality and Fourier completeness of irreducible characters (`charInner_isIrredChar`,
  `isIrredChar_linearIndependent`, `classFunction_fourier_expansion`),
- Artin's induction theorem (`artin_induction`: `|G| • 1_G ∈ I(G)`) via Möbius inversion,
- **Lemma 2.1** (`lem_2_1_basics_proved`), including prime localization (part 3),
- **Lemma 2.2(2)** (`hasLocalConditionF_of_hasLocalPropertyR`) via `w = Ind_P^G(1_P)`,
  `Q`-orbits on `(G/C)^g`, and integrality of `ℤ` in `ℚ`,
- Brauer's `p`-local induction theorem (`brauer_p_local_induction`),
- **Lemma 2.2** (`lem_2_2_brauer_proved`), all three parts.
-/

@[expose] public section

noncomputable section

open scoped Classical BigOperators

namespace Rukolaine.Proofs

/-! ## Section 1: Elementary Integrality, Group, and Möbius Helpers -/

section ElementaryHelpers

private lemma pow_natCard_eq_one {H : Type*} [Group H] [Finite H] (x : H) :
    x ^ Nat.card H = 1 := by
  let _ : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_one

private lemma orderOf_conj_eq {G : Type*} [Group G] (x g : G) :
    orderOf (g⁻¹ * x * g) = orderOf x := by
  have h := MulEquiv.orderOf_eq (MulAut.conj g⁻¹) x
  simpa [MulAut.conj_apply, mul_assoc] using h

private lemma natCard_top_subgroup (G : Type*) [Group G] :
    Nat.card (⊤ : Subgroup G) = Nat.card G :=
  Nat.card_congr Subgroup.topEquiv.toEquiv

private lemma quotientGroup_out_eq {G : Type*} [Group G] (H : Subgroup G) (q : G ⧸ H) :
    (QuotientGroup.mk (Quotient.out q) : G ⧸ H) = q :=
  Quotient.out_eq q

/-- A rational number whose image in `ℂ` is integral over `ℤ` is an integer. -/
lemma exists_int_of_isIntegral_rat_complex {q : ℚ} (hq : IsIntegral ℤ (q : ℂ)) :
    ∃ k : ℤ, (q : ℂ) = (k : ℂ) := by
  rcases hq with ⟨P, hPmonic, hProot⟩
  have hP_eval : Polynomial.aeval q P = 0 := by
    have hinj : Function.Injective (Rat.castHom ℂ) := RingHom.injective (Rat.castHom ℂ)
    apply hinj
    have hmap : Rat.castHom ℂ (Polynomial.aeval q P) = Polynomial.aeval (q : ℂ) P := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
    rw [hmap, Polynomial.aeval_def, hProot, map_zero]
  obtain ⟨k, hk⟩ := isInteger_of_is_root_of_monic hPmonic hP_eval
  refine ⟨k, ?_⟩
  have hcast : ((k : ℚ) : ℂ) = (q : ℂ) := congr_arg (Rat.cast : ℚ → ℂ) hk
  simpa using hcast.symm

/-- If `n : ℤ` satisfies `(n : ℂ) = (p : ℂ) * γ` with `γ` integral over `ℤ`, then `(p : ℤ) ∣ n`. -/
lemma int_dvd_of_mul_isIntegral {p : ℕ} (hp : p.Prime) {n : ℤ} {γ : ℂ}
    (hγ : IsIntegral ℤ γ) (heq : (n : ℂ) = (p : ℂ) * γ) :
    (p : ℤ) ∣ n := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let q : ℚ := (n : ℚ) / (p : ℚ)
  have hq : (q : ℂ) = γ := by
    simp only [q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    exact (div_eq_iff hp0).mpr (by rw [mul_comm]; exact heq)
  rw [← hq] at hγ
  obtain ⟨k, hk⟩ := exists_int_of_isIntegral_rat_complex hγ
  refine ⟨k, ?_⟩
  have hC : (n : ℂ) = ((p * k : ℤ) : ℂ) := by
    rw [heq, ← hq, hk]
    push_cast
    ring
  exact Int.cast_injective hC

/-- Sum of the Möbius function over all divisors of `n : ℕ`. -/
private lemma sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then 1 else 0 := by
  have h := congr_fun (congr_arg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at h
  have hsum : ∑ x ∈ n.divisorsAntidiagonal,
      (if x.2 = 0 then (0 : ℤ) else ArithmeticFunction.moebius x.1) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Nat.sum_divisorsAntidiagonal
        (f := fun x y => if y = 0 then (0 : ℤ) else ArithmeticFunction.moebius x)]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdivne : n / d ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)) hdpos).ne'
      simp [hdivne]
  have h' : (∑ x ∈ n.divisorsAntidiagonal,
      if x.2 = 0 then (0 : ℤ) else ArithmeticFunction.moebius x.1) = if n = 1 then 1 else 0 := by
    simpa [mul_ite] using h
  exact hsum.symm.trans h'

/-- `zsmul` in `α → ℂ` matches scalar multiplication by `(k : ℂ)`. -/
lemma zsmul_eq_intCast_smul {α : Type*} (k : ℤ) (f : α → ℂ) :
    k • f = (k : ℂ) • f := by
  ext x; simp

/-- Integer scalar multiples stay in any `AddSubgroup (α → ℂ)`. -/
lemma intCast_smul_mem {α : Type*} {S : AddSubgroup (α → ℂ)} {f : α → ℂ}
    (hf : f ∈ S) (k : ℤ) : (k : ℂ) • f ∈ S := by
  rw [← zsmul_eq_intCast_smul]
  exact zsmul_mem hf k

lemma natCast_smul_mem {α : Type*} {S : AddSubgroup (α → ℂ)} {f : α → ℂ}
    (hf : f ∈ S) (n : ℕ) : (n : ℂ) • f ∈ S := by
  have : (n : ℂ) • f = ((n : ℤ) : ℂ) • f := by simp
  rw [this]
  exact intCast_smul_mem hf n

end ElementaryHelpers

/-! ## Section 2: Irreducible Character Orthogonality and Fourier Completeness -/

section IrredOrthogonalityAndFourier

lemma charInner_zero_left {G : Type*} [Group G] [Finite G] (ψ : G → ℂ) :
    charInner (0 : G → ℂ) ψ = 0 := by
  simp [charInner]

lemma charInner_add_left {G : Type*} [Group G] [Finite G] (χ₁ χ₂ ψ : G → ℂ) :
    charInner (χ₁ + χ₂) ψ = charInner χ₁ ψ + charInner χ₂ ψ := by
  unfold charInner
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

lemma charInner_sub_left {G : Type*} [Group G] [Finite G] (χ₁ χ₂ ψ : G → ℂ) :
    charInner (χ₁ - χ₂) ψ = charInner χ₁ ψ - charInner χ₂ ψ := by
  unfold charInner
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

lemma charInner_neg_left {G : Type*} [Group G] [Finite G] (χ ψ : G → ℂ) :
    charInner (-χ) ψ = -charInner χ ψ := by
  unfold charInner
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]

lemma charInner_smul_left {G : Type*} [Group G] [Finite G] (c : ℂ) (χ ψ : G → ℂ) :
    charInner (c • χ) ψ = c * charInner χ ψ := by
  unfold charInner
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

lemma charInner_sum_left {G ι : Type*} [Group G] [Finite G] (s : Finset ι)
    (f : ι → G → ℂ) (ψ : G → ℂ) :
    charInner (∑ i ∈ s, f i) ψ = ∑ i ∈ s, charInner (f i) ψ := by
  induction s using Finset.induction_on with
  | empty => simp [charInner_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, charInner_add_left, ih, Finset.sum_insert ha]

/-- **Schur orthogonality**: distinct irreducible characters are orthonormal under `charInner`. -/
theorem charInner_isIrredChar {G : Type*} [Group G] [Finite G] {χ₁ χ₂ : G → ℂ}
    (h₁ : IsIrredChar G χ₁) (h₂ : IsIrredChar G χ₂) :
    charInner χ₁ χ₂ = if χ₁ = χ₂ then 1 else 0 := by
  rcases h₁ with ⟨n₁, ρ₁, hIrr₁, rfl⟩
  rcases h₂ with ⟨n₂, ρ₂, hIrr₂, rfl⟩
  let _ : Fintype G := Fintype.ofFinite G
  have : Representation.IsIrreducible ρ₁ := hIrr₁
  have : Representation.IsIrreducible ρ₂ := hIrr₂
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have horth := Representation.char_orthonormal ρ₁ ρ₂
  change (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ₁.character g * ρ₂.character g⁻¹ = _
  rw [horth]
  by_cases hEq : ρ₁.character = ρ₂.character
  · simp only [hEq, ↓reduceIte]
    by_cases hNe : Nonempty (Representation.Equiv ρ₂ ρ₁)
    · simp [hNe]
    · exfalso
      have hself := Representation.char_orthonormal ρ₁ ρ₁
      have h1 : (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ₁.character g * ρ₁.character g⁻¹ = 1 := by
        simpa [Nonempty.intro (Representation.Equiv.refl ρ₁)] using hself
      have h0 : (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ₁.character g * ρ₁.character g⁻¹ = 0 := by
        simpa [hEq, hNe] using horth
      exact one_ne_zero (h1.symm.trans h0)
  · simp only [hEq, ↓reduceIte]
    have hNot : ¬ Nonempty (Representation.Equiv ρ₂ ρ₁) := by
      rintro ⟨φ⟩
      exact hEq (Representation.char_iso φ).symm
    simp [hNot]

/-- The set of irreducible characters of a finite group is `ℂ`-linearly independent. -/
theorem isIrredChar_linearIndependent (G : Type*) [Group G] [Finite G] :
    LinearIndependent ℂ (fun χ : {χ : G → ℂ // IsIrredChar G χ} => χ.1) := by
  rw [linearIndependent_iff']
  intro s c hsum i hi
  have hinner := congr_arg (fun f => charInner f i.1) hsum
  rw [charInner_zero_left, charInner_sum_left] at hinner
  have hterm : ∀ j ∈ s, charInner (c j • j.1) i.1 = if j = i then c i else 0 := by
    intro j _
    rw [charInner_smul_left, charInner_isIrredChar j.2 i.2]
    by_cases hji : j = i
    · subst hji; simp
    · have hval : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
      simp [hji, hval]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i] at hinner
  simpa [hi] using hinner

/-- The set of irreducible characters of a finite group is finite. -/
instance isIrredChar_finite (G : Type*) [Group G] [Finite G] :
    Finite {χ : G → ℂ // IsIrredChar G χ} :=
  let _ : Fintype G := Fintype.ofFinite G
  (isIrredChar_linearIndependent G).finite

/-- For a class function `f : G → ℂ` orthogonal to every irreducible character, the operator
`T_f(ρ) = ∑ g : G, f g⁻¹ • ρ g` vanishes on every finite-dimensional representation `ρ`. -/
private lemma sum_classFun_smul_rep_eq_zero {G : Type*} [Group G] [Finite G]
    {f : G → ℂ} (hf_conj : ∀ g x : G, f (x * g * x⁻¹) = f g)
    (hf_orth : ∀ χ : G → ℂ, IsIrredChar G χ → charInner f χ = 0) :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Module.finrank ℂ V = n →
      (letI : Fintype G := Fintype.ofFinite G; ∑ g : G, f g⁻¹ • ρ g) = 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ ρ hdim
    by_cases h0 : n = 0
    · subst h0
      have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      ext v; exact Subsingleton.elim _ _
    · have hpos : 0 < Module.finrank ℂ V := by omega
      have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
      by_cases hIrr : Representation.IsIrreducible ρ
      · let Tlin : V →ₗ[ℂ] V := ∑ g : G, f g⁻¹ • ρ g
        have hT_int : ∀ h : G, Tlin ∘ₗ ρ h = ρ h ∘ₗ Tlin := by
          intro h
          apply LinearMap.ext; intro v
          simp only [Tlin, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            map_sum, map_smul]
          refine Fintype.sum_equiv (MulAut.conj h⁻¹).toEquiv _ _ fun g => ?_
          have hconj_app : (MulAut.conj h⁻¹).toEquiv g = h⁻¹ * g * h := by
            simp
          rw [hconj_app]
          have hconj : f (h⁻¹ * g * h)⁻¹ = f g⁻¹ := by
            have : (h⁻¹ * g * h)⁻¹ = h⁻¹ * g⁻¹ * (h⁻¹)⁻¹ := by group
            rw [this, hf_conj]
          have hmul : g * h = h * (h⁻¹ * g * h) := by group
          rw [hconj, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hmul]
        let T : Representation.IntertwiningMap ρ ρ :=
          { toLinearMap := Tlin
            isIntertwining' := hT_int }
        have hbij := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
          (k := ℂ) (ρ := ρ)
        obtain ⟨c, hc⟩ := hbij.2 T
        have hTlin_eq : Tlin = c • LinearMap.id := by
          have h1 : Tlin = (c • (1 : Representation.IntertwiningMap ρ ρ)).toLinearMap := by
            have := congr_arg Representation.IntertwiningMap.toLinearMap hc.symm
            simpa [T, Algebra.algebraMap_eq_smul_one] using this
          exact h1
        have htr1 : LinearMap.trace ℂ V Tlin = c * (Module.finrank ℂ V : ℂ) := by
          rw [hTlin_eq, map_smul, LinearMap.trace_id, smul_eq_mul]
        have htr2 : LinearMap.trace ℂ V Tlin = 0 := by
          change LinearMap.trace ℂ V (∑ g : G, f g⁻¹ • ρ g) = 0
          rw [map_sum]
          simp only [map_smul, smul_eq_mul]
          have hsum_inv : (∑ g : G, f g⁻¹ * LinearMap.trace ℂ V (ρ g)) =
              ∑ g : G, f g * ρ.character g⁻¹ := by
            refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
            simp [Representation.character]
          rw [hsum_inv]
          have horth := hf_orth ρ.character (isIrredChar_of_rep ρ)
          unfold charInner at horth
          have hGne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
          exact (mul_eq_zero.mp horth).resolve_left (inv_ne_zero hGne)
        have hdim_ne : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
        have hc0 : c = 0 := (mul_eq_zero.mp (htr1.symm.trans htr2)).resolve_right hdim_ne
        simpa [Tlin, hc0] using hTlin_eq
      · have hBotNeTop : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
          intro hEq
          obtain ⟨v, hv⟩ := exists_ne (0 : V)
          have hmem : v ∈ (⊥ : Subrepresentation ρ) := by rw [hEq]; trivial
          exact hv hmem
        have hEx : ∃ W₁ : Subrepresentation ρ, W₁ ≠ ⊥ ∧ W₁ ≠ ⊤ := by
          by_contra hAll
          push Not at hAll
          apply hIrr
          exact
            { exists_pair_ne := ⟨⊥, ⊤, hBotNeTop⟩
              eq_bot_or_eq_top := fun W => by
                by_cases hbot : W = ⊥
                · exact Or.inl hbot
                · exact Or.inr (hAll W hbot) }
        rcases hEx with ⟨W₁, hW₁bot, hW₁top⟩
        have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
        obtain ⟨N, hMN⟩ := exists_isCompl (Subrepresentation.asSubmodule W₁)
        let W₂ : Subrepresentation ρ := Subrepresentation.ofSubmodule' N
        have hCompl : IsCompl W₁.toSubmodule W₂.toSubmodule := by
          constructor
          · rw [disjoint_iff]
            ext v
            change v ∈ W₁.toSubmodule ∧ v ∈ W₂.toSubmodule ↔ v = 0
            have hinf := hMN.inf_eq_bot
            constructor
            · rintro ⟨h1, h2⟩
              have hm : v ∈ Subrepresentation.asSubmodule W₁ ⊓ N := ⟨h1, h2⟩
              rw [hinf] at hm
              exact hm
            · rintro rfl
              exact ⟨W₁.toSubmodule.zero_mem, W₂.toSubmodule.zero_mem⟩
          · rw [codisjoint_iff]
            ext v
            change v ∈ W₁.toSubmodule ⊔ W₂.toSubmodule ↔ True
            simp only [iff_true]
            let v' : ρ.asModule := v
            have hsup : v' ∈ Subrepresentation.asSubmodule W₁ ⊔ N := by
              rw [hMN.sup_eq_top]; trivial
            rcases Submodule.mem_sup.mp hsup with ⟨a, ha, b, hb, hab⟩
            have ha' : (a : V) ∈ W₁.toSubmodule := ha
            have hb' : (b : V) ∈ W₂.toSubmodule := hb
            have hab' : (a : V) + (b : V) = v := hab
            rw [← hab']
            exact Submodule.add_mem_sup ha' hb'
        have hsum : Module.finrank ℂ W₁.toSubmodule + Module.finrank ℂ W₂.toSubmodule = n := by
          rw [← hdim]
          exact Submodule.finrank_add_eq_of_isCompl hCompl
        have hW₁_pos : 0 < Module.finrank ℂ W₁.toSubmodule := by
          apply Module.finrank_pos_iff.mpr
          rw [Submodule.nontrivial_iff_ne_bot]
          intro hbot
          apply hW₁bot
          apply Subrepresentation.toSubmodule_injective
          exact hbot
        have hW₂_pos : 0 < Module.finrank ℂ W₂.toSubmodule := by
          apply Module.finrank_pos_iff.mpr
          rw [Submodule.nontrivial_iff_ne_bot]
          intro hbot
          apply hW₁top
          apply Subrepresentation.toSubmodule_injective
          change W₁.toSubmodule = ⊤
          rw [eq_top_iff]
          intro v _
          have hmem : v ∈ W₁.toSubmodule ⊔ W₂.toSubmodule := by
            rw [hCompl.sup_eq_top]; trivial
          rw [hbot, sup_bot_eq] at hmem
          exact hmem
        have h1 := ih _ (by omega) W₁.toRepresentation rfl
        have h2 := ih _ (by omega) W₂.toRepresentation rfl
        apply LinearMap.ext; intro v
        have hv : v ∈ W₁.toSubmodule ⊔ W₂.toSubmodule := by rw [hCompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, map_add]
        have hv1_zero : (∑ g : G, f g⁻¹ • ρ g v₁) = 0 := by
          have hcoe := congr_arg Subtype.val (LinearMap.congr_fun h1 ⟨v₁, hv₁⟩)
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
            AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] at hcoe
          exact hcoe
        have hv2_zero : (∑ g : G, f g⁻¹ • ρ g v₂) = 0 := by
          have hcoe := congr_arg Subtype.val (LinearMap.congr_fun h2 ⟨v₂, hv₂⟩)
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
            AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] at hcoe
          exact hcoe
        rw [hv1_zero, hv2_zero]

/-- **Completeness of irreducible characters (Fourier expansion)**: every class function `f : G → ℂ`
equals `∑ χ ∈ Irr(G), ⟨f, χ⟩_G • χ`. -/
theorem classFunction_fourier_expansion {G : Type*} [Group G] [Finite G]
    {f : G → ℂ} (hf_conj : ∀ g x : G, f (x * g * x⁻¹) = f g) :
    letI : Fintype {χ : G → ℂ // IsIrredChar G χ} := Fintype.ofFinite _
    f = ∑ χ : {χ : G → ℂ // IsIrredChar G χ}, charInner f χ.1 • χ.1 := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype {χ : G → ℂ // IsIrredChar G χ} := Fintype.ofFinite _
  let f₀ : G → ℂ := f - ∑ χ : {χ : G → ℂ // IsIrredChar G χ}, charInner f χ.1 • χ.1
  have hf₀_conj : ∀ g x : G, f₀ (x * g * x⁻¹) = f₀ g := by
    intro g x
    simp only [f₀, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
    rw [hf_conj g x]
    congr 1
    refine Finset.sum_congr rfl fun χ _ => ?_
    rcases χ.2 with ⟨n, ρ, _, hρ⟩
    rw [hρ, ρ.char_conj]
  have hf₀_orth : ∀ ψ : G → ℂ, IsIrredChar G ψ → charInner f₀ ψ = 0 := by
    intro ψ hψ
    simp only [f₀, charInner_sub_left, charInner_sum_left]
    have hterm : ∀ χ : {χ : G → ℂ // IsIrredChar G χ},
        charInner (charInner f χ.1 • χ.1) ψ = if χ = ⟨ψ, hψ⟩ then charInner f ψ else 0 := by
      intro χ
      rw [charInner_smul_left, charInner_isIrredChar χ.2 hψ]
      by_cases hEq : χ = ⟨ψ, hψ⟩
      · subst hEq; simp
      · have hne : χ.1 ≠ ψ := fun h => hEq (Subtype.ext h)
        simp [hEq, hne]
    simp_rw [hterm]
    simp
  let ρreg : Representation ℂ G (G → ℂ) :=
    { toFun := fun g =>
        { toFun := fun v x => v (g⁻¹ * x)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by apply LinearMap.ext; intro v; ext x; simp
      map_mul' := fun g₁ g₂ => by apply LinearMap.ext; intro v; ext x; simp [mul_assoc] }
  have hzero := sum_classFun_smul_rep_eq_zero hf₀_conj hf₀_orth (Module.finrank ℂ (G → ℂ)) ρreg rfl
  have hf₀_zero : f₀ = 0 := by
    ext y
    have hv := LinearMap.congr_fun hzero (Pi.single (1 : G) (1 : ℂ))
    have hval := congr_fun hv y⁻¹
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ρreg] at hval
    have hterm : ∀ g : G,
        f₀ g⁻¹ * Pi.single (M := fun _ : G => ℂ) (1 : G) (1 : ℂ) (g⁻¹ * y⁻¹) =
          if g = y⁻¹ then f₀ y else 0 := by
      intro g
      by_cases hg : g = y⁻¹
      · subst hg; simp
      · have hne : g⁻¹ * y⁻¹ ≠ 1 := by
          intro h1
          apply hg
          have h2 : g⁻¹ = (y⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left h1
          calc g = (g⁻¹)⁻¹ := (inv_inv g).symm
            _ = y⁻¹ := by rw [h2, inv_inv]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hg), Pi.single_eq_of_ne hne, mul_zero]
    have hval' : (∑ g : G, if g = y⁻¹ then f₀ y else 0) = 0 :=
      (Finset.sum_congr rfl fun g _ => (hterm g).symm).trans hval
    rw [Finset.sum_ite_eq'] at hval'
    simpa using hval'
  exact sub_eq_zero.mp hf₀_zero

/-- Every element of `charRing G` has integer coordinates in the orthonormal basis `Irr(G)`. -/
lemma exists_int_charInner_of_mem_charRing {G : Type*} [Group G] [Finite G]
    {χ : G → ℂ} (hχ : χ ∈ charRing G) {ψ : G → ℂ} (hψ : IsIrredChar G ψ) :
    ∃ k : ℤ, charInner χ ψ = (k : ℂ) := by
  rw [charRing_eq_closure_isIrredChar] at hχ
  induction hχ using AddSubgroup.closure_induction with
  | mem a ha =>
    rw [charInner_isIrredChar ha hψ]
    by_cases h : a = ψ
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
  | zero => exact ⟨0, by simp [charInner_zero_left]⟩
  | add a b _ _ iha ihb =>
    rcases iha with ⟨ka, hka⟩
    rcases ihb with ⟨kb, hkb⟩
    exact ⟨ka + kb, by rw [charInner_add_left, hka, hkb]; push_cast; rfl⟩
  | neg a _ iha =>
    rcases iha with ⟨ka, hka⟩
    exact ⟨-ka, by rw [charInner_neg_left, hka]; push_cast; rfl⟩

end IrredOrthogonalityAndFourier

/-! ## Section 3: Artin's Induction Theorem and Lemma 2.1 -/

section ArtinAndLemma21

/-- In a finite cyclic group `C`, every subgroup is uniquely determined by its index `d ∣ |C|`,
and `c ∈ D` iff `D.index ∣ (Subgroup.zpowers c).index`. -/
private lemma cyclic_sum_moebius_over_subgroups {C : Type*} [Group C] [Finite C] [IsCyclic C] (c : C) :
    letI : Fintype (Subgroup C) := Fintype.ofFinite _
    (∑ D : Subgroup C, if c ∈ D then ArithmeticFunction.moebius D.index else 0) =
      if Subgroup.zpowers c = ⊤ then 1 else 0 := by
  let _ : Fintype (Subgroup C) := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have hord_g : orderOf g = Nat.card C := by
    have hz : Subgroup.zpowers g = ⊤ := by
      rw [eq_top_iff]; intro x _; exact hg x
    rw [← Nat.card_zpowers, hz, natCard_top_subgroup]
  have hsub_eq : ∀ H : Subgroup C, H = Subgroup.zpowers (g ^ H.index) := by
    intro H
    have hmul : Nat.card H * H.index = Nat.card C := Subgroup.card_mul_index H
    have hHpos : 0 < Nat.card H := Nat.card_pos
    have hidx_dvd : H.index ∣ Nat.card C := ⟨Nat.card H, by linarith⟩
    have hcard_z : Nat.card (Subgroup.zpowers (g ^ H.index)) = Nat.card H := by
      rw [Nat.card_zpowers, orderOf_pow, hord_g, Nat.gcd_eq_right hidx_dvd]
      exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_dvd_of_pos hidx_dvd Nat.card_pos) (by linarith)
    have hle : H ≤ Subgroup.zpowers (g ^ H.index) := by
      intro x hx
      obtain ⟨k, hk⟩ := hg x
      dsimp only at hk
      have hxpow : x ^ Nat.card H = 1 := by
        have h1 : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := pow_natCard_eq_one _
        exact congr_arg Subtype.val h1
      have hgpow : g ^ (k * (Nat.card H : ℤ)) = 1 := by
        rw [zpow_mul, hk, zpow_natCast, hxpow]
      have hdvd : (Nat.card C : ℤ) ∣ k * (Nat.card H : ℤ) := by
        rw [← hord_g]
        exact orderOf_dvd_iff_zpow_eq_one.mpr hgpow
      have hmulZ : (Nat.card C : ℤ) = (H.index : ℤ) * (Nat.card H : ℤ) := by
        exact_mod_cast (by linarith : Nat.card C = H.index * Nat.card H)
      rw [hmulZ] at hdvd
      have hdvd_k : (H.index : ℤ) ∣ k := by
        have hne : (Nat.card H : ℤ) ≠ 0 := by positivity
        exact (mul_dvd_mul_iff_right hne).mp hdvd
      rcases hdvd_k with ⟨q, rfl⟩
      rw [← hk]
      refine ⟨q, ?_⟩
      change (g ^ H.index) ^ q = g ^ ((H.index : ℤ) * q)
      rw [← zpow_natCast, ← zpow_mul]
    exact Subgroup.eq_of_le_of_card_ge hle hcard_z.le
  have hmem_iff : ∀ D : Subgroup C, c ∈ D ↔ D.index ∣ (Subgroup.zpowers c).index := by
    intro D
    constructor
    · intro hcD
      have hle : Subgroup.zpowers c ≤ D := Subgroup.zpowers_le.mpr hcD
      have hcard_dvd : Nat.card (Subgroup.zpowers c) ∣ Nat.card D := Subgroup.card_dvd_of_le hle
      have h1 : Nat.card (Subgroup.zpowers c) * (Subgroup.zpowers c).index = Nat.card C :=
        Subgroup.card_mul_index _
      have h2 : Nat.card D * D.index = Nat.card C := Subgroup.card_mul_index _
      rcases hcard_dvd with ⟨t, ht⟩
      have hmul : Nat.card (Subgroup.zpowers c) * (t * D.index) =
          Nat.card (Subgroup.zpowers c) * (Subgroup.zpowers c).index := by
        calc Nat.card (Subgroup.zpowers c) * (t * D.index)
            = (Nat.card (Subgroup.zpowers c) * t) * D.index := by ring
          _ = Nat.card D * D.index := by rw [← ht]
          _ = Nat.card C := h2
          _ = Nat.card (Subgroup.zpowers c) * (Subgroup.zpowers c).index := h1.symm
      have hpos : 0 < Nat.card (Subgroup.zpowers c) := Nat.card_pos
      have htEq : t * D.index = (Subgroup.zpowers c).index := Nat.eq_of_mul_eq_mul_left hpos hmul
      exact ⟨t, by linarith⟩
    · intro hdvd
      rcases hdvd with ⟨t, ht⟩
      have hc_mem : c ∈ Subgroup.zpowers (g ^ (Subgroup.zpowers c).index) := by
        rw [← hsub_eq (Subgroup.zpowers c)]
        exact Subgroup.mem_zpowers c
      rw [hsub_eq D]
      rcases hc_mem with ⟨q, hq⟩
      dsimp only at hq
      refine ⟨(t : ℤ) * q, ?_⟩
      change (g ^ D.index) ^ ((t : ℤ) * q) = c
      rw [← hq, ht, pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul]
  have hsum_eq :
      (∑ D : Subgroup C, if c ∈ D then ArithmeticFunction.moebius D.index else 0) =
      ∑ d ∈ (Subgroup.zpowers c).index.divisors, ArithmeticFunction.moebius d := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun D _ => D.index)
      (fun D hD => Nat.mem_divisors.mpr ⟨(hmem_iff D).mp (Finset.mem_filter.mp hD).2,
        Subgroup.index_ne_zero_of_finite⟩)
      (fun D₁ _ D₂ _ hEq => by rw [hsub_eq D₁, hsub_eq D₂, hEq])
      (fun d hd => by
        have hd_dvd : d ∣ (Subgroup.zpowers c).index := Nat.dvd_of_mem_divisors hd
        have hd_dvd_C : d ∣ Nat.card C := dvd_trans hd_dvd (Subgroup.index_dvd_card _)
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        let D : Subgroup C := Subgroup.zpowers (g ^ d)
        have hD_idx : D.index = d := by
          have hcardD : Nat.card D = Nat.card C / d := by
            rw [Nat.card_zpowers, orderOf_pow, hord_g, Nat.gcd_eq_right hd_dvd_C]
          have hmul : Nat.card D * D.index = Nat.card C := Subgroup.card_mul_index D
          rw [hcardD] at hmul
          have hmul2 : (Nat.card C / d) * d = Nat.card C := Nat.div_mul_cancel hd_dvd_C
          have hpos : 0 < Nat.card C / d := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hd_dvd_C) hd_pos
          exact Nat.eq_of_mul_eq_mul_left hpos (hmul.trans hmul2.symm)
        refine ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff D).mpr (by rw [hD_idx]; exact hd_dvd)⟩,
          hD_idx⟩)
      (fun _ _ => rfl)
  rw [hsum_eq, sum_moebius_divisors]
  by_cases htop : Subgroup.zpowers c = ⊤
  · simp [htop]
  · have hne : (Subgroup.zpowers c).index ≠ 1 := fun h1 => htop (Subgroup.index_eq_one.mp h1)
    simp [htop, hne]

/-- For any finite cyclic group `C`, the generator indicator scaled by `|C|` belongs to `charRing C`. -/
lemma cyclic_generator_char_mem_charRing (C : Type*) [Group C] [Finite C] [IsCyclic C] :
    (fun c : C => if Subgroup.zpowers c = ⊤ then (Nat.card C : ℂ) else 0) ∈ charRing C := by
  let _ : Fintype (Subgroup C) := Fintype.ofFinite _
  let _ : Fintype C := Fintype.ofFinite C
  let θ : C → ℂ := ∑ D : Subgroup C,
    ((ArithmeticFunction.moebius D.index * (Nat.card D : ℤ) : ℤ) : ℂ) • indChar D (trivChar D)
  have hθ_mem : θ ∈ charRing C := by
    refine sum_mem fun D _ => ?_
    exact intCast_smul_mem (indChar_mem_charRing D (trivChar_mem_charRing D)) _
  have hθ_eq : θ = fun c : C => if Subgroup.zpowers c = ⊤ then (Nat.card C : ℂ) else 0 := by
    ext c
    simp only [θ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ D : Subgroup C,
        ((ArithmeticFunction.moebius D.index * (Nat.card D : ℤ) : ℤ) : ℂ) *
          indChar D (trivChar D) c =
        (Nat.card C : ℂ) * (if c ∈ D then (ArithmeticFunction.moebius D.index : ℂ) else 0) := by
      intro D
      have hcomm : IsMulCommutative C := inferInstance
      have hind : indChar D (trivChar D) c =
          (Nat.card D : ℂ)⁻¹ * (Nat.card C : ℂ) * (if c ∈ D then 1 else 0) := by
        unfold indChar trivChar
        have hconj : ∀ x : C, x⁻¹ * c * x = c := fun x => by
          rw [hcomm.is_comm.comm x⁻¹ c, mul_assoc, inv_mul_cancel, mul_one]
        simp_rw [hconj]
        by_cases hc : c ∈ D
        · simp only [hc, ↓reduceDIte, ↓reduceIte, Pi.one_apply, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one]
          rw [Fintype.card_eq_nat_card]
        · simp [hc]
      rw [hind]
      have hDne : (Nat.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      push_cast
      by_cases hc : c ∈ D
      · simp only [hc, ↓reduceIte]
        field_simp [hDne]
      · simp [hc]
    simp_rw [hterm, ← Finset.mul_sum]
    have hmob := congr_arg (Int.cast : ℤ → ℂ) (cyclic_sum_moebius_over_subgroups c)
    push_cast at hmob
    have hcast_sum : (∑ D : Subgroup C, if c ∈ D then (ArithmeticFunction.moebius D.index : ℂ) else 0) =
        if Subgroup.zpowers c = ⊤ then 1 else 0 := by
      simpa [apply_ite] using hmob
    rw [hcast_sum]
    split_ifs <;> simp
  rwa [hθ_eq] at hθ_mem

/-- **Artin's Induction Theorem**: for every finite group `G`, `|G| • 1_G ∈ I(G)`. -/
theorem artin_induction (G : Type*) [Group G] [Finite G] :
    (Nat.card G : ℂ) • trivChar G ∈ cyclicIndSubgroup G := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let θ : (C : Subgroup G) → C → ℂ := fun C c =>
    if Subgroup.zpowers c = ⊤ then (Nat.card C : ℂ) else 0
  let s : G → ℂ := ∑ C ∈ Finset.univ.filter (fun C : Subgroup G => IsCyclic C),
    indChar C (θ C)
  have hs_mem : s ∈ cyclicIndSubgroup G := by
    refine sum_mem fun C hC => ?_
    have hCcyc : IsCyclic C := (Finset.mem_filter.mp hC).2
    exact indChar_mem_cyclicIndSubgroup_of_cyclic C hCcyc (cyclic_generator_char_mem_charRing C)
  have hs_eq : s = (Nat.card G : ℂ) • trivChar G := by
    ext g
    simp only [s, Finset.sum_apply, indChar, Pi.smul_apply, trivChar, Pi.one_apply, smul_eq_mul,
      mul_one]
    have hterm : ∀ C ∈ Finset.univ.filter (fun C : Subgroup G => IsCyclic C),
        (Nat.card C : ℂ)⁻¹ *
          ∑ x : G, (if h : x⁻¹ * g * x ∈ C then θ C ⟨x⁻¹ * g * x, h⟩ else 0) =
        ∑ x : G, if Subgroup.zpowers (x⁻¹ * g * x) = C then (1 : ℂ) else 0 := by
      intro C _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hCne : (Nat.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      by_cases hx : x⁻¹ * g * x ∈ C
      · simp only [hx, ↓reduceDIte, θ]
        have htop_iff : Subgroup.zpowers (⟨x⁻¹ * g * x, hx⟩ : C) = ⊤ ↔
            Subgroup.zpowers (x⁻¹ * g * x) = C := by
          constructor
          · intro htop
            apply le_antisymm
            · exact Subgroup.zpowers_le.mpr hx
            · intro y hy
              have hmem : (⟨y, hy⟩ : C) ∈ Subgroup.zpowers (⟨x⁻¹ * g * x, hx⟩ : C) := by
                rw [htop]; trivial
              rcases hmem with ⟨k, hk⟩
              exact ⟨k, congr_arg Subtype.val hk⟩
          · intro hEq
            rw [eq_top_iff]
            rintro ⟨y, hy⟩ _
            rw [← hEq] at hy
            rcases hy with ⟨k, hk⟩
            exact ⟨k, Subtype.ext hk⟩
        by_cases hgen : Subgroup.zpowers (x⁻¹ * g * x) = C
        · simp [htop_iff.mpr hgen, hgen]
        · have hng : Subgroup.zpowers (⟨x⁻¹ * g * x, hx⟩ : C) ≠ ⊤ :=
            fun h => hgen (htop_iff.mp h)
          simp [hng, hgen]
      · have hne : Subgroup.zpowers (x⁻¹ * g * x) ≠ C := by
          intro hEq
          apply hx
          rw [← hEq]
          exact Subgroup.mem_zpowers _
        simp [hx, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hinner : ∀ x : G,
        (∑ C ∈ Finset.univ.filter (fun C : Subgroup G => IsCyclic C),
          if Subgroup.zpowers (x⁻¹ * g * x) = C then (1 : ℂ) else 0) = 1 := by
      intro x
      have hmem : Subgroup.zpowers (x⁻¹ * g * x) ∈
          Finset.univ.filter (fun C : Subgroup G => IsCyclic C) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance⟩
      rw [Finset.sum_ite_eq]
      simp [hmem]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [Fintype.card_eq_nat_card]
  rwa [hs_eq] at hs_mem

/-- **Lemma 2.1(3)**: Prime localization of property `(R)`. -/
theorem hasPropertyR_iff_forall_prime_dvd_proved {G : Type*} [Group G] [Finite G] :
    HasPropertyR G ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → HasLocalPropertyR G p := by
  constructor
  · intro hR p _ _ χ hχ
    rcases hR χ hχ with ⟨c, hα⟩
    refine ⟨c, χ - (c : ℂ) • trivChar G, hα, 0, zero_mem _, ?_⟩
    ext g; simp
  · intro hloc χ hχ
    let M : Ideal ℤ :=
      { carrier := {m : ℤ | ∃ c : ℤ, (m : ℂ) • χ - (c : ℂ) • trivChar G ∈ cyclicIndSubgroup G}
        add_mem' := by
          rintro m₁ m₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
          refine ⟨c₁ + c₂, ?_⟩
          have heq : ((m₁ + m₂ : ℤ) : ℂ) • χ - ((c₁ + c₂ : ℤ) : ℂ) • trivChar G =
              ((m₁ : ℂ) • χ - (c₁ : ℂ) • trivChar G) + ((m₂ : ℂ) • χ - (c₂ : ℂ) • trivChar G) := by
            ext g; push_cast; simp; ring
          rw [heq]; exact add_mem h₁ h₂
        zero_mem' := ⟨0, by simp [zero_mem]⟩
        smul_mem' := by
          rintro r m ⟨c, hm⟩
          refine ⟨r * c, ?_⟩
          have heq : ((r • m : ℤ) : ℂ) • χ - ((r * c : ℤ) : ℂ) • trivChar G =
              (r : ℂ) • ((m : ℂ) • χ - (c : ℂ) • trivChar G) := by
            ext g; simp [smul_eq_mul]; ring
          rw [heq]; exact intCast_smul_mem hm r }
    have hcard_mem : (Nat.card G : ℤ) ∈ M := by
      refine ⟨0, ?_⟩
      have heq : ((Nat.card G : ℤ) : ℂ) • χ - ((0 : ℤ) : ℂ) • trivChar G =
          χ * ((Nat.card G : ℂ) • trivChar G) := by
        ext g; simp [trivChar, mul_comm]
      rw [heq]
      exact cyclicIndSubgroup_ideal_proved hχ (artin_induction G)
    have hp_prime_part : ∀ p : ℕ, p.Prime → p ∣ Nat.card G →
        ((Nat.card G / pPart p (Nat.card G) : ℕ) : ℤ) ∈ M := by
      intro p hp hdvd
      have hlift : ∀ k : ℕ, ∃ (c : ℤ) (α : G → ℂ), α ∈ cyclicIndSubgroup G ∧
          ∃ (β : G → ℂ), β ∈ charRing G ∧ χ = (c : ℂ) • trivChar G + α + ((p ^ k : ℕ) : ℂ) • β := by
        intro k
        induction k with
        | zero =>
          exact ⟨0, 0, zero_mem _, χ, hχ, by ext g; simp⟩
        | succ k ih =>
          rcases ih with ⟨c, α, hα, β, hβ, hEq⟩
          rcases hloc p hp hdvd β hβ with ⟨c', α', hα', β', hβ', hβEq⟩
          refine ⟨c + (p ^ k : ℤ) * c', α + ((p ^ k : ℕ) : ℂ) • α',
            add_mem hα (natCast_smul_mem hα' _), β', hβ', ?_⟩
          rw [hEq, hβEq]
          ext g
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
            Int.cast_pow, Int.cast_natCast, Nat.cast_pow]
          ring
      set a := (Nat.card G).factorization p
      rcases hlift a with ⟨c, α, hα, β, hβ, hEq⟩
      set r := Nat.card G / p ^ a
      have hr_mul : p ^ a * r = Nat.card G := Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)
      refine ⟨(r : ℤ) * c, ?_⟩
      change ((r : ℤ) : ℂ) • χ - (((r : ℤ) * c : ℤ) : ℂ) • trivChar G ∈ cyclicIndSubgroup G
      have hsub : ((r : ℤ) : ℂ) • χ - (((r : ℤ) * c : ℤ) : ℂ) • trivChar G =
          (r : ℂ) • α + β * ((Nat.card G : ℂ) • trivChar G) := by
        rw [hEq]
        ext g
        have hcast : (Nat.card G : ℂ) = (r : ℂ) * ((p ^ a : ℕ) : ℂ) := by
          have : Nat.card G = r * p ^ a := by linarith
          exact_mod_cast this
        simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
          trivChar, Pi.one_apply, Int.cast_mul, Int.cast_natCast, hcast]
        ring
      rw [hsub]
      exact add_mem (natCast_smul_mem hα r) (cyclicIndSubgroup_ideal_proved hβ (artin_induction G))
    let d : ℕ := (Submodule.IsPrincipal.generator M).natAbs
    have hd_mem : (d : ℤ) ∈ M := by
      have hgen : Submodule.IsPrincipal.generator M ∈ M :=
        Submodule.IsPrincipal.generator_mem M
      rcases Int.natAbs_eq (Submodule.IsPrincipal.generator M) with h | h
      · rw [← h]; exact hgen
      · have hneg : -(Submodule.IsPrincipal.generator M) ∈ M := M.neg_mem hgen
        have heq : (d : ℤ) = -(Submodule.IsPrincipal.generator M) := by linarith
        rw [heq]; exact hneg
    have hd_dvd : ∀ m : ℤ, m ∈ M → (d : ℤ) ∣ m := by
      intro m hm
      rw [← Submodule.IsPrincipal.span_singleton_generator (S := M)] at hm
      have h1 : Submodule.IsPrincipal.generator M ∣ m := Ideal.mem_span_singleton.mp hm
      exact Int.natAbs_dvd.mpr h1
    have hd_dvd_card : d ∣ Nat.card G := Int.natCast_dvd_natCast.mp (hd_dvd _ hcard_mem)
    have hd_eq_one : d = 1 := by
      by_contra hd1
      obtain ⟨p, hp, hp_dvd_d⟩ := Nat.exists_prime_and_dvd hd1
      have hp_dvd_card : p ∣ Nat.card G := dvd_trans hp_dvd_d hd_dvd_card
      have hd_dvd_r : d ∣ Nat.card G / pPart p (Nat.card G) :=
        Int.natCast_dvd_natCast.mp (hd_dvd _ (hp_prime_part p hp hp_dvd_card))
      have hp_dvd_r : p ∣ Nat.card G / pPart p (Nat.card G) := dvd_trans hp_dvd_d hd_dvd_r
      exact Nat.not_dvd_ordCompl hp Nat.card_pos.ne' hp_dvd_r
    rw [hd_eq_one] at hd_mem
    rcases hd_mem with ⟨c, hc⟩
    exact ⟨c, by simpa using hc⟩

/-- **Lemma 2.1** (complete): quotient inheritance, Mackey restriction, and prime localization. -/
theorem lem_2_1_basics_proved {G : Type*} [Group G] [Finite G] :
    (∀ (N : Subgroup G) [N.Normal], HasPropertyR G → HasPropertyR (G ⧸ N)) ∧
    (∀ (H : Subgroup G) (α : G → ℂ), α ∈ cyclicIndSubgroup G →
      resChar H α ∈ cyclicIndSubgroup H) ∧
    (HasPropertyR G ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → HasLocalPropertyR G p) :=
  ⟨fun N _ hR => hasPropertyR_quotient_proved N hR,
   fun H _ hα => resChar_mem_cyclicIndSubgroup H hα,
   hasPropertyR_iff_forall_prime_dvd_proved⟩

end ArtinAndLemma21

/-! ## Section 4: Lemma 2.2(2) — Necessity of `HasLocalConditionF` -/

section Lemma22Part2

/-- Coset-sum formula for `indChar H ψ` when `ψ` is a class function on `H`. -/
lemma indChar_eq_sum_quotient {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (ψ : H → ℂ) (hψ_conj : ∀ h₁ h₂ : H, ψ (h₂ * h₁ * h₂⁻¹) = ψ h₁) (g : G) :
    letI : Fintype (G ⧸ H) := Fintype.ofFinite _
    indChar H ψ g =
      ∑ q : G ⧸ H, if h : (Quotient.out q)⁻¹ * g * Quotient.out q ∈ H then
        ψ ⟨(Quotient.out q)⁻¹ * g * Quotient.out q, h⟩ else 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let rep : (G ⧸ H) → G := Quotient.out
  have hrep : ∀ q : G ⧸ H, (QuotientGroup.mk (rep q) : G ⧸ H) = q := quotientGroup_out_eq H
  let eGH : (G ⧸ H) × H ≃ G :=
    { toFun := fun p => rep p.1 * p.2.1
      invFun := fun x =>
        ⟨QuotientGroup.mk x, ⟨(rep (QuotientGroup.mk x))⁻¹ * x,
          QuotientGroup.eq.mp (hrep (QuotientGroup.mk x))⟩⟩
      left_inv := fun ⟨q, h⟩ => by
        have hq : (QuotientGroup.mk (rep q * h.1) : G ⧸ H) = q := by
          have h1 : (QuotientGroup.mk (rep q * h.1) : G ⧸ H) = QuotientGroup.mk (rep q) :=
            QuotientGroup.eq.mpr (by simp [mul_assoc])
          exact h1.trans (hrep q)
        apply Prod.ext
        · exact hq
        · apply Subtype.ext; simp [hq]
      right_inv := fun x => by simp }
  unfold indChar
  have hsum_eq : (∑ x : G, if h : x⁻¹ * g * x ∈ H then ψ ⟨x⁻¹ * g * x, h⟩ else 0) =
      ∑ p : (G ⧸ H) × H,
        if h : (rep p.1 * p.2.1)⁻¹ * g * (rep p.1 * p.2.1) ∈ H then
          ψ ⟨(rep p.1 * p.2.1)⁻¹ * g * (rep p.1 * p.2.1), h⟩
        else 0 :=
    (Fintype.sum_equiv eGH _ _ (fun _ => rfl)).symm
  rw [hsum_eq, Fintype.sum_prod_type]
  have hinner : ∀ q : G ⧸ H,
      (∑ h : H, if hh : (rep q * h.1)⁻¹ * g * (rep q * h.1) ∈ H then
          ψ ⟨(rep q * h.1)⁻¹ * g * (rep q * h.1), hh⟩ else 0) =
        (Nat.card H : ℂ) *
          (if hq : (rep q)⁻¹ * g * rep q ∈ H then ψ ⟨(rep q)⁻¹ * g * rep q, hq⟩ else 0) := by
    intro q
    have hconst : ∀ h : H,
        (if hh : (rep q * h.1)⁻¹ * g * (rep q * h.1) ∈ H then
            ψ ⟨(rep q * h.1)⁻¹ * g * (rep q * h.1), hh⟩ else 0) =
          (if hq : (rep q)⁻¹ * g * rep q ∈ H then ψ ⟨(rep q)⁻¹ * g * rep q, hq⟩ else 0) := by
      intro h
      have hconj : (rep q * h.1)⁻¹ * g * (rep q * h.1) = h.1⁻¹ * ((rep q)⁻¹ * g * rep q) * h.1 := by
        group
      by_cases hq : (rep q)⁻¹ * g * rep q ∈ H
      · have hh : (rep q * h.1)⁻¹ * g * (rep q * h.1) ∈ H := by
          rw [hconj]; exact H.mul_mem (H.mul_mem (H.inv_mem h.2) hq) h.2
        simp only [hh, hq, ↓reduceDIte]
        have hsub : (⟨(rep q * h.1)⁻¹ * g * (rep q * h.1), hh⟩ : H) =
            h⁻¹ * ⟨(rep q)⁻¹ * g * rep q, hq⟩ * h := by
          ext; exact hconj
        rw [hsub]
        simpa using hψ_conj ⟨(rep q)⁻¹ * g * rep q, hq⟩ h⁻¹
      · have hnh : (rep q * h.1)⁻¹ * g * (rep q * h.1) ∉ H := by
          intro hh; apply hq
          have : (rep q)⁻¹ * g * rep q = h.1 * ((rep q * h.1)⁻¹ * g * (rep q * h.1)) * h.1⁻¹ := by
            group
          rw [this]; exact H.mul_mem (H.mul_mem h.2 hh) (H.inv_mem h.2)
        simp only [hnh, hq, ↓reduceDIte]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  simp_rw [hinner, ← Finset.mul_sum, ← mul_assoc]
  have hHne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [inv_mul_cancel₀ hHne, one_mul]

/-- Single-generator helper for `exists_isIntegral_mul_prime_of_noncyclic_pgroup_centralizing`. -/
private lemma indChar_linear_eq_prime_mul_isIntegral
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {Q : Subgroup G} (hQp : IsPGroup p Q) (hQnc : ¬ IsCyclic Q)
    {y : G} (hQy : ∀ q ∈ Q, q * y = y * q)
    (C : Subgroup G) (hC : IsCyclic C) (μ : LinearChar C) :
    ∃ γ : ℂ, IsIntegral ℤ γ ∧ indChar C μ.toFunC y = (p : ℂ) * γ := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (G ⧸ C) := Fintype.ofFinite _
  have hμ_conj : ∀ c₁ c₂ : C, μ.toFunC (c₂ * c₁ * c₂⁻¹) = μ.toFunC c₁ := by
    intro c₁ c₂
    have hcomm : IsMulCommutative C := inferInstance
    simp [LinearChar.toFunC, hcomm.is_comm.comm, mul_assoc]
  rw [indChar_eq_sum_quotient C μ.toFunC hμ_conj y]
  have hmem_iff : ∀ q : G ⧸ C, (Quotient.out q)⁻¹ * y * Quotient.out q ∈ C ↔ y • q = q := by
    intro q
    constructor
    · intro hmem
      have heq : (QuotientGroup.mk (Quotient.out q) : G ⧸ C) =
          QuotientGroup.mk (y * Quotient.out q) :=
        QuotientGroup.eq.mpr (by simpa [mul_assoc] using hmem)
      calc y • q = y • (QuotientGroup.mk (Quotient.out q) : G ⧸ C) := by
            rw [quotientGroup_out_eq C q]
        _ = QuotientGroup.mk (y * Quotient.out q) := rfl
        _ = QuotientGroup.mk (Quotient.out q) := heq.symm
        _ = q := quotientGroup_out_eq C q
    · intro hfix
      have heq : (QuotientGroup.mk (Quotient.out q) : G ⧸ C) =
          QuotientGroup.mk (y * Quotient.out q) := by
        calc (QuotientGroup.mk (Quotient.out q) : G ⧸ C) = q := quotientGroup_out_eq C q
          _ = y • q := hfix.symm
          _ = y • (QuotientGroup.mk (Quotient.out q) : G ⧸ C) := by
            rw [quotientGroup_out_eq C q]
          _ = QuotientGroup.mk (y * Quotient.out q) := rfl
      simpa [mul_assoc] using QuotientGroup.eq.mp heq
  let S := {q : G ⧸ C // y • q = q}
  let _ : Fintype S := Fintype.ofFinite S
  let val : S → ℂ := fun s =>
    μ.toFunC ⟨(Quotient.out s.1)⁻¹ * y * Quotient.out s.1, (hmem_iff s.1).mpr s.2⟩
  have hsum_S : (∑ q : G ⧸ C, if h : (Quotient.out q)⁻¹ * y * Quotient.out q ∈ C then
      μ.toFunC ⟨(Quotient.out q)⁻¹ * y * Quotient.out q, h⟩ else 0) = ∑ s : S, val s := by
    have hfilt : (∑ q : G ⧸ C, if h : (Quotient.out q)⁻¹ * y * Quotient.out q ∈ C then
        μ.toFunC ⟨(Quotient.out q)⁻¹ * y * Quotient.out q, h⟩ else 0) =
        ∑ q ∈ Finset.univ.filter (fun q : G ⧸ C => y • q = q),
          if h : (Quotient.out q)⁻¹ * y * Quotient.out q ∈ C then
            μ.toFunC ⟨(Quotient.out q)⁻¹ * y * Quotient.out q, h⟩ else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : y • q = q
      · simp [hq]
      · have hnm : (Quotient.out q)⁻¹ * y * Quotient.out q ∉ C := fun h => hq ((hmem_iff q).mp h)
        simp [hq, hnm]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun (s : S) _ => s.1)
      (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
      (fun s _ => by simp [val, (hmem_iff s.1).mpr s.2])
  rw [hsum_S]
  let _ : MulAction Q S :=
    { smul := fun q s => ⟨q.1 • s.1, by
        have hcomm : y * q.1 = q.1 * y := (hQy q.1 q.2).symm
        calc y • (q.1 • s.1) = (y * q.1) • s.1 := (mul_smul y q.1 s.1).symm
          _ = (q.1 * y) • s.1 := by rw [hcomm]
          _ = q.1 • (y • s.1) := mul_smul q.1 y s.1
          _ = q.1 • s.1 := by rw [s.2]⟩
      one_smul := fun s => Subtype.ext (one_smul G s.1)
      mul_smul := fun q₁ q₂ s => Subtype.ext (mul_smul q₁.1 q₂.1 s.1) }
  have hval_inv : ∀ (q : Q) (s : S), val (q • s) = val s := by
    intro q s
    set x := Quotient.out s.1
    set x' := Quotient.out (q • s).1
    have hsame : (QuotientGroup.mk x' : G ⧸ C) = QuotientGroup.mk (q.1 * x) := by
      calc (QuotientGroup.mk x' : G ⧸ C) = (q • s).1 := quotientGroup_out_eq C _
        _ = q.1 • s.1 := rfl
        _ = q.1 • (QuotientGroup.mk x : G ⧸ C) := by rw [quotientGroup_out_eq C s.1]
        _ = QuotientGroup.mk (q.1 * x) := rfl
    have hc_mem : (q.1 * x)⁻¹ * x' ∈ C := QuotientGroup.eq.mp hsame.symm
    set c₀ : C := ⟨(q.1 * x)⁻¹ * x', hc_mem⟩
    have hx' : x' = q.1 * x * c₀.1 := by simp only [c₀]; group
    have hconj : x'⁻¹ * y * x' = c₀.1⁻¹ * (x⁻¹ * y * x) * c₀.1 := by
      rw [hx']
      have hqy : q.1⁻¹ * y * q.1 = y := by
        calc q.1⁻¹ * y * q.1 = q.1⁻¹ * (y * q.1) := by group
          _ = q.1⁻¹ * (q.1 * y) := by rw [← hQy q.1 q.2]
          _ = y := by group
      calc (q.1 * x * c₀.1)⁻¹ * y * (q.1 * x * c₀.1)
          = c₀.1⁻¹ * x⁻¹ * (q.1⁻¹ * y * q.1) * x * c₀.1 := by group
        _ = c₀.1⁻¹ * (x⁻¹ * y * x) * c₀.1 := by rw [hqy]; group
    change μ.toFunC ⟨x'⁻¹ * y * x', _⟩ = μ.toFunC ⟨x⁻¹ * y * x, _⟩
    have hsub : (⟨x'⁻¹ * y * x', (hmem_iff (q • s).1).mpr (q • s).2⟩ : C) =
        c₀⁻¹ * ⟨x⁻¹ * y * x, (hmem_iff s.1).mpr s.2⟩ * c₀ := by
      ext; exact hconj
    rw [hsub]
    simpa using hμ_conj ⟨x⁻¹ * y * x, (hmem_iff s.1).mpr s.2⟩ c₀⁻¹
  let rel := MulAction.orbitRel Q S
  let _ : Fintype (Quotient rel) := Fintype.ofFinite _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : S => Quotient.mk rel s)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have horbit_term : ∀ o : Quotient rel,
      ∃ γo : ℂ, IsIntegral ℤ γo ∧
        (∑ s ∈ Finset.univ.filter (fun s : S => Quotient.mk rel s = o), val s) =
          (p : ℂ) * γo := by
    intro o
    set s₀ := Quotient.out o
    have hval_const : ∀ s ∈ Finset.univ.filter (fun s : S => Quotient.mk rel s = o),
        val s = val s₀ := by
      intro s hs
      have hrel : rel.r s s₀ :=
        Quotient.exact ((Finset.mem_filter.mp hs).2.trans (Quotient.out_eq o).symm)
      rcases hrel with ⟨q, hq⟩
      rw [← hq, hval_inv]
    rw [Finset.sum_congr rfl hval_const, Finset.sum_const, nsmul_eq_mul]
    set fib := Finset.univ.filter (fun s : S => Quotient.mk rel s = o)
    have hcard_dvd : fib.card ∣ Nat.card Q := by
      have hbij : fib.card = Nat.card (MulAction.orbit Q s₀) := by
        let _ : Fintype (MulAction.orbit Q s₀) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
        let f : {s : S // s ∈ fib} → MulAction.orbit Q s₀ := fun s =>
          ⟨s.1, by
            have hrel : rel.r s.1 s₀ :=
              Quotient.exact ((Finset.mem_filter.mp s.2).2.trans (Quotient.out_eq o).symm)
            rcases hrel with ⟨q, hq⟩
            exact ⟨q, hq⟩⟩
        have hf_bij : Function.Bijective f := by
          constructor
          · intro a b h
            have hv : (f a).1 = (f b).1 := congr_arg Subtype.val h
            exact Subtype.ext hv
          · rintro ⟨s, ⟨q, hq⟩⟩
            refine ⟨⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
            have hrel : rel.r s s₀ := ⟨q, hq⟩
            exact (Quotient.sound hrel).trans (Quotient.out_eq o)
        exact Fintype.card_of_bijective hf_bij
      rw [hbij]
      have heq := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer Q s₀)
      rw [heq]
      exact Subgroup.index_dvd_card (MulAction.stabilizer Q s₀)
    have hcard_ne_one : fib.card ≠ 1 := by
      intro h1
      have hfix : ∀ q : Q, q • s₀ = s₀ := by
        intro q
        have hs₀_mem : s₀ ∈ fib := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq o⟩
        have hrelq : rel.r (q • s₀) s₀ := ⟨q, rfl⟩
        have hqs₀_mem : q • s₀ ∈ fib := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Quotient.sound hrelq).trans (Quotient.out_eq o)⟩
        rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
        rw [ha] at hs₀_mem hqs₀_mem
        exact (Finset.mem_singleton.mp hqs₀_mem).trans (Finset.mem_singleton.mp hs₀_mem).symm
      set x := Quotient.out s₀.1
      have hQ_le : ∀ q : Q, x⁻¹ * q.1 * x ∈ C := by
        intro q
        have hq : q.1 • s₀.1 = s₀.1 := congr_arg Subtype.val (hfix q)
        have hmk : (QuotientGroup.mk x : G ⧸ C) = QuotientGroup.mk (q.1 * x) := by
          calc (QuotientGroup.mk x : G ⧸ C) = s₀.1 := quotientGroup_out_eq C _
            _ = q.1 • s₀.1 := hq.symm
            _ = q.1 • (QuotientGroup.mk x : G ⧸ C) := by rw [quotientGroup_out_eq C s₀.1]
            _ = QuotientGroup.mk (q.1 * x) := rfl
        simpa [mul_assoc] using QuotientGroup.eq.mp hmk
      let φ : Q →* C :=
        { toFun := fun q => ⟨x⁻¹ * q.1 * x, hQ_le q⟩
          map_one' := by ext; simp
          map_mul' := fun q₁ q₂ => by ext; simp [mul_assoc] }
      have hφ_inj : Function.Injective φ := by
        intro q₁ q₂ hEq
        have hv : x⁻¹ * q₁.1 * x = x⁻¹ * q₂.1 * x := congr_arg Subtype.val hEq
        have h1 : q₁.1 = q₂.1 := by
          calc q₁.1 = x * (x⁻¹ * q₁.1 * x) * x⁻¹ := by group
            _ = x * (x⁻¹ * q₂.1 * x) * x⁻¹ := by rw [hv]
            _ = q₂.1 := by group
        exact Subtype.ext h1
      exact hQnc (isCyclic_of_injective φ hφ_inj)
    have hp_dvd_fib : p ∣ fib.card := by
      obtain ⟨k, hk⟩ := hQp.exists_card_eq
      rw [hk] at hcard_dvd
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hcard_dvd
      rw [hj] at hcard_ne_one ⊢
      cases j with
      | zero => exact absurd rfl hcard_ne_one
      | succ j => exact ⟨p ^ j, by ring⟩
    rcases hp_dvd_fib with ⟨m, hm⟩
    refine ⟨(m : ℂ) * val s₀, ?_, ?_⟩
    · have hval_int : IsIntegral ℤ (val s₀) :=
        charRing_isIntegral (linearChar_mem_charRing μ) _
      exact IsIntegral.mul (isIntegral_natCast m) hval_int
    · rw [hm]; push_cast; ring
  have hsum_all : ∀ s : Finset (Quotient rel),
      ∃ γs : ℂ, IsIntegral ℤ γs ∧
        (∑ o ∈ s, ∑ x ∈ Finset.univ.filter (fun x : S => Quotient.mk rel x = o), val x) =
          (p : ℂ) * γs := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, isIntegral_zero, by simp⟩
    | insert a s ha ih =>
      rcases horbit_term a with ⟨γa, hγa, haEq⟩
      rcases ih with ⟨γs, hγs, hsEq⟩
      refine ⟨γa + γs, hγa.add hγs, ?_⟩
      rw [Finset.sum_insert ha, haEq, hsEq, mul_add]
  exact hsum_all Finset.univ

/-- If a noncyclic `p`-subgroup `Q ≤ G` centralizes `y : G`, then every `α ∈ I(G)` satisfies
`α y = p * γ` for some algebraic integer `γ` (`IsIntegral ℤ γ`). -/
lemma exists_isIntegral_mul_prime_of_noncyclic_pgroup_centralizing
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {Q : Subgroup G} (hQp : IsPGroup p Q) (hQnc : ¬ IsCyclic Q)
    {y : G} (hQy : ∀ q ∈ Q, q * y = y * q)
    {α : G → ℂ} (hα : α ∈ cyclicIndSubgroup G) :
    ∃ γ : ℂ, IsIntegral ℤ γ ∧ α y = (p : ℂ) * γ := by
  induction hα using AddSubgroup.closure_induction with
  | mem a ha =>
    rcases ha with ⟨C, hC, μ, rfl⟩
    exact indChar_linear_eq_prime_mul_isIntegral hp hQp hQnc hQy C hC μ
  | zero => exact ⟨0, isIntegral_zero, by simp⟩
  | add a b _ _ iha ihb =>
    rcases iha with ⟨γa, hγa, ha⟩
    rcases ihb with ⟨γb, hγb, hb⟩
    exact ⟨γa + γb, hγa.add hγb, by simp [ha, hb, mul_add]⟩
  | neg a _ iha =>
    rcases iha with ⟨γa, hγa, ha⟩
    exact ⟨-γa, hγa.neg, by simp [ha]⟩

/-- **Lemma 2.2(2)**: `HasLocalPropertyR G p → HasLocalConditionF G p`. -/
theorem hasLocalConditionF_of_hasLocalPropertyR {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hloc : HasLocalPropertyR G p) :
    HasLocalConditionF G p := by
  intro g hg hcop Q
  by_contra hQnc
  let Q_G : Subgroup G := Q.toSubgroup.map (Subgroup.centralizer ({g} : Set G)).subtype
  have hQ_iso : Q ≃* Q_G :=
    Subgroup.equivMapOfInjective Q.toSubgroup (Subgroup.centralizer ({g} : Set G)).subtype
      Subtype.coe_injective
  have hQG_p : IsPGroup p Q_G := IsPGroup.map Q.isPGroup' _
  have hQG_nc : ¬ IsCyclic Q_G := fun h =>
    hQnc (isCyclic_of_surjective hQ_iso.symm.toMonoidHom hQ_iso.symm.surjective)
  have hQG_cent : ∀ q ∈ Q_G, q * g = g * q := by
    rintro q ⟨⟨x, hx⟩, _, rfl⟩
    exact (Subgroup.mem_centralizer_iff.mp hx g rfl).symm
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  let w : G → ℂ := indChar (P : Subgroup G) (trivChar (P : Subgroup G))
  have hw_mem : w ∈ charRing G := indChar_mem_charRing (P : Subgroup G) (trivChar_mem_charRing (P : Subgroup G))
  rcases hloc w hw_mem with ⟨c, α, hα, β, hβ, hw_eq⟩
  have hw1 : w 1 = ((P : Subgroup G).index : ℂ) := by
    let _ : Fintype G := Fintype.ofFinite G
    have hPne : (Nat.card (P : Subgroup G) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hmul : (Nat.card (P : Subgroup G) : ℂ) * ((P : Subgroup G).index : ℂ) = (Nat.card G : ℂ) := by
      exact_mod_cast Subgroup.card_mul_index (P : Subgroup G)
    change (Nat.card (P : Subgroup G) : ℂ)⁻¹ *
      ∑ x : G, (if h : x⁻¹ * 1 * x ∈ (P : Subgroup G) then (1 : ℂ) else 0) = _
    simp only [mul_one, inv_mul_cancel, Subgroup.one_mem, ↓reduceDIte, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_eq_nat_card, ← hmul, ← mul_assoc, inv_mul_cancel₀ hPne, one_mul]
  have hwg : w g = 0 := by
    let _ : Fintype G := Fintype.ofFinite G
    change (Nat.card (P : Subgroup G) : ℂ)⁻¹ *
      ∑ x : G, (if h : x⁻¹ * g * x ∈ (P : Subgroup G) then (1 : ℂ) else 0) = 0
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun x _ => ?_
    have hnot : x⁻¹ * g * x ∉ (P : Subgroup G) := by
      intro hmem
      have hord_conj : orderOf (x⁻¹ * g * x) = orderOf g := orderOf_conj_eq g x
      have hord_dvd : orderOf (x⁻¹ * g * x) ∣ Nat.card (P : Subgroup G) := by
        have h1 : orderOf (⟨x⁻¹ * g * x, hmem⟩ : (P : Subgroup G)) ∣ Nat.card (P : Subgroup G) :=
          orderOf_dvd_iff_pow_eq_one.mpr (pow_natCard_eq_one (⟨x⁻¹ * g * x, hmem⟩ : (P : Subgroup G)))
        simpa [Subgroup.orderOf_coe] using h1
      rw [hord_conj] at hord_dvd
      obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
      rw [hk] at hord_dvd
      have hcop_pow : Nat.Coprime (orderOf g) (p ^ k) := hcop.pow_right k
      have hord1 : orderOf g = 1 :=
        Nat.eq_one_of_dvd_one (hcop_pow.dvd_of_dvd_mul_left (by simpa using hord_dvd))
      exact hg (orderOf_eq_one_iff.mp hord1)
    simp [hnot]
  obtain ⟨γ₁, hγ₁_int, hα₁⟩ := exists_isIntegral_mul_prime_of_noncyclic_pgroup_centralizing
    hp hQG_p hQG_nc (y := 1) (fun q _ => by simp) hα
  obtain ⟨γg, hγg_int, hαg⟩ := exists_isIntegral_mul_prime_of_noncyclic_pgroup_centralizing
    hp hQG_p hQG_nc hQG_cent hα
  have hdiff : (((P : Subgroup G).index : ℤ) : ℂ) =
      (p : ℂ) * (γ₁ - γg + β 1 - β g) := by
    have h1 := congr_fun hw_eq 1
    have h2 := congr_fun hw_eq g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, trivChar, Pi.one_apply, mul_one,
      hw1, hwg, hα₁, hαg] at h1 h2
    calc (((P : Subgroup G).index : ℤ) : ℂ)
        = ((P : Subgroup G).index : ℂ) - 0 := by simp
      _ = ((c : ℂ) + (p : ℂ) * γ₁ + (p : ℂ) * β 1) - ((c : ℂ) + (p : ℂ) * γg + (p : ℂ) * β g) := by
          rw [← h1, ← h2]
      _ = (p : ℂ) * (γ₁ - γg + β 1 - β g) := by ring
  have hint : IsIntegral ℤ (γ₁ - γg + β 1 - β g) :=
    ((hγ₁_int.sub hγg_int).add (charRing_isIntegral hβ 1)).sub (charRing_isIntegral hβ g)
  have hp_dvd : p ∣ (P : Subgroup G).index :=
    Int.natCast_dvd_natCast.mp (int_dvd_of_mul_isIntegral hp hint hdiff)
  exact P.not_dvd_index hp_dvd

end Lemma22Part2

/-! ## Section 5: Brauer's `p`-Local Induction Theorem and Lemma 2.2(1),(3) -/

section BrauerPLocalAndLemma22

/-- A subgroup `E ≤ G` is `p`-elementary if `E = ⟨c⟩ ⊔ Q` where `c` is a `p'`-element,
`Q` is a `p`-subgroup, and `c` centralizes `Q`. -/
def IsPElementary (G : Type*) [Group G] [Finite G] (p : ℕ) (E : Subgroup G) : Prop :=
  ∃ (c : G) (Q : Subgroup G),
    Nat.Coprime (orderOf c) p ∧ IsPGroup p Q ∧
    (∀ q ∈ Q, c * q = q * c) ∧ E = Subgroup.zpowers c ⊔ Q

/-- Additive subgroup of `G → ℂ` spanned by characters induced from `p`-elementary subgroups. -/
def pElemIndSubgroup (G : Type*) [Group G] [Finite G] (p : ℕ) : AddSubgroup (G → ℂ) :=
  AddSubgroup.closure
    {χ | ∃ (E : Subgroup G) (_ : IsPElementary G p E) (ψ : E → ℂ) (_ : ψ ∈ charRing E),
      χ = indChar E ψ}

lemma pElemIndSubgroup_le_charRing (G : Type*) [Group G] [Finite G] (p : ℕ) :
    pElemIndSubgroup G p ≤ charRing G := by
  rw [pElemIndSubgroup, AddSubgroup.closure_le]
  rintro _ ⟨E, _, ψ, hψ, rfl⟩
  exact indChar_mem_charRing E hψ

lemma cyclicIndSubgroup_le_pElemIndSubgroup (G : Type*) [Group G] [Finite G] (p : ℕ)
    (hp : p.Prime) :
    cyclicIndSubgroup G ≤ pElemIndSubgroup G p := by
  rw [cyclicIndSubgroup, AddSubgroup.closure_le]
  rintro _ ⟨C, hC, μ, rfl⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  set d := orderOf g.1
  set a := d.factorization p
  set r := d / p ^ a
  have hd_eq : p ^ a * r = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
  have hcop_pr : Nat.Coprime (p ^ a) r := (Nat.coprime_ordCompl hp (orderOf_pos g.1).ne').pow_left a
  let c : G := g.1 ^ (p ^ a)
  let Q : Subgroup G := Subgroup.zpowers (g.1 ^ r)
  have hc_cop : Nat.Coprime (orderOf c) p := by
    have h1 : orderOf c ∣ r :=
      orderOf_dvd_iff_pow_eq_one.mpr (by rw [← pow_mul, hd_eq, pow_orderOf_eq_one])
    exact (Nat.coprime_ordCompl hp (orderOf_pos g.1).ne').symm.coprime_dvd_left h1
  have hQ_p : IsPGroup p Q := by
    have : Fact p.Prime := ⟨hp⟩
    rw [IsPGroup.iff_card]
    have h1 : orderOf (g.1 ^ r) ∣ p ^ a :=
      orderOf_dvd_iff_pow_eq_one.mpr (by rw [← pow_mul, mul_comm, hd_eq, pow_orderOf_eq_one])
    rw [Nat.card_zpowers]
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp h1
    exact ⟨j, hj⟩
  have hcomm : ∀ q ∈ Q, c * q = q * c := by
    rintro q ⟨k, rfl⟩
    simp only [c, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1; ring
  have hC_eq : C = Subgroup.zpowers c ⊔ Q := by
    apply le_antisymm
    · intro x hx
      obtain ⟨k, hk⟩ := hg ⟨x, hx⟩
      dsimp only at hk
      have hxk : g.1 ^ k = x := congr_arg Subtype.val hk
      have hbez : (Nat.gcd (p ^ a) r : ℤ) =
          (p ^ a : ℤ) * Nat.gcdA (p ^ a) r + (r : ℤ) * Nat.gcdB (p ^ a) r :=
        Nat.gcd_eq_gcd_ab (p ^ a) r
      rw [hcop_pr.gcd_eq_one, Nat.cast_one] at hbez
      have hdecomp : x = (c ^ (Nat.gcdA (p ^ a) r * k)) * ((g.1 ^ r) ^ (Nat.gcdB (p ^ a) r * k)) := by
        rw [← hxk]
        simp only [c, ← zpow_natCast, ← zpow_mul, ← zpow_add]
        congr 1
        calc k = 1 * k := (one_mul k).symm
          _ = ((p ^ a : ℤ) * Nat.gcdA (p ^ a) r + (r : ℤ) * Nat.gcdB (p ^ a) r) * k := by rw [← hbez]
          _ = (p ^ a : ℤ) * (Nat.gcdA (p ^ a) r * k) + (r : ℤ) * (Nat.gcdB (p ^ a) r * k) := by ring
      rw [hdecomp]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right ⟨_, rfl⟩)
    · rw [sup_le_iff]
      exact ⟨Subgroup.zpowers_le.mpr (C.pow_mem g.2 _), Subgroup.zpowers_le.mpr (C.pow_mem g.2 _)⟩
  exact AddSubgroup.subset_closure ⟨C, ⟨c, Q, hc_cop, hQ_p, hcomm, hC_eq⟩, μ.toFunC,
    linearChar_mem_charRing μ, rfl⟩

/-- The cyclotomic subring `ℤ[ζ_n] ⊆ ℂ` generated by `ζ_n = exp(2πi / n)`. -/
private def cycloSubring (n : ℕ) : Subring ℂ :=
  Subring.closure {Complex.exp (2 * Real.pi * Complex.I / n)}

/-- Every element of `cycloSubring n` (`n ≠ 0`) is integral over `ℤ`. -/
private lemma cycloSubring_isIntegral {n : ℕ} (hn : n ≠ 0) {a : ℂ} (ha : a ∈ cycloSubring n) :
    IsIntegral ℤ a := by
  have hζ_pow : Complex.exp (2 * Real.pi * Complex.I / n) ^ n = 1 :=
    (Complex.isPrimitiveRoot_exp n hn).pow_eq_one
  have hζ_int : IsIntegral ℤ (Complex.exp (2 * Real.pi * Complex.I / n)) :=
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn, by simp [hζ_pow]⟩
  have hle : cycloSubring n ≤ (integralClosure ℤ ℂ).toSubring := by
    rw [cycloSubring, Subring.closure_le]
    rintro z rfl
    exact hζ_int
  exact hle ha

/-- Every element of `charRing G` takes values in `cycloSubring (Nat.card G)`. -/
private lemma charRing_eval_mem_cycloSubring {G : Type*} [Group G] [Finite G]
    {χ : G → ℂ} (hχ : χ ∈ charRing G) (g : G) :
    χ g ∈ cycloSubring (Nat.card G) := by
  let C : Subgroup G := Subgroup.zpowers g
  have hres : resChar C χ ∈ charRing C := resChar_mem_charRing C hχ
  have : IsMulCommutative C := inferInstance
  rw [charRing_eq_closure_linearChar_of_comm] at hres
  have hmem_all : ∀ f ∈ AddSubgroup.closure {χ | ∃ μ : LinearChar C, χ = μ.toFunC},
      f ⟨g, Subgroup.mem_zpowers g⟩ ∈ cycloSubring (Nat.card G) := by
    intro f hf
    induction hf using AddSubgroup.closure_induction with
    | mem a ha =>
      rcases ha with ⟨μ, rfl⟩
      have hpow : (μ ⟨g, Subgroup.mem_zpowers g⟩ : ℂ) ^ Nat.card G = 1 := by
        have h1 : (⟨g, Subgroup.mem_zpowers g⟩ : C) ^ Nat.card G = 1 := by
          ext; exact pow_natCard_eq_one g
        have h2 : μ ((⟨g, Subgroup.mem_zpowers g⟩ : C) ^ Nat.card G) = μ 1 := congr_arg μ h1
        rw [map_pow, map_one] at h2
        have h3 := congr_arg (fun u : ℂˣ => (u : ℂ)) h2
        simpa using h3
      have hprim := Complex.isPrimitiveRoot_exp (Nat.card G) Nat.card_pos.ne'
      have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
      obtain ⟨k, _, hk⟩ := hprim.eq_pow_of_pow_eq_one hpow
      change (μ ⟨g, Subgroup.mem_zpowers g⟩ : ℂ) ∈ cycloSubring (Nat.card G)
      rw [← hk]
      exact Subring.pow_mem (cycloSubring (Nat.card G)) (Subring.subset_closure rfl) k
    | zero => exact zero_mem (cycloSubring (Nat.card G))
    | add a b _ _ iha ihb => exact add_mem iha ihb
    | neg a _ iha => exact neg_mem iha
  exact hmem_all (resChar C χ) hres

/-- `cycloSubring n` (`n ≠ 0`) is finitely generated as a `ℤ`-module, and admits a `ℤ`-linear
retraction `π : cycloSubring n →+ ℤ` sending `1 ↦ 1`. -/
private lemma exists_retraction_cycloSubring {n : ℕ} (hn : n ≠ 0) :
    ∃ π : cycloSubring n →+ ℤ, π 1 = 1 := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ_pow : ζ ^ n = 1 := (Complex.isPrimitiveRoot_exp n hn).pow_eq_one
  have hζ_mem : ζ ∈ cycloSubring n := Subring.subset_closure rfl
  let gens : Set (cycloSubring n) := Set.range (fun k : Fin n => (⟨ζ, hζ_mem⟩ : cycloSubring n) ^ k.1)
  have hspan_top : Submodule.span ℤ gens = ⊤ := by
    let S : Subring ℂ :=
      { carrier := {z : ℂ | ∃ hz : z ∈ cycloSubring n, (⟨z, hz⟩ : cycloSubring n) ∈ Submodule.span ℤ gens}
        mul_mem' := by
          rintro a b ⟨ha, haS⟩ ⟨hb, hbS⟩
          refine ⟨mul_mem ha hb, ?_⟩
          have hmul_gen : ∀ (x : cycloSubring n), x ∈ Submodule.span ℤ gens →
              ∀ k : Fin n, x * (⟨ζ, hζ_mem⟩ : cycloSubring n) ^ k.1 ∈ Submodule.span ℤ gens := by
            intro x hx k
            induction hx using Submodule.span_induction with
            | mem y hy =>
              rcases hy with ⟨j, rfl⟩
              have hpow_mod : (⟨ζ, hζ_mem⟩ : cycloSubring n) ^ j.1 * (⟨ζ, hζ_mem⟩ : cycloSubring n) ^ k.1 =
                  (⟨ζ, hζ_mem⟩ : cycloSubring n) ^ ((j.1 + k.1) % n) := by
                apply Subtype.ext
                simp only [SubmonoidClass.coe_pow, ← pow_add]
                have hdiv : j.1 + k.1 = n * ((j.1 + k.1) / n) + (j.1 + k.1) % n :=
                  (Nat.div_add_mod (j.1 + k.1) n).symm
                conv_lhs => rw [hdiv, pow_add, pow_mul, hζ_pow, one_pow, one_mul]
              rw [hpow_mod]
              exact Submodule.subset_span ⟨⟨(j.1 + k.1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩, rfl⟩
            | zero => simp
            | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
            | smul r x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
          have hmul_all : ∀ (y : cycloSubring n), y ∈ Submodule.span ℤ gens →
              (⟨a, ha⟩ : cycloSubring n) * y ∈ Submodule.span ℤ gens := by
            intro y hy
            induction hy using Submodule.span_induction with
            | mem z hz =>
              rcases hz with ⟨k, rfl⟩
              exact hmul_gen ⟨a, ha⟩ haS k
            | zero => simp
            | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
            | smul r y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
          exact hmul_all ⟨b, hb⟩ hbS
        one_mem' := ⟨one_mem _, by
          have h0 : (1 : cycloSubring n) = (⟨ζ, hζ_mem⟩ : cycloSubring n) ^ (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n).1 := by
            simp
          change (1 : cycloSubring n) ∈ Submodule.span ℤ gens
          rw [h0]
          exact Submodule.subset_span ⟨⟨0, Nat.pos_of_ne_zero hn⟩, rfl⟩⟩
        add_mem' := by
          rintro a b ⟨ha, haS⟩ ⟨hb, hbS⟩
          exact ⟨add_mem ha hb, add_mem haS hbS⟩
        zero_mem' := ⟨zero_mem _, zero_mem _⟩
        neg_mem' := by
          rintro a ⟨ha, haS⟩
          exact ⟨neg_mem ha, neg_mem haS⟩ }
    have hζ_S : ζ ∈ S := by
      refine ⟨hζ_mem, ?_⟩
      by_cases hn1 : n = 1
      · subst hn1
        have hζ1 : ζ = 1 := by simpa using hζ_pow
        have h1 : (⟨ζ, hζ_mem⟩ : cycloSubring 1) = (⟨ζ, hζ_mem⟩ : cycloSubring 1) ^ (⟨0, Nat.one_pos⟩ : Fin 1).1 := by
          ext; simp [hζ1]
        rw [h1]
        exact Submodule.subset_span ⟨⟨0, Nat.one_pos⟩, rfl⟩
      · have h1lt : 1 < n := by omega
        have h1 : (⟨ζ, hζ_mem⟩ : cycloSubring n) = (⟨ζ, hζ_mem⟩ : cycloSubring n) ^ (⟨1, h1lt⟩ : Fin n).1 := by
          simp
        rw [h1]
        exact Submodule.subset_span ⟨⟨1, h1lt⟩, rfl⟩
    have hle : cycloSubring n ≤ S := by
      rw [cycloSubring, Subring.closure_le]
      rintro z rfl
      exact hζ_S
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    exact (hle hz).2
  have : Module.Finite ℤ (cycloSubring n) :=
    Module.finite_def.mpr ⟨Finset.univ.image (fun k : Fin n => (⟨ζ, hζ_mem⟩ : cycloSubring n) ^ k.1),
      by simpa [gens, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hspan_top⟩
  let L : Submodule ℤ (cycloSubring n) := Submodule.span ℤ {(1 : cycloSubring n)}
  have : Module.Finite ℤ (cycloSubring n ⧸ L) := inferInstance
  have : Module.IsTorsionFree ℤ (cycloSubring n ⧸ L) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r q hq
    induction q using Submodule.Quotient.induction_on with
    | H a =>
      by_cases hr : r = 0
      · exact Or.inl hr
      · right
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
        rw [Submodule.mem_span_singleton] at hq
        rcases hq with ⟨m, hm⟩
        have hC : (r : ℂ) * a.1 = (m : ℂ) := by
          have := congr_arg Subtype.val hm.symm
          simpa using this
        have hrC : (r : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr
        let qrat : ℚ := (m : ℚ) / (r : ℚ)
        have haq : a.1 = (qrat : ℂ) := by
          simp only [qrat, Rat.cast_div, Rat.cast_intCast]
          exact (eq_div_iff hrC).mpr (by rw [mul_comm]; exact hC)
        have haint : IsIntegral ℤ (qrat : ℂ) := by
          rw [← haq]; exact cycloSubring_isIntegral hn a.2
        obtain ⟨k, hk⟩ := exists_int_of_isIntegral_rat_complex haint
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
        refine ⟨k, ?_⟩
        apply Subtype.ext
        simpa [haq] using hk.symm
  let b := Module.Free.chooseBasis ℤ (cycloSubring n ⧸ L)
  let lift : Module.Free.ChooseBasisIndex ℤ (cycloSubring n ⧸ L) → cycloSubring n :=
    fun i => Quotient.out (b i)
  let s : (cycloSubring n ⧸ L) →ₗ[ℤ] cycloSubring n := b.constr ℤ lift
  have hsec : L.mkQ.comp s = LinearMap.id := by
    apply b.ext; intro i
    simp [s, lift]
  have hdiff_mem : ∀ a : cycloSubring n, a - s (L.mkQ a) ∈ L := by
    intro a
    rw [← Submodule.Quotient.mk_eq_zero]
    change L.mkQ (a - s (L.mkQ a)) = 0
    rw [map_sub]
    have : L.mkQ (s (L.mkQ a)) = L.mkQ a := LinearMap.congr_fun hsec (L.mkQ a)
    rw [this, sub_self]
  let coord : cycloSubring n → ℤ := fun a =>
    Classical.choose (Submodule.mem_span_singleton.mp (hdiff_mem a))
  have hcoord : ∀ a : cycloSubring n, coord a • (1 : cycloSubring n) = a - s (L.mkQ a) :=
    fun a => Classical.choose_spec (Submodule.mem_span_singleton.mp (hdiff_mem a))
  have hcoord_inj : ∀ k₁ k₂ : ℤ, k₁ • (1 : cycloSubring n) = k₂ • (1 : cycloSubring n) → k₁ = k₂ := by
    intro k₁ k₂ hEq
    have hC := congr_arg Subtype.val hEq
    have hC' : (k₁ : ℂ) = (k₂ : ℂ) := by simpa using hC
    exact Int.cast_injective hC'
  refine ⟨{
    toFun := coord
    map_zero' := hcoord_inj _ _ (by rw [hcoord 0]; simp)
    map_add' := fun a b => hcoord_inj _ _ (by
      rw [hcoord (a + b), add_smul, hcoord a, hcoord b, map_add, map_add]
      abel)
  }, ?_⟩
  apply hcoord_inj
  change coord 1 • (1 : cycloSubring n) = 1 • (1 : cycloSubring n)
  rw [hcoord 1]
  have h1L : L.mkQ 1 = 0 := by
    change Submodule.Quotient.mk (1 : cycloSubring n) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span rfl
  simp [h1L]

private lemma intCast_mem_subring (A : Subring ℂ) (k : ℤ) : (k : ℂ) ∈ A := by
  have h : k • (1 : ℂ) ∈ A := zsmul_mem (one_mem A) k
  rwa [zsmul_eq_mul, mul_one] at h

/-- `A`-span of `pElemIndSubgroup G p` inside `G → ℂ`. -/
private def pElemIndSubgroupA (G : Type*) [Group G] [Finite G] (p : ℕ) (A : Subring ℂ) :
    AddSubgroup (G → ℂ) :=
  AddSubgroup.closure {f | ∃ a ∈ A, ∃ χ ∈ pElemIndSubgroup G p, f = a • χ}

/-- `A`-span of `charRing G` inside `G → ℂ`. -/
private def charRingA (G : Type*) [Group G] [Finite G] (A : Subring ℂ) :
    AddSubgroup (G → ℂ) :=
  AddSubgroup.closure {f | ∃ a ∈ A, ∃ χ ∈ charRing G, f = a • χ}

private lemma smul_mem_pElemIndSubgroupA {G : Type*} [Group G] [Finite G] {p : ℕ} {A : Subring ℂ}
    {a : ℂ} (ha : a ∈ A) {f : G → ℂ} (hf : f ∈ pElemIndSubgroupA G p A) :
    a • f ∈ pElemIndSubgroupA G p A := by
  induction hf using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨b, hb, χ, hχ, rfl⟩
    rw [smul_smul]
    exact AddSubgroup.subset_closure ⟨a * b, mul_mem ha hb, χ, hχ, rfl⟩
  | zero => simp
  | add x y _ _ ihx ihy => rw [smul_add]; exact add_mem ihx ihy
  | neg x _ ihx => rw [smul_neg]; exact neg_mem ihx

private lemma pElemIndSubgroup_le_pElemIndSubgroupA {G : Type*} [Group G] [Finite G] (p : ℕ) (A : Subring ℂ) :
    pElemIndSubgroup G p ≤ pElemIndSubgroupA G p A := by
  intro χ hχ
  exact AddSubgroup.subset_closure ⟨1, one_mem A, χ, hχ, (one_smul ℂ χ).symm⟩

private lemma pElemIndSubgroupA_le_charRingA {G : Type*} [Group G] [Finite G] (p : ℕ) (A : Subring ℂ) :
    pElemIndSubgroupA G p A ≤ charRingA G A := by
  rw [pElemIndSubgroupA, AddSubgroup.closure_le]
  rintro _ ⟨a, ha, χ, hχ, rfl⟩
  exact AddSubgroup.subset_closure ⟨a, ha, χ, pElemIndSubgroup_le_charRing G p hχ, rfl⟩

private lemma charRingA_mul_mem {G : Type*} [Group G] [Finite G] {A : Subring ℂ}
    {f g : G → ℂ} (hf : f ∈ charRingA G A) (hg : g ∈ charRingA G A) :
    f * g ∈ charRingA G A := by
  induction hf using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, χ, hχ, rfl⟩
    induction hg using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨b, hb, ψ, hψ, rfl⟩
      have heq : (a • χ) * (b • ψ) = (a * b) • (χ * ψ) := by ext z; simp; ring
      rw [heq]
      exact AddSubgroup.subset_closure ⟨a * b, mul_mem ha hb, χ * ψ, charRing_mul_mem hχ hψ, rfl⟩
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
    | neg y _ ih => rw [mul_neg]; exact neg_mem ih
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
  | neg x _ ih => rw [neg_mul]; exact neg_mem ih

lemma pElemIndSubgroup_ideal {G : Type*} [Group G] [Finite G] {p : ℕ}
    {χ α : G → ℂ} (hχ : χ ∈ charRing G) (hα : α ∈ pElemIndSubgroup G p) :
    χ * α ∈ pElemIndSubgroup G p := by
  induction hα using AddSubgroup.closure_induction with
  | mem a ha =>
    rcases ha with ⟨E, hE, ψ, hψ, rfl⟩
    rw [mul_indChar E (charRing_conj hχ)]
    exact AddSubgroup.subset_closure ⟨E, hE, resChar E χ * ψ,
      charRing_mul_mem (resChar_mem_charRing E hχ) hψ, rfl⟩
  | zero => simp
  | add a b _ _ iha ihb => rw [mul_add]; exact add_mem iha ihb
  | neg a _ iha => rw [mul_neg]; exact neg_mem iha

private lemma pElemIndSubgroupA_ideal {G : Type*} [Group G] [Finite G] {p : ℕ} {A : Subring ℂ}
    {f g : G → ℂ} (hf : f ∈ charRingA G A) (hg : g ∈ pElemIndSubgroupA G p A) :
    f * g ∈ pElemIndSubgroupA G p A := by
  induction hf using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, χ, hχ, rfl⟩
    induction hg using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨b, hb, α, hα, rfl⟩
      have heq : (a • χ) * (b • α) = (a * b) • (χ * α) := by ext z; simp; ring
      rw [heq]
      exact AddSubgroup.subset_closure ⟨a * b, mul_mem ha hb, χ * α, pElemIndSubgroup_ideal hχ hα, rfl⟩
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
    | neg y _ ih => rw [mul_neg]; exact neg_mem ih
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
  | neg x _ ih => rw [neg_mul]; exact neg_mem ih

/-- **Descent from `A`-coefficients to `ℤ`-coefficients**: if `f ∈ charRing G` lies in
`pElemIndSubgroupA G p (cycloSubring |G|)`, then `f ∈ pElemIndSubgroup G p`. -/
private lemma mem_pElemIndSubgroup_of_mem_pElemIndSubgroupA {G : Type*} [Group G] [Finite G] {p : ℕ}
    {f : G → ℂ} (hf_R : f ∈ charRing G)
    (hf_A : f ∈ pElemIndSubgroupA G p (cycloSubring (Nat.card G))) :
    f ∈ pElemIndSubgroup G p := by
  set A := cycloSubring (Nat.card G)
  obtain ⟨π, hπ1⟩ := exists_retraction_cycloSubring (n := Nat.card G) Nat.card_pos.ne'
  let _ : Fintype {χ : G → ℂ // IsIrredChar G χ} := Fintype.ofFinite _
  have hinner_mem_A : ∀ g ∈ charRingA G A, ∀ ψ : {χ : G → ℂ // IsIrredChar G χ},
      charInner g ψ.1 ∈ A := by
    intro g hg ψ
    induction hg using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨a, ha, χ, hχ, rfl⟩
      rw [charInner_smul_left]
      obtain ⟨k, hk⟩ := exists_int_charInner_of_mem_charRing hχ ψ.2
      rw [hk]
      exact mul_mem ha (intCast_mem_subring A k)
    | zero => rw [charInner_zero_left]; exact zero_mem A
    | add x y _ _ ihx ihy => rw [charInner_add_left]; exact add_mem ihx ihy
    | neg x _ ihx => rw [charInner_neg_left]; exact neg_mem ihx
  have hproj_mem : ∀ g (hg : g ∈ pElemIndSubgroupA G p A),
      (∑ ψ : {χ : G → ℂ // IsIrredChar G χ},
        (π ⟨charInner g ψ.1, hinner_mem_A g (pElemIndSubgroupA_le_charRingA p A hg) ψ⟩ : ℂ) • ψ.1) ∈
        pElemIndSubgroup G p := by
    intro g hg
    induction hg using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨a, ha, χ, hχ, rfl⟩
      have hχR : χ ∈ charRing G := pElemIndSubgroup_le_charRing G p hχ
      have hsum_eq : (∑ ψ : {χ : G → ℂ // IsIrredChar G χ},
          (π ⟨charInner (a • χ) ψ.1,
            hinner_mem_A _ (AddSubgroup.subset_closure ⟨a, ha, χ, hχR, rfl⟩) ψ⟩ : ℂ) • ψ.1) =
          (π ⟨a, ha⟩ : ℂ) • χ := by
        have hterm : ∀ ψ : {χ : G → ℂ // IsIrredChar G χ},
            (π ⟨charInner (a • χ) ψ.1,
              hinner_mem_A _ (AddSubgroup.subset_closure ⟨a, ha, χ, hχR, rfl⟩) ψ⟩ : ℂ) • ψ.1 =
            (π ⟨a, ha⟩ : ℂ) • (charInner χ ψ.1 • ψ.1) := by
          intro ψ
          obtain ⟨k, hk⟩ := exists_int_charInner_of_mem_charRing hχR ψ.2
          have hsub : (⟨charInner (a • χ) ψ.1,
              hinner_mem_A _ (AddSubgroup.subset_closure ⟨a, ha, χ, hχR, rfl⟩) ψ⟩ : A) =
              k • (⟨a, ha⟩ : A) := by
            apply Subtype.ext
            change charInner (a • χ) ψ.1 = (k • (⟨a, ha⟩ : A)).1
            rw [charInner_smul_left, hk]
            simp [mul_comm]
          rw [hsub, map_zsmul, hk]
          simp [smul_smul, mul_comm]
        simp_rw [hterm, ← Finset.smul_sum]
        rw [← classFunction_fourier_expansion (charRing_conj hχR)]
      rw [hsum_eq]
      exact intCast_smul_mem hχ (π ⟨a, ha⟩)
    | zero =>
      have h0 : (∑ ψ : {χ : G → ℂ // IsIrredChar G χ},
          (π ⟨charInner (0 : G → ℂ) ψ.1,
            hinner_mem_A _ (zero_mem _) ψ⟩ : ℂ) • ψ.1) = 0 := by
        refine Finset.sum_eq_zero fun ψ _ => ?_
        have hsub : (⟨charInner (0 : G → ℂ) ψ.1, hinner_mem_A _ (zero_mem _) ψ⟩ : A) = 0 := by
          ext; exact charInner_zero_left ψ.1
        rw [hsub, map_zero]; simp
      rw [h0]; exact zero_mem _
    | add x y hx hy ihx ihy =>
      have hadd : (∑ ψ : {χ : G → ℂ // IsIrredChar G χ},
          (π ⟨charInner (x + y) ψ.1,
            hinner_mem_A _ (pElemIndSubgroupA_le_charRingA p A (add_mem hx hy)) ψ⟩ : ℂ) • ψ.1) =
          (∑ ψ : {χ : G → ℂ // IsIrredChar G χ},
            (π ⟨charInner x ψ.1,
              hinner_mem_A _ (pElemIndSubgroupA_le_charRingA p A hx) ψ⟩ : ℂ) • ψ.1) +
          (∑ ψ : {χ : G → ℂ // IsIrredChar G χ},
            (π ⟨charInner y ψ.1,
              hinner_mem_A _ (pElemIndSubgroupA_le_charRingA p A hy) ψ⟩ : ℂ) • ψ.1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        have hsub : (⟨charInner (x + y) ψ.1,
            hinner_mem_A _ (pElemIndSubgroupA_le_charRingA p A (add_mem hx hy)) ψ⟩ : A) =
            ⟨charInner x ψ.1, hinner_mem_A _ (pElemIndSubgroupA_le_charRingA p A hx) ψ⟩ +
            ⟨charInner y ψ.1, hinner_mem_A _ (pElemIndSubgroupA_le_charRingA p A hy) ψ⟩ := by
          ext; exact charInner_add_left x y ψ.1
        rw [hsub, map_add, Int.cast_add, add_smul]
      rw [hadd]; exact add_mem ihx ihy
    | neg x hx ihx =>
      have hneg : (∑ ψ : {χ : G → ℂ // IsIrredChar G χ},
          (π ⟨charInner (-x) ψ.1,
            hinner_mem_A _ (pElemIndSubgroupA_le_charRingA p A (neg_mem hx)) ψ⟩ : ℂ) • ψ.1) =
          -(∑ ψ : {χ : G → ℂ // IsIrredChar G χ},
            (π ⟨charInner x ψ.1,
              hinner_mem_A _ (pElemIndSubgroupA_le_charRingA p A hx) ψ⟩ : ℂ) • ψ.1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        have hsub : (⟨charInner (-x) ψ.1,
            hinner_mem_A _ (pElemIndSubgroupA_le_charRingA p A (neg_mem hx)) ψ⟩ : A) =
            -⟨charInner x ψ.1, hinner_mem_A _ (pElemIndSubgroupA_le_charRingA p A hx) ψ⟩ := by
          ext; exact charInner_neg_left x ψ.1
        rw [hsub, map_neg, Int.cast_neg, neg_smul]
      rw [hneg]; exact neg_mem ihx
  have hproj_f : (∑ ψ : {χ : G → ℂ // IsIrredChar G χ},
      (π ⟨charInner f ψ.1, hinner_mem_A f (pElemIndSubgroupA_le_charRingA p A hf_A) ψ⟩ : ℂ) • ψ.1) = f := by
    have hterm : ∀ ψ : {χ : G → ℂ // IsIrredChar G χ},
        (π ⟨charInner f ψ.1, hinner_mem_A f (pElemIndSubgroupA_le_charRingA p A hf_A) ψ⟩ : ℂ) • ψ.1 =
        charInner f ψ.1 • ψ.1 := by
      intro ψ
      obtain ⟨k, hk⟩ := exists_int_charInner_of_mem_charRing hf_R ψ.2
      have hsub : (⟨charInner f ψ.1, hinner_mem_A f (pElemIndSubgroupA_le_charRingA p A hf_A) ψ⟩ : A) =
          k • (1 : A) := by
        ext; simpa using hk
      rw [hsub, map_zsmul, hπ1, hk]
      simp
    simp_rw [hterm]
    exact (classFunction_fourier_expansion (charRing_conj hf_R)).symm
  rw [← hproj_f]
  exact hproj_mem f hf_A

/-- Decomposition of `x : G` into its unique commuting `p'`-part and `p`-part. -/
lemma exists_unique_pPart_decomp {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (x : G) :
    ∃! ab : G × G, ab.1 * ab.2 = x ∧ ab.1 * ab.2 = ab.2 * ab.1 ∧
      Nat.Coprime (orderOf ab.1) p ∧ IsPElement p ab.2 := by
  set d := orderOf x
  set a := d.factorization p
  set r := d / p ^ a
  have hd_eq : p ^ a * r = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
  have hdZ : (p ^ a : ℤ) * (r : ℤ) = (d : ℤ) := by exact_mod_cast hd_eq
  have hcop_pr : Nat.Coprime (p ^ a) r := (Nat.coprime_ordCompl hp (orderOf_pos x).ne').pow_left a
  have hbez : (1 : ℤ) = (p ^ a : ℤ) * Nat.gcdA (p ^ a) r + (r : ℤ) * Nat.gcdB (p ^ a) r := by
    simpa [hcop_pr.gcd_eq_one] using Nat.gcd_eq_gcd_ab (p ^ a) r
  let x1 : G := x ^ ((p ^ a : ℤ) * Nat.gcdA (p ^ a) r)
  let x2 : G := x ^ ((r : ℤ) * Nat.gcdB (p ^ a) r)
  have hmul : x1 * x2 = x := by
    simp only [x1, x2, ← zpow_add, ← hbez, zpow_one]
  have hcomm : x1 * x2 = x2 * x1 := by
    simp only [x1, x2, ← zpow_add]; congr 1; ring
  have hcop1 : Nat.Coprime (orderOf x1) p := by
    have hpow : x1 ^ r = 1 := by
      simp only [x1, ← zpow_natCast, ← zpow_mul]
      have heq : (p ^ a : ℤ) * Nat.gcdA (p ^ a) r * (r : ℤ) = (d : ℤ) * Nat.gcdA (p ^ a) r := by
        rw [← hdZ]; ring
      rw [heq, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    exact (Nat.coprime_ordCompl hp (orderOf_pos x).ne').symm.coprime_dvd_left
      (orderOf_dvd_iff_pow_eq_one.mpr hpow)
  have hp2 : IsPElement p x2 := by
    have hpow : x2 ^ (p ^ a) = 1 := by
      simp only [x2, ← zpow_natCast, ← zpow_mul]
      have heq : (r : ℤ) * Nat.gcdB (p ^ a) r * ((p ^ a : ℕ) : ℤ) = (d : ℤ) * Nat.gcdB (p ^ a) r := by
        have hdZ' : ((p ^ a : ℕ) : ℤ) * (r : ℤ) = (d : ℤ) := by exact_mod_cast hd_eq
        rw [← hdZ']; ring
      rw [heq, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_iff_pow_eq_one.mpr hpow)
    exact ⟨j, hj⟩
  refine ⟨(x1, x2), ⟨hmul, hcomm, hcop1, hp2⟩, ?_⟩
  rintro ⟨y1, y2⟩ ⟨hymul, hycomm, hycop, ⟨k, hk⟩⟩
  have hy1_x : Commute y1 x := by
    change y1 * x = x * y1
    rw [← hymul, mul_assoc, hycomm, ← mul_assoc]
  have hy2_x : Commute y2 x := by
    change y2 * x = x * y2
    rw [← hymul, ← mul_assoc, ← hycomm, mul_assoc]
  have hcy1 : Commute y1 x1⁻¹ := (hy1_x.zpow_right _).inv_right
  have hcy2 : Commute x2 y2⁻¹ := ((hy2_x.zpow_right _).symm).inv_right
  have hx1_y2 : x1 * y2 = y2 * x1 := (hy2_x.zpow_right _).symm
  have hrel : y1 * x1⁻¹ = x2 * y2⁻¹ := by
    have h1 : y1 * y2 = x1 * x2 := hymul.trans hmul.symm
    have hinv_comm : y2⁻¹ * x1⁻¹ = x1⁻¹ * y2⁻¹ := by
      have := congr_arg Inv.inv hx1_y2
      simpa [mul_inv_rev] using this
    calc y1 * x1⁻¹ = (y1 * y2) * (y2⁻¹ * x1⁻¹) := by group
      _ = (x1 * x2) * (x1⁻¹ * y2⁻¹) := by rw [h1, hinv_comm]
      _ = (x1 * x2 * x1⁻¹) * y2⁻¹ := by group
      _ = x2 * y2⁻¹ := by
          have : x1 * x2 * x1⁻¹ = x2 := by rw [hcomm]; group
          rw [this]
  have hord_cop : Nat.Coprime (orderOf (y1 * x1⁻¹)) p := by
    have hdvd : orderOf (y1 * x1⁻¹) ∣ orderOf y1 * orderOf x1⁻¹ := hcy1.orderOf_mul_dvd_mul_orderOf
    rw [orderOf_inv] at hdvd
    exact (hycop.mul_left hcop1).coprime_dvd_left hdvd
  have hord_p : IsPElement p (x2 * y2⁻¹) := by
    rcases hp2 with ⟨k2, hk2⟩
    have hdvd : orderOf (x2 * y2⁻¹) ∣ orderOf x2 * orderOf y2⁻¹ := hcy2.orderOf_mul_dvd_mul_orderOf
    rw [orderOf_inv, hk2, hk, ← pow_add] at hdvd
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    exact ⟨j, hj⟩
  rcases hord_p with ⟨j, hj⟩
  rw [← hrel] at hj
  rw [hj] at hord_cop
  have hj0 : j = 0 := by
    cases j with
    | zero => rfl
    | succ j =>
      exfalso
      have hdvd : p ∣ p ^ (j + 1) := dvd_pow_self p (Nat.succ_ne_zero j)
      have h1 : p ∣ 1 := Nat.dvd_gcd hdvd dvd_rfl |>.trans (by rw [hord_cop.gcd_eq_one])
      exact hp.not_dvd_one h1
  rw [hj0, pow_zero] at hj
  have hz1 : y1 * x1⁻¹ = 1 := orderOf_eq_one_iff.mp hj
  have hy1_eq : y1 = x1 := mul_inv_eq_one.mp hz1
  have hy2_eq : y2 = x2 := by
    have : x2 * y2⁻¹ = 1 := hrel.symm.trans hz1
    exact (mul_inv_eq_one.mp this).symm
  exact Prod.ext hy1_eq hy2_eq

/-- The `p'`-part of `x : G` (`Nat.Coprime (orderOf (pRegPart hp x)) p`). -/
def pRegPart {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (x : G) : G :=
  (Classical.choose (exists_unique_pPart_decomp hp x)).1

/-- The `p`-part of `x : G` (`IsPElement p (pSingPart hp x)`). -/
def pSingPart {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (x : G) : G :=
  (Classical.choose (exists_unique_pPart_decomp hp x)).2

lemma pPart_decomp_spec {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (x : G) :
    pRegPart hp x * pSingPart hp x = x ∧
    pRegPart hp x * pSingPart hp x = pSingPart hp x * pRegPart hp x ∧
    Nat.Coprime (orderOf (pRegPart hp x)) p ∧
    IsPElement p (pSingPart hp x) :=
  (Classical.choose_spec (exists_unique_pPart_decomp hp x)).1

lemma pPart_decomp_eq {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) {x a b : G}
    (hmul : a * b = x) (hcomm : a * b = b * a)
    (hcop : Nat.Coprime (orderOf a) p) (hp_b : IsPElement p b) :
    pRegPart hp x = a ∧ pSingPart hp x = b := by
  have huniq := (Classical.choose_spec (exists_unique_pPart_decomp hp x)).2
  have hEq : (a, b) = Classical.choose (exists_unique_pPart_decomp hp x) :=
    huniq (a, b) ⟨hmul, hcomm, hcop, hp_b⟩
  exact ⟨(congr_arg Prod.fst hEq).symm, (congr_arg Prod.snd hEq).symm⟩

lemma pPart_decomp_conj {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (x z : G) :
    pRegPart hp (z⁻¹ * x * z) = z⁻¹ * pRegPart hp x * z ∧
    pSingPart hp (z⁻¹ * x * z) = z⁻¹ * pSingPart hp x * z := by
  rcases pPart_decomp_spec hp x with ⟨hmul, hcomm, hcop, ⟨k, hk⟩⟩
  refine pPart_decomp_eq hp ?_ ?_ ?_ ?_
  · calc (z⁻¹ * pRegPart hp x * z) * (z⁻¹ * pSingPart hp x * z)
        = z⁻¹ * (pRegPart hp x * pSingPart hp x) * z := by group
      _ = z⁻¹ * x * z := by rw [hmul]
  · calc (z⁻¹ * pRegPart hp x * z) * (z⁻¹ * pSingPart hp x * z)
        = z⁻¹ * (pRegPart hp x * pSingPart hp x) * z := by group
      _ = z⁻¹ * (pSingPart hp x * pRegPart hp x) * z := by rw [hcomm]
      _ = (z⁻¹ * pSingPart hp x * z) * (z⁻¹ * pRegPart hp x * z) := by group
  · rw [orderOf_conj_eq]; exact hcop
  · exact ⟨k, by rw [orderOf_conj_eq]; exact hk⟩

/-- Finiteness of `LinearChar C` for a finite cyclic group `C`. -/
lemma finite_linearChar_of_isCyclic (C : Type*) [Group C] [Finite C] [IsCyclic C] :
    Finite (LinearChar C) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  let f : LinearChar C → {z : ℂ // z ^ Nat.card C = 1} := fun μ =>
    ⟨(μ g : ℂ), by
      have h1 : g ^ Nat.card C = 1 := pow_natCard_eq_one g
      have h2 : μ (g ^ Nat.card C) = μ 1 := congr_arg μ h1
      rw [map_pow, map_one] at h2
      have h3 := congr_arg (fun u : ℂˣ => (u : ℂ)) h2
      simpa using h3⟩
  have hfinj : Function.Injective f := by
    intro μ₁ μ₂ hEq
    ext x
    obtain ⟨k, hk⟩ := hg x
    dsimp only at hk
    rw [← hk]
    have hgU : μ₁ g = μ₂ g := Units.ext (congr_arg Subtype.val hEq)
    simp [map_zpow, hgU]
  have : Finite {z : ℂ // z ^ Nat.card C = 1} := by
    have hprim := Complex.isPrimitiveRoot_exp (Nat.card C) Nat.card_pos.ne'
    have : NeZero (Nat.card C) := ⟨Nat.card_pos.ne'⟩
    let ζC := Complex.exp (2 * Real.pi * Complex.I / Nat.card C)
    have hζC : ζC ^ Nat.card C = 1 := hprim.pow_eq_one
    let e : Fin (Nat.card C) → {z : ℂ // z ^ Nat.card C = 1} := fun k =>
      ⟨ζC ^ k.1, by rw [← pow_mul, mul_comm, pow_mul, hζC, one_pow]⟩
    exact Finite.of_surjective e fun ⟨z, hz⟩ => by
      obtain ⟨k, hk, hzk⟩ := hprim.eq_pow_of_pow_eq_one hz
      exact ⟨⟨k, hk⟩, Subtype.ext hzk⟩
  exact Finite.of_injective f hfinj

/-- Orthogonality of linear characters on a finite cyclic group `C`:
`∑ μ : LinearChar C, ((μ c₀)⁻¹ : ℂ) * μ c = if c = c₀ then |C| else 0`. -/
lemma linearChar_cyclic_orthogonality {C : Type*} [Group C] [Finite C] [IsCyclic C] (c₀ c : C) :
    haveI : Finite (LinearChar C) := finite_linearChar_of_isCyclic C
    letI : Fintype (LinearChar C) := Fintype.ofFinite _
    (∑ μ : LinearChar C, (((μ c₀)⁻¹ : ℂˣ) : ℂ) * μ.toFunC c) =
      if c = c₀ then (Nat.card C : ℂ) else 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  set n := Nat.card C
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have : NeZero n := ⟨hn⟩
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  have hord_g : orderOf g = n := by
    have hz : Subgroup.zpowers g = ⊤ := by rw [eq_top_iff]; intro x _; exact hg x
    rw [← Nat.card_zpowers, hz, natCard_top_subgroup]
  have hζ_pow_mul : ∀ (k : ℕ) (q : ℤ), (ζ ^ k) ^ ((n : ℤ) * q) = 1 := by
    intro k q
    rw [← zpow_natCast, ← zpow_mul, mul_left_comm, zpow_mul, zpow_natCast, hprim.pow_eq_one, one_zpow]
  have hζ_ne : ζ ≠ 0 := hprim.ne_zero hn
  let uOf : Fin n → ℂˣ := fun k =>
    Units.mk (ζ ^ k.1) (ζ ^ (n - k.1))
      (by rw [← pow_add, Nat.add_sub_of_le k.2.le, hprim.pow_eq_one])
      (by rw [← pow_add, Nat.sub_add_cancel k.2.le, hprim.pow_eq_one])
  have huOf_val : ∀ k : Fin n, (uOf k : ℂ) = ζ ^ k.1 := fun _ => rfl
  let μOf : Fin n → LinearChar C := fun k =>
    { toFun := fun x => (uOf k) ^ (Classical.choose (hg x))
      map_one' := by
        have hm : g ^ Classical.choose (hg 1) = 1 := Classical.choose_spec (hg 1)
        have hdvd : (n : ℤ) ∣ Classical.choose (hg 1) := by
          rw [← hord_g]; exact orderOf_dvd_iff_zpow_eq_one.mpr hm
        rcases hdvd with ⟨q, hq⟩
        apply Units.ext
        rw [Units.val_zpow_eq_zpow_val, huOf_val, Units.val_one, hq, hζ_pow_mul]
      map_mul' := fun x y => by
        have hx : g ^ Classical.choose (hg x) = x := Classical.choose_spec (hg x)
        have hy : g ^ Classical.choose (hg y) = y := Classical.choose_spec (hg y)
        have hxy : g ^ Classical.choose (hg (x * y)) = x * y := Classical.choose_spec (hg (x * y))
        have hdiff : g ^ (Classical.choose (hg (x * y)) - (Classical.choose (hg x) + Classical.choose (hg y))) = 1 := by
          rw [zpow_sub, zpow_add, hx, hy, hxy, mul_inv_cancel]
        have hdvd : (n : ℤ) ∣ Classical.choose (hg (x * y)) - (Classical.choose (hg x) + Classical.choose (hg y)) := by
          rw [← hord_g]; exact orderOf_dvd_iff_zpow_eq_one.mpr hdiff
        rcases hdvd with ⟨q, hq⟩
        have heq : Classical.choose (hg (x * y)) = Classical.choose (hg x) + Classical.choose (hg y) + (n : ℤ) * q := by
          linarith
        apply Units.ext
        rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
          Units.val_zpow_eq_zpow_val, huOf_val, heq,
          zpow_add₀ (pow_ne_zero k.1 hζ_ne), zpow_add₀ (pow_ne_zero k.1 hζ_ne),
          hζ_pow_mul, mul_one] }
  have hμOf_apply : ∀ (k : Fin n) (m : ℤ), (μOf k (g ^ m) : ℂ) = (ζ ^ k.1) ^ m := by
    intro k m
    have hm : g ^ Classical.choose (hg (g ^ m)) = g ^ m := Classical.choose_spec (hg (g ^ m))
    have hdiff : g ^ (Classical.choose (hg (g ^ m)) - m) = 1 := by
      rw [zpow_sub, hm, mul_inv_cancel]
    have hdvd : (n : ℤ) ∣ Classical.choose (hg (g ^ m)) - m := by
      rw [← hord_g]; exact orderOf_dvd_iff_zpow_eq_one.mpr hdiff
    rcases hdvd with ⟨q, hq⟩
    have heq : Classical.choose (hg (g ^ m)) = m + (n : ℤ) * q := by linarith
    change ((uOf k ^ Classical.choose (hg (g ^ m)) : ℂˣ) : ℂ) = (ζ ^ k.1) ^ m
    rw [Units.val_zpow_eq_zpow_val, huOf_val, heq, zpow_add₀ (pow_ne_zero k.1 hζ_ne),
      hζ_pow_mul, mul_one]
  have hμOf_bij : Function.Bijective μOf := by
    constructor
    · intro k₁ k₂ hEq
      have h1 : (μOf k₁ (g ^ (1 : ℤ)) : ℂ) = (μOf k₂ (g ^ (1 : ℤ)) : ℂ) := by rw [hEq]
      rw [hμOf_apply, hμOf_apply, zpow_one, zpow_one] at h1
      exact Fin.ext (hprim.injOn_pow (Finset.mem_range.mpr k₁.2) (Finset.mem_range.mpr k₂.2) h1)
    · intro μ
      have hpow : (μ g : ℂ) ^ n = 1 := by
        have h1 : g ^ n = 1 := pow_natCard_eq_one g
        have h2 : μ (g ^ n) = μ 1 := congr_arg μ h1
        rw [map_pow, map_one] at h2
        have h3 := congr_arg (fun u : ℂˣ => (u : ℂ)) h2
        simpa using h3
      obtain ⟨k, hk, hzk⟩ := hprim.eq_pow_of_pow_eq_one hpow
      refine ⟨⟨k, hk⟩, ?_⟩
      ext x
      obtain ⟨m, hm⟩ := hg x
      dsimp only at hm
      rw [← hm]
      have h1 : (μOf ⟨k, hk⟩ (g ^ m) : ℂ) = (ζ ^ k) ^ m := hμOf_apply ⟨k, hk⟩ m
      have h2 : (μ (g ^ m) : ℂ) = (μ g : ℂ) ^ m := by simp [map_zpow]
      rw [h1, h2, hzk]
  let e : Fin n ≃ LinearChar C := Equiv.ofBijective μOf hμOf_bij
  have : Finite (LinearChar C) := finite_linearChar_of_isCyclic C
  let _ : Fintype (LinearChar C) := Fintype.ofFinite _
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  obtain ⟨m₀, hm₀⟩ := hg c₀
  obtain ⟨m, hm⟩ := hg c
  dsimp only at hm₀ hm
  rw [← hm₀, ← hm]
  have hterm : ∀ k : Fin n, (((e k (g ^ m₀))⁻¹ : ℂˣ) : ℂ) * (e k).toFunC (g ^ m) =
      (ζ ^ (m - m₀)) ^ k.1 := by
    intro k
    have h1 : ((e k (g ^ m₀)) : ℂ) = (ζ ^ k.1) ^ m₀ := hμOf_apply k m₀
    have h2 : ((e k (g ^ m)) : ℂ) = (ζ ^ k.1) ^ m := hμOf_apply k m
    change (((e k (g ^ m₀))⁻¹ : ℂˣ) : ℂ) * ((e k (g ^ m)) : ℂ) = (ζ ^ (m - m₀)) ^ k.1
    rw [Units.val_inv_eq_inv_val, h1, h2, ← zpow_neg, ← zpow_add₀ (pow_ne_zero k.1 hζ_ne),
      ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
    congr 1; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => (ζ ^ (m - m₀)) ^ k) n]
  by_cases hEq : g ^ m = g ^ m₀
  · simp only [hEq, ↓reduceIte]
    have h1 : g ^ (m - m₀) = 1 := by rw [zpow_sub, hEq, mul_inv_cancel]
    have hdvd : (n : ℤ) ∣ (m - m₀) := by rw [← hord_g]; exact orderOf_dvd_iff_zpow_eq_one.mpr h1
    rcases hdvd with ⟨q, hq⟩
    have hζ1 : ζ ^ (m - m₀) = 1 := by rw [hq, zpow_mul, zpow_natCast, hprim.pow_eq_one, one_zpow]
    simp [hζ1]
  · simp only [hEq, ↓reduceIte]
    have hne : ζ ^ (m - m₀) ≠ 1 := by
      intro hζ1
      have hmod : (m - m₀) = (n : ℤ) * ((m - m₀) / n) + ((m - m₀) % n) :=
        (Int.mul_ediv_add_emod (m - m₀) n).symm
      set r := ((m - m₀) % n).toNat
      have hr_nonneg : 0 ≤ (m - m₀) % n := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hn)
      have hr_eq : (r : ℤ) = (m - m₀) % n := Int.toNat_of_nonneg hr_nonneg
      have hr_lt : r < n := by
        have := Int.emod_lt_of_pos (m - m₀) (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hn))
        omega
      have hζr : ζ ^ r = 1 := by
        rw [← zpow_natCast, hr_eq]
        have : ζ ^ (m - m₀) = ζ ^ ((m - m₀) % n) := by
          conv_lhs => rw [hmod, zpow_add₀ hζ_ne, zpow_mul, zpow_natCast, hprim.pow_eq_one, one_zpow, one_mul]
        exact this.symm.trans hζ1
      have hr0 : r = 0 :=
        hprim.injOn_pow (Finset.mem_range.mpr hr_lt) (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))
          (by simpa using hζr)
      have hdvd : (n : ℤ) ∣ m - m₀ := ⟨(m - m₀) / n, by omega⟩
      have hg1 : g ^ (m - m₀) = 1 := orderOf_dvd_iff_zpow_eq_one.mp (by rwa [hord_g])
      apply hEq
      calc g ^ m = g ^ (m - m₀) * g ^ m₀ := by rw [← zpow_add]; ring_nf
        _ = g ^ m₀ := by rw [hg1, one_mul]
    have hgeom : (ζ ^ (m - m₀) - 1) * ∑ k ∈ Finset.range n, (ζ ^ (m - m₀)) ^ k =
        (ζ ^ (m - m₀)) ^ n - 1 := by
      rw [mul_comm, geom_sum_mul]
    have hpow_n : (ζ ^ (m - m₀)) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hprim.pow_eq_one, one_zpow]
    rw [hpow_n, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne)

/-- Helper for Brauer's theorem: build the `p`-elementary class function `ψ_g` for a single
`p'`-element `g : G`. -/
private lemma brauer_single_pReg_classFun {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (g : G) (hg_cop : Nat.Coprime (orderOf g) p) :
    ∃ (n_g : ℕ) (ψ_g : G → ℂ),
      ¬ p ∣ n_g ∧
      ψ_g ∈ pElemIndSubgroupA G p (cycloSubring (Nat.card G)) ∧
      (∀ x : G, (∀ z : G, z⁻¹ * pRegPart hp x * z ≠ g) → ψ_g x = 0) ∧
      (∀ x : G, (∃ z : G, z⁻¹ * pRegPart hp x * z = g) →
        ∃ m : ℕ, ψ_g x = (m : ℂ) ∧ m ≡ n_g [MOD p]) := by
  let _ : Fintype G := Fintype.ofFinite G
  have : Fact p.Prime := ⟨hp⟩
  set A := cycloSubring (Nat.card G)
  let CG : Subgroup G := Subgroup.centralizer ({g} : Set G)
  obtain ⟨Qg⟩ := (inferInstance : Nonempty (Sylow p CG))
  let Q : Subgroup G := Qg.toSubgroup.map CG.subtype
  have hQp : IsPGroup p Q := IsPGroup.map Qg.isPGroup' _
  have hQcomm : ∀ q ∈ Q, g * q = q * g := by
    rintro q ⟨⟨x, hx⟩, _, rfl⟩
    exact Subgroup.mem_centralizer_iff.mp hx g rfl
  let C : Subgroup G := Subgroup.zpowers g
  let E : Subgroup G := C ⊔ Q
  have hE_elem : IsPElementary G p E := ⟨g, Q, hg_cop, hQp, hQcomm, rfl⟩
  have hCQ : ∀ c ∈ C, ∀ q ∈ Q, c * q = q * c := fun c hc q hq => by
    rcases hc with ⟨k, rfl⟩
    exact Commute.zpow_left (hQcomm q hq) k
  have hE_decomp : ∀ y : E, pRegPart hp y.1 ∈ C ∧ pSingPart hp y.1 ∈ Q := by
    rintro ⟨y, hy⟩
    have hy_prod : ∃ c ∈ C, ∃ q ∈ Q, y = c * q := by
      have hsub : C ⊔ Q ≤
          { carrier := {z : G | ∃ c ∈ C, ∃ q ∈ Q, z = c * q}
            one_mem' := ⟨1, C.one_mem, 1, Q.one_mem, by simp⟩
            mul_mem' := by
              rintro _ _ ⟨c₁, hc₁, q₁, hq₁, rfl⟩ ⟨c₂, hc₂, q₂, hq₂, rfl⟩
              refine ⟨c₁ * c₂, C.mul_mem hc₁ hc₂, q₁ * q₂, Q.mul_mem hq₁ hq₂, ?_⟩
              calc c₁ * q₁ * (c₂ * q₂) = c₁ * (q₁ * c₂) * q₂ := by group
                _ = c₁ * (c₂ * q₁) * q₂ := by rw [← hCQ c₂ hc₂ q₁ hq₁]
                _ = c₁ * c₂ * (q₁ * q₂) := by group
            inv_mem' := by
              rintro _ ⟨c, hc, q, hq, rfl⟩
              refine ⟨c⁻¹, C.inv_mem hc, q⁻¹, Q.inv_mem hq, ?_⟩
              rw [mul_inv_rev, ← hCQ c⁻¹ (C.inv_mem hc) q⁻¹ (Q.inv_mem hq)] } := by
        rw [sup_le_iff]
        exact ⟨fun c hc => ⟨c, hc, 1, Q.one_mem, by simp⟩,
          fun q hq => ⟨1, C.one_mem, q, hq, by simp⟩⟩
      exact hsub hy
    rcases hy_prod with ⟨c, hc, q, hq, rfl⟩
    have hc_cop : Nat.Coprime (orderOf c) p := by
      rcases hc with ⟨k, rfl⟩
      have hdvd : orderOf (g ^ k) ∣ orderOf g :=
        orderOf_dvd_iff_pow_eq_one.mpr (by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow])
      exact hg_cop.coprime_dvd_left hdvd
    have hq_p : IsPElement p q := by
      obtain ⟨k, hk⟩ := hQp.exists_card_eq
      have hdvd : orderOf q ∣ p ^ k := by
        rw [← hk]
        have : orderOf (⟨q, hq⟩ : Q) ∣ Nat.card Q :=
          orderOf_dvd_iff_pow_eq_one.mpr (pow_natCard_eq_one (⟨q, hq⟩ : Q))
        simpa [Subgroup.orderOf_coe] using this
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      exact ⟨j, hj⟩
    rcases pPart_decomp_eq hp rfl (hCQ c hc q hq) hc_cop hq_p with ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨hc, hq⟩
  have hE_pReg_mul : ∀ y₁ y₂ : E, pRegPart hp (y₁ * y₂).1 = pRegPart hp y₁.1 * pRegPart hp y₂.1 := by
    intro y₁ y₂
    rcases hE_decomp y₁ with ⟨hc₁, hq₁⟩
    rcases hE_decomp y₂ with ⟨hc₂, hq₂⟩
    rcases pPart_decomp_spec hp y₁.1 with ⟨hm₁, _, hcop₁, _⟩
    rcases pPart_decomp_spec hp y₂.1 with ⟨hm₂, _, hcop₂, _⟩
    have hmul : (pRegPart hp y₁.1 * pRegPart hp y₂.1) * (pSingPart hp y₁.1 * pSingPart hp y₂.1) =
        (y₁ * y₂).1 := by
      change (pRegPart hp y₁.1 * pRegPart hp y₂.1) * (pSingPart hp y₁.1 * pSingPart hp y₂.1) = y₁.1 * y₂.1
      calc (pRegPart hp y₁.1 * pRegPart hp y₂.1) * (pSingPart hp y₁.1 * pSingPart hp y₂.1)
          = pRegPart hp y₁.1 * (pRegPart hp y₂.1 * pSingPart hp y₁.1) * pSingPart hp y₂.1 := by group
        _ = pRegPart hp y₁.1 * (pSingPart hp y₁.1 * pRegPart hp y₂.1) * pSingPart hp y₂.1 := by
            rw [hCQ _ hc₂ _ hq₁]
        _ = (pRegPart hp y₁.1 * pSingPart hp y₁.1) * (pRegPart hp y₂.1 * pSingPart hp y₂.1) := by group
        _ = y₁.1 * y₂.1 := by rw [hm₁, hm₂]
    have hcomm : (pRegPart hp y₁.1 * pRegPart hp y₂.1) * (pSingPart hp y₁.1 * pSingPart hp y₂.1) =
        (pSingPart hp y₁.1 * pSingPart hp y₂.1) * (pRegPart hp y₁.1 * pRegPart hp y₂.1) :=
      hCQ _ (C.mul_mem hc₁ hc₂) _ (Q.mul_mem hq₁ hq₂)
    have hcop12 : Nat.Coprime (orderOf (pRegPart hp y₁.1 * pRegPart hp y₂.1)) p := by
      have hC_comm : Commute (pRegPart hp y₁.1) (pRegPart hp y₂.1) := by
        rcases hc₁ with ⟨k, hk⟩; rcases hc₂ with ⟨m, hm⟩
        dsimp only at hk hm
        rw [← hk, ← hm]
        change g ^ k * g ^ m = g ^ m * g ^ k
        rw [← zpow_add, ← zpow_add, add_comm]
      exact (hcop₁.mul_left hcop₂).coprime_dvd_left hC_comm.orderOf_mul_dvd_mul_orderOf
    have hp12 : IsPElement p (pSingPart hp y₁.1 * pSingPart hp y₂.1) := by
      obtain ⟨k, hk⟩ := hQp.exists_card_eq
      have hmem : pSingPart hp y₁.1 * pSingPart hp y₂.1 ∈ Q := Q.mul_mem hq₁ hq₂
      have hdvd : orderOf (pSingPart hp y₁.1 * pSingPart hp y₂.1) ∣ p ^ k := by
        rw [← hk]
        have : orderOf (⟨pSingPart hp y₁.1 * pSingPart hp y₂.1, hmem⟩ : Q) ∣ Nat.card Q :=
          orderOf_dvd_iff_pow_eq_one.mpr (pow_natCard_eq_one (⟨pSingPart hp y₁.1 * pSingPart hp y₂.1, hmem⟩ : Q))
        simpa [Subgroup.orderOf_coe] using this
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      exact ⟨j, hj⟩
    exact (pPart_decomp_eq hp hmul hcomm hcop12 hp12).1
  let πC : E →* C :=
    { toFun := fun y => ⟨pRegPart hp y.1, (hE_decomp y).1⟩
      map_one' := by
        ext; exact (pPart_decomp_eq hp (one_mul 1) rfl (by simp) ⟨0, by simp⟩).1
      map_mul' := fun y₁ y₂ => Subtype.ext (hE_pReg_mul y₁ y₂) }
  have : Finite (LinearChar C) := finite_linearChar_of_isCyclic C
  let _ : Fintype (LinearChar C) := Fintype.ofFinite _
  let gC : C := ⟨g, Subgroup.mem_zpowers g⟩
  let θ : E → ℂ := fun y =>
    ∑ μ : LinearChar C, (((μ gC)⁻¹ : ℂˣ) : ℂ) * LinearChar.toFunC (μ.comp πC) y
  let ψ_g : G → ℂ := indChar E θ
  have hψ_mem : ψ_g ∈ pElemIndSubgroupA G p A := by
    have hθ_eq : θ = ∑ μ : LinearChar C, (((μ gC)⁻¹ : ℂˣ) : ℂ) • LinearChar.toFunC (μ.comp πC) := by
      ext y; simp [θ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hψ_eq : ψ_g = ∑ μ : LinearChar C,
        (((μ gC)⁻¹ : ℂˣ) : ℂ) • indChar E (LinearChar.toFunC (μ.comp πC)) := by
      rw [show ψ_g = indChar E θ from rfl, hθ_eq]
      have hind_sum : ∀ s : Finset (LinearChar C),
          indChar E (∑ μ ∈ s, (((μ gC)⁻¹ : ℂˣ) : ℂ) • LinearChar.toFunC (μ.comp πC)) =
          ∑ μ ∈ s, (((μ gC)⁻¹ : ℂˣ) : ℂ) • indChar E (LinearChar.toFunC (μ.comp πC)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [indChar_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, indChar_add, indChar_smul, ih, Finset.sum_insert ha]
      exact hind_sum Finset.univ
    rw [hψ_eq]
    refine sum_mem fun μ _ => ?_
    have hcoeff_A : (((μ gC)⁻¹ : ℂˣ) : ℂ) ∈ A := by
      have hpow : ((((μ gC)⁻¹ : ℂˣ) : ℂ)) ^ Nat.card G = 1 := by
        have h1 : gC ^ Nat.card G = 1 := by ext; exact pow_natCard_eq_one g
        have h2 := congr_arg (fun x : C => ((μ x)⁻¹ : ℂˣ)) h1
        have h3 := congr_arg (fun u : ℂˣ => (u : ℂ)) h2
        simpa [map_pow, inv_pow] using h3
      have hprim := Complex.isPrimitiveRoot_exp (Nat.card G) Nat.card_pos.ne'
      have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
      obtain ⟨k, _, hk⟩ := hprim.eq_pow_of_pow_eq_one hpow
      rw [← hk]
      exact Subring.pow_mem A (Subring.subset_closure rfl) k
    exact AddSubgroup.subset_closure ⟨_, hcoeff_A, indChar E (LinearChar.toFunC (μ.comp πC)),
      AddSubgroup.subset_closure ⟨E, hE_elem, LinearChar.toFunC (μ.comp πC),
        linearChar_mem_charRing (μ.comp πC), rfl⟩, rfl⟩
  have hθ_val : ∀ y : E, θ y = if pRegPart hp y.1 = g then (Nat.card C : ℂ) else 0 := by
    intro y
    have horth := linearChar_cyclic_orthogonality gC (πC y)
    have heq_iff : πC y = gC ↔ pRegPart hp y.1 = g := by
      constructor
      · intro h; exact congr_arg Subtype.val h
      · intro h; exact Subtype.ext h
    simpa [θ, LinearChar.toFunC, heq_iff] using horth
  have hE_card : Nat.card E = Nat.card C * Nat.card Q := by
    have hdisj : Disjoint C Q := by
      rw [Subgroup.disjoint_def]
      intro x hxC hxQ
      have hcop_x : Nat.Coprime (orderOf x) p := by
        rcases hxC with ⟨k, rfl⟩
        have hdvd : orderOf (g ^ k) ∣ orderOf g :=
          orderOf_dvd_iff_pow_eq_one.mpr (by
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow])
        exact hg_cop.coprime_dvd_left hdvd
      obtain ⟨k, hk⟩ := hQp.exists_card_eq
      have hdvd_x : orderOf x ∣ p ^ k := by
        rw [← hk]
        have : orderOf (⟨x, hxQ⟩ : Q) ∣ Nat.card Q :=
          orderOf_dvd_iff_pow_eq_one.mpr (pow_natCard_eq_one (⟨x, hxQ⟩ : Q))
        simpa [Subgroup.orderOf_coe] using this
      have h1 : orderOf x = 1 :=
        Nat.eq_one_of_dvd_one ((hcop_x.pow_right k).dvd_of_dvd_mul_left (by simpa using hdvd_x))
      exact orderOf_eq_one_iff.mp h1
    have hmul_bij : Function.Bijective (fun p : C × Q => (⟨p.1.1 * p.2.1,
        Subgroup.mul_mem E (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩ : E)) := by
      constructor
      · rintro ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ hEq
        have hv : c₁.1 * q₁.1 = c₂.1 * q₂.1 := congr_arg Subtype.val hEq
        have hrel : c₂.1⁻¹ * c₁.1 = q₂.1 * q₁.1⁻¹ := by
          calc c₂.1⁻¹ * c₁.1 = c₂.1⁻¹ * (c₁.1 * q₁.1) * q₁.1⁻¹ := by group
            _ = c₂.1⁻¹ * (c₂.1 * q₂.1) * q₁.1⁻¹ := by rw [hv]
            _ = q₂.1 * q₁.1⁻¹ := by group
        have h1 : c₂.1⁻¹ * c₁.1 = 1 :=
          Subgroup.disjoint_def.mp hdisj (C.mul_mem (C.inv_mem c₂.2) c₁.2)
            (by rw [hrel]; exact Q.mul_mem q₂.2 (Q.inv_mem q₁.2))
        have hcEq : c₁ = c₂ := Subtype.ext (by
          calc c₁.1 = c₂.1 * (c₂.1⁻¹ * c₁.1) := by group
            _ = c₂.1 := by rw [h1, mul_one])
        have hqEq : q₁ = q₂ := Subtype.ext (by
          have : q₂.1 * q₁.1⁻¹ = 1 := hrel.symm.trans h1
          exact (mul_inv_eq_one.mp this).symm)
        exact Prod.ext hcEq hqEq
      · intro y
        rcases hE_decomp y with ⟨hc, hq⟩
        refine ⟨(⟨pRegPart hp y.1, hc⟩, ⟨pSingPart hp y.1, hq⟩), ?_⟩
        apply Subtype.ext
        exact (pPart_decomp_spec hp y.1).1
    rw [← Nat.card_prod]
    exact (Nat.card_congr (Equiv.ofBijective _ hmul_bij)).symm
  have hψ_formula : ∀ x : G,
      ψ_g x = (Nat.card Q : ℂ)⁻¹ *
        ((Finset.univ.filter (fun z : G => z⁻¹ * pRegPart hp x * z = g ∧ z⁻¹ * pSingPart hp x * z ∈ Q)).card : ℂ) := by
    intro x
    change (Nat.card E : ℂ)⁻¹ * ∑ z : G, (if hz : z⁻¹ * x * z ∈ E then θ ⟨z⁻¹ * x * z, hz⟩ else 0) = _
    have hterm : ∀ z : G,
        (if hz : z⁻¹ * x * z ∈ E then θ ⟨z⁻¹ * x * z, hz⟩ else 0) =
        if z⁻¹ * pRegPart hp x * z = g ∧ z⁻¹ * pSingPart hp x * z ∈ Q then (Nat.card C : ℂ) else 0 := by
      intro z
      rcases pPart_decomp_conj hp x z with ⟨hreg, hsing⟩
      by_cases hz : z⁻¹ * x * z ∈ E
      · simp only [hz, ↓reduceDIte, hθ_val, hreg]
        by_cases hgr : z⁻¹ * pRegPart hp x * z = g
        · have hsq : z⁻¹ * pSingPart hp x * z ∈ Q := by
            rw [← hsing]; exact (hE_decomp ⟨z⁻¹ * x * z, hz⟩).2
          simp [hgr, hsq]
        · simp [hgr]
      · have hnot : ¬ (z⁻¹ * pRegPart hp x * z = g ∧ z⁻¹ * pSingPart hp x * z ∈ Q) := by
          rintro ⟨hgr, hsq⟩
          apply hz
          have hmul : (z⁻¹ * pRegPart hp x * z) * (z⁻¹ * pSingPart hp x * z) = z⁻¹ * x * z := by
            calc (z⁻¹ * pRegPart hp x * z) * (z⁻¹ * pSingPart hp x * z)
                = z⁻¹ * (pRegPart hp x * pSingPart hp x) * z := by group
              _ = z⁻¹ * x * z := by rw [(pPart_decomp_spec hp x).1]
          rw [← hmul, hgr]
          exact Subgroup.mul_mem E (Subgroup.mem_sup_left (Subgroup.mem_zpowers g))
            (Subgroup.mem_sup_right hsq)
        simp [hz, hnot]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hCne : (Nat.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hQne : (Nat.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hEcast : (Nat.card E : ℂ) = (Nat.card C : ℂ) * (Nat.card Q : ℂ) := by exact_mod_cast hE_card
    rw [hEcast]
    field_simp [hCne, hQne]
  refine ⟨(Qg : Subgroup CG).index, ψ_g, Qg.not_dvd_index, hψ_mem, ?_, ?_⟩
  · intro x hnot
    rw [hψ_formula x]
    have hemp : Finset.univ.filter (fun z : G => z⁻¹ * pRegPart hp x * z = g ∧ z⁻¹ * pSingPart hp x * z ∈ Q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z _ ⟨h1, _⟩
      exact hnot z h1
    simp [hemp]
  · rintro x ⟨u, hu⟩
    have hy_mem : u⁻¹ * pSingPart hp x * u ∈ CG := by
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      have hhg : h = g := hh
      rw [hhg, ← hu]
      calc (u⁻¹ * pRegPart hp x * u) * (u⁻¹ * pSingPart hp x * u)
          = u⁻¹ * (pRegPart hp x * pSingPart hp x) * u := by group
        _ = u⁻¹ * (pSingPart hp x * pRegPart hp x) * u := by rw [(pPart_decomp_spec hp x).2.1]
        _ = (u⁻¹ * pSingPart hp x * u) * (u⁻¹ * pRegPart hp x * u) := by group
    let y : CG := ⟨u⁻¹ * pSingPart hp x * u, hy_mem⟩
    let _ : Fintype CG := Fintype.ofFinite CG
    let _ : Fintype (CG ⧸ (Qg : Subgroup CG)) := Fintype.ofFinite _
    let Sfix := {q : CG ⧸ (Qg : Subgroup CG) // y • q = q}
    let _ : Fintype Sfix := Fintype.ofFinite _
    have hcard_eq : (Finset.univ.filter (fun z : G => z⁻¹ * pRegPart hp x * z = g ∧ z⁻¹ * pSingPart hp x * z ∈ Q)).card =
        Nat.card Q * Fintype.card Sfix := by
      have h1 : (Finset.univ.filter (fun z : G => z⁻¹ * pRegPart hp x * z = g ∧ z⁻¹ * pSingPart hp x * z ∈ Q)).card =
          (Finset.univ.filter (fun c : CG => c⁻¹ * y * c ∈ (Qg : Subgroup CG))).card := by
        refine Finset.card_bij (fun z hz =>
            ⟨u⁻¹ * z, by
              rw [Subgroup.mem_centralizer_iff]
              intro h hh
              have hhg : h = g := hh
              have hzg := (Finset.mem_filter.mp hz).2.1
              rw [hhg]
              calc g * (u⁻¹ * z) = (u⁻¹ * pRegPart hp x * u) * (u⁻¹ * z) := by rw [hu]
                _ = u⁻¹ * z * (z⁻¹ * pRegPart hp x * z) := by group
                _ = (u⁻¹ * z) * g := by rw [hzg]⟩)
          (fun z hz => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hzq := (Finset.mem_filter.mp hz).2.2
            rcases hzq with ⟨c₀, hc₀, hc₀_eq⟩
            have heq : (⟨u⁻¹ * z, by
                rw [Subgroup.mem_centralizer_iff]
                intro h hh
                have hhg : h = g := hh
                have hzg := (Finset.mem_filter.mp hz).2.1
                rw [hhg]
                calc g * (u⁻¹ * z) = (u⁻¹ * pRegPart hp x * u) * (u⁻¹ * z) := by rw [hu]
                  _ = u⁻¹ * z * (z⁻¹ * pRegPart hp x * z) := by group
                  _ = (u⁻¹ * z) * g := by rw [hzg]⟩⁻¹ * y * ⟨u⁻¹ * z, by
                rw [Subgroup.mem_centralizer_iff]
                intro h hh
                have hhg : h = g := hh
                have hzg := (Finset.mem_filter.mp hz).2.1
                rw [hhg]
                calc g * (u⁻¹ * z) = (u⁻¹ * pRegPart hp x * u) * (u⁻¹ * z) := by rw [hu]
                  _ = u⁻¹ * z * (z⁻¹ * pRegPart hp x * z) := by group
                  _ = (u⁻¹ * z) * g := by rw [hzg]⟩ : CG) = c₀ := by
              ext
              change (u⁻¹ * z)⁻¹ * (u⁻¹ * pSingPart hp x * u) * (u⁻¹ * z) = c₀.1
              have hval : c₀.1 = z⁻¹ * pSingPart hp x * z := hc₀_eq
              rw [hval]; group
            rw [heq]; exact hc₀)
          (fun z₁ _ z₂ _ hEq => by
            have hv : u⁻¹ * z₁ = u⁻¹ * z₂ := congr_arg Subtype.val hEq
            exact mul_left_cancel hv)
          (fun c hc => by
            refine ⟨u * c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by ext; simp⟩
            · have hc_comm : g * c.1 = c.1 * g := Subgroup.mem_centralizer_iff.mp c.2 g rfl
              calc (u * c.1)⁻¹ * pRegPart hp x * (u * c.1)
                  = c.1⁻¹ * (u⁻¹ * pRegPart hp x * u) * c.1 := by group
                _ = c.1⁻¹ * g * c.1 := by rw [hu]
                _ = c.1⁻¹ * (c.1 * g) := by rw [mul_assoc, ← hc_comm]
                _ = g := by group
            · refine ⟨c⁻¹ * y * c, (Finset.mem_filter.mp hc).2, ?_⟩
              change c.1⁻¹ * (u⁻¹ * pSingPart hp x * u) * c.1 = (u * c.1)⁻¹ * pSingPart hp x * (u * c.1)
              group)
      rw [h1]
      have hQ_card : Nat.card Q = Nat.card (Qg : Subgroup CG) :=
        (Nat.card_congr (Subgroup.equivMapOfInjective Qg.toSubgroup CG.subtype Subtype.coe_injective).toEquiv).symm
      rw [hQ_card]
      let QgSub : Subgroup CG := (Qg : Subgroup CG)
      let _ : Fintype QgSub := Fintype.ofFinite _
      change (Finset.univ.filter (fun c : CG => c⁻¹ * y * c ∈ QgSub)).card =
        Nat.card QgSub * Fintype.card Sfix
      rw [Nat.card_eq_fintype_card, ← Fintype.card_prod, ← Fintype.card_coe]
      let rep : (CG ⧸ QgSub) → CG := Quotient.out
      have hfix_iff : ∀ c : CG, c⁻¹ * y * c ∈ QgSub ↔
          y • (QuotientGroup.mk c : CG ⧸ QgSub) = QuotientGroup.mk c := by
        intro c
        constructor
        · intro hmem
          have heq : (QuotientGroup.mk c : CG ⧸ QgSub) = QuotientGroup.mk (y * c) :=
            QuotientGroup.eq.mpr (by simpa [mul_assoc] using hmem)
          exact heq.symm
        · intro hfix
          simpa [mul_assoc] using QuotientGroup.eq.mp hfix.symm
      let f : QgSub × Sfix → {c : CG // c ∈ Finset.univ.filter (fun c : CG => c⁻¹ * y * c ∈ QgSub)} :=
        fun p => ⟨rep p.2.1 * p.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hfix_iff]
          have hmk : (QuotientGroup.mk (rep p.2.1 * p.1.1) : CG ⧸ QgSub) = p.2.1 :=
            (QuotientGroup.eq.mpr (by
              change (rep p.2.1)⁻¹ * (rep p.2.1 * p.1.1) ∈ QgSub
              simp)).symm.trans (quotientGroup_out_eq QgSub p.2.1)
          rw [hmk]; exact p.2.2⟩⟩
      have hf_bij : Function.Bijective f := by
        constructor
        · rintro ⟨q₁, s₁⟩ ⟨q₂, s₂⟩ hEq
          have hv : rep s₁.1 * q₁.1 = rep s₂.1 * q₂.1 := congr_arg Subtype.val hEq
          have hs : s₁ = s₂ := Subtype.ext (by
            have h1 : (QuotientGroup.mk (rep s₁.1 * q₁.1) : CG ⧸ QgSub) = s₁.1 :=
              (QuotientGroup.eq.mpr (by
                change (rep s₁.1)⁻¹ * (rep s₁.1 * q₁.1) ∈ QgSub
                simp)).symm.trans (quotientGroup_out_eq QgSub s₁.1)
            have h2 : (QuotientGroup.mk (rep s₂.1 * q₂.1) : CG ⧸ QgSub) = s₂.1 :=
              (QuotientGroup.eq.mpr (by
                change (rep s₂.1)⁻¹ * (rep s₂.1 * q₂.1) ∈ QgSub
                simp)).symm.trans (quotientGroup_out_eq QgSub s₂.1)
            rw [← h1, hv, h2])
          subst hs
          exact Prod.ext (Subtype.ext (mul_left_cancel hv)) rfl
        · rintro ⟨c, hc⟩
          have hfix : y • (QuotientGroup.mk c : CG ⧸ QgSub) = QuotientGroup.mk c :=
            (hfix_iff c).mp (Finset.mem_filter.mp hc).2
          let s : Sfix := ⟨QuotientGroup.mk c, hfix⟩
          have hq_mem : (rep s.1)⁻¹ * c ∈ QgSub :=
            QuotientGroup.eq.mp (quotientGroup_out_eq QgSub s.1)
          refine ⟨(⟨(rep s.1)⁻¹ * c, hq_mem⟩, s), ?_⟩
          apply Subtype.ext; simp [f]
      exact (Fintype.card_of_bijective hf_bij).symm
    have hmod : Fintype.card Sfix ≡ (Qg : Subgroup CG).index [MOD p] := by
      let Y : Subgroup CG := Subgroup.zpowers y
      have hYp : IsPGroup p Y := by
        rw [IsPGroup.iff_card, Nat.card_zpowers]
        rcases (pPart_decomp_spec hp x).2.2.2 with ⟨k, hk⟩
        have hord_y : orderOf y = p ^ k := by
          have h1 : orderOf (u⁻¹ * pSingPart hp x * u) = orderOf y := Subgroup.orderOf_coe y
          rw [← h1, orderOf_conj_eq]
          exact hk
        exact ⟨k, hord_y⟩
      have hfixed := hYp.card_modEq_card_fixedPoints (CG ⧸ (Qg : Subgroup CG))
      have hfix_card : Nat.card (MulAction.fixedPoints Y (CG ⧸ (Qg : Subgroup CG))) = Fintype.card Sfix := by
        let _ : Fintype (MulAction.fixedPoints Y (CG ⧸ (Qg : Subgroup CG))) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        let e : MulAction.fixedPoints Y (CG ⧸ (Qg : Subgroup CG)) ≃ Sfix :=
          { toFun := fun q => ⟨q.1, q.2 ⟨y, Subgroup.mem_zpowers y⟩⟩
            invFun := fun s => ⟨s.1, by
              rintro ⟨z, ⟨k, hk⟩⟩
              dsimp only at hk
              change z • s.1 = s.1
              rw [← hk]
              have hyinv : y⁻¹ • s.1 = s.1 := by
                calc y⁻¹ • s.1 = y⁻¹ • (y • s.1) := by rw [s.2]
                  _ = s.1 := inv_smul_smul y s.1
              have hnat : ∀ n : ℕ, (y ^ n) • s.1 = s.1 := by
                intro n
                induction n with
                | zero => simp
                | succ n ih => rw [pow_succ', mul_smul, ih, s.2]
              cases k with
              | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat n
              | negSucc n =>
                rw [zpow_negSucc]
                have : (y ^ (n + 1))⁻¹ • s.1 = s.1 := by
                  calc (y ^ (n + 1))⁻¹ • s.1 = (y ^ (n + 1))⁻¹ • ((y ^ (n + 1)) • s.1) := by rw [hnat]
                    _ = s.1 := inv_smul_smul _ _
                exact this⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.card_congr e
      have hquot_card : Nat.card (CG ⧸ (Qg : Subgroup CG)) = (Qg : Subgroup CG).index := rfl
      rw [hquot_card, hfix_card] at hfixed
      exact hfixed.symm
    refine ⟨Fintype.card Sfix, ?_, hmod⟩
    rw [hψ_formula x, hcard_eq]
    have hQne : (Nat.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hQne, one_mul]

/-- **Brauer's `p`-local Induction Theorem**: for every finite group `G` and prime `p`,
there exists `m : ℤ` not divisible by `p` such that `m • 1_G ∈ pElemIndSubgroup G p`. -/
theorem brauer_p_local_induction {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime) :
    ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ (m : ℂ) • trivChar G ∈ pElemIndSubgroup G p := by
  let _ : Fintype G := Fintype.ofFinite G
  have : Fact p.Prime := ⟨hp⟩
  set A := cycloSubring (Nat.card G)
  let PRegClass := {c : ConjClasses G // ∀ g ∈ c.carrier, Nat.Coprime (orderOf g) p}
  have : Finite PRegClass := Subtype.finite
  let _ : Fintype PRegClass := Fintype.ofFinite _
  have hrep_spec : ∀ K : PRegClass, ∃ g : G, ConjClasses.mk g = K.1 ∧ Nat.Coprime (orderOf g) p := by
    intro K
    obtain ⟨g, hg⟩ := ConjClasses.exists_rep K.1
    exact ⟨g, hg, K.2 g (by rw [← hg]; exact ConjClasses.mem_carrier_mk)⟩
  choose gK hgK_mk hgK_cop using hrep_spec
  have hψK : ∀ K : PRegClass, ∃ (uK : ℤ) (ψK : G → ℂ),
      ψK ∈ pElemIndSubgroupA G p A ∧
      (∀ x : G, ConjClasses.mk (pRegPart hp x) ≠ K.1 → ψK x = 0) ∧
      (∀ x : G, ConjClasses.mk (pRegPart hp x) = K.1 →
        ∃ t : ℤ, (uK : ℂ) * ψK x = ((1 + (p : ℤ) * t : ℤ) : ℂ)) := by
    intro K
    obtain ⟨nK, ψK, hnK, hψK_mem, hψK_zero, hψK_mod⟩ :=
      brauer_single_pReg_classFun hp (gK K) (hgK_cop K)
    have hcop : Nat.Coprime nK p := (hp.coprime_iff_not_dvd.mpr hnK).symm
    have hbez : (1 : ℤ) = (nK : ℤ) * Nat.gcdA nK p + (p : ℤ) * Nat.gcdB nK p := by
      simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab nK p
    let uK : ℤ := Nat.gcdA nK p
    refine ⟨uK, ψK, hψK_mem, ?_, ?_⟩
    · intro x hne
      apply hψK_zero x
      intro z hz
      apply hne
      rw [← hgK_mk K, ← hz]
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨z⁻¹, by group⟩)
    · intro x hEq
      have hisConj : IsConj (pRegPart hp x) (gK K) :=
        ConjClasses.mk_eq_mk_iff_isConj.mp (hEq.trans (hgK_mk K).symm)
      rcases isConj_iff.mp hisConj with ⟨z, hz⟩
      have hconj_eq : (z⁻¹)⁻¹ * pRegPart hp x * z⁻¹ = gK K := by simpa [mul_assoc] using hz
      obtain ⟨m, hm_eq, hm_mod⟩ := hψK_mod x ⟨z⁻¹, hconj_eq⟩
      have hdvd : (p : ℤ) ∣ (m : ℤ) - (nK : ℤ) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hm_mod.symm)
      rcases hdvd with ⟨q, hq⟩
      refine ⟨uK * q - Nat.gcdB nK p, ?_⟩
      rw [hm_eq]
      have hmZ : (m : ℤ) = (nK : ℤ) + (p : ℤ) * q := by linarith
      have heqZ : uK * (m : ℤ) = 1 + (p : ℤ) * (uK * q - Nat.gcdB nK p) := by
        rw [hmZ]; linarith
      exact_mod_cast heqZ
  choose uK ψK hψK_mem hψK_zero hψK_val using hψK
  let Ψ : G → ℂ := ∑ K : PRegClass, (uK K : ℂ) • ψK K
  have hΨ_mem : Ψ ∈ pElemIndSubgroupA G p A :=
    sum_mem fun K _ => smul_mem_pElemIndSubgroupA (intCast_mem_subring A (uK K)) (hψK_mem K)
  have hΨ_val : ∀ x : G, ∃ k : ℤ, Ψ x = ((1 + (p : ℤ) * k : ℤ) : ℂ) := by
    intro x
    let Kx : PRegClass := ⟨ConjClasses.mk (pRegPart hp x), fun g hg => by
      have hisConj : IsConj (pRegPart hp x) g :=
        ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hg).symm
      rcases isConj_iff.mp hisConj with ⟨z, hz⟩
      have hconj : g = (z⁻¹)⁻¹ * pRegPart hp x * z⁻¹ := by simpa [mul_assoc] using hz.symm
      rw [hconj, orderOf_conj_eq]
      exact (pPart_decomp_spec hp x).2.2.1⟩
    have hsum : Ψ x = (uK Kx : ℂ) * ψK Kx x := by
      simp only [Ψ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single Kx]
      · intro K _ hKne
        have hne : ConjClasses.mk (pRegPart hp x) ≠ K.1 := fun h => hKne (Subtype.ext h.symm)
        rw [hψK_zero K x hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ Kx) h
    rw [hsum]
    exact hψK_val Kx x rfl
  set a := (Nat.card G).factorization p
  set s := Nat.card G / p ^ a
  have hcard_eq : p ^ a * s = Nat.card G := Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)
  have hs_ndvd : ¬ p ∣ s := Nat.not_dvd_ordCompl hp Nat.card_pos.ne'
  have h1_memA : trivChar G ∈ charRingA G A :=
    AddSubgroup.subset_closure ⟨1, one_mem A, trivChar G, trivChar_mem_charRing G, (one_smul _ _).symm⟩
  have h1mΨ_memA : trivChar G - Ψ ∈ charRingA G A :=
    sub_mem h1_memA (pElemIndSubgroupA_le_charRingA p A hΨ_mem)
  have hpow_memA : ∀ n : ℕ, (trivChar G - Ψ) ^ n ∈ charRingA G A := by
    intro n
    induction n with
    | zero => simpa [trivChar] using h1_memA
    | succ n ih => rw [pow_succ]; exact charRingA_mul_mem ih h1mΨ_memA
  have hΦ_mem : ∀ n : ℕ, trivChar G - (trivChar G - Ψ) ^ n ∈ pElemIndSubgroupA G p A := by
    intro n
    induction n with
    | zero =>
      have : trivChar G - (trivChar G - Ψ) ^ 0 = 0 := by ext x; simp [trivChar]
      rw [this]; exact zero_mem _
    | succ n ih =>
      have heq : trivChar G - (trivChar G - Ψ) ^ (n + 1) =
          (trivChar G - (trivChar G - Ψ) ^ n) + (trivChar G - Ψ) ^ n * Ψ := by
        ext x; simp [pow_succ, trivChar]; ring
      rw [heq]
      exact add_mem ih (pElemIndSubgroupA_ideal (hpow_memA n) hΨ_mem)
  have hΨ_conj : ∀ g x : G, Ψ (x * g * x⁻¹) = Ψ g := by
    have hconj_all : ∀ h ∈ charRingA G A, ∀ g x : G, h (x * g * x⁻¹) = h g := by
      intro h hh
      induction hh using AddSubgroup.closure_induction with
      | mem f hf =>
        rcases hf with ⟨a, _, χ, hχ, rfl⟩
        intro g x; simp [charRing_conj hχ]
      | zero => intro g x; simp
      | add f₁ f₂ _ _ ih₁ ih₂ => intro g x; simp [ih₁ g x, ih₂ g x]
      | neg f _ ih => intro g x; simp [ih g x]
    exact hconj_all Ψ (pElemIndSubgroupA_le_charRingA p A hΨ_mem)
  choose kΨ hkΨ using hΨ_val
  let f : G → ℂ := fun x => (Nat.card G : ℂ) * ((((-kΨ x) ^ (2 * a) : ℤ) : ℂ))
  have hf_conj : ∀ g x : G, f (x * g * x⁻¹) = f g := by
    intro g x
    have hk_eq : kΨ (x * g * x⁻¹) = kΨ g := by
      have h1 := hkΨ (x * g * x⁻¹)
      have h2 := hkΨ g
      rw [hΨ_conj g x] at h1
      have hC : ((1 + (p : ℤ) * kΨ (x * g * x⁻¹) : ℤ) : ℂ) = ((1 + (p : ℤ) * kΨ g : ℤ) : ℂ) :=
        h1.symm.trans h2
      have hZ : 1 + (p : ℤ) * kΨ (x * g * x⁻¹) = 1 + (p : ℤ) * kΨ g := Int.cast_injective hC
      have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
      exact mul_left_cancel₀ hpZ (by linarith)
    simp [f, hk_eq]
  have hf_memA : f ∈ charRingA G A := by
    let _ : Fintype {χ : G → ℂ // IsIrredChar G χ} := Fintype.ofFinite _
    rw [classFunction_fourier_expansion hf_conj]
    refine sum_mem fun χ _ => ?_
    have hinner_A : charInner f χ.1 ∈ A := by
      unfold charInner
      have hGne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hsimp : (Nat.card G : ℂ)⁻¹ * ∑ x : G, f x * χ.1 x⁻¹ =
          ∑ x : G, ((((-kΨ x) ^ (2 * a) : ℤ) : ℂ)) * χ.1 x⁻¹ := by
        simp only [f, mul_assoc]
        rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hGne, one_mul]
      rw [hsimp]
      refine sum_mem fun x _ => ?_
      exact mul_mem (intCast_mem_subring A _)
        (charRing_eval_mem_cycloSubring
          (by rw [charRing_eq_closure_isIrredChar]; exact AddSubgroup.subset_closure χ.2) x⁻¹)
    exact AddSubgroup.subset_closure ⟨charInner f χ.1, hinner_A, χ.1,
      by rw [charRing_eq_closure_isIrredChar]; exact AddSubgroup.subset_closure χ.2, rfl⟩
  have hH_mem : f * ((Nat.card G : ℂ) • trivChar G) ∈ pElemIndSubgroupA G p A :=
    pElemIndSubgroupA_ideal hf_memA
      (pElemIndSubgroup_le_pElemIndSubgroupA p A
        (cyclicIndSubgroup_le_pElemIndSubgroup G p hp (artin_induction G)))
  have hs2_eq : (((s ^ 2 : ℕ) : ℤ) : ℂ) • trivChar G =
      (((s ^ 2 : ℕ) : ℤ) : ℂ) • (trivChar G - (trivChar G - Ψ) ^ (2 * a)) +
      f * ((Nat.card G : ℂ) • trivChar G) := by
    ext x
    have h1m : (1 : ℂ) - Ψ x = -((p : ℂ) * (kΨ x : ℂ)) := by
      rw [hkΨ x]; push_cast; ring
    have hcardC : (Nat.card G : ℂ) = (p : ℂ) ^ a * (s : ℂ) := by
      have : Nat.card G = p ^ a * s := hcard_eq.symm
      exact_mod_cast this
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      trivChar, Pi.one_apply, smul_eq_mul, mul_one, f, h1m]
    rw [hcardC]
    push_cast
    have hpow_eq : (-((p : ℂ) * (kΨ x : ℂ))) ^ (2 * a) = ((p : ℂ) ^ a) ^ 2 * (-(kΨ x : ℂ)) ^ (2 * a) := by
      have : -((p : ℂ) * (kΨ x : ℂ)) = (p : ℂ) * (-(kΨ x : ℂ)) := by ring
      rw [this, mul_pow, mul_comm 2 a, pow_mul]
    rw [hpow_eq]
    ring
  have hs2_memA : (((s ^ 2 : ℕ) : ℤ) : ℂ) • trivChar G ∈ pElemIndSubgroupA G p A := by
    rw [hs2_eq]
    exact add_mem (smul_mem_pElemIndSubgroupA (intCast_mem_subring A _) (hΦ_mem (2 * a))) hH_mem
  have hs2_mem : (((s ^ 2 : ℕ) : ℤ) : ℂ) • trivChar G ∈ pElemIndSubgroup G p :=
    mem_pElemIndSubgroup_of_mem_pElemIndSubgroupA
      (intCast_smul_mem (trivChar_mem_charRing G) _) hs2_memA
  refine ⟨(s ^ 2 : ℕ), ?_, hs2_mem⟩
  intro hdvd
  have h1 : p ∣ s ^ 2 := Int.natCast_dvd_natCast.mp hdvd
  exact hs_ndvd (hp.dvd_of_dvd_pow h1)

/-- Conjugation invariance of `indChar`: `indChar H ψ = indChar (g H g⁻¹) (conj ψ)`. -/
lemma indChar_conj_subgroup {G : Type*} [Group G] [Finite G] (H : Subgroup G) (g : G) (ψ : H → ℂ) :
    let H' : Subgroup G := H.map (MulAut.conj g).toMonoidHom
    let e : H' ≃* H :=
      { toFun := fun x => ⟨g⁻¹ * x.1 * g, by
          rcases x.2 with ⟨h, hh, heq⟩
          have : g⁻¹ * x.1 * g = h := by rw [← heq]; simp [MulAut.conj_apply, mul_assoc]
          rwa [this]⟩
        invFun := fun h => ⟨g * h.1 * g⁻¹, ⟨h.1, h.2, by simp [MulAut.conj_apply]⟩⟩
        left_inv := fun x => by ext; simp [mul_assoc]
        right_inv := fun h => by ext; simp [mul_assoc]
        map_mul' := fun x y => by ext; simp [mul_assoc] }
    indChar H ψ = indChar H' (ψ ∘ e) := by
  intro H' e
  ext y
  let _ : Fintype G := Fintype.ofFinite G
  unfold indChar
  rw [Nat.card_congr e.toEquiv]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun x => ?_
  have hconj : (x * g⁻¹)⁻¹ * y * (x * g⁻¹) = g * (x⁻¹ * y * x) * g⁻¹ := by group
  change (if hx : x⁻¹ * y * x ∈ H then ψ ⟨x⁻¹ * y * x, hx⟩ else 0) =
    if hx' : (x * g⁻¹)⁻¹ * y * (x * g⁻¹) ∈ H' then ψ (e ⟨(x * g⁻¹)⁻¹ * y * (x * g⁻¹), hx'⟩) else 0
  by_cases hx : x⁻¹ * y * x ∈ H
  · have hx' : (x * g⁻¹)⁻¹ * y * (x * g⁻¹) ∈ H' :=
      ⟨x⁻¹ * y * x, hx, by rw [hconj]; rfl⟩
    simp only [hx, hx', ↓reduceDIte]
    congr 1
    apply Subtype.ext
    change x⁻¹ * y * x = g⁻¹ * ((x * g⁻¹)⁻¹ * y * (x * g⁻¹)) * g
    rw [hconj]; group
  · have hnx' : (x * g⁻¹)⁻¹ * y * (x * g⁻¹) ∉ H' := by
      rintro ⟨h, hh, heq⟩
      apply hx
      have : x⁻¹ * y * x = h := by
        have h1 : g * (x⁻¹ * y * x) * g⁻¹ = g * h * g⁻¹ := hconj.symm.trans heq.symm
        calc x⁻¹ * y * x = g⁻¹ * (g * (x⁻¹ * y * x) * g⁻¹) * g := by group
          _ = g⁻¹ * (g * h * g⁻¹) * g := by rw [h1]
          _ = h := by group
      rwa [this]
    simp only [hx, hnx', ↓reduceDIte]

/-- Induction from `H` preserves `cyclicIndSubgroup`: `α ∈ I(H) → Ind_H^G(α) ∈ I(G)`. -/
lemma indChar_mem_cyclicIndSubgroup_of_mem {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    {α : H → ℂ} (hα : α ∈ cyclicIndSubgroup H) :
    indChar H α ∈ cyclicIndSubgroup G := by
  induction hα using AddSubgroup.closure_induction with
  | mem a ha =>
    rcases ha with ⟨C, hC, μ, rfl⟩
    let C_G : Subgroup G := C.map H.subtype
    have hCG_le : C_G ≤ H := Subgroup.map_subtype_le C
    let e : C_G ≃* C := (Subgroup.equivMapOfInjective C H.subtype Subtype.coe_injective).symm
    have hCG_cyc : IsCyclic C_G := isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
    have htrans := indChar_trans hCG_le (LinearChar.toFunC (μ.comp e.toMonoidHom))
    have hsub_eq : C_G.subgroupOf H = C := by
      ext x
      simp [C_G, Subgroup.mem_subgroupOf]
    have hind_eq : indChar H (indChar C μ.toFunC) =
        indChar C_G (LinearChar.toFunC (μ.comp e.toMonoidHom)) := by
      rw [← htrans]
      congr 1
      ext h
      let _ : Fintype H := Fintype.ofFinite H
      unfold indChar
      have hcard : Nat.card (C_G.subgroupOf H) = Nat.card C := by rw [hsub_eq]
      rw [hcard]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x⁻¹ * h * x ∈ C
      · have hx' : x⁻¹ * h * x ∈ C_G.subgroupOf H := by rwa [hsub_eq]
        simp only [hx, hx', ↓reduceDIte, LinearChar.toFunC, MonoidHom.comp_apply]
        congr 2
        apply e.symm.injective
        rw [MulEquiv.coe_toMonoidHom, e.symm_apply_apply]
        rfl
      · have hnx' : x⁻¹ * h * x ∉ C_G.subgroupOf H := by rwa [hsub_eq]
        simp [hx, hnx']
    rw [hind_eq]
    exact AddSubgroup.subset_closure ⟨C_G, hCG_cyc, μ.comp e.toMonoidHom, rfl⟩
  | zero => rw [indChar_zero]; exact zero_mem _
  | add a b _ _ iha ihb => rw [indChar_add]; exact add_mem iha ihb
  | neg a _ iha => rw [indChar_neg]; exact neg_mem iha

/-- Product of a cyclic `p'`-subgroup `⟨c⟩` and a cyclic `p`-subgroup `Q` centralizing `c` is cyclic. -/
lemma isCyclic_sup_of_coprime_comm {G : Type*} [Group G] [Finite G] {p : ℕ}
    {c : G} {Q : Subgroup G} (hcop : Nat.Coprime (orderOf c) p)
    (hQp : IsPGroup p Q) (hQcyc : IsCyclic Q) (hcomm : ∀ q ∈ Q, c * q = q * c) :
    IsCyclic (Subgroup.zpowers c ⊔ Q : Subgroup G) := by
  obtain ⟨⟨q₀, hq₀⟩, hqgen⟩ := IsCyclic.exists_generator (α := Q)
  have hord_q : orderOf q₀ = Nat.card Q := by
    have hz : Subgroup.zpowers (⟨q₀, hq₀⟩ : Q) = ⊤ := by rw [eq_top_iff]; intro x _; exact hqgen x
    have h1 : orderOf (⟨q₀, hq₀⟩ : Q) = Nat.card Q := by
      rw [← Nat.card_zpowers, hz, natCard_top_subgroup]
    simpa [Subgroup.orderOf_coe] using h1
  have hcop_cq : Nat.Coprime (orderOf c) (orderOf q₀) := by
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨k, hk⟩ := hQp.exists_card_eq
      rw [hord_q, hk]
      exact hcop.pow_right k
    · rcases hQp ⟨q₀, hq₀⟩ with ⟨k, hk⟩
      have h1 : orderOf q₀ ∣ p ^ k := by
        have hcoe : orderOf q₀ = orderOf (⟨q₀, hq₀⟩ : Q) := Subgroup.orderOf_coe ⟨q₀, hq₀⟩
        rw [hcoe]
        exact orderOf_dvd_iff_pow_eq_one.mpr hk
      exact (hcop.pow_right k).coprime_dvd_right h1
  have hcq_mem : c * q₀ ∈ (Subgroup.zpowers c ⊔ Q : Subgroup G) :=
    Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers c)) (Subgroup.mem_sup_right hq₀)
  refine ⟨⟨⟨c * q₀, hcq_mem⟩, ?_⟩⟩
  intro x
  have hcomm_cq : Commute c q₀ := hcomm q₀ hq₀
  have hbez : (1 : ℤ) = (orderOf c : ℤ) * Nat.gcdA (orderOf c) (orderOf q₀) +
      (orderOf q₀ : ℤ) * Nat.gcdB (orderOf c) (orderOf q₀) := by
    simpa [hcop_cq.gcd_eq_one] using Nat.gcd_eq_gcd_ab (orderOf c) (orderOf q₀)
  have hc_in : c ∈ Subgroup.zpowers (c * q₀) := by
    refine ⟨(orderOf q₀ : ℤ) * Nat.gcdB (orderOf c) (orderOf q₀), ?_⟩
    change (c * q₀) ^ ((orderOf q₀ : ℤ) * Nat.gcdB (orderOf c) (orderOf q₀)) = c
    rw [hcomm_cq.mul_zpow]
    have hq1 : q₀ ^ ((orderOf q₀ : ℤ) * Nat.gcdB (orderOf c) (orderOf q₀)) = 1 := by
      rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have hc1 : c ^ ((orderOf q₀ : ℤ) * Nat.gcdB (orderOf c) (orderOf q₀)) = c := by
      have heq : (orderOf q₀ : ℤ) * Nat.gcdB (orderOf c) (orderOf q₀) =
          1 - (orderOf c : ℤ) * Nat.gcdA (orderOf c) (orderOf q₀) := by linarith
      rw [heq, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, inv_one, mul_one]
    rw [hc1, hq1, mul_one]
  have hq_in : q₀ ∈ Subgroup.zpowers (c * q₀) := by
    refine ⟨(orderOf c : ℤ) * Nat.gcdA (orderOf c) (orderOf q₀), ?_⟩
    change (c * q₀) ^ ((orderOf c : ℤ) * Nat.gcdA (orderOf c) (orderOf q₀)) = q₀
    rw [hcomm_cq.mul_zpow]
    have hc1 : c ^ ((orderOf c : ℤ) * Nat.gcdA (orderOf c) (orderOf q₀)) = 1 := by
      rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have hq1 : q₀ ^ ((orderOf c : ℤ) * Nat.gcdA (orderOf c) (orderOf q₀)) = q₀ := by
      have heq : (orderOf c : ℤ) * Nat.gcdA (orderOf c) (orderOf q₀) =
          1 - (orderOf q₀ : ℤ) * Nat.gcdB (orderOf c) (orderOf q₀) := by linarith
      rw [heq, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, inv_one, mul_one]
    rw [hc1, hq1, one_mul]
  have hle : Subgroup.zpowers c ⊔ Q ≤ Subgroup.zpowers (c * q₀) := by
    rw [sup_le_iff]
    refine ⟨Subgroup.zpowers_le.mpr hc_in, fun q hq => ?_⟩
    obtain ⟨k, hk⟩ := hqgen ⟨q, hq⟩
    dsimp only at hk
    have hqk : q₀ ^ k = q := congr_arg Subtype.val hk
    rw [← hqk]
    exact Subgroup.zpow_mem _ hq_in k
  obtain ⟨k, hk⟩ := hle x.2
  dsimp only at hk
  exact ⟨k, Subtype.ext (by simpa using hk)⟩

/-- Helper: every `p`-subgroup `Q ≤ G` is conjugate into any given Sylow `p`-subgroup `P`. -/
private lemma exists_conj_le_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) {Q : Subgroup G} (hQp : IsPGroup p Q) :
    ∃ g : G, Q.map (MulAut.conj g⁻¹).toMonoidHom ≤ (P : Subgroup G) := by
  obtain ⟨P', hQP'⟩ := hQp.exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P P'
  refine ⟨g, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hmem : x ∈ ((g • P : Sylow p G) : Subgroup G) := hQP' hx
  rw [Sylow.smul_def, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def] at hmem
  rcases hmem with ⟨y, hy, hyEq⟩
  have hEq : (MulAut.conj g⁻¹) x = y := by
    rw [← hyEq]; simp [MulAut.conj_apply, mul_assoc]
  change (MulAut.conj g⁻¹) x ∈ (P : Subgroup G)
  rwa [hEq]

/-- **Lemma 2.2(1)**: If `P ∈ Syl_p(G)` is cyclic, then `I_p(G) = R_p(G)`. -/
theorem hasLocalFullCyclicInd_of_isCyclic_sylow {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) (hPcyc : IsCyclic P) :
    HasLocalFullCyclicInd G p := by
  have : Fact p.Prime := ⟨hp⟩
  have hpElem_le : pElemIndSubgroup G p ≤ cyclicIndSubgroup G := by
    rw [pElemIndSubgroup, AddSubgroup.closure_le]
    rintro _ ⟨E, ⟨c, Q, hcop, hQp, hcomm, rfl⟩, ψ, hψ, rfl⟩
    obtain ⟨g, hgQ⟩ := exists_conj_le_sylow P hQp
    let φ : Q →* P :=
      { toFun := fun q => ⟨g⁻¹ * q.1 * g, hgQ ⟨q.1, q.2, by simp⟩⟩
        map_one' := by ext; simp
        map_mul' := fun q₁ q₂ => by ext; simp [mul_assoc] }
    have hφ_inj : Function.Injective φ := by
      intro q₁ q₂ hEq
      have hv : g⁻¹ * q₁.1 * g = g⁻¹ * q₂.1 * g := congr_arg Subtype.val hEq
      exact Subtype.ext (by
        calc q₁.1 = g * (g⁻¹ * q₁.1 * g) * g⁻¹ := by group
          _ = g * (g⁻¹ * q₂.1 * g) * g⁻¹ := by rw [hv]
          _ = q₂.1 := by group)
    have hQcyc : IsCyclic Q := isCyclic_of_injective φ hφ_inj
    have hEcyc : IsCyclic (Subgroup.zpowers c ⊔ Q : Subgroup G) :=
      isCyclic_sup_of_coprime_comm hcop hQp hQcyc hcomm
    exact indChar_mem_cyclicIndSubgroup_of_cyclic _ hEcyc hψ
  obtain ⟨m, hm_ndvd, hm_mem⟩ := brauer_p_local_induction (G := G) p hp
  have hm_I : (m : ℂ) • trivChar G ∈ cyclicIndSubgroup G := hpElem_le hm_mem
  have hcop : IsCoprime m (p : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hm_ndvd |>.symm
  rcases hcop with ⟨u, v, huv⟩
  intro χ hχ
  refine ⟨(u : ℂ) • (χ * ((m : ℂ) • trivChar G)),
    intCast_smul_mem (cyclicIndSubgroup_ideal_proved hχ hm_I) u,
    (v : ℂ) • χ, intCast_smul_mem hχ v, ?_⟩
  ext g
  have huvC : (u : ℂ) * (m : ℂ) + (v : ℂ) * (p : ℂ) = 1 := by exact_mod_cast huv
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, trivChar, Pi.one_apply, smul_eq_mul, mul_one]
  calc χ g = 1 * χ g := (one_mul _).symm
    _ = ((u : ℂ) * (m : ℂ) + (v : ℂ) * (p : ℂ)) * χ g := by rw [huvC]
    _ = (u : ℂ) * (χ g * (m : ℂ)) + (p : ℂ) * ((v : ℂ) * χ g) := by ring

/-- **Lemma 2.2(3)**: Under `HasLocalConditionF G p`, `HasLocalPropertyR G p` holds iff
`Res_P^G(R(G)) ⊆ ℤ · 1_P + I(P) + p · R(P)`. -/
theorem hasLocalPropertyR_iff_resChar_sylow_of_hasLocalConditionF
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (P : Sylow p G) (hF : HasLocalConditionF G p) :
    HasLocalPropertyR G p ↔
      ∀ χ ∈ charRing G, ∃ (c : ℤ) (α : P → ℂ), α ∈ cyclicIndSubgroup P ∧
        ∃ (β : P → ℂ), β ∈ charRing P ∧
          resChar (P : Subgroup G) χ = (c : ℂ) • trivChar P + α + (p : ℂ) • β := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hloc χ hχ
    rcases hloc χ hχ with ⟨c, α, hα, β, hβ, hEq⟩
    refine ⟨c, resChar (P : Subgroup G) α, resChar_mem_cyclicIndSubgroup P hα,
      resChar (P : Subgroup G) β, resChar_mem_charRing P hβ, ?_⟩
    ext x
    have := congr_fun hEq x.1
    simpa [resChar, trivChar] using this
  · intro hres
    have hsplit : ∀ f ∈ pElemIndSubgroup G p,
        ∃ (α₀ : G → ℂ), α₀ ∈ cyclicIndSubgroup G ∧
          ∃ (φ : P → ℂ), φ ∈ charRing P ∧ f = α₀ + indChar (P : Subgroup G) φ := by
      intro f hf
      induction hf using AddSubgroup.closure_induction with
      | mem a ha =>
        rcases ha with ⟨E, ⟨c, Q, hcop, hQp, hcomm, rfl⟩, ψ, hψ, rfl⟩
        by_cases hc1 : c = 1
        · subst hc1
          have hEQ : (Subgroup.zpowers (1 : G) ⊔ Q : Subgroup G) = Q := by simp
          have hEp : IsPGroup p (Subgroup.zpowers (1 : G) ⊔ Q : Subgroup G) := by
            rw [hEQ]; exact hQp
          obtain ⟨g, hE'_le⟩ := exists_conj_le_sylow P hEp
          let E' : Subgroup G :=
            (Subgroup.zpowers (1 : G) ⊔ Q : Subgroup G).map (MulAut.conj g⁻¹).toMonoidHom
          let e : E' ≃* (Subgroup.zpowers (1 : G) ⊔ Q : Subgroup G) :=
            { toFun := fun x => ⟨(g⁻¹)⁻¹ * x.1 * g⁻¹, by
                rcases x.2 with ⟨h, hh, heq⟩
                have : (g⁻¹)⁻¹ * x.1 * g⁻¹ = h := by rw [← heq]; simp [mul_assoc]
                rwa [this]⟩
              invFun := fun h => ⟨g⁻¹ * h.1 * (g⁻¹)⁻¹, ⟨h.1, h.2, by simp⟩⟩
              left_inv := fun x => by ext; simp [mul_assoc]
              right_inv := fun h => by ext; simp [mul_assoc]
              map_mul' := fun x y => by ext; simp [mul_assoc] }
          have hconj_eq : indChar (Subgroup.zpowers (1 : G) ⊔ Q : Subgroup G) ψ =
              indChar E' (ψ ∘ e) :=
            indChar_conj_subgroup _ g⁻¹ ψ
          have hψ'_mem : (ψ ∘ e) ∈ charRing E' := comp_mem_charRing e.toMonoidHom hψ
          let E'_in_P : Subgroup P := E'.subgroupOf (P : Subgroup G)
          let eP : E'_in_P ≃* E' := Subgroup.subgroupOfEquivOfLe hE'_le
          have htrans := indChar_trans hE'_le (ψ ∘ e)
          refine ⟨0, zero_mem _, indChar E'_in_P (fun k => (ψ ∘ e) (eP k)),
            indChar_mem_charRing E'_in_P (comp_mem_charRing eP.toMonoidHom hψ'_mem), ?_⟩
          rw [zero_add]
          exact hconj_eq.trans htrans.symm
        · let CG : Subgroup G := Subgroup.centralizer ({c} : Set G)
          have hQ_le : Q ≤ CG := fun q hq =>
            Subgroup.mem_centralizer_iff.mpr (by intro h hh; rw [show h = c from hh]; exact hcomm q hq)
          let Q_in_CG : Subgroup CG := Q.subgroupOf CG
          have hQ_in_CG_p : IsPGroup p Q_in_CG :=
            hQp.of_injective (Subgroup.subgroupOfEquivOfLe hQ_le).toMonoidHom
              (Subgroup.subgroupOfEquivOfLe hQ_le).injective
          obtain ⟨S, hQS⟩ := hQ_in_CG_p.exists_le_sylow
          have hScyc : IsCyclic S := hF c hc1 hcop S
          have hQ_in_cyc : IsCyclic Q_in_CG :=
            isCyclic_of_injective (Subgroup.inclusion hQS) (Subgroup.inclusion_injective hQS)
          have hQcyc : IsCyclic Q :=
            isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hQ_le).toMonoidHom
              (Subgroup.subgroupOfEquivOfLe hQ_le).surjective
          have hEcyc : IsCyclic (Subgroup.zpowers c ⊔ Q : Subgroup G) :=
            isCyclic_sup_of_coprime_comm hcop hQp hQcyc hcomm
          refine ⟨indChar _ ψ, indChar_mem_cyclicIndSubgroup_of_cyclic _ hEcyc hψ, 0, zero_mem _, ?_⟩
          rw [indChar_zero, add_zero]
      | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by rw [indChar_zero, add_zero]⟩
      | add a b _ _ iha ihb =>
        rcases iha with ⟨α₁, hα₁, φ₁, hφ₁, ha⟩
        rcases ihb with ⟨α₂, hα₂, φ₂, hφ₂, hb⟩
        exact ⟨α₁ + α₂, add_mem hα₁ hα₂, φ₁ + φ₂, add_mem hφ₁ hφ₂,
          by rw [ha, hb, indChar_add]; abel⟩
      | neg a _ iha =>
        rcases iha with ⟨α₁, hα₁, φ₁, hφ₁, ha⟩
        exact ⟨-α₁, neg_mem hα₁, -φ₁, neg_mem hφ₁, by rw [ha, indChar_neg]; abel⟩
    obtain ⟨m, hm_ndvd, hm_mem⟩ := brauer_p_local_induction (G := G) p hp
    rcases hsplit _ hm_mem with ⟨α₀, hα₀, φ, hφ, hm_eq⟩
    have hcop : IsCoprime m (p : ℤ) :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hm_ndvd |>.symm
    rcases hcop with ⟨u, v, huv⟩
    intro χ hχ
    rcases hres χ hχ with ⟨c, αP, hαP, βP, hβP, hres_eq⟩
    let αG : G → ℂ := χ * α₀ - (c : ℂ) • α₀ + indChar (P : Subgroup G) (αP * φ)
    let βG : G → ℂ := indChar (P : Subgroup G) (βP * φ)
    have hmul_eq : (m : ℂ) • χ =
        ((c * m : ℤ) : ℂ) • trivChar G + αG + (p : ℂ) • βG := by
      have h1 : (m : ℂ) • χ = χ * ((m : ℂ) • trivChar G) := by
        ext g; simp [trivChar, mul_comm]
      have h2 : χ * indChar (P : Subgroup G) φ =
          (c : ℂ) • indChar (P : Subgroup G) φ +
          indChar (P : Subgroup G) (αP * φ) +
          (p : ℂ) • indChar (P : Subgroup G) (βP * φ) := by
        rw [mul_indChar (P : Subgroup G) (charRing_conj hχ) φ, hres_eq]
        have hdist : ((c : ℂ) • trivChar P + αP + (p : ℂ) • βP) * φ =
            (c : ℂ) • φ + αP * φ + (p : ℂ) • (βP * φ) := by
          ext x; simp [trivChar]; ring
        rw [hdist, indChar_add, indChar_add, indChar_smul, indChar_smul]
      have h3 : indChar (P : Subgroup G) φ = (m : ℂ) • trivChar G - α₀ :=
        eq_sub_of_add_eq' hm_eq.symm
      rw [h1, hm_eq, mul_add, h2, h3]
      ext g
      simp only [αG, βG, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
        trivChar, Pi.one_apply, Int.cast_mul]
      ring
    have hαG : αG ∈ cyclicIndSubgroup G :=
      add_mem
        (sub_mem (cyclicIndSubgroup_ideal_proved hχ hα₀) (intCast_smul_mem hα₀ c))
        (indChar_mem_cyclicIndSubgroup_of_mem (P : Subgroup G) (by
          have h := cyclicIndSubgroup_ideal_proved hφ hαP
          rwa [mul_comm] at h))
    have hβG : βG ∈ charRing G :=
      indChar_mem_charRing (P : Subgroup G) (charRing_mul_mem hβP hφ)
    refine ⟨u * (c * m), (u : ℂ) • αG, intCast_smul_mem hαG u,
      (u : ℂ) • βG + (v : ℂ) • χ, add_mem (intCast_smul_mem hβG u) (intCast_smul_mem hχ v), ?_⟩
    ext g
    have huvC : (u : ℂ) * (m : ℂ) + (v : ℂ) * (p : ℂ) = 1 := by exact_mod_cast huv
    have hmg : (m : ℂ) * χ g = ((c : ℂ) * (m : ℂ)) * trivChar G g + αG g + (p : ℂ) * βG g := by
      have h0 := congr_fun hmul_eq g
      rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, Int.cast_mul] at h0
      exact h0
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_mul]
    calc χ g = 1 * χ g := (one_mul _).symm
      _ = ((u : ℂ) * (m : ℂ) + (v : ℂ) * (p : ℂ)) * χ g := by rw [huvC]
      _ = (u : ℂ) * ((m : ℂ) * χ g) + (p : ℂ) * ((v : ℂ) * χ g) := by ring
      _ = (u : ℂ) * (((c : ℂ) * (m : ℂ)) * trivChar G g + αG g + (p : ℂ) * βG g) +
          (p : ℂ) * ((v : ℂ) * χ g) := by rw [hmg]
      _ = (u : ℂ) * ((c : ℂ) * (m : ℂ)) * trivChar G g + (u : ℂ) * αG g +
          (p : ℂ) * ((u : ℂ) * βG g + (v : ℂ) * χ g) := by ring

/-- **Lemma 2.2** (complete): cyclic Sylow full cyclic induction, necessity of `(F)`,
and `p`-local Brauer reduction to Sylow `P`. -/
theorem lem_2_2_brauer_proved {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (_hdvd : p ∣ Nat.card G) (P : Sylow p G) :
    (IsCyclic P → HasLocalFullCyclicInd G p) ∧
    (HasLocalPropertyR G p → HasLocalConditionF G p) ∧
    (HasLocalConditionF G p →
      (HasLocalPropertyR G p ↔
        ∀ χ ∈ charRing G, ∃ (c : ℤ) (α : P → ℂ), α ∈ cyclicIndSubgroup P ∧
          ∃ (β : P → ℂ), β ∈ charRing P ∧
            resChar (P : Subgroup G) χ = (c : ℂ) • trivChar P + α + (p : ℂ) • β)) :=
  ⟨hasLocalFullCyclicInd_of_isCyclic_sylow hp P,
   hasLocalConditionF_of_hasLocalPropertyR hp,
   hasLocalPropertyR_iff_resChar_sylow_of_hasLocalConditionF hp P⟩

end BrauerPLocalAndLemma22

end Rukolaine.Proofs
