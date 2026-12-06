/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.PolyNonvanishing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Sylow
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Maximal-Class `2`-Groups, Taussky's Theorem, and Classification of Nilpotent Rukolaine Groups

This module proves **Lemma 2.7(1)** (`lem_2_7_part1_proved`) and its reusable components:
- `hasPropertyR_of_isCyclic` and `hasPropertyR_C2sq`,
- Unified sufficiency `hasPropertyR_of_index_two_cyclic_and_abelianization_four`, yielding
  `hasPropertyR_dihedral_two_pow`, `hasPropertyR_quaternion_two_pow`, `hasPropertyR_semidihedral`,
- **Taussky's theorem** (`taussky_theorem`): every finite nonabelian `2`-group `P` with
  `Nat.card (Abelianization P) = 4` is isomorphic to `D_{2^n}`, `Q_{2^n}` (`n ≥ 3`), or
  `SD_{2^n}` (`n ≥ 4`),
- `abelian_pgroup_hasPropertyR_isCyclic_or_C2sq`: every finite abelian `p`-group with `(R)` is
  cyclic or `C_2^2`,
- **`lem_2_7_part1_proved`**: complete classification of finite nilpotent Rukolaine groups.
-/

@[expose] public section

noncomputable section

open scoped Classical BigOperators commutatorElement

namespace Rukolaine.Proofs

/-! ## Section 1: Character Inner Product Symmetry, Actual Multiplicity, and Sufficiency -/

section Sufficiency

lemma charInner_symm {G : Type*} [Group G] [Finite G] (χ ψ : G → ℂ) :
    charInner χ ψ = charInner ψ χ := by
  let _ : Fintype G := Fintype.ofFinite G
  unfold charInner
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  simp [mul_comm]

/-- For an actual character `χ` and an irreducible character `ψ`, `⟨χ, ψ⟩_G` is a natural number. -/
lemma exists_nat_charInner_of_isActualChar {G : Type*} [Group G] [Finite G]
    {χ ψ : G → ℂ} (hχ : IsActualChar G χ) (hψ : IsIrredChar G ψ) :
    ∃ k : ℕ, charInner χ ψ = (k : ℂ) := by
  rcases hχ with ⟨n, ρ, rfl⟩
  rcases hψ with ⟨m, σ, _, rfl⟩
  let _ : Fintype G := Fintype.ofFinite G
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ ρ
  exact ⟨Module.finrank ℂ (Representation.IntertwiningMap σ ρ), h⟩

/-- The degree `ψ 1` of an irreducible character is a positive natural number. -/
lemma exists_pos_nat_isIrredChar_one {G : Type*} [Group G] {ψ : G → ℂ}
    (hψ : IsIrredChar G ψ) : ∃ d : ℕ, 0 < d ∧ ψ 1 = (d : ℂ) := by
  rcases hψ with ⟨n, ρ, hIrr, rfl⟩
  have : Representation.IsIrreducible ρ := hIrr
  have hnt : Nontrivial (Fin n → ℂ) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hbot : (⊥ : Subrepresentation ρ) = ⊤ := by
      apply Subrepresentation.toSubmodule_injective
      ext v; exact ⟨fun _ => trivial, fun _ => Subsingleton.elim v 0⟩
    rcases hIrr.exists_pair_ne with ⟨a, b, hab⟩
    have ha : a = ⊥ ∨ a = ⊤ := hIrr.eq_bot_or_eq_top a
    have hb : b = ⊥ ∨ b = ⊤ := hIrr.eq_bot_or_eq_top b
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact hab (by simp [hbot])
  have hpos : 0 < Module.finrank ℂ (Fin n → ℂ) := Module.finrank_pos
  exact ⟨Module.finrank ℂ (Fin n → ℂ), hpos, ρ.char_one⟩

/-- An irreducible character of degree `1` is a `LinearChar`. -/
lemma exists_linearChar_of_isIrredChar_one_eq_one {G : Type*} [Group G] {ψ : G → ℂ}
    (hψ : IsIrredChar G ψ) (hdeg : ψ 1 = 1) : ∃ μ : LinearChar G, ψ = μ.toFunC := by
  rcases hψ with ⟨n, ρ, hIrr, rfl⟩
  have h1 : (n : ℂ) = 1 := by
    have := ρ.char_one
    rw [Module.finrank_fin_fun] at this
    exact this.symm.trans hdeg
  have hn : n = 1 := by exact_mod_cast h1
  subst hn
  let μ : LinearChar G :=
    { toFun := fun g =>
        Units.mk ((ρ g (fun _ => 1)) 0) ((ρ g⁻¹ (fun _ => 1)) 0)
          (by
            have hinv : ρ g (ρ g⁻¹ (fun _ => 1)) = (fun _ => 1) := by
              rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
            have hlin : ρ g⁻¹ (fun _ => 1) = ((ρ g⁻¹ (fun _ => 1)) 0) • (fun _ : Fin 1 => (1 : ℂ)) := by
              ext i; fin_cases i; simp
            rw [hlin, map_smul] at hinv
            simpa [mul_comm] using congr_fun hinv 0)
          (by
            have hinv : ρ g⁻¹ (ρ g (fun _ => 1)) = (fun _ => 1) := by
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
            have hlin : ρ g (fun _ => 1) = ((ρ g (fun _ => 1)) 0) • (fun _ : Fin 1 => (1 : ℂ)) := by
              ext i; fin_cases i; simp
            rw [hlin, map_smul] at hinv
            simpa [mul_comm] using congr_fun hinv 0)
      map_one' := by ext; simp
      map_mul' := fun g₁ g₂ => by
        ext
        change (ρ (g₁ * g₂) (fun _ => 1)) 0 = (ρ g₁ (fun _ => 1)) 0 * (ρ g₂ (fun _ => 1)) 0
        rw [map_mul, Module.End.mul_apply]
        have hlin : ρ g₂ (fun _ => 1) = ((ρ g₂ (fun _ => 1)) 0) • (fun _ : Fin 1 => (1 : ℂ)) := by
          ext i; fin_cases i; simp
        rw [hlin, map_smul]
        simp [mul_comm] }
  refine ⟨μ, ?_⟩
  ext g
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 1)), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, μ, LinearChar.toFunC]
  have hsingle : Pi.single (M := fun _ : Fin 1 => ℂ) 0 1 = fun _ => 1 := by
    ext i; fin_cases i; simp
  rw [hsingle]; rfl

/-- Every linear character is an irreducible character. -/
lemma linearChar_isIrredChar {G : Type*} [Group G] (μ : LinearChar G) :
    IsIrredChar G μ.toFunC := by
  let ρ : Representation ℂ G (Fin 1 → ℂ) :=
    { toFun := fun g => (μ g : ℂ) • LinearMap.id
      map_one' := by ext v i; simp
      map_mul' := fun g₁ g₂ => by ext v i; simp; ring }
  have hIrr : Representation.IsIrreducible ρ := by
    have hnt : Nontrivial (Subrepresentation ρ) :=
      ⟨⟨⊥, ⊤, fun hEq => by
        have hmem : (fun _ : Fin 1 => (1 : ℂ)) ∈ (⊥ : Subrepresentation ρ) := by rw [hEq]; trivial
        exact one_ne_zero (congr_fun hmem 0)⟩⟩
    exact
      { eq_bot_or_eq_top := fun W => by
          by_cases hbot : W.toSubmodule = ⊥
          · exact Or.inl (Subrepresentation.toSubmodule_injective hbot)
          · right
            apply Subrepresentation.toSubmodule_injective
            have hpos : 0 < Module.finrank ℂ W.toSubmodule :=
              Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hbot)
            have hle : Module.finrank ℂ W.toSubmodule ≤ 1 := by
              have := Submodule.finrank_le W.toSubmodule
              simpa [Module.finrank_fin_fun] using this
            have heq : Module.finrank ℂ W.toSubmodule = Module.finrank ℂ (Fin 1 → ℂ) := by
              rw [Module.finrank_fin_fun]; omega
            exact Submodule.eq_top_of_finrank_eq heq }
  refine ⟨1, ρ, hIrr, ?_⟩
  ext g
  simp [ρ, LinearChar.toFunC, Representation.character]

/-- Every finite cyclic group satisfies property `(R)` (in fact `R(G) = I(G)`). -/
theorem hasPropertyR_of_isCyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    HasPropertyR G := by
  intro χ hχ
  refine ⟨0, ?_⟩
  simp only [Int.cast_zero, zero_smul, sub_zero]
  have htop : IsCyclic (⊤ : Subgroup G) :=
    isCyclic_of_surjective Subgroup.topEquiv.symm.toMonoidHom Subgroup.topEquiv.symm.surjective
  have hres : resChar (⊤ : Subgroup G) χ ∈ charRing (⊤ : Subgroup G) := resChar_mem_charRing ⊤ hχ
  have hind := indChar_mem_cyclicIndSubgroup_of_cyclic (⊤ : Subgroup G) htop hres
  have heq : indChar (⊤ : Subgroup G) (resChar (⊤ : Subgroup G) χ) = χ := by
    ext g
    let _ : Fintype G := Fintype.ofFinite G
    unfold indChar resChar
    have hcard : Nat.card (⊤ : Subgroup G) = Nat.card G := Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [hcard]
    have hterm : ∀ x : G, (if h : x⁻¹ * g * x ∈ (⊤ : Subgroup G) then χ (⟨x⁻¹ * g * x, h⟩ : (⊤ : Subgroup G)).1 else 0) =
        χ g := fun x => by
      simp only [Subgroup.mem_top, ↓reduceDIte]
      simpa using charRing_conj hχ g x⁻¹
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_eq_nat_card, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
  rwa [heq] at hind

private lemma zmod2_two_nsmul_eq_zero (x : Fin 2 → ZMod 2) : (2 : ℕ) • x = 0 := by
  ext i
  change (2 : ℕ) • x i = 0
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [nsmul_eq_mul, Nat.cast_ofNat, h2, zero_mul]

private lemma zmod2_sub_eq_add_comm (a b : ZMod 2) : a - b = b + a := by
  fin_cases a <;> fin_cases b <;> decide

/-- `C_2^2` satisfies property `(R)`. -/
theorem hasPropertyR_C2sq :
    HasPropertyR (Multiplicative (Fin 2 → ZMod 2)) := by
  let G := Multiplicative (Fin 2 → ZMod 2)
  have hx2_all : ∀ x : G, x ^ 2 = 1 := fun x => by
    change Multiplicative.ofAdd ((2 : ℕ) • Multiplicative.toAdd x) = 1
    rw [zmod2_two_nsmul_eq_zero]; rfl
  have hgen : ∀ μ : LinearChar G, ∃ c : ℤ, μ.toFunC - (c : ℂ) • trivChar G ∈ cyclicIndSubgroup G := by
    intro μ
    by_cases h1 : μ = 1
    · subst h1
      refine ⟨1, ?_⟩
      have : (1 : LinearChar G).toFunC - ((1 : ℤ) : ℂ) • trivChar G = 0 := by
        ext x; simp [LinearChar.toFunC, trivChar]
      rw [this]; exact zero_mem _
    · have hex_g : ∃ g : G, g ≠ 1 ∧ μ g = 1 := by
        let e0 : G := Multiplicative.ofAdd ![1, 0]
        let e1 : G := Multiplicative.ofAdd ![0, 1]
        have hpm : ∀ x : G, μ x = 1 ∨ μ x = -1 := fun x => by
          have h2 : (μ x : ℂ) ^ 2 = 1 := by
            have := congr_arg (fun z : G => (μ z : ℂ)) (hx2_all x)
            simpa [map_pow] using this
          rcases sq_eq_one_iff.mp h2 with h | h
          · exact Or.inl (Units.ext h)
          · exact Or.inr (Units.ext h)
        rcases hpm e0 with h0 | h0
        · exact ⟨e0, by decide, h0⟩
        · rcases hpm e1 with h1' | h1'
          · exact ⟨e1, by decide, h1'⟩
          · refine ⟨e0 * e1, by decide, ?_⟩
            rw [map_mul, h0, h1']; simp
      rcases hex_g with ⟨g, hg1, hμg⟩
      let C : Subgroup G := Subgroup.zpowers g
      have hC_card : Nat.card C = 2 := by
        rw [Nat.card_zpowers]
        have hdvd : orderOf g ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (hx2_all g)
        have hne1 : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.mp h)
        have hpos : 0 < orderOf g := orderOf_pos g
        have hle := Nat.le_of_dvd (by decide) hdvd
        omega
      have hind_mem : indChar C (trivChar C) ∈ cyclicIndSubgroup G :=
        indChar_mem_cyclicIndSubgroup_of_cyclic C inferInstance (trivChar_mem_charRing C)
      have hind_eq : indChar C (trivChar C) = trivChar G + μ.toFunC := by
        ext x
        have hcomm : IsMulCommutative G := inferInstance
        have hcardG : Nat.card G = 4 := by
          rw [Nat.card_eq_fintype_card]; decide
        have hind_x : indChar C (trivChar C) x = if x ∈ C then 2 else 0 := by
          let _ : Fintype G := Fintype.ofFinite G
          unfold indChar trivChar
          have hconj : ∀ y : G, y⁻¹ * x * y = x := fun y => by
            rw [hcomm.is_comm.comm y⁻¹ x, mul_assoc, inv_mul_cancel, mul_one]
          simp_rw [hconj]
          by_cases hx : x ∈ C
          · simp only [hx, ↓reduceDIte, Pi.one_apply, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_one]
            rw [Fintype.card_eq_nat_card, hcardG, hC_card]
            norm_num
          · simp [hx]
        rw [hind_x]
        have hker_eq : C = μ.ker := by
          apply Subgroup.eq_of_le_of_card_ge
          · rw [Subgroup.zpowers_le]; exact hμg
          · have hlt : μ.ker < ⊤ := by
              rw [lt_top_iff_ne_top]
              intro htop
              apply h1
              exact MonoidHom.ext fun z => by
                have hz : z ∈ μ.ker := by rw [htop]; trivial
                exact hz
            have hdvd : Nat.card μ.ker ∣ 4 := by rw [← hcardG]; exact Subgroup.card_subgroup_dvd_card μ.ker
            have hlt_card : Nat.card μ.ker < 4 := by
              have hne : Nat.card μ.ker ≠ Nat.card G := by
                intro heq
                exact hlt.ne (Subgroup.eq_top_of_card_eq μ.ker heq)
              have hle : Nat.card μ.ker ≤ 4 := Nat.le_of_dvd (by decide) hdvd
              omega
            have hle_card : Nat.card C ≤ Nat.card μ.ker :=
              Nat.card_le_card_of_injective (Subgroup.inclusion (Subgroup.zpowers_le.mpr hμg))
                (Subgroup.inclusion_injective _)
            rw [hC_card] at hle_card
            rcases hdvd with ⟨t, ht⟩
            have hle3 : Nat.card μ.ker ≤ 3 := by omega
            have ht2 : t = 2 := by
              have : t ≠ 0 := by rintro rfl; simp at ht
              have : t ≠ 1 := by rintro rfl; omega
              have : t ≤ 2 := by nlinarith
              omega
            rw [ht2] at ht
            omega
        have hμ_pm : μ x = 1 ∨ μ x = -1 := by
          have h2 : (μ x : ℂ) ^ 2 = 1 := by
            have := congr_arg (fun z : G => (μ z : ℂ)) (hx2_all x)
            simpa [map_pow] using this
          rcases sq_eq_one_iff.mp h2 with h | h
          · exact Or.inl (Units.ext h)
          · exact Or.inr (Units.ext h)
        by_cases hx : x ∈ C
        · have hμx : μ x = 1 := by rwa [hker_eq] at hx
          simp [hx, trivChar, LinearChar.toFunC, hμx]
          norm_num
        · have hx' : x ∉ μ.ker := by rwa [← hker_eq]
          have hμx : μ x = -1 := hμ_pm.resolve_left hx'
          simp [hx, trivChar, LinearChar.toFunC, hμx]
      refine ⟨-1, ?_⟩
      have hsub : μ.toFunC - ((-1 : ℤ) : ℂ) • trivChar G = indChar C (trivChar C) := by
        rw [hind_eq]; ext x; simp [trivChar]; ring
      rwa [hsub]
  intro χ hχ
  have : IsMulCommutative G := inferInstance
  rw [charRing_eq_closure_linearChar_of_comm] at hχ
  induction hχ using AddSubgroup.closure_induction with
  | mem a ha =>
    rcases ha with ⟨μ, rfl⟩
    exact hgen μ
  | zero => exact ⟨0, by simp [zero_mem]⟩
  | add a b _ _ iha ihb =>
    rcases iha with ⟨ca, ha⟩
    rcases ihb with ⟨cb, hb⟩
    refine ⟨ca + cb, ?_⟩
    have heq : a + b - ((ca + cb : ℤ) : ℂ) • trivChar G =
        (a - (ca : ℂ) • trivChar G) + (b - (cb : ℂ) • trivChar G) := by
      ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add]; ring
    change a + b - ((ca + cb : ℤ) : ℂ) • trivChar G ∈ cyclicIndSubgroup G
    rw [heq]; exact add_mem ha hb
  | neg a _ iha =>
    rcases iha with ⟨ca, ha⟩
    refine ⟨-ca, ?_⟩
    have heq : -a - ((-ca : ℤ) : ℂ) • trivChar G = -(a - (ca : ℂ) • trivChar G) := by
      ext x; simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_neg]; ring
    change -a - ((-ca : ℤ) : ℂ) • trivChar G ∈ cyclicIndSubgroup G
    rw [heq]; exact neg_mem ha

/-- **Unified sufficiency theorem**: any finite group `G` having an index-2 cyclic subgroup `A`
and abelianization of order `4` and exponent `2` (`G/G' ≅ C_2^2`) satisfies property `(R)`.
Covers `D_{2^n}`, `Q_{2^n}` (`n ≥ 3`), and `SD_{2^n}` (`n ≥ 4`) uniformly! -/
theorem hasPropertyR_of_index_two_cyclic_and_abelianization_four
    {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) (hA_idx : A.index = 2) (hA_cyc : IsCyclic A)
    (hAb_card : Nat.card (Abelianization G) = 4)
    (hAb_exp : ∀ x : Abelianization G, x ^ 2 = 1) :
    HasPropertyR G := by
  -- Step 1: Every nonlinear irreducible character `ψ` of `G` lies in `I(G)`.
  have hnonlin : ∀ ψ : G → ℂ, IsIrredChar G ψ → ψ 1 ≠ 1 → ψ ∈ cyclicIndSubgroup G := by
    intro ψ hψ hdeg1
    obtain ⟨d, hd_pos, hd_eq⟩ := exists_pos_nat_isIrredChar_one hψ
    have hd_ge2 : 2 ≤ d := by
      by_contra hlt
      have hd1 : d = 1 := by omega
      apply hdeg1; rw [hd_eq, hd1]; simp
    -- Restrict `ψ` to cyclic `A`; pick a linear constituent `μ` of `Res_A^G(ψ)`.
    have hres_ne : resChar A ψ ≠ 0 := by
      intro h0
      have := congr_fun h0 1
      change ψ 1 = 0 at this
      rw [hd_eq] at this
      exact (Nat.cast_ne_zero.mpr hd_pos.ne') this
    have hex_μ : ∃ μ : LinearChar A, charInner (resChar A ψ) μ.toFunC ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hres_ne
      rw [classFunction_fourier_expansion (charRing_conj (resChar_mem_charRing A (by
        rw [charRing_eq_closure_isIrredChar]; exact AddSubgroup.subset_closure hψ)))]
      refine Finset.sum_eq_zero fun φ _ => ?_
      have : IsMulCommutative A := inferInstance
      obtain ⟨μ, hμ⟩ := isIrredChar_eq_linearChar_of_comm φ.2
      rw [hμ, hall μ, zero_smul]
    rcases hex_μ with ⟨μ, hμ_ne⟩
    have hμ_inner_ne : charInner (indChar A μ.toFunC) ψ ≠ 0 := by
      rw [charInner_indChar_left A μ.toFunC (charRing_conj (by
        rw [charRing_eq_closure_isIrredChar]; exact AddSubgroup.subset_closure hψ)),
        charInner_symm]
      exact hμ_ne
    -- `indChar A μ.toFunC` is an actual character of degree `[G : A] = 2`.
    have hind_act : IsActualChar G (indChar A μ.toFunC) := by
      rcases linearChar_isActualChar μ with ⟨m, ρ, hρ⟩
      rw [hρ]; exact indChar_isActualChar A ρ
    have hind_deg : indChar A μ.toFunC 1 = 2 := by
      let _ : Fintype G := Fintype.ofFinite G
      have hAne : (Nat.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hmul : (Nat.card A : ℂ) * (A.index : ℂ) = (Nat.card G : ℂ) := by
        exact_mod_cast Subgroup.card_mul_index A
      unfold indChar
      have hterm : ∀ x : G, (if h : x⁻¹ * 1 * x ∈ A then μ.toFunC ⟨x⁻¹ * 1 * x, h⟩ else 0) = 1 := by
        intro x
        have h1 : x⁻¹ * 1 * x = 1 := by group
        have hm : x⁻¹ * 1 * x ∈ A := by rw [h1]; exact A.one_mem
        simp only [hm, ↓reduceDIte, LinearChar.toFunC]
        have hsub : (⟨x⁻¹ * 1 * x, hm⟩ : A) = 1 := Subtype.ext h1
        rw [hsub, map_one, Units.val_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [Fintype.card_eq_nat_card, ← hmul, ← mul_assoc, inv_mul_cancel₀ hAne, one_mul, hA_idx]
      norm_num
    -- Expand `indChar A μ.toFunC` in `Irr(G)`; degree comparison forces `indChar A μ.toFunC = ψ`!
    let _ : Fintype {φ : G → ℂ // IsIrredChar G φ} := Fintype.ofFinite _
    have hfour := classFunction_fourier_expansion (charRing_conj (AddSubgroup.subset_closure hind_act))
    have hcoeff : ∀ φ : {φ : G → ℂ // IsIrredChar G φ}, ∃ m : ℕ, charInner (indChar A μ.toFunC) φ.1 = (m : ℂ) :=
      fun φ => exists_nat_charInner_of_isActualChar hind_act φ.2
    choose m hm using hcoeff
    have hdeg_all : ∀ φ : {φ : G → ℂ // IsIrredChar G φ}, ∃ k : ℕ, 0 < k ∧ φ.1 1 = (k : ℂ) :=
      fun φ => exists_pos_nat_isIrredChar_one φ.2
    choose k hk_pos hk_eq using hdeg_all
    have hsum_deg : ∑ φ : {φ : G → ℂ // IsIrredChar G φ}, m φ * k φ = 2 := by
      have h1 := congr_fun hfour 1
      rw [hind_deg] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hm, hk_eq] at h1
      have hcast : ((2 : ℕ) : ℂ) = ((∑ φ : {φ : G → ℂ // IsIrredChar G φ}, m φ * k φ : ℕ) : ℂ) := by
        simpa using h1
      exact (Nat.cast_injective hcast).symm
    let ψs : {φ : G → ℂ // IsIrredChar G φ} := ⟨ψ, hψ⟩
    have hmψ_pos : 0 < m ψs := by
      by_contra h0
      have hm0 : m ψs = 0 := by omega
      apply hμ_inner_ne
      rw [hm ψs, hm0]; simp
    have hkψ_eq : k ψs = d := Nat.cast_injective ((hk_eq ψs).symm.trans hd_eq)
    have hle_sum : m ψs * k ψs ≤ 2 := by
      rw [← hsum_deg]
      exact Finset.single_le_sum (f := fun φ => m φ * k φ) (fun φ _ => Nat.zero_le _) (Finset.mem_univ ψs)
    have hmk_ge2 : 2 ≤ m ψs * k ψs := by
      rw [hkψ_eq]
      exact Nat.le_trans hd_ge2 (Nat.le_mul_of_pos_left d hmψ_pos)
    have hmψ_eq1 : m ψs = 1 := by nlinarith
    have hmk_eq2 : m ψs * k ψs = 2 := by omega
    have hothers : ∀ φ : {φ : G → ℂ // IsIrredChar G φ}, φ ≠ ψs → m φ = 0 := by
      intro φ hne
      have hpair : m ψs * k ψs + m φ * k φ ≤ 2 := by
        rw [← hsum_deg]
        have hsub : ({ψs, φ} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun φ => m φ * k φ) hsub
          (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hne.symm] at hle
        exact hle
      have hprod0 : m φ * k φ = 0 := by omega
      exact (Nat.mul_eq_zero.mp hprod0).resolve_right (hk_pos φ).ne'
    have hind_eq_ψ : indChar A μ.toFunC = ψ := by
      rw [hfour]
      rw [Finset.sum_eq_single ψs]
      · rw [hm ψs, hmψ_eq1]; simp [ψs]
      · intro φ _ hne; rw [hm φ, hothers φ hne]; simp
      · intro h; exact absurd (Finset.mem_univ ψs) h
    rw [← hind_eq_ψ]
    exact AddSubgroup.subset_closure ⟨A, hA_cyc, μ, rfl⟩
  -- Step 2: Every linear character `μ : LinearChar G` lies in `ℤ · 1_G + I(G)`.
  have hlin : ∀ μ : LinearChar G, ∃ c : ℤ, μ.toFunC - (c : ℂ) • trivChar G ∈ cyclicIndSubgroup G := by
    intro μ
    by_cases hμ1 : μ = 1
    · subst hμ1
      refine ⟨1, ?_⟩
      have : (1 : LinearChar G).toFunC - ((1 : ℤ) : ℂ) • trivChar G = 0 := by
        ext x; simp [LinearChar.toFunC, trivChar]
      rw [this]; exact zero_mem _
    · -- Factor `μ` through `Abelianization G` (order 4, exponent 2) and pick `g ∈ G` with `μ g = 1`
      -- and `Abelianization.of g ≠ 1`.
      have : Finite (Abelianization G) := Quotient.finite _
      let μbar : Abelianization G →* ℂˣ := Abelianization.lift μ
      have hμbar_ne : μbar ≠ 1 := by
        intro h1; apply hμ1
        exact MonoidHom.ext fun x => by
          have := congr_arg (fun f : Abelianization G →* ℂˣ => f (Abelianization.of x)) h1
          simpa [μbar] using this
      have hker_card : Nat.card μbar.ker = 2 := by
        have : Finite μbar.range := Set.finite_range μbar
        have hker_lt : μbar.ker < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop; apply hμbar_ne
          exact MonoidHom.ext fun x => by
            have hx : x ∈ μbar.ker := by rw [htop]; trivial
            exact hx
        have him_le : Nat.card μbar.range ≤ 2 := by
          let f : μbar.range → Bool := fun u => decide (u.1 = 1)
          have hfinj : Function.Injective f := by
            rintro ⟨u₁, ⟨x₁, rfl⟩⟩ ⟨u₂, ⟨x₂, rfl⟩⟩ hEq
            have hpm : ∀ x : Abelianization G, μbar x = 1 ∨ μbar x = -1 := fun x => by
              have h2 : (μbar x : ℂ) ^ 2 = 1 := by
                have hx2 := congr_arg (fun z : Abelianization G => (μbar z : ℂ)) (hAb_exp x)
                simpa [map_pow] using hx2
              rcases sq_eq_one_iff.mp h2 with h | h
              · exact Or.inl (Units.ext h)
              · exact Or.inr (Units.ext h)
            have hiff : (μbar x₁ = 1) ↔ (μbar x₂ = 1) := decide_eq_decide.mp hEq
            have hneg1 : (-1 : ℂˣ) ≠ 1 := fun h => by
              have : (-1 : ℂ) = 1 := congr_arg Units.val h
              norm_num at this
            apply Subtype.ext
            rcases hpm x₁ with h1 | h1 <;> rcases hpm x₂ with h2 | h2
            · exact h1.trans h2.symm
            · exfalso; exact hneg1 (h2.symm.trans (hiff.mp h1))
            · exfalso; exact hneg1 (h1.symm.trans (hiff.mpr h2))
            · exact h1.trans h2.symm
          have hle := Nat.card_le_card_of_injective f hfinj
          simpa using hle
        have hlag : Nat.card μbar.ker * μbar.ker.index = 4 := by
          rw [← hAb_card]; exact Subgroup.card_mul_index μbar.ker
        have hidx : μbar.ker.index = Nat.card μbar.range :=
          Nat.card_congr (QuotientGroup.quotientKerEquivRange μbar).toEquiv
        rw [hidx] at hlag
        have hlt4 : Nat.card μbar.ker < 4 := by
          have hne : Nat.card μbar.ker ≠ 4 := fun h4 =>
            hker_lt.ne (Subgroup.eq_top_of_card_eq μbar.ker (h4.trans hAb_card.symm))
          have hle : Nat.card μbar.ker ≤ 4 := by
            have := Subgroup.card_subgroup_dvd_card μbar.ker
            rw [hAb_card] at this
            exact Nat.le_of_dvd (by decide) this
          omega
        have hpos : 0 < Nat.card μbar.range := Nat.card_pos
        have hr2 : Nat.card μbar.range = 2 := by
          have : Nat.card μbar.range ≠ 1 := by rintro h1; rw [h1, mul_one] at hlag; omega
          omega
        rw [hr2] at hlag
        omega
      have hex_ab : ∃ y : Abelianization G, y ≠ 1 ∧ μbar y = 1 := by
        have hnt : Nontrivial μbar.ker := by
          rw [← Finite.one_lt_card_iff_nontrivial]; omega
        obtain ⟨⟨y, hy⟩, hne⟩ := exists_ne (1 : μbar.ker)
        exact ⟨y, fun h1 => hne (Subtype.ext h1), hy⟩
      rcases hex_ab with ⟨y, hy1, hμy⟩
      obtain ⟨g, hg_eq⟩ := QuotientGroup.mk_surjective y
      have hof_g : Abelianization.of g = y := hg_eq
      have hμg : μ g = 1 := by
        have h1 : μbar (Abelianization.of g) = 1 := by rw [hof_g]; exact hμy
        simpa [μbar] using h1
      let C : Subgroup G := Subgroup.zpowers g
      have hind_mem : indChar C (trivChar C) ∈ cyclicIndSubgroup G :=
        indChar_mem_cyclicIndSubgroup_of_cyclic C inferInstance (trivChar_mem_charRing C)
      let _ : Fintype {φ : G → ℂ // IsIrredChar G φ} := Fintype.ofFinite _
      have hfour := classFunction_fourier_expansion
        (charRing_conj (cyclicIndSubgroup_le_charRing G hind_mem))
      have hlin_mult : ∀ lam : LinearChar G,
          charInner (indChar C (trivChar C)) lam.toFunC =
            if lam = 1 ∨ lam = μ then 1 else 0 := by
        intro lam
        rw [charInner_indChar_left C (trivChar C) (charRing_conj (linearChar_mem_charRing lam))]
        have hres_inner : charInner (trivChar C) (resChar C lam.toFunC) = if lam g = 1 then 1 else 0 := by
          have hlam_res : resChar C lam.toFunC = LinearChar.toFunC (lam.comp C.subtype) := rfl
          rw [hlam_res]
          have h1_eq : trivChar C = (1 : LinearChar C).toFunC := by
            ext x; simp [trivChar, LinearChar.toFunC]
          rw [h1_eq, charInner_isIrredChar (linearChar_isIrredChar 1) (linearChar_isIrredChar _)]
          by_cases hlamg : lam g = 1
          · have hEq : (1 : LinearChar C).toFunC = LinearChar.toFunC (lam.comp C.subtype) := by
              ext ⟨x, ⟨k, hk⟩⟩
              dsimp only at hk
              simp [LinearChar.toFunC, ← hk, map_zpow, hlamg]
            simp [hlamg, hEq]
          · have hNe : (1 : LinearChar C).toFunC ≠ LinearChar.toFunC (lam.comp C.subtype) := by
              intro hEq
              apply hlamg
              have := congr_fun hEq ⟨g, Subgroup.mem_zpowers g⟩
              exact Units.ext (by simpa [LinearChar.toFunC] using this.symm)
            simp [hlamg, hNe]
        rw [hres_inner]
        have hiff : lam g = 1 ↔ lam = 1 ∨ lam = μ := by
          constructor
          · intro hlamg
            by_cases hlam1 : lam = 1
            · exact Or.inl hlam1
            · right
              let lambar : Abelianization G →* ℂˣ := Abelianization.lift lam
              have hlam_eq_μ : lambar = μbar := by
                have hpm : ∀ (f : Abelianization G →* ℂˣ) (z : Abelianization G), f z = 1 ∨ f z = -1 := by
                  intro f z
                  have h2 : (f z : ℂ) ^ 2 = 1 := by
                    have hz2 := congr_arg (fun w : Abelianization G => (f w : ℂ)) (hAb_exp z)
                    simpa [map_pow] using hz2
                  rcases sq_eq_one_iff.mp h2 with h | h
                  · exact Or.inl (Units.ext h)
                  · exact Or.inr (Units.ext h)
                have hlamker_card : Nat.card lambar.ker = 2 := by
                  have : Finite lambar.range := Set.finite_range lambar
                  have hlambar_ne : lambar ≠ 1 := by
                    intro h1; apply hlam1
                    exact MonoidHom.ext fun x => by
                      have := congr_arg (fun f : Abelianization G →* ℂˣ => f (Abelianization.of x)) h1
                      simpa [lambar] using this
                  have hker_lt : lambar.ker < ⊤ := by
                    rw [lt_top_iff_ne_top]; intro htop; apply hlambar_ne
                    exact MonoidHom.ext fun x => by
                      have hx : x ∈ lambar.ker := by rw [htop]; trivial
                      exact hx
                  have him_le : Nat.card lambar.range ≤ 2 := by
                    let f : lambar.range → Bool := fun u => decide (u.1 = 1)
                    have hfinj : Function.Injective f := by
                      rintro ⟨u₁, ⟨x₁, rfl⟩⟩ ⟨u₂, ⟨x₂, rfl⟩⟩ hEq
                      have hiff' : (lambar x₁ = 1) ↔ (lambar x₂ = 1) :=
                        decide_eq_decide.mp hEq
                      have hneg1 : (-1 : ℂˣ) ≠ 1 := fun h => by
                        have : (-1 : ℂ) = 1 := congr_arg Units.val h
                        norm_num at this
                      apply Subtype.ext
                      rcases hpm lambar x₁ with h1 | h1 <;> rcases hpm lambar x₂ with h2 | h2
                      · exact h1.trans h2.symm
                      · exfalso; exact hneg1 (h2.symm.trans (hiff'.mp h1))
                      · exfalso; exact hneg1 (h1.symm.trans (hiff'.mpr h2))
                      · exact h1.trans h2.symm
                    simpa using Nat.card_le_card_of_injective f hfinj
                  have hlag : Nat.card lambar.ker * lambar.ker.index = 4 := by
                    rw [← hAb_card]; exact Subgroup.card_mul_index lambar.ker
                  have hidx' : lambar.ker.index = Nat.card lambar.range :=
                    Nat.card_congr (QuotientGroup.quotientKerEquivRange lambar).toEquiv
                  rw [hidx'] at hlag
                  have hlt4 : Nat.card lambar.ker < 4 := by
                    have hne : Nat.card lambar.ker ≠ 4 := fun h4 =>
                      hker_lt.ne (Subgroup.eq_top_of_card_eq lambar.ker (h4.trans hAb_card.symm))
                    have hle : Nat.card lambar.ker ≤ 4 := by
                      have := Subgroup.card_subgroup_dvd_card lambar.ker
                      rw [hAb_card] at this
                      exact Nat.le_of_dvd (by decide) this
                    omega
                  have hpos : 0 < Nat.card lambar.range := Nat.card_pos
                  have hr2 : Nat.card lambar.range = 2 := by
                    have : Nat.card lambar.range ≠ 1 := by rintro h1; rw [h1, mul_one] at hlag; omega
                    omega
                  rw [hr2] at hlag
                  omega
                have hzg_card : Nat.card (Subgroup.zpowers (Abelianization.of g)) = 2 := by
                  rw [Nat.card_zpowers]
                  have hdvd : orderOf (Abelianization.of g) ∣ 2 :=
                    orderOf_dvd_iff_pow_eq_one.mpr (hAb_exp _)
                  have hne1 : orderOf (Abelianization.of g) ≠ 1 := fun h =>
                    hy1 (hof_g.symm.trans (orderOf_eq_one_iff.mp h))
                  have hpos : 0 < orderOf (Abelianization.of g) := orderOf_pos _
                  have hle := Nat.le_of_dvd (by decide) hdvd
                  omega
                have hker_eq_lam : Subgroup.zpowers (Abelianization.of g) = lambar.ker :=
                  Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (by simpa [lambar] using hlamg))
                    (by rw [hzg_card, hlamker_card])
                have hker_eq_μ : Subgroup.zpowers (Abelianization.of g) = μbar.ker :=
                  Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (by rw [hof_g]; exact hμy))
                    (by rw [hzg_card, hker_card])
                have hkers : lambar.ker = μbar.ker := hker_eq_lam.symm.trans hker_eq_μ
                exact MonoidHom.ext fun z => by
                  by_cases hz : z ∈ μbar.ker
                  · have hz' : z ∈ lambar.ker := by rwa [hkers]
                    exact hz'.trans hz.symm
                  · have hz' : z ∉ lambar.ker := by rwa [hkers]
                    exact (hpm lambar z).resolve_left hz' |>.trans ((hpm μbar z).resolve_left hz).symm
              exact MonoidHom.ext fun x => by
                have := congr_arg (fun f : Abelianization G →* ℂˣ => f (Abelianization.of x)) hlam_eq_μ
                simpa [lambar, μbar] using this
          · rintro (rfl | rfl)
            · simp
            · exact hμg
        simp [hiff]
      -- Split the Fourier sum of `indChar C 1` into `{1_G, μ}` and nonlinear irreducibles.
      let S_nl : G → ℂ := ∑ φ ∈ Finset.univ.filter (fun φ : {φ : G → ℂ // IsIrredChar G φ} => φ.1 1 ≠ 1),
        charInner (indChar C (trivChar C)) φ.1 • φ.1
      have hSnl_mem : S_nl ∈ cyclicIndSubgroup G := by
        refine sum_mem fun φ hφ => ?_
        obtain ⟨k, hk⟩ := exists_int_charInner_of_mem_charRing
          (cyclicIndSubgroup_le_charRing G hind_mem) φ.2
        rw [hk]
        exact intCast_smul_mem (hnonlin φ.1 φ.2 (Finset.mem_filter.mp hφ).2) k
      have hsplit : indChar C (trivChar C) = trivChar G + μ.toFunC + S_nl := by
        rw [hfour]
        let s1 := Finset.univ.filter (fun φ : {φ : G → ℂ // IsIrredChar G φ} => φ.1 1 = 1)
        let s2 := Finset.univ.filter (fun φ : {φ : G → ℂ // IsIrredChar G φ} => φ.1 1 ≠ 1)
        have hpart : (∑ φ : {φ : G → ℂ // IsIrredChar G φ},
            charInner (indChar C (trivChar C)) φ.1 • φ.1) =
            (∑ φ ∈ s1, charInner (indChar C (trivChar C)) φ.1 • φ.1) + S_nl := by
          simpa [s1, s2, S_nl] using
            (Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun φ : {φ : G → ℂ // IsIrredChar G φ} => φ.1 1 = 1)
              (fun φ => charInner (indChar C (trivChar C)) φ.1 • φ.1)).symm
        rw [hpart]
        congr 1
        let φ1 : {φ : G → ℂ // IsIrredChar G φ} := ⟨trivChar G, linearChar_isIrredChar 1⟩
        let φμ : {φ : G → ℂ // IsIrredChar G φ} := ⟨μ.toFunC, linearChar_isIrredChar μ⟩
        have hne1μ : φ1 ≠ φμ := by
          intro hEq; apply hμ1
          exact MonoidHom.ext fun x => Units.ext (by
            have := congr_fun (congr_arg Subtype.val hEq) x
            simpa [φ1, φμ, trivChar, LinearChar.toFunC] using this.symm)
        have hφ1_mem : φ1 ∈ s1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [φ1, trivChar]⟩
        have hφμ_mem : φμ ∈ s1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [φμ, LinearChar.toFunC]⟩
        have hpair_sub : ({φ1, φμ} : Finset _) ⊆ s1 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hφ1_mem
          · rw [Finset.mem_singleton.mp hx']; exact hφμ_mem
        have hsum_s1 : (∑ φ ∈ s1, charInner (indChar C (trivChar C)) φ.1 • φ.1) =
            ∑ φ ∈ ({φ1, φμ} : Finset _), charInner (indChar C (trivChar C)) φ.1 • φ.1 := by
          symm
          refine Finset.sum_subset hpair_sub ?_
          intro φ hφs1 hφnot
          obtain ⟨lam, hlam⟩ := exists_linearChar_of_isIrredChar_one_eq_one φ.2 (Finset.mem_filter.mp hφs1).2
          have hlam1 : lam ≠ 1 := by
            intro h1; apply hφnot
            have : φ = φ1 := Subtype.ext (by rw [hlam, h1]; ext x; simp [φ1, trivChar, LinearChar.toFunC])
            rw [this]; exact Finset.mem_insert_self _ _
          have hlamμ : lam ≠ μ := by
            intro h2; apply hφnot
            have : φ = φμ := Subtype.ext (by rw [hlam, h2])
            rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rw [hlam, hlin_mult lam, ite_eq_right_iff.mpr (fun h => absurd h (not_or.mpr ⟨hlam1, hlamμ⟩)), zero_smul]
        rw [hsum_s1, Finset.sum_pair hne1μ]
        have h1_c : charInner (indChar C (trivChar C)) φ1.1 = 1 := by
          have : φ1.1 = (1 : LinearChar G).toFunC := by ext x; simp [φ1, trivChar, LinearChar.toFunC]
          rw [this, hlin_mult 1]; simp
        have hμ_c : charInner (indChar C (trivChar C)) φμ.1 = 1 := by
          change charInner (indChar C (trivChar C)) μ.toFunC = 1
          rw [hlin_mult μ]; simp
        rw [h1_c, hμ_c, one_smul, one_smul]
      refine ⟨-1, ?_⟩
      have heq : μ.toFunC - ((-1 : ℤ) : ℂ) • trivChar G = indChar C (trivChar C) - S_nl := by
        rw [hsplit]; ext x; simp [trivChar]; ring
      rw [heq]
      exact sub_mem hind_mem hSnl_mem
  -- Step 3: Close over `charRing G = closure {ψ | IsIrredChar G ψ}`.
  intro χ hχ
  rw [charRing_eq_closure_isIrredChar] at hχ
  induction hχ using AddSubgroup.closure_induction with
  | mem a ha =>
    by_cases hdeg : a 1 = 1
    · obtain ⟨μ, rfl⟩ := exists_linearChar_of_isIrredChar_one_eq_one ha hdeg
      exact hlin μ
    · exact ⟨0, by simpa using hnonlin a ha hdeg⟩
  | zero => exact ⟨0, by simp [zero_mem]⟩
  | add a b _ _ iha ihb =>
    rcases iha with ⟨ca, ha⟩
    rcases ihb with ⟨cb, hb⟩
    refine ⟨ca + cb, ?_⟩
    have heq : a + b - ((ca + cb : ℤ) : ℂ) • trivChar G =
        (a - (ca : ℂ) • trivChar G) + (b - (cb : ℂ) • trivChar G) := by
      ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add]; ring
    rw [heq]; exact add_mem ha hb
  | neg a _ iha =>
    rcases iha with ⟨ca, ha⟩
    refine ⟨-ca, ?_⟩
    have heq : -a - ((-ca : ℤ) : ℂ) • trivChar G = -(a - (ca : ℂ) • trivChar G) := by
      ext x; simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_neg]; ring
    rw [heq]; exact neg_mem ha

/-- Helper: if `φ : G →* Multiplicative (Fin 2 → ZMod 2)` is surjective and `ker φ ≤ commutator G`,
then `Nat.card (Abelianization G) = 4` and `∀ x : Abelianization G, x ^ 2 = 1`. -/
private lemma abelianization_four_of_surj_C2sq {G : Type*} [Group G] [Finite G]
    (φ : G →* Multiplicative (Fin 2 → ZMod 2)) (hsurj : Function.Surjective φ)
    (hker : φ.ker ≤ commutator G) :
    Nat.card (Abelianization G) = 4 ∧ ∀ x : Abelianization G, x ^ 2 = 1 := by
  have hker_eq : φ.ker = commutator G := by
    apply le_antisymm hker
    rw [commutator, Subgroup.commutator_le]
    intro a _ b _
    change φ (a * b * a⁻¹ * b⁻¹) = 1
    have hcomm : IsMulCommutative (Multiplicative (Fin 2 → ZMod 2)) := inferInstance
    have hcom : φ a * φ b = φ b * φ a := hcomm.is_comm.comm _ _
    simp only [map_mul, map_inv]
    calc φ a * φ b * (φ a)⁻¹ * (φ b)⁻¹
        = φ b * φ a * (φ a)⁻¹ * (φ b)⁻¹ := by rw [hcom]
      _ = 1 := by group
  let e : Abelianization G ≃* Multiplicative (Fin 2 → ZMod 2) :=
    (QuotientGroup.quotientMulEquivOfEq hker_eq.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
  refine ⟨?_, fun x => ?_⟩
  · rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; decide
  · apply e.injective
    rw [map_pow, map_one]
    change Multiplicative.ofAdd ((2 : ℕ) • Multiplicative.toAdd (e x)) = 1
    rw [zmod2_two_nsmul_eq_zero]; rfl

/-- `D_{2^n}` (`n ≥ 3`) satisfies property `(R)`. -/
theorem hasPropertyR_dihedral_two_pow (n : ℕ) (hn : 3 ≤ n) :
    HasPropertyR (DihedralGroup (2 ^ (n - 1))) := by
  set m := 2 ^ (n - 1)
  have hm_even : 2 ∣ m := dvd_pow_self 2 (by omega : n - 1 ≠ 0)
  have : NeZero m := ⟨by positivity⟩
  let A : Subgroup (DihedralGroup m) :=
    { carrier := {x | ∃ i : ZMod m, x = DihedralGroup.r i}
      one_mem' := ⟨0, rfl⟩
      mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
      inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩ }
  have hA_cyc : IsCyclic A := by
    refine ⟨⟨⟨DihedralGroup.r 1, ⟨1, rfl⟩⟩, ?_⟩⟩
    rintro ⟨_, ⟨i, rfl⟩⟩
    refine ⟨(i.val : ℤ), ?_⟩
    apply Subtype.ext
    change (DihedralGroup.r (1 : ZMod m)) ^ (i.val : ℤ) = DihedralGroup.r i
    rw [zpow_natCast]
    have hpow : ∀ k : ℕ, (DihedralGroup.r (1 : ZMod m)) ^ k = DihedralGroup.r (k : ZMod m) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih]
        change DihedralGroup.r ((k : ZMod m) + 1) = DihedralGroup.r ((k + 1 : ℕ) : ZMod m)
        push_cast; rfl
    rw [hpow, ZMod.natCast_zmod_val]
  have hA_card : Nat.card A = m := by
    let e : ZMod m ≃ A :=
      { toFun := fun i => ⟨DihedralGroup.r i, ⟨i, rfl⟩⟩
        invFun := fun x => Classical.choose x.2
        left_inv := fun i => by
          have := Classical.choose_spec (⟨i, rfl⟩ : ∃ j, DihedralGroup.r i = DihedralGroup.r j)
          injection this with h; exact h.symm
        right_inv := fun x => Subtype.ext (Classical.choose_spec x.2).symm }
    rw [← Nat.card_congr e, Nat.card_zmod]
  have hA_idx : A.index = 2 := by
    have hG : Nat.card (DihedralGroup m) = 2 * m := by
      rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    have h1 := Subgroup.card_mul_index A
    rw [hA_card, hG] at h1
    have hmpos : 0 < m := by positivity
    exact Nat.eq_of_mul_eq_mul_left hmpos (by linarith)
  -- Surjection `D_{2^n} →* C_2^2` with kernel `{r (2*k)} ≤ commutator`.
  have hcast0 : ZMod.castHom hm_even (ZMod 2) 0 = 0 := map_zero _
  have hcast1 : ZMod.castHom hm_even (ZMod 2) 1 = 1 := map_one _
  let φ : DihedralGroup m →* Multiplicative (Fin 2 → ZMod 2) :=
    { toFun := fun
        | DihedralGroup.r i => Multiplicative.ofAdd ![ZMod.castHom hm_even (ZMod 2) i, 0]
        | DihedralGroup.sr i => Multiplicative.ofAdd ![ZMod.castHom hm_even (ZMod 2) i, 1]
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext t; fin_cases t
        · exact hcast0
        · rfl
      map_mul' := fun x y => by
        cases x with
        | r i =>
          cases y with
          | r j =>
            change Multiplicative.ofAdd ![ZMod.castHom hm_even (ZMod 2) (i + j), 0] =
              Multiplicative.ofAdd (![ZMod.castHom hm_even (ZMod 2) i, 0] + ![ZMod.castHom hm_even (ZMod 2) j, 0])
            congr 1; ext t; fin_cases t <;> simp [map_add]
          | sr j =>
            change Multiplicative.ofAdd ![ZMod.castHom hm_even (ZMod 2) (j - i), 1] =
              Multiplicative.ofAdd (![ZMod.castHom hm_even (ZMod 2) i, 0] + ![ZMod.castHom hm_even (ZMod 2) j, 1])
            congr 1; ext t; fin_cases t
            · simp only [Pi.add_apply, map_sub]; exact zmod2_sub_eq_add_comm _ _
            · simp
        | sr i =>
          cases y with
          | r j =>
            change Multiplicative.ofAdd ![ZMod.castHom hm_even (ZMod 2) (i + j), 1] =
              Multiplicative.ofAdd (![ZMod.castHom hm_even (ZMod 2) i, 1] + ![ZMod.castHom hm_even (ZMod 2) j, 0])
            congr 1; ext t; fin_cases t <;> simp [map_add]
          | sr j =>
            change Multiplicative.ofAdd ![ZMod.castHom hm_even (ZMod 2) (j - i), 0] =
              Multiplicative.ofAdd (![ZMod.castHom hm_even (ZMod 2) i, 1] + ![ZMod.castHom hm_even (ZMod 2) j, 1])
            congr 1; ext t; fin_cases t
            · simp only [Pi.add_apply, map_sub]; exact zmod2_sub_eq_add_comm _ _
            · simp; decide }
  have hsurj : Function.Surjective φ := by
    intro y
    set v := Multiplicative.toAdd y
    generalize h0 : v 0 = a0
    generalize h1 : v 1 = a1
    fin_cases a0 <;> fin_cases a1
    · refine ⟨DihedralGroup.r 0, ?_⟩
      apply Multiplicative.toAdd.injective; ext t; fin_cases t
      · change ZMod.castHom hm_even (ZMod 2) 0 = v 0; rw [hcast0, h0]; rfl
      · change (0 : ZMod 2) = v 1; rw [h1]; rfl
    · refine ⟨DihedralGroup.sr 0, ?_⟩
      apply Multiplicative.toAdd.injective; ext t; fin_cases t
      · change ZMod.castHom hm_even (ZMod 2) 0 = v 0; rw [hcast0, h0]; rfl
      · change (1 : ZMod 2) = v 1; rw [h1]; rfl
    · refine ⟨DihedralGroup.r 1, ?_⟩
      apply Multiplicative.toAdd.injective; ext t; fin_cases t
      · change ZMod.castHom hm_even (ZMod 2) 1 = v 0; rw [hcast1, h0]; rfl
      · change (0 : ZMod 2) = v 1; rw [h1]; rfl
    · refine ⟨DihedralGroup.sr 1, ?_⟩
      apply Multiplicative.toAdd.injective; ext t; fin_cases t
      · change ZMod.castHom hm_even (ZMod 2) 1 = v 0; rw [hcast1, h0]; rfl
      · change (1 : ZMod 2) = v 1; rw [h1]; rfl
  have hker : φ.ker ≤ commutator (DihedralGroup m) := by
    intro x hx
    cases x with
    | sr i =>
      have h1 : (1 : ZMod 2) = 0 := congr_fun (congr_arg Multiplicative.toAdd hx) 1
      exact absurd h1 (by decide)
    | r i =>
      have h0 : ZMod.castHom hm_even (ZMod 2) i = 0 := congr_fun (congr_arg Multiplicative.toAdd hx) 0
      have heven : 2 ∣ i.val := by
        have : ((i.val : ℕ) : ZMod 2) = 0 := by
          rw [← ZMod.natCast_zmod_val i] at h0
          simpa using h0
        exact (ZMod.natCast_eq_zero_iff i.val 2).mp this
      rcases heven with ⟨k, hk⟩
      have hi : i = (2 : ZMod m) * (k : ZMod m) := by
        rw [← ZMod.natCast_zmod_val i, hk]; push_cast; rfl
      have hcomm_eq : DihedralGroup.r i =
          ⁅DihedralGroup.sr (0 : ZMod m), DihedralGroup.r (-(k : ZMod m))⁆ := by
        rw [hi, commutatorElement_def]
        have h1 : DihedralGroup.sr (0 : ZMod m) * DihedralGroup.r (-(k : ZMod m)) =
            DihedralGroup.sr (-(k : ZMod m)) := by
          change DihedralGroup.sr (0 + -(k : ZMod m)) = _; rw [zero_add]
        have h2 : (DihedralGroup.sr (0 : ZMod m))⁻¹ = DihedralGroup.sr (0 : ZMod m) := rfl
        have h3 : (DihedralGroup.r (-(k : ZMod m)))⁻¹ = DihedralGroup.r (k : ZMod m) := by
          change DihedralGroup.r (-(-(k : ZMod m))) = _; rw [neg_neg]
        rw [h1, h2, h3]
        change DihedralGroup.r (2 * (k : ZMod m)) = DihedralGroup.r ((0 - (-(k : ZMod m))) + (k : ZMod m))
        congr 1; ring
      rw [hcomm_eq]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rcases abelianization_four_of_surj_C2sq φ hsurj hker with ⟨hcard, hexp⟩
  exact hasPropertyR_of_index_two_cyclic_and_abelianization_four A hA_idx hA_cyc hcard hexp

/-- `Q_{2^n}` (`n ≥ 3`) satisfies property `(R)`. -/
theorem hasPropertyR_quaternion_two_pow (n : ℕ) (hn : 3 ≤ n) :
    HasPropertyR (QuaternionGroup (2 ^ (n - 2))) := by
  set q := 2 ^ (n - 2)
  have hq_pos : 0 < q := by positivity
  have h2q_even : 2 ∣ 2 * q := dvd_mul_right 2 q
  have : NeZero (2 * q) := ⟨by positivity⟩
  have : NeZero q := ⟨hq_pos.ne'⟩
  let A : Subgroup (QuaternionGroup q) :=
    { carrier := {x | ∃ i : ZMod (2 * q), x = QuaternionGroup.a i}
      one_mem' := ⟨0, rfl⟩
      mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
      inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩ }
  have hA_cyc : IsCyclic A := by
    refine ⟨⟨⟨QuaternionGroup.a 1, ⟨1, rfl⟩⟩, ?_⟩⟩
    rintro ⟨_, ⟨i, rfl⟩⟩
    refine ⟨(i.val : ℤ), ?_⟩
    apply Subtype.ext
    change (QuaternionGroup.a (1 : ZMod (2 * q))) ^ (i.val : ℤ) = QuaternionGroup.a i
    rw [zpow_natCast]
    have hpow : ∀ k : ℕ, (QuaternionGroup.a (1 : ZMod (2 * q))) ^ k = QuaternionGroup.a (k : ZMod (2 * q)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih]
        change QuaternionGroup.a ((k : ZMod (2 * q)) + 1) = QuaternionGroup.a ((k + 1 : ℕ) : ZMod (2 * q))
        push_cast; rfl
    rw [hpow, ZMod.natCast_zmod_val]
  have hA_card : Nat.card A = 2 * q := by
    let e : ZMod (2 * q) ≃ A :=
      { toFun := fun i => ⟨QuaternionGroup.a i, ⟨i, rfl⟩⟩
        invFun := fun x => Classical.choose x.2
        left_inv := fun i => by
          have := Classical.choose_spec (⟨i, rfl⟩ : ∃ j, QuaternionGroup.a i = QuaternionGroup.a j)
          injection this with h; exact h.symm
        right_inv := fun x => Subtype.ext (Classical.choose_spec x.2).symm }
    rw [← Nat.card_congr e, Nat.card_zmod]
  have hA_idx : A.index = 2 := by
    have hG : Nat.card (QuaternionGroup q) = 4 * q := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    have h1 := Subgroup.card_mul_index A
    rw [hA_card, hG] at h1
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 * q) (by linarith)
  -- Note `q = 2^(n-2) ≥ 2` is even!
  have hq_even : 2 ∣ q := dvd_pow_self 2 (by omega : n - 2 ≠ 0)
  have hq_cast0 : ZMod.castHom h2q_even (ZMod 2) (q : ZMod (2 * q)) = 0 := by
    have : ZMod.castHom h2q_even (ZMod 2) (q : ZMod (2 * q)) = (q : ZMod 2) := by
      simp
    rw [this, ZMod.natCast_eq_zero_iff]
    exact hq_even
  have hcast0 : ZMod.castHom h2q_even (ZMod 2) 0 = 0 := map_zero _
  have hcast1 : ZMod.castHom h2q_even (ZMod 2) 1 = 1 := map_one _
  let φ : QuaternionGroup q →* Multiplicative (Fin 2 → ZMod 2) :=
    { toFun := fun
        | QuaternionGroup.a i => Multiplicative.ofAdd ![ZMod.castHom h2q_even (ZMod 2) i, 0]
        | QuaternionGroup.xa i => Multiplicative.ofAdd ![ZMod.castHom h2q_even (ZMod 2) i, 1]
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext t; fin_cases t
        · exact hcast0
        · rfl
      map_mul' := fun x y => by
        cases x with
        | a i =>
          cases y with
          | a j =>
            change Multiplicative.ofAdd ![ZMod.castHom h2q_even (ZMod 2) (i + j), 0] =
              Multiplicative.ofAdd (![ZMod.castHom h2q_even (ZMod 2) i, 0] + ![ZMod.castHom h2q_even (ZMod 2) j, 0])
            congr 1; ext t; fin_cases t <;> simp [map_add]
          | xa j =>
            change Multiplicative.ofAdd ![ZMod.castHom h2q_even (ZMod 2) (j - i), 1] =
              Multiplicative.ofAdd (![ZMod.castHom h2q_even (ZMod 2) i, 0] + ![ZMod.castHom h2q_even (ZMod 2) j, 1])
            congr 1; ext t; fin_cases t
            · simp only [Pi.add_apply, map_sub]; exact zmod2_sub_eq_add_comm _ _
            · simp
        | xa i =>
          cases y with
          | a j =>
            change Multiplicative.ofAdd ![ZMod.castHom h2q_even (ZMod 2) (i + j), 1] =
              Multiplicative.ofAdd (![ZMod.castHom h2q_even (ZMod 2) i, 1] + ![ZMod.castHom h2q_even (ZMod 2) j, 0])
            congr 1; ext t; fin_cases t <;> simp [map_add]
          | xa j =>
            change Multiplicative.ofAdd ![ZMod.castHom h2q_even (ZMod 2) ((q : ZMod (2 * q)) + j - i), 0] =
              Multiplicative.ofAdd (![ZMod.castHom h2q_even (ZMod 2) i, 1] + ![ZMod.castHom h2q_even (ZMod 2) j, 1])
            congr 1; ext t; fin_cases t
            · simp only [Pi.add_apply, map_sub, map_add, hq_cast0, zero_add]
              exact zmod2_sub_eq_add_comm _ _
            · simp; decide }
  have hsurj : Function.Surjective φ := by
    intro y
    set v := Multiplicative.toAdd y
    generalize h0 : v 0 = a0
    generalize h1 : v 1 = a1
    fin_cases a0 <;> fin_cases a1
    · refine ⟨QuaternionGroup.a 0, ?_⟩
      apply Multiplicative.toAdd.injective; ext t; fin_cases t
      · change ZMod.castHom h2q_even (ZMod 2) 0 = v 0; rw [hcast0, h0]; rfl
      · change (0 : ZMod 2) = v 1; rw [h1]; rfl
    · refine ⟨QuaternionGroup.xa 0, ?_⟩
      apply Multiplicative.toAdd.injective; ext t; fin_cases t
      · change ZMod.castHom h2q_even (ZMod 2) 0 = v 0; rw [hcast0, h0]; rfl
      · change (1 : ZMod 2) = v 1; rw [h1]; rfl
    · refine ⟨QuaternionGroup.a 1, ?_⟩
      apply Multiplicative.toAdd.injective; ext t; fin_cases t
      · change ZMod.castHom h2q_even (ZMod 2) 1 = v 0; rw [hcast1, h0]; rfl
      · change (0 : ZMod 2) = v 1; rw [h1]; rfl
    · refine ⟨QuaternionGroup.xa 1, ?_⟩
      apply Multiplicative.toAdd.injective; ext t; fin_cases t
      · change ZMod.castHom h2q_even (ZMod 2) 1 = v 0; rw [hcast1, h0]; rfl
      · change (1 : ZMod 2) = v 1; rw [h1]; rfl
  have hker : φ.ker ≤ commutator (QuaternionGroup q) := by
    intro x hx
    cases x with
    | xa i =>
      have h1 : (1 : ZMod 2) = 0 := congr_fun (congr_arg Multiplicative.toAdd hx) 1
      exact absurd h1 (by decide)
    | a i =>
      have h0 : ZMod.castHom h2q_even (ZMod 2) i = 0 := congr_fun (congr_arg Multiplicative.toAdd hx) 0
      have heven : 2 ∣ i.val := by
        have : ((i.val : ℕ) : ZMod 2) = 0 := by
          rw [← ZMod.natCast_zmod_val i] at h0; simpa using h0
        exact (ZMod.natCast_eq_zero_iff i.val 2).mp this
      rcases heven with ⟨k, hk⟩
      have hi : i = (2 : ZMod (2 * q)) * (k : ZMod (2 * q)) := by
        rw [← ZMod.natCast_zmod_val i, hk]; push_cast; rfl
      have hcomm_eq : QuaternionGroup.a i =
          ⁅QuaternionGroup.xa (0 : ZMod (2 * q)), QuaternionGroup.a (-(k : ZMod (2 * q)))⁆ := by
        rw [hi, commutatorElement_def]
        have h1 : QuaternionGroup.xa (0 : ZMod (2 * q)) * QuaternionGroup.a (-(k : ZMod (2 * q))) =
            QuaternionGroup.xa (-(k : ZMod (2 * q))) := by
          change QuaternionGroup.xa (0 + -(k : ZMod (2 * q))) = _; rw [zero_add]
        have h2 : (QuaternionGroup.xa (0 : ZMod (2 * q)))⁻¹ = QuaternionGroup.xa (q : ZMod (2 * q)) := by
          change QuaternionGroup.xa ((q : ZMod (2 * q)) + 0) = _; rw [add_zero]
        have h3 : (QuaternionGroup.a (-(k : ZMod (2 * q))))⁻¹ = QuaternionGroup.a (k : ZMod (2 * q)) := by
          change QuaternionGroup.a (-(-(k : ZMod (2 * q)))) = _; rw [neg_neg]
        rw [h1, h2, h3]
        change QuaternionGroup.a (2 * (k : ZMod (2 * q))) =
          QuaternionGroup.a (((q : ZMod (2 * q)) + (q : ZMod (2 * q)) - (-(k : ZMod (2 * q)))) + (k : ZMod (2 * q)))
        congr 1
        have h2q0 : (q : ZMod (2 * q)) + (q : ZMod (2 * q)) = 0 := by
          have h := ZMod.natCast_self (2 * q)
          rw [Nat.cast_mul, Nat.cast_ofNat] at h
          linear_combination h
        linear_combination -h2q0
      rw [hcomm_eq]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rcases abelianization_four_of_surj_C2sq φ hsurj hker with ⟨hcard, hexp⟩
  exact hasPropertyR_of_index_two_cyclic_and_abelianization_four A hA_idx hA_cyc hcard hexp

/-- `SD_{2^n}` (`n ≥ 4`) satisfies property `(R)`. -/
theorem hasPropertyR_semidihedral (n : ℕ) (hn : 4 ≤ n) :
    HasPropertyR (SemidihedralGroup n hn) := by
  set m := 2 ^ (n - 1)
  have hm_even : 2 ∣ m := dvd_pow_self 2 (by omega : n - 1 ≠ 0)
  have : NeZero m := ⟨by positivity⟩
  let A : Subgroup (SemidihedralGroup n hn) := SemidirectProduct.inl.range
  have hA_iso : Multiplicative (ZMod m) ≃* A :=
    (MulEquiv.ofBijective (SemidirectProduct.inl.rangeRestrict)
      ⟨fun a b h => SemidirectProduct.inl_injective (congr_arg Subtype.val h),
       SemidirectProduct.inl.rangeRestrict_surjective⟩)
  have hA_cyc : IsCyclic A :=
    isCyclic_of_surjective hA_iso.toMonoidHom hA_iso.surjective
  have hA_card : Nat.card A = m := by
    rw [← Nat.card_congr hA_iso.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hA_idx : A.index = 2 := by
    have hG : Nat.card (SemidihedralGroup n hn) = m * 2 := by
      let e : SemidihedralGroup n hn ≃ ZMod m × ZMod 2 :=
        { toFun := fun x => (Multiplicative.toAdd x.left, Multiplicative.toAdd x.right)
          invFun := fun p => ⟨Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    have h1 := Subgroup.card_mul_index A
    rw [hA_card, hG] at h1
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < m) h1
  have hsd_mod2 : ZMod.castHom hm_even (ZMod 2) (sdFactor n) = 1 := by
    have h2n2 : 2 ∣ 2 ^ (n - 2) := dvd_pow_self 2 (by omega : n - 2 ≠ 0)
    have hz : ZMod.castHom hm_even (ZMod 2) ((2 ^ (n - 2) : ℕ) : ZMod m) = 0 := by
      have h1 : ZMod.castHom hm_even (ZMod 2) ((2 ^ (n - 2) : ℕ) : ZMod m) = ((2 ^ (n - 2) : ℕ) : ZMod 2) :=
        map_natCast (ZMod.castHom hm_even (ZMod 2)) (2 ^ (n - 2))
      rw [h1, ZMod.natCast_eq_zero_iff]
      exact h2n2
    unfold sdFactor
    rw [map_sub, hz, map_one]
    decide
  have hsd_act_mod2 : ∀ (y : Multiplicative (ZMod 2)) (x : Multiplicative (ZMod m)),
      ZMod.castHom hm_even (ZMod 2) (Multiplicative.toAdd (sdAction n hn y x)) =
      ZMod.castHom hm_even (ZMod 2) (Multiplicative.toAdd x) := by
    intro y x
    have hpow : ∀ k : ℕ, ZMod.castHom hm_even (ZMod 2)
        (Multiplicative.toAdd (((sdAuto n hn) ^ k) x)) =
        ZMod.castHom hm_even (ZMod 2) (Multiplicative.toAdd x) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', MulAut.mul_apply]
        change ZMod.castHom hm_even (ZMod 2)
          (sdFactor n * Multiplicative.toAdd (((sdAuto n hn) ^ k) x)) = _
        rw [map_mul, hsd_mod2, one_mul, ih]
    exact hpow (Multiplicative.toAdd y).val
  let φ : SemidihedralGroup n hn →* Multiplicative (Fin 2 → ZMod 2) :=
    { toFun := fun g =>
        Multiplicative.ofAdd ![ZMod.castHom hm_even (ZMod 2) (Multiplicative.toAdd g.left),
          Multiplicative.toAdd g.right]
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext t; fin_cases t <;> simp
      map_mul' := fun g₁ g₂ => by
        change Multiplicative.ofAdd ![ZMod.castHom hm_even (ZMod 2)
            (Multiplicative.toAdd (g₁.left * sdAction n hn g₁.right g₂.left)),
            Multiplicative.toAdd (g₁.right * g₂.right)] =
          Multiplicative.ofAdd (![ZMod.castHom hm_even (ZMod 2) (Multiplicative.toAdd g₁.left),
              Multiplicative.toAdd g₁.right] +
            ![ZMod.castHom hm_even (ZMod 2) (Multiplicative.toAdd g₂.left),
              Multiplicative.toAdd g₂.right])
        congr 1; ext t; fin_cases t
        · simp [map_add, hsd_act_mod2]
        · simp }
  have hcast0 : ZMod.castHom hm_even (ZMod 2) 0 = 0 := map_zero _
  have hcast1 : ZMod.castHom hm_even (ZMod 2) 1 = 1 := map_one _
  have hsurj : Function.Surjective φ := by
    intro y
    set v := Multiplicative.toAdd y
    generalize h0 : v 0 = a0
    generalize h1 : v 1 = a1
    fin_cases a0 <;> fin_cases a1
    · refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 0⟩, ?_⟩
      apply Multiplicative.toAdd.injective; ext t; fin_cases t
      · change ZMod.castHom hm_even (ZMod 2) 0 = v 0; rw [hcast0, h0]; rfl
      · change (0 : ZMod 2) = v 1; rw [h1]; rfl
    · refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1⟩, ?_⟩
      apply Multiplicative.toAdd.injective; ext t; fin_cases t
      · change ZMod.castHom hm_even (ZMod 2) 0 = v 0; rw [hcast0, h0]; rfl
      · change (1 : ZMod 2) = v 1; rw [h1]; rfl
    · refine ⟨⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 0⟩, ?_⟩
      apply Multiplicative.toAdd.injective; ext t; fin_cases t
      · change ZMod.castHom hm_even (ZMod 2) 1 = v 0; rw [hcast1, h0]; rfl
      · change (0 : ZMod 2) = v 1; rw [h1]; rfl
    · refine ⟨⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 1⟩, ?_⟩
      apply Multiplicative.toAdd.injective; ext t; fin_cases t
      · change ZMod.castHom hm_even (ZMod 2) 1 = v 0; rw [hcast1, h0]; rfl
      · change (1 : ZMod 2) = v 1; rw [h1]; rfl
  have hker : φ.ker ≤ commutator (SemidihedralGroup n hn) := by
    intro g hg
    have h0 : ZMod.castHom hm_even (ZMod 2) (Multiplicative.toAdd g.left) = 0 :=
      congr_fun (congr_arg Multiplicative.toAdd hg) 0
    have h1 : Multiplicative.toAdd g.right = 0 :=
      congr_fun (congr_arg Multiplicative.toAdd hg) 1
    have hgright : g.right = 1 := by
      apply Multiplicative.toAdd.injective; simpa using h1
    have heven : 2 ∣ (Multiplicative.toAdd g.left).val := by
      have : (((Multiplicative.toAdd g.left).val : ℕ) : ZMod 2) = 0 := by
        rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd g.left)] at h0
        simpa using h0
      exact (ZMod.natCast_eq_zero_iff _ 2).mp this
    rcases heven with ⟨k, hk⟩
    have hgl : Multiplicative.toAdd g.left = (2 : ZMod m) * (k : ZMod m) := by
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd g.left), hk]; push_cast; rfl
    -- Note `sdFactor n - 1 = 2 * (2^(n-3) - 1)` where `2^(n-3) - 1` is odd, hence a unit in `ZMod m`.
    set u : ℕ := 2 ^ (n - 3) - 1
    have hu_odd : Odd u := by
      have h2n3 : 2 ∣ 2 ^ (n - 3) := dvd_pow_self 2 (by omega : n - 3 ≠ 0)
      rcases h2n3 with ⟨t, ht⟩
      have htpos : 1 ≤ t := by
        have : 0 < 2 ^ (n - 3) := by positivity
        omega
      refine ⟨t - 1, ?_⟩
      dsimp [u]; omega
    have hu_cop : Nat.Coprime u m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
      (fun h2 => (Nat.not_even_iff_odd.mpr hu_odd) (even_iff_two_dvd.mpr h2))).symm.pow_right (n - 1)
    let uUnit : (ZMod m)ˣ := ZMod.unitOfCoprime u hu_cop
    have hu_rel : sdFactor n - 1 = (2 : ZMod m) * (uUnit : ZMod m) := by
      have hnat : 2 ^ (n - 2) = 2 * (u + 1) := by
        have hpos : 1 ≤ 2 ^ (n - 3) := Nat.one_le_pow _ _ (by decide)
        have h1 : u + 1 = 2 ^ (n - 3) := Nat.sub_add_cancel hpos
        rw [h1, ← pow_succ']
        congr 1; omega
      unfold sdFactor
      have hcast : ((2 ^ (n - 2) : ℕ) : ZMod m) = (2 : ZMod m) * ((u : ZMod m) + 1) := by
        rw [hnat]; push_cast; ring
      have huval : (uUnit : ZMod m) = (u : ZMod m) := ZMod.coe_unitOfCoprime u hu_cop
      rw [hcast, huval]; ring
    set j : ZMod m := ((uUnit⁻¹ : (ZMod m)ˣ) : ZMod m) * (k : ZMod m)
    have hcomm_eq : g =
        ⁅(⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1⟩ : SemidihedralGroup n hn),
         (⟨Multiplicative.ofAdd j, Multiplicative.ofAdd 0⟩ : SemidihedralGroup n hn)⁆ := by
      let y : SemidihedralGroup n hn := ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1⟩
      let x : SemidihedralGroup n hn := ⟨Multiplicative.ofAdd j, Multiplicative.ofAdd 0⟩
      have hyinv : y⁻¹ = y := by
        apply SemidirectProduct.ext
        · simp [y]
        · apply Multiplicative.toAdd.injective; simp [y]
      have hxinv : x⁻¹ = ⟨Multiplicative.ofAdd (-j), Multiplicative.ofAdd 0⟩ := by
        apply SemidirectProduct.ext
        · simp [x]
        · simp [x]
      change g = y * x * y⁻¹ * x⁻¹
      rw [hyinv, hxinv]
      apply SemidirectProduct.ext
      · apply Multiplicative.toAdd.injective
        rw [hgl]
        simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, y, x,
          toAdd_mul, toAdd_ofAdd, zero_add]
        have hsd1 : ∀ z : ZMod m, Multiplicative.toAdd
            (sdAction n hn (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd z)) =
            sdFactor n * z := fun z => by
          change Multiplicative.toAdd (((sdAuto n hn) ^ (1 : ZMod 2).val) (Multiplicative.ofAdd z)) = _
          rw [ZMod.val_one, pow_one]; rfl
        have hsd0 : ∀ z : ZMod m, Multiplicative.toAdd
            (sdAction n hn (Multiplicative.ofAdd (0 : ZMod 2)) (Multiplicative.ofAdd z)) = z := fun z => by
          change Multiplicative.toAdd (((sdAuto n hn) ^ (0 : ZMod 2).val) (Multiplicative.ofAdd z)) = _
          simp
        have h10 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (0 : ZMod 2) =
            Multiplicative.ofAdd 1 := by
          apply Multiplicative.toAdd.injective; simp
        have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) =
            Multiplicative.ofAdd 0 := by
          apply Multiplicative.toAdd.injective; simp; decide
        rw [h10, h11, hsd1 j, hsd1 0, hsd0 (-j), mul_zero, add_zero]
        have hkj : (sdFactor n - 1) * j = (2 : ZMod m) * (k : ZMod m) := by
          rw [hu_rel, mul_assoc]
          dsimp [j]
          rw [← mul_assoc (uUnit : ZMod m), Units.mul_inv, one_mul]
        linear_combination -hkj
      · rw [hgright]
        simp only [SemidirectProduct.mul_right, y, x]
        apply Multiplicative.toAdd.injective; simp; decide
    rw [hcomm_eq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rcases abelianization_four_of_surj_C2sq φ hsurj hker with ⟨hcard, hexp⟩
  exact hasPropertyR_of_index_two_cyclic_and_abelianization_four A hA_idx hA_cyc hcard hexp

end Sufficiency

end Rukolaine.Proofs
