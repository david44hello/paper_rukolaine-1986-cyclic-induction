/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Rukolaine.Defs.CharacterRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Core Character Ring API, Induced Representations, Frobenius, Mackey, and Deflation

This module establishes the fundamental properties of `charRing G`, `indChar`, `resChar`,
`charInner`, and `cyclicIndSubgroup G` from Lean's standard foundations alone:
- `charRing` is a subring of class functions closed under restriction, induction, and inflation,
- Every element of `charRing G` takes algebraic integer values (`IsIntegral ℤ`),
- Maschke decomposition: `charRing G` is spanned by `IsIrredChar G`; for abelian groups,
  `charRing G` is spanned by `LinearChar G`,
- Explicit block-permutation induced representation proves `indChar H ρ.character` is an actual
  character (`indChar_isActualChar`),
- Frobenius tensor identity (`mul_indChar`) proving `cyclicIndSubgroup_ideal_proved`,
- Frobenius reciprocity (`charInner_indChar_left`),
- Transitivity of induction (`indChar_trans`),
- Mackey restriction formula proving Lemma 2.1(2) (`resChar_mem_cyclicIndSubgroup`),
- Deflation proving Lemma 2.1(1) (`hasPropertyR_quotient_proved`),
- Isomorphism invariance (`hasPropertyR_of_mulEquiv`, `hasLocalPropertyR_of_mulEquiv`).
-/

@[expose] public section

noncomputable section

open scoped Classical BigOperators

namespace Rukolaine.Proofs

section BasicCharacterRing

/-- Any finite-dimensional complex representation on `V` has character satisfying `IsActualChar`. -/
lemma isActualChar_of_rep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    IsActualChar G ρ.character := by
  let b := Module.finBasis ℂ V
  let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := b.equivFun
  let ρ' : Representation ℂ G (Fin (Module.finrank ℂ V) → ℂ) :=
    { toFun := fun g => e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
      map_one' := by ext v i; simp
      map_mul' := fun g₁ g₂ => by ext v i; simp [map_mul] }
  refine ⟨Module.finrank ℂ V, ρ', ?_⟩
  have hEq : Representation.Equiv ρ ρ' :=
    { toLinearEquiv := e
      isIntertwining' := fun g => by ext v; simp [ρ'] }
  exact Representation.char_iso hEq

/-- Order isomorphism of subrepresentations induced by an equivalence of representations. -/
def subrepOrderIso {G k V W : Type*} [Group G] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : Representation.Equiv ρ σ) :
    Subrepresentation ρ ≃o Subrepresentation σ where
  toFun U :=
    { toSubmodule := U.toSubmodule.map e.toLinearEquiv.toLinearMap
      apply_mem_toSubmodule := by
        rintro g _ ⟨v, hv, rfl⟩
        refine ⟨ρ g v, U.apply_mem_toSubmodule g hv, ?_⟩
        exact LinearMap.congr_fun (e.isIntertwining' g) v }
  invFun U :=
    { toSubmodule := U.toSubmodule.map e.symm.toLinearEquiv.toLinearMap
      apply_mem_toSubmodule := by
        rintro g _ ⟨w, hw, rfl⟩
        refine ⟨σ g w, U.apply_mem_toSubmodule g hw, ?_⟩
        exact LinearMap.congr_fun (e.symm.isIntertwining' g) w }
  left_inv U := by
    apply Subrepresentation.toSubmodule_injective
    ext v
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      simpa using hu
    · intro hv
      exact ⟨e v, ⟨v, hv, rfl⟩, by simp⟩
  right_inv U := by
    apply Subrepresentation.toSubmodule_injective
    ext w
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      simpa using hu
    · intro hw
      exact ⟨e.symm w, ⟨w, hw, rfl⟩, by simp⟩
  map_rel_iff' {U₁ U₂} := by
    change U₁.toSubmodule.map e.toLinearEquiv.toLinearMap ≤
      U₂.toSubmodule.map e.toLinearEquiv.toLinearMap ↔ U₁.toSubmodule ≤ U₂.toSubmodule
    constructor
    · intro h v hv
      rcases h ⟨v, hv, rfl⟩ with ⟨u, hu, heq⟩
      exact e.toLinearEquiv.injective heq ▸ hu
    · intro h
      exact Submodule.map_mono h

/-- Any irreducible finite-dimensional complex representation on `V` has character satisfying
`IsIrredChar`. -/
lemma isIrredChar_of_rep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ] :
    IsIrredChar G ρ.character := by
  let b := Module.finBasis ℂ V
  let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := b.equivFun
  let ρ' : Representation ℂ G (Fin (Module.finrank ℂ V) → ℂ) :=
    { toFun := fun g => e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
      map_one' := by ext v i; simp
      map_mul' := fun g₁ g₂ => by ext v i; simp [map_mul] }
  have hEq : Representation.Equiv ρ ρ' :=
    { toLinearEquiv := e
      isIntertwining' := fun g => by ext v; simp [ρ'] }
  have hIrr' : Representation.IsIrreducible ρ' :=
    (OrderIso.isSimpleOrder_iff (subrepOrderIso hEq)).mp inferInstance
  exact ⟨Module.finrank ℂ V, ρ', hIrr', Representation.char_iso hEq⟩

/-- The trivial character `1_G` is an actual character. -/
lemma trivChar_isActualChar (G : Type*) [Group G] : IsActualChar G (trivChar G) := by
  refine ⟨1, Representation.trivial ℂ G (Fin 1 → ℂ), ?_⟩
  ext g
  simp [trivChar, Representation.character, Representation.trivial, LinearMap.trace_one]

/-- `1_G ∈ charRing G`. -/
lemma trivChar_mem_charRing (G : Type*) [Group G] : trivChar G ∈ charRing G :=
  AddSubgroup.subset_closure (trivChar_isActualChar G)

/-- A linear character `μ : G →* ℂˣ` is an actual character of degree `1`. -/
lemma linearChar_isActualChar {G : Type*} [Group G] (μ : LinearChar G) :
    IsActualChar G μ.toFunC := by
  let ρ : Representation ℂ G (Fin 1 → ℂ) :=
    { toFun := fun g => (μ g : ℂ) • LinearMap.id
      map_one' := by ext v i; simp
      map_mul' := fun g₁ g₂ => by ext v i; simp; ring }
  refine ⟨1, ρ, ?_⟩
  ext g
  simp [ρ, LinearChar.toFunC, Representation.character]

lemma linearChar_mem_charRing {G : Type*} [Group G] (μ : LinearChar G) :
    μ.toFunC ∈ charRing G :=
  AddSubgroup.subset_closure (linearChar_isActualChar μ)

/-- Product of two actual characters is an actual character (via tensor product). -/
lemma isActualChar_mul {G : Type*} [Group G] {χ₁ χ₂ : G → ℂ}
    (h₁ : IsActualChar G χ₁) (h₂ : IsActualChar G χ₂) :
    IsActualChar G (χ₁ * χ₂) := by
  rcases h₁ with ⟨n₁, ρ₁, rfl⟩
  rcases h₂ with ⟨n₂, ρ₂, rfl⟩
  rw [← Representation.char_tensor]
  exact isActualChar_of_rep (Representation.tprod ρ₁ ρ₂)

/-- `charRing G` is closed under pointwise multiplication. -/
lemma charRing_mul_mem {G : Type*} [Group G] {χ ψ : G → ℂ}
    (hχ : χ ∈ charRing G) (hψ : ψ ∈ charRing G) : χ * ψ ∈ charRing G := by
  induction hχ using AddSubgroup.closure_induction with
  | mem a ha =>
    induction hψ using AddSubgroup.closure_induction with
    | mem b hb => exact AddSubgroup.subset_closure (isActualChar_mul ha hb)
    | zero => simp
    | add b₁ b₂ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact add_mem ih₁ ih₂
    | neg b _ ih =>
      rw [mul_neg]
      exact neg_mem ih
  | zero => simp
  | add a₁ a₂ _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact add_mem ih₁ ih₂
  | neg a _ ih =>
    rw [neg_mul]
    exact neg_mem ih

/-- Every element of `charRing G` is a class function (`χ (h * g * h⁻¹) = χ g`). -/
lemma charRing_conj {G : Type*} [Group G] {χ : G → ℂ} (hχ : χ ∈ charRing G) (g h : G) :
    χ (h * g * h⁻¹) = χ g := by
  induction hχ using AddSubgroup.closure_induction with
  | mem a ha =>
    rcases ha with ⟨n, ρ, rfl⟩
    exact ρ.char_conj g h
  | zero => simp
  | add a b _ _ iha ihb => simp [iha, ihb]
  | neg a _ iha => simp [iha]

/-- Every element of `charRing G` takes algebraic integer values (`IsIntegral ℤ (χ g)`). -/
lemma charRing_isIntegral {G : Type*} [Group G] [Finite G] {χ : G → ℂ}
    (hχ : χ ∈ charRing G) (g : G) : IsIntegral ℤ (χ g) := by
  induction hχ using AddSubgroup.closure_induction with
  | mem a ha =>
    rcases ha with ⟨n, ρ, rfl⟩
    exact ρ.isIntegral_character g
  | zero => exact isIntegral_zero
  | add a b _ _ iha ihb => exact iha.add ihb
  | neg a _ iha => exact iha.neg

/-- Pullback (inflation / restriction along a group homomorphism `f : H →* G`) preserves
`IsActualChar` and `charRing`. -/
lemma isActualChar_comp {G H : Type*} [Group G] [Group H] (f : H →* G) {χ : G → ℂ}
    (hχ : IsActualChar G χ) : IsActualChar H (χ ∘ f) := by
  rcases hχ with ⟨n, ρ, rfl⟩
  refine ⟨n, ρ.comp f, ?_⟩
  ext h
  rfl

lemma comp_mem_charRing {G H : Type*} [Group G] [Group H] (f : H →* G) {χ : G → ℂ}
    (hχ : χ ∈ charRing G) : (χ ∘ f) ∈ charRing H := by
  induction hχ using AddSubgroup.closure_induction with
  | mem a ha => exact AddSubgroup.subset_closure (isActualChar_comp f ha)
  | zero =>
    show (0 : H → ℂ) ∈ charRing H
    exact zero_mem _
  | add a b _ _ iha ihb =>
    show (a ∘ f) + (b ∘ f) ∈ charRing H
    exact add_mem iha ihb
  | neg a _ iha =>
    show -(a ∘ f) ∈ charRing H
    exact neg_mem iha

lemma resChar_mem_charRing {G : Type*} [Group G] (H : Subgroup G) {χ : G → ℂ}
    (hχ : χ ∈ charRing G) : resChar H χ ∈ charRing H :=
  comp_mem_charRing H.subtype hχ

/-- If `W₁, W₂` are complementary subrepresentations of `ρ`, then
`ρ.character = W₁.toRepresentation.character + W₂.toRepresentation.character`. -/
lemma char_eq_add_of_isCompl {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}
    {W₁ W₂ : Subrepresentation ρ} (hC : IsCompl W₁.toSubmodule W₂.toSubmodule) :
    ρ.character = W₁.toRepresentation.character + W₂.toRepresentation.character := by
  ext g
  let e : (W₁.toSubmodule × W₂.toSubmodule) ≃ₗ[ℂ] V :=
    Submodule.prodEquivOfIsCompl W₁.toSubmodule W₂.toSubmodule hC
  have hconj : e.symm.toLinearMap ∘ₗ ρ g ∘ₗ e.toLinearMap =
      LinearMap.prodMap (W₁.toRepresentation g) (W₂.toRepresentation g) := by
    apply LinearMap.ext
    rintro ⟨v₁, v₂⟩
    apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.prodMap_apply]
    change ρ g (v₁.1 + v₂.1) = (W₁.toRepresentation g v₁).1 + (W₂.toRepresentation g v₂).1
    rw [map_add]
    rfl
  calc ρ.character g
      = LinearMap.trace ℂ V (ρ g) := rfl
    _ = LinearMap.trace ℂ (W₁.toSubmodule × W₂.toSubmodule)
          (e.symm.toLinearMap ∘ₗ ρ g ∘ₗ e.toLinearMap) := by
        symm
        exact LinearMap.trace_conj' (ρ g) e.symm
    _ = LinearMap.trace ℂ (W₁.toSubmodule × W₂.toSubmodule)
          (LinearMap.prodMap (W₁.toRepresentation g) (W₂.toRepresentation g)) := by
        rw [hconj]
    _ = LinearMap.trace ℂ W₁.toSubmodule (W₁.toRepresentation g) +
        LinearMap.trace ℂ W₂.toSubmodule (W₂.toRepresentation g) :=
        LinearMap.trace_prodMap' (W₁.toRepresentation g) (W₂.toRepresentation g)
    _ = W₁.toRepresentation.character g + W₂.toRepresentation.character g := rfl

/-- By Maschke's theorem, every finite-dimensional complex representation character of a finite
group lies in the additive subgroup generated by irreducible characters. -/
lemma rep_char_mem_closure_isIrredChar {G : Type*} [Group G] [Finite G] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Module.finrank ℂ V = n →
      ρ.character ∈ AddSubgroup.closure {χ | IsIrredChar G χ} := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ ρ hdim
    by_cases h0 : n = 0
    · subst h0
      have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      have hchar0 : ρ.character = 0 := by
        ext g
        change LinearMap.trace ℂ V (ρ g) = 0
        have hzero : ρ g = 0 := Subsingleton.elim _ _
        rw [hzero, map_zero]
      rw [hchar0]; exact zero_mem _
    · have hpos : 0 < Module.finrank ℂ V := by omega
      have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
      by_cases hIrr : Representation.IsIrreducible ρ
      · exact AddSubgroup.subset_closure (isIrredChar_of_rep ρ)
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
        rw [char_eq_add_of_isCompl hCompl]
        exact add_mem
          (ih _ (by omega) W₁.toRepresentation rfl)
          (ih _ (by omega) W₂.toRepresentation rfl)

/-- `charRing G` equals the additive subgroup generated by irreducible characters. -/
lemma charRing_eq_closure_isIrredChar (G : Type*) [Group G] [Finite G] :
    charRing G = AddSubgroup.closure {χ | IsIrredChar G χ} := by
  apply le_antisymm
  · rw [charRing, AddSubgroup.closure_le]
    rintro _ ⟨n, ρ, rfl⟩
    exact rep_char_mem_closure_isIrredChar (Module.finrank ℂ (Fin n → ℂ)) ρ rfl
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨n, ρ, _, rfl⟩
    exact AddSubgroup.subset_closure ⟨n, ρ, rfl⟩

/-- Every irreducible character of a finite abelian group is a linear character `μ.toFunC`. -/
lemma isIrredChar_eq_linearChar_of_comm {G : Type*} [Group G] [Finite G] [IsMulCommutative G]
    {χ : G → ℂ} (hχ : IsIrredChar G χ) : ∃ μ : LinearChar G, χ = μ.toFunC := by
  rcases hχ with ⟨n, ρ, hIrr, rfl⟩
  have : Representation.IsIrreducible ρ := hIrr
  have hdim : Module.finrank ℂ (Fin n → ℂ) = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (k := ℂ) (G := G) (ρ := ρ)
  have hn : n = 1 := by simpa [Module.finrank_fin_fun] using hdim
  subst hn
  let μ : LinearChar G :=
    { toFun := fun g =>
        Units.mk ((ρ g (fun _ => 1)) 0) ((ρ g⁻¹ (fun _ => 1)) 0)
          (by
            have h1 : ρ g (ρ g⁻¹ (fun _ => 1)) = (fun _ => 1) := by
              rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
            have hlin : ρ g⁻¹ (fun _ => 1) = ((ρ g⁻¹ (fun _ => 1)) 0) • (fun _ : Fin 1 => (1 : ℂ)) := by
              ext i; fin_cases i; simp
            rw [hlin, map_smul] at h1
            have := congr_fun h1 0
            simpa [mul_comm] using this)
          (by
            have h1 : ρ g⁻¹ (ρ g (fun _ => 1)) = (fun _ => 1) := by
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
            have hlin : ρ g (fun _ => 1) = ((ρ g (fun _ => 1)) 0) • (fun _ : Fin 1 => (1 : ℂ)) := by
              ext i; fin_cases i; simp
            rw [hlin, map_smul] at h1
            have := congr_fun h1 0
            simpa [mul_comm] using this)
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
  rw [hsingle]
  rfl

/-- For any finite abelian group `G`, `charRing G` is spanned by linear characters `LinearChar G`. -/
lemma charRing_eq_closure_linearChar_of_comm (G : Type*) [Group G] [Finite G] [IsMulCommutative G] :
    charRing G = AddSubgroup.closure {χ | ∃ μ : LinearChar G, χ = μ.toFunC} := by
  rw [charRing_eq_closure_isIrredChar]
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro χ hχ
    exact AddSubgroup.subset_closure (isIrredChar_eq_linearChar_of_comm hχ)
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨μ, rfl⟩
    rw [← charRing_eq_closure_isIrredChar]
    exact linearChar_mem_charRing μ

end BasicCharacterRing

section InducedRepresentation

/-- Induced character is a class function. -/
lemma indChar_conj {G : Type*} [Group G] [Finite G] (H : Subgroup G) (ψ : H → ℂ) (g y : G) :
    indChar H ψ (y * g * y⁻¹) = indChar H ψ g := by
  unfold indChar
  congr 1
  let _ : Fintype G := Fintype.ofFinite G
  refine Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun x => ?_
  have heq : (y⁻¹ * x)⁻¹ * g * (y⁻¹ * x) = x⁻¹ * (y * g * y⁻¹) * x := by group
  change (if h : x⁻¹ * (y * g * y⁻¹) * x ∈ H then
      ψ ⟨x⁻¹ * (y * g * y⁻¹) * x, h⟩ else 0) =
    if h : (y⁻¹ * x)⁻¹ * g * (y⁻¹ * x) ∈ H then ψ ⟨(y⁻¹ * x)⁻¹ * g * (y⁻¹ * x), h⟩ else 0
  simp only [heq]

/-- Induced character is additive and `ℂ`-linear in `ψ`. -/
lemma indChar_zero {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    indChar H (0 : H → ℂ) = 0 := by
  ext g; simp [indChar]

lemma indChar_add {G : Type*} [Group G] [Finite G] (H : Subgroup G) (ψ₁ ψ₂ : H → ℂ) :
    indChar H (ψ₁ + ψ₂) = indChar H ψ₁ + indChar H ψ₂ := by
  ext g
  simp only [indChar, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma indChar_neg {G : Type*} [Group G] [Finite G] (H : Subgroup G) (ψ : H → ℂ) :
    indChar H (-ψ) = -indChar H ψ := by
  ext g
  simp only [indChar, Pi.neg_apply, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma indChar_smul {G : Type*} [Group G] [Finite G] (H : Subgroup G) (c : ℂ) (ψ : H → ℂ) :
    indChar H (c • ψ) = c • indChar H ψ := by
  ext g
  let _ : Fintype G := Fintype.ofFinite G
  simp only [indChar, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- Explicit block-permutation induced representation: for any finite-dimensional complex
representation `ρ` of `H ≤ G`, `indChar H ρ.character` is the character of an actual
finite-dimensional complex representation of `G`. -/
lemma indChar_isActualChar {G : Type*} [Group G] [Finite G] (H : Subgroup G) {n : ℕ}
    (ρ : Representation ℂ H (Fin n → ℂ)) :
    IsActualChar G (indChar H ρ.character) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let rep : (G ⧸ H) → G := Quotient.out
  have hrep : ∀ q : G ⧸ H, (QuotientGroup.mk (rep q) : G ⧸ H) = q := Quotient.out_eq
  have hcoc_mem : ∀ (g : G) (q : G ⧸ H), (rep (g • q))⁻¹ * (g * rep q) ∈ H := by
    intro g q
    have hq : (QuotientGroup.mk (rep (g • q)) : G ⧸ H) = QuotientGroup.mk (g * rep q) := by
      rw [hrep]
      change g • q = g • (QuotientGroup.mk (rep q) : G ⧸ H)
      rw [hrep]
    exact QuotientGroup.eq.mp hq
  let coc : G → (G ⧸ H) → H := fun g q => ⟨(rep (g • q))⁻¹ * (g * rep q), hcoc_mem g q⟩
  have hcoc_one : ∀ q : G ⧸ H, coc 1 q = 1 := by
    intro q; ext; simp [coc]
  have hcoc_mul : ∀ (g₁ g₂ : G) (q : G ⧸ H),
      coc (g₁ * g₂) q = coc g₁ (g₂ • q) * coc g₂ q := by
    intro g₁ g₂ q; ext; simp [coc, mul_assoc, mul_smul]
  let V := (G ⧸ H) × Fin n → ℂ
  let indRep : Representation ℂ G V :=
    { toFun := fun g =>
        { toFun := fun f p => (ρ (coc g (g⁻¹ • p.1)) (fun j => f (g⁻¹ • p.1, j))) p.2
          map_add' := fun f₁ f₂ => by
            ext ⟨q, i⟩
            change (ρ (coc g (g⁻¹ • q)) ((fun j => f₁ (g⁻¹ • q, j)) + (fun j => f₂ (g⁻¹ • q, j)))) i = _
            rw [map_add]; rfl
          map_smul' := fun c f => by
            ext ⟨q, i⟩
            change (ρ (coc g (g⁻¹ • q)) (c • (fun j => f (g⁻¹ • q, j)))) i = _
            rw [map_smul]; rfl }
      map_one' := by
        apply LinearMap.ext; intro f; ext ⟨q, i⟩
        simp [hcoc_one]
      map_mul' := fun g₁ g₂ => by
        apply LinearMap.ext; intro f; ext ⟨q, i⟩
        change (ρ (coc (g₁ * g₂) ((g₁ * g₂)⁻¹ • q)) (fun j => f ((g₁ * g₂)⁻¹ • q, j))) i =
          (ρ (coc g₁ (g₁⁻¹ • q)) (fun j =>
            (ρ (coc g₂ (g₂⁻¹ • (g₁⁻¹ • q))) (fun k => f (g₂⁻¹ • (g₁⁻¹ • q), k))) j)) i
        have hact : (g₁ * g₂)⁻¹ • q = g₂⁻¹ • (g₁⁻¹ • q) := by
          rw [mul_inv_rev, mul_smul]
        have hact2 : g₂ • ((g₁ * g₂)⁻¹ • q) = g₁⁻¹ • q := by
          rw [hact, smul_inv_smul]
        rw [hcoc_mul, hact2, map_mul, Module.End.mul_apply]
        simp only [hact] }
  have hchar : indRep.character = indChar H ρ.character := by
    ext g
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ((G ⧸ H) × Fin n))]
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    rw [Fintype.sum_prod_type]
    have hcoset : ∀ q : G ⧸ H,
        (∑ i : Fin n, (indRep g (Pi.single (M := fun _ => ℂ) (q, i) 1)) (q, i)) =
          if h : (rep q)⁻¹ * g * rep q ∈ H then ρ.character ⟨(rep q)⁻¹ * g * rep q, h⟩ else 0 := by
      intro q
      by_cases hfix : g⁻¹ • q = q
      · have hgq : g • q = q := by
          calc g • q = g • (g⁻¹ • q) := by rw [hfix]
            _ = q := smul_inv_smul g q
        have hmem : (rep q)⁻¹ * g * rep q ∈ H := by
          have := hcoc_mem g q
          simpa [hgq, mul_assoc] using this
        simp only [hmem, ↓reduceDIte]
        have hcoc_eq : coc g (g⁻¹ • q) = ⟨(rep q)⁻¹ * g * rep q, hmem⟩ := by
          ext; simp [coc, hfix, hgq, mul_assoc]
        rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)),
          Matrix.trace]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
        change (ρ (coc g (g⁻¹ • q)) (fun j => Pi.single (M := fun _ => ℂ) (q, i) 1 (g⁻¹ • q, j))) i = _
        rw [hcoc_eq, hfix]
        have hsingle : (fun j : Fin n => Pi.single (M := fun _ => ℂ) (q, i) 1 (q, j)) =
            Pi.single (M := fun _ => ℂ) i 1 := by
          ext j
          by_cases hij : j = i
          · subst hij; simp
          · simp [hij]
        rw [hsingle]
      · have hnmem : (rep q)⁻¹ * g * rep q ∉ H := by
          intro hmem
          apply hfix
          have hgq : g • q = q := by
            have heq : (QuotientGroup.mk (rep q) : G ⧸ H) = QuotientGroup.mk (g * rep q) :=
              QuotientGroup.eq.mpr (by simpa [mul_assoc] using hmem)
            calc g • q = g • (QuotientGroup.mk (rep q) : G ⧸ H) := by rw [hrep]
              _ = QuotientGroup.mk (g * rep q) := rfl
              _ = QuotientGroup.mk (rep q) := heq.symm
              _ = q := hrep q
          calc g⁻¹ • q = g⁻¹ • (g • q) := by rw [hgq]
            _ = q := inv_smul_smul g q
        simp only [hnmem, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        change (ρ (coc g (g⁻¹ • q)) (fun j => Pi.single (M := fun _ => ℂ) (q, i) 1 (g⁻¹ • q, j))) i = 0
        have hzero : (fun j : Fin n => Pi.single (M := fun _ => ℂ) (q, i) 1 (g⁻¹ • q, j)) = 0 := by
          ext j
          simp [hfix]
        rw [hzero, map_zero, Pi.zero_apply]
    simp_rw [hcoset]
    unfold indChar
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
          · apply Subtype.ext
            simp [hq]
        right_inv := fun x => by simp }
    have hsum_eq : (∑ x : G, if h : x⁻¹ * g * x ∈ H then ρ.character ⟨x⁻¹ * g * x, h⟩ else 0) =
        ∑ p : (G ⧸ H) × H,
          if h : (rep p.1 * p.2.1)⁻¹ * g * (rep p.1 * p.2.1) ∈ H then
            ρ.character ⟨(rep p.1 * p.2.1)⁻¹ * g * (rep p.1 * p.2.1), h⟩
          else 0 :=
      (Fintype.sum_equiv eGH _ _ (fun _ => rfl)).symm
    rw [hsum_eq, Fintype.sum_prod_type]
    have hinner : ∀ q : G ⧸ H,
        (∑ h : H, if hh : (rep q * h.1)⁻¹ * g * (rep q * h.1) ∈ H then
            ρ.character ⟨(rep q * h.1)⁻¹ * g * (rep q * h.1), hh⟩ else 0) =
          (Nat.card H : ℂ) *
            (if hq : (rep q)⁻¹ * g * rep q ∈ H then ρ.character ⟨(rep q)⁻¹ * g * rep q, hq⟩ else 0) := by
      intro q
      have hconst : ∀ h : H,
          (if hh : (rep q * h.1)⁻¹ * g * (rep q * h.1) ∈ H then
              ρ.character ⟨(rep q * h.1)⁻¹ * g * (rep q * h.1), hh⟩ else 0) =
            (if hq : (rep q)⁻¹ * g * rep q ∈ H then ρ.character ⟨(rep q)⁻¹ * g * rep q, hq⟩ else 0) := by
        intro h
        have hconj : (rep q * h.1)⁻¹ * g * (rep q * h.1) = h.1⁻¹ * ((rep q)⁻¹ * g * rep q) * h.1 := by
          group
        by_cases hq : (rep q)⁻¹ * g * rep q ∈ H
        · have hh : (rep q * h.1)⁻¹ * g * (rep q * h.1) ∈ H := by
            rw [hconj]
            exact H.mul_mem (H.mul_mem (H.inv_mem h.2) hq) h.2
          simp only [hh, hq, ↓reduceDIte]
          have hsub : (⟨(rep q * h.1)⁻¹ * g * (rep q * h.1), hh⟩ : H) =
              h⁻¹ * ⟨(rep q)⁻¹ * g * rep q, hq⟩ * h := by
            ext; exact hconj
          rw [hsub]
          simpa using ρ.char_conj ⟨(rep q)⁻¹ * g * rep q, hq⟩ h⁻¹
        · have hnh : (rep q * h.1)⁻¹ * g * (rep q * h.1) ∉ H := by
            intro hh
            apply hq
            have : (rep q)⁻¹ * g * rep q = h.1 * ((rep q * h.1)⁻¹ * g * (rep q * h.1)) * h.1⁻¹ := by
              group
            rw [this]
            exact H.mul_mem (H.mul_mem h.2 hh) (H.inv_mem h.2)
          simp only [hnh, hq, ↓reduceDIte]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    simp_rw [hinner, ← Finset.mul_sum, ← mul_assoc]
    have hHne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
    rw [inv_mul_cancel₀ hHne, one_mul]
  rw [← hchar]
  exact isActualChar_of_rep indRep

/-- `indChar H` maps `charRing H` into `charRing G`. -/
lemma indChar_mem_charRing {G : Type*} [Group G] [Finite G] (H : Subgroup G) {ψ : H → ℂ}
    (hψ : ψ ∈ charRing H) : indChar H ψ ∈ charRing G := by
  induction hψ using AddSubgroup.closure_induction with
  | mem a ha =>
    rcases ha with ⟨n, ρ, rfl⟩
    exact AddSubgroup.subset_closure (indChar_isActualChar H ρ)
  | zero =>
    rw [indChar_zero]; exact zero_mem _
  | add a b _ _ iha ihb =>
    rw [indChar_add]; exact add_mem iha ihb
  | neg a _ iha =>
    rw [indChar_neg]; exact neg_mem iha

/-- For any cyclic subgroup `C ≤ G` and any `ψ ∈ charRing C`, `indChar C ψ ∈ cyclicIndSubgroup G`. -/
lemma indChar_mem_cyclicIndSubgroup_of_cyclic {G : Type*} [Group G] [Finite G]
    (C : Subgroup G) (hC : IsCyclic C) {ψ : C → ℂ} (hψ : ψ ∈ charRing C) :
    indChar C ψ ∈ cyclicIndSubgroup G := by
  have : IsMulCommutative C := inferInstance
  rw [charRing_eq_closure_linearChar_of_comm] at hψ
  induction hψ using AddSubgroup.closure_induction with
  | mem a ha =>
    rcases ha with ⟨μ, rfl⟩
    exact AddSubgroup.subset_closure ⟨C, hC, μ, rfl⟩
  | zero => rw [indChar_zero]; exact zero_mem _
  | add a b _ _ iha ihb => rw [indChar_add]; exact add_mem iha ihb
  | neg a _ iha => rw [indChar_neg]; exact neg_mem iha

/-- Every induced cyclic character lies in `charRing G`, so `I(G) ≤ R(G)`. -/
lemma cyclicIndSubgroup_le_charRing (G : Type*) [Group G] [Finite G] :
    cyclicIndSubgroup G ≤ charRing G := by
  rw [cyclicIndSubgroup, AddSubgroup.closure_le]
  rintro _ ⟨C, _, μ, rfl⟩
  exact indChar_mem_charRing C (linearChar_mem_charRing μ)

end InducedRepresentation

section FrobeniusMackeyDeflation

/-- **Frobenius tensor identity**: for any class function `χ` on `G` and any `ψ : H → ℂ`,
`χ * Ind_H^G(ψ) = Ind_H^G(Res_H^G(χ) * ψ)`. -/
lemma mul_indChar {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    {χ : G → ℂ} (hχ_conj : ∀ g x : G, χ (x * g * x⁻¹) = χ g) (ψ : H → ℂ) :
    χ * indChar H ψ = indChar H (resChar H χ * ψ) := by
  ext g
  let _ : Fintype G := Fintype.ofFinite G
  simp only [Pi.mul_apply, indChar, resChar]
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · have : χ (x⁻¹ * g * x) = χ g := by simpa using hχ_conj g x⁻¹
    rw [this]
  · simp

/-- **Section 1 running-text claim (`C1.03`)**: `I(G)` is an ideal of `R(G)`. -/
theorem cyclicIndSubgroup_ideal_proved {G : Type*} [Group G] [Finite G]
    {χ α : G → ℂ} (hχ : χ ∈ charRing G) (hα : α ∈ cyclicIndSubgroup G) :
    χ * α ∈ cyclicIndSubgroup G := by
  induction hα using AddSubgroup.closure_induction with
  | mem a ha =>
    rcases ha with ⟨C, hCcyc, μ, rfl⟩
    rw [mul_indChar C (charRing_conj hχ)]
    exact indChar_mem_cyclicIndSubgroup_of_cyclic C hCcyc
      (charRing_mul_mem (resChar_mem_charRing C hχ) (linearChar_mem_charRing μ))
  | zero => simp
  | add a b _ _ iha ihb => rw [mul_add]; exact add_mem iha ihb
  | neg a _ iha => rw [mul_neg]; exact neg_mem iha

/-- **Frobenius reciprocity**: for any class function `χ : G → ℂ` and `ψ : H → ℂ`,
`⟨Ind_H^G(ψ), χ⟩_G = ⟨ψ, Res_H^G(χ)⟩_H`. -/
lemma charInner_indChar_left {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (ψ : H → ℂ) {χ : G → ℂ} (hχ_conj : ∀ g x : G, χ (x * g * x⁻¹) = χ g) :
    charInner (indChar H ψ) χ = charInner ψ (resChar H χ) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  unfold charInner indChar resChar
  simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ x : G,
      (∑ g : G, (Nat.card G : ℂ)⁻¹ *
          (((Nat.card H : ℂ)⁻¹ * (if h : x⁻¹ * g * x ∈ H then ψ ⟨x⁻¹ * g * x, h⟩ else 0)) * χ g⁻¹)) =
        (Nat.card G : ℂ)⁻¹ * ((Nat.card H : ℂ)⁻¹ * ∑ h : H, ψ h * χ h.1⁻¹) := by
    intro x
    have hreassoc : ∀ g : G,
        (Nat.card G : ℂ)⁻¹ * (((Nat.card H : ℂ)⁻¹ *
            (if h : x⁻¹ * g * x ∈ H then ψ ⟨x⁻¹ * g * x, h⟩ else 0)) * χ g⁻¹) =
        (Nat.card G : ℂ)⁻¹ * ((Nat.card H : ℂ)⁻¹ *
            ((if h : x⁻¹ * g * x ∈ H then ψ ⟨x⁻¹ * g * x, h⟩ else 0) * χ g⁻¹)) :=
      fun _ => by ring
    simp_rw [hreassoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    let e : G ≃ G := (MulAut.conj x).toEquiv
    have hsum_e :
        (∑ g : G, (if h : x⁻¹ * g * x ∈ H then ψ ⟨x⁻¹ * g * x, h⟩ else 0) * χ g⁻¹) =
        ∑ y : G, (if h : x⁻¹ * (x * y * x⁻¹) * x ∈ H then ψ ⟨x⁻¹ * (x * y * x⁻¹) * x, h⟩ else 0) *
          χ (x * y * x⁻¹)⁻¹ :=
      (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    rw [hsum_e]
    have hsimp : ∀ y : G,
        (if h : x⁻¹ * (x * y * x⁻¹) * x ∈ H then ψ ⟨x⁻¹ * (x * y * x⁻¹) * x, h⟩ else 0) *
            χ (x * y * x⁻¹)⁻¹ =
          if h : y ∈ H then ψ ⟨y, h⟩ * χ y⁻¹ else 0 := by
      intro y
      have heq : x⁻¹ * (x * y * x⁻¹) * x = y := by group
      have hinv : (x * y * x⁻¹)⁻¹ = x * y⁻¹ * x⁻¹ := by group
      rw [heq, hinv, hχ_conj y⁻¹ x]
      split_ifs <;> simp
    simp_rw [hsimp]
    have hsplit : (∑ y : G, if h : y ∈ H then ψ ⟨y, h⟩ * χ y⁻¹ else 0) =
        ∑ y ∈ Finset.univ.filter (· ∈ H), if h : y ∈ H then ψ ⟨y, h⟩ * χ y⁻¹ else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ H <;> simp [hy]
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun (h : H) _ => h.1)
      (fun h _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
      (fun _ _ _ _ heq => Subtype.ext heq)
      (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun h _ => by simp [h.2])
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
  have hGne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hGne, one_mul, Finset.mul_sum]
  rfl

/-- **Transitivity of induction**: for `K ≤ H ≤ G` and `ψ : K → ℂ`,
`Ind_H^G(Ind_{K≤H}^H(ψ)) = Ind_K^G(ψ)`. -/
lemma indChar_trans {G : Type*} [Group G] [Finite G] {K H : Subgroup G} (hKH : K ≤ H)
    (ψ : K → ℂ) :
    let K_in_H : Subgroup H := K.subgroupOf H
    let ψ' : K_in_H → ℂ := fun k => ψ ⟨k.1.1, k.2⟩
    indChar H (indChar K_in_H ψ') = indChar K ψ := by
  intro K_in_H ψ'
  ext g
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  unfold indChar
  have hcardK : Nat.card K_in_H = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv
  rw [hcardK]
  have hterm : ∀ x : G,
      (if hx : x⁻¹ * g * x ∈ H then
          (Nat.card K : ℂ)⁻¹ *
            ∑ y : H, if hy : y⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * y ∈ K_in_H then
              ψ' ⟨y⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * y, hy⟩ else 0
        else 0) =
      (Nat.card K : ℂ)⁻¹ *
        ∑ y : H, if hxy : (x * y.1)⁻¹ * g * (x * y.1) ∈ K then
          ψ ⟨(x * y.1)⁻¹ * g * (x * y.1), hxy⟩ else 0 := by
    intro x
    by_cases hx : x⁻¹ * g * x ∈ H
    · simp only [hx, ↓reduceDIte]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      have heq : (y⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * y : H).1 = (x * y.1)⁻¹ * g * (x * y.1) := by
        simp [mul_assoc]
      by_cases hxy : (x * y.1)⁻¹ * g * (x * y.1) ∈ K
      · have hy : y⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * y ∈ K_in_H := by
          change (y⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * y : H).1 ∈ K
          rw [heq]; exact hxy
        simp only [hy, hxy, ↓reduceDIte]
        simp [ψ', heq]
      · have hny : y⁻¹ * ⟨x⁻¹ * g * x, hx⟩ * y ∉ K_in_H := by
          intro hy; apply hxy; rw [← heq]; exact hy
        simp only [hny, hxy, ↓reduceDIte]
    · simp only [hx, ↓reduceDIte]
      symm
      rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun y _ => ?_
      have hnh : (x * y.1)⁻¹ * g * (x * y.1) ∉ K := by
        intro hxy
        apply hx
        have hmemH : (x * y.1)⁻¹ * g * (x * y.1) ∈ H := hKH hxy
        have : x⁻¹ * g * x = y.1 * ((x * y.1)⁻¹ * g * (x * y.1)) * y.1⁻¹ := by group
        rw [this]
        exact H.mul_mem (H.mul_mem y.2 hmemH) (H.inv_mem y.2)
      simp only [hnh, ↓reduceDIte]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hshift : ∀ y : H,
      (∑ x : G, if hxy : (x * y.1)⁻¹ * g * (x * y.1) ∈ K then
          ψ ⟨(x * y.1)⁻¹ * g * (x * y.1), hxy⟩ else 0) =
      (∑ z : G, if hz : z⁻¹ * g * z ∈ K then ψ ⟨z⁻¹ * g * z, hz⟩ else 0) := by
    intro y
    exact Fintype.sum_equiv (Equiv.mulRight y.1) _ _ fun _ => rfl
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
  have hHne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp [hHne]

/-- Helper for membership in `(K.map (MulAut.conj x)).subgroupOf H`. -/
lemma mem_conj_subgroupOf_iff {G : Type*} [Group G] {H K : Subgroup G} {x : G} {y : H} :
    y ∈ (K.map (MulAut.conj x).toMonoidHom).subgroupOf H ↔ x⁻¹ * y.1 * x ∈ K := by
  change y.1 ∈ K.map (MulAut.conj x).toMonoidHom ↔ x⁻¹ * y.1 * x ∈ K
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨k, hk, heq⟩
    have : x⁻¹ * y.1 * x = k := by rw [← heq]; group
    rwa [this]
  · intro h
    exact ⟨x⁻¹ * y.1 * x, h, by group⟩

/-- **Mackey restriction formula**: for `H, K ≤ G` and any class function `ψ : K → ℂ`,
`Res_H^G(Ind_K^G(ψ))` equals the sum over double cosets `d ∈ H \ G / K` (with representative `x = d.out`)
of `Ind_{H ∩ x K x⁻¹}^H (conj_x ψ)`. -/
lemma resChar_indChar_mackey {G : Type*} [Group G] [Finite G] (H K : Subgroup G)
    (ψ : K → ℂ) (hψ_conj : ∀ k₁ k₂ : K, ψ (k₂ * k₁ * k₂⁻¹) = ψ k₁) :
    haveI : Finite (DoubleCoset.Quotient (H : Set G) (K : Set G)) := Quotient.finite _
    letI : Fintype (DoubleCoset.Quotient (H : Set G) (K : Set G)) := Fintype.ofFinite _
    resChar H (indChar K ψ) =
      ∑ d : DoubleCoset.Quotient (H : Set G) (K : Set G),
        let x : G := d.out
        let L : Subgroup H := (K.map (MulAut.conj x).toMonoidHom).subgroupOf H
        let ψx : L → ℂ := fun l => ψ ⟨x⁻¹ * l.1.1 * x, mem_conj_subgroupOf_iff.mp l.2⟩
        indChar L ψx := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype K := Fintype.ofFinite K
  have : Finite (DoubleCoset.Quotient (H : Set G) (K : Set G)) := Quotient.finite _
  let _ : Fintype (DoubleCoset.Quotient (H : Set G) (K : Set G)) := Fintype.ofFinite _
  ext h
  simp only [resChar, indChar, Finset.sum_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : G => DoubleCoset.mk H K g)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  set x : G := d.out
  set L : Subgroup H := (K.map (MulAut.conj x).toMonoidHom).subgroupOf H
  have hfiber_sum :
      (Nat.card L : ℂ) *
        (∑ g ∈ Finset.univ.filter (fun g : G => DoubleCoset.mk H K g = d),
          if hg : g⁻¹ * h.1 * g ∈ K then ψ ⟨g⁻¹ * h.1 * g, hg⟩ else 0) =
      ∑ p : H × K,
        if hp : (p.1.1 * x * p.2.1)⁻¹ * h.1 * (p.1.1 * x * p.2.1) ∈ K then
          ψ ⟨(p.1.1 * x * p.2.1)⁻¹ * h.1 * (p.1.1 * x * p.2.1), hp⟩ else 0 := by
    let φ : H × K → G := fun p => p.1.1 * x * p.2.1
    have hmem : ∀ p : H × K, φ p ∈ Finset.univ.filter (fun g : G => DoubleCoset.mk H K g = d) := by
      intro p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdx : DoubleCoset.mk H K x = d := DoubleCoset.out_eq' d
      rw [← hdx]
      have h1 : DoubleCoset.mk H K (p.1.1 * x * p.2.1) = DoubleCoset.mk H K (p.1.1 * x) :=
        DoubleCoset.mk_mul_mem p.2 (p.1.1 * x)
      have h2 : DoubleCoset.mk H K (p.1.1 * x) = DoubleCoset.mk H K x :=
        DoubleCoset.mk_mem_mul p.1 x
      exact h1.trans h2
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (fun p _ => hmem p)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have hg_eq : DoubleCoset.mk H K x = DoubleCoset.mk H K g := (DoubleCoset.out_eq' d).trans hg.symm
    rcases DoubleCoset.eq.mp hg_eq with ⟨a₀, ha₀, b₀, hb₀, hg_ab⟩
    -- hg_ab : g = a₀ * x * b₀ (or x = a₀ * g * b₀; handle directly)
    have hcard_fib :
        (Finset.univ.filter (fun p : H × K => φ p = g)).card = Nat.card L := by
      let _ : Fintype L := Fintype.ofFinite L
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      let f : L → {p : H × K // p ∈ Finset.univ.filter (fun p => φ p = g)} := fun l =>
        ⟨(⟨a₀, ha₀⟩ * l.1, ⟨x⁻¹ * l.1.1⁻¹ * x * b₀, by
            have hk : x⁻¹ * l.1.1 * x ∈ K := mem_conj_subgroupOf_iff.mp l.2
            have hinv : x⁻¹ * l.1.1⁻¹ * x = (x⁻¹ * l.1.1 * x)⁻¹ := by group
            rw [hinv]
            exact K.mul_mem (K.inv_mem hk) hb₀⟩),
          by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
            calc a₀ * l.1.1 * x * (x⁻¹ * l.1.1⁻¹ * x * b₀)
                = a₀ * x * b₀ := by group
              _ = g := hg_ab.symm⟩
      have hbij : Function.Bijective f := by
        constructor
        · intro l₁ l₂ hEq
          have h1 : (⟨a₀, ha₀⟩ : H) * l₁.1 = ⟨a₀, ha₀⟩ * l₂.1 := by
            simpa [f] using congr_arg (fun z => z.1.1) hEq
          exact Subtype.ext (mul_left_cancel h1)
        · rintro ⟨⟨a, b⟩, hab⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at hab
          have hl_mem : (⟨a₀, ha₀⟩⁻¹ * a : H) ∈ L := by
            rw [mem_conj_subgroupOf_iff]
            have hrel : a.1 * x * b.1 = a₀ * x * b₀ := hab.trans hg_ab
            have heq : x⁻¹ * (a₀⁻¹ * a.1) * x = b₀ * b.1⁻¹ := by
              calc x⁻¹ * (a₀⁻¹ * a.1) * x = x⁻¹ * a₀⁻¹ * (a.1 * x * b.1) * b.1⁻¹ := by group
                _ = x⁻¹ * a₀⁻¹ * (a₀ * x * b₀) * b.1⁻¹ := by rw [hrel]
                _ = b₀ * b.1⁻¹ := by group
            change x⁻¹ * (a₀⁻¹ * a.1) * x ∈ K
            rw [heq]
            exact K.mul_mem hb₀ (K.inv_mem b.2)
          refine ⟨⟨⟨a₀, ha₀⟩⁻¹ * a, hl_mem⟩, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · ext; simp [f]
          · apply Subtype.ext
            have hrel : a.1 * x * b.1 = a₀ * x * b₀ := hab.trans hg_ab
            change x⁻¹ * (a₀⁻¹ * a.1)⁻¹ * x * b₀ = b.1
            calc x⁻¹ * (a₀⁻¹ * a.1)⁻¹ * x * b₀
                = x⁻¹ * a.1⁻¹ * (a₀ * x * b₀) := by group
              _ = x⁻¹ * a.1⁻¹ * (a.1 * x * b.1) := by rw [← hrel]
              _ = b.1 := by group
      exact (Fintype.card_of_bijective hbij).symm
    have hconst : ∀ p ∈ Finset.univ.filter (fun p : H × K => φ p = g),
        (if hp : (p.1.1 * x * p.2.1)⁻¹ * h.1 * (p.1.1 * x * p.2.1) ∈ K then
          ψ ⟨(p.1.1 * x * p.2.1)⁻¹ * h.1 * (p.1.1 * x * p.2.1), hp⟩ else 0) =
        (if hg' : g⁻¹ * h.1 * g ∈ K then ψ ⟨g⁻¹ * h.1 * g, hg'⟩ else 0) := by
      intro p hp
      have hpg : p.1.1 * x * p.2.1 = g := (Finset.mem_filter.mp hp).2
      simp only [hpg]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_fib]
  have hrhs :
      (∑ p : H × K,
        if hp : (p.1.1 * x * p.2.1)⁻¹ * h.1 * (p.1.1 * x * p.2.1) ∈ K then
          ψ ⟨(p.1.1 * x * p.2.1)⁻¹ * h.1 * (p.1.1 * x * p.2.1), hp⟩ else 0) =
      (Nat.card K : ℂ) *
        ∑ a : H,
          if ha : a⁻¹ * h * a ∈ L then
            ψ ⟨x⁻¹ * (a⁻¹ * h * a).1 * x, mem_conj_subgroupOf_iff.mp ha⟩
          else 0 := by
    rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hconstK : ∀ b : K,
        (if hp : (a.1 * x * b.1)⁻¹ * h.1 * (a.1 * x * b.1) ∈ K then
          ψ ⟨(a.1 * x * b.1)⁻¹ * h.1 * (a.1 * x * b.1), hp⟩ else 0) =
        if ha : a⁻¹ * h * a ∈ L then
          ψ ⟨x⁻¹ * (a⁻¹ * h * a).1 * x, mem_conj_subgroupOf_iff.mp ha⟩
        else 0 := by
      intro b
      have hconj : (a.1 * x * b.1)⁻¹ * h.1 * (a.1 * x * b.1) =
          b.1⁻¹ * (x⁻¹ * (a⁻¹ * h * a).1 * x) * b.1 := by
        simp [mul_assoc]
      have hiff : (a.1 * x * b.1)⁻¹ * h.1 * (a.1 * x * b.1) ∈ K ↔ a⁻¹ * h * a ∈ L := by
        rw [hconj, mem_conj_subgroupOf_iff]
        constructor
        · intro hm
          have : x⁻¹ * (a⁻¹ * h * a).1 * x = b.1 * (b.1⁻¹ * (x⁻¹ * (a⁻¹ * h * a).1 * x) * b.1) * b.1⁻¹ := by
            group
          rw [this]
          exact K.mul_mem (K.mul_mem b.2 hm) (K.inv_mem b.2)
        · intro hk
          exact K.mul_mem (K.mul_mem (K.inv_mem b.2) hk) b.2
      by_cases ha : a⁻¹ * h * a ∈ L
      · have hp : (a.1 * x * b.1)⁻¹ * h.1 * (a.1 * x * b.1) ∈ K := hiff.mpr ha
        simp only [hp, ha, ↓reduceDIte]
        have hxk : x⁻¹ * (a⁻¹ * h * a).1 * x ∈ K := mem_conj_subgroupOf_iff.mp ha
        have hsub : (⟨(a.1 * x * b.1)⁻¹ * h.1 * (a.1 * x * b.1), hp⟩ : K) =
            b⁻¹ * ⟨x⁻¹ * (a⁻¹ * h * a).1 * x, hxk⟩ * b := by
          ext; exact hconj
        rw [hsub]
        simpa using hψ_conj ⟨x⁻¹ * (a⁻¹ * h * a).1 * x, hxk⟩ b⁻¹
      · have hnp : (a.1 * x * b.1)⁻¹ * h.1 * (a.1 * x * b.1) ∉ K := fun hp => ha (hiff.mp hp)
        simp only [hnp, ha, ↓reduceDIte]
    simp_rw [hconstK, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hLne : (Nat.card L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hKne : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hEq := hfiber_sum.trans hrhs
  have h1 : (Nat.card K : ℂ)⁻¹ *
      (∑ g ∈ Finset.univ.filter (fun g : G => DoubleCoset.mk H K g = d),
        if hg : g⁻¹ * h.1 * g ∈ K then ψ ⟨g⁻¹ * h.1 * g, hg⟩ else 0) =
      (Nat.card K : ℂ)⁻¹ * ((Nat.card L : ℂ)⁻¹ * ((Nat.card L : ℂ) *
        ∑ g ∈ Finset.univ.filter (fun g : G => DoubleCoset.mk H K g = d),
          if hg : g⁻¹ * h.1 * g ∈ K then ψ ⟨g⁻¹ * h.1 * g, hg⟩ else 0)) := by
    rw [← mul_assoc (Nat.card L : ℂ)⁻¹, inv_mul_cancel₀ hLne, one_mul]
  rw [h1, hEq]
  rw [mul_left_comm (Nat.card L : ℂ)⁻¹, ← mul_assoc (Nat.card K : ℂ)⁻¹,
    inv_mul_cancel₀ hKne, one_mul]

/-- **Lemma 2.1(2)**: Mackey restriction `Res_H^G(I(G)) ⊆ I(H)`. -/
theorem resChar_mem_cyclicIndSubgroup {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) {α : G → ℂ} (hα : α ∈ cyclicIndSubgroup G) :
    resChar H α ∈ cyclicIndSubgroup H := by
  induction hα using AddSubgroup.closure_induction with
  | mem a ha =>
    rcases ha with ⟨C, hC, μ, rfl⟩
    have hμ_conj : ∀ c₁ c₂ : C, μ.toFunC (c₂ * c₁ * c₂⁻¹) = μ.toFunC c₁ := by
      intro c₁ c₂
      have : IsMulCommutative C := inferInstance
      simp [LinearChar.toFunC, mul_assoc]
    rw [resChar_indChar_mackey H C μ.toFunC hμ_conj]
    refine sum_mem fun d _ => ?_
    set x : G := d.out
    set L : Subgroup H := (C.map (MulAut.conj x).toMonoidHom).subgroupOf H
    let f : L →* C :=
      { toFun := fun l => ⟨x⁻¹ * l.1.1 * x, mem_conj_subgroupOf_iff.mp l.2⟩
        map_one' := by ext; simp
        map_mul' := fun l₁ l₂ => by ext; simp [mul_assoc] }
    have hfinj : Function.Injective f := by
      intro l₁ l₂ heq
      have hval : x⁻¹ * l₁.1.1 * x = x⁻¹ * l₂.1.1 * x := congr_arg Subtype.val heq
      have h1 : l₁.1.1 = l₂.1.1 := by
        calc l₁.1.1 = x * (x⁻¹ * l₁.1.1 * x) * x⁻¹ := by group
          _ = x * (x⁻¹ * l₂.1.1 * x) * x⁻¹ := by rw [hval]
          _ = l₂.1.1 := by group
      exact Subtype.ext (Subtype.ext h1)
    have hLcyc : IsCyclic L := isCyclic_of_injective f hfinj
    exact AddSubgroup.subset_closure ⟨L, hLcyc, μ.comp f, rfl⟩
  | zero =>
    show (0 : H → ℂ) ∈ cyclicIndSubgroup H
    exact zero_mem _
  | add a b _ _ iha ihb =>
    show resChar H a + resChar H b ∈ cyclicIndSubgroup H
    exact add_mem iha ihb
  | neg a _ iha =>
    show -resChar H a ∈ cyclicIndSubgroup H
    exact neg_mem iha

/-- Deflation of a class function `χ : G → ℂ` to `G ⧸ N` by averaging over `N`-cosets:
`deflate N χ (gN) = |N|⁻¹ ∑_{n ∈ N} χ(g * n)`. -/
def deflateChar {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (χ : G → ℂ) : (G ⧸ N) → ℂ :=
  Quotient.lift
    (fun g : G =>
      letI : Fintype N := Fintype.ofFinite N
      (Nat.card N : ℂ)⁻¹ * ∑ n : N, χ (g * n.1))
    (fun g₁ g₂ hrel => by
      let _ : Fintype N := Fintype.ofFinite N
      have hm : g₁⁻¹ * g₂ ∈ N := QuotientGroup.leftRel_apply.mp hrel
      congr 1
      let e : N ≃ N := Equiv.mulLeft ⟨g₁⁻¹ * g₂, hm⟩
      refine (Fintype.sum_equiv e _ _ fun n => ?_).symm
      have hcoe : (e n).1 = g₁⁻¹ * g₂ * n.1 := rfl
      rw [hcoe]
      congr 1
      group)

lemma deflateChar_inflate {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (ψ : (G ⧸ N) → ℂ) :
    deflateChar N (ψ ∘ (QuotientGroup.mk' N)) = ψ := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    let _ : Fintype N := Fintype.ofFinite N
    change (Nat.card N : ℂ)⁻¹ * ∑ n : N, ψ (QuotientGroup.mk' N (g * n.1)) = ψ (QuotientGroup.mk' N g)
    have hconst : ∀ n : N, ψ (QuotientGroup.mk' N (g * n.1)) = ψ (QuotientGroup.mk' N g) := by
      intro n
      congr 1
      have h1 : QuotientGroup.mk' N n.1 = 1 := (QuotientGroup.eq_one_iff n.1).mpr n.2
      rw [map_mul, h1, mul_one]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
    have hNne : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [← mul_assoc, inv_mul_cancel₀ hNne, one_mul]

lemma deflateChar_add {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (χ₁ χ₂ : G → ℂ) :
    deflateChar N (χ₁ + χ₂) = deflateChar N χ₁ + deflateChar N χ₂ := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    let _ : Fintype N := Fintype.ofFinite N
    change (Nat.card N : ℂ)⁻¹ * ∑ n : N, (χ₁ (g * n.1) + χ₂ (g * n.1)) =
      (Nat.card N : ℂ)⁻¹ * ∑ n : N, χ₁ (g * n.1) + (Nat.card N : ℂ)⁻¹ * ∑ n : N, χ₂ (g * n.1)
    rw [Finset.sum_add_distrib, mul_add]

lemma deflateChar_neg {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (χ : G → ℂ) : deflateChar N (-χ) = -deflateChar N χ := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    let _ : Fintype N := Fintype.ofFinite N
    change (Nat.card N : ℂ)⁻¹ * ∑ n : N, (-χ (g * n.1)) =
      -((Nat.card N : ℂ)⁻¹ * ∑ n : N, χ (g * n.1))
    rw [Finset.sum_neg_distrib, mul_neg]

lemma deflateChar_smul {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (c : ℂ) (χ : G → ℂ) : deflateChar N (c • χ) = c • deflateChar N χ := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    let _ : Fintype N := Fintype.ofFinite N
    change (Nat.card N : ℂ)⁻¹ * ∑ n : N, (c * χ (g * n.1)) =
      c * ((Nat.card N : ℂ)⁻¹ * ∑ n : N, χ (g * n.1))
    rw [← Finset.mul_sum, mul_left_comm]

/-- Deflation maps every induced linear character `Ind_C^G(μ)` to either `0` (if `μ|_{C ∩ N} ≠ 1`)
or `Ind_{CN/N}^{G/N}(μ̄)` (if `μ|_{C ∩ N} = 1`). -/
lemma deflateChar_indChar_linear {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (C : Subgroup G) (hC : IsCyclic C) (μ : LinearChar C) :
    deflateChar N (indChar C μ.toFunC) ∈ cyclicIndSubgroup (G ⧸ N) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype N := Fintype.ofFinite N
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  by_cases htriv : ∀ c : C, c.1 ∈ N → μ c = 1
  · let Cbar : Subgroup (G ⧸ N) := C.map (QuotientGroup.mk' N)
    have hCbar_cyc : IsCyclic Cbar :=
      isCyclic_of_surjective ((QuotientGroup.mk' N).subgroupMap C)
        ((QuotientGroup.mk' N).subgroupMap_surjective C)
    let φ : C →* Cbar := (QuotientGroup.mk' N).subgroupMap C
    have hφ_surj : Function.Surjective φ := (QuotientGroup.mk' N).subgroupMap_surjective C
    have hφ_eq : ∀ c₁ c₂ : C, φ c₁ = φ c₂ → μ c₁ = μ c₂ := by
      intro c₁ c₂ heq
      have h1 : φ (c₁ * c₂⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
      have hmemN : (c₁ * c₂⁻¹ : C).1 ∈ N := by
        have hq : QuotientGroup.mk' N (c₁ * c₂⁻¹ : C).1 = 1 := congr_arg Subtype.val h1
        exact (QuotientGroup.eq_one_iff _).mp hq
      have hμ1 : μ (c₁ * c₂⁻¹) = 1 := htriv (c₁ * c₂⁻¹) hmemN
      rw [map_mul, map_inv, mul_inv_eq_one] at hμ1
      exact hμ1
    let μbar : LinearChar Cbar :=
      { toFun := fun y => μ (Classical.choose (hφ_surj y))
        map_one' := by
          have hc := Classical.choose_spec (hφ_surj 1)
          exact (hφ_eq _ 1 (hc.trans (map_one φ).symm)).trans (map_one μ)
        map_mul' := fun y₁ y₂ => by
          have hc1 := Classical.choose_spec (hφ_surj y₁)
          have hc2 := Classical.choose_spec (hφ_surj y₂)
          have hc12 := Classical.choose_spec (hφ_surj (y₁ * y₂))
          rw [← map_mul]
          exact hφ_eq _ _ (hc12.trans (by rw [map_mul, hc1, hc2])) }
    have hμbar_apply : ∀ c : C, μbar (φ c) = μ c := fun c =>
      hφ_eq _ c (Classical.choose_spec (hφ_surj (φ c)))
    have heq : deflateChar N (indChar C μ.toFunC) = indChar Cbar μbar.toFunC := by
      ext q
      induction q using QuotientGroup.induction_on with
      | H g =>
        change (Nat.card N : ℂ)⁻¹ *
            ∑ n : N, (Nat.card C : ℂ)⁻¹ *
              (∑ x : G, if hx : x⁻¹ * (g * n.1) * x ∈ C then μ.toFunC ⟨x⁻¹ * (g * n.1) * x, hx⟩ else 0) =
          (Nat.card Cbar : ℂ)⁻¹ *
            ∑ y : G ⧸ N, if hy : y⁻¹ * (QuotientGroup.mk' N g) * y ∈ Cbar then
              μbar.toFunC ⟨y⁻¹ * (QuotientGroup.mk' N g) * y, hy⟩ else 0
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hCN_card : Nat.card C = Nat.card Cbar * Nat.card (C ⊓ N : Subgroup G) := by
          have hker_card : Nat.card φ.ker = Nat.card (C ⊓ N : Subgroup G) := by
            let e : φ.ker ≃ (C ⊓ N : Subgroup G) :=
              { toFun := fun c => ⟨c.1.1, ⟨c.1.2, (QuotientGroup.eq_one_iff c.1.1).mp (congr_arg Subtype.val c.2)⟩⟩
                invFun := fun z => ⟨⟨z.1, z.2.1⟩, Subtype.ext ((QuotientGroup.eq_one_iff z.1).mpr z.2.2)⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Nat.card_congr e
          have hrange_card : Nat.card φ.range = Nat.card Cbar := by
            rw [MonoidHom.range_eq_top.mpr hφ_surj]
            exact Nat.card_congr Subgroup.topEquiv.toEquiv
          have hlag := Subgroup.card_mul_index φ.ker
          rw [← hker_card]
          have hidx : φ.ker.index = Nat.card Cbar := by
            rw [← hrange_card]
            exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
          rw [← hidx, mul_comm]
          exact hlag.symm
        have hinner : ∀ x : G,
            (∑ n : N, if hx : x⁻¹ * (g * n.1) * x ∈ C then
                μ.toFunC ⟨x⁻¹ * (g * n.1) * x, hx⟩ else 0) =
            (Nat.card (C ⊓ N : Subgroup G) : ℂ) *
              (if hy : (QuotientGroup.mk' N x)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x ∈ Cbar then
                μbar.toFunC ⟨(QuotientGroup.mk' N x)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x, hy⟩
              else 0) := by
          intro x
          by_cases hy : (QuotientGroup.mk' N x)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x ∈ Cbar
          · simp only [hy, ↓reduceDIte]
            rcases hy with ⟨c₀, hc₀, hc₀_eq⟩
            have hmemN : g⁻¹ * (x * c₀ * x⁻¹) ∈ N := by
              have hq : QuotientGroup.mk' N (x⁻¹ * g * x) = QuotientGroup.mk' N c₀ := by
                simpa [map_mul, map_inv] using hc₀_eq.symm
              have hq2 : QuotientGroup.mk' N g = QuotientGroup.mk' N (x * c₀ * x⁻¹) := by
                have := congr_arg (fun z => QuotientGroup.mk' N x * z * (QuotientGroup.mk' N x)⁻¹) hq
                simpa [map_mul, map_inv, mul_assoc] using this
              exact QuotientGroup.eq.mp hq2
            let n₀ : N := ⟨g⁻¹ * (x * c₀ * x⁻¹), hmemN⟩
            have hcond : ∀ n : N, x⁻¹ * (g * n.1) * x ∈ C ↔ x⁻¹ * (n₀⁻¹ * n).1 * x ∈ (C ⊓ N : Subgroup G) := by
              intro n
              have hdecomp : x⁻¹ * (g * n.1) * x = c₀ * (x⁻¹ * (n₀⁻¹ * n).1 * x) := by
                simp only [Subgroup.coe_mul, Subgroup.coe_inv, n₀]; group
              have hnN : x⁻¹ * (n₀⁻¹ * n).1 * x ∈ N :=
                Subgroup.Normal.conj_mem' (inferInstance : N.Normal) (n₀⁻¹ * n).1 (n₀⁻¹ * n).2 x
              rw [hdecomp]
              exact ⟨fun h => ⟨(C.mul_mem_cancel_left hc₀).mp h, hnN⟩, fun h => C.mul_mem hc₀ h.1⟩
            have hval : ∀ n : N, (hx : x⁻¹ * (g * n.1) * x ∈ C) →
                μ.toFunC ⟨x⁻¹ * (g * n.1) * x, hx⟩ =
                μbar.toFunC ⟨(QuotientGroup.mk' N x)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x,
                  ⟨c₀, hc₀, hc₀_eq⟩⟩ := by
              intro n hx
              have hφ_eq' : φ ⟨x⁻¹ * (g * n.1) * x, hx⟩ =
                  ⟨(QuotientGroup.mk' N x)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x,
                    ⟨c₀, hc₀, hc₀_eq⟩⟩ := by
                ext
                change QuotientGroup.mk' N (x⁻¹ * (g * n.1) * x) = _
                simp [map_mul, map_inv, (QuotientGroup.eq_one_iff n.1).mpr n.2]
              rw [← hφ_eq']
              change (μ ⟨x⁻¹ * (g * n.1) * x, hx⟩ : ℂ) = (μbar (φ ⟨x⁻¹ * (g * n.1) * x, hx⟩) : ℂ)
              rw [hμbar_apply]
            have hsum_eq : (∑ n : N, if hx : x⁻¹ * (g * n.1) * x ∈ C then
                μ.toFunC ⟨x⁻¹ * (g * n.1) * x, hx⟩ else 0) =
                ((Finset.univ.filter (fun n : N => x⁻¹ * (g * n.1) * x ∈ C)).card : ℂ) *
                μbar.toFunC ⟨(QuotientGroup.mk' N x)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x,
                  ⟨c₀, hc₀, hc₀_eq⟩⟩ := by
              have hite : ∀ n : N,
                  (if hx : x⁻¹ * (g * n.1) * x ∈ C then μ.toFunC ⟨x⁻¹ * (g * n.1) * x, hx⟩ else 0) =
                  if x⁻¹ * (g * n.1) * x ∈ C then
                    μbar.toFunC ⟨(QuotientGroup.mk' N x)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x,
                      ⟨c₀, hc₀, hc₀_eq⟩⟩
                  else 0 := by
                intro n
                by_cases hx : x⁻¹ * (g * n.1) * x ∈ C
                · simp only [hx, ↓reduceDIte, ↓reduceIte]
                  exact hval n hx
                · simp only [hx, ↓reduceDIte, ↓reduceIte]
              simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rw [hsum_eq]
            congr 1
            norm_cast
            let _ : Fintype (C ⊓ N : Subgroup G) := Fintype.ofFinite _
            rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
            let f : {n : N // n ∈ Finset.univ.filter (fun n : N => x⁻¹ * (g * n.1) * x ∈ C)} →
                (C ⊓ N : Subgroup G) := fun n =>
              ⟨x⁻¹ * (n₀⁻¹ * n.1).1 * x, (hcond n.1).mp (Finset.mem_filter.mp n.2).2⟩
            have hbij : Function.Bijective f := by
              constructor
              · intro n₁ n₂ heq
                have hv : x⁻¹ * (n₀⁻¹ * n₁.1).1 * x = x⁻¹ * (n₀⁻¹ * n₂.1).1 * x :=
                  congr_arg Subtype.val heq
                have hv2 : (n₀⁻¹ * n₁.1 : N) = n₀⁻¹ * n₂.1 := by
                  ext
                  calc (n₀⁻¹ * n₁.1).1 = x * (x⁻¹ * (n₀⁻¹ * n₁.1).1 * x) * x⁻¹ := by group
                    _ = x * (x⁻¹ * (n₀⁻¹ * n₂.1).1 * x) * x⁻¹ := by rw [hv]
                    _ = (n₀⁻¹ * n₂.1).1 := by group
                exact Subtype.ext (mul_left_cancel hv2)
              · rintro ⟨z, hzC, hzN⟩
                let n : N := n₀ * ⟨x * z * x⁻¹, Subgroup.Normal.conj_mem (inferInstance : N.Normal) z hzN x⟩
                have hn_mem : x⁻¹ * (g * n.1) * x ∈ C := by
                  rw [hcond n]
                  have heq : x⁻¹ * (n₀⁻¹ * n).1 * x = z := by simp [n, mul_assoc]
                  rw [heq]; exact ⟨hzC, hzN⟩
                refine ⟨⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn_mem⟩⟩, ?_⟩
                ext; simp [f, n, mul_assoc]
            exact Fintype.card_of_bijective hbij
          · simp only [hy, ↓reduceDIte, mul_zero]
            refine Finset.sum_eq_zero fun n _ => ?_
            have hnx : x⁻¹ * (g * n.1) * x ∉ C := by
              intro hx
              apply hy
              refine ⟨x⁻¹ * (g * n.1) * x, hx, ?_⟩
              simp [map_mul, map_inv, (QuotientGroup.eq_one_iff n.1).mpr n.2]
            simp only [hnx, ↓reduceDIte]
        simp_rw [hinner, ← Finset.mul_sum]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : G => QuotientGroup.mk' N x)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        have hfibN : ∀ y : G ⧸ N,
            (∑ x ∈ Finset.univ.filter (fun x : G => QuotientGroup.mk' N x = y),
              if hy : (QuotientGroup.mk' N x)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x ∈ Cbar then
                μbar.toFunC ⟨(QuotientGroup.mk' N x)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x, hy⟩
              else 0) =
            (Nat.card N : ℂ) *
              (if hy : y⁻¹ * QuotientGroup.mk' N g * y ∈ Cbar then
                μbar.toFunC ⟨y⁻¹ * QuotientGroup.mk' N g * y, hy⟩ else 0) := by
          intro y
          induction y using QuotientGroup.induction_on with
          | H x₀ =>
            have hcard_f : (Finset.univ.filter (fun x : G => QuotientGroup.mk' N x = QuotientGroup.mk' N x₀)).card =
                Nat.card N := by
              rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
              let f : N → {x : G // x ∈ Finset.univ.filter (fun x : G => QuotientGroup.mk' N x = QuotientGroup.mk' N x₀)} :=
                fun n => ⟨x₀ * n.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simp [map_mul, (QuotientGroup.eq_one_iff n.1).mpr n.2]⟩⟩
              have hbij : Function.Bijective f := by
                constructor
                · intro n₁ n₂ h; exact Subtype.ext (mul_left_cancel (congr_arg Subtype.val h))
                · rintro ⟨x, hx⟩
                  have hq := (Finset.mem_filter.mp hx).2
                  have hm : x₀⁻¹ * x ∈ N := QuotientGroup.eq.mp hq.symm
                  exact ⟨⟨x₀⁻¹ * x, hm⟩, by ext; simp [f]⟩
              exact (Fintype.card_of_bijective hbij).symm
            have hconst : ∀ x ∈ Finset.univ.filter (fun x : G => QuotientGroup.mk' N x = QuotientGroup.mk' N x₀),
                (if hy : (QuotientGroup.mk' N x)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x ∈ Cbar then
                  μbar.toFunC ⟨(QuotientGroup.mk' N x)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x, hy⟩
                else 0) =
                (if hy : (QuotientGroup.mk' N x₀)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x₀ ∈ Cbar then
                  μbar.toFunC ⟨(QuotientGroup.mk' N x₀)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x₀, hy⟩
                else 0) := by
              intro x hx
              have hxe : QuotientGroup.mk' N x = QuotientGroup.mk' N x₀ := (Finset.mem_filter.mp hx).2
              simp only [hxe]
            change (∑ x ∈ Finset.univ.filter (fun x : G => QuotientGroup.mk' N x = QuotientGroup.mk' N x₀),
                if hy : (QuotientGroup.mk' N x)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x ∈ Cbar then
                  μbar.toFunC ⟨(QuotientGroup.mk' N x)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x, hy⟩
                else 0) =
              (Nat.card N : ℂ) *
                (if hy : (QuotientGroup.mk' N x₀)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x₀ ∈ Cbar then
                  μbar.toFunC ⟨(QuotientGroup.mk' N x₀)⁻¹ * QuotientGroup.mk' N g * QuotientGroup.mk' N x₀, hy⟩
                else 0)
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_f]
        simp_rw [hfibN, ← Finset.mul_sum]
        have hNne : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
        have hCNne : (Nat.card (C ⊓ N : Subgroup G) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
        have hCbarne : (Nat.card Cbar : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
        have hcast : (Nat.card C : ℂ) = (Nat.card Cbar : ℂ) * (Nat.card (C ⊓ N : Subgroup G) : ℂ) := by
          exact_mod_cast hCN_card
        rw [hcast]
        field_simp [hNne, hCbarne, hCNne]
    rw [heq]
    exact AddSubgroup.subset_closure ⟨Cbar, hCbar_cyc, μbar, rfl⟩
  · push Not at htriv
    rcases htriv with ⟨c₀, hc₀N, hμc₀⟩
    have hzero : deflateChar N (indChar C μ.toFunC) = 0 := by
      ext q
      induction q using QuotientGroup.induction_on with
      | H g =>
        change (Nat.card N : ℂ)⁻¹ *
            ∑ n : N, (Nat.card C : ℂ)⁻¹ *
              (∑ x : G, if hx : x⁻¹ * (g * n.1) * x ∈ C then μ.toFunC ⟨x⁻¹ * (g * n.1) * x, hx⟩ else 0) = 0
        rw [← Finset.mul_sum, Finset.sum_comm]
        rw [mul_eq_zero]; right; rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun x _ => ?_
        let n₀ : N := ⟨x * c₀.1 * x⁻¹, Subgroup.Normal.conj_mem (inferInstance : N.Normal) c₀.1 hc₀N x⟩
        have hshift : (μ c₀ : ℂ) *
            (∑ n : N, if hx : x⁻¹ * (g * n.1) * x ∈ C then μ.toFunC ⟨x⁻¹ * (g * n.1) * x, hx⟩ else 0) =
            ∑ n : N, if hx : x⁻¹ * (g * n.1) * x ∈ C then μ.toFunC ⟨x⁻¹ * (g * n.1) * x, hx⟩ else 0 := by
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.mulRight n₀) _ _ fun n => ?_
          change (μ c₀ : ℂ) * (if hx : x⁻¹ * (g * n.1) * x ∈ C then μ.toFunC ⟨x⁻¹ * (g * n.1) * x, hx⟩ else 0) =
            if hx' : x⁻¹ * (g * (n * n₀).1) * x ∈ C then μ.toFunC ⟨x⁻¹ * (g * (n * n₀).1) * x, hx'⟩ else 0
          have hconj : x⁻¹ * (g * (n * n₀).1) * x = (x⁻¹ * (g * n.1) * x) * c₀.1 := by
            simp only [Subgroup.coe_mul, n₀]; group
          by_cases hx : x⁻¹ * (g * n.1) * x ∈ C
          · have hx' : x⁻¹ * (g * (n * n₀).1) * x ∈ C := by
              rw [hconj]; exact C.mul_mem hx c₀.2
            simp only [hx, hx', ↓reduceDIte]
            have hsub : (⟨x⁻¹ * (g * (n * n₀).1) * x, hx'⟩ : C) = ⟨x⁻¹ * (g * n.1) * x, hx⟩ * c₀ := by
              ext; exact hconj
            rw [hsub]
            simp [LinearChar.toFunC, mul_comm]
          · have hnx' : x⁻¹ * (g * (n * n₀).1) * x ∉ C := by
              intro hx'
              apply hx
              rw [hconj] at hx'
              exact (C.mul_mem_cancel_right c₀.2).mp hx'
            simp only [hx, hnx', ↓reduceDIte, mul_zero]
        have hsub0 : ((μ c₀ : ℂ) - 1) *
            (∑ n : N, if hx : x⁻¹ * (g * n.1) * x ∈ C then μ.toFunC ⟨x⁻¹ * (g * n.1) * x, hx⟩ else 0) = 0 := by
          rw [sub_mul, one_mul, hshift, sub_self]
        have hne1 : (μ c₀ : ℂ) - 1 ≠ 0 := by
          intro h; apply hμc₀; ext; exact sub_eq_zero.mp h
        exact (mul_eq_zero.mp hsub0).resolve_left hne1
    rw [hzero]
    exact zero_mem _

lemma deflateChar_mem_cyclicIndSubgroup {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {α : G → ℂ} (hα : α ∈ cyclicIndSubgroup G) :
    deflateChar N α ∈ cyclicIndSubgroup (G ⧸ N) := by
  induction hα using AddSubgroup.closure_induction with
  | mem a ha =>
    rcases ha with ⟨C, hC, μ, rfl⟩
    exact deflateChar_indChar_linear N C hC μ
  | zero =>
    have h0 : deflateChar N (0 : G → ℂ) = 0 := by
      ext q; induction q using QuotientGroup.induction_on with | H g => simp [deflateChar]
    rw [h0]; exact zero_mem _
  | add a b _ _ iha ihb => rw [deflateChar_add]; exact add_mem iha ihb
  | neg a _ iha => rw [deflateChar_neg]; exact neg_mem iha

/-- **Lemma 2.1(1)**: Quotient inheritance of property `(R)`. -/
theorem hasPropertyR_quotient_proved {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hR : HasPropertyR G) :
    HasPropertyR (G ⧸ N) := by
  intro ψ hψ
  have hinf : (ψ ∘ QuotientGroup.mk' N) ∈ charRing G :=
    comp_mem_charRing (QuotientGroup.mk' N) hψ
  rcases hR _ hinf with ⟨c, hα⟩
  refine ⟨c, ?_⟩
  have hdef := deflateChar_mem_cyclicIndSubgroup N hα
  have hsub : deflateChar N (ψ ∘ QuotientGroup.mk' N - (c : ℂ) • trivChar G) =
      ψ - (c : ℂ) • trivChar (G ⧸ N) := by
    rw [sub_eq_add_neg, deflateChar_add, deflateChar_inflate, deflateChar_neg, deflateChar_smul]
    have h1 : deflateChar N (trivChar G) = trivChar (G ⧸ N) := by
      have : trivChar G = trivChar (G ⧸ N) ∘ QuotientGroup.mk' N := rfl
      rw [this, deflateChar_inflate]
    rw [h1, ← sub_eq_add_neg]
  rwa [hsub] at hdef

end FrobeniusMackeyDeflation

section IsoInvariance

/-- Isomorphism invariance of `cyclicIndSubgroup`, `HasPropertyR`, and `HasLocalPropertyR`. -/
lemma comp_mem_cyclicIndSubgroup_of_mulEquiv {G H : Type*} [Group G] [Finite G]
    [Group H] [Finite H] (e : H ≃* G) {α : G → ℂ} (hα : α ∈ cyclicIndSubgroup G) :
    (α ∘ e) ∈ cyclicIndSubgroup H := by
  induction hα using AddSubgroup.closure_induction with
  | mem a ha =>
    rcases ha with ⟨C, hC, μ, rfl⟩
    let C' : Subgroup H := C.comap e.toMonoidHom
    let eC : C' ≃* C :=
      { toFun := fun x => ⟨e x.1, x.2⟩
        invFun := fun y => ⟨e.symm y.1, by change e (e.symm y.1) ∈ C; simp [y.2]⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp
        map_mul' := fun x y => by ext; simp }
    have hC'cyc : IsCyclic C' := isCyclic_of_surjective eC.symm.toMonoidHom eC.symm.surjective
    let μ' : LinearChar C' := μ.comp eC.toMonoidHom
    have heq : (indChar C μ.toFunC ∘ e) = indChar C' μ'.toFunC := by
      ext h
      let _ : Fintype G := Fintype.ofFinite G
      let _ : Fintype H := Fintype.ofFinite H
      change (Nat.card C : ℂ)⁻¹ *
          ∑ x : G, (if hx : x⁻¹ * e h * x ∈ C then μ.toFunC ⟨x⁻¹ * e h * x, hx⟩ else 0) =
        (Nat.card C' : ℂ)⁻¹ *
          ∑ y : H, (if hy : y⁻¹ * h * y ∈ C' then μ'.toFunC ⟨y⁻¹ * h * y, hy⟩ else 0)
      rw [Nat.card_congr eC.toEquiv]
      congr 1
      refine (Fintype.sum_equiv e.toEquiv _ _ fun y => ?_).symm
      change (if hy : y⁻¹ * h * y ∈ C' then μ'.toFunC ⟨y⁻¹ * h * y, hy⟩ else 0) =
        if hx : (e y)⁻¹ * e h * e y ∈ C then μ.toFunC ⟨(e y)⁻¹ * e h * e y, hx⟩ else 0
      have hconj : (e y)⁻¹ * e h * e y = e (y⁻¹ * h * y) := by simp [map_mul, map_inv]
      by_cases hy : y⁻¹ * h * y ∈ C'
      · have hx : (e y)⁻¹ * e h * e y ∈ C := by rw [hconj]; exact hy
        simp only [hx, hy, ↓reduceDIte]
        simp only [LinearChar.toFunC, μ', eC, MonoidHom.comp_apply]
        congr 2
        exact Subtype.ext hconj.symm
      · have hnx : (e y)⁻¹ * e h * e y ∉ C := by rw [hconj]; exact hy
        simp only [hnx, hy, ↓reduceDIte]
    rw [heq]
    exact AddSubgroup.subset_closure ⟨C', hC'cyc, μ', rfl⟩
  | zero =>
    show (0 : H → ℂ) ∈ cyclicIndSubgroup H; exact zero_mem _
  | add a b _ _ iha ihb =>
    show (a ∘ e) + (b ∘ e) ∈ cyclicIndSubgroup H; exact add_mem iha ihb
  | neg a _ iha =>
    show -(a ∘ e) ∈ cyclicIndSubgroup H; exact neg_mem iha

theorem hasPropertyR_of_mulEquiv {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (e : H ≃* G) (hG : HasPropertyR G) : HasPropertyR H := by
  intro χ hχ
  have hχG : (χ ∘ e.symm) ∈ charRing G := comp_mem_charRing e.symm.toMonoidHom hχ
  rcases hG _ hχG with ⟨c, hα⟩
  refine ⟨c, ?_⟩
  have hcomp := comp_mem_cyclicIndSubgroup_of_mulEquiv e hα
  have heq : ((χ ∘ e.symm - (c : ℂ) • trivChar G) ∘ e) = χ - (c : ℂ) • trivChar H := by
    ext h; simp [trivChar]
  rwa [heq] at hcomp

theorem hasLocalPropertyR_of_mulEquiv {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (e : H ≃* G) {p : ℕ} (hG : HasLocalPropertyR G p) : HasLocalPropertyR H p := by
  intro χ hχ
  have hχG : (χ ∘ e.symm) ∈ charRing G := comp_mem_charRing e.symm.toMonoidHom hχ
  rcases hG _ hχG with ⟨c, α, hα, β, hβ, heq⟩
  refine ⟨c, α ∘ e, comp_mem_cyclicIndSubgroup_of_mulEquiv e hα,
    β ∘ e, comp_mem_charRing e.toMonoidHom hβ, ?_⟩
  ext h
  have := congr_fun heq (e h)
  simpa [trivChar] using this

end IsoInvariance

end Rukolaine.Proofs
