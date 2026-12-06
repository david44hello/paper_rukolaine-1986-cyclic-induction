/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Defs.SolvableDefs
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.PGroupDichotomy
public import Rukolaine.Proofs.PSL3_3AndPSL3_4

/-!
# Proposition 4.3(3): Exclusion of `PSL_3(4)` and All Almost-Simple Overgroups (CFSG-free)

Proves `not_hasPropertyR_PSL3_4_overgroup`: no almost-simple group `G` with socle
`S ≃* PSL(3, GaloisField 2 2)` satisfies Rukolaine's property `(R)`.

The proof constructs the `42`-vertex point-line incidence graph `PG(2, 4)` intrinsically
as the `G`-set `X := {E ≤ S | |E| = 16, E abelian, exp(E) ≤ 2}` with incidence
`E₁ ≠ E₂ ∧ E₁ ⊓ E₂ ≠ ⊥`. The `20`-dimensional `+2`-eigenspace `W = ker(M - 2 I)` of the
adjacency operator is `G`-invariant and gives an actual character `χ ∈ R(G)` with
`χ(1) = 20` and `χ(z) = 4` on `Z(UT_3(4)) \ {1}`, yielding `⟨χ|_{UT_3(4)}, ρ⟩ = 1` (odd)
against the degree-`4` irreducible `ρ` of `UT_3(4)`, whereas every element of
`ℤ·1 + I(UT_3(4)) + 2·R(UT_3(4))` has even inner product with `ρ`.
-/

@[expose] public section

noncomputable section

open scoped Classical MatrixGroups Matrix

namespace Rukolaine.Proofs

private lemma fin3_cases_34 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Helper: for any finite abelian group `U`, linear character `μ : LinearChar U`, and `β ∈ charRing U`,
`charInner β μ.toFunC` is an integer (trace of the idempotent `μ`-isotypic projector). -/
private lemma charInner_mem_int_abelian_34 {U : Type*} [Group U] [Finite U]
    (μ : LinearChar U) (β : U → ℂ) (hβ : β ∈ charRing U) :
    ∃ m : ℤ, charInner β μ.toFunC = (m : ℂ) := by
  have hact : ∀ φ, IsActualChar U φ → ∃ m : ℤ, charInner φ μ.toFunC = (m : ℂ) := by
    rintro φ ⟨d, ρ, rfl⟩
    letI : Fintype U := Fintype.ofFinite U
    let fP : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
      (Nat.card U : ℂ)⁻¹ • ∑ u : U, (μ u⁻¹ : ℂ) • ρ u
    have hfP_tr : LinearMap.trace ℂ (Fin d → ℂ) fP = charInner ρ.character μ.toFunC := by
      unfold fP charInner LinearChar.toFunC Representation.character
      rw [map_smul, map_sum, smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hfP_idem : fP.comp fP = fP := by
      dsimp only [fP]
      rw [LinearMap.smul_comp, LinearMap.comp_smul]
      have hsum_comp : (∑ u : U, (μ u⁻¹ : ℂ) • ρ u).comp (∑ v : U, (μ v⁻¹ : ℂ) • ρ v) =
          ∑ u : U, ((μ u⁻¹ : ℂ) • ρ u).comp (∑ v : U, (μ v⁻¹ : ℂ) • ρ v) := by
        apply LinearMap.ext; intro v; simp only [LinearMap.comp_apply, LinearMap.sum_apply]
      rw [hsum_comp]
      have hinner : ∀ u : U, ((μ u⁻¹ : ℂ) • ρ u).comp (∑ v : U, (μ v⁻¹ : ℂ) • ρ v) =
          ∑ w : U, (μ w⁻¹ : ℂ) • ρ w := fun u => by
        have hcomp_sum : ((μ u⁻¹ : ℂ) • ρ u).comp (∑ v : U, (μ v⁻¹ : ℂ) • ρ v) =
            ∑ v : U, ((μ u⁻¹ : ℂ) • ρ u).comp ((μ v⁻¹ : ℂ) • ρ v) := by
          apply LinearMap.ext; intro v
          simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, Finset.smul_sum]
        rw [hcomp_sum]
        have hrew : ∀ v : U, ((μ u⁻¹ : ℂ) • ρ u).comp ((μ v⁻¹ : ℂ) • ρ v) =
            (μ (u * v)⁻¹ : ℂ) • ρ (u * v) := fun v => by
          rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
            show (ρ u).comp (ρ v) = ρ (u * v) from (map_mul ρ u v).symm]
          congr 1; rw [mul_inv_rev, map_mul, Units.val_mul, mul_comm]
        simp_rw [hrew]; exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ (fun _ => rfl)
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
      have hne0 : (Nat.card U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      rw [Nat.card_eq_fintype_card]; congr 1; field_simp [hne0]
    have htr_nat : LinearMap.trace ℂ (Fin d → ℂ) fP = (Module.finrank ℂ (LinearMap.range fP) : ℂ) := by
      have hdisj : Disjoint (LinearMap.range fP) (LinearMap.ker fP) := by
        rw [Submodule.disjoint_def]; rintro _ ⟨v, rfl⟩ hker
        have h1 : fP (fP v) = fP v := LinearMap.congr_fun hfP_idem v
        rw [LinearMap.mem_ker.mp hker] at h1; exact h1.symm
      have hcodisj : LinearMap.range fP ⊔ LinearMap.ker fP = ⊤ := by
        rw [eq_top_iff]; intro v _
        have hmem : v = fP v + (v - fP v) := by abel
        rw [hmem]; refine Submodule.add_mem_sup ⟨v, rfl⟩ ?_
        have h1 : fP (fP v) = fP v := LinearMap.congr_fun hfP_idem v
        rw [LinearMap.mem_ker, map_sub, h1, sub_self]
      have hisCompl : IsCompl (LinearMap.range fP) (LinearMap.ker fP) := ⟨hdisj, codisjoint_iff.mpr hcodisj⟩
      let b1 := Module.Basis.ofVectorSpace ℂ (LinearMap.range fP)
      let b2 := Module.Basis.ofVectorSpace ℂ (LinearMap.ker fP)
      let b := (b1.prod b2).map (Submodule.prodEquivOfIsCompl _ _ hisCompl)
      rw [LinearMap.trace_eq_matrix_trace ℂ b fP, Matrix.trace]
      simp only [Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
      have hsum1 : ∑ i, b.repr (fP (b (Sum.inl i))) (Sum.inl i) =
          (Fintype.card (Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.range fP)) : ℂ) := by
        have hterm : ∀ i, b.repr (fP (b (Sum.inl i))) (Sum.inl i) = 1 := fun i => by
          have hfix : fP (b (Sum.inl i)) = b (Sum.inl i) := by
            have hmem : b (Sum.inl i) ∈ LinearMap.range fP := by
              have h1 : b (Sum.inl i) = (b1 i).1 := by
                dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]; exact add_zero _
              rw [h1]; exact (b1 i).2
            rcases hmem with ⟨v, hv⟩; rw [← hv]; exact LinearMap.congr_fun hfP_idem v
          rw [hfix, b.repr_self, Finsupp.single_eq_same]
        simp [hterm]
      have hsum2 : ∑ j, b.repr (fP (b (Sum.inr j))) (Sum.inr j) = 0 := by
        have hterm : ∀ j, b.repr (fP (b (Sum.inr j))) (Sum.inr j) = 0 := fun j => by
          have h0 : fP (b (Sum.inr j)) = 0 := by
            have hmem : b (Sum.inr j) ∈ LinearMap.ker fP := by
              have h1 : b (Sum.inr j) = (b2 j).1 := by
                dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]; exact zero_add _
              rw [h1]; exact (b2 j).2
            exact LinearMap.mem_ker.mp hmem
          rw [h0, map_zero, Finsupp.zero_apply]
        simp [hterm]
      rw [hsum1, hsum2, add_zero]; congr 1; rw [← Module.finrank_eq_card_basis b1]
    exact ⟨Module.finrank ℂ (LinearMap.range fP), by rw [← hfP_tr, htr_nat]; simp⟩
  refine AddSubgroup.closure_induction (p := fun f _ => ∃ m : ℤ, charInner f μ.toFunC = (m : ℂ)) ?_ ?_ ?_ ?_ hβ
  · exact hact
  · exact ⟨0, by unfold charInner; simp⟩
  · rintro f g _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
    refine ⟨m₁ + m₂, ?_⟩
    have hadd : charInner (f + g) μ.toFunC = charInner f μ.toFunC + charInner g μ.toFunC := by
      unfold charInner; simp [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
    rw [hadd, hm₁, hm₂]; push_cast; ring
  · rintro f _ ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    have hneg : charInner (-f) μ.toFunC = -charInner f μ.toFunC := by
      unfold charInner; simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
    rw [hneg, hm]; push_cast; ring

/-- Frobenius reciprocity for `charInner` with `indChar`:
`charInner f (indChar H ψ) = charInner (resChar H f) ψ` whenever `f` is a class function on `G`. -/
private lemma charInner_indChar_right_34 {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (f : G → ℂ) (hf_class : ∀ g x : G, f (g * x * g⁻¹) = f x) (ψ : H → ℂ) :
    charInner f (indChar H ψ) = charInner (resChar H f) ψ := by
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype H := Fintype.ofFinite H
  unfold charInner indChar resChar
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ g : G,
      ∑ x : G, (Nat.card G : ℂ)⁻¹ * (f x * ((Nat.card H : ℂ)⁻¹ * if h : g⁻¹ * x⁻¹ * g ∈ H then ψ ⟨g⁻¹ * x⁻¹ * g, h⟩ else 0)) =
      (Nat.card G : ℂ)⁻¹ * ((Nat.card H : ℂ)⁻¹ * ∑ y : H, f y.1 * ψ y⁻¹) := fun g => by
    -- Reindex x ↦ g * x⁻¹ * g⁻¹? Better: x ↦ g * w * g⁻¹ so g⁻¹ * x⁻¹ * g = w⁻¹!
    let σ : G ≃ G :=
      { toFun := fun w => g * w * g⁻¹, invFun := fun x => g⁻¹ * x * g,
        left_inv := fun w => by group, right_inv := fun x => by group }
    rw [← Fintype.sum_equiv σ _ _ (fun _ => rfl)]
    have hrew : ∀ w : G,
        (Nat.card G : ℂ)⁻¹ * (f (g * w * g⁻¹) * ((Nat.card H : ℂ)⁻¹ * if h : g⁻¹ * (g * w * g⁻¹)⁻¹ * g ∈ H then ψ ⟨g⁻¹ * (g * w * g⁻¹)⁻¹ * g, h⟩ else 0)) =
        (Nat.card G : ℂ)⁻¹ * ((Nat.card H : ℂ)⁻¹ * if h : w ∈ H then f w * ψ ⟨w, h⟩⁻¹ else 0) := fun w => by
      have heq : g⁻¹ * (g * w * g⁻¹)⁻¹ * g = w⁻¹ := by group
      rw [hf_class g w, heq]
      by_cases hw : w ∈ H
      · have hwi : w⁻¹ ∈ H := H.inv_mem hw
        rw [dif_pos hwi, dif_pos hw]
        have hsub : (⟨w⁻¹, hwi⟩ : H) = (⟨w, hw⟩ : H)⁻¹ := rfl
        rw [hsub]; ring
      · have hwi : w⁻¹ ∉ H := fun h => hw (by simpa using H.inv_mem h)
        rw [dif_neg hwi, dif_neg hw]; ring
    trans ∑ w : G, (Nat.card G : ℂ)⁻¹ * ((Nat.card H : ℂ)⁻¹ * if h : w ∈ H then f w * ψ ⟨w, h⟩⁻¹ else 0)
    · exact Finset.sum_congr rfl fun w _ => hrew w
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ H)))
      (fun w _ hw => dif_neg (by simpa using hw))]
    refine Finset.sum_bij (fun w hw => (⟨w, (Finset.mem_filter.mp hw).2⟩ : H))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congr_arg Subtype.val h)
      (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
      (fun w hw => dif_pos (Finset.mem_filter.mp hw).2)
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hGne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← Nat.card_eq_fintype_card, ← mul_assoc, mul_inv_cancel₀ hGne, one_mul, Finset.mul_sum]

set_option maxHeartbeats 2400000 in
/-- Every almost-simple group `G` with socle `S ≃* PSL(3, GaloisField 2 2)` fails Rukolaine's
property `(R)`. -/
theorem not_hasPropertyR_PSL3_4_overgroup
    (G : Type) [Group G] [Finite G] (S : Subgroup G)
    (hAS : IsAlmostSimpleWithSocle G S)
    (hIso : Nonempty (S ≃* PSL(3, GaloisField 2 2))) :
    ¬ HasPropertyR G := by
  intro hR
  let K := GaloisField 2 2
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fintype K := Fintype.ofFinite K
  have hK_card : Nat.card K = 4 := GaloisField.card 2 2 (by decide)
  have hK_fcard : Fintype.card K = 4 := by rw [← Nat.card_eq_fintype_card, hK_card]
  have hchar2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hK_cube : ∀ c : K, c ≠ 0 → c ^ 3 = 1 := fun c hc => by
    have hu : (Units.mk0 c hc) ^ 3 = 1 := by
      rw [show (3 : ℕ) = Fintype.card Kˣ by rw [Fintype.card_units, hK_fcard]]; exact pow_card_eq_one
    exact congr_arg Units.val hu
  obtain ⟨eS⟩ := hIso
  -- Step 1: Center of SL(3, K) has order 3, so |PSL(3, K)| = 20160 = 2^6 * 3^2 * 5 * 7!
  have hZ_SL : ∀ A : SL(3, K), A ∈ Subgroup.center (SL(3, K)) ↔ ∃ c : Kˣ, A.1 = Matrix.scalar (Fin 3) (c : K) := fun A => by
    constructor
    · intro hA
      have hM := Subgroup.mem_center_iff.mp hA
      let E01 : SL(3, K) := ⟨Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
      let E12 : SL(3, K) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
      let E20 : SL(3, K) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
      have h1 : E01.1 * A.1 = A.1 * E01.1 := congr_arg Subtype.val (hM E01)
      have h2 : E12.1 * A.1 = A.1 * E12.1 := congr_arg Subtype.val (hM E12)
      have h3 : E20.1 * A.1 = A.1 * E20.1 := congr_arg Subtype.val (hM E20)
      have h10 : A.1 1 0 = 0 := by have := congr_fun (congr_fun h1 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
      have h20 : A.1 2 0 = 0 := by have := congr_fun (congr_fun h1 2) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
      have h21 : A.1 2 1 = 0 := by have := congr_fun (congr_fun h2 2) 2; simp [E12, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
      have h02 : A.1 0 2 = 0 := by have := congr_fun (congr_fun h3 0) 0; simp [E20, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
      have h12 : A.1 1 2 = 0 := by have := congr_fun (congr_fun h3 1) 0; simp [E20, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
      have h01 : A.1 0 1 = 0 := by have := congr_fun (congr_fun h2 0) 2; simp [E12, Matrix.mul_apply, Fin.sum_univ_three, h02] at this; exact this.symm
      have h0011 : A.1 0 0 = A.1 1 1 := by have := congr_fun (congr_fun h1 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_three, h01] at this; exact this.symm
      have h1122 : A.1 1 1 = A.1 2 2 := by have := congr_fun (congr_fun h2 1) 2; simp [E12, Matrix.mul_apply, Fin.sum_univ_three, h12] at this; exact this.symm
      have ha_ne0 : A.1 0 0 ≠ 0 := fun h0 => by
        have hd := A.2; rw [Matrix.det_fin_three, h0, h01, h02] at hd; simp at hd
      refine ⟨Units.mk0 (A.1 0 0) ha_ne0, ?_⟩
      ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;>
        simp [Matrix.scalar_apply, h01, h02, h10, h12, h20, h21, h0011, h1122]
    · rintro ⟨c, hc⟩; rw [Subgroup.mem_center_iff]; intro B
      apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hc]
      ext i j; simp [Matrix.scalar_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
  have hZ_card : Nat.card (Subgroup.center (SL(3, K))) = 3 := by
    let φ : Kˣ →* Subgroup.center (SL(3, K)) :=
      { toFun := fun c => ⟨⟨Matrix.scalar (Fin 3) (c : K), by
          rw [Matrix.det_fin_three]; simp only [Matrix.scalar_apply, Matrix.diagonal_apply, ↓reduceIte,
            zero_ne_one, one_ne_zero, show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
            show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide, mul_zero, zero_mul, sub_zero, add_zero]
          rw [show (c : K) * (c : K) * (c : K) = (c : K) ^ 3 by ring]
          exact hK_cube c.1 c.ne_zero⟩, (hZ_SL _).mpr ⟨c, rfl⟩⟩
        map_one' := Subtype.ext (Subtype.ext (by simp))
        map_mul' := fun a b => Subtype.ext (Subtype.ext (by
          change Matrix.scalar (Fin 3) ((a * b : Kˣ) : K) = Matrix.scalar (Fin 3) (a : K) * Matrix.scalar (Fin 3) (b : K)
          rw [Units.val_mul, map_mul])) }
    have hφ_bij : Function.Bijective φ :=
      ⟨fun a b h => Units.ext (by
        have := congr_fun (congr_fun (congr_arg (fun z : Subgroup.center (SL(3, K)) => z.1.1) h) 0) 0
        simpa [φ, Matrix.scalar_apply] using this),
       fun ⟨A, hA⟩ => by obtain ⟨c, hc⟩ := (hZ_SL A).mp hA; exact ⟨c, Subtype.ext (Subtype.ext hc.symm)⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective φ hφ_bij), Nat.card_eq_fintype_card, Fintype.card_units, hK_fcard]
  have hPSL_card : Nat.card (PSL(3, K)) = 20160 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL(3, K)))
    rw [card_SL3_field K, hK_card, hZ_card] at h1
    change 4 ^ 3 * (4 - 1) ^ 2 * (4 + 1) * (4 ^ 2 + 4 + 1) = Nat.card (PSL(3, K)) * 3 at h1
    omega
  -- Step 2: Explicit Sylow-2 P_UT = UT_3(4) ≤ PSL(3, K) (order 64) and its exact 2 elem-ab subgroups of order 16!
  let utMat (a b c : K) : SL(3, K) :=
    ⟨Matrix.of ![![1, a, c], ![0, 1, b], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
  let utPSL (a b c : K) : PSL(3, K) := QuotientGroup.mk (utMat a b c)
  have hutMat_mul : ∀ a b c a' b' c' : K, utMat a b c * utMat a' b' c' = utMat (a + a') (b + b') (c + c' + a * b') := fun a b c a' b' c' => by
    apply Subtype.ext
    change (utMat a b c).1 * (utMat a' b' c').1 = (utMat (a + a') (b + b') (c + c' + a * b')).1
    ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;>
      simp [utMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hutMat_sq : ∀ a b c : K, utMat a b c ^ 2 = utMat 0 0 (a * b) := fun a b c => by
    rw [sq, hutMat_mul]
    congr 1
    · linear_combination a * hchar2
    · linear_combination b * hchar2
    · linear_combination c * hchar2
  have hutPSL_inj : ∀ a b c a' b' c' : K, utPSL a b c = utPSL a' b' c' → a = a' ∧ b = b' ∧ c = c' := by
    intro a b c a' b' c' h
    have hdiff := (hZ_SL ((utMat a b c)⁻¹ * utMat a' b' c')).mp (QuotientGroup.eq.mp h)
    rcases hdiff with ⟨lam, hlam⟩
    have hmul' : (utMat a' b' c').1 = (utMat a b c).1 * Matrix.scalar (Fin 3) (lam : K) := by
      rw [← hlam]; have := congr_arg Subtype.val (mul_inv_cancel_left (utMat a b c) (utMat a' b' c')); exact this.symm
    have h00 := congr_fun (congr_fun hmul' 0) 0
    have h01 := congr_fun (congr_fun hmul' 0) 1
    have h12 := congr_fun (congr_fun hmul' 1) 2
    have h02 := congr_fun (congr_fun hmul' 0) 2
    simp [utMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.scalar_apply] at h00 h01 h12 h02
    have hlam1 : (lam : K) = 1 := h00.symm
    rw [hlam1, mul_one] at h01 h12 h02
    exact ⟨h01.symm, h12.symm, h02.symm⟩
  let UT : Subgroup (PSL(3, K)) :=
    { carrier := {x | ∃ a b c : K, x = utPSL a b c}
      one_mem' := ⟨0, 0, 0, by
        have h1 : utMat 0 0 0 = 1 := Subtype.ext (by ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp [utMat])
        change (1 : PSL(3, K)) = QuotientGroup.mk (utMat 0 0 0); rw [h1, QuotientGroup.mk_one]⟩
      mul_mem' := by rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩; exact ⟨a + a', b + b', c + c' + a * b', by change QuotientGroup.mk (utMat a b c * utMat a' b' c') = _; rw [hutMat_mul]⟩
      inv_mem' := by
        rintro _ ⟨a, b, c, rfl⟩
        refine ⟨a, b, c + a * b, ?_⟩
        symm; apply eq_inv_of_mul_eq_one_left
        change QuotientGroup.mk (utMat a b (c + a * b) * utMat a b c) = 1
        rw [hutMat_mul]
        have h1 : utMat (a + a) (b + b) (c + a * b + c + a * b) = 1 := Subtype.ext (by
          ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;>
            simp [utMat] <;>
            first | linear_combination a * hchar2 | linear_combination b * hchar2 | linear_combination (c + a * b) * hchar2)
        rw [h1, QuotientGroup.mk_one] }
  let eUT : K × K × K ≃ UT :=
    { toFun := fun q => ⟨utPSL q.1 q.2.1 q.2.2, ⟨q.1, q.2.1, q.2.2, rfl⟩⟩
      invFun := fun u => (u.2.choose, u.2.choose_spec.choose, u.2.choose_spec.choose_spec.choose)
      left_inv := fun ⟨a, b, c⟩ => by
        have h := (hutPSL_inj _ _ _ a b c ((⟨a, b, c, rfl⟩ : ∃ x y z, utPSL a b c = utPSL x y z).choose_spec.choose_spec.choose_spec).symm)
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
      right_inv := fun u => Subtype.ext u.2.choose_spec.choose_spec.choose_spec.symm }
  have hUT_card : Nat.card UT = 64 := by
    rw [← Nat.card_congr eUT, Nat.card_prod, Nat.card_prod, hK_card]
  have hUT_ppart : Nat.card UT = pPart 2 (Nat.card (PSL(3, K))) := by
    rw [hUT_card, hPSL_card]; unfold pPart
    rw [show (20160 : ℕ) = 2 ^ 6 * 315 by decide, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 315), add_zero]
    rfl
  let P_UT : Sylow 2 (PSL(3, K)) := sylowOfCardEqPPart UT (IsPGroup.of_card (n := 6) (by rw [hUT_card]; rfl)) hUT_ppart
  -- Two elementary abelian subgroups of order 16 in UT: E_pt (b = 0) and E_ln (a = 0)!
  let E_pt : Subgroup (PSL(3, K)) :=
    { carrier := {x | ∃ a c : K, x = utPSL a 0 c}
      one_mem' := ⟨0, 0, by
        have h1 : utMat 0 0 0 = 1 := Subtype.ext (by ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp [utMat])
        change (1 : PSL(3, K)) = QuotientGroup.mk (utMat 0 0 0); rw [h1, QuotientGroup.mk_one]⟩
      mul_mem' := by rintro _ _ ⟨a, c, rfl⟩ ⟨a', c', rfl⟩; exact ⟨a + a', c + c', by change QuotientGroup.mk (utMat a 0 c * utMat a' 0 c') = QuotientGroup.mk (utMat (a + a') 0 (c + c')); rw [hutMat_mul, add_zero, mul_zero, add_zero]⟩
      inv_mem' := by
        rintro _ ⟨a, c, rfl⟩; refine ⟨a, c, ?_⟩
        symm; apply eq_inv_of_mul_eq_one_left
        change QuotientGroup.mk (utMat a 0 c * utMat a 0 c) = 1
        rw [← sq, hutMat_sq, mul_zero]
        have h1 : utMat 0 0 0 = 1 := Subtype.ext (by ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp [utMat])
        rw [h1, QuotientGroup.mk_one] }
  let E_ln : Subgroup (PSL(3, K)) :=
    { carrier := {x | ∃ b c : K, x = utPSL 0 b c}
      one_mem' := ⟨0, 0, by
        have h1 : utMat 0 0 0 = 1 := Subtype.ext (by ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp [utMat])
        change (1 : PSL(3, K)) = QuotientGroup.mk (utMat 0 0 0); rw [h1, QuotientGroup.mk_one]⟩
      mul_mem' := by rintro _ _ ⟨b, c, rfl⟩ ⟨b', c', rfl⟩; exact ⟨b + b', c + c', by change QuotientGroup.mk (utMat 0 b c * utMat 0 b' c') = QuotientGroup.mk (utMat 0 (b + b') (c + c')); rw [hutMat_mul, add_zero, zero_mul, add_zero]⟩
      inv_mem' := by
        rintro _ ⟨b, c, rfl⟩; refine ⟨b, c, ?_⟩
        symm; apply eq_inv_of_mul_eq_one_left
        change QuotientGroup.mk (utMat 0 b c * utMat 0 b c) = 1
        rw [← sq, hutMat_sq, zero_mul]
        have h1 : utMat 0 0 0 = 1 := Subtype.ext (by ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp [utMat])
        rw [h1, QuotientGroup.mk_one] }
  have hEpt_card : Nat.card E_pt = 16 := by
    let e : K × K ≃ E_pt :=
      { toFun := fun q => ⟨utPSL q.1 0 q.2, ⟨q.1, q.2, rfl⟩⟩
        invFun := fun u => (u.2.choose, u.2.choose_spec.choose)
        left_inv := fun ⟨a, c⟩ => by
          have h := hutPSL_inj _ 0 _ a 0 c ((⟨a, c, rfl⟩ : ∃ x z, utPSL a 0 c = utPSL x 0 z).choose_spec.choose_spec).symm
          exact Prod.ext h.1 h.2.2
        right_inv := fun u => Subtype.ext u.2.choose_spec.choose_spec.symm }
    rw [← Nat.card_congr e, Nat.card_prod, hK_card]
  have hEln_card : Nat.card E_ln = 16 := by
    let e : K × K ≃ E_ln :=
      { toFun := fun q => ⟨utPSL 0 q.1 q.2, ⟨q.1, q.2, rfl⟩⟩
        invFun := fun u => (u.2.choose, u.2.choose_spec.choose)
        left_inv := fun ⟨b, c⟩ => by
          have h := hutPSL_inj 0 _ _ 0 b c ((⟨b, c, rfl⟩ : ∃ y z, utPSL 0 b c = utPSL 0 y z).choose_spec.choose_spec).symm
          exact Prod.ext h.2.1 h.2.2
        right_inv := fun u => Subtype.ext u.2.choose_spec.choose_spec.symm }
    rw [← Nat.card_congr e, Nat.card_prod, hK_card]
  have hEpt_ab : IsMulCommutative E_pt := ⟨⟨fun x y => Subtype.ext (by
    rcases x.2 with ⟨a, c, hx⟩; rcases y.2 with ⟨a', c', hy⟩
    change x.1 * y.1 = y.1 * x.1; rw [hx, hy]
    change QuotientGroup.mk (utMat a 0 c * utMat a' 0 c') = QuotientGroup.mk (utMat a' 0 c' * utMat a 0 c)
    rw [hutMat_mul, hutMat_mul]; simp [add_comm])⟩⟩
  have hEln_ab : IsMulCommutative E_ln := ⟨⟨fun x y => Subtype.ext (by
    rcases x.2 with ⟨b, c, hx⟩; rcases y.2 with ⟨b', c', hy⟩
    change x.1 * y.1 = y.1 * x.1; rw [hx, hy]
    change QuotientGroup.mk (utMat 0 b c * utMat 0 b' c') = QuotientGroup.mk (utMat 0 b' c' * utMat 0 b c)
    rw [hutMat_mul, hutMat_mul]; simp [add_comm])⟩⟩
  have hEpt_exp2 : ∀ x : E_pt, x ^ 2 = 1 := fun x => Subtype.ext (by
    rcases x.2 with ⟨a, c, hx⟩; change x.1 ^ 2 = 1; rw [hx]
    change QuotientGroup.mk (utMat a 0 c ^ 2) = 1; rw [hutMat_sq, mul_zero]
    have h1 : utMat 0 0 0 = 1 := Subtype.ext (by ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp [utMat])
    rw [h1, QuotientGroup.mk_one])
  have hEln_exp2 : ∀ x : E_ln, x ^ 2 = 1 := fun x => Subtype.ext (by
    rcases x.2 with ⟨b, c, hx⟩; change x.1 ^ 2 = 1; rw [hx]
    change QuotientGroup.mk (utMat 0 b c ^ 2) = 1; rw [hutMat_sq, zero_mul]
    have h1 : utMat 0 0 0 = 1 := Subtype.ext (by ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp [utMat])
    rw [h1, QuotientGroup.mk_one])
  -- Classification of ALL order-16 exponent-2 subgroups of UT: ONLY E_pt and E_ln!
  have hUT_elem16 : ∀ E : Subgroup (PSL(3, K)), E ≤ UT → Nat.card E = 16 → (∀ e : E, e ^ 2 = 1) →
      E = E_pt ∨ E = E_ln := by
    intro E hE_le hE_card hE_exp2
    have hprod0 : ∀ a b c : K, utPSL a b c ∈ E → a = 0 ∨ b = 0 := fun a b c hmem => by
      have hsq : utPSL a b c ^ 2 = 1 := congr_arg Subtype.val (hE_exp2 ⟨utPSL a b c, hmem⟩)
      have h1 : utPSL 0 0 (a * b) = utPSL 0 0 0 := by
        have h0 : utMat 0 0 0 = 1 := Subtype.ext (by ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp [utMat])
        calc utPSL 0 0 (a * b) = QuotientGroup.mk (utMat a b c ^ 2) := by rw [hutMat_sq]
          _ = utPSL a b c ^ 2 := rfl
          _ = 1 := hsq
          _ = utPSL 0 0 0 := by change 1 = QuotientGroup.mk (utMat 0 0 0); rw [h0, QuotientGroup.mk_one]
      exact mul_eq_zero.mp (hutPSL_inj 0 0 (a * b) 0 0 0 h1).2.2
    by_cases hexA : ∃ a c : K, a ≠ 0 ∧ utPSL a 0 c ∈ E
    · left
      have hle_pt : E ≤ E_pt := fun x hx => by
        rcases hE_le hx with ⟨a, b, c, rfl⟩
        rcases hprod0 a b c hx with rfl | rfl
        · by_cases hb : b = 0
          · subst hb; exact ⟨0, c, rfl⟩
          · exfalso; rcases hexA with ⟨a0, c0, ha0, hmem0⟩
            have hmul : utPSL a0 b (c0 + c + a0 * b) ∈ E := by
              have h1 : utPSL a0 0 c0 * utPSL 0 b c = utPSL a0 b (c0 + c + a0 * b) := by
                change QuotientGroup.mk (utMat a0 0 c0 * utMat 0 b c) = utPSL a0 b (c0 + c + a0 * b); rw [hutMat_mul]; simp [utPSL]
              rw [← h1]; exact E.mul_mem hmem0 hx
            rcases hprod0 a0 b (c0 + c + a0 * b) hmul with h | h
            · exact ha0 h
            · exact hb h
        · exact ⟨a, c, rfl⟩
      exact Subgroup.eq_of_le_of_card_ge hle_pt (by rw [hE_card, hEpt_card])
    · right; push Not at hexA
      have hle_ln : E ≤ E_ln := fun x hx => by
        rcases hE_le hx with ⟨a, b, c, rfl⟩
        rcases hprod0 a b c hx with rfl | rfl
        · exact ⟨b, c, rfl⟩
        · by_cases ha : a = 0
          · subst ha; exact ⟨0, c, rfl⟩
          · exact absurd hx (hexA a c ha)
      exact Subgroup.eq_of_le_of_card_ge hle_ln (by rw [hE_card, hEln_card])
  -- Step 3: Geometric correspondence between PSL(3, K)-conjugates of E_pt/E_ln and the 21 points / 21 lines of PG(2, 4)!
  -- Point P(v) := span{v} (v ∈ K^3 \ {0}) <-> subgroup E_pt(v) = {mk(I + v • wᵀ) | wᵀ v = 0}!
  -- Line L(φ) := ker φ (φ ∈ (K^3)* \ {0}) <-> subgroup E_ln(φ) = {mk(I + u • φᵀ) | φᵀ u = 0}!
  let transv (v w : Fin 3 → K) (horth : dotProduct w v = 0) : SL(3, K) :=
    ⟨1 + Matrix.vecMulVec v w, by
      -- det(I + v wᵀ) = 1 + wᵀ v = 1!
      rw [Matrix.det_fin_three]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply, ↓reduceIte,
        zero_ne_one, one_ne_zero, show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide, zero_add]
      have h0 : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using horth
      linear_combination h0⟩
  have htransv_mul_same_v : ∀ (v w₁ w₂ : Fin 3 → K) (h1 : dotProduct w₁ v = 0) (h2 : dotProduct w₂ v = 0),
      transv v w₁ h1 * transv v w₂ h2 = transv v (w₁ + w₂) (by rw [add_dotProduct, h1, h2, add_zero]) := fun v w₁ w₂ h1 h2 => by
    apply Subtype.ext
    change (1 + Matrix.vecMulVec v w₁) * (1 + Matrix.vecMulVec v w₂) = 1 + Matrix.vecMulVec v (w₁ + w₂)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    have hmul0 : Matrix.vecMulVec v w₁ * Matrix.vecMulVec v w₂ = 0 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
      have : (∑ k : Fin 3, v i * w₁ k * (v k * w₂ j)) = v i * w₂ j * (dotProduct w₁ v) := by
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, h1, mul_zero]
    rw [hmul0, add_zero, add_assoc]
    congr 1; ext i j; simp [Matrix.vecMulVec_apply, mul_add]
  have htransv_mul_same_w : ∀ (v₁ v₂ w : Fin 3 → K) (h1 : dotProduct w v₁ = 0) (h2 : dotProduct w v₂ = 0),
      transv v₁ w h1 * transv v₂ w h2 = transv (v₁ + v₂) w (by rw [dotProduct_add, h1, h2, add_zero]) := fun v₁ v₂ w h1 h2 => by
    apply Subtype.ext
    change (1 + Matrix.vecMulVec v₁ w) * (1 + Matrix.vecMulVec v₂ w) = 1 + Matrix.vecMulVec (v₁ + v₂) w
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    have hmul0 : Matrix.vecMulVec v₁ w * Matrix.vecMulVec v₂ w = 0 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
      have : (∑ k : Fin 3, v₁ i * w k * (v₂ k * w j)) = v₁ i * w j * (dotProduct w v₂) := by
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, h2, mul_zero]
    rw [hmul0, add_zero, add_assoc]
    congr 1; ext i j; simp [Matrix.vecMulVec_apply, add_mul]
  have htransv_conj : ∀ (g : SL(3, K)) (v w : Fin 3 → K) (horth : dotProduct w v = 0),
      g * transv v w horth * g⁻¹ =
      transv (g.1.mulVec v) ((((g⁻¹).1)ᵀ).mulVec w) (by
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          show (g⁻¹).1 * g.1 = 1 from congr_arg Subtype.val (inv_mul_cancel g), Matrix.vecMul_one]; exact horth) := fun g v w horth => by
    apply Subtype.ext
    change g.1 * (1 + Matrix.vecMulVec v w) * (g⁻¹).1 = 1 + Matrix.vecMulVec (g.1.mulVec v) ((((g⁻¹).1)ᵀ).mulVec w)
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
      show g.1 * (g⁻¹).1 = 1 from congr_arg Subtype.val (mul_inv_cancel g)]
    congr 1; ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_three]
    ring
  -- Check: E_pt = {mk (transv ![1, 0, 0] w _)} and E_ln = {mk (transv v ![0, 0, 1] _)}!
  have hEpt_eq_transv : ∀ x : PSL(3, K), x ∈ E_pt ↔ ∃ (w : Fin 3 → K) (h : dotProduct w ![1, 0, 0] = 0),
      x = QuotientGroup.mk (transv ![1, 0, 0] w h) := fun x => by
    constructor
    · rintro ⟨a, c, rfl⟩
      refine ⟨![0, a, c], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
      change QuotientGroup.mk (utMat a 0 c) = QuotientGroup.mk _
      congr 1; apply Subtype.ext; ext i j
      simp only [utMat, transv, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
      rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp
    · rintro ⟨w, hw, rfl⟩
      have hw0 : w 0 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hw
      refine ⟨w 1, w 2, ?_⟩
      change QuotientGroup.mk _ = QuotientGroup.mk (utMat (w 1) 0 (w 2))
      congr 1; apply Subtype.ext; ext i j
      simp only [utMat, transv, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
      rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp [hw0]
  have hEln_eq_transv : ∀ x : PSL(3, K), x ∈ E_ln ↔ ∃ (v : Fin 3 → K) (h : dotProduct ![0, 0, 1] v = 0),
      x = QuotientGroup.mk (transv v ![0, 0, 1] h) := fun x => by
    constructor
    · rintro ⟨b, c, rfl⟩
      refine ⟨![c, b, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
      change QuotientGroup.mk (utMat 0 b c) = QuotientGroup.mk _
      congr 1; apply Subtype.ext; ext i j
      simp only [utMat, transv, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
      rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp
    · rintro ⟨v, hv, rfl⟩
      have hv2 : v 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hv
      refine ⟨v 1, v 0, ?_⟩
      change QuotientGroup.mk _ = QuotientGroup.mk (utMat 0 (v 1) (v 0))
      congr 1; apply Subtype.ext; ext i j
      simp only [utMat, transv, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
      rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp [hv2]
  -- Define geometric point-group ptSub v and line-group lnSub w for nonzero v, w : Fin 3 → K!
  let ptSub (v : Fin 3 → K) : Subgroup (PSL(3, K)) :=
    { carrier := {x | ∃ (w : Fin 3 → K) (h : dotProduct w v = 0), x = QuotientGroup.mk (transv v w h)}
      one_mem' := ⟨0, by simp, by rw [← QuotientGroup.mk_one]; congr 1; apply Subtype.ext; simp [transv]⟩
      mul_mem' := by
        rintro _ _ ⟨w₁, h1, rfl⟩ ⟨w₂, h2, rfl⟩
        exact ⟨w₁ + w₂, by rw [add_dotProduct, h1, h2, add_zero], by
          rw [← QuotientGroup.mk_mul, htransv_mul_same_v v w₁ w₂ h1 h2]⟩
      inv_mem' := by
        rintro _ ⟨w, h, rfl⟩; refine ⟨w, h, ?_⟩; symm; apply eq_inv_of_mul_eq_one_left
        rw [← QuotientGroup.mk_mul, htransv_mul_same_v v w w h h]
        have hw2 : w + w = 0 := by ext i; simp only [Pi.add_apply, Pi.zero_apply]; linear_combination w i * hchar2
        have h1 : transv v (w + w) (by rw [hw2, zero_dotProduct]) = 1 := Subtype.ext (by simp [transv, hw2])
        rw [h1, QuotientGroup.mk_one] }
  let lnSub (w : Fin 3 → K) : Subgroup (PSL(3, K)) :=
    { carrier := {x | ∃ (v : Fin 3 → K) (h : dotProduct w v = 0), x = QuotientGroup.mk (transv v w h)}
      one_mem' := ⟨0, by simp, by rw [← QuotientGroup.mk_one]; congr 1; apply Subtype.ext; simp [transv]⟩
      mul_mem' := by
        rintro _ _ ⟨v₁, h1, rfl⟩ ⟨v₂, h2, rfl⟩
        exact ⟨v₁ + v₂, by rw [dotProduct_add, h1, h2, add_zero], by
          rw [← QuotientGroup.mk_mul, htransv_mul_same_w v₁ v₂ w h1 h2]⟩
      inv_mem' := by
        rintro _ ⟨v, h, rfl⟩; refine ⟨v, h, ?_⟩; symm; apply eq_inv_of_mul_eq_one_left
        rw [← QuotientGroup.mk_mul, htransv_mul_same_w v v w h h]
        have hv2 : v + v = 0 := by ext i; simp only [Pi.add_apply, Pi.zero_apply]; linear_combination v i * hchar2
        have h1 : transv (v + v) w (by rw [hv2, dotProduct_zero]) = 1 := Subtype.ext (by simp [transv, hv2])
        rw [h1, QuotientGroup.mk_one] }
  -- Uniqueness of transvection representation: mk(transv v w) = mk(transv v' w') ≠ 1 iff ∃ c ≠ 0, v' = c•v ∧ w' = c⁻¹•w!
  have htransv_eq_iff : ∀ (v w v' w' : Fin 3 → K) (h : dotProduct w v = 0) (h' : dotProduct w' v' = 0),
      (QuotientGroup.mk (transv v w h) : PSL(3, K)) = QuotientGroup.mk (transv v' w' h') →
      Matrix.vecMulVec v w = Matrix.vecMulVec v' w' := by
    intro v w v' w' h h' heq
    obtain ⟨lam, hlam⟩ := (hZ_SL _).mp (QuotientGroup.eq.mp heq)
    have hmul : (transv v' w' h').1 = (transv v w h).1 * Matrix.scalar (Fin 3) (lam : K) := by
      have := congr_arg Subtype.val (mul_inv_cancel_left (transv v w h) (transv v' w' h'))
      rw [← hlam]; exact this.symm
    -- Trace of transv v w is 1 + 1 + 1 + w·v = 1 (in char 2!), while trace of lam • transv v w is lam!
    have htr_tr : ∀ (u z : Fin 3 → K) (hu : dotProduct z u = 0), (transv u z hu).1.trace = 1 := fun u z hu => by
      simp only [Matrix.trace, Matrix.diag, transv, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        Fin.sum_univ_three, ↓reduceIte]
      have h0 : z 0 * u 0 + z 1 * u 1 + z 2 * u 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hu
      linear_combination h0 + hchar2
    have htr := congr_arg Matrix.trace hmul
    have htr_rhs : ((transv v w h).1 * Matrix.scalar (Fin 3) (lam : K)).trace = (lam : K) := by
      have hsc : (transv v w h).1 * Matrix.scalar (Fin 3) (lam : K) = (lam : K) • (transv v w h).1 := by
        ext i j; simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]
      rw [hsc, Matrix.trace_smul, htr_tr v w h, smul_eq_mul, mul_one]
    rw [htr_tr v' w' h', htr_rhs] at htr
    have hlam1 : (lam : K) = 1 := htr.symm
    rw [hlam1, map_one, Matrix.mul_one] at hmul
    have : (1 : Matrix (Fin 3) (Fin 3) K) + Matrix.vecMulVec v' w' = 1 + Matrix.vecMulVec v w := hmul
    exact (add_left_cancel this).symm
  -- Key geometric properties of ptSub and lnSub!
  have hptSub_eq_iff : ∀ v₁ v₂ : Fin 3 → K, v₁ ≠ 0 → v₂ ≠ 0 →
      (ptSub v₁ = ptSub v₂ ↔ ∃ c : Kˣ, v₂ = (c : K) • v₁) := fun v₁ v₂ hv₁ hv₂ => by
    constructor
    · intro heq
      -- Pick w₁ ≠ 0 with w₁ · v₁ = 0 (exists since dim ker(· v₁) = 2)!
      have hex_w : ∃ w₁ : Fin 3 → K, w₁ ≠ 0 ∧ dotProduct w₁ v₁ = 0 := by
        by_cases h0 : v₁ 0 = 0
        · exact ⟨![1, 0, 0], fun h => one_ne_zero (congr_fun h 0), by simp [dotProduct, Fin.sum_univ_three, h0]⟩
        · exact ⟨![v₁ 1, v₁ 0, 0], fun h => h0 (congr_fun h 1), by simp [dotProduct, Fin.sum_univ_three]; linear_combination v₁ 0 * v₁ 1 * hchar2⟩
      obtain ⟨w₁, hw₁_ne, hw₁⟩ := hex_w
      have hmem : QuotientGroup.mk (transv v₁ w₁ hw₁) ∈ ptSub v₂ := heq ▸ ⟨w₁, hw₁, rfl⟩
      rcases hmem with ⟨w₂, hw₂, hteq⟩
      have hmat := htransv_eq_iff v₁ w₁ v₂ w₂ hw₁ hw₂ hteq
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, w₁ j ≠ 0 := by by_contra hall; push Not at hall; exact hw₁_ne (funext hall)
      have hj2 : w₂ j ≠ 0 := fun h0 => by
        have hcol : ∀ i, v₁ i * w₁ j = 0 := fun i => by have := congr_fun (congr_fun hmat i) j; simpa [Matrix.vecMulVec_apply, h0] using this
        exact hv₁ (funext fun i => (mul_eq_zero.mp (hcol i)).resolve_right hj)
      refine ⟨Units.mk0 (w₁ j / w₂ j) (div_ne_zero hj hj2), funext fun i => ?_⟩
      have hij := congr_fun (congr_fun hmat i) j; simp only [Matrix.vecMulVec_apply] at hij
      change v₂ i = (w₁ j / w₂ j) * v₁ i; rw [div_mul_eq_mul_div, eq_div_iff hj2]; linear_combination -hij
    · rintro ⟨c, rfl⟩; ext x; constructor <;> rintro ⟨w, hw, rfl⟩
      · refine ⟨(c⁻¹ : K) • w, by rw [smul_dotProduct, dotProduct_smul, hw, smul_zero, smul_zero], ?_⟩
        congr 1; apply Subtype.ext; ext i j
        simp [transv, Matrix.vecMulVec_apply, Units.val_inv_eq_inv_val]
      · refine ⟨(c : K) • w, by
          have : (c : K) * dotProduct w v₁ = 0 := by simpa [dotProduct_smul] using hw
          rw [smul_dotProduct, smul_eq_mul]; exact this, ?_⟩
        congr 1; apply Subtype.ext; ext i j
        simp [transv, Matrix.vecMulVec_apply]
  have hlnSub_eq_iff : ∀ w₁ w₂ : Fin 3 → K, w₁ ≠ 0 → w₂ ≠ 0 →
      (lnSub w₁ = lnSub w₂ ↔ ∃ c : Kˣ, w₂ = (c : K) • w₁) := fun w₁ w₂ hw₁ hw₂ => by
    constructor
    · intro heq
      have hex_v : ∃ v₁ : Fin 3 → K, v₁ ≠ 0 ∧ dotProduct w₁ v₁ = 0 := by
        by_cases h0 : w₁ 0 = 0
        · exact ⟨![1, 0, 0], fun h => one_ne_zero (congr_fun h 0), by simp [dotProduct, Fin.sum_univ_three, h0]⟩
        · exact ⟨![w₁ 1, w₁ 0, 0], fun h => h0 (congr_fun h 1), by simp [dotProduct, Fin.sum_univ_three]; linear_combination w₁ 0 * w₁ 1 * hchar2⟩
      obtain ⟨v₁, hv₁_ne, hv₁⟩ := hex_v
      have hmem : QuotientGroup.mk (transv v₁ w₁ hv₁) ∈ lnSub w₂ := heq ▸ ⟨v₁, hv₁, rfl⟩
      rcases hmem with ⟨v₂, hv₂, hteq⟩
      have hmat := htransv_eq_iff v₁ w₁ v₂ w₂ hv₁ hv₂ hteq
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, v₁ i ≠ 0 := by by_contra hall; push Not at hall; exact hv₁_ne (funext hall)
      have hi2 : v₂ i ≠ 0 := fun h0 => by
        have hrow : ∀ j, v₁ i * w₁ j = 0 := fun j => by have := congr_fun (congr_fun hmat i) j; simpa [Matrix.vecMulVec_apply, h0] using this
        exact hw₁ (funext fun j => (mul_eq_zero.mp (hrow j)).resolve_left hi)
      refine ⟨Units.mk0 (v₁ i / v₂ i) (div_ne_zero hi hi2), funext fun j => ?_⟩
      have hij := congr_fun (congr_fun hmat i) j; simp only [Matrix.vecMulVec_apply] at hij
      change w₂ j = (v₁ i / v₂ i) * w₁ j; rw [div_mul_eq_mul_div, eq_div_iff hi2]; linear_combination -hij
    · rintro ⟨c, rfl⟩; ext x; constructor <;> rintro ⟨v, hv, rfl⟩
      · refine ⟨(c⁻¹ : K) • v, by rw [smul_dotProduct, dotProduct_smul, hv, smul_zero, smul_zero], ?_⟩
        congr 1; apply Subtype.ext; ext i j
        simp [transv, Matrix.vecMulVec_apply, Units.val_inv_eq_inv_val]
      · refine ⟨(c : K) • v, by
          have : (c : K) * dotProduct w₁ v = 0 := by simpa [smul_dotProduct] using hv
          rw [dotProduct_smul, smul_eq_mul]; exact this, ?_⟩
        congr 1; apply Subtype.ext; ext i j
        simp [transv, Matrix.vecMulVec_apply]
  have hptSub_ne_lnSub : ∀ v w : Fin 3 → K, v ≠ 0 → w ≠ 0 → ptSub v ≠ lnSub w := fun v w hv hw heq => by
    have hex_li : ∃ u₁ u₂ : Fin 3 → K, dotProduct u₁ v = 0 ∧ dotProduct u₂ v = 0 ∧
        u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ ∀ c : K, u₂ ≠ c • u₁ := by
      have hne_coord : ∃ i : Fin 3, v i ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
      rcases hne_coord with ⟨i, hi⟩
      rcases fin3_cases_34 i with rfl | rfl | rfl
      · refine ⟨![v 1, v 0, 0], ![v 2, 0, v 0],
          by simp [dotProduct, Fin.sum_univ_three]; linear_combination v 0 * v 1 * hchar2,
          by simp [dotProduct, Fin.sum_univ_three]; linear_combination v 0 * v 2 * hchar2,
          fun h => hi (congr_fun h 1), fun h => hi (congr_fun h 2),
          fun c h => hi (by have := congr_fun h 2; simpa using this)⟩
      · refine ⟨![v 1, v 0, 0], ![0, v 2, v 1],
          by simp [dotProduct, Fin.sum_univ_three]; linear_combination v 0 * v 1 * hchar2,
          by simp [dotProduct, Fin.sum_univ_three]; linear_combination v 1 * v 2 * hchar2,
          fun h => hi (congr_fun h 0), fun h => hi (congr_fun h 2),
          fun c h => hi (by have := congr_fun h 2; simpa using this)⟩
      · refine ⟨![v 2, 0, v 0], ![0, v 2, v 1],
          by simp [dotProduct, Fin.sum_univ_three]; linear_combination v 0 * v 2 * hchar2,
          by simp [dotProduct, Fin.sum_univ_three]; linear_combination v 1 * v 2 * hchar2,
          fun h => hi (congr_fun h 0), fun h => hi (congr_fun h 1),
          fun c h => hi (by have := congr_fun h 1; simpa using this)⟩
    obtain ⟨u₁, u₂, hu1, hu2, hu1_ne, hu2_ne, hli⟩ := hex_li
    have hprop : ∀ (u : Fin 3 → K) (hu : dotProduct u v = 0), u ≠ 0 → ∃ c : K, c ≠ 0 ∧ u = c • w := fun u hu hune => by
      have hmem : QuotientGroup.mk (transv v u hu) ∈ lnSub w := heq ▸ ⟨u, hu, rfl⟩
      rcases hmem with ⟨v', hv', hteq⟩
      have hmat := htransv_eq_iff v u v' w hu hv' hteq
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, v i ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
      have hvi' : v' i ≠ 0 := fun h0 => by
        have hrow : ∀ j, v i * u j = 0 := fun j => by have := congr_fun (congr_fun hmat i) j; simpa [Matrix.vecMulVec_apply, h0] using this
        exact hune (funext fun j => (mul_eq_zero.mp (hrow j)).resolve_left hi)
      refine ⟨v' i / v i, div_ne_zero hvi' hi, funext fun j => ?_⟩
      have hij := congr_fun (congr_fun hmat i) j; simp only [Matrix.vecMulVec_apply] at hij
      change u j = (v' i / v i) * w j; rw [div_mul_eq_mul_div, eq_div_iff hi]; linear_combination hij
    obtain ⟨c₁, hc1, hu1_w⟩ := hprop u₁ hu1 hu1_ne
    obtain ⟨c₂, _, hu2_w⟩ := hprop u₂ hu2 hu2_ne
    exact hli (c₂ / c₁) (by rw [hu1_w, hu2_w, smul_smul, div_mul_cancel₀ _ hc1])
  have hpt_inter_pt : ∀ v₁ v₂ : Fin 3 → K, v₁ ≠ 0 → v₂ ≠ 0 → ptSub v₁ ≠ ptSub v₂ → ptSub v₁ ⊓ ptSub v₂ = ⊥ := by
    intro v₁ v₂ hv₁ hv₂ hne
    rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩
    rcases hx1 with ⟨w₁, hw1, rfl⟩; rcases hx2 with ⟨w₂, hw2, hteq⟩
    have hmat := htransv_eq_iff v₁ w₁ v₂ w₂ hw1 hw2 hteq
    by_cases hw1_0 : w₁ = 0
    · subst hw1_0; change QuotientGroup.mk (transv v₁ 0 hw1) = 1
      have : transv v₁ 0 hw1 = 1 := Subtype.ext (by simp [transv])
      rw [this, QuotientGroup.mk_one]
    · exfalso; apply hne; rw [hptSub_eq_iff v₁ v₂ hv₁ hv₂]
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, w₁ j ≠ 0 := by by_contra hall; push Not at hall; exact hw1_0 (funext hall)
      have hj2 : w₂ j ≠ 0 := fun h0 => by
        have hcol : ∀ i, v₁ i * w₁ j = 0 := fun i => by have := congr_fun (congr_fun hmat i) j; simpa [Matrix.vecMulVec_apply, h0] using this
        exact hv₁ (funext fun i => (mul_eq_zero.mp (hcol i)).resolve_right hj)
      refine ⟨Units.mk0 (w₁ j / w₂ j) (div_ne_zero hj hj2), funext fun i => ?_⟩
      have hij := congr_fun (congr_fun hmat i) j; simp only [Matrix.vecMulVec_apply] at hij
      change v₂ i = (w₁ j / w₂ j) * v₁ i; rw [div_mul_eq_mul_div, eq_div_iff hj2]; linear_combination -hij
  have hln_inter_ln : ∀ w₁ w₂ : Fin 3 → K, w₁ ≠ 0 → w₂ ≠ 0 → lnSub w₁ ≠ lnSub w₂ → lnSub w₁ ⊓ lnSub w₂ = ⊥ := by
    intro w₁ w₂ hw₁ hw₂ hne
    rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩
    rcases hx1 with ⟨v₁, hv1, rfl⟩; rcases hx2 with ⟨v₂, hv2, hteq⟩
    have hmat := htransv_eq_iff v₁ w₁ v₂ w₂ hv1 hv2 hteq
    by_cases hv1_0 : v₁ = 0
    · subst hv1_0; change QuotientGroup.mk (transv 0 w₁ hv1) = 1
      have : transv 0 w₁ hv1 = 1 := Subtype.ext (by simp [transv])
      rw [this, QuotientGroup.mk_one]
    · exfalso; apply hne; rw [hlnSub_eq_iff w₁ w₂ hw₁ hw₂]
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, v₁ i ≠ 0 := by by_contra hall; push Not at hall; exact hv1_0 (funext hall)
      have hi2 : v₂ i ≠ 0 := fun h0 => by
        have hrow : ∀ j, v₁ i * w₁ j = 0 := fun j => by have := congr_fun (congr_fun hmat i) j; simpa [Matrix.vecMulVec_apply, h0] using this
        exact hw₁ (funext fun j => (mul_eq_zero.mp (hrow j)).resolve_left hi)
      refine ⟨Units.mk0 (v₁ i / v₂ i) (div_ne_zero hi hi2), funext fun j => ?_⟩
      have hij := congr_fun (congr_fun hmat i) j; simp only [Matrix.vecMulVec_apply] at hij
      change w₂ j = (v₁ i / v₂ i) * w₁ j; rw [div_mul_eq_mul_div, eq_div_iff hi2]; linear_combination -hij
  have hpt_inter_ln_iff : ∀ v w : Fin 3 → K, v ≠ 0 → w ≠ 0 →
      (ptSub v ⊓ lnSub w ≠ ⊥ ↔ dotProduct w v = 0) := fun v w hv hw => by
    constructor
    · intro hne
      obtain ⟨x, hx1, hx2, hxne1⟩ : ∃ x, x ∈ ptSub v ∧ x ∈ lnSub w ∧ x ≠ 1 := by
        by_contra hall; push Not at hall; apply hne; rw [eq_bot_iff]; intro x ⟨h1, h2⟩; exact hall x h1 h2
      rcases hx1 with ⟨w', hw', rfl⟩; rcases hx2 with ⟨v', hv', hteq⟩
      have hmat := htransv_eq_iff v w' v' w hw' hv' hteq
      have hw'_ne0 : w' ≠ 0 := fun h0 => hxne1 (by
        subst h0; have : transv v 0 hw' = 1 := Subtype.ext (by simp [transv]); change QuotientGroup.mk (transv v 0 hw') = 1; rw [this, QuotientGroup.mk_one])
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, v i ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
      have hvi' : v' i ≠ 0 := fun h0 => by
        have hrow : ∀ j, v i * w' j = 0 := fun j => by have := congr_fun (congr_fun hmat i) j; simpa [Matrix.vecMulVec_apply, h0] using this
        exact hw'_ne0 (funext fun j => (mul_eq_zero.mp (hrow j)).resolve_left hi)
      have hw_prop : w = (v i / v' i) • w' := funext fun j => by
        have hij := congr_fun (congr_fun hmat i) j; simp only [Matrix.vecMulVec_apply] at hij
        change w j = (v i / v' i) * w' j; rw [div_mul_eq_mul_div, eq_div_iff hvi']; linear_combination -hij
      rw [hw_prop, smul_dotProduct, hw', smul_zero]
    · intro horth hbot
      have hmem : QuotientGroup.mk (transv v w horth) ∈ ptSub v ⊓ lnSub w :=
        ⟨⟨w, horth, rfl⟩, ⟨v, horth, rfl⟩⟩
      have h1 : (QuotientGroup.mk (transv v w horth) : PSL(3, K)) = 1 := Subgroup.mem_bot.mp (hbot ▸ hmem)
      have hmat := htransv_eq_iff v w 0 0 horth (by simp) (h1.trans (by
        have : transv 0 0 (by simp) = 1 := Subtype.ext (by simp [transv])
        change (1 : PSL(3, K)) = QuotientGroup.mk (transv 0 0 (by simp)); rw [this, QuotientGroup.mk_one]))
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, v i ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, w j ≠ 0 := by by_contra hall; push Not at hall; exact hw (funext hall)
      have hij := congr_fun (congr_fun hmat i) j; simp only [Matrix.vecMulVec_apply] at hij
      exact mul_ne_zero hi hj (by simpa using hij)
  have hEpt_eq_ptSub : E_pt = ptSub ![1, 0, 0] := Subgroup.ext hEpt_eq_transv
  have hEln_eq_lnSub : E_ln = lnSub ![0, 0, 1] := Subgroup.ext hEln_eq_transv
  have hptSub_conj : ∀ (g : SL(3, K)) (v : Fin 3 → K),
      (ptSub v).map (MulAut.conj (QuotientGroup.mk g)).toMonoidHom = ptSub (g.1.mulVec v) := fun g v => by
    ext x; simp only [Subgroup.mem_map]; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨(((g⁻¹).1)ᵀ).mulVec w, by
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          show (g⁻¹).1 * g.1 = 1 from congr_arg Subtype.val (inv_mul_cancel g), Matrix.vecMul_one]; exact hw, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, htransv_conj g v w hw]
    · rintro ⟨w', hw', rfl⟩
      have horth : dotProduct ((g.1)ᵀ.mulVec w') v = 0 := by
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]; exact hw'
      refine ⟨QuotientGroup.mk (transv v ((g.1)ᵀ.mulVec w') horth), ⟨(g.1)ᵀ.mulVec w', horth, rfl⟩, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, htransv_conj g v ((g.1)ᵀ.mulVec w') horth]; congr 1; apply Subtype.ext
      have h1 : (((g⁻¹).1)ᵀ).mulVec ((g.1)ᵀ.mulVec w') = w' := by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          show g.1 * (g⁻¹).1 = 1 from congr_arg Subtype.val (mul_inv_cancel g), Matrix.transpose_one, Matrix.one_mulVec]
      change 1 + Matrix.vecMulVec (g.1.mulVec v) ((((g⁻¹).1)ᵀ).mulVec ((g.1)ᵀ.mulVec w')) = 1 + Matrix.vecMulVec (g.1.mulVec v) w'
      rw [h1]
  have hlnSub_conj : ∀ (g : SL(3, K)) (w : Fin 3 → K),
      (lnSub w).map (MulAut.conj (QuotientGroup.mk g)).toMonoidHom = lnSub ((((g⁻¹).1)ᵀ).mulVec w) := fun g w => by
    ext x; simp only [Subgroup.mem_map]; constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨g.1.mulVec v, by
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          show (g⁻¹).1 * g.1 = 1 from congr_arg Subtype.val (inv_mul_cancel g), Matrix.vecMul_one]; exact hv, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, htransv_conj g v w hv]
    · rintro ⟨v', hv', rfl⟩
      have horth : dotProduct w ((g⁻¹).1.mulVec v') = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; exact hv'
      refine ⟨QuotientGroup.mk (transv ((g⁻¹).1.mulVec v') w horth), ⟨(g⁻¹).1.mulVec v', horth, rfl⟩, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, htransv_conj g ((g⁻¹).1.mulVec v') w horth]; congr 1; apply Subtype.ext
      have h1 : g.1.mulVec ((g⁻¹).1.mulVec v') = v' := by
        rw [Matrix.mulVec_mulVec, show g.1 * (g⁻¹).1 = 1 from congr_arg Subtype.val (mul_inv_cancel g), Matrix.one_mulVec]
      change 1 + Matrix.vecMulVec (g.1.mulVec ((g⁻¹).1.mulVec v')) ((((g⁻¹).1)ᵀ).mulVec w) = 1 + Matrix.vecMulVec v' ((((g⁻¹).1)ᵀ).mulVec w)
      rw [h1]
  let isElem16 (H : Subgroup (PSL(3, K))) : Prop :=
    Nat.card H = 16 ∧ IsMulCommutative H ∧ ∀ e : H, e ^ 2 = 1
  have hisElem16_iff : ∀ H : Subgroup (PSL(3, K)), isElem16 H ↔
      (∃ v : Fin 3 → K, v ≠ 0 ∧ H = ptSub v) ∨ (∃ w : Fin 3 → K, w ≠ 0 ∧ H = lnSub w) := fun H => by
    constructor
    · rintro ⟨hcard, _, hexp2⟩
      have hHp : IsPGroup 2 H := fun e => ⟨1, by simpa using hexp2 e⟩
      obtain ⟨P', hle⟩ := hHp.exists_le_sylow
      obtain ⟨q, hq⟩ := MulAction.exists_smul_eq (PSL(3, K)) P_UT P'
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      let H0 : Subgroup (PSL(3, K)) := H.map (MulAut.conj (QuotientGroup.mk g⁻¹)).toMonoidHom
      have hH0_le : H0 ≤ UT := by
        rintro _ ⟨y, hy, rfl⟩
        have hy' : y ∈ ((QuotientGroup.mk g • P_UT : Sylow 2 (PSL(3, K))) : Subgroup (PSL(3, K))) := hq ▸ hle hy
        rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hy'
        rcases hy' with ⟨z, hz, hzy⟩
        change QuotientGroup.mk g⁻¹ * y * (QuotientGroup.mk g⁻¹)⁻¹ ∈ UT
        rw [← hzy]; change QuotientGroup.mk g⁻¹ * (QuotientGroup.mk g * z * (QuotientGroup.mk g)⁻¹) * (QuotientGroup.mk g⁻¹)⁻¹ ∈ UT
        have hEq : QuotientGroup.mk g⁻¹ * (QuotientGroup.mk g * z * (QuotientGroup.mk g)⁻¹) * (QuotientGroup.mk g⁻¹)⁻¹ = z := by
          rw [QuotientGroup.mk_inv]; group
        rw [hEq]; exact hz
      have hH0_card : Nat.card H0 = 16 := by
        rw [← Nat.card_congr (H.equivMapOfInjective _ (MulAut.conj _).injective).toEquiv]; exact hcard
      have hH0_exp2 : ∀ e : H0, e ^ 2 = 1 := fun ⟨_, y, hy, rfl⟩ => Subtype.ext (by
        change ((MulAut.conj (QuotientGroup.mk g⁻¹)) y) ^ 2 = 1
        rw [← map_pow, show y ^ 2 = 1 from congr_arg Subtype.val (hexp2 ⟨y, hy⟩), map_one])
      have hH_eq : H = H0.map (MulAut.conj (QuotientGroup.mk g)).toMonoidHom := by
        ext y; simp only [H0, Subgroup.mem_map]
        constructor
        · intro hy; refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
          change QuotientGroup.mk g * (QuotientGroup.mk g⁻¹ * y * (QuotientGroup.mk g⁻¹)⁻¹) * (QuotientGroup.mk g)⁻¹ = y
          rw [QuotientGroup.mk_inv]; group
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          change QuotientGroup.mk g * (QuotientGroup.mk g⁻¹ * z * (QuotientGroup.mk g⁻¹)⁻¹) * (QuotientGroup.mk g)⁻¹ ∈ H
          have h1 : QuotientGroup.mk g * (QuotientGroup.mk g⁻¹ * z * (QuotientGroup.mk g⁻¹)⁻¹) * (QuotientGroup.mk g)⁻¹ = z := by
            rw [QuotientGroup.mk_inv]; group
          rw [h1]; exact hz
      rcases hUT_elem16 H0 hH0_le hH0_card hH0_exp2 with hH0_eq | hH0_eq
      · left; rw [hH_eq, hH0_eq, hEpt_eq_ptSub, hptSub_conj]
        refine ⟨g.1.mulVec ![1, 0, 0], fun h0 => ?_, rfl⟩
        have h1 := congr_arg ((g⁻¹).1.mulVec ·) h0
        rw [Matrix.mulVec_mulVec, show (g⁻¹).1 * g.1 = 1 from congr_arg Subtype.val (inv_mul_cancel g),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact one_ne_zero (congr_fun h1 0)
      · right; rw [hH_eq, hH0_eq, hEln_eq_lnSub, hlnSub_conj]
        refine ⟨(((g⁻¹).1)ᵀ).mulVec ![0, 0, 1], fun h0 => ?_, rfl⟩
        have h1 := congr_arg ((g.1)ᵀ.mulVec ·) h0
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          show (g⁻¹).1 * g.1 = 1 from congr_arg Subtype.val (inv_mul_cancel g),
          Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact one_ne_zero (congr_fun h1 2)
    · rintro (⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩)
      · obtain ⟨g, hg⟩ := sl3_transitive_on_nonzero v hv
        let P02 : SL(3, K) := ⟨Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]], by
          rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, sub_zero, add_zero, zero_sub, mul_one, one_mul]
          linear_combination -hchar2⟩
        have hgP : (g * P02).1.mulVec ![1, 0, 0] = v := by
          rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
          have h1 : P02.1.mulVec ![1, 0, 0] = ![0, 0, 1] := by ext i; rcases fin3_cases_34 i with rfl | rfl | rfl <;> simp [P02, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [h1, hg]
        have heq : ptSub v = E_pt.map (MulAut.conj (QuotientGroup.mk (g * P02))).toMonoidHom := by
          rw [hEpt_eq_ptSub, hptSub_conj, hgP]
        let eC : E_pt ≃* ptSub v :=
          (E_pt.equivMapOfInjective _ (MulAut.conj _).injective).trans (MulEquiv.subgroupCongr heq.symm)
        exact ⟨by rw [← Nat.card_congr eC.toEquiv, hEpt_card],
          ⟨⟨fun a b => eC.symm.injective (by rw [map_mul, map_mul, hEpt_ab.is_comm.comm])⟩⟩,
          fun a => eC.symm.injective (by rw [map_pow, map_one]; exact hEpt_exp2 _)⟩
      · obtain ⟨g, hg⟩ := sl3_transitive_on_nonzero w hw
        let g' : SL(3, K) := ⟨((g⁻¹).1)ᵀ, by rw [Matrix.det_transpose]; exact (g⁻¹).2⟩
        have hg' : (((g'⁻¹).1)ᵀ).mulVec ![0, 0, 1] = w := by
          have hinv : g'⁻¹.1 = (g.1)ᵀ := (congr_arg Subtype.val (eq_inv_of_mul_eq_one_left
            (a := ⟨(g.1)ᵀ, by rw [Matrix.det_transpose]; exact g.2⟩) (b := g') (Subtype.ext (by
            change (g.1)ᵀ * ((g⁻¹).1)ᵀ = 1; rw [← Matrix.transpose_mul,
              show (g⁻¹).1 * g.1 = 1 from congr_arg Subtype.val (inv_mul_cancel g), Matrix.transpose_one])))).symm
          rw [hinv, Matrix.transpose_transpose]; exact hg
        have heq : lnSub w = E_ln.map (MulAut.conj (QuotientGroup.mk g')).toMonoidHom := by
          rw [hEln_eq_lnSub, hlnSub_conj, hg']
        let eC : E_ln ≃* lnSub w :=
          (E_ln.equivMapOfInjective _ (MulAut.conj _).injective).trans (MulEquiv.subgroupCongr heq.symm)
        exact ⟨by rw [← Nat.card_congr eC.toEquiv, hEln_card],
          ⟨⟨fun a b => eC.symm.injective (by rw [map_mul, map_mul, hEln_ab.is_comm.comm])⟩⟩,
          fun a => eC.symm.injective (by rw [map_pow, map_one]; exact hEln_exp2 _)⟩
  let X := {E : Subgroup S // isElem16 (E.map eS.toMonoidHom)}
  haveI : Fintype X := Fintype.ofFinite X
  let conjS (g : G) : MulAut S :=
    { toFun := fun s => ⟨g * s.1 * g⁻¹, hAS.1.conj_mem s.1 s.2 g⟩
      invFun := fun s => ⟨g⁻¹ * s.1 * g, by simpa [mul_assoc] using hAS.1.conj_mem' s.1 s.2 g⟩
      left_inv := fun s => Subtype.ext (by group)
      right_inv := fun s => Subtype.ext (by group)
      map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
  have hconjS_one : conjS 1 = 1 := by ext s; simp [conjS]
  have hconjS_mul : ∀ g₁ g₂ : G, conjS (g₁ * g₂) = conjS g₁ * conjS g₂ := fun g₁ g₂ => by
    ext s; change (g₁ * g₂) * s.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * s.1 * g₂⁻¹) * g₁⁻¹; group
  let actX (g : G) (x : X) : X :=
    ⟨x.1.map (conjS g).toMonoidHom, by
      let φ : MulAut (PSL(3, K)) := eS.symm.trans ((conjS g).trans eS)
      have hmap : (x.1.map (conjS g).toMonoidHom).map eS.toMonoidHom = (x.1.map eS.toMonoidHom).map φ.toMonoidHom := by
        ext y; simp only [Subgroup.mem_map]; constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨eS s, ⟨s, hs, rfl⟩, by simp [φ]⟩
        · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨conjS g s, ⟨s, hs, rfl⟩, by simp [φ]⟩
      rw [hmap]
      let eC := (x.1.map eS.toMonoidHom).equivMapOfInjective φ.toMonoidHom φ.injective
      exact ⟨by rw [← Nat.card_congr eC.toEquiv]; exact x.2.1,
        ⟨⟨fun a b => eC.symm.injective (by rw [map_mul, map_mul, x.2.2.1.is_comm.comm])⟩⟩,
        fun a => eC.symm.injective (by rw [map_pow, map_one]; exact x.2.2.2 _)⟩⟩
  have hactX_one : ∀ x : X, actX 1 x = x := fun x => Subtype.ext (by
    ext s; simp only [actX, hconjS_one, Subgroup.mem_map]; constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hs; exact ⟨s, hs, rfl⟩)
  have hactX_mul : ∀ g₁ g₂ : G, ∀ x : X, actX (g₁ * g₂) x = actX g₁ (actX g₂ x) := fun g₁ g₂ x => Subtype.ext (by
    ext s; simp only [actX, hconjS_mul, Subgroup.mem_map]; constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨conjS g₂ a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩)
  let Inc (x y : X) : Prop := x ≠ y ∧ (x.1 ⊓ y.1 : Subgroup S) ≠ ⊥
  have hInc_symm : ∀ x y : X, Inc x y ↔ Inc y x := fun x y => by simp only [Inc, ne_comm, inf_comm]
  have hInc_act : ∀ (g : G) (x y : X), Inc (actX g x) (actX g y) ↔ Inc x y := fun g x y => by
    have hinj : Function.Injective (actX g) := fun a b h => by
      have := congr_arg (actX g⁻¹) h; rw [← hactX_mul, ← hactX_mul, inv_mul_cancel, hactX_one, hactX_one] at this; exact this
    have hinf : ((actX g x).1 ⊓ (actX g y).1 : Subgroup S) = (x.1 ⊓ y.1).map (conjS g).toMonoidHom := by
      ext s; simp only [actX, Subgroup.mem_inf, Subgroup.mem_map]; constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩; exact ⟨a, ⟨ha, (conjS g).injective hba ▸ hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
    simp only [Inc, hinj.ne_iff, hinf]
    constructor <;> intro ⟨hne, hbot⟩ <;> refine ⟨hne, fun h => hbot ?_⟩
    · rw [h, Subgroup.map_bot]
    · rw [eq_bot_iff]; intro a ha
      have : conjS g a ∈ (⊥ : Subgroup S) := h ▸ ⟨a, ha, rfl⟩
      exact (conjS g).injective ((Subgroup.mem_bot.mp this).trans (map_one _).symm)
  let isPt (x : X) : Prop := ∃ v : Fin 3 → K, v ≠ 0 ∧ x.1.map eS.toMonoidHom = ptSub v
  let isLn (x : X) : Prop := ∃ w : Fin 3 → K, w ≠ 0 ∧ x.1.map eS.toMonoidHom = lnSub w
  let Cpt : Finset X := Finset.univ.filter isPt
  let Cln : Finset X := Finset.univ.filter isLn
  have hX_disj : Disjoint Cpt Cln := Finset.disjoint_filter.mpr fun x _ ⟨v, hv, h1⟩ ⟨w, hw, h2⟩ =>
    hptSub_ne_lnSub v w hv hw (h1.symm.trans h2)
  have hX_union : Cpt ∪ Cln = Finset.univ := by
    ext x; simp only [Cpt, Cln, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (hisElem16_iff _).mp x.2
  have hPG_counts :
      Cpt.card = 21 ∧ Cln.card = 21 ∧
      (∀ p ∈ Cpt, (Cln.filter (fun l => Inc p l)).card = 5) ∧
      (∀ l ∈ Cln, (Cpt.filter (fun p => Inc p l)).card = 5) ∧
      (∀ p₁ ∈ Cpt, ∀ p₂ ∈ Cpt, p₁ ≠ p₂ → (Cln.filter (fun l => Inc p₁ l ∧ Inc p₂ l)).card = 1) ∧
      (∀ l₁ ∈ Cln, ∀ l₂ ∈ Cln, l₁ ≠ l₂ → (Cpt.filter (fun p => Inc p l₁ ∧ Inc p l₂)).card = 1) := by
    let NZ := {v : Fin 3 → K // v ≠ 0}
    have hNZ_card : Fintype.card NZ = 63 := by
      have h1 : Fintype.card NZ + 1 = Fintype.card (Fin 3 → K) := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have : 1 ≤ Fintype.card (Fin 3 → K) := Fintype.card_pos; omega
      simp [Fintype.card_fun, hK_fcard] at h1; omega
    let toPt (v : NZ) : X :=
      ⟨(ptSub v.1).comap eS.toMonoidHom, by
        have hmap : ((ptSub v.1).comap eS.toMonoidHom).map eS.toMonoidHom = ptSub v.1 := by
          ext y; simp only [Subgroup.mem_map, Subgroup.mem_comap]; constructor
          · rintro ⟨s, hs, rfl⟩; exact hs
          · intro hy; exact ⟨eS.symm y, by simpa using hy, eS.apply_symm_apply y⟩
        rw [hmap]; exact (hisElem16_iff _).mpr (Or.inl ⟨v.1, v.2, rfl⟩)⟩
    let toLn (w : NZ) : X :=
      ⟨(lnSub w.1).comap eS.toMonoidHom, by
        have hmap : ((lnSub w.1).comap eS.toMonoidHom).map eS.toMonoidHom = lnSub w.1 := by
          ext y; simp only [Subgroup.mem_map, Subgroup.mem_comap]; constructor
          · rintro ⟨s, hs, rfl⟩; exact hs
          · intro hy; exact ⟨eS.symm y, by simpa using hy, eS.apply_symm_apply y⟩
        rw [hmap]; exact (hisElem16_iff _).mpr (Or.inr ⟨w.1, w.2, rfl⟩)⟩
    have htoPt_map : ∀ v : NZ, (toPt v).1.map eS.toMonoidHom = ptSub v.1 := fun v => by
      ext y; simp only [toPt, Subgroup.mem_map, Subgroup.mem_comap]; constructor
      · rintro ⟨s, hs, rfl⟩; exact hs
      · intro hy; exact ⟨eS.symm y, by simpa using hy, eS.apply_symm_apply y⟩
    have htoLn_map : ∀ w : NZ, (toLn w).1.map eS.toMonoidHom = lnSub w.1 := fun w => by
      ext y; simp only [toLn, Subgroup.mem_map, Subgroup.mem_comap]; constructor
      · rintro ⟨s, hs, rfl⟩; exact hs
      · intro hy; exact ⟨eS.symm y, by simpa using hy, eS.apply_symm_apply y⟩
    have htoPt_eq : ∀ v₁ v₂ : NZ, toPt v₁ = toPt v₂ ↔ ∃ c : Kˣ, v₂.1 = (c : K) • v₁.1 := fun v₁ v₂ => by
      rw [← hptSub_eq_iff v₁.1 v₂.1 v₁.2 v₂.2, ← htoPt_map v₁, ← htoPt_map v₂]
      constructor
      · intro h; rw [h]
      · intro h; apply Subtype.ext; ext s
        have := congr_arg (fun H : Subgroup (PSL(3, K)) => eS s ∈ H) h
        simpa [Subgroup.mem_map] using this
    have htoLn_eq : ∀ w₁ w₂ : NZ, toLn w₁ = toLn w₂ ↔ ∃ c : Kˣ, w₂.1 = (c : K) • w₁.1 := fun w₁ w₂ => by
      rw [← hlnSub_eq_iff w₁.1 w₂.1 w₁.2 w₂.2, ← htoLn_map w₁, ← htoLn_map w₂]
      constructor
      · intro h; rw [h]
      · intro h; apply Subtype.ext; ext s
        have := congr_arg (fun H : Subgroup (PSL(3, K)) => eS s ∈ H) h
        simpa [Subgroup.mem_map] using this
    have htoPt_surj : ∀ p ∈ Cpt, ∃ v : NZ, toPt v = p := fun p hp => by
      rcases (Finset.mem_filter.mp hp).2 with ⟨v, hv, hmap⟩
      refine ⟨⟨v, hv⟩, Subtype.ext (by
        ext s; have := congr_arg (fun H : Subgroup (PSL(3, K)) => eS s ∈ H) ((htoPt_map ⟨v, hv⟩).trans hmap.symm)
        simpa [Subgroup.mem_map] using this)⟩
    have htoLn_surj : ∀ l ∈ Cln, ∃ w : NZ, toLn w = l := fun l hl => by
      rcases (Finset.mem_filter.mp hl).2 with ⟨w, hw, hmap⟩
      refine ⟨⟨w, hw⟩, Subtype.ext (by
        ext s; have := congr_arg (fun H : Subgroup (PSL(3, K)) => eS s ∈ H) ((htoLn_map ⟨w, hw⟩).trans hmap.symm)
        simpa [Subgroup.mem_map] using this)⟩
    have hInc_toPt_toLn : ∀ (v w : NZ), Inc (toPt v) (toLn w) ↔ dotProduct w.1 v.1 = 0 := fun v w => by
      rw [← hpt_inter_ln_iff v.1 w.1 v.2 w.2]
      have hne : toPt v ≠ toLn w := fun h => hptSub_ne_lnSub v.1 w.1 v.2 w.2 ((htoPt_map v).symm.trans (by rw [h, htoLn_map w]))
      have hinf : ((toPt v).1 ⊓ (toLn w).1).map eS.toMonoidHom = ptSub v.1 ⊓ lnSub w.1 := by
        ext y; simp only [Subgroup.mem_map, Subgroup.mem_inf, toPt, toLn, Subgroup.mem_comap]; constructor
        · rintro ⟨s, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨eS.symm y, ⟨by simpa using h1, by simpa using h2⟩, eS.apply_symm_apply y⟩
      simp only [Inc, hne, ne_eq, not_false_eq_true, true_and]
      constructor <;> intro h hbot <;> apply h
      · rw [eq_bot_iff]; intro s hs
        have : eS s ∈ (⊥ : Subgroup (PSL(3, K))) := by rw [← hbot, ← hinf]; exact ⟨s, hs, rfl⟩
        exact eS.injective ((Subgroup.mem_bot.mp this).trans (map_one eS).symm)
      · rw [← hinf, hbot, Subgroup.map_bot]
    have hfib3_pt : ∀ (T : Finset Cpt) (S_nz : Finset NZ),
        (∀ v : NZ, v ∈ S_nz ↔ ∃ p : Cpt, p ∈ T ∧ toPt v = p.1) →
        S_nz.card = 3 * T.card := fun T S_nz hiff => by
      let gPt : NZ → Cpt := fun v => ⟨toPt v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v.1, v.2, htoPt_map v⟩⟩⟩
      have hsum := Finset.sum_card_fiberwise_eq_card_filter (s := S_nz) (t := T) (g := gPt)
      have hfilt : S_nz.filter (fun v => gPt v ∈ T) = S_nz :=
        Finset.filter_true_of_mem fun v hv => by
          rcases (hiff v).mp hv with ⟨p, hpT, hpv⟩
          rwa [show gPt v = p from Subtype.ext hpv]
      rw [hfilt] at hsum; rw [← hsum]
      have h3 : ∀ p ∈ T, (S_nz.filter (fun v => gPt v = p)).card = 3 := fun p hpT => by
        obtain ⟨v0, hv0⟩ := htoPt_surj p.1 p.2
        have hbij : (S_nz.filter (fun v => gPt v = p)).card = Fintype.card Kˣ := by
          refine (Finset.card_bij (fun (c : Kˣ) _ => (⟨(c : K) • v0.1, fun h0 => v0.2 ((smul_eq_zero.mp h0).resolve_left c.ne_zero)⟩ : NZ))
            ?_ ?_ ?_).symm
          · intro c _
            let vc : NZ := ⟨(c : K) • v0.1, fun h0 => v0.2 ((smul_eq_zero.mp h0).resolve_left c.ne_zero)⟩
            have hpt_eq : toPt vc = p.1 := by rw [← hv0, eq_comm, htoPt_eq]; exact ⟨c, rfl⟩
            exact Finset.mem_filter.mpr ⟨(hiff vc).mpr ⟨p, hpT, hpt_eq⟩, Subtype.ext hpt_eq⟩
          · intro c₁ _ c₂ _ h; exact Units.ext (smul_left_injective K v0.2 (congr_arg Subtype.val h))
          · intro v hv
            have hpt_eq : toPt v = toPt v0 := (congr_arg Subtype.val (Finset.mem_filter.mp hv).2).trans hv0.symm
            obtain ⟨c, hc⟩ := (htoPt_eq v0 v).mp hpt_eq.symm
            exact ⟨c, Finset.mem_univ c, Subtype.ext hc.symm⟩
        rw [hbij, Fintype.card_units, hK_fcard]
      rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
    have hfib3_ln : ∀ (T : Finset Cln) (S_nz : Finset NZ),
        (∀ w : NZ, w ∈ S_nz ↔ ∃ l : Cln, l ∈ T ∧ toLn w = l.1) →
        S_nz.card = 3 * T.card := fun T S_nz hiff => by
      let gLn : NZ → Cln := fun w => ⟨toLn w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w.1, w.2, htoLn_map w⟩⟩⟩
      have hsum := Finset.sum_card_fiberwise_eq_card_filter (s := S_nz) (t := T) (g := gLn)
      have hfilt : S_nz.filter (fun w => gLn w ∈ T) = S_nz :=
        Finset.filter_true_of_mem fun w hw => by
          rcases (hiff w).mp hw with ⟨l, hlT, hlw⟩
          rwa [show gLn w = l from Subtype.ext hlw]
      rw [hfilt] at hsum; rw [← hsum]
      have h3 : ∀ l ∈ T, (S_nz.filter (fun w => gLn w = l)).card = 3 := fun l hlT => by
        obtain ⟨w0, hw0⟩ := htoLn_surj l.1 l.2
        have hbij : (S_nz.filter (fun w => gLn w = l)).card = Fintype.card Kˣ := by
          refine (Finset.card_bij (fun (c : Kˣ) _ => (⟨(c : K) • w0.1, fun h0 => w0.2 ((smul_eq_zero.mp h0).resolve_left c.ne_zero)⟩ : NZ))
            ?_ ?_ ?_).symm
          · intro c _
            let wc : NZ := ⟨(c : K) • w0.1, fun h0 => w0.2 ((smul_eq_zero.mp h0).resolve_left c.ne_zero)⟩
            have hln_eq : toLn wc = l.1 := by rw [← hw0, eq_comm, htoLn_eq]; exact ⟨c, rfl⟩
            exact Finset.mem_filter.mpr ⟨(hiff wc).mpr ⟨l, hlT, hln_eq⟩, Subtype.ext hln_eq⟩
          · intro c₁ _ c₂ _ h; exact Units.ext (smul_left_injective K w0.2 (congr_arg Subtype.val h))
          · intro w hw
            have hln_eq : toLn w = toLn w0 := (congr_arg Subtype.val (Finset.mem_filter.mp hw).2).trans hw0.symm
            obtain ⟨c, hc⟩ := (htoLn_eq w0 w).mp hln_eq.symm
            exact ⟨c, Finset.mem_univ c, Subtype.ext hc.symm⟩
        rw [hbij, Fintype.card_units, hK_fcard]
      rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
    have horth15 : ∀ v : NZ, (Finset.univ.filter (fun w : NZ => dotProduct w.1 v.1 = 0)).card = 15 := fun v => by
      let f : (Fin 3 → K) →ₗ[K] K := { toFun := fun w => dotProduct w v.1, map_add' := fun _ _ => add_dotProduct _ _ _, map_smul' := fun _ _ => smul_dotProduct _ _ _ }
      have hf_surj : Function.Surjective f := fun c => by
        obtain ⟨i, hi⟩ : ∃ i : Fin 3, v.1 i ≠ 0 := by by_contra hall; push Not at hall; exact v.2 (funext hall)
        refine ⟨Pi.single i (c / v.1 i), ?_⟩
        change dotProduct (Pi.single i (c / v.1 i)) v.1 = c
        simp [dotProduct, Pi.single_apply, div_mul_cancel₀ c hi]
      have hdim : Module.finrank K (LinearMap.ker f) = 2 := by
        have h1 := LinearMap.finrank_range_add_finrank_ker f
        rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1; omega
      have hker_card : Nat.card (LinearMap.ker f) = 16 := by
        let b := Module.finBasisOfFinrankEq K (LinearMap.ker f) hdim
        rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_eq_fintype_card]; simp [Fintype.card_fun, hK_fcard]
      have hbij : (Finset.univ.filter (fun w : NZ => dotProduct w.1 v.1 = 0)).card + 1 = Nat.card (LinearMap.ker f) := by
        have h1 : (Finset.univ.filter (fun w : NZ => dotProduct w.1 v.1 = 0)).card =
            (Finset.univ.filter (fun u : LinearMap.ker f => u ≠ 0)).card :=
          Finset.card_bij (fun w hw => (⟨w.1, (Finset.mem_filter.mp hw).2⟩ : LinearMap.ker f))
            (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => w.2 (congr_arg Subtype.val h0)⟩)
            (fun _ _ _ _ h => Subtype.ext (congr_arg (Subtype.val : LinearMap.ker f → Fin 3 → K) h))
            (fun u hu => ⟨⟨u.1, fun h0 => (Finset.mem_filter.mp hu).2 (Subtype.ext h0)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
        rw [h1, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card]
        have : 1 ≤ Nat.card (LinearMap.ker f) := Nat.card_pos; omega
      omega
    have horth3 : ∀ v₁ v₂ : NZ, (∀ c : Kˣ, v₂.1 ≠ (c : K) • v₁.1) →
        (Finset.univ.filter (fun w : NZ => dotProduct w.1 v₁.1 = 0 ∧ dotProduct w.1 v₂.1 = 0)).card = 3 := fun v₁ v₂ hni => by
      let f : (Fin 3 → K) →ₗ[K] (Fin 2 → K) :=
        { toFun := fun w => ![dotProduct w v₁.1, dotProduct w v₂.1]
          map_add' := fun a b => by ext i; fin_cases i <;> simp [add_dotProduct]
          map_smul' := fun c a => by ext i; fin_cases i <;> simp [smul_dotProduct] }
      have hf_surj : Function.Surjective f := by
        rw [← LinearMap.range_eq_top]; by_contra hne
        have hlt : Module.finrank K (LinearMap.range f) < 2 := by
          have hle := Submodule.finrank_le (LinearMap.range f); rw [Module.finrank_fin_fun] at hle
          exact lt_of_le_of_ne hle fun heq => hne (Submodule.eq_top_of_finrank_eq (by rwa [Module.finrank_fin_fun]))
        have hex_ann : ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ w : Fin 3 → K, a * dotProduct w v₁.1 + b * dotProduct w v₂.1 = 0 := by
          by_cases h0 : LinearMap.range f = ⊥
          · refine ⟨1, 0, Or.inl one_ne_zero, fun w => ?_⟩
            have hw : f w = 0 := (Submodule.mem_bot K).mp (h0 ▸ ⟨w, rfl⟩)
            have h1 := congr_fun hw 0; simp [f] at h1; simp [h1]
          · obtain ⟨u, hu_ne⟩ : ∃ u : LinearMap.range f, u ≠ 0 := by
              by_contra hall; push Not at hall; apply h0; rw [Submodule.eq_bot_iff]; intro y hy; exact congr_arg Subtype.val (hall ⟨y, hy⟩)
            have hdim1 : Module.finrank K (LinearMap.range f) = 1 := by
              have hpos : 0 < Module.finrank K (LinearMap.range f) := by
                by_contra hle; push Not at hle; exact h0 (Submodule.finrank_eq_zero.mp (by omega))
              omega
            have hsp : Submodule.span K {u} = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu_ne, hdim1])
            refine ⟨u.1 1, u.1 0, ?_, fun w => ?_⟩
            · by_contra hall; push Not at hall; apply hu_ne; apply Subtype.ext; ext i; fin_cases i; exact hall.2; exact hall.1
            · have hmem : (⟨f w, ⟨w, rfl⟩⟩ : LinearMap.range f) ∈ Submodule.span K {u} := by rw [hsp]; trivial
              rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
              have h0' : c * u.1 0 = dotProduct w v₁.1 := congr_fun (congr_arg Subtype.val hc) 0
              have h1' : c * u.1 1 = dotProduct w v₂.1 := congr_fun (congr_arg Subtype.val hc) 1
              rw [← h0', ← h1']; linear_combination c * u.1 0 * u.1 1 * hchar2
        obtain ⟨a, b, hab, hann⟩ := hex_ann
        have hcomb : a • v₁.1 + b • v₂.1 = 0 := funext fun i => by
          have := hann (Pi.single i 1); simpa [dotProduct, Pi.single_apply] using this
        rcases hab with ha | hb
        · have hb_ne : b ≠ 0 := fun hb0 => v₁.2 ((smul_eq_zero.mp (by simpa [hb0] using hcomb)).resolve_left ha)
          refine hni (Units.mk0 (a / b) (div_ne_zero ha hb_ne)) (funext fun i => ?_)
          have hi := congr_fun hcomb i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
          change v₂.1 i = (a / b) * v₁.1 i; rw [div_mul_eq_mul_div, eq_div_iff hb_ne]; linear_combination -hi + b * v₂.1 i * hchar2
        · have ha_ne : a ≠ 0 := fun ha0 => v₂.2 ((smul_eq_zero.mp (by simpa [ha0] using hcomb)).resolve_left hb)
          refine hni (Units.mk0 (a / b) (div_ne_zero ha_ne hb)) (funext fun i => ?_)
          have hi := congr_fun hcomb i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
          change v₂.1 i = (a / b) * v₁.1 i; rw [div_mul_eq_mul_div, eq_div_iff hb]; linear_combination -hi + b * v₂.1 i * hchar2
      have hdim : Module.finrank K (LinearMap.ker f) = 1 := by
        have h1 := LinearMap.finrank_range_add_finrank_ker f
        rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1; omega
      have hker_card : Nat.card (LinearMap.ker f) = 4 := by
        let b := Module.finBasisOfFinrankEq K (LinearMap.ker f) hdim
        rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_eq_fintype_card]; simp [Fintype.card_fun, hK_fcard]
      have hbij : (Finset.univ.filter (fun w : NZ => dotProduct w.1 v₁.1 = 0 ∧ dotProduct w.1 v₂.1 = 0)).card + 1 = Nat.card (LinearMap.ker f) := by
        have h1 : (Finset.univ.filter (fun w : NZ => dotProduct w.1 v₁.1 = 0 ∧ dotProduct w.1 v₂.1 = 0)).card =
            (Finset.univ.filter (fun u : LinearMap.ker f => u ≠ 0)).card :=
          Finset.card_bij (fun w hw => (⟨w.1, by
              have h := (Finset.mem_filter.mp hw).2; rw [LinearMap.mem_ker]; ext i; fin_cases i; exact h.1; exact h.2⟩ : LinearMap.ker f))
            (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => w.2 (congr_arg Subtype.val h0)⟩)
            (fun _ _ _ _ h => Subtype.ext (congr_arg (Subtype.val : LinearMap.ker f → Fin 3 → K) h))
            (fun u hu => ⟨⟨u.1, fun h0 => (Finset.mem_filter.mp hu).2 (Subtype.ext h0)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by have h := LinearMap.mem_ker.mp u.2; exact ⟨congr_fun h 0, congr_fun h 1⟩⟩, rfl⟩)
        rw [h1, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card]
        have : 1 ≤ Nat.card (LinearMap.ker f) := Nat.card_pos; omega
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hfib3_pt Finset.univ Finset.univ (fun v => by
        simp only [Finset.mem_univ, true_and, true_iff]
        exact ⟨⟨toPt v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v.1, v.2, htoPt_map v⟩⟩⟩, rfl⟩)
      rw [Finset.card_univ, Finset.card_univ, Fintype.card_coe, hNZ_card] at h; omega
    · have h := hfib3_ln Finset.univ Finset.univ (fun w => by
        simp only [Finset.mem_univ, true_and, true_iff]
        exact ⟨⟨toLn w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w.1, w.2, htoLn_map w⟩⟩⟩, rfl⟩)
      rw [Finset.card_univ, Finset.card_univ, Fintype.card_coe, hNZ_card] at h; omega
    · intro p hp; obtain ⟨v, rfl⟩ := htoPt_surj p hp
      let T : Finset Cln := Finset.univ.filter fun l => Inc (toPt v) l.1
      have hT_eq : T.card = (Cln.filter (fun l => Inc (toPt v) l)).card :=
        Finset.card_bij (fun l _ => l.1) (fun l hl => Finset.mem_filter.mpr ⟨l.2, (Finset.mem_filter.mp hl).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun l hl => ⟨⟨l, (Finset.mem_filter.mp hl).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩, rfl⟩)
      have h := hfib3_ln T (Finset.univ.filter fun w : NZ => dotProduct w.1 v.1 = 0) (fun w => by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro horth; exact ⟨⟨toLn w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w.1, w.2, htoLn_map w⟩⟩⟩, (hInc_toPt_toLn v w).mpr horth, rfl⟩
        · rintro ⟨l, hl, hlw⟩; exact (hInc_toPt_toLn v w).mp (hlw ▸ hl))
      rw [horth15 v, hT_eq] at h; omega
    · intro l hl; obtain ⟨w, rfl⟩ := htoLn_surj l hl
      let T : Finset Cpt := Finset.univ.filter fun p => Inc p.1 (toLn w)
      have hT_eq : T.card = (Cpt.filter (fun p => Inc p (toLn w))).card :=
        Finset.card_bij (fun p _ => p.1) (fun p hp => Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      have h := hfib3_pt T (Finset.univ.filter fun v : NZ => dotProduct v.1 w.1 = 0) (fun v => by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro horth; exact ⟨⟨toPt v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v.1, v.2, htoPt_map v⟩⟩⟩, (hInc_toPt_toLn v w).mpr (by rw [dotProduct_comm]; exact horth), rfl⟩
        · rintro ⟨p, hp, hpv⟩; rw [dotProduct_comm]; exact (hInc_toPt_toLn v w).mp (hpv ▸ hp))
      rw [horth15 w, hT_eq] at h; omega
    · intro p₁ hp₁ p₂ hp₂ hne
      obtain ⟨v₁, rfl⟩ := htoPt_surj p₁ hp₁; obtain ⟨v₂, rfl⟩ := htoPt_surj p₂ hp₂
      have hni : ∀ c : Kˣ, v₂.1 ≠ (c : K) • v₁.1 := fun c hc => hne ((htoPt_eq v₁ v₂).mpr ⟨c, hc⟩)
      let T : Finset Cln := Finset.univ.filter fun l => Inc (toPt v₁) l.1 ∧ Inc (toPt v₂) l.1
      have hT_eq : T.card = (Cln.filter (fun l => Inc (toPt v₁) l ∧ Inc (toPt v₂) l)).card :=
        Finset.card_bij (fun l _ => l.1) (fun l hl => Finset.mem_filter.mpr ⟨l.2, (Finset.mem_filter.mp hl).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun l hl => ⟨⟨l, (Finset.mem_filter.mp hl).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩, rfl⟩)
      have h := hfib3_ln T (Finset.univ.filter fun w : NZ => dotProduct w.1 v₁.1 = 0 ∧ dotProduct w.1 v₂.1 = 0) (fun w => by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨toLn w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w.1, w.2, htoLn_map w⟩⟩⟩, ⟨(hInc_toPt_toLn v₁ w).mpr h1, (hInc_toPt_toLn v₂ w).mpr h2⟩, rfl⟩
        · rintro ⟨l, ⟨h1, h2⟩, hlw⟩; exact ⟨(hInc_toPt_toLn v₁ w).mp (hlw ▸ h1), (hInc_toPt_toLn v₂ w).mp (hlw ▸ h2)⟩)
      rw [horth3 v₁ v₂ hni, hT_eq] at h; omega
    · intro l₁ hl₁ l₂ hl₂ hne
      obtain ⟨w₁, rfl⟩ := htoLn_surj l₁ hl₁; obtain ⟨w₂, rfl⟩ := htoLn_surj l₂ hl₂
      have hni : ∀ c : Kˣ, w₂.1 ≠ (c : K) • w₁.1 := fun c hc => hne ((htoLn_eq w₁ w₂).mpr ⟨c, hc⟩)
      let T : Finset Cpt := Finset.univ.filter fun p => Inc p.1 (toLn w₁) ∧ Inc p.1 (toLn w₂)
      have hT_eq : T.card = (Cpt.filter (fun p => Inc p (toLn w₁) ∧ Inc p (toLn w₂))).card :=
        Finset.card_bij (fun p _ => p.1) (fun p hp => Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      have h := hfib3_pt T (Finset.univ.filter fun v : NZ => dotProduct v.1 w₁.1 = 0 ∧ dotProduct v.1 w₂.1 = 0) (fun v => by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨toPt v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v.1, v.2, htoPt_map v⟩⟩⟩, ⟨(hInc_toPt_toLn v w₁).mpr (by rw [dotProduct_comm]; exact h1), (hInc_toPt_toLn v w₂).mpr (by rw [dotProduct_comm]; exact h2)⟩, rfl⟩
        · rintro ⟨p, ⟨h1, h2⟩, hpv⟩; exact ⟨by rw [dotProduct_comm]; exact (hInc_toPt_toLn v w₁).mp (hpv ▸ h1), by rw [dotProduct_comm]; exact (hInc_toPt_toLn v w₂).mp (hpv ▸ h2)⟩)
      rw [horth3 w₁ w₂ hni, hT_eq] at h; omega
  have hInc_bip_pt : ∀ p₁ ∈ Cpt, ∀ p₂ ∈ Cpt, ¬ Inc p₁ p₂ := fun p₁ hp₁ p₂ hp₂ ⟨hne, hbot⟩ => by
    rcases (Finset.mem_filter.mp hp₁).2 with ⟨v₁, hv₁, hm1⟩
    rcases (Finset.mem_filter.mp hp₂).2 with ⟨v₂, hv₂, hm2⟩
    have hpt_ne : ptSub v₁ ≠ ptSub v₂ := fun heq => hne (Subtype.ext (by
      ext s; have := congr_arg (fun H : Subgroup (PSL(3, K)) => eS s ∈ H) (hm1.trans (heq.trans hm2.symm))
      simpa [Subgroup.mem_map] using this))
    apply hbot; rw [eq_bot_iff]; intro s ⟨hs1, hs2⟩
    have hm : eS s ∈ ptSub v₁ ⊓ ptSub v₂ := ⟨hm1 ▸ ⟨s, hs1, rfl⟩, hm2 ▸ ⟨s, hs2, rfl⟩⟩
    rw [hpt_inter_pt v₁ v₂ hv₁ hv₂ hpt_ne, Subgroup.mem_bot] at hm
    exact eS.injective (hm.trans (map_one eS).symm)
  have hInc_bip_ln : ∀ l₁ ∈ Cln, ∀ l₂ ∈ Cln, ¬ Inc l₁ l₂ := fun l₁ hl₁ l₂ hl₂ ⟨hne, hbot⟩ => by
    rcases (Finset.mem_filter.mp hl₁).2 with ⟨w₁, hw₁, hm1⟩
    rcases (Finset.mem_filter.mp hl₂).2 with ⟨w₂, hw₂, hm2⟩
    have hln_ne : lnSub w₁ ≠ lnSub w₂ := fun heq => hne (Subtype.ext (by
      ext s; have := congr_arg (fun H : Subgroup (PSL(3, K)) => eS s ∈ H) (hm1.trans (heq.trans hm2.symm))
      simpa [Subgroup.mem_map] using this))
    apply hbot; rw [eq_bot_iff]; intro s ⟨hs1, hs2⟩
    have hm : eS s ∈ lnSub w₁ ⊓ lnSub w₂ := ⟨hm1 ▸ ⟨s, hs1, rfl⟩, hm2 ▸ ⟨s, hs2, rfl⟩⟩
    rw [hln_inter_ln w₁ w₂ hw₁ hw₂ hln_ne, Subgroup.mem_bot] at hm
    exact eS.injective (hm.trans (map_one eS).symm)
  let M : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun f x => ∑ y : X, if Inc x y then f y else 0
      map_add' := fun f g => funext fun x => by
        simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      map_smul' := fun c f => funext fun x => by simp [Finset.mul_sum, mul_ite] }
  let W : Submodule ℂ (X → ℂ) := LinearMap.ker (M - (2 : ℂ) • LinearMap.id)
  let ρX (g : G) : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun f x => f (actX g⁻¹ x)
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hρX_comm_M : ∀ (g : G) (f : X → ℂ), M (ρX g f) = ρX g (M f) := fun g f => funext fun x => by
    change (∑ y : X, if Inc x y then f (actX g⁻¹ y) else 0) = ∑ y : X, if Inc (actX g⁻¹ x) y then f y else 0
    let σ : X ≃ X := ⟨actX g⁻¹, actX g, fun y => by rw [← hactX_mul, mul_inv_cancel, hactX_one],
      fun y => by rw [← hactX_mul, inv_mul_cancel, hactX_one]⟩
    exact Fintype.sum_equiv σ _ _ (fun y => by simp [σ, hInc_act])
  have hρX_W : ∀ (g : G) (f : X → ℂ), f ∈ W → ρX g f ∈ W := fun g f hf => by
    rw [LinearMap.mem_ker] at hf ⊢
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hf ⊢
    rw [hρX_comm_M, hf, map_smul]
  let fC0 : (Cpt → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑ p : Cpt, v p
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun c v => by simp [Finset.mul_sum] }
  let C0 : Submodule ℂ (Cpt → ℂ) := LinearMap.ker fC0
  have hW_iff : ∀ f : X → ℂ, f ∈ W ↔
      (∑ p ∈ Cpt, f p = 0) ∧ (∀ l ∈ Cln, f l = (2 : ℂ)⁻¹ * ∑ p ∈ Cpt, if Inc p l then f p else 0) := fun f => by
    have hM_pt : ∀ p ∈ Cpt, M f p = ∑ l ∈ Cln, if Inc p l then f l else 0 := fun p hp => by
      change (∑ y : X, if Inc p y then f y else 0) = _
      rw [← hX_union, Finset.sum_union hX_disj]
      have h0 : ∑ p' ∈ Cpt, (if Inc p p' then f p' else 0) = 0 :=
        Finset.sum_eq_zero fun p' hp' => if_neg (hInc_bip_pt p hp p' hp')
      rw [h0, zero_add]
    have hM_ln : ∀ l ∈ Cln, M f l = ∑ p ∈ Cpt, if Inc p l then f p else 0 := fun l hl => by
      change (∑ y : X, if Inc l y then f y else 0) = _
      rw [← hX_union, Finset.sum_union hX_disj]
      have h0 : ∑ l' ∈ Cln, (if Inc l l' then f l' else 0) = 0 :=
        Finset.sum_eq_zero fun l' hl' => if_neg (hInc_bip_ln l hl l' hl')
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun p _ => by simp only [hInc_symm l p]
    constructor
    · intro hf
      have heig : ∀ x : X, M f x = 2 * f x := fun x => by
        have h := congr_fun (sub_eq_zero.mp (LinearMap.mem_ker.mp hf)) x
        simpa [Pi.smul_apply, smul_eq_mul] using h
      have hsum_pt : 2 * ∑ p ∈ Cpt, f p = 5 * ∑ l ∈ Cln, f l := by
        rw [Finset.mul_sum, show ∑ p ∈ Cpt, 2 * f p = ∑ p ∈ Cpt, M f p from Finset.sum_congr rfl fun p _ => (heig p).symm]
        rw [Finset.sum_congr rfl hM_pt, Finset.sum_comm]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hPG_counts.2.2.2.1 l hl]; norm_num
      have hsum_ln : 2 * ∑ l ∈ Cln, f l = 5 * ∑ p ∈ Cpt, f p := by
        rw [Finset.mul_sum, show ∑ l ∈ Cln, 2 * f l = ∑ l ∈ Cln, M f l from Finset.sum_congr rfl fun l _ => (heig l).symm]
        rw [Finset.sum_congr rfl hM_ln, Finset.sum_comm]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hPG_counts.2.2.1 p hp]; norm_num
      refine ⟨by linear_combination (5 * hsum_ln + 2 * hsum_pt) / (-21 : ℂ), fun l hl => ?_⟩
      have h2 := heig l; rw [hM_ln l hl] at h2; linear_combination -h2 / 2
    · rintro ⟨hsum0, hln_val⟩
      rw [LinearMap.mem_ker]; ext x
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.zero_apply,
        Pi.sub_apply, Pi.smul_apply, sub_eq_zero, smul_eq_mul]
      have hx : x ∈ Cpt ∪ Cln := hX_union.symm ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp hx with hpt | hln
      · rw [hM_pt x hpt]
        have hrew : ∑ l ∈ Cln, (if Inc x l then f l else 0) =
            (2 : ℂ)⁻¹ * ∑ l ∈ Cln, if Inc x l then ∑ p ∈ Cpt, (if Inc p l then f p else 0) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl => ?_
          split_ifs with h; exact hln_val l hl; simp
        rw [hrew]
        have hdbl : ∑ l ∈ Cln, (if Inc x l then ∑ p ∈ Cpt, (if Inc p l then f p else 0) else 0) =
            ∑ p ∈ Cpt, ((Cln.filter (fun l => Inc x l ∧ Inc p l)).card : ℂ) * f p := by
          have h1 : ∀ l ∈ Cln, (if Inc x l then ∑ p ∈ Cpt, (if Inc p l then f p else 0) else 0) =
              ∑ p ∈ Cpt, if Inc x l ∧ Inc p l then f p else 0 := fun l _ => by
            split_ifs with h; simp [h]; simp [h]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hdbl]
        have hcnt : ∀ p ∈ Cpt, ((Cln.filter (fun l => Inc x l ∧ Inc p l)).card : ℂ) * f p =
            (if p = x then 5 else 1) * f p := fun p hp => by
          by_cases hpx : p = x
          · subst hpx; rw [if_pos rfl]
            have hfilt : Cln.filter (fun l => Inc p l ∧ Inc p l) = Cln.filter (fun l => Inc p l) := by ext l; simp
            rw [hfilt, hPG_counts.2.2.1 p hp]; norm_num
          · rw [if_neg hpx, hPG_counts.2.2.2.2.1 x hpt p hp (Ne.symm hpx)]; norm_num
        rw [Finset.sum_congr rfl hcnt]
        have hsplit : ∑ p ∈ Cpt, (if p = x then (5 : ℂ) else 1) * f p = 4 * f x + ∑ p ∈ Cpt, f p := by
          have hterm : ∀ p ∈ Cpt, (if p = x then (5 : ℂ) else 1) * f p = (if p = x then 4 * f p else 0) + f p := fun p _ => by
            split_ifs <;> ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' Cpt x, if_pos hpt]
        rw [hsplit, hsum0, add_zero]; ring
      · rw [hM_ln x hln, hln_val x hln]; ring
  let eW : W ≃ₗ[ℂ] C0 :=
    { toFun := fun f => ⟨fun p => f.1 p.1, by
        rw [LinearMap.mem_ker]; change ∑ p : Cpt, f.1 p.1 = 0
        rw [Finset.univ_eq_attach, Finset.sum_attach Cpt f.1]; exact ((hW_iff f.1).mp f.2).1⟩
      invFun := fun v =>
        ⟨fun x => if hx : x ∈ Cpt then v.1 ⟨x, hx⟩ else (2 : ℂ)⁻¹ * ∑ p : Cpt, if Inc p.1 x then v.1 p else 0, by
          rw [hW_iff]; constructor
          · have h1 : ∑ p ∈ Cpt, (if hx : p ∈ Cpt then v.1 ⟨p, hx⟩ else (2 : ℂ)⁻¹ * ∑ q : Cpt, if Inc q.1 p then v.1 q else 0) = ∑ p : Cpt, v.1 p := by
              rw [Finset.univ_eq_attach]; refine (Finset.sum_bij (fun p hp => (⟨p, hp⟩ : Cpt))
                (fun _ _ => Finset.mem_attach _ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
                (fun p _ => ⟨p.1, p.2, rfl⟩) (fun p hp => by simp [hp])).trans rfl
            rw [h1]; exact LinearMap.mem_ker.mp v.2
          · intro l hl
            have hl_not : l ∉ Cpt := Finset.disjoint_right.mp hX_disj hl
            rw [dif_neg hl_not]; congr 1
            rw [Finset.univ_eq_attach]
            refine Finset.sum_bij (fun p _ => p.1) (fun p _ => p.2) (fun _ _ _ _ h => Subtype.ext h)
              (fun p hp => ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩) (fun p _ => by simp only [dif_pos p.2])⟩
      left_inv := fun f => Subtype.ext (funext fun x => by
        by_cases hx : x ∈ Cpt
        · simp [hx]
        · have hln : x ∈ Cln := (Finset.mem_union.mp (hX_union.symm ▸ Finset.mem_univ x)).resolve_left hx
          dsimp only; rw [dif_neg hx, ((hW_iff f.1).mp f.2).2 x hln]; congr 1
          rw [Finset.univ_eq_attach]
          exact Finset.sum_bij (fun p _ => p.1) (fun p _ => p.2) (fun _ _ _ _ h => Subtype.ext h)
            (fun p hp => ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ => rfl))
      right_inv := fun v => Subtype.ext (funext fun p => by simp [p.2])
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hdim_C0 : Module.finrank ℂ C0 = 20 := by
    let sumL : (Cpt → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v => ∑ p : Cpt, v p, map_add' := fun _ _ => Finset.sum_add_distrib, map_smul' := fun c v => by simp [Finset.mul_sum] }
    have hsurj : Function.Surjective sumL := fun c => by
      obtain ⟨p0, hp0⟩ : Cpt.Nonempty := Finset.card_pos.mp (by rw [hPG_counts.1]; decide)
      refine ⟨Pi.single ⟨p0, hp0⟩ c, by simp [sumL]⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker sumL
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hPG_counts.1] at h1
    change Module.finrank ℂ (LinearMap.ker sumL) = 20; omega
  have hdim_W : Module.finrank ℂ W = 20 := by rw [LinearEquiv.finrank_eq eW, hdim_C0]
  let bW : Module.Basis (Fin 20) ℂ W := Module.finBasisOfFinrankEq ℂ W hdim_W
  let ρW_sub (g : G) : W →ₗ[ℂ] W :=
    { toFun := fun f => ⟨ρX g f.1, hρX_W g f.1 f.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let ρW : Representation ℂ G (Fin 20 → ℂ) :=
    { toFun := fun g => bW.equivFun.toLinearMap.comp ((ρW_sub g).comp bW.equivFun.symm.toLinearMap)
      map_one' := LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.End.one_apply]
        have : ρW_sub 1 (bW.equivFun.symm v) = bW.equivFun.symm v := Subtype.ext (funext fun x => by simp [ρW_sub, ρX, hactX_one])
        rw [this, bW.equivFun.apply_symm_apply]
      map_mul' := fun g₁ g₂ => LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.End.mul_apply, bW.equivFun.symm_apply_apply]
        congr 1; apply Subtype.ext; funext x
        simp [ρW_sub, ρX, mul_inv_rev, hactX_mul] }
  let χ : G → ℂ := ρW.character
  have hχ_mem : χ ∈ charRing G := AddSubgroup.subset_closure ⟨20, ρW, rfl⟩
  have hactX_S_Cpt : ∀ (s : S) (p : X), p ∈ Cpt → actX s.1 p ∈ Cpt := fun s p hp => by
    rcases (Finset.mem_filter.mp hp).2 with ⟨v, hv, hm⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (eS s)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.1.mulVec v, fun h0 => hv (by
      have h1 := congr_arg ((g⁻¹).1.mulVec ·) h0
      rw [Matrix.mulVec_mulVec, show (g⁻¹).1 * g.1 = 1 from congr_arg Subtype.val (inv_mul_cancel g),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1; exact h1), ?_⟩
    rw [← hptSub_conj g v, ← hm, hg]
    ext y; simp only [actX, Subgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨eS a, ⟨a, ha, rfl⟩, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      change eS s * eS a * (eS s)⁻¹ = eS (s * a * s⁻¹)
      simp [map_mul, map_inv]
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨conjS s.1 a, ⟨a, ha, rfl⟩, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      change eS (s * a * s⁻¹) = eS s * eS a * (eS s)⁻¹
      simp [map_mul, map_inv]
  have hχ_on_S : ∀ s : S, χ s.1 = ((Cpt.filter (fun p => actX s.1 p = p)).card : ℂ) - 1 := fun s => by
    have htr1 : χ s.1 = LinearMap.trace ℂ W (ρW_sub s.1) := by
      unfold χ Representation.character ρW
      exact LinearMap.trace_conj' (ρW_sub s.1) bW.equivFun
    let ρPt : (Cpt → ℂ) →ₗ[ℂ] (Cpt → ℂ) :=
      { toFun := fun v p => v ⟨actX s.1⁻¹ p.1, hactX_S_Cpt s⁻¹ p.1 p.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let ρC0 : C0 →ₗ[ℂ] C0 :=
      { toFun := fun v => ⟨ρPt v.1, by
          rw [LinearMap.mem_ker]; change ∑ p : Cpt, v.1 ⟨actX s.1⁻¹ p.1, hactX_S_Cpt s⁻¹ p.1 p.2⟩ = 0
          let σ : Cpt ≃ Cpt :=
            { toFun := fun p => ⟨actX s.1⁻¹ p.1, hactX_S_Cpt s⁻¹ p.1 p.2⟩
              invFun := fun p => ⟨actX s.1 p.1, hactX_S_Cpt s p.1 p.2⟩
              left_inv := fun p => Subtype.ext (by dsimp only; rw [← hactX_mul, mul_inv_cancel, hactX_one])
              right_inv := fun p => Subtype.ext (by dsimp only; rw [← hactX_mul, inv_mul_cancel, hactX_one]) }
          exact (Fintype.sum_equiv σ (fun p => v.1 (σ p)) (fun p => v.1 p) (fun _ => rfl)).trans (LinearMap.mem_ker.mp v.2)⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have htr2 : LinearMap.trace ℂ W (ρW_sub s.1) = LinearMap.trace ℂ C0 ρC0 := by
      have hconj : ρC0 = eW.toLinearMap.comp ((ρW_sub s.1).comp eW.symm.toLinearMap) := by
        apply LinearMap.ext; intro v; apply Subtype.ext; funext p
        change v.1 ⟨actX s.1⁻¹ p.1, hactX_S_Cpt s⁻¹ p.1 p.2⟩ = (eW.symm v).1 (actX s.1⁻¹ p.1)
        have h1 := congr_fun (congr_arg Subtype.val (eW.apply_symm_apply v)) ⟨actX s.1⁻¹ p.1, hactX_S_Cpt s⁻¹ p.1 p.2⟩
        exact h1.symm
      rw [hconj]; exact (LinearMap.trace_conj' (ρW_sub s.1) eW).symm
    let L1 : Submodule ℂ (Cpt → ℂ) := Submodule.span ℂ {fun _ : Cpt => (1 : ℂ)}
    have hC0_compl : IsCompl C0 L1 := by
      refine ⟨?_, codisjoint_iff.mpr ?_⟩
      · rw [Submodule.disjoint_def]; intro v hv0 hv1
        rcases Submodule.mem_span_singleton.mp hv1 with ⟨c, rfl⟩
        have hsum : ∑ _p : Cpt, c = 0 := by
          have h : ∑ p : Cpt, (c • (fun _ : Cpt => (1 : ℂ))) p = 0 := LinearMap.mem_ker.mp hv0
          simpa only [Pi.smul_apply, smul_eq_mul, mul_one] using h
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hPG_counts.1, nsmul_eq_mul] at hsum
        have hc0 : c = 0 := (mul_eq_zero.mp hsum).resolve_left (by norm_num)
        rw [hc0, zero_smul]
      · rw [eq_top_iff]; intro v _
        let avg : ℂ := (21 : ℂ)⁻¹ * ∑ p : Cpt, v p
        have hv_eq : v = (v - avg • (fun _ : Cpt => (1 : ℂ))) + avg • (fun _ : Cpt => (1 : ℂ)) := by abel
        rw [hv_eq]; refine Submodule.add_mem_sup ?_ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        rw [LinearMap.mem_ker]; change ∑ p : Cpt, (v p - avg * 1) = 0
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hPG_counts.1, nsmul_eq_mul]
        dsimp only [avg]; ring
    have htr3 : LinearMap.trace ℂ (Cpt → ℂ) ρPt = LinearMap.trace ℂ C0 ρC0 + 1 := by
      let b1 := Module.Basis.ofVectorSpace ℂ C0
      let b2 : Module.Basis (Fin 1) ℂ L1 := Module.Basis.singleton (Fin 1) ℂ |>.map
        { toFun := fun c => ⟨c • (fun _ : Cpt => (1 : ℂ)), Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
          invFun := fun v => (Submodule.mem_span_singleton.mp v.2).choose
          left_inv := fun c => by
            have h := (Submodule.mem_span_singleton.mp (Submodule.smul_mem L1 c (Submodule.subset_span rfl))).choose_spec
            obtain ⟨p0, hp0⟩ : Cpt.Nonempty := Finset.card_pos.mp (by rw [hPG_counts.1]; decide)
            simpa using congr_fun h ⟨p0, hp0⟩
          right_inv := fun v => Subtype.ext (Submodule.mem_span_singleton.mp v.2).choose_spec
          map_add' := fun a b => Subtype.ext (add_smul a b _)
          map_smul' := fun a b => Subtype.ext (mul_smul a b _) }
      let b := (b1.prod b2).map (Submodule.prodEquivOfIsCompl _ _ hC0_compl)
      rw [LinearMap.trace_eq_matrix_trace ℂ b ρPt, LinearMap.trace_eq_matrix_trace ℂ b1 ρC0, Matrix.trace, Matrix.trace]
      simp only [Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hb1 : b (Sum.inl i) = (b1 i).1 := by
          dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
          simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]; exact add_zero _
        have hval : ρPt (b (Sum.inl i)) = (Submodule.prodEquivOfIsCompl _ _ hC0_compl) (ρC0 (b1 i), 0) := by
          rw [hb1]; exact (add_zero _).symm
        rw [hval]; simp [b]
      · rw [Fin.sum_univ_one]
        have hb2 : b (Sum.inr 0) = (fun _ : Cpt => (1 : ℂ)) := by
          dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
          simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
          change (0 : Cpt → ℂ) + (b2 0).1 = _; rw [zero_add]; dsimp only [b2]; simp
        have hfix : ρPt (b (Sum.inr 0)) = b (Sum.inr 0) := by rw [hb2]; rfl
        rw [hfix, b.repr_self, Finsupp.single_eq_same]
    have htr_pt : LinearMap.trace ℂ (Cpt → ℂ) ρPt = ((Cpt.filter (fun p => actX s.1 p = p)).card : ℂ) := by
      let bstd := Pi.basisFun ℂ Cpt
      rw [LinearMap.trace_eq_matrix_trace ℂ bstd ρPt, Matrix.trace]
      simp only [Matrix.diag, LinearMap.toMatrix_apply, bstd, Pi.basisFun_repr, Pi.basisFun_apply]
      have hterm : ∀ p : Cpt, ρPt (Pi.single p (1 : ℂ)) p = if actX s.1 p.1 = p.1 then 1 else 0 := fun p => by
        change (Pi.single p (1 : ℂ) : Cpt → ℂ) ⟨actX s.1⁻¹ p.1, hactX_S_Cpt s⁻¹ p.1 p.2⟩ = _
        rw [Pi.single_apply]
        have hiff : actX s.1⁻¹ p.1 = p.1 ↔ actX s.1 p.1 = p.1 := by
          constructor <;> intro h
          · calc actX s.1 p.1 = actX s.1 (actX s.1⁻¹ p.1) := by rw [h]
              _ = p.1 := by rw [← hactX_mul, mul_inv_cancel, hactX_one]
          · calc actX s.1⁻¹ p.1 = actX s.1⁻¹ (actX s.1 p.1) := by rw [h]
              _ = p.1 := by rw [← hactX_mul, inv_mul_cancel, hactX_one]
        by_cases h : actX s.1 p.1 = p.1
        · rw [if_pos (Subtype.ext (hiff.mpr h)), if_pos h]
        · rw [if_neg (fun h' => h (hiff.mp (congr_arg Subtype.val h'))), if_neg h]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
      refine Finset.card_bij (fun p _ => p.1)
        (fun p hp => Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
    rw [htr1, htr2]; linear_combination htr_pt - htr3
  have hχ_1 : χ 1 = 20 := by
    have h := hχ_on_S 1
    have hfilt : Cpt.filter (fun p => actX (1 : G) p = p) = Cpt :=
      Finset.filter_true_of_mem fun p _ => hactX_one p
    have h1 : (1 : S).1 = (1 : G) := rfl
    change χ (1 : S).1 = 20; rw [h, h1, hfilt, hPG_counts.1]; norm_num
  have hχ_Z : ∀ c : K, c ≠ 0 → χ (eS.symm (utPSL 0 0 c)).1 = 4 := fun c hc => by
    rw [hχ_on_S (eS.symm (utPSL 0 0 c))]
    have hfix_iff : ∀ p ∈ Cpt, (actX (eS.symm (utPSL 0 0 c)).1 p = p ↔
        ∀ v : Fin 3 → K, v ≠ 0 → p.1.map eS.toMonoidHom = ptSub v → v 2 = 0) := fun p hp => by
      rcases (Finset.mem_filter.mp hp).2 with ⟨v0, hv0, hm0⟩
      have hact_map : (actX (eS.symm (utPSL 0 0 c)).1 p).1.map eS.toMonoidHom = ptSub ((utMat 0 0 c).1.mulVec v0) := by
        rw [← hptSub_conj (utMat 0 0 c) v0, ← hm0]
        ext y; simp only [actX, Subgroup.mem_map]; constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          refine ⟨eS a, ⟨a, ha, rfl⟩, ?_⟩
          simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          change utPSL 0 0 c * eS a * (utPSL 0 0 c)⁻¹ = eS (eS.symm (utPSL 0 0 c) * a * (eS.symm (utPSL 0 0 c))⁻¹)
          simp [map_mul, map_inv]
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          refine ⟨conjS (eS.symm (utPSL 0 0 c)).1 a, ⟨a, ha, rfl⟩, ?_⟩
          simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          change eS (eS.symm (utPSL 0 0 c) * a * (eS.symm (utPSL 0 0 c))⁻¹) = utPSL 0 0 c * eS a * (utPSL 0 0 c)⁻¹
          simp [map_mul, map_inv]
      have hmv_ne : (utMat 0 0 c).1.mulVec v0 ≠ 0 := fun h0 => hv0 (by
        have h1 := congr_arg (((utMat 0 0 c)⁻¹).1.mulVec ·) h0
        rw [Matrix.mulVec_mulVec, show ((utMat 0 0 c)⁻¹).1 * (utMat 0 0 c).1 = 1 from congr_arg Subtype.val (inv_mul_cancel (utMat 0 0 c)),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h1; exact h1)
      constructor
      · intro hfix v hv hm
        have hpt_eq : ptSub ((utMat 0 0 c).1.mulVec v0) = ptSub v0 := by rw [← hact_map, hfix, hm0]
        obtain ⟨lam, hlam⟩ := (hptSub_eq_iff _ v0 hmv_ne hv0).mp hpt_eq
        have h2 := congr_fun hlam 2; have h0 := congr_fun hlam 0
        simp [utMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h2
        have hv0_2 : v0 2 = 0 := by
          by_contra h2ne
          have hlam1 : (lam : K) = 1 := mul_right_cancel₀ h2ne (by linear_combination -h2)
          rw [hlam1, one_mul] at h0
          exact mul_ne_zero hc h2ne (by linear_combination -h0)
        obtain ⟨μ, hμ⟩ := (hptSub_eq_iff v0 v hv0 hv).mp (hm0.symm.trans hm)
        rw [hμ]; simp [hv0_2]
      · intro hall
        have hv0_2 : v0 2 = 0 := hall v0 hv0 hm0
        have hmv : (utMat 0 0 c).1.mulVec v0 = v0 := by
          ext i; rcases fin3_cases_34 i with rfl | rfl | rfl <;> simp [utMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv0_2]
        have hmap_eq : (actX (eS.symm (utPSL 0 0 c)).1 p).1.map eS.toMonoidHom = p.1.map eS.toMonoidHom := by
          rw [hact_map, hmv, hm0]
        apply Subtype.ext; ext s
        have := congr_arg (fun H : Subgroup (PSL(3, K)) => eS s ∈ H) hmap_eq
        simpa [Subgroup.mem_map] using this
    let l0 : X := ⟨E_ln.comap eS.toMonoidHom, by
      have hmap : (E_ln.comap eS.toMonoidHom).map eS.toMonoidHom = E_ln := by
        ext y; simp only [Subgroup.mem_map, Subgroup.mem_comap]; constructor
        · rintro ⟨s, hs, rfl⟩; exact hs
        · intro hy; exact ⟨eS.symm y, by simpa using hy, eS.apply_symm_apply y⟩
      rw [hmap, hEln_eq_lnSub]; exact (hisElem16_iff _).mpr (Or.inr ⟨![0, 0, 1], fun h => one_ne_zero (congr_fun h 2), rfl⟩)⟩
    have hl0_in : l0 ∈ Cln := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ![0, 0, 1], fun h => one_ne_zero (congr_fun h 2), by
      rw [← hEln_eq_lnSub]; ext y; simp only [l0, Subgroup.mem_map, Subgroup.mem_comap]; constructor
      · rintro ⟨s, hs, rfl⟩; exact hs
      · intro hy; exact ⟨eS.symm y, by simpa using hy, eS.apply_symm_apply y⟩⟩
    have hfilt_eq : Cpt.filter (fun p => actX (eS.symm (utPSL 0 0 c)).1 p = p) = Cpt.filter (fun p => Inc p l0) := by
      ext p; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hp, hcond⟩ <;> refine ⟨hp, ?_⟩
      · rcases (Finset.mem_filter.mp hp).2 with ⟨v, hv, hm⟩
        have hv2 : v 2 = 0 := (hfix_iff p hp).mp hcond v hv hm
        have hdot : dotProduct ![0, 0, 1] v = 0 := by simp [dotProduct, Fin.sum_univ_three, hv2]
        have hl0_map : l0.1.map eS.toMonoidHom = lnSub ![0, 0, 1] := by
          rw [← hEln_eq_lnSub]; ext y; simp only [l0, Subgroup.mem_map, Subgroup.mem_comap]; constructor
          · rintro ⟨s, hs, rfl⟩; exact hs
          · intro hy; exact ⟨eS.symm y, by simpa using hy, eS.apply_symm_apply y⟩
        refine ⟨fun heq => hptSub_ne_lnSub v ![0, 0, 1] hv (fun h => one_ne_zero (congr_fun h 2)) (hm.symm.trans (heq ▸ hl0_map)), fun hbot => ?_⟩
        apply (hpt_inter_ln_iff v ![0, 0, 1] hv (fun h => one_ne_zero (congr_fun h 2))).mpr hdot
        rw [eq_bot_iff]; intro y ⟨hy1, hy2⟩
        have hs1 : eS.symm y ∈ p.1 := by
          have : y ∈ p.1.map eS.toMonoidHom := hm.symm ▸ hy1; rcases this with ⟨s, hs, rfl⟩; simpa using hs
        have hs2 : eS.symm y ∈ l0.1 := by
          have : y ∈ l0.1.map eS.toMonoidHom := hl0_map.symm ▸ hy2; rcases this with ⟨s, hs, rfl⟩; simpa using hs
        exact eS.symm.injective ((Subgroup.mem_bot.mp (hbot ▸ ⟨hs1, hs2⟩)).trans (map_one eS.symm).symm)
      · rw [hfix_iff p hp]; intro v hv hm
        have hl0_map : l0.1.map eS.toMonoidHom = lnSub ![0, 0, 1] := by
          rw [← hEln_eq_lnSub]; ext y; simp only [l0, Subgroup.mem_map, Subgroup.mem_comap]; constructor
          · rintro ⟨s, hs, rfl⟩; exact hs
          · intro hy; exact ⟨eS.symm y, by simpa using hy, eS.apply_symm_apply y⟩
        have hne_bot : ptSub v ⊓ lnSub ![0, 0, 1] ≠ ⊥ := fun hbot => hcond.2 (by
          rw [eq_bot_iff]; intro s ⟨hs1, hs2⟩
          have hm1 : eS s ∈ ptSub v ⊓ lnSub ![0, 0, 1] := ⟨hm ▸ ⟨s, hs1, rfl⟩, hl0_map ▸ ⟨s, hs2, rfl⟩⟩
          exact eS.injective ((Subgroup.mem_bot.mp (hbot ▸ hm1)).trans (map_one eS).symm))
        have hdot := (hpt_inter_ln_iff v ![0, 0, 1] hv (fun h => one_ne_zero (congr_fun h 2))).mp hne_bot
        simpa [dotProduct, Fin.sum_univ_three] using hdot
    rw [hfilt_eq, hPG_counts.2.2.2.1 l0 hl0_in]; norm_num
  let ιUT : UT →* G := S.subtype.comp (eS.symm.toMonoidHom.comp UT.subtype)
  have hιUT_inj : Function.Injective ιUT := Subtype.val_injective.comp (eS.symm.injective.comp Subtype.val_injective)
  let P0 : Subgroup G := ιUT.range
  let eP0 : UT ≃* P0 := MulEquiv.ofBijective ιUT.rangeRestrict ⟨fun a b h => hιUT_inj (congr_arg (Subtype.val : P0 → G) h), ιUT.rangeRestrict_surjective⟩
  have hP0_p2 : IsPGroup 2 P0 := (IsPGroup.of_card (n := 6) hUT_card).of_surjective eP0.toMonoidHom eP0.surjective
  obtain ⟨P2, hP0_le_P2⟩ := hP0_p2.exists_le_sylow
  have h2_dvd_G : 2 ∣ Nat.card G :=
    (by decide : 2 ∣ 64).trans ((by rw [← Nat.card_congr eP0.toEquiv, hUT_card] : Nat.card P0 = 64) ▸ Subgroup.card_subgroup_dvd_card P0)
  have hloc2 : HasLocalPropertyR G 2 := (lem_2_1_basics_proved.2.2.mp hR) 2 Nat.prime_two h2_dvd_G
  have hlocF2 : HasLocalConditionF G 2 := (lem_2_2_brauer_proved 2 Nat.prime_two h2_dvd_G P2).2.1 hloc2
  obtain ⟨k, α2, hα2_cyc, β2, hβ2_char, hres2⟩ :=
    ((lem_2_2_brauer_proved 2 Nat.prime_two h2_dvd_G P2).2.2 hlocF2).mp hloc2 χ hχ_mem
  let P0_in_P2 : Subgroup P2 := P0.subgroupOf (P2 : Subgroup G)
  have hα0_cyc : resChar P0_in_P2 α2 ∈ cyclicIndSubgroup P0_in_P2 := lem_2_1_basics_proved.2.1 P0_in_P2 α2 hα2_cyc
  let eU_P2 : UT ≃* P0_in_P2 :=
    { toFun := fun u => ⟨⟨ιUT u, hP0_le_P2 ⟨u, rfl⟩⟩, ⟨u, rfl⟩⟩
      invFun := fun y => eP0.symm ⟨y.1.1, y.2⟩
      left_inv := fun u => by change eP0.symm (eP0 u) = u; exact eP0.symm_apply_apply u
      right_inv := fun y => Subtype.ext (Subtype.ext (congr_arg (Subtype.val : P0 → G) (eP0.apply_symm_apply ⟨y.1.1, y.2⟩)))
      map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul ιUT a b)) }
  let χUT : UT → ℂ := fun u => χ (ιUT u)
  let αUT : UT → ℂ := fun u => resChar P0_in_P2 α2 (eU_P2 u)
  let βUT : UT → ℂ := fun u => resChar P0_in_P2 β2 (eU_P2 u)
  have hχUT_eq : χUT = (k : ℂ) • trivChar UT + αUT + (2 : ℂ) • βUT := funext fun u =>
    congr_fun hres2 ⟨ιUT u, hP0_le_P2 ⟨u, rfl⟩⟩
  have hαUT_cyc : αUT ∈ cyclicIndSubgroup UT := by
    have hpull : ∀ f : P0_in_P2 → ℂ, f ∈ cyclicIndSubgroup P0_in_P2 → (fun u => f (eU_P2 u)) ∈ cyclicIndSubgroup UT := fun f hf => by
      refine AddSubgroup.closure_induction (p := fun f _ => (fun u => f (eU_P2 u)) ∈ cyclicIndSubgroup UT) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨C, hC_cyc, μ, rfl⟩
        let C' : Subgroup UT := C.comap eU_P2.toMonoidHom
        let eC : C' ≃* C :=
          { toFun := fun x => ⟨eU_P2 x.1, x.2⟩, invFun := fun y => ⟨eU_P2.symm y.1, by simp [C', y.2]⟩,
            left_inv := fun x => Subtype.ext (eU_P2.symm_apply_apply x.1), right_inv := fun y => Subtype.ext (eU_P2.apply_symm_apply y.1),
            map_mul' := fun _ _ => Subtype.ext (map_mul eU_P2 _ _) }
        have hC'_cyc : IsCyclic C' := isCyclic_of_surjective eC.symm.toMonoidHom eC.symm.surjective
        let μ' : LinearChar C' := μ.comp eC.toMonoidHom
        have heq : (fun u => indChar C μ.toFunC (eU_P2 u)) = indChar C' μ'.toFunC := funext fun u => by
          letI : Fintype P0_in_P2 := Fintype.ofFinite P0_in_P2
          letI : Fintype UT := Fintype.ofFinite UT
          unfold indChar LinearChar.toFunC
          rw [← Nat.card_congr eC.toEquiv]; congr 1
          refine (Fintype.sum_equiv eU_P2.toEquiv _ _ fun g => ?_).symm
          change (if h : g⁻¹ * u * g ∈ C' then (μ' ⟨g⁻¹ * u * g, h⟩ : ℂ) else 0) =
            if h : (eU_P2 g)⁻¹ * eU_P2 u * eU_P2 g ∈ C then (μ ⟨(eU_P2 g)⁻¹ * eU_P2 u * eU_P2 g, h⟩ : ℂ) else 0
          by_cases hg : g⁻¹ * u * g ∈ C'
          · have hg' : (eU_P2 g)⁻¹ * eU_P2 u * eU_P2 g ∈ C := by simpa [C', map_mul, map_inv] using hg
            rw [dif_pos hg, dif_pos hg']; congr 1
            change μ (eC ⟨g⁻¹ * u * g, hg⟩) = μ ⟨(eU_P2 g)⁻¹ * eU_P2 u * eU_P2 g, hg'⟩
            congr 1; apply Subtype.ext; simp [eC, map_mul, map_inv]
          · have hg' : (eU_P2 g)⁻¹ * eU_P2 u * eU_P2 g ∉ C := fun h => hg (by simpa [C', map_mul, map_inv] using h)
            rw [dif_neg hg, dif_neg hg']
        rw [heq]; exact AddSubgroup.subset_closure ⟨C', hC'_cyc, μ', rfl⟩
      · exact (cyclicIndSubgroup UT).zero_mem
      · intro f₁ f₂ _ _ h1 h2; exact (cyclicIndSubgroup UT).add_mem h1 h2
      · intro f₁ _ h1; exact (cyclicIndSubgroup UT).neg_mem h1
    exact hpull _ hα0_cyc
  have hβUT_char : βUT ∈ charRing UT := by
    have hpull_char : ∀ f : P2 → ℂ, f ∈ charRing P2 → (fun u => f (eU_P2 u).1) ∈ charRing UT := fun f hf => by
      refine AddSubgroup.closure_induction (p := fun f _ => (fun u => f (eU_P2 u).1) ∈ charRing UT) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨d, ρ, rfl⟩
        exact AddSubgroup.subset_closure ⟨d, ρ.comp ((P0_in_P2.subtype).comp eU_P2.toMonoidHom), rfl⟩
      · exact (charRing UT).zero_mem
      · intro f₁ f₂ _ _ h1 h2; exact (charRing UT).add_mem h1 h2
      · intro f₁ _ h1; exact (charRing UT).neg_mem h1
    exact hpull_char β2 hβ2_char
  let bK := Module.Basis.ofVectorSpace (ZMod 2) K
  obtain ⟨i0⟩ : Nonempty (Module.Basis.ofVectorSpaceIndex (ZMod 2) K) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have : Module.finrank (ZMod 2) K = 0 := by rw [Module.finrank_eq_card_basis bK, Fintype.card_eq_zero]
    have h1 : Nat.card K = 2 ^ Module.finrank (ZMod 2) K := by
      rw [Nat.card_congr bK.equivFun.toEquiv, Nat.card_eq_fintype_card]; simp [Fintype.card_fun, ZMod.card, Module.finrank_eq_card_basis bK]
    rw [this, pow_zero, hK_card] at h1; omega
  let lamK (c : K) : ℂˣ := if bK.repr c i0 = 0 then 1 else -1
  have hlamK_add : ∀ c₁ c₂ : K, lamK (c₁ + c₂) = lamK c₁ * lamK c₂ := fun c₁ c₂ => by
    dsimp only [lamK]; rw [map_add, Finsupp.add_apply]
    have hc1 : bK.repr c₁ i0 = 0 ∨ bK.repr c₁ i0 = 1 := by
      have h := (bK.repr c₁ i0).val_lt; interval_cases hv : (bK.repr c₁ i0).val
      · exact Or.inl (ZMod.val_injective 2 (by rw [hv, ZMod.val_zero]))
      · exact Or.inr (ZMod.val_injective 2 (by rw [hv, ZMod.val_one]))
    have hc2 : bK.repr c₂ i0 = 0 ∨ bK.repr c₂ i0 = 1 := by
      have h := (bK.repr c₂ i0).val_lt; interval_cases hv : (bK.repr c₂ i0).val
      · exact Or.inl (ZMod.val_injective 2 (by rw [hv, ZMod.val_zero]))
      · exact Or.inr (ZMod.val_injective 2 (by rw [hv, ZMod.val_one]))
    rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> simp [h1, h2]
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    simp [h11]
  have hlamK_sum : ∑ c : K, (lamK c : ℂ) = 0 := by
    have hne : lamK (bK i0) = -1 := by simp [lamK, bK.repr_self]
    have hshift : (lamK (bK i0) : ℂ) * ∑ c : K, (lamK c : ℂ) = ∑ c : K, (lamK c : ℂ) := by
      rw [Finset.mul_sum]; simp_rw [← Units.val_mul, ← hlamK_add]
      exact Fintype.sum_equiv (Equiv.addLeft (bK i0)) _ _ (fun _ => rfl)
    rw [hne, Units.val_neg, Units.val_one] at hshift; linear_combination -hshift / 2
  let Ept_UT : Subgroup UT := E_pt.subgroupOf UT
  have hEpt_UT_card : Nat.card Ept_UT = 16 := by
    have e : Ept_UT ≃ E_pt :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, by rcases y.2 with ⟨a, c, hy⟩; exact ⟨a, 0, c, hy⟩⟩, y.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e, hEpt_card]
  let lamtilde : LinearChar Ept_UT :=
    { toFun := fun x => lamK (eUT.symm x.1).2.2
      map_one' := by
        have h0 : (eUT.symm 1).2.2 = 0 := by
          have h1 : eUT (0, 0, 0) = 1 := Subtype.ext (by
            have : utMat 0 0 0 = 1 := Subtype.ext (by ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp [utMat])
            change QuotientGroup.mk (utMat 0 0 0) = 1; rw [this, QuotientGroup.mk_one])
          rw [← h1, eUT.symm_apply_apply]
        simp [h0, lamK]
      map_mul' := fun x y => by
        set qx := eUT.symm x.1; set qy := eUT.symm y.1
        have hbx : qx.2.1 = 0 := by
          rcases x.2 with ⟨a, c, hx⟩
          exact (hutPSL_inj _ _ _ _ _ _ ((congr_arg Subtype.val (eUT.apply_symm_apply x.1)).trans hx)).2.1
        have hby : qy.2.1 = 0 := by
          rcases y.2 with ⟨a, c, hy⟩
          exact (hutPSL_inj _ _ _ _ _ _ ((congr_arg Subtype.val (eUT.apply_symm_apply y.1)).trans hy)).2.1
        have hprod : (eUT.symm (x.1 * y.1)).2.2 = qx.2.2 + qy.2.2 := by
          have h1 : x.1 * y.1 = eUT (qx.1 + qy.1, 0, qx.2.2 + qy.2.2) := Subtype.ext (by
            have hx1 : x.1.1 = utPSL qx.1 0 qx.2.2 := by rw [← hbx]; exact (congr_arg Subtype.val (eUT.apply_symm_apply x.1)).symm
            have hy1 : y.1.1 = utPSL qy.1 0 qy.2.2 := by rw [← hby]; exact (congr_arg Subtype.val (eUT.apply_symm_apply y.1)).symm
            change x.1.1 * y.1.1 = _; rw [hx1, hy1]
            change QuotientGroup.mk (utMat qx.1 0 qx.2.2 * utMat qy.1 0 qy.2.2) = QuotientGroup.mk (utMat (qx.1 + qy.1) 0 (qx.2.2 + qy.2.2))
            rw [hutMat_mul, add_zero, mul_zero, add_zero])
          rw [h1, eUT.symm_apply_apply]
        change lamK (eUT.symm (x.1 * y.1)).2.2 = lamK qx.2.2 * lamK qy.2.2
        rw [hprod, hlamK_add] }
  let ρ : UT → ℂ := indChar Ept_UT lamtilde.toFunC
  have hρ_eval : ∀ a b c : K, ρ (eUT (a, b, c)) = if a = 0 ∧ b = 0 then 4 * (lamK c : ℂ) else 0 := fun a b c => by
    letI : Fintype UT := Fintype.ofFinite UT
    unfold ρ indChar LinearChar.toFunC
    rw [hEpt_UT_card, ← Fintype.sum_equiv eUT _ _ (fun _ => rfl)]
    simp_rw [Fintype.sum_prod_type]
    have hconj : ∀ a' b' c' : K, (eUT (a', b', c'))⁻¹ * eUT (a, b, c) * eUT (a', b', c') =
        eUT (a, b, c + a' * b + a * b') := fun a' b' c' => Subtype.ext (by
      have hinv : (utMat a' b' c')⁻¹ = utMat a' b' (c' + a' * b') := (eq_inv_of_mul_eq_one_left (by
        rw [hutMat_mul]; apply Subtype.ext; ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;>
          simp [utMat] <;>
          first | linear_combination a' * hchar2 | linear_combination b' * hchar2 | linear_combination (c' + a' * b') * hchar2)).symm
      change QuotientGroup.mk ((utMat a' b' c')⁻¹ * utMat a b c * utMat a' b' c') = QuotientGroup.mk (utMat a b (c + a' * b + a * b'))
      rw [hinv, hutMat_mul, hutMat_mul]; congr 1; apply Subtype.ext; ext i j
      rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;>
        simp [utMat] <;>
        first | linear_combination a' * hchar2 | linear_combination b' * hchar2 | linear_combination (c' + a' * b') * hchar2)
    have hmem_iff : ∀ x y z : K, eUT (x, y, z) ∈ Ept_UT ↔ y = 0 := fun x y z => by
      change utPSL x y z ∈ E_pt ↔ y = 0; constructor
      · rintro ⟨a0, c0, h⟩; exact (hutPSL_inj x y z a0 0 c0 h).2.1
      · rintro rfl; exact ⟨x, z, rfl⟩
    have hterm : ∀ a' b' c' : K,
        (if h : (eUT (a', b', c'))⁻¹ * eUT (a, b, c) * eUT (a', b', c') ∈ Ept_UT
         then (lamtilde ⟨(eUT (a', b', c'))⁻¹ * eUT (a, b, c) * eUT (a', b', c'), h⟩ : ℂ) else 0) =
        if b = 0 then (lamK (c + a * b') : ℂ) else 0 := fun a' b' c' => by
      rw [hconj a' b' c']
      by_cases hb : b = 0
      · subst hb; have hm : eUT (a, 0, c + a' * 0 + a * b') ∈ Ept_UT := (hmem_iff _ _ _).mpr rfl
        rw [dif_pos hm, if_pos rfl]
        change (lamK (eUT.symm (eUT (a, 0, c + a' * 0 + a * b'))).2.2 : ℂ) = (lamK (c + a * b') : ℂ)
        rw [eUT.symm_apply_apply]; simp
      · have hnm : eUT (a, b, c + a' * b + a * b') ∉ Ept_UT := fun h => hb ((hmem_iff _ _ _).mp h)
        rw [dif_neg hnm, if_neg hb]
    simp_rw [hterm]
    by_cases hb : b = 0
    · subst hb; simp only [↓reduceIte, and_true]
      by_cases ha : a = 0
      · subst ha; simp only [zero_mul, add_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ, hK_fcard, nsmul_eq_mul]
        norm_num; ring
      · rw [if_neg ha]
        have hsum_b' : ∑ b' : K, (lamK (c + a * b') : ℂ) = 0 := by
          let σ : K ≃ K := Equiv.trans (Equiv.mulLeft₀ a ha) (Equiv.addLeft c)
          exact (Fintype.sum_equiv σ (fun b' => (lamK (c + a * b') : ℂ)) (fun t => (lamK t : ℂ)) (fun _ => rfl)).trans hlamK_sum
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hsum_b', mul_zero]
    · simp [hb]
  have hinner_eq1 : charInner χUT ρ = 1 := by
    letI : Fintype UT := Fintype.ofFinite UT
    unfold charInner
    rw [hUT_card, ← Fintype.sum_equiv eUT _ _ (fun _ => rfl)]
    simp_rw [Fintype.sum_prod_type]
    have hinv_eUT : ∀ a b c : K, (eUT (a, b, c))⁻¹ = eUT (a, b, c + a * b) := fun a b c => Subtype.ext (by
      symm; apply eq_inv_of_mul_eq_one_left
      change QuotientGroup.mk (utMat a b (c + a * b) * utMat a b c) = 1
      rw [hutMat_mul]; have h1 : utMat (a + a) (b + b) (c + a * b + c + a * b) = 1 := Subtype.ext (by
        ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;>
          simp [utMat] <;>
          first | linear_combination a * hchar2 | linear_combination b * hchar2 | linear_combination (c + a * b) * hchar2)
      rw [h1, QuotientGroup.mk_one])
    simp_rw [hinv_eUT, hρ_eval]
    rw [Finset.sum_eq_single (0 : K)]
    · rw [Finset.sum_eq_single (0 : K)]
      · simp only [↓reduceIte, and_self, zero_mul, add_zero]
        have hsum_c : ∑ c : K, χUT (eUT (0, 0, c)) * (4 * (lamK c : ℂ)) = 64 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
          have h0 : χUT (eUT (0, 0, 0)) = 20 := by
            have h1 : eUT (0, 0, 0) = 1 := Subtype.ext (by
              have : utMat 0 0 0 = 1 := Subtype.ext (by ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp [utMat])
              change QuotientGroup.mk (utMat 0 0 0) = 1; rw [this, QuotientGroup.mk_one])
            change χ (ιUT (eUT (0, 0, 0))) = 20; rw [h1, map_one]; exact hχ_1
          have hnz : ∀ c ∈ Finset.univ.erase (0 : K), χUT (eUT (0, 0, c)) * (4 * (lamK c : ℂ)) = 16 * (lamK c : ℂ) := fun c hc => by
            have hχc : χUT (eUT (0, 0, c)) = 4 := hχ_Z c (Finset.mem_erase.mp hc).1
            rw [hχc]; ring
          rw [h0, show (lamK 0 : ℂ) = 1 by simp [lamK], Finset.sum_congr rfl hnz, ← Finset.mul_sum]
          have hsum_er : ∑ c ∈ Finset.univ.erase (0 : K), (lamK c : ℂ) = -1 := by
            have h := Finset.add_sum_erase Finset.univ (fun c : K => (lamK c : ℂ)) (Finset.mem_univ 0)
            rw [hlamK_sum, show (lamK 0 : ℂ) = 1 by simp [lamK]] at h; linear_combination h
          rw [hsum_er]; norm_num
        rw [hsum_c]; norm_num
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinner_even : ∃ m : ℤ, charInner χUT ρ = (2 * m : ℂ) := by
    rw [hχUT_eq]
    have hlin : charInner ((k : ℂ) • trivChar UT + αUT + (2 : ℂ) • βUT) ρ =
        (k : ℂ) * charInner (trivChar UT) ρ + charInner αUT ρ + (2 : ℂ) * charInner βUT ρ := by
      unfold charInner; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]; ring
    rw [hlin]
    have htriv : charInner (trivChar UT) ρ = 0 := by
      rw [charInner_indChar_right_34 Ept_UT (trivChar UT) (fun _ _ => rfl)]
      unfold charInner resChar trivChar LinearChar.toFunC
      have hne : lamtilde ≠ 1 := fun h1 => by
        have hv := DFunLike.congr_fun h1 ⟨eUT (0, 0, bK i0), ⟨0, bK i0, rfl⟩⟩
        change lamK (eUT.symm (eUT (0, 0, bK i0))).2.2 = 1 at hv
        rw [eUT.symm_apply_apply] at hv
        have : lamK (bK i0) = -1 := by simp [lamK, bK.repr_self]
        rw [this] at hv; exact (by norm_num : (-1 : ℂ) ≠ 1) (congr_arg Units.val hv)
      obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Ept_UT, lamtilde u₀ ≠ 1 := by
        by_contra hall; push Not at hall; exact hne (MonoidHom.ext hall)
      have hsum0 : ∑ u : Ept_UT, (1 : ℂ) * (lamtilde u⁻¹ : ℂ) = 0 := by
        have hshift : (lamtilde u₀⁻¹ : ℂ) * ∑ u : Ept_UT, (lamtilde u⁻¹ : ℂ) = ∑ u : Ept_UT, (lamtilde u⁻¹ : ℂ) := by
          rw [Finset.mul_sum]; simp_rw [← Units.val_mul, ← map_mul, ← mul_inv_rev]
          exact Fintype.sum_equiv (Equiv.mulRight u₀) _ _ (fun _ => rfl)
        have hne0 : (lamtilde u₀⁻¹ : ℂ) - 1 ≠ 0 := fun h0 => hu₀ (by
          have h1 : lamtilde u₀⁻¹ = 1 := Units.ext (sub_eq_zero.mp h0)
          rwa [map_inv, inv_eq_one] at h1)
        simpa using (mul_eq_zero.mp (show ((lamtilde u₀⁻¹ : ℂ) - 1) * ∑ u : Ept_UT, (lamtilde u⁻¹ : ℂ) = 0 by linear_combination hshift)).resolve_left hne0
      simp only [Pi.one_apply]
      exact mul_eq_zero_of_right _ (by convert hsum0)
    have hβ_int : ∃ m₁ : ℤ, charInner βUT ρ = (m₁ : ℂ) := by
      have hβ_class : ∀ g x : UT, βUT (g * x * g⁻¹) = βUT x := by
        refine AddSubgroup.closure_induction (p := fun f _ => ∀ g x : UT, f (g * x * g⁻¹) = f x) ?_ ?_ ?_ ?_ hβUT_char
        · rintro _ ⟨d, σ, rfl⟩ g x; unfold Representation.character
          rw [map_mul σ, map_mul σ, LinearMap.trace_mul_cycle, ← map_mul σ, inv_mul_cancel, map_one, one_mul]
        · intro _ _; rfl
        · intro f₁ f₂ _ _ h1 h2 g x; simp [h1 g x, h2 g x]
        · intro f₁ _ h1 g x; simp [h1 g x]
      rw [charInner_indChar_right_34 Ept_UT βUT hβ_class]
      have hres_char : resChar Ept_UT βUT ∈ charRing Ept_UT := by
        refine AddSubgroup.closure_induction (p := fun f _ => resChar Ept_UT f ∈ charRing Ept_UT) ?_ ?_ ?_ ?_ hβUT_char
        · rintro _ ⟨d, σ, rfl⟩; exact AddSubgroup.subset_closure ⟨d, σ.comp Ept_UT.subtype, rfl⟩
        · exact (charRing Ept_UT).zero_mem
        · intro f₁ f₂ _ _ h1 h2; exact (charRing Ept_UT).add_mem h1 h2
        · intro f₁ _ h1; exact (charRing Ept_UT).neg_mem h1
      exact charInner_mem_int_abelian_34 lamtilde (resChar Ept_UT βUT) hres_char
    have hα_even : ∃ m₂ : ℤ, charInner αUT ρ = (2 * m₂ : ℂ) := by
      refine AddSubgroup.closure_induction (p := fun f _ => ∃ m₂ : ℤ, charInner f ρ = (2 * m₂ : ℂ)) ?_ ?_ ?_ ?_ hαUT_cyc
      · rintro _ ⟨C, _, μ, rfl⟩
        have hρ_class : ∀ g x : UT, ρ (g * x * g⁻¹) = ρ x := fun g x => by
          letI : Fintype UT := Fintype.ofFinite UT
          unfold ρ indChar; congr 1
          let σ : UT ≃ UT := Equiv.mulLeft g
          refine (Fintype.sum_equiv σ _ _ fun h => ?_).symm
          have h1 : (σ h)⁻¹ * (g * x * g⁻¹) * σ h = h⁻¹ * x * h := by
            change (g * h)⁻¹ * (g * x * g⁻¹) * (g * h) = h⁻¹ * x * h; group
          simp only [h1]
        have hswap : charInner (indChar C μ.toFunC) ρ = charInner μ.toFunC (resChar C ρ) := by
          letI : Fintype UT := Fintype.ofFinite UT
          letI : Fintype C := Fintype.ofFinite C
          unfold charInner indChar resChar
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hinner : ∀ g : UT,
              ∑ x : UT, (Nat.card UT : ℂ)⁻¹ * (((Nat.card C : ℂ)⁻¹ * if h : g⁻¹ * x * g ∈ C then μ.toFunC ⟨g⁻¹ * x * g, h⟩ else 0) * ρ x⁻¹) =
              (Nat.card UT : ℂ)⁻¹ * ((Nat.card C : ℂ)⁻¹ * ∑ y : C, μ.toFunC y * ρ y.1⁻¹) := fun g => by
            let σ : UT ≃ UT := ⟨fun w => g * w * g⁻¹, fun x => g⁻¹ * x * g, fun w => by group, fun x => by group⟩
            rw [← Fintype.sum_equiv σ _ _ (fun _ => rfl)]
            have hrew : ∀ w : UT,
                (Nat.card UT : ℂ)⁻¹ * (((Nat.card C : ℂ)⁻¹ * if h : g⁻¹ * (g * w * g⁻¹) * g ∈ C then μ.toFunC ⟨g⁻¹ * (g * w * g⁻¹) * g, h⟩ else 0) * ρ (g * w * g⁻¹)⁻¹) =
                (Nat.card UT : ℂ)⁻¹ * ((Nat.card C : ℂ)⁻¹ * if h : w ∈ C then μ.toFunC ⟨w, h⟩ * ρ w⁻¹ else 0) := fun w => by
              have h1 : g⁻¹ * (g * w * g⁻¹) * g = w := by group
              have h2 : (g * w * g⁻¹)⁻¹ = g * w⁻¹ * g⁻¹ := by group
              rw [h1, h2, hρ_class g w⁻¹]; split_ifs <;> ring
            trans ∑ w : UT, (Nat.card UT : ℂ)⁻¹ * ((Nat.card C : ℂ)⁻¹ * if h : w ∈ C then μ.toFunC ⟨w, h⟩ * ρ w⁻¹ else 0)
            · exact Finset.sum_congr rfl fun w _ => hrew w
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            congr 2
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ C)))
              (fun w _ hw => dif_neg (by simpa using hw))]
            exact Finset.sum_bij (fun w hw => (⟨w, (Finset.mem_filter.mp hw).2⟩ : C))
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
              (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
              (fun w hw => dif_pos (Finset.mem_filter.mp hw).2)
          simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hne : (Nat.card UT : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
          rw [← Nat.card_eq_fintype_card, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, Finset.mul_sum]; rfl
        rw [hswap]
        let ZUT : Subgroup UT :=
          { carrier := {u | (eUT.symm u).1 = 0 ∧ (eUT.symm u).2.1 = 0}
            one_mem' := by
              have h0 : eUT (0, 0, 0) = 1 := Subtype.ext (by
                have : utMat 0 0 0 = 1 := Subtype.ext (by ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp [utMat])
                change QuotientGroup.mk (utMat 0 0 0) = 1; rw [this, QuotientGroup.mk_one])
              change (eUT.symm 1).1 = 0 ∧ (eUT.symm 1).2.1 = 0
              rw [← h0, eUT.symm_apply_apply]; exact ⟨rfl, rfl⟩
            mul_mem' := fun {x y} ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => by
              have hx : x = eUT (0, 0, (eUT.symm x).2.2) := by
                conv_lhs => rw [← eUT.apply_symm_apply x]
                congr 1; exact Prod.ext hx1 (Prod.ext hx2 rfl)
              have hy : y = eUT (0, 0, (eUT.symm y).2.2) := by
                conv_lhs => rw [← eUT.apply_symm_apply y]
                congr 1; exact Prod.ext hy1 (Prod.ext hy2 rfl)
              have hxy : x * y = eUT (0, 0, (eUT.symm x).2.2 + (eUT.symm y).2.2) := Subtype.ext (by
                conv_lhs => rw [hx, hy]
                change QuotientGroup.mk (utMat 0 0 (eUT.symm x).2.2) * QuotientGroup.mk (utMat 0 0 (eUT.symm y).2.2) =
                  QuotientGroup.mk (utMat 0 0 ((eUT.symm x).2.2 + (eUT.symm y).2.2))
                rw [← QuotientGroup.mk_mul, hutMat_mul, add_zero, mul_zero, add_zero])
              change (eUT.symm (x * y)).1 = 0 ∧ (eUT.symm (x * y)).2.1 = 0
              rw [hxy, eUT.symm_apply_apply]; exact ⟨rfl, rfl⟩
            inv_mem' := fun {x} ⟨hx1, hx2⟩ => by
              have hx : x = eUT (0, 0, (eUT.symm x).2.2) := by
                conv_lhs => rw [← eUT.apply_symm_apply x]
                congr 1; exact Prod.ext hx1 (Prod.ext hx2 rfl)
              have hxi : x⁻¹ = x := (eq_inv_of_mul_eq_one_left (Subtype.ext (by
                rw [hx]
                change QuotientGroup.mk (utMat 0 0 (eUT.symm x).2.2) * QuotientGroup.mk (utMat 0 0 (eUT.symm x).2.2) = 1
                rw [← QuotientGroup.mk_mul, ← sq, hutMat_sq, mul_zero]
                have : utMat 0 0 0 = 1 := Subtype.ext (by ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp [utMat])
                rw [this, QuotientGroup.mk_one]))).symm
              change (eUT.symm x⁻¹).1 = 0 ∧ (eUT.symm x⁻¹).2.1 = 0
              rw [hxi]; exact ⟨hx1, hx2⟩ }
        have hsq_in_Z : ∀ u : UT, u ^ 2 ∈ ZUT := fun u => by
          set q := eUT.symm u
          have hu : u = eUT q := (eUT.apply_symm_apply u).symm
          have h2 : u ^ 2 = eUT (0, 0, q.1 * q.2.1) := Subtype.ext (by
            rw [hu]; change QuotientGroup.mk (utMat q.1 q.2.1 q.2.2) ^ 2 = QuotientGroup.mk (utMat 0 0 (q.1 * q.2.1))
            rw [← QuotientGroup.mk_pow, hutMat_sq])
          rw [h2]; change (eUT.symm (eUT (0, 0, q.1 * q.2.1))).1 = 0 ∧ _; rw [eUT.symm_apply_apply]; exact ⟨rfl, rfl⟩
        let CZ : Subgroup C := ZUT.subgroupOf C
        have hρ_on_C : ∀ y : C, resChar C ρ y⁻¹ = if y ∈ CZ then 4 * (lamK (eUT.symm y.1).2.2 : ℂ) else 0 := fun y => by
          set q := eUT.symm y.1
          have hy : y.1 = eUT q := (eUT.apply_symm_apply y.1).symm
          have hyi : y.1⁻¹ = eUT (q.1, q.2.1, q.2.2 + q.1 * q.2.1) := Subtype.ext (by
            symm; apply eq_inv_of_mul_eq_one_left; rw [hy]
            change QuotientGroup.mk (utMat q.1 q.2.1 (q.2.2 + q.1 * q.2.1) * utMat q.1 q.2.1 q.2.2) = 1
            rw [hutMat_mul]; have h1 : utMat (q.1 + q.1) (q.2.1 + q.2.1) (q.2.2 + q.1 * q.2.1 + q.2.2 + q.1 * q.2.1) = 1 := Subtype.ext (by
              ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;>
                simp [utMat] <;>
                first | linear_combination q.1 * hchar2 | linear_combination q.2.1 * hchar2 | linear_combination (q.2.2 + q.1 * q.2.1) * hchar2)
            rw [h1, QuotientGroup.mk_one])
          change ρ y.1⁻¹ = _; rw [hyi, hρ_eval]
          by_cases hyZ : y ∈ CZ
          · have h1 : q.1 = 0 ∧ q.2.1 = 0 := hyZ
            rw [if_pos h1, if_pos hyZ, h1.1, zero_mul, add_zero]
          · have h1 : ¬ (q.1 = 0 ∧ q.2.1 = 0) := hyZ
            rw [if_neg h1, if_neg hyZ]
        have hidx_12 : CZ.index = 1 ∨ CZ.index = 2 := by
          haveI : CZ.Normal := Subgroup.normal_of_comm _
          have hq_exp2 : ∀ z : C ⧸ CZ, z ^ 2 = 1 := fun z => by
            obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
            rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hsq_in_Z y.1
          have hq_cyc : IsCyclic (C ⧸ CZ) := isCyclic_of_surjective (QuotientGroup.mk' CZ) (QuotientGroup.mk'_surjective CZ)
          obtain ⟨g0, hg0⟩ := hq_cyc.exists_generator
          have hd := orderOf_dvd_of_pow_eq_one (hq_exp2 g0)
          rw [orderOf_eq_card_of_forall_mem_zpowers hg0, ← Subgroup.index_eq_card] at hd
          rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2; exact Or.inl h1; exact Or.inr h2
        let lamCZ : LinearChar CZ :=
          { toFun := fun z => lamK (eUT.symm z.1.1).2.2
            map_one' := by
              have h0 : eUT (0, 0, 0) = 1 := Subtype.ext (by
                have : utMat 0 0 0 = 1 := Subtype.ext (by ext i j; rcases fin3_cases_34 i with rfl | rfl | rfl <;> rcases fin3_cases_34 j with rfl | rfl | rfl <;> simp [utMat])
                change QuotientGroup.mk (utMat 0 0 0) = 1; rw [this, QuotientGroup.mk_one])
              change lamK (eUT.symm 1).2.2 = 1; rw [← h0, eUT.symm_apply_apply]; simp [lamK]
            map_mul' := fun a b => by
              have ha := a.2; have hb := b.2
              have ha_eq : a.1.1 = eUT (0, 0, (eUT.symm a.1.1).2.2) := by
                conv_lhs => rw [← eUT.apply_symm_apply a.1.1]
                congr 1; exact Prod.ext ha.1 (Prod.ext ha.2 rfl)
              have hb_eq : b.1.1 = eUT (0, 0, (eUT.symm b.1.1).2.2) := by
                conv_lhs => rw [← eUT.apply_symm_apply b.1.1]
                congr 1; exact Prod.ext hb.1 (Prod.ext hb.2 rfl)
              have hab : a.1.1 * b.1.1 = eUT (0, 0, (eUT.symm a.1.1).2.2 + (eUT.symm b.1.1).2.2) := Subtype.ext (by
                conv_lhs => rw [ha_eq, hb_eq]
                change QuotientGroup.mk (utMat 0 0 (eUT.symm a.1.1).2.2) * QuotientGroup.mk (utMat 0 0 (eUT.symm b.1.1).2.2) =
                  QuotientGroup.mk (utMat 0 0 ((eUT.symm a.1.1).2.2 + (eUT.symm b.1.1).2.2))
                rw [← QuotientGroup.mk_mul, hutMat_mul, add_zero, mul_zero, add_zero])
              change lamK (eUT.symm (a.1.1 * b.1.1)).2.2 = _; rw [hab, eUT.symm_apply_apply, hlamK_add] }
        letI : Fintype C := Fintype.ofFinite C
        letI : Fintype CZ := Fintype.ofFinite CZ
        unfold charInner LinearChar.toFunC
        simp_rw [hρ_on_C]
        have hsum_CZ : ∑ y : C, (μ y : ℂ) * (if y ∈ CZ then 4 * (lamK (eUT.symm y.1).2.2 : ℂ) else 0) =
            4 * ∑ z : CZ, ((μ.comp CZ.subtype * lamCZ) z : ℂ) := by
          rw [Finset.mul_sum]
          have hrew : ∀ y : C, (μ y : ℂ) * (if y ∈ CZ then 4 * (lamK (eUT.symm y.1).2.2 : ℂ) else 0) =
              if y ∈ CZ then 4 * ((μ y : ℂ) * (lamK (eUT.symm y.1).2.2 : ℂ)) else 0 := fun y => by split_ifs <;> ring
          simp_rw [hrew, ← Finset.sum_filter]
          refine Finset.sum_bij (fun y hy => (⟨y, (Finset.mem_filter.mp hy).2⟩ : CZ))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
            (fun z _ => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩)
            (fun _ _ => by simp [lamCZ])
        rw [hsum_CZ]
        by_cases htriv_ch : μ.comp CZ.subtype * lamCZ = 1
        · have hsum_val : ∑ z : CZ, ((μ.comp CZ.subtype * lamCZ) z : ℂ) = (Nat.card CZ : ℂ) := by
            simp [htriv_ch, ← Nat.card_eq_fintype_card]
          rw [hsum_val]
          have hm := Subgroup.card_mul_index CZ
          have hC_ne : (Nat.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
          rcases hidx_12 with h1 | h2
          · refine ⟨2, ?_⟩; rw [h1, mul_one] at hm; rw [hm]; field_simp [hC_ne]; ring
          · refine ⟨1, ?_⟩; rw [h2] at hm; rw [← hm]; push_cast
            have hCZ_ne : (Nat.card CZ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
            field_simp [hCZ_ne]; ring
        · obtain ⟨z0, hz0⟩ : ∃ z0 : CZ, (μ.comp CZ.subtype * lamCZ) z0 ≠ 1 := by
            by_contra hall; push Not at hall; exact htriv_ch (MonoidHom.ext hall)
          have hsum0 : ∑ z : CZ, ((μ.comp CZ.subtype * lamCZ) z : ℂ) = 0 := by
            have hshift : ((μ.comp CZ.subtype * lamCZ) z0 : ℂ) * ∑ z : CZ, ((μ.comp CZ.subtype * lamCZ) z : ℂ) =
                ∑ z : CZ, ((μ.comp CZ.subtype * lamCZ) z : ℂ) := by
              rw [Finset.mul_sum]; simp_rw [← Units.val_mul, ← map_mul]
              exact Fintype.sum_equiv (Equiv.mulLeft z0) _ _ (fun _ => rfl)
            have hne0 : ((μ.comp CZ.subtype * lamCZ) z0 : ℂ) - 1 ≠ 0 := fun h0 => hz0 (Units.ext (sub_eq_zero.mp h0))
            exact (mul_eq_zero.mp (by linear_combination hshift)).resolve_left hne0
          exact ⟨0, by rw [hsum0]; simp⟩
      · exact ⟨0, by unfold charInner; simp⟩
      · rintro f₁ f₂ _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
        refine ⟨m₁ + m₂, ?_⟩
        have hadd : charInner (f₁ + f₂) ρ = charInner f₁ ρ + charInner f₂ ρ := by
          unfold charInner; simp [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
        rw [hadd, hm₁, hm₂]; push_cast; ring
      · rintro f₁ _ ⟨m₁, hm₁⟩
        refine ⟨-m₁, ?_⟩
        have hneg : charInner (-f₁) ρ = -charInner f₁ ρ := by
          unfold charInner; simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
        rw [hneg, hm₁]; push_cast; ring
    obtain ⟨m₁, hm₁⟩ := hβ_int
    obtain ⟨m₂, hm₂⟩ := hα_even
    exact ⟨m₂ + m₁, by rw [htriv, hm₁, hm₂]; push_cast; ring⟩
  obtain ⟨m, hm⟩ := hinner_even
  rw [hinner_eq1] at hm
  have hm_int : (1 : ℤ) = 2 * m := by exact_mod_cast hm
  omega

end Rukolaine.Proofs
