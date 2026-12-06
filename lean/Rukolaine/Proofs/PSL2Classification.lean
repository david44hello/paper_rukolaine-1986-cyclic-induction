/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Rukolaine.Defs.ExternalHypotheses
public import Rukolaine.Proofs.SL2Sufficiency
public import Rukolaine.Proofs.SolvableProp35
public import Rukolaine.Proofs.ThinAndRadicalBasics

/-!
# Classification of `PSL_2(q) ≤ G ≤ PΓL_2(q)` (Proposition 4.4, Remark 1.4, CFSG-free)

This module proves (100% CFSG-free):
1. Exact cardinalities and Condition `(F)` for `PGL_2(K)` and `PSL_2(K)` over any finite field `K`,
   plus cyclicity of all odd nondefining Sylow subgroups.
2. Defining Sylow-`p` and Sylow-`2` structure of `PSL_2(q)` and `PGL_2(q)`, yielding:
   - `hasPropertyR_PGL2_field`: `HasPropertyR (PGL(2, GaloisField p f))` for all `p^f ≥ 4`,
   - `hasPropertyR_PSL2_field_iff`: `HasPropertyR (PSL(2, GaloisField p f)) ↔ p = 2 ∨ (p ≠ 2 ∧ f ≤ 2)`,
   - `example_PGL2_27_vs_PSL2_27_proved`: `HasPropertyR (PGL(2, GaloisField 3 3)) ∧ ¬ HasPropertyR (PSL(2, GaloisField 3 3))`.
3. Complete decision for all field-automorphism overgroups `PSL_2(q) ≤ G ≤ PΓL_2(q)` (Proposition 4.4).
4. Classical isomorphisms and `S_n` / `A_n` thresholds (Remark 1.4).
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical

namespace Rukolaine.Proofs

private lemma fin2_cases_p (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Any group injecting into a cyclic group is cyclic. -/
private lemma isCyclic_of_injective_hom_pgl2 {G1 G2 : Type*} [Group G1] [Group G2]
    (hG2 : IsCyclic G2) (f : G1 →* G2) (hf : Function.Injective f) : IsCyclic G1 := by
  haveI : IsCyclic G2 := hG2
  have hR : IsCyclic f.range := inferInstance
  obtain ⟨g0, hg0⟩ := hR.exists_generator
  obtain ⟨p0, hp0⟩ := f.rangeRestrict_surjective g0
  refine ⟨p0, fun y => ?_⟩
  rcases hg0 (f.rangeRestrict y) with ⟨k, hk⟩
  exact ⟨k, hf (by
    have h1 : f.rangeRestrict (p0 ^ k) = f.rangeRestrict y := by rw [map_zpow, hp0]; exact hk
    exact congr_arg Subtype.val h1)⟩

/-! ## Section 1: Universal `2×2` Centralizers, Condition `(F)`, and Orders over Any Finite Field -/

/-- The center of `GL(2, K)` consists precisely of the nonzero scalar matrices. -/
lemma gl2_center_eq_scalar {K : Type*} [Field K]
    (A : Matrix.GeneralLinearGroup (Fin 2) K)
    (hA : A ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K)) :
    ∃ c : Kˣ, A = Units.map (Matrix.scalar (Fin 2)).toMonoidHom c := by
  rw [Subgroup.mem_center_iff] at hA
  let E01 : Matrix.GeneralLinearGroup (Fin 2) K :=
    ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]],
      by ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let E10 : Matrix.GeneralLinearGroup (Fin 2) K :=
    ⟨Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![1, 0], ![-1, 1]],
      by ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have h1 := congr_arg Units.val (hA E01)
  have h2 := congr_arg Units.val (hA E10)
  have h10 : A.1 1 0 = 0 := by
    have := congr_fun (congr_fun h1 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
  have h01 : A.1 0 1 = 0 := by
    have := congr_fun (congr_fun h2 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
  have hdiag : A.1 0 0 = A.1 1 1 := by
    have := congr_fun (congr_fun h1 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; exact this.symm
  have hne0 : A.1 0 0 ≠ 0 := fun h0 => by
    have hdet0 : A.1.det = 0 := by rw [Matrix.det_fin_two, h0, h01, h10]; simp
    exact (Matrix.GeneralLinearGroup.det A).ne_zero hdet0
  refine ⟨Units.mk0 (A.1 0 0) hne0, Units.ext ?_⟩
  ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
    simp [Matrix.scalar_apply, h01, h10, hdiag]

/-- Exact cardinality of `SL(2, K)` for any finite field `K`: `|SL(2, K)| = q * (q^2 - 1)` where `q = |K|`. -/
lemma card_SL2_field (K : Type*) [Field K] [Finite K] :
    Nat.card (SL(2, K)) = Nat.card K * ((Nat.card K) ^ 2 - 1) := by
  let _ : Fintype K := Fintype.ofFinite K
  let q := Fintype.card K
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  let NZ := {v : K × K // v ≠ (0, 0)}
  let col0 : SL(2, K) → NZ := fun M =>
    ⟨(M.1 0 0, M.1 1 0), fun h => by
      have hdet := M.2
      have h00 : M.1 0 0 = 0 := congr_arg Prod.fst h
      have h10 : M.1 1 0 = 0 := congr_arg Prod.snd h
      rw [Matrix.det_fin_two, h00, h10] at hdet; simp at hdet⟩
  have hfib : ∀ v : NZ, (Finset.univ.filter fun M : SL(2, K) => col0 M = v).card = q := fun v => by
    have hex : ∃ M0 : SL(2, K), col0 M0 = v := by
      by_cases h0 : v.1.1 ≠ 0
      · exact ⟨⟨Matrix.of ![![v.1.1, 0], ![v.1.2, (v.1.1)⁻¹]], by rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ h0]⟩,
          Subtype.ext rfl⟩
      · push Not at h0
        have h1 : v.1.2 ≠ 0 := fun h1 => v.2 (Prod.ext h0 h1)
        exact ⟨⟨Matrix.of ![![0, -(v.1.2)⁻¹], ![v.1.2, 0]], by rw [Matrix.det_fin_two]; simp [inv_mul_cancel₀ h1]⟩,
          Subtype.ext (Prod.ext h0.symm rfl)⟩
    obtain ⟨M0, hM0⟩ := hex
    let f : K → SL(2, K) := fun t =>
      M0 * ⟨Matrix.of ![![1, t], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
    have hf_inj : Function.Injective f := fun t₁ t₂ h => by
      have h1 : (⟨Matrix.of ![![1, t₁], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩ : SL(2, K)) =
          ⟨Matrix.of ![![1, t₂], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩ := mul_left_cancel (a := M0) h
      have h2 := congr_fun (congr_fun (congr_arg Subtype.val h1) 0) 1
      simpa using h2
    have hEq : (Finset.univ.filter fun M : SL(2, K) => col0 M = v) = Finset.univ.image f := by
      ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hM
        let U : SL(2, K) := M0⁻¹ * M
        have hU_col : U.1 0 0 = 1 ∧ U.1 1 0 = 0 := by
          have hcol : ∀ i : Fin 2, M.1 i 0 = M0.1 i 0 := fun i => by
            have hEq' : col0 M = col0 M0 := hM.trans hM0.symm
            rcases fin2_cases_p i with rfl | rfl
            · exact congr_arg (fun z : NZ => z.1.1) hEq'
            · exact congr_arg (fun z : NZ => z.1.2) hEq'
          have hinv : M0⁻¹.1 * M0.1 = 1 := congr_arg Subtype.val (inv_mul_cancel M0)
          constructor
          · change (M0⁻¹.1 * M.1) 0 0 = 1; rw [Matrix.mul_apply]; simp_rw [hcol]
            have h00 := congr_fun (congr_fun hinv 0) 0; rw [Matrix.mul_apply] at h00; simpa using h00
          · change (M0⁻¹.1 * M.1) 1 0 = 0; rw [Matrix.mul_apply]; simp_rw [hcol]
            have h10 := congr_fun (congr_fun hinv 1) 0; rw [Matrix.mul_apply] at h10; simpa using h10
        have hU11 : U.1 1 1 = 1 := by
          have hdet := U.2; rw [Matrix.det_fin_two, hU_col.1, hU_col.2] at hdet; simpa using hdet
        refine ⟨U.1 0 1, ?_⟩
        have hUeq : U = ⟨Matrix.of ![![1, U.1 0 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩ := by
          apply Subtype.ext; ext i j
          rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
            simp [hU_col.1, hU_col.2, hU11]
        show M0 * _ = M; rw [← hUeq]; dsimp only [U]; group
      · rintro ⟨t, rfl⟩
        rw [← hM0]; apply Subtype.ext; apply Prod.ext
        · change (M0.1 * Matrix.of ![![1, t], ![0, 1]]) 0 0 = M0.1 0 0; simp [Matrix.mul_apply, Fin.sum_univ_two]
        · change (M0.1 * Matrix.of ![![1, t], ![0, 1]]) 1 0 = M0.1 1 0; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hEq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
  have hNZ : Fintype.card NZ = q ^ 2 - 1 := by
    have h1 := Fintype.card_subtype_compl (fun v : K × K => v = (0, 0))
    rw [Fintype.card_subtype_eq, Fintype.card_prod, ← sq] at h1; exact h1
  let _ : Fintype (SL(2, K)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsum : (Finset.univ : Finset (SL(2, K))).card =
      ∑ v : NZ, (Finset.univ.filter fun M : SL(2, K) => col0 M = v).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext M; simp
    · intro v₁ _ v₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro M h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [Finset.card_univ] at hsum
  rw [hsum]
  calc ∑ v : NZ, (Finset.univ.filter (fun M : SL(2, K) => col0 M = v)).card
      = ∑ _v : NZ, Fintype.card K := Finset.sum_congr rfl fun v _ => by convert hfib v
    _ = Fintype.card K * (Fintype.card K ^ 2 - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hNZ, mul_comm]

/-- Exact cardinality of `PGL(2, K)` for any finite field `K`: `|PGL(2, K)| = q * (q^2 - 1)`. -/
lemma card_PGL2_field (K : Type*) [Field K] [Finite K] :
    Nat.card (PGL(2, K)) = Nat.card K * ((Nat.card K) ^ 2 - 1) := by
  let _ : Fintype K := Fintype.ofFinite K
  have hcu : Nat.card Kˣ = Nat.card K - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  have hcu_pos : 0 < Nat.card Kˣ := Nat.card_pos
  have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin 2) K) = Nat.card Kˣ * (Nat.card K * ((Nat.card K) ^ 2 - 1)) := by
    let detHom := Matrix.GeneralLinearGroup.det (n := Fin 2) (R := K)
    have hdet_surj : Function.Surjective detHom := fun c =>
      ⟨⟨Matrix.of ![![(c : K), 0], ![0, 1]], Matrix.of ![![(c⁻¹ : K), 0], ![0, 1]],
        by ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ c.ne_zero],
        by ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ c.ne_zero]⟩,
       Units.ext (by simp [detHom, Matrix.det_fin_two])⟩
    have hker : Nat.card detHom.ker = Nat.card K * ((Nat.card K) ^ 2 - 1) := by
      let eSL : SL(2, K) ≃* detHom.ker :=
        { toFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, Units.ext A.2⟩
          invFun := fun A => ⟨A.1.1, congr_arg Units.val A.2⟩
          left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => Subtype.ext (Units.ext rfl),
          map_mul' := fun _ _ => Subtype.ext (Units.ext rfl) }
      rw [← Nat.card_congr eSL.toEquiv, card_SL2_field K]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup detHom.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detHom hdet_surj).toEquiv, hker] at h1
    exact h1
  have hZ : Nat.card (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K)) = Nat.card Kˣ := by
    let φ : Kˣ →* Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K) :=
      { toFun := fun c => ⟨Units.map (Matrix.scalar (Fin 2)).toMonoidHom c, Subgroup.mem_center_iff.mpr fun B =>
          Units.ext (by ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, mul_comm])⟩
        map_one' := Subtype.ext (map_one _), map_mul' := fun a b => Subtype.ext (map_mul _ a b) }
    have hφ_inj : Function.Injective φ := fun a b h => Units.ext (by
      have := congr_fun (congr_fun (congr_arg (fun z => z.1.1) h) 0) 0; simpa [φ, Matrix.scalar_apply] using this)
    have hφ_surj : Function.Surjective φ := fun ⟨A, hA⟩ => by
      obtain ⟨c, hc⟩ := gl2_center_eq_scalar A hA; exact ⟨c, Subtype.ext hc.symm⟩
    exact (Nat.card_congr (MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).toEquiv).symm
  unfold Matrix.ProjGenLinGroup
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K))
  rw [hGL, hZ] at h1
  exact Nat.eq_of_mul_eq_mul_right hcu_pos (by linarith)

/-- Exact cardinality of `PSL(2, K)` for any finite field `K`:
- if `char K = 2`, `|PSL(2, K)| = q * (q^2 - 1)` and `PSL(2, K) ≃* PGL(2, K)`;
- if `char K ≠ 2`, `|PSL(2, K)| * 2 = q * (q^2 - 1)` and `[PGL(2, K) : toPGL(PSL(2, K))] = 2`. -/
lemma card_PSL2_field_even (K : Type*) [Field K] [Finite K] (hchar2 : (2 : K) = 0) :
    Nonempty (PSL(2, K) ≃* PGL(2, K)) ∧
    Nat.card (PSL(2, K)) = Nat.card K * ((Nat.card K) ^ 2 - 1) := by
  have hZ_bot : Subgroup.center (SL(2, K)) = ⊥ := by
    rw [eq_bot_iff]; intro A hA
    have hA_gl : Matrix.SpecialLinearGroup.toGL A ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K) := by
      rw [Subgroup.mem_center_iff]; intro B
      -- Use E01, E10 inside SL(2, K)!
      have hM := Subgroup.mem_center_iff.mp hA
      let E01 : SL(2, K) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
      let E10 : SL(2, K) := ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; simp⟩
      have h1 : E01.1 * A.1 = A.1 * E01.1 := congr_arg Subtype.val (hM E01)
      have h2 : E10.1 * A.1 = A.1 * E10.1 := congr_arg Subtype.val (hM E10)
      have h10 : A.1 1 0 = 0 := by have := congr_fun (congr_fun h1 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
      have h01 : A.1 0 1 = 0 := by have := congr_fun (congr_fun h2 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
      have hdiag : A.1 0 0 = A.1 1 1 := by
        have := congr_fun (congr_fun h1 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; linear_combination -this
      apply Units.ext; ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, hdiag, mul_comm]
    obtain ⟨c, hc⟩ := gl2_center_eq_scalar (Matrix.SpecialLinearGroup.toGL A) hA_gl
    have hc2 : (c : K) ^ 2 = 1 := by
      have hdet := A.2; have hA1 : A.1 = Matrix.scalar (Fin 2) (c : K) := congr_arg Units.val hc
      rw [hA1] at hdet; simpa [Matrix.det_fin_two, Matrix.scalar_apply, sq] using hdet
    have hc1 : (c : K) = 1 := by
      have hsub : ((c : K) - 1) ^ 2 = 0 := by
        have h2c : (2 : K) * (c : K) = 0 := by rw [hchar2, zero_mul]
        linear_combination hc2 - h2c + hchar2
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
    rw [Subgroup.mem_bot]; apply Subtype.ext
    have hA1 : A.1 = Matrix.scalar (Fin 2) (c : K) := congr_arg Units.val hc
    rw [hA1, hc1]; ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
      simp [Matrix.scalar_apply]
  have hPSL_card : Nat.card (PSL(2, K)) = Nat.card K * ((Nat.card K) ^ 2 - 1) := by
    rw [Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hZ_bot).trans QuotientGroup.quotientBot).toEquiv, card_SL2_field K]
  let φ := Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]; intro x hx
    induction x using QuotientGroup.induction_on with
    | H A =>
      have hA_cent : Matrix.SpecialLinearGroup.toGL A ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K) :=
        (QuotientGroup.eq_one_iff _).mp hx
      obtain ⟨c, hc⟩ := gl2_center_eq_scalar _ hA_cent
      have hc2 : (c : K) ^ 2 = 1 := by
        have hdet := A.2; have hA1 : A.1 = Matrix.scalar (Fin 2) (c : K) := congr_arg Units.val hc
        rw [hA1] at hdet; simpa [Matrix.det_fin_two, Matrix.scalar_apply, sq] using hdet
      have hc1 : (c : K) = 1 := by
        have h2c : (2 : K) * (c : K) = 0 := by rw [hchar2, zero_mul]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (show ((c : K) - 1) ^ 2 = 0 by linear_combination hc2 - h2c + hchar2))
      have hA1 : A = 1 := Subtype.ext (by
        have hM : A.1 = Matrix.scalar (Fin 2) (c : K) := congr_arg Units.val hc
        rw [hM, hc1]; ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
          simp [Matrix.scalar_apply])
      rw [hA1]; rfl
  exact ⟨⟨MulEquiv.ofBijective φ (bijective_of_injective_of_card_eq hφ_inj (hPSL_card.trans (card_PGL2_field K).symm))⟩, hPSL_card⟩

lemma card_PSL2_field_odd (K : Type*) [Field K] [Finite K] (hchar2 : (2 : K) ≠ 0) :
    2 * Nat.card (PSL(2, K)) = Nat.card K * ((Nat.card K) ^ 2 - 1) ∧
    Function.Injective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)) := by
  have hZ_card : Nat.card (Subgroup.center (SL(2, K))) = 2 := by
    have hchar : ∀ A : SL(2, K), A ∈ Subgroup.center (SL(2, K)) ↔ A = 1 ∨ A = -1 := fun A => by
      constructor
      · intro hA
        have hM := Subgroup.mem_center_iff.mp hA
        let E01 : SL(2, K) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
        let E10 : SL(2, K) := ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; simp⟩
        have h1 : E01.1 * A.1 = A.1 * E01.1 := congr_arg Subtype.val (hM E01)
        have h2 : E10.1 * A.1 = A.1 * E10.1 := congr_arg Subtype.val (hM E10)
        have h10 : A.1 1 0 = 0 := by have := congr_fun (congr_fun h1 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
        have h01 : A.1 0 1 = 0 := by have := congr_fun (congr_fun h2 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
        have hdiag : A.1 0 0 = A.1 1 1 := by
          have := congr_fun (congr_fun h1 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; linear_combination -this
        have hc2 : (A.1 0 0) ^ 2 = 1 := by
          have hdet := A.2; rw [Matrix.det_fin_two, h01, h10, ← hdiag] at hdet; linear_combination hdet
        rcases sq_eq_one_iff.mp hc2 with hc1 | hcm1
        · left; apply Subtype.ext; ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
            simp [h01, h10, ← hdiag, hc1]
        · right; apply Subtype.ext; ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
            simp [h01, h10, ← hdiag, hcm1]
      · rintro (rfl | rfl)
        · exact Subgroup.one_mem _
        · rw [Subgroup.mem_center_iff]; intro B; simp
    let f : Bool → Subgroup.center (SL(2, K)) := fun b =>
      if b then ⟨1, (hchar 1).mpr (Or.inl rfl)⟩ else ⟨-1, (hchar (-1)).mpr (Or.inr rfl)⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun a b h => ?_, fun ⟨A, hA⟩ => ?_⟩
      · cases a <;> cases b <;> try rfl
        · exfalso; have h0 := congr_arg (fun z : Subgroup.center (SL(2, K)) => z.1.1 0 0) h
          simp [f] at h0; exact hchar2 (by linear_combination -h0)
        · exfalso; have h0 := congr_arg (fun z : Subgroup.center (SL(2, K)) => z.1.1 0 0) h
          simp [f] at h0; exact hchar2 (by linear_combination h0)
      · rcases (hchar A).mp hA with rfl | rfl
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card]; decide
  have hPSL_card : 2 * Nat.card (PSL(2, K)) = Nat.card K * ((Nat.card K) ^ 2 - 1) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL(2, K)))
    rw [card_SL2_field K, hZ_card] at h1; linarith
  have hinj : Function.Injective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)) := by
    rw [injective_iff_map_eq_one]; intro x hx
    induction x using QuotientGroup.induction_on with
    | H A =>
      have hA_cent : Matrix.SpecialLinearGroup.toGL A ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K) :=
        (QuotientGroup.eq_one_iff _).mp hx
      obtain ⟨c, hc⟩ := gl2_center_eq_scalar _ hA_cent
      have hA_in : A ∈ Subgroup.center (SL(2, K)) := Subgroup.mem_center_iff.mpr fun B => Subtype.ext (by
        have hM : A.1 = Matrix.scalar (Fin 2) (c : K) := congr_arg Units.val hc
        change B.1 * A.1 = A.1 * B.1; rw [hM]
        ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, mul_comm])
      exact (QuotientGroup.eq_one_iff A).mpr hA_in
  exact ⟨hPSL_card, hinj⟩

/-- **Universal Centralizer Structure for `PGL(2, K)`** (works for EVERY finite field `K` of characteristic `p`):
for any prime `r` and any `x ≠ 1` in `PGL(2, K)` with `gcd(orderOf x, r) = 1`, every Sylow `r`-subgroup
of `C_{PGL(2, K)}(x)` is cyclic; moreover, if `x` has prime order `r ≠ 2, p`, then `C_{PGL(2, K)}(x)` is itself cyclic. -/
lemma pgl2_centralizer_structure (K : Type*) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    HasConditionF (PGL(2, K)) ∧
    (∀ (r : ℕ), r.Prime → r ≠ 2 → r ≠ p → ∀ P : Sylow r (PGL(2, K)), IsCyclic P) := by
  suffices hQ : HasConditionF (Matrix.GeneralLinearGroup (Fin 2) K ⧸ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K)) ∧
      (∀ (r : ℕ), r.Prime → r ≠ 2 → r ≠ p →
        ∀ P : Sylow r (Matrix.GeneralLinearGroup (Fin 2) K ⧸ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K)), IsCyclic P) from hQ
  have hp : p.Prime := Fact.out
  -- Core helper: for any non-scalar A ∈ GL(2, K), the exact-commuting subgroup H₀ ≤ C_{PGL(2, K)}(mk A)
  -- is either a p-group (when A has a repeated eigenvalue) or CYCLIC (when A is semisimple)!
  have hH0_struct : ∀ (A : Matrix.GeneralLinearGroup (Fin 2) K),
      (¬ ∃ c : K, A.1 = Matrix.scalar (Fin 2) c) →
      let H0 : Subgroup (PGL(2, K)) :=
        (Subgroup.centralizer ({A} : Set (Matrix.GeneralLinearGroup (Fin 2) K))).map
          (QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K)))
      ((∃ lam : K, (A.1 - lam • (1 : Matrix (Fin 2) (Fin 2) K)) * (A.1 - lam • 1) = 0) →
          IsPGroup p H0 ∧ (QuotientGroup.mk A : PGL(2, K)) ^ p = 1) ∧
      ((¬ ∃ lam : K, (A.1 - lam • (1 : Matrix (Fin 2) (Fin 2) K)) * (A.1 - lam • 1) = 0) →
          IsCyclic H0) := fun A hA_ns => by
    intro H0
    have hcoord_uniq : ∀ a₁ b₁ a₂ b₂ : K,
        a₁ • (1 : Matrix (Fin 2) (Fin 2) K) + b₁ • A.1 = a₂ • 1 + b₂ • A.1 → a₁ = a₂ ∧ b₁ = b₂ := by
      intro a₁ b₁ a₂ b₂ h
      by_cases hb : b₁ = b₂
      · refine ⟨?_, hb⟩; subst hb
        have h00 := congr_fun (congr_fun h 0) 0; simp at h00; linear_combination h00
      · exfalso; apply hA_ns; refine ⟨(a₂ - a₁) / (b₁ - b₂), ?_⟩
        ext i j; have hij := congr_fun (congr_fun h i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.scalar_apply,
          Matrix.diagonal_apply] at hij ⊢
        have hne : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hb
        by_cases hij_eq : i = j
        · simp only [hij_eq, ↓reduceIte, mul_one] at hij ⊢
          field_simp [hne]; linear_combination hij
        · simp only [hij_eq, ↓reduceIte, mul_zero, zero_add] at hij ⊢
          exact mul_left_cancel₀ hne (by linear_combination hij)
    have hCH : A.1 * A.1 = (A.1 0 0 + A.1 1 1) • A.1 - A.1.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
    constructor
    · -- Unipotent case: N = A - lam I satisfies N^2 = 0, so (lam⁻¹ A)^p = I and H0 embeds in (K, +)!
      rintro ⟨lam, hN2⟩
      have hlam_ne0 : lam ≠ 0 := fun h0 => by
        rw [h0, zero_smul, sub_zero] at hN2
        have hdet0 : A.1.det ^ 2 = 0 := by rw [sq, ← Matrix.det_mul, hN2, Matrix.det_zero]
        exact (Matrix.GeneralLinearGroup.det A).ne_zero (eq_zero_of_pow_eq_zero hdet0)
      let N : Matrix (Fin 2) (Fin 2) K := A.1 - lam • (1 : Matrix (Fin 2) (Fin 2) K)
      have hA_eq : A.1 = lam • 1 + N := by dsimp only [N]; abel
      have hAp : A.1 ^ p = (lam ^ p) • (1 : Matrix (Fin 2) (Fin 2) K) := by
        have hpow : ∀ n : ℕ, (lam⁻¹ • A.1) ^ n = 1 + (n : K) • (lam⁻¹ • N) := fun n => by
          induction n with
          | zero => simp
          | succ n ih =>
            have hstep : lam⁻¹ • A.1 = 1 + lam⁻¹ • N := by
              rw [hA_eq, smul_add, smul_smul, inv_mul_cancel₀ hlam_ne0, one_smul]
            have hN2' : (lam⁻¹ • N) * (lam⁻¹ • N) = 0 := by rw [Matrix.smul_mul, Matrix.mul_smul, hN2, smul_zero, smul_zero]
            rw [pow_succ, ih, hstep, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, Matrix.smul_mul, hN2', smul_zero, add_zero]
            push_cast; rw [add_smul, one_smul]; abel
        have h1 : (lam⁻¹ • A.1) ^ p = 1 := by rw [hpow p, CharP.cast_eq_zero K p, zero_smul, add_zero]
        rw [smul_pow] at h1
        have h2 := congr_arg ((lam ^ p) • ·) h1
        rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hlam_ne0, one_pow, one_smul] at h2
        exact h2
      have hmk_p : (QuotientGroup.mk A : PGL(2, K)) ^ p = 1 := by
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
        intro B; apply Units.ext; change B.1 * A.1 ^ p = A.1 ^ p * B.1
        rw [hAp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      refine ⟨?_, hmk_p⟩
      -- Show every element of H0 has p-th power 1, hence H0 is a p-group!
      have hH0_exp : ∀ h : H0, h ^ p = 1 := fun ⟨_, B, hB, rfl⟩ => by
        apply Subtype.ext; change (QuotientGroup.mk B : PGL(2, K)) ^ p = 1
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        have hBA : B.1 * A.1 = A.1 * B.1 := congr_arg Units.val (Subgroup.mem_centralizer_iff.mp hB A rfl).symm
        obtain ⟨a, b, hBab⟩ := mat2_comm_in_alg A.1 B.1 hA_ns hBA
        have hBN : B.1 = (a + b * lam) • (1 : Matrix (Fin 2) (Fin 2) K) + b • N := by
          rw [hBab, hA_eq, smul_add, smul_smul, add_smul, ← add_assoc]
        let c := a + b * lam
        have hc_ne0 : c ≠ 0 := fun hc0 => by
          dsimp only [c] at hc0; rw [hc0, zero_smul, zero_add] at hBN
          have hB2 : B.1 * B.1 = 0 := by rw [hBN, Matrix.smul_mul, Matrix.mul_smul, hN2, smul_zero, smul_zero]
          have hdet0 : B.1.det ^ 2 = 0 := by rw [sq, ← Matrix.det_mul, hB2, Matrix.det_zero]
          exact (Matrix.GeneralLinearGroup.det B).ne_zero (eq_zero_of_pow_eq_zero hdet0)
        have hpowB : ∀ n : ℕ, (c⁻¹ • B.1) ^ n = 1 + (n : K) • ((c⁻¹ * b) • N) := fun n => by
          induction n with
          | zero => simp
          | succ n ih =>
            have hstep : c⁻¹ • B.1 = 1 + (c⁻¹ * b) • N := by
              rw [hBN, smul_add, smul_smul, inv_mul_cancel₀ hc_ne0, one_smul, smul_smul]
            have hN2' : ((c⁻¹ * b) • N) * ((c⁻¹ * b) • N) = 0 := by
              rw [Matrix.smul_mul, Matrix.mul_smul, hN2, smul_zero, smul_zero]
            rw [pow_succ, ih, hstep, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, Matrix.smul_mul, hN2', smul_zero, add_zero]
            push_cast; rw [add_smul, one_smul]; abel
        have hBp : B.1 ^ p = (c ^ p) • (1 : Matrix (Fin 2) (Fin 2) K) := by
          have h1 : (c⁻¹ • B.1) ^ p = 1 := by rw [hpowB p, CharP.cast_eq_zero K p, zero_smul, add_zero]
          rw [smul_pow] at h1
          have h2 := congr_arg ((c ^ p) • ·) h1
          rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hc_ne0, one_pow, one_smul] at h2; exact h2
        rw [Subgroup.mem_center_iff]; intro C; apply Units.ext
        change C.1 * B.1 ^ p = B.1 ^ p * C.1
        rw [hBp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      rw [IsPGroup.iff_orderOf]; intro h
      have hdvd := orderOf_dvd_of_pow_eq_one (hH0_exp h)
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hpeq
      · exact ⟨0, by simpa using h1⟩
      · exact ⟨1, by simpa using hpeq⟩
    · -- Semisimple case: char poly X^2 - t X + d has either 2 distinct roots in K or 0 roots in K!
      intro hnot_unip
      let t : K := A.1 0 0 + A.1 1 1
      let d : K := A.1.det
      by_cases hroot : ∃ lam1 : K, lam1 ^ 2 - t * lam1 + d = 0
      · -- Split semisimple: two distinct roots lam1 ≠ lam2 = t - lam1; embed H0 ↪ Kˣ (cyclic)!
        obtain ⟨lam1, hlam1⟩ := hroot
        let lam2 : K := t - lam1
        have hlam_ne : lam1 ≠ lam2 := fun hEq => hnot_unip ⟨lam1, by
          have ht : t = 2 * lam1 := by linear_combination -hEq
          have hd : d = lam1 ^ 2 := by linear_combination hlam1 - lam1 * hEq
          calc (A.1 - lam1 • 1) * (A.1 - lam1 • 1)
              = A.1 * A.1 - (2 * lam1) • A.1 + (lam1 ^ 2) • 1 := by
                  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
                    Matrix.one_mul, Matrix.mul_one, smul_smul, show lam1 * lam1 = lam1 ^ 2 from (sq lam1).symm]
                  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
            _ = 0 := by rw [hCH, ← ht, ← hd]; abel⟩
        have hlam2 : lam2 ^ 2 - t * lam2 + d = 0 := by dsimp only [lam2]; linear_combination hlam1
        have heval_mul : ∀ (a₁ b₁ a₂ b₂ : K) (lam : K), lam ^ 2 - t * lam + d = 0 →
            (a₁ • (1 : Matrix (Fin 2) (Fin 2) K) + b₁ • A.1) * (a₂ • 1 + b₂ • A.1) =
            (a₁ * a₂ - b₁ * b₂ * d) • 1 + (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * t) • A.1 := fun a₁ b₁ a₂ b₂ _ _ => by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, smul_smul, hCH]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
        have hdet_ab : ∀ a b : K, (a • (1 : Matrix (Fin 2) (Fin 2) K) + b • A.1).det = (a + b * lam1) * (a + b * lam2) := fun a b => by
          rw [Matrix.det_fin_two]
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
            smul_eq_mul, mul_one, mul_zero, zero_add]
          have hd_def : d = A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 := Matrix.det_fin_two A.1
          have ht_def : t = A.1 0 0 + A.1 1 1 := rfl
          dsimp only [lam2]; linear_combination b ^ 2 * hlam1 - b ^ 2 * hd_def
        -- Map C_{GL(2, K)}(A) →* Kˣ via B = a I + b A ↦ (a + b lam1) / (a + b lam2), with kernel = Z(GL(2, K))!
        let C_A := Subgroup.centralizer ({A} : Set (Matrix.GeneralLinearGroup (Fin 2) K))
        have hcoords : ∀ B : C_A, ∃ a b : K, B.1.1 = a • 1 + b • A.1 := fun B =>
          mat2_comm_in_alg A.1 B.1.1 hA_ns (congr_arg Units.val (Subgroup.mem_centralizer_iff.mp B.2 A rfl).symm)
        let φ_CA : C_A →* Kˣ :=
          { toFun := fun B =>
              let a := (hcoords B).choose
              let b := (hcoords B).choose_spec.choose
              have hB : B.1.1 = a • 1 + b • A.1 := (hcoords B).choose_spec.choose_spec
              have hne : (a + b * lam1) * (a + b * lam2) ≠ 0 := by
                rw [← hdet_ab, ← hB]; exact (Matrix.GeneralLinearGroup.det B.1).ne_zero
              Units.mk0 (a + b * lam1) (left_ne_zero_of_mul hne) * (Units.mk0 (a + b * lam2) (right_ne_zero_of_mul hne))⁻¹
            map_one' := by
              apply Units.ext
              set a := (hcoords 1).choose; set b := (hcoords 1).choose_spec.choose
              have h1 : (1 : Matrix (Fin 2) (Fin 2) K) = a • 1 + b • A.1 := (hcoords 1).choose_spec.choose_spec
              have hab := hcoord_uniq 1 0 a b (by simpa using h1)
              have ha : a = 1 := hab.1.symm; have hb : b = 0 := hab.2.symm
              change (a + b * lam1) * (a + b * lam2)⁻¹ = 1
              simp [ha, hb]
            map_mul' := fun B₁ B₂ => by
              apply Units.ext
              set a₁ := (hcoords B₁).choose; set b₁ := (hcoords B₁).choose_spec.choose
              have hB₁ : B₁.1.1 = a₁ • 1 + b₁ • A.1 := (hcoords B₁).choose_spec.choose_spec
              set a₂ := (hcoords B₂).choose; set b₂ := (hcoords B₂).choose_spec.choose
              have hB₂ : B₂.1.1 = a₂ • 1 + b₂ • A.1 := (hcoords B₂).choose_spec.choose_spec
              set a₃ := (hcoords (B₁ * B₂)).choose; set b₃ := (hcoords (B₁ * B₂)).choose_spec.choose
              have hB₃ : B₁.1.1 * B₂.1.1 = a₃ • 1 + b₃ • A.1 := (hcoords (B₁ * B₂)).choose_spec.choose_spec
              rw [hB₁, hB₂, heval_mul a₁ b₁ a₂ b₂ lam1 hlam1] at hB₃
              obtain ⟨ha3, hb3⟩ := hcoord_uniq _ _ a₃ b₃ hB₃
              have hv1 : a₃ + b₃ * lam1 = (a₁ + b₁ * lam1) * (a₂ + b₂ * lam1) := by
                rw [← ha3, ← hb3]; linear_combination -b₁ * b₂ * hlam1
              have hv2 : a₃ + b₃ * lam2 = (a₁ + b₁ * lam2) * (a₂ + b₂ * lam2) := by
                rw [← ha3, ← hb3]; linear_combination -b₁ * b₂ * hlam2
              change (a₃ + b₃ * lam1) * (a₃ + b₃ * lam2)⁻¹ =
                ((a₁ + b₁ * lam1) * (a₁ + b₁ * lam2)⁻¹) * ((a₂ + b₂ * lam1) * (a₂ + b₂ * lam2)⁻¹)
              rw [hv1, hv2, mul_inv]; ring }
        have hker_eq : φ_CA.ker = (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K)).subgroupOf C_A := by
          ext B; simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
          set a := (hcoords B).choose; set b := (hcoords B).choose_spec.choose
          have hB : B.1.1 = a • 1 + b • A.1 := (hcoords B).choose_spec.choose_spec
          have hne : (a + b * lam1) * (a + b * lam2) ≠ 0 := by
            rw [← hdet_ab, ← hB]; exact (Matrix.GeneralLinearGroup.det B.1).ne_zero
          constructor
          · intro h1
            have hEq : a + b * lam1 = a + b * lam2 := by
              have hv := congr_arg Units.val h1
              simp only [φ_CA, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.val_inv_eq_inv_val,
                Units.val_mk0, Units.val_one] at hv
              exact (mul_inv_eq_one₀ (right_ne_zero_of_mul hne)).mp hv
            have hb0 : b = 0 := (mul_eq_zero.mp (by linear_combination hEq : b * (lam1 - lam2) = 0)).resolve_right (sub_ne_zero.mpr hlam_ne)
            rw [hb0, zero_smul, add_zero] at hB
            rw [Subgroup.mem_center_iff]; intro C; apply Units.ext
            change C.1 * B.1.1 = B.1.1 * C.1; rw [hB, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
          · intro hcent
            obtain ⟨c, hc⟩ := gl2_center_eq_scalar B.1 hcent
            have hB' : B.1.1 = (c : K) • (1 : Matrix (Fin 2) (Fin 2) K) + (0 : K) • A.1 := by
              rw [zero_smul, add_zero]; have hM : B.1.1 = Matrix.scalar (Fin 2) (c : K) := congr_arg Units.val hc
              rw [hM]; ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
                simp [Matrix.scalar_apply]
            obtain ⟨ha, hb⟩ := hcoord_uniq a b (c : K) 0 (hB.symm.trans hB')
            apply Units.ext; change (a + b * lam1) * (a + b * lam2)⁻¹ = 1
            simp only [ha, hb, zero_mul, add_zero]; exact mul_inv_cancel₀ c.ne_zero
        -- H0 ≃* C_A / Z_CA ≃* φ_CA.range ≤ Kˣ (cyclic)!
        let πCA : C_A →* H0 :=
          { toFun := fun B => ⟨QuotientGroup.mk B.1, ⟨B.1, B.2, rfl⟩⟩
            map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
        have hπCA_surj : Function.Surjective πCA := fun ⟨_, B, hB, rfl⟩ => ⟨⟨B, hB⟩, rfl⟩
        have hπCA_ker : πCA.ker = φ_CA.ker := by
          rw [hker_eq]; ext B
          change (⟨QuotientGroup.mk B.1, ⟨B.1, B.2, rfl⟩⟩ : H0) = 1 ↔ B.1 ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K)
          rw [Subtype.ext_iff]; exact QuotientGroup.eq_one_iff B.1
        let eH0_range : H0 ≃* φ_CA.range :=
          (QuotientGroup.quotientKerEquivOfSurjective πCA hπCA_surj).symm.trans
            ((QuotientGroup.quotientMulEquivOfEq hπCA_ker).trans (QuotientGroup.quotientKerEquivRange φ_CA))
        exact isCyclic_of_surjective eH0_range.symm.toMonoidHom eH0_range.symm.surjective
      · -- Nonsplit semisimple: X^2 - t X + d has no root in K, so K[A] is a finite field, hence C_{GL(2, K)}(A) = K[A]ˣ is cyclic!
        push Not at hroot
        -- Build explicit Field structure on K × K modeling a • 1 + b • A.1!
        let C_A := Subgroup.centralizer ({A} : Set (Matrix.GeneralLinearGroup (Fin 2) K))
        have hCA_cyc : IsCyclic C_A := by
          -- Embed C_A into the units of the finite field K × K with mul (a₁, b₁)*(a₂, b₂) = (a₁a₂ - b₁b₂d, a₁b₂ + b₁a₂ + b₁b₂t)!
          -- Even simpler: C_A is finite abelian and for every m ≥ 1, |{x ∈ C_A | x^m = 1}| ≤ m? No, just equip Subalgebra K[A] with Field!
          let alg : Subring (Matrix (Fin 2) (Fin 2) K) :=
            { carrier := {M | ∃ a b : K, M = a • 1 + b • A.1}
              zero_mem' := ⟨0, 0, by simp⟩
              one_mem' := ⟨1, 0, by simp⟩
              add_mem' := by rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩; exact ⟨a₁ + a₂, b₁ + b₂, by rw [add_smul, add_smul]; abel⟩
              neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by rw [neg_smul, neg_smul]; abel⟩
              mul_mem' := by
                rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
                refine ⟨a₁ * a₂ - b₁ * b₂ * d, a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * t, ?_⟩
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
                  Matrix.one_mul, Matrix.mul_one, smul_smul, hCH]
                ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring }
          have halg_comm : ∀ x y : alg, x * y = y * x := by
            rintro ⟨_, a₁, b₁, rfl⟩ ⟨_, a₂, b₂, rfl⟩; apply Subtype.ext
            simp only [Subring.coe_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one, smul_smul, hCH]
            ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
          have halg_det_ne0 : ∀ x : alg, x ≠ 0 → x.1.det ≠ 0 := by
            rintro ⟨_, a, b, rfl⟩ hx0
            have hdet : (a • (1 : Matrix (Fin 2) (Fin 2) K) + b • A.1).det = a ^ 2 + a * b * t + b ^ 2 * d := by
              rw [Matrix.det_fin_two]
              simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
                smul_eq_mul, mul_one, mul_zero, zero_add]
              have hd_def : d = A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 := Matrix.det_fin_two A.1
              have ht_def : t = A.1 0 0 + A.1 1 1 := rfl
              linear_combination -b ^ 2 * hd_def
            rw [hdet]
            by_cases hb : b = 0
            · subst hb; simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero]
              have ha0 : a ≠ 0 := fun ha => hx0 (Subtype.ext (by simp [ha]))
              exact pow_ne_zero 2 ha0
            · intro h0
              apply hroot (-a / b)
              have h1 : (-a / b) ^ 2 - t * (-a / b) + d = (a ^ 2 + a * b * t + b ^ 2 * d) / b ^ 2 := by
                field_simp [hb]; ring
              rw [h1, h0, zero_div]
          have halg_nontriv : Nontrivial alg := ⟨⟨1, 0, fun h => by
            have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0; simp at this⟩⟩
          letI : CommRing alg := { (inferInstance : Ring alg) with mul_comm := halg_comm }
          letI : IsDomain alg :=
            { mul_left_cancel_of_ne_zero := fun {x} hx y z hyz => by
                have hxdet := halg_det_ne0 x hx
                have hdiff : x.1 * (y.1 - z.1) = 0 := by
                  rw [Matrix.mul_sub]; exact sub_eq_zero.mpr (congr_arg Subtype.val hyz)
                have hunit : IsUnit x.1 := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hxdet)
                obtain ⟨u, hu⟩ := hunit
                have h0 : y.1 - z.1 = 0 := by
                  have := congr_arg (u.inv * ·) hdiff; rw [← Matrix.mul_assoc, ← hu, u.inv_val, Matrix.one_mul, Matrix.mul_zero] at this; exact this
                exact Subtype.ext (sub_eq_zero.mp h0)
              mul_right_cancel_of_ne_zero := fun {x} hx y z hyz => by
                change y * x = z * x at hyz
                rw [halg_comm y x, halg_comm z x] at hyz
                have hxdet := halg_det_ne0 x hx
                have hdiff : x.1 * (y.1 - z.1) = 0 := by
                  rw [Matrix.mul_sub]; exact sub_eq_zero.mpr (congr_arg Subtype.val hyz)
                obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hxdet)
                have h0 : y.1 - z.1 = 0 := by
                  have := congr_arg (u.inv * ·) hdiff; rw [← Matrix.mul_assoc, ← hu, u.inv_val, Matrix.one_mul, Matrix.mul_zero] at this; exact this
                exact Subtype.ext (sub_eq_zero.mp h0) }
          letI : Field alg := Finite.isField_of_domain alg |>.toField
          let emb : C_A →* algˣ :=
            { toFun := fun B =>
                have hB : B.1.1 ∈ alg := mat2_comm_in_alg A.1 B.1.1 hA_ns (congr_arg Units.val (Subgroup.mem_centralizer_iff.mp B.2 A rfl).symm)
                Units.mk0 ⟨B.1.1, hB⟩ (fun h0 => by
                  have h0' : B.1.1 = 0 := congr_arg Subtype.val h0
                  have hdet0 : B.1.1.det = 0 := by rw [h0', Matrix.det_zero]
                  exact (Matrix.GeneralLinearGroup.det B.1).ne_zero hdet0)
              map_one' := Units.ext (Subtype.ext rfl)
              map_mul' := fun _ _ => Units.ext (Subtype.ext rfl) }
          have hemb_inj : Function.Injective emb := fun B₁ B₂ h =>
            Subtype.ext (Units.ext (congr_arg (fun u : algˣ => (u : alg).1) h))
          let eImg : C_A ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict
            ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
          exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective
        let πCA : C_A →* H0 :=
          { toFun := fun B => ⟨QuotientGroup.mk B.1, ⟨B.1, B.2, rfl⟩⟩
            map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
        exact isCyclic_of_surjective πCA (fun ⟨_, B, hB, rfl⟩ => ⟨⟨B, hB⟩, rfl⟩)
  -- For any non-scalar A ∈ GL(2, K), [C_{PGL(2, K)}(mk A) : H₀] ∣ 2, and = 1 whenever orderOf (mk A) ≠ 2!
  have hC_idx2 : ∀ (A : Matrix.GeneralLinearGroup (Fin 2) K),
      (¬ ∃ c : K, A.1 = Matrix.scalar (Fin 2) c) →
      let x : PGL(2, K) := QuotientGroup.mk A
      let H := Subgroup.centralizer ({x} : Set (PGL(2, K)))
      let H0 : Subgroup (PGL(2, K)) :=
        (Subgroup.centralizer ({A} : Set (Matrix.GeneralLinearGroup (Fin 2) K))).map
          (QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K)))
      ∃ χ : H →* Multiplicative (ZMod 2),
        (∀ g : H, χ g = 1 ↔ g.1 ∈ H0) ∧ (orderOf x ≠ 2 → ∀ g : H, χ g = 1) := fun A hA_ns => by
    intro x H H0
    have hscalar_conj : ∀ g : H, ∃ c : Kˣ, ∀ B : Matrix.GeneralLinearGroup (Fin 2) K,
        (QuotientGroup.mk B : PGL(2, K)) = g.1 →
        B * A * B⁻¹ = Units.map (Matrix.scalar (Fin 2)).toMonoidHom c * A ∧ (c = 1 ∨ c = -1) ∧
        (c ≠ 1 → orderOf x = 2) := fun g => by
      obtain ⟨B0, hB0⟩ := QuotientGroup.mk_surjective g.1
      have hcomm : g.1 * x = x * g.1 := (Subgroup.mem_centralizer_iff.mp g.2 x rfl).symm
      rw [← hB0] at hcomm
      have hmem : (B0 * A * B0⁻¹) * A⁻¹ ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K) := by
        rw [← QuotientGroup.eq_one_iff]
        have hcomm' : (QuotientGroup.mk B0 : Matrix.GeneralLinearGroup (Fin 2) K ⧸ Subgroup.center _) * QuotientGroup.mk A =
            QuotientGroup.mk A * QuotientGroup.mk B0 := hcomm
        change ((QuotientGroup.mk B0 : Matrix.GeneralLinearGroup (Fin 2) K ⧸ Subgroup.center _) * QuotientGroup.mk A *
          (QuotientGroup.mk B0)⁻¹) * (QuotientGroup.mk A)⁻¹ = 1
        rw [hcomm']; group
      obtain ⟨c, hc⟩ := gl2_center_eq_scalar _ hmem
      have hconj : B0 * A * B0⁻¹ = Units.map (Matrix.scalar (Fin 2)).toMonoidHom c * A :=
        eq_mul_of_mul_inv_eq hc
      have hc2 : (c : K) ^ 2 = 1 := by
        have hdet := congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 2) K => u.1.det) hconj
        simp only [Units.val_mul, Matrix.det_mul, Units.coe_map, MonoidHom.coe_coe] at hdet
        have hdetB : B0.1.det * B0⁻¹.1.det = 1 := by
          rw [← Matrix.det_mul]; have : B0.1 * B0⁻¹.1 = 1 := congr_arg Units.val (mul_inv_cancel B0); rw [this, Matrix.det_one]
        have hL : B0.1.det * A.1.det * B0⁻¹.1.det = A.1.det := by linear_combination A.1.det * hdetB
        have hsc : (Matrix.scalar (Fin 2) (c : K)).det = (c : K) ^ 2 := by
          rw [Matrix.det_fin_two]; simp [Matrix.scalar_apply, sq]
        rw [hL] at hdet
        change A.1.det = (Matrix.scalar (Fin 2) (c : K)).det * A.1.det at hdet
        rw [hsc] at hdet
        have hdet_ne : A.1.det ≠ 0 := (Matrix.GeneralLinearGroup.det A).ne_zero
        exact mul_right_cancel₀ hdet_ne (by linear_combination -hdet)
      have hc_pm : c = 1 ∨ c = -1 := by
        rcases sq_eq_one_iff.mp hc2 with h1 | hm1
        · exact Or.inl (Units.ext h1)
        · exact Or.inr (Units.ext hm1)
      have hne1_ord2 : c ≠ 1 → orderOf x = 2 := fun hcne1 => by
        have hcm1 : c = -1 := hc_pm.resolve_left hcne1
        have hchar2 : (2 : K) ≠ 0 := fun h20 => hcne1 (by
          rw [hcm1]; apply Units.ext; change (-1 : K) = 1; linear_combination -h20)
        have htr : A.1 0 0 + A.1 1 1 = 0 := by
          have htr1 : (B0.1 * A.1 * B0⁻¹.1).trace = A.1.trace := by
            rw [Matrix.trace_mul_cycle, show B0⁻¹.1 * B0.1 = 1 from congr_arg Units.val (inv_mul_cancel B0), Matrix.one_mul]
          have htr2 : (B0.1 * A.1 * B0⁻¹.1).trace = -(A.1.trace) := by
            have hM : B0.1 * A.1 * B0⁻¹.1 = -(A.1) := by
              have h1 := congr_arg Units.val hconj; rw [hcm1] at h1
              simpa [Matrix.scalar_apply] using h1
            rw [hM, Matrix.trace_neg]
          have h2tr : (2 : K) * (A.1 0 0 + A.1 1 1) = 0 := by
            have hEq : A.1.trace = -A.1.trace := htr1.symm.trans htr2
            simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hEq
            linear_combination hEq
          exact (mul_eq_zero.mp h2tr).resolve_left hchar2
        have hA2 : A.1 * A.1 = (-A.1.det) • (1 : Matrix (Fin 2) (Fin 2) K) := by
          ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
          · linear_combination A.1 0 0 * htr
          · linear_combination A.1 0 1 * htr
          · linear_combination A.1 1 0 * htr
          · linear_combination A.1 1 1 * htr
        have hx2 : x ^ 2 = 1 := by
          change (QuotientGroup.mk (A ^ 2) : Matrix.GeneralLinearGroup (Fin 2) K ⧸ Subgroup.center _) = 1
          rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]; intro C
          apply Units.ext; simp only [Units.val_mul, Units.val_pow_eq_pow_val, sq]
          rw [hA2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
        have hx_ne1 : x ≠ 1 := fun h1 => by
          obtain ⟨d, hd⟩ := gl2_center_eq_scalar A ((QuotientGroup.eq_one_iff A).mp h1)
          exact hA_ns ⟨(d : K), congr_arg Units.val hd⟩
        exact orderOf_eq_prime hx2 hx_ne1
      refine ⟨c, fun B hB => ⟨?_, hc_pm, hne1_ord2⟩⟩
      have hdiff : B0⁻¹ * B ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K) :=
        QuotientGroup.eq.mp (hB0.trans hB.symm)
      have hBB0 : B * A * B⁻¹ = B0 * A * B0⁻¹ := by
        have hcomm_d := Subgroup.mem_center_iff.mp hdiff A
        calc B * A * B⁻¹ = B0 * ((B0⁻¹ * B) * A * (B0⁻¹ * B)⁻¹) * B0⁻¹ := by group
          _ = B0 * (A * (B0⁻¹ * B) * (B0⁻¹ * B)⁻¹) * B0⁻¹ := by rw [hcomm_d]
          _ = B0 * A * B0⁻¹ := by group
      rw [hBB0, hconj]
    let χ : H →* Multiplicative (ZMod 2) :=
      { toFun := fun g => if (hscalar_conj g).choose = 1 then 1 else Multiplicative.ofAdd 1
        map_one' := by
          have h1 := ((hscalar_conj 1).choose_spec 1 rfl).1
          simp only [one_mul, inv_one, mul_one] at h1
          have hc1 : (hscalar_conj 1).choose = 1 := by
            have h2 : Units.map (Matrix.scalar (Fin 2)).toMonoidHom (hscalar_conj 1).choose = 1 :=
              mul_right_cancel (h1.symm.trans (one_mul A).symm)
            have h00 := congr_fun (congr_fun (congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 2) K => u.1) h2) 0) 0
            exact Units.ext (by simpa [Matrix.scalar_apply] using h00)
          simp [hc1]
        map_mul' := fun g₁ g₂ => by
          obtain ⟨B₁, hB₁⟩ := QuotientGroup.mk_surjective g₁.1
          obtain ⟨B₂, hB₂⟩ := QuotientGroup.mk_surjective g₂.1
          have hs1 := (hscalar_conj g₁).choose_spec B₁ hB₁
          have hs2 := (hscalar_conj g₂).choose_spec B₂ hB₂
          have hs12 := (hscalar_conj (g₁ * g₂)).choose_spec (B₁ * B₂) (by rw [QuotientGroup.mk_mul, hB₁, hB₂]; rfl)
          have hmul_c : (hscalar_conj (g₁ * g₂)).choose = (hscalar_conj g₁).choose * (hscalar_conj g₂).choose := by
            have h1 : (B₁ * B₂) * A * (B₁ * B₂)⁻¹ =
                Units.map (Matrix.scalar (Fin 2)).toMonoidHom ((hscalar_conj g₁).choose * (hscalar_conj g₂).choose) * A := by
              have hsc_comm : ∀ (u : Kˣ) (M : Matrix.GeneralLinearGroup (Fin 2) K),
                  M * Units.map (Matrix.scalar (Fin 2)).toMonoidHom u =
                  Units.map (Matrix.scalar (Fin 2)).toMonoidHom u * M := fun u M => Units.ext (by
                ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
                  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, mul_comm])
              calc (B₁ * B₂) * A * (B₁ * B₂)⁻¹ = B₁ * (B₂ * A * B₂⁻¹) * B₁⁻¹ := by group
                _ = B₁ * (Units.map (Matrix.scalar (Fin 2)).toMonoidHom (hscalar_conj g₂).choose * A) * B₁⁻¹ := by rw [hs2.1]
                _ = (B₁ * Units.map (Matrix.scalar (Fin 2)).toMonoidHom (hscalar_conj g₂).choose) * A * B₁⁻¹ := by group
                _ = Units.map (Matrix.scalar (Fin 2)).toMonoidHom (hscalar_conj g₂).choose * (B₁ * A * B₁⁻¹) := by
                      rw [hsc_comm]; group
                _ = Units.map (Matrix.scalar (Fin 2)).toMonoidHom (hscalar_conj g₂).choose *
                      (Units.map (Matrix.scalar (Fin 2)).toMonoidHom (hscalar_conj g₁).choose * A) := by rw [hs1.1]
                _ = Units.map (Matrix.scalar (Fin 2)).toMonoidHom ((hscalar_conj g₁).choose * (hscalar_conj g₂).choose) * A := by
                      rw [← mul_assoc, ← map_mul, mul_comm (hscalar_conj g₂).choose]
            have h2 := mul_right_cancel (hs12.1.symm.trans h1)
            have h00 := congr_fun (congr_fun (congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 2) K => u.1) h2) 0) 0
            exact Units.ext (by simpa [Matrix.scalar_apply] using h00)
          rcases hs1.2.1 with h1 | h1 <;> rcases hs2.2.1 with h2 | h2
          · simp [hmul_c, h1, h2]
          · simp [hmul_c, h1, h2]
          · simp [hmul_c, h1, h2]
          · have h12 : (hscalar_conj (g₁ * g₂)).choose = 1 := by rw [hmul_c, h1, h2]; simp
            by_cases hneg : (-1 : Kˣ) = 1
            · change (if (hscalar_conj (g₁ * g₂)).choose = 1 then (1 : Multiplicative (ZMod 2)) else Multiplicative.ofAdd 1) =
                (if (hscalar_conj g₁).choose = 1 then 1 else Multiplicative.ofAdd 1) *
                (if (hscalar_conj g₂).choose = 1 then 1 else Multiplicative.ofAdd 1)
              rw [h12, h1, h2, hneg]; simp
            · simp only [h12, h1, h2, hneg, ↓reduceIte]
              apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_one, toAdd_ofAdd]; decide }
    refine ⟨χ, fun g => ?_, fun hne2 g => ?_⟩
    · constructor
      · intro hχ1
        have hc1 : (hscalar_conj g).choose = 1 := by
          by_contra hcne
          have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := by simpa [χ, hcne] using hχ1
          have h2 : (1 : ZMod 2) = 0 := by simpa using congr_arg Multiplicative.toAdd h1
          exact (by decide : (1 : ZMod 2) ≠ 0) h2
        obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective g.1
        have hBA := ((hscalar_conj g).choose_spec B hB).1
        rw [hc1, map_one, one_mul] at hBA
        refine ⟨B, Subgroup.mem_centralizer_iff.mpr fun w hw => ?_, hB⟩
        rw [Set.mem_singleton_iff] at hw; rw [hw]
        calc A * B = (B * A * B⁻¹) * B := by rw [hBA]
          _ = B * A := by group
      · rintro ⟨B, hB, hBg⟩
        have hBA : B * A * B⁻¹ = A := by
          have hc := Subgroup.mem_centralizer_iff.mp hB A rfl
          calc B * A * B⁻¹ = A * B * B⁻¹ := by rw [hc]
            _ = A := by group
        have h1 := ((hscalar_conj g).choose_spec B hBg).1
        rw [hBA] at h1
        have hc1 : (hscalar_conj g).choose = 1 := by
          have h2 := mul_right_cancel (h1.symm.trans (one_mul A).symm)
          have h00 := congr_fun (congr_fun (congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 2) K => u.1) h2) 0) 0
          exact Units.ext (by simpa [Matrix.scalar_apply] using h00)
        simp [χ, hc1]
    · obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective g.1
      have hc1 : (hscalar_conj g).choose = 1 := by
        by_contra hcne; exact hne2 (((hscalar_conj g).choose_spec B hB).2.2 hcne)
      simp [χ, hc1]
  -- Deduce BOTH Condition (F) and cyclicity of all odd nondefining Sylows!
  have hF : HasConditionF (Matrix.GeneralLinearGroup (Fin 2) K ⧸ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K)) := by
    rw [hasConditionF_tfae_proved.1]
    intro r hr _ x hx_ne1 hcop Q
    haveI : Fact r.Prime := ⟨hr⟩
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
    have hA_ns : ¬ ∃ c : K, A.1 = Matrix.scalar (Fin 2) c := by
      rintro ⟨c, hc⟩; apply hx_ne1; rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
      intro B; apply Units.ext; change B.1 * A.1 = A.1 * B.1; rw [hc]
      ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, mul_comm]
    obtain ⟨χ, hχ_iff, hχ_ne2⟩ := hC_idx2 A hA_ns
    have hQ_le_H0 : ∀ y : Q, y.1.1 ∈ (Subgroup.centralizer ({A} : Set (Matrix.GeneralLinearGroup (Fin 2) K))).map
        (QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K))) := fun y => by
      apply (hχ_iff y.1).mp
      by_cases hr2 : r = 2
      · subst hr2
        have hne2 : orderOf (QuotientGroup.mk A : Matrix.GeneralLinearGroup (Fin 2) K ⧸ Subgroup.center _) ≠ 2 := fun h2 => by
          rw [h2] at hcop; exact (by decide : ¬ Nat.Coprime 2 2) hcop
        exact hχ_ne2 hne2 y.1
      · obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow y
        have hord_y1 : orderOf y.1 = r ^ k := (Subgroup.orderOf_coe y).trans hk
        have hord_rk : orderOf (χ y.1) ∣ r ^ k :=
          dvd_trans (orderOf_map_dvd χ y.1) (dvd_of_eq hord_y1)
        have hord_2 : orderOf (χ y.1) ∣ 2 := by
          have : (χ y.1) ^ 2 = 1 := by
            apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]
            simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]
          exact orderOf_dvd_of_pow_eq_one this
        have hcop_r2 : Nat.Coprime (r ^ k) 2 := ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_left k
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop_r2 ▸ Nat.dvd_gcd hord_rk hord_2))
    let H0 := (Subgroup.centralizer ({A} : Set (Matrix.GeneralLinearGroup (Fin 2) K))).map
      (QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K)))
    by_cases hunip : ∃ lam : K, (A.1 - lam • (1 : Matrix (Fin 2) (Fin 2) K)) * (A.1 - lam • 1) = 0
    · obtain ⟨hH0_p, hmk_p⟩ := (hH0_struct A hA_ns).1 hunip
      have hord_x : orderOf (QuotientGroup.mk A : Matrix.GeneralLinearGroup (Fin 2) K ⧸ Subgroup.center _) = p :=
        orderOf_eq_prime hmk_p hx_ne1
      have hrp : r ≠ p := fun hEq => by
        rw [hord_x, hEq, Nat.Coprime, Nat.gcd_self] at hcop; exact hp.ne_one hcop
      have hQ_sub : Subsingleton Q := ⟨fun a b => by
        have htriv : ∀ y : Q, y = 1 := fun y => by
          obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow y
          obtain ⟨m, hm⟩ := hH0_p.exists_orderOf_eq_pow ⟨y.1.1, hQ_le_H0 y⟩
          have heq : r ^ k = p ^ m := by
            have h1 := Subgroup.orderOf_coe y; have h2 := Subgroup.orderOf_coe y.1
            have h3 := Subgroup.orderOf_coe (⟨y.1.1, hQ_le_H0 y⟩ : H0)
            rw [← hk, ← h1, ← h2]; exact h3.trans hm
          have hk0 : k = 0 := by
            by_contra hk_ne
            have hr_dvd : r ∣ p ^ m := (dvd_pow_self r hk_ne).trans (heq ▸ dvd_refl (p ^ m))
            exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hr_dvd))
          rw [hk0, pow_zero] at hk; exact orderOf_eq_one_iff.mp hk
        exact (htriv a).trans (htriv b).symm⟩
      exact inferInstance
    · have hH0_cyc : IsCyclic H0 := (hH0_struct A hA_ns).2 hunip
      let emb : Q →* H0 := { toFun := fun y => ⟨y.1.1, hQ_le_H0 y⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
      have hemb_inj : Function.Injective emb := fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : H0 => z.1) h))
      let eImg : Q ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict
        ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
      exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective
  refine ⟨hF, fun r hr hr2 hrp P => ?_⟩
  haveI : Fact r.Prime := ⟨hr⟩
  by_cases hP_triv : Subsingleton (P : Subgroup (Matrix.GeneralLinearGroup (Fin 2) K ⧸ Subgroup.center _))
  · exact inferInstance
  · have hP_nt : Nontrivial (P : Subgroup (Matrix.GeneralLinearGroup (Fin 2) K ⧸ Subgroup.center _)) :=
      not_subsingleton_iff_nontrivial.mp hP_triv
    have hZ_nt : Nontrivial (Subgroup.center (P : Subgroup (Matrix.GeneralLinearGroup (Fin 2) K ⧸ Subgroup.center _))) :=
      P.isPGroup'.center_nontrivial
    obtain ⟨z, hz_ne1⟩ := exists_ne (1 : Subgroup.center (P : Subgroup (Matrix.GeneralLinearGroup (Fin 2) K ⧸ Subgroup.center _)))
    let x : Matrix.GeneralLinearGroup (Fin 2) K ⧸ Subgroup.center _ := z.1.1
    have hx_ne1 : x ≠ 1 := fun h1 => hz_ne1 (Subtype.ext (Subtype.ext h1))
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective x
    have hA_ns : ¬ ∃ c : K, A.1 = Matrix.scalar (Fin 2) c := by
      rintro ⟨c, hc⟩; apply hx_ne1; rw [← hA, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
      intro B; apply Units.ext; change B.1 * A.1 = A.1 * B.1; rw [hc]
      ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, mul_comm]
    obtain ⟨χ, hχ_iff, _⟩ := hC_idx2 A hA_ns
    have hP_le_C : ∀ y : (P : Subgroup _), y.1 ∈ Subgroup.centralizer ({QuotientGroup.mk A} : Set (Matrix.GeneralLinearGroup (Fin 2) K ⧸ Subgroup.center _)) := fun y => by
      rw [hA, Subgroup.mem_centralizer_iff]; rintro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
      exact congr_arg Subtype.val (Subgroup.mem_center_iff.mp z.2 y).symm
    have hP_le_H0 : ∀ y : (P : Subgroup _), y.1 ∈ (Subgroup.centralizer ({A} : Set (Matrix.GeneralLinearGroup (Fin 2) K))).map
        (QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K))) := fun y => by
      apply (hχ_iff ⟨y.1, hP_le_C y⟩).mp
      obtain ⟨k, hk⟩ := P.isPGroup'.exists_orderOf_eq_pow y
      have hord_rk : orderOf (χ ⟨y.1, hP_le_C y⟩) ∣ r ^ k := by
        have hy_pow : (⟨y.1, hP_le_C y⟩ : Subgroup.centralizer ({QuotientGroup.mk A} : Set PGL(2, K))) ^ (r ^ k) = 1 := by
          apply Subtype.ext; rw [Subgroup.coe_pow]
          have h1 := pow_orderOf_eq_one y; rw [hk] at h1
          exact congr_arg Subtype.val h1
        exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hy_pow, map_one])
      have hord_2 : orderOf (χ ⟨y.1, hP_le_C y⟩) ∣ 2 := by
        have : (χ ⟨y.1, hP_le_C y⟩) ^ 2 = 1 := by
          apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]
          simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]
        exact orderOf_dvd_of_pow_eq_one this
      have hcop_r2 : Nat.Coprime (r ^ k) 2 := ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_left k
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop_r2 ▸ Nat.dvd_gcd hord_rk hord_2))
    have hnot_unip : ¬ ∃ lam : K, (A.1 - lam • (1 : Matrix (Fin 2) (Fin 2) K)) * (A.1 - lam • 1) = 0 := fun hunip => by
      have hmk_p := ((hH0_struct A hA_ns).1 hunip).2
      rw [hA] at hmk_p
      have hord_p : orderOf x = p := orderOf_eq_prime hmk_p hx_ne1
      obtain ⟨k, hk⟩ := P.isPGroup'.exists_orderOf_eq_pow z.1
      have heq : p = r ^ k := by rw [← hord_p, Subgroup.orderOf_coe z.1, hk]
      have hk_ne : k ≠ 0 := fun hk0 => by rw [hk0, pow_zero] at heq; exact hp.ne_one heq
      have hr_dvd : r ∣ p := (dvd_pow_self r hk_ne).trans (heq ▸ dvd_refl p)
      exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp hr_dvd)
    let H0 := (Subgroup.centralizer ({A} : Set (Matrix.GeneralLinearGroup (Fin 2) K))).map
      (QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K)))
    have hH0_cyc : IsCyclic H0 := (hH0_struct A hA_ns).2 hnot_unip
    let emb : P →* H0 := { toFun := fun y => ⟨y.1, hP_le_H0 y⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
    have hemb_inj : Function.Injective emb := fun a b h => Subtype.ext (congr_arg (fun z : H0 => z.1) h)
    exact isCyclic_of_injective_hom_pgl2 hH0_cyc emb hemb_inj

/-- Any subgroup of `PGL(2, K)` (in particular `PSL(2, K)`) satisfies Condition `(F)` and has all odd
nondefining Sylow subgroups cyclic! -/
lemma psl2_hasConditionF_and_odd_sylow (K : Type*) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    HasConditionF (PSL(2, K)) ∧
    (∀ (r : ℕ), r.Prime → r ≠ 2 → r ≠ p → ∀ P : Sylow r (PSL(2, K)), IsCyclic P) := by
  obtain ⟨hF_PGL, hOdd_PGL⟩ := pgl2_centralizer_structure K p
  have htoPGL_inj : Function.Injective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)) := by
    by_cases h2 : (2 : K) = 0
    · obtain ⟨⟨e⟩, _⟩ := card_PSL2_field_even K h2
      rw [injective_iff_map_eq_one]; intro x hx
      induction x using QuotientGroup.induction_on with
      | H A =>
        obtain ⟨c, hc⟩ := gl2_center_eq_scalar _ ((QuotientGroup.eq_one_iff _).mp hx)
        have hc2 : (c : K) ^ 2 = 1 := by
          have hdet := A.2; have hM : A.1 = Matrix.scalar (Fin 2) (c : K) := congr_arg Units.val hc
          rw [hM] at hdet; simpa [Matrix.det_fin_two, Matrix.scalar_apply, sq] using hdet
        have hc1 : (c : K) = 1 := by
          have h2c : (2 : K) * (c : K) = 0 := by rw [h2, zero_mul]
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (show ((c : K) - 1) ^ 2 = 0 by linear_combination hc2 - h2c + h2))
        have hA1 : A = 1 := Subtype.ext (by
          have hM : A.1 = Matrix.scalar (Fin 2) (c : K) := congr_arg Units.val hc
          rw [hM, hc1]; ext i j; rcases fin2_cases_p i with rfl | rfl <;> rcases fin2_cases_p j with rfl | rfl <;>
            simp [Matrix.scalar_apply])
        rw [hA1]; rfl
    · exact (card_PSL2_field_odd K h2).2
  let φ := Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)
  constructor
  · intro H hH_nilp hH_mix
    let H' : Subgroup (PGL(2, K)) := H.map φ
    let eH : H ≃* H' := H.equivMapOfInjective φ htoPGL_inj
    have hH'_nilp : Group.IsNilpotent H' := Group.nilpotent_of_surjective eH.toMonoidHom eH.surjective
    rcases hH_mix with ⟨p', q', hp', hq', hne, hd1, hd2⟩
    have hH'_cyc : IsCyclic H' := hF_PGL H' hH'_nilp
      ⟨p', q', hp', hq', hne, by rwa [← Nat.card_congr eH.toEquiv], by rwa [← Nat.card_congr eH.toEquiv]⟩
    exact isCyclic_of_surjective eH.symm.toMonoidHom eH.symm.surjective
  · intro r hr hr2 hrp P
    have : Fact r.Prime := ⟨hr⟩
    let P' : Subgroup (PGL(2, K)) := (P : Subgroup (PSL(2, K))).map φ
    let eP : P ≃* P' := (P : Subgroup (PSL(2, K))).equivMapOfInjective φ htoPGL_inj
    have hP'_p : IsPGroup r P' := P.isPGroup'.of_surjective eP.toMonoidHom eP.surjective
    obtain ⟨Q, hQ⟩ := hP'_p.exists_le_sylow
    have hQ_cyc : IsCyclic Q := hOdd_PGL r hr hr2 hrp Q
    let emb : P' →* Q := { toFun := fun x => ⟨x.1, hQ x.2⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
    have hemb_inj : Function.Injective emb := fun a b h => Subtype.ext (congr_arg (fun z : Q => z.1) h)
    let eImg : P' ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict
      ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
    have hP'_cyc : IsCyclic P' := isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective
    exact isCyclic_of_surjective eP.symm.toMonoidHom eP.symm.surjective

end Rukolaine.Proofs
