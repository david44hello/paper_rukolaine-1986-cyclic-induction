/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring
public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.PGroupDichotomy
public import Rukolaine.Proofs.SolvableProp35Helpers
public import Rukolaine.Proofs.TausskyTheorem
public import Rukolaine.Proofs.Theorem11

/-!
# Sufficiency for `SL_2(p)`, `2^- · PGL_2(p)`, and Condition `(F)` for `PSL_2(q)`

This CFSG-free module proves:
- `centralizer_SL2_semisimple_cyclic`: for any finite field `K` of characteristic `p` and any
  `M ∈ SL(2, K)` of odd prime order `q ≠ p`, `C_{SL(2, K)}(M)` is cyclic.
- `hasPropertyR_of_le_SL2_odd_cyclic`: every subgroup `G ≤ SL(2, K)` (`K` finite field of odd
  characteristic) whose odd Sylow subgroups are all cyclic satisfies `HasPropertyR G`.
- `hasPropertyR_SL2_prime` and `hasPropertyR_TwoMinusPGL2_prime`: Proposition 5.2 sufficiency
  for all primes `p ≥ 5`.
- `hasConditionF_PSL2`: `HasConditionF (PSL(2, GaloisField p f))` for all prime powers `p^f ≥ 4`
  (used in Proposition 4.2).
-/

@[expose] public section

noncomputable section

open scoped Classical MatrixGroups

namespace Rukolaine.Proofs

/-! ## Section 1: `2 × 2` Matrix Centralizers Over Finite Fields -/

section Matrix2Centralizers

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · left; rfl
  · right; rfl

lemma mat2_comm_in_alg {K : Type*} [Field K] (M X : Matrix (Fin 2) (Fin 2) K)
    (hM_ns : ¬ ∃ c : K, M = Matrix.scalar (Fin 2) c)
    (hXM : X * M = M * X) :
    ∃ a b : K, X = a • (1 : Matrix (Fin 2) (Fin 2) K) + b • M := by
  have h01_eq := congr_fun (congr_fun hXM 0) 1
  have h10_eq := congr_fun (congr_fun hXM 1) 0
  have h00_eq := congr_fun (congr_fun hXM 0) 0
  have h11_eq := congr_fun (congr_fun hXM 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h01_eq h10_eq h00_eq h11_eq
  by_cases hg01 : M 0 1 ≠ 0
  · refine ⟨X 0 0 - (X 0 1 / M 0 1) * M 0 0, X 0 1 / M 0 1, ?_⟩
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, zero_add]
    · ring
    · field_simp [hg01]
    · have h1 : X 0 1 * M 1 0 = M 0 1 * X 1 0 := by linear_combination h00_eq
      field_simp [hg01]; linear_combination h1.symm
    · have h1 : (X 0 0 - X 1 1) * M 0 1 = X 0 1 * (M 0 0 - M 1 1) := by linear_combination h01_eq
      field_simp [hg01]; linear_combination -h1
  · push Not at hg01
    by_cases hg10 : M 1 0 ≠ 0
    · refine ⟨X 0 0 - (X 1 0 / M 1 0) * M 0 0, X 1 0 / M 1 0, ?_⟩
      ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, zero_add]
      · ring
      · have h1 : X 0 1 * M 1 0 = 0 := by rw [hg01] at h00_eq; linear_combination h00_eq
        have hx01 : X 0 1 = 0 := (mul_eq_zero.mp h1).resolve_right hg10
        simp [hg01, hx01]
      · field_simp [hg10]
      · have h1 : (X 1 1 - X 0 0) * M 1 0 = X 1 0 * (M 1 1 - M 0 0) := by linear_combination h10_eq
        field_simp [hg10]; linear_combination h1
    · push Not at hg10
      have hdiag_ne : M 0 0 ≠ M 1 1 := fun heq => hM_ns ⟨M 0 0, by
        ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [Matrix.scalar_apply, hg01, hg10, heq]⟩
      have hdiff : M 0 0 - M 1 1 ≠ 0 := sub_ne_zero.mpr hdiag_ne
      have hx01 : X 0 1 = 0 := by
        rw [hg01] at h01_eq
        exact (mul_eq_zero.mp (show X 0 1 * (M 0 0 - M 1 1) = 0 by linear_combination -h01_eq)).resolve_right hdiff
      have hx10 : X 1 0 = 0 := by
        rw [hg10] at h10_eq
        exact (mul_eq_zero.mp (show X 1 0 * (M 0 0 - M 1 1) = 0 by linear_combination h10_eq)).resolve_right hdiff
      refine ⟨(X 1 1 * M 0 0 - X 0 0 * M 1 1) / (M 0 0 - M 1 1), (X 0 0 - X 1 1) / (M 0 0 - M 1 1), ?_⟩
      ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, zero_add, hg01, hg10, hx01, hx10]
      · field_simp [hdiff]; ring
      · field_simp [hdiff]; ring

lemma mat2_comm_nonscalar_pub {K : Type*} [Field K] (g M N : Matrix (Fin 2) (Fin 2) K)
    (hg_ns : ¬ ∃ c : K, g = Matrix.scalar (Fin 2) c)
    (hMg : M * g = g * M) (hNg : N * g = g * N) : M * N = N * M := by
  obtain ⟨a₁, b₁, rfl⟩ := mat2_comm_in_alg g M hg_ns hMg
  obtain ⟨a₂, b₂, rfl⟩ := mat2_comm_in_alg g N hg_ns hNg
  ext i j
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma sl2_unique_involution {K : Type*} [Field K] (hchar2 : (2 : K) ≠ 0)
    (M : SL(2, K)) (hsq : M ^ 2 = 1) (hne1 : M ≠ 1) : M = -1 := by
  have hM_det : M.1.det = 1 := M.2
  have hM_sq : M.1 * M.1 = 1 := by simpa [sq] using congr_arg Subtype.val hsq
  have hM_ne1 : M.1 ≠ 1 := fun h => hne1 (Subtype.ext h)
  have hCH : M.1 * M.1 - (M.1 0 0 + M.1 1 1) • M.1 + M.1.det • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.det_fin_two, Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_two, smul_eq_mul,
        ↓reduceIte, zero_ne_one, one_ne_zero]; ring)
  rw [hM_sq, hM_det, one_smul] at hCH
  have htr_ne : M.1 0 0 + M.1 1 1 ≠ 0 := fun htr => by
    rw [htr, zero_smul, sub_zero] at hCH
    have h00 := congr_fun (congr_fun hCH 0) 0; simp at h00
    exact hchar2 (by linear_combination h00)
  have hM_sc : M.1 = (2 / (M.1 0 0 + M.1 1 1)) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    have h1 : (M.1 0 0 + M.1 1 1) • M.1 = (2 : K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext i j; have hij := congr_fun (congr_fun hCH i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
      linear_combination -hij
    calc M.1 = (M.1 0 0 + M.1 1 1)⁻¹ • ((M.1 0 0 + M.1 1 1) • M.1) := (inv_smul_smul₀ htr_ne M.1).symm
      _ = (M.1 0 0 + M.1 1 1)⁻¹ • ((2 : K) • (1 : Matrix (Fin 2) (Fin 2) K)) := by rw [h1]
      _ = (2 / (M.1 0 0 + M.1 1 1)) • (1 : Matrix (Fin 2) (Fin 2) K) := by rw [smul_smul, div_eq_inv_mul, mul_comm]
  let c : K := 2 / (M.1 0 0 + M.1 1 1)
  have hc_sq : c ^ 2 = 1 := by
    have h00 := congr_fun (congr_fun hM_sq 0) 0
    rw [hM_sc] at h00; simpa [c, sq, Matrix.mul_apply, Fin.sum_univ_two] using h00
  rcases sq_eq_one_iff.mp hc_sq with hc1 | hcm1
  · exfalso; apply hM_ne1; rw [hM_sc]; change c • (1 : Matrix (Fin 2) (Fin 2) K) = 1; rw [hc1, one_smul]
  · apply Subtype.ext; change M.1 = -1; rw [hM_sc]; change c • (1 : Matrix (Fin 2) (Fin 2) K) = -1
    rw [hcm1, neg_one_smul]

/-- For a finite field `K` of characteristic `p` and any `M ∈ SL(2, K)` of odd prime order `q ≠ p`,
the centralizer `C_{SL(2, K)}(M)` is cyclic. -/
lemma centralizer_SL2_semisimple_cyclic {K : Type*} [Field K] [Finite K]
    (p : ℕ) [CharP K p] (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p)
    (M : SL(2, K)) (hM_ord : orderOf M = q) :
    IsCyclic (Subgroup.centralizer ({M} : Set (SL(2, K)))) := by
  let C := Subgroup.centralizer ({M} : Set (SL(2, K)))
  have hM_ns : ¬ ∃ c : K, M.1 = Matrix.scalar (Fin 2) c := by
    rintro ⟨c, hc⟩
    have hc2 : c ^ 2 = 1 := by
      have hdet := M.2; rw [hc] at hdet; simpa [Matrix.det_fin_two, Matrix.scalar_apply, sq] using hdet
    have hM2 : M ^ 2 = 1 := Subtype.ext (by
      change M.1 ^ 2 = 1; rw [sq, hc]; ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, ← sq, hc2])
    have hdvd := orderOf_dvd_of_pow_eq_one hM2; rw [hM_ord] at hdvd
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd)
  let t : K := M.1 0 0 + M.1 1 1
  have hCH : M.1 * M.1 = t • M.1 - (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [t, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero]
    · have hdet := M.2; rw [Matrix.det_fin_two] at hdet; linear_combination -hdet
    · ring
    · ring
    · have hdet := M.2; rw [Matrix.det_fin_two] at hdet; linear_combination -hdet
  have hdisc_ne : t ^ 2 - 4 ≠ 0 := by
    intro h0
    have ht2 : t ^ 2 = (2 : K) ^ 2 := by linear_combination h0
    have hε : ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ t = 2 * ε := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht2 with h | h
      · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
      · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
    rcases hε with ⟨ε, hε_pm, ht_eq⟩
    have hε2 : ε ^ 2 = 1 := by rcases hε_pm with rfl | rfl <;> ring
    have hnilp : (M.1 - ε • (1 : Matrix (Fin 2) (Fin 2) K)) * (M.1 - ε • (1 : Matrix (Fin 2) (Fin 2) K)) = 0 := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, hCH, ht_eq, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]
      rcases hε_pm with rfl | rfl <;> ring
    let N : Matrix (Fin 2) (Fin 2) K := ε • M.1 - 1
    have hN2 : N * N = 0 := by
      have h1 : N = ε • (M.1 - ε • 1) := by dsimp only [N]; rw [smul_sub, smul_smul, ← sq, hε2, one_smul]
      rw [h1, Matrix.smul_mul, Matrix.mul_smul, hnilp, smul_zero, smul_zero]
    have hpow : ∀ n : ℕ, (ε • M.1) ^ n = 1 + (n : K) • N := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : ε • M.1 = 1 + N := by dsimp only [N]; abel
        rw [pow_succ, ih, hstep]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, hN2, smul_zero, add_zero]
        push_cast; rw [add_smul, one_smul]; abel
    have hp_prime : p.Prime := by
      rcases CharP.char_is_prime_or_zero K p with hp | hp0
      · exact hp
      · exfalso; subst hp0
        have : CharZero K := CharP.charP_to_charZero K
        have : Infinite K := CharZero.infinite K
        exact not_finite K
    have hMp : (ε • M.1) ^ p = 1 := by rw [hpow p, CharP.cast_eq_zero K p, zero_smul, add_zero]
    have hM2p : M ^ (2 * p) = 1 := Subtype.ext (by
      change M.1 ^ (2 * p) = 1
      have h1 : (ε • M.1) ^ (2 * p) = (ε ^ 2) ^ p • M.1 ^ (2 * p) := by
        rw [smul_pow, ← pow_mul, mul_comm 2 p, pow_mul]
      rw [mul_comm 2 p, pow_mul, hMp, one_pow, hε2, one_pow, one_smul] at h1
      rw [mul_comm 2 p]; exact h1.symm)
    have hdvd := orderOf_dvd_of_pow_eq_one hM2p; rw [hM_ord] at hdvd
    rcases hq.dvd_mul.mp hdvd with h2 | hp'
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
    · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hp')
  have hcoord_uniq : ∀ a₁ b₁ a₂ b₂ : K,
      a₁ • (1 : Matrix (Fin 2) (Fin 2) K) + b₁ • M.1 = a₂ • 1 + b₂ • M.1 → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ h
    by_cases hb : b₁ = b₂
    · refine ⟨?_, hb⟩; subst hb
      have h1 : (a₁ - a₂) • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
        ext i j; have hij := congr_fun (congr_fun h i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
        linear_combination hij
      have h00 := congr_fun (congr_fun h1 0) 0; simp at h00; exact sub_eq_zero.mp h00
    · exfalso; apply hM_ns
      refine ⟨(a₂ - a₁) / (b₁ - b₂), ?_⟩
      have hdiff : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hb
      ext i j; have hij := congr_fun (congr_fun h i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, smul_eq_mul] at hij ⊢
      have hmul : (b₁ - b₂) * M.1 i j = (a₂ - a₁) * (if i = j then 1 else 0) := by linear_combination hij
      by_cases hij' : i = j
      · subst hij'; simp only [↓reduceIte, mul_one] at hmul ⊢
        field_simp [hdiff]; linear_combination hmul
      · simp only [hij', ↓reduceIte, mul_zero] at hmul ⊢
        exact (mul_eq_zero.mp hmul).resolve_left hdiff
  have hdet_ab : ∀ a b : K, (a • (1 : Matrix (Fin 2) (Fin 2) K) + b • M.1).det = a ^ 2 + a * b * t + b ^ 2 := fun a b => by
    have hdetM := M.2; rw [Matrix.det_fin_two] at hdetM ⊢
    simp only [t, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
      zero_ne_one, one_ne_zero, mul_one, mul_zero, zero_add]
    linear_combination b ^ 2 * hdetM
  -- Split on whether X^2 - t*X + 1 has a root λ ∈ K!
  by_cases hroot : ∃ lam : K, lam ^ 2 - t * lam + 1 = 0
  · rcases hroot with ⟨lam, hlam⟩
    have hlam_ne : lam ≠ 0 := fun h0 => by rw [h0] at hlam; norm_num at hlam
    have hlam_inv : lam + lam⁻¹ = t := by
      have : lam * (lam + lam⁻¹) = lam * t := by rw [mul_add, mul_inv_cancel₀ hlam_ne]; linear_combination hlam
      exact mul_left_cancel₀ hlam_ne this
    have hlam_ne_inv : lam ≠ lam⁻¹ := fun heq => hdisc_ne (by
      have h1 : lam ^ 2 = 1 := by
        have := congr_arg (lam * ·) heq; rwa [mul_inv_cancel₀ hlam_ne, ← sq] at this
      have h2 : t = 2 * lam := by rw [← hlam_inv, ← heq]; ring
      rw [h2]; linear_combination 4 * h1)
    -- Embed C into Kˣ via a•1 + b•M ↦ a + b*lam!
    have hmem_alg : ∀ x : C, ∃ a b : K, x.1.1 = a • (1 : Matrix (Fin 2) (Fin 2) K) + b • M.1 := fun x =>
      mat2_comm_in_alg M.1 x.1.1 hM_ns (congr_arg Subtype.val (Subgroup.mem_centralizer_iff.mp x.2 M rfl)).symm
    let getA (x : C) : K := (hmem_alg x).choose
    let getB (x : C) : K := (hmem_alg x).choose_spec.choose
    have hget (x : C) : x.1.1 = getA x • (1 : Matrix (Fin 2) (Fin 2) K) + getB x • M.1 :=
      (hmem_alg x).choose_spec.choose_spec
    have hval_ne0 : ∀ x : C, getA x + getB x * lam ≠ 0 := fun x h0 => by
      have hdet1 : (getA x) ^ 2 + getA x * getB x * t + (getB x) ^ 2 = 1 := by
        rw [← hdet_ab, ← hget x]; exact x.1.2
      have hfac : (getA x + getB x * lam) * (getA x + getB x * lam⁻¹) = 1 := by
        calc (getA x + getB x * lam) * (getA x + getB x * lam⁻¹)
            = (getA x) ^ 2 + getA x * getB x * (lam + lam⁻¹) + (getB x) ^ 2 * (lam * lam⁻¹) := by ring
          _ = (getA x) ^ 2 + getA x * getB x * t + (getB x) ^ 2 := by rw [hlam_inv, mul_inv_cancel₀ hlam_ne, mul_one]
          _ = 1 := hdet1
      rw [h0, zero_mul] at hfac; exact zero_ne_one hfac
    let φ : C →* Kˣ :=
      { toFun := fun x => Units.mk0 (getA x + getB x * lam) (hval_ne0 x)
        map_one' := Units.ext (by
          have ⟨ha, hb⟩ := hcoord_uniq (getA 1) (getB 1) 1 0 (by rw [← hget 1]; simp)
          change getA 1 + getB 1 * lam = 1; rw [ha, hb]; ring)
        map_mul' := fun x y => Units.ext (by
          have hmul : (x * y).1.1 = (getA x * getA y - getB x * getB y) • (1 : Matrix (Fin 2) (Fin 2) K) +
              (getA x * getB y + getB x * getA y + getB x * getB y * t) • M.1 := by
            change x.1.1 * y.1.1 = _
            rw [hget x, hget y]
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one, hCH]
            ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
          have ⟨ha, hb⟩ := hcoord_uniq (getA (x * y)) (getB (x * y)) _ _ ((hget (x * y)).symm.trans hmul)
          change getA (x * y) + getB (x * y) * lam = (getA x + getB x * lam) * (getA y + getB y * lam)
          rw [ha, hb]; linear_combination -(getB x * getB y) * hlam) }
    have hφ_inj : Function.Injective φ := fun x y hxy => by
      have h1 : getA x + getB x * lam = getA y + getB y * lam := congr_arg Units.val hxy
      have hfac : ∀ z : C, (getA z + getB z * lam) * (getA z + getB z * lam⁻¹) = 1 := fun z => by
        have hdet1 : (getA z) ^ 2 + getA z * getB z * t + (getB z) ^ 2 = 1 := by
          rw [← hdet_ab, ← hget z]; exact z.1.2
        calc (getA z + getB z * lam) * (getA z + getB z * lam⁻¹)
            = (getA z) ^ 2 + getA z * getB z * (lam + lam⁻¹) + (getB z) ^ 2 * (lam * lam⁻¹) := by ring
          _ = 1 := by rw [hlam_inv, mul_inv_cancel₀ hlam_ne, mul_one]; exact hdet1
      have h2 : getA x + getB x * lam⁻¹ = getA y + getB y * lam⁻¹ :=
        mul_left_cancel₀ (hval_ne0 x) (by rw [hfac x, h1, hfac y])
      have hb : getB x = getB y := by
        have : (getB x - getB y) * (lam - lam⁻¹) = 0 := by linear_combination h1 - h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hlam_ne_inv))
      have ha : getA x = getA y := by rw [hb] at h1; linear_combination h1
      exact Subtype.ext (Subtype.ext (by rw [hget x, hget y, ha, hb]))
    let eC : C ≃* φ.range := MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h => hφ_inj (congr_arg Subtype.val h), φ.rangeRestrict_surjective⟩
    exact isCyclic_of_surjective eC.symm.toMonoidHom eC.symm.surjective
  · -- Case B: X^2 - t*X + 1 has NO root in K => K[M] is a finite field, so C ↪ (K[M])ˣ is cyclic!
    push Not at hroot
    let R : Subring (Matrix (Fin 2) (Fin 2) K) :=
      { carrier := {X | ∃ a b : K, X = a • (1 : Matrix (Fin 2) (Fin 2) K) + b • M.1}
        one_mem' := ⟨1, 0, by simp⟩
        zero_mem' := ⟨0, 0, by simp⟩
        add_mem' := by rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩; exact ⟨a₁ + a₂, b₁ + b₂, by rw [add_smul, add_smul]; abel⟩
        neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by rw [neg_smul, neg_smul]; abel⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * t, ?_⟩
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, hCH]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring }
    let _ : CommRing R :=
      { (inferInstance : Ring R) with
        mul_comm := fun ⟨X, a₁, b₁, hX⟩ ⟨Y, a₂, b₂, hY⟩ => Subtype.ext (by
          change X * Y = Y * X; rw [hX, hY]; ext i j
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring) }
    have hR_unit : ∀ x : R, x ≠ 0 → IsUnit x := fun ⟨X, a, b, hX⟩ hne => by
      have hd_ne : a ^ 2 + a * b * t + b ^ 2 ≠ 0 := by
        intro h0
        by_cases hb : b = 0
        · subst hb; simp at h0; apply hne; apply Subtype.ext; change X = 0; rw [hX, h0]; simp
        · apply hroot (-a / b)
          have h1 : (-a / b) ^ 2 - t * (-a / b) + 1 = (a ^ 2 + a * b * t + b ^ 2) / b ^ 2 := by
            field_simp [hb]; ring
          rw [h1, h0, zero_div]
      let d := a ^ 2 + a * b * t + b ^ 2
      let invX : R := ⟨(d⁻¹ * (a + b * t)) • (1 : Matrix (Fin 2) (Fin 2) K) + (-(d⁻¹ * b)) • M.1, _, _, rfl⟩
      refine isUnit_iff_exists_inv.mpr ⟨invX, Subtype.ext ?_⟩
      change X * invX.1 = 1; rw [hX]
      dsimp only [invX]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hCH]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, mul_one]; field_simp [d, hd_ne]; ring
      · simp only [hij, ↓reduceIte, mul_zero]; field_simp [d, hd_ne]; ring
    have hR_nt : Nontrivial R := ⟨⟨1, 0, fun h => zero_ne_one (congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0).symm⟩⟩
    have hField : IsField R :=
      { exists_pair_ne := exists_pair_ne R
        mul_comm := mul_comm
        mul_inv_cancel := fun {x} hx => by
          obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (hR_unit x hx)
          exact ⟨u, hu⟩ }
    let _ : Field R := hField.toField
    have : Finite R := Subtype.finite
    let φ : C →* Rˣ :=
      { toFun := fun x =>
          { val := ⟨x.1.1, mat2_comm_in_alg M.1 x.1.1 hM_ns (congr_arg Subtype.val (Subgroup.mem_centralizer_iff.mp x.2 M rfl)).symm⟩
            inv := ⟨x⁻¹.1.1, mat2_comm_in_alg M.1 x⁻¹.1.1 hM_ns (congr_arg Subtype.val (Subgroup.mem_centralizer_iff.mp x⁻¹.2 M rfl)).symm⟩
            val_inv := Subtype.ext (by change x.1.1 * x⁻¹.1.1 = 1; exact congr_arg Subtype.val (mul_inv_cancel x.1))
            inv_val := Subtype.ext (by change x⁻¹.1.1 * x.1.1 = 1; exact congr_arg Subtype.val (inv_mul_cancel x.1)) }
        map_one' := Units.ext (Subtype.ext rfl)
        map_mul' := fun a b => Units.ext (Subtype.ext rfl) }
    have hφ_inj : Function.Injective φ := fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun u : Rˣ => u.1.1) h))
    let eC : C ≃* φ.range := MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h => hφ_inj (congr_arg Subtype.val h), φ.rangeRestrict_surjective⟩
    exact isCyclic_of_surjective eC.symm.toMonoidHom eC.symm.surjective

/-- Every odd Sylow `q`-subgroup (`q ≠ char K`) of `SL(2, K)` is cyclic. -/
lemma isCyclic_sylow_SL2_odd_coprime {K : Type*} [Field K] [Finite K]
    (p : ℕ) [CharP K p] (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hqp : q ≠ p)
    (Q : Sylow q (SL(2, K))) : IsCyclic Q := by
  by_cases hnt : Nontrivial Q
  · have hZ_nt : Nontrivial (Subgroup.center Q) := Q.isPGroup'.center_nontrivial
    have hZ_p : IsPGroup q (Subgroup.center Q) := Q.isPGroup'.of_injective (Subgroup.center Q).subtype Subtype.val_injective
    have hq_dvd : q ∣ Nat.card (Subgroup.center Q) := by
      rcases hZ_p.card_eq_or_dvd with h1 | hdvd
      · exfalso; exact not_subsingleton (Subgroup.center Q) (Nat.card_eq_one_iff_unique.mp h1).1
      · exact hdvd
    obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card' q hq_dvd
    have hz_ord_SL : orderOf z.1.1 = q := by
      rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]; exact hz_ord
    have hC_cyc := centralizer_SL2_semisimple_cyclic p q Fact.out hq2 hqp z.1.1 hz_ord_SL
    let emb : Q →* Subgroup.centralizer ({z.1.1} : Set (SL(2, K))) :=
      { toFun := fun x => ⟨x.1, Subgroup.mem_centralizer_iff.mpr fun y hy => by
          rw [Set.mem_singleton_iff.mp hy]
          exact (congr_arg Subtype.val (Subgroup.mem_center_iff.mp z.2 x)).symm⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
    have hemb_inj : Function.Injective emb := fun a b h =>
      Subtype.ext (congr_arg (fun u : Subgroup.centralizer ({z.1.1} : Set (SL(2, K))) => u.1) h)
    let eQ : Q ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict
      ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
    exact isCyclic_of_surjective eQ.symm.toMonoidHom eQ.symm.surjective
  · rw [not_nontrivial_iff_subsingleton] at hnt; exact inferInstance

end Matrix2Centralizers

/-! ## Section 2: Master Theorem for Subgroups of `SL(2, K)` (`char K ≠ 2`) -/

section SL2Master

/-- **Master Sufficiency Theorem for Subgroups of `SL(2, K)` (`char K ≠ 2`)**:
every subgroup `G ≤ SL(2, K)` whose odd Sylow subgroups are all cyclic satisfies `HasPropertyR G`. -/
theorem hasPropertyR_of_le_SL2_odd_cyclic {K : Type} [Field K] [Finite K]
    (hchar2 : (2 : K) ≠ 0) (G : Subgroup (SL(2, K)))
    (hOddCyc : ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ∀ Q : Sylow q G, IsCyclic Q) :
    HasPropertyR G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Step 1: Condition (F) holds for G!
  have hGF : HasConditionF G := by
    intro H hH_nilp ⟨q₁, q₂, hq₁, hq₂, hne, hq₁_dvd, hq₂_dvd⟩
    obtain ⟨q, hq, hq2, hq_dvd⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ Nat.card H := by
      by_cases h1 : q₁ = 2
      · exact ⟨q₂, hq₂, h1 ▸ hne.symm, hq₂_dvd⟩
      · exact ⟨q₁, hq₁, h1, hq₁_dvd⟩
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨gH, hgH_ord⟩ := exists_prime_orderOf_dvd_card' q hq_dvd
    have hg_ord_SL : orderOf gH.1.1 = q := by rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]; exact hgH_ord
    have hg_ns : ¬ ∃ c : K, gH.1.1.1 = Matrix.scalar (Fin 2) c := by
      rintro ⟨c, hc⟩
      have hc2 : c ^ 2 = 1 := by
        have hdet := gH.1.1.2; rw [hc] at hdet; simpa [Matrix.det_fin_two, Matrix.scalar_apply, sq] using hdet
      have hg2 : gH.1.1 ^ 2 = 1 := Subtype.ext (by
        change gH.1.1.1 ^ 2 = 1; rw [sq, hc]; ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, ← sq, hc2])
      have hdvd := orderOf_dvd_of_pow_eq_one hg2; rw [hg_ord_SL] at hdvd
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd)
    apply isCyclic_of_nilpotent_sylows_cyclic hH_nilp
    intro r hr R
    by_cases hr2 : r = 2
    · subst hr2
      have : Group.IsNilpotent H := hH_nilp
      have hR_norm : (R : Subgroup H).Normal := inferInstance
      obtain ⟨Qq⟩ := (inferInstance : Nonempty (Sylow q H))
      have hQq_norm : (Qq : Subgroup H).Normal := inferInstance
      have hgH_in_Qq : gH ∈ (Qq : Subgroup H) := by
        have hpg : IsPGroup q (Subgroup.zpowers gH) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hgH_ord, pow_one])
        obtain ⟨Q', hQ'⟩ := hpg.exists_le_sylow
        obtain ⟨u, hu⟩ := MulAction.exists_smul_eq H Qq Q'
        have hEq : Q' = Qq := by
          apply Sylow.ext; rw [← hu, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
          ext x; change x ∈ (Qq : Subgroup H).map (MulAut.conj u).toMonoidHom ↔ x ∈ (Qq : Subgroup H)
          rw [Subgroup.mem_map]; constructor
          · rintro ⟨a, ha, rfl⟩; exact hQq_norm.conj_mem a ha u
          · intro hx; exact ⟨u⁻¹ * x * u, by simpa [mul_assoc] using hQq_norm.conj_mem' x hx u, by change u * (u⁻¹ * x * u) * u⁻¹ = x; group⟩
        exact hEq ▸ hQ' (Subgroup.mem_zpowers gH)
      have hR_comm_g : ∀ x : R, x.1 * gH = gH * x.1 := fun x => by
        have hcomm_mem : x.1 * gH * x.1⁻¹ * gH⁻¹ ∈ (R : Subgroup H) ⊓ (Qq : Subgroup H) :=
          ⟨(show x.1 * gH * x.1⁻¹ * gH⁻¹ = x.1 * (gH * x.1⁻¹ * gH⁻¹) by group) ▸
              R.mul_mem x.2 (hR_norm.conj_mem x.1⁻¹ (R.inv_mem x.2) gH),
           Qq.mul_mem (hQq_norm.conj_mem gH hgH_in_Qq x.1) (Qq.inv_mem hgH_in_Qq)⟩
        have hdisj : (R : Subgroup H) ⊓ (Qq : Subgroup H) = ⊥ := by
          rw [eq_bot_iff]; intro y ⟨hyR, hyQ⟩
          obtain ⟨a, ha⟩ := R.isPGroup'.exists_card_eq
          obtain ⟨b, hb⟩ := Qq.isPGroup'.exists_card_eq
          have hd1 : orderOf y ∣ 2 ^ a := by
            let _ : Fintype R := Fintype.ofFinite R
            have hord := Subgroup.orderOf_coe (⟨y, hyR⟩ : R)
            change orderOf y = orderOf (⟨y, hyR⟩ : R) at hord
            rw [hord, ← ha, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
          have hd2 : orderOf y ∣ q ^ b := by
            let _ : Fintype Qq := Fintype.ofFinite Qq
            have hord := Subgroup.orderOf_coe (⟨y, hyQ⟩ : Qq)
            change orderOf y = orderOf (⟨y, hyQ⟩ : Qq) at hord
            rw [hord, ← hb, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
          have hcop : Nat.Coprime (2 ^ a) (q ^ b) :=
            ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm).pow_left a).pow_right b
          exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2)))
        have h1 : x.1 * gH * x.1⁻¹ * gH⁻¹ = 1 := Subgroup.mem_bot.mp (hdisj ▸ hcomm_mem)
        calc x.1 * gH = (x.1 * gH * x.1⁻¹ * gH⁻¹) * gH * x.1 := by group
          _ = gH * x.1 := by rw [h1, one_mul]
      have hR_ab : IsMulCommutative R := ⟨⟨fun a b => Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (
        mat2_comm_nonscalar_pub gH.1.1.1 a.1.1.1.1 b.1.1.1.1 hg_ns
          (congr_arg (fun u : H => u.1.1.1) (hR_comm_g a))
          (congr_arg (fun u : H => u.1.1.1) (hR_comm_g b))))))⟩⟩
      by_contra hR_nc
      rcases noncyclic_pgroup_contains_elem_sq_or_quaternion Nat.prime_two R.isPGroup' hR_nc with ⟨E, ⟨eE⟩⟩ | ⟨_, m, hm, ⟨eQ⟩⟩
      · -- E ≃* C_2^2 has two distinct involutions, contradicting sl2_unique_involution!
        let u1 : E := eE.symm (Multiplicative.ofAdd ![1, 0])
        let u2 : E := eE.symm (Multiplicative.ofAdd ![0, 1])
        have hu1_sq : u1.1.1.1.1 ^ 2 = 1 := by
          have : u1 ^ 2 = 1 := eE.injective (by
            rw [map_pow, map_one, eE.apply_symm_apply]; apply Multiplicative.toAdd.injective
            rw [toAdd_pow, toAdd_ofAdd, toAdd_one]; ext i
            rcases fin2_cases i with rfl | rfl <;> (simp [nsmul_eq_mul]; try rfl))
          exact congr_arg (fun w : E => w.1.1.1.1) this
        have hu2_sq : u2.1.1.1.1 ^ 2 = 1 := by
          have : u2 ^ 2 = 1 := eE.injective (by
            rw [map_pow, map_one, eE.apply_symm_apply]; apply Multiplicative.toAdd.injective
            rw [toAdd_pow, toAdd_ofAdd, toAdd_one]; ext i
            rcases fin2_cases i with rfl | rfl <;> (simp [nsmul_eq_mul]; try rfl))
          exact congr_arg (fun w : E => w.1.1.1.1) this
        have hu1_ne1 : u1.1.1.1.1 ≠ 1 := fun h => by
          have : u1 = 1 := Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext h)))
          have h0 := congr_arg (fun w : E => Multiplicative.toAdd (eE w) 0) this; simp [u1] at h0
        have hu2_ne1 : u2.1.1.1.1 ≠ 1 := fun h => by
          have : u2 = 1 := Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext h)))
          have h1 := congr_arg (fun w : E => Multiplicative.toAdd (eE w) 1) this; simp [u2] at h1
        have heq : u1 = u2 := Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext
          ((sl2_unique_involution hchar2 _ hu1_sq hu1_ne1).trans (sl2_unique_involution hchar2 _ hu2_sq hu2_ne1).symm))))
        have h0 := congr_arg (fun w : E => Multiplicative.toAdd (eE w) 0) heq; simp [u1, u2] at h0
      · -- R abelian cannot be Q_{2^(m-1)} (m ≥ 2)!
        have : NeZero (2 * 2 ^ (m - 1)) := ⟨by positivity⟩
        have hcomm : QuaternionGroup.a (1 : ZMod (2 * 2 ^ (m - 1))) * QuaternionGroup.xa 0 =
            QuaternionGroup.xa 0 * QuaternionGroup.a 1 :=
          eQ.symm.injective (by rw [map_mul, map_mul]; exact hR_ab.is_comm.comm _ _)
        change QuaternionGroup.xa (0 - (1 : ZMod (2 * 2 ^ (m - 1)))) = QuaternionGroup.xa (0 + 1) at hcomm
        have h2 : (2 : ZMod (2 * 2 ^ (m - 1))) = 0 := by have := QuaternionGroup.xa.inj hcomm; linear_combination -this
        have hdvd : 2 * 2 ^ (m - 1) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp h2
        have h4 : 4 ≤ 2 * 2 ^ (m - 1) := by have : 2 ≤ 2 ^ (m - 1) := Nat.le_self_pow (by omega) 2; omega
        have := Nat.le_of_dvd (by decide) hdvd; omega
    · -- r odd: R embeds in a Sylow r-subgroup of G, which is cyclic by hOddCyc!
      obtain ⟨RG, hR_le⟩ := (R.isPGroup'.map H.subtype).exists_le_sylow
      have hRG_cyc : IsCyclic RG := hOddCyc r hr2 RG
      let f : R →* RG := { toFun := fun x => ⟨x.1.1, hR_le ⟨x.1, x.2, rfl⟩⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
      have hf_inj : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : RG => z.1) h))
      let eR : R ≃* f.range := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
      exact isCyclic_of_surjective eR.symm.toMonoidHom eR.symm.surjective
  -- Step 2: Apply Theorem 1.1!
  rw [thm_1_1_local_proved.2.1]
  intro q hq hdvd Q hQ_nc
  refine ⟨(hasConditionF_tfae_proved.1.mp hGF) q hq.out hdvd, ?_⟩
  have hq2 : q = 2 := by by_contra hne; exact hQ_nc (hOddCyc q hne Q)
  subst hq2
  -- Q is a noncyclic 2-group with unique involution => Q ≃* QuaternionGroup (2^(m-1)), hence HasPropertyR Q => HasFusionCondition Q!
  have hQ_R : HasPropertyR Q := by
    rcases noncyclic_pgroup_contains_elem_sq_or_quaternion Nat.prime_two Q.isPGroup' hQ_nc with ⟨E, ⟨eE⟩⟩ | ⟨_, m, hm, ⟨eQ⟩⟩
    · exfalso
      let u1 : E := eE.symm (Multiplicative.ofAdd ![1, 0])
      let u2 : E := eE.symm (Multiplicative.ofAdd ![0, 1])
      have hu1_sq : u1.1.1.1 ^ 2 = 1 := by
        have : u1 ^ 2 = 1 := eE.injective (by
          rw [map_pow, map_one, eE.apply_symm_apply]; apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_ofAdd, toAdd_one]; ext i
          rcases fin2_cases i with rfl | rfl <;> (simp [nsmul_eq_mul]; try rfl))
        exact congr_arg (fun w : E => w.1.1.1) this
      have hu2_sq : u2.1.1.1 ^ 2 = 1 := by
        have : u2 ^ 2 = 1 := eE.injective (by
          rw [map_pow, map_one, eE.apply_symm_apply]; apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_ofAdd, toAdd_one]; ext i
          rcases fin2_cases i with rfl | rfl <;> (simp [nsmul_eq_mul]; try rfl))
        exact congr_arg (fun w : E => w.1.1.1) this
      have hu1_ne1 : u1.1.1.1 ≠ 1 := fun h => by
        have : u1 = 1 := Subtype.ext (Subtype.ext (Subtype.ext h))
        have h0 := congr_arg (fun w : E => Multiplicative.toAdd (eE w) 0) this; simp [u1] at h0
      have hu2_ne1 : u2.1.1.1 ≠ 1 := fun h => by
        have : u2 = 1 := Subtype.ext (Subtype.ext (Subtype.ext h))
        have h1 := congr_arg (fun w : E => Multiplicative.toAdd (eE w) 1) this; simp [u2] at h1
      have heq : u1 = u2 := Subtype.ext (Subtype.ext (Subtype.ext
        ((sl2_unique_involution hchar2 _ hu1_sq hu1_ne1).trans (sl2_unique_involution hchar2 _ hu2_sq hu2_ne1).symm)))
      have h0 := congr_arg (fun w : E => Multiplicative.toAdd (eE w) 0) heq; simp [u1, u2] at h0
    · have hQ_nilp : Group.IsNilpotent Q := Q.isPGroup'.isNilpotent
      have heq_sub : m + 1 - 2 = m - 1 := by omega
      exact (lem_2_7_part1_proved Q hQ_nilp).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m + 1, by omega, by rw [heq_sub]; exact ⟨eQ⟩⟩))))
  intro θ hθ
  obtain ⟨c, hα⟩ := hQ_R θ hθ.1
  exact ⟨c, θ - (c : ℂ) • trivChar Q, hα, 0, zero_mem _, by simp⟩

end SL2Master

/-! ## Section 3: Sufficiency for `SL_2(p)` and `2^- · PGL_2(p)` (`p ≥ 5` prime) -/

section Prop52Sufficiency

/-- `|SL(2, ZMod p)| = p * (p^2 - 1)` for every prime `p`. -/
lemma card_SL2_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card (SL(2, ZMod p)) = p * (p ^ 2 - 1) := by
  -- Bijection between SL(2, ZMod p) and {v : Fin 2 → ZMod p // v ≠ 0} × ZMod p:
  -- column 1 is v ≠ 0 (p^2 - 1 choices); column 2 has det(v, w) = 1 (affine line of p choices)!
  let NZ := {v : Fin 2 → ZMod p // v ≠ 0}
  have hNZ_card : Nat.card NZ = p ^ 2 - 1 := by
    let _ : Fintype (Fin 2 → ZMod p) := inferInstance
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp [ZMod.card]
  let pickW (v : NZ) : Fin 2 → ZMod p :=
    if h0 : v.1 0 ≠ 0 then ![0, (v.1 0)⁻¹] else ![-(v.1 1)⁻¹, 0]
  have hpickW_det : ∀ v : NZ, v.1 0 * pickW v 1 - v.1 1 * pickW v 0 = 1 := fun v => by
    dsimp only [pickW]; split_ifs with h0
    · simp [mul_inv_cancel₀ h0]
    · push Not at h0
      have h1 : v.1 1 ≠ 0 := fun h10 => v.2 (by ext i; fin_cases i <;> assumption)
      simp [h0, mul_inv_cancel₀ h1]
  let e : NZ × ZMod p ≃ SL(2, ZMod p) :=
    { toFun := fun ⟨v, t⟩ =>
        ⟨Matrix.of ![![v.1 0, pickW v 0 + t * v.1 0], ![v.1 1, pickW v 1 + t * v.1 1]], by
          rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hd := hpickW_det v; linear_combination hd⟩
      invFun := fun M =>
        let v : NZ := ⟨![M.1 0 0, M.1 1 0], fun h => by
          have h0 : M.1 0 0 = 0 := congr_fun h 0
          have h1 : M.1 1 0 = 0 := congr_fun h 1
          have hdet := M.2; rw [Matrix.det_fin_two, h0, h1] at hdet; simp at hdet⟩
        let t : ZMod p := if M.1 0 0 ≠ 0 then (M.1 0 1 - pickW v 0) / M.1 0 0 else (M.1 1 1 - pickW v 1) / M.1 1 0
        (v, t)
      left_inv := fun ⟨v, t⟩ => by
        have hv_eq : (⟨![v.1 0, v.1 1], fun h => by
            have h0 : v.1 0 = 0 := congr_fun h 0
            have h1 : v.1 1 = 0 := congr_fun h 1
            exact v.2 (by ext i; fin_cases i <;> assumption)⟩ : NZ) = v := Subtype.ext (by ext i; fin_cases i <;> rfl)
        apply Prod.ext
        · exact hv_eq
        · dsimp only
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hv_eq]
          split_ifs with h0
          · field_simp [h0]; ring
          · push Not at h0
            have h1 : v.1 1 ≠ 0 := fun h10 => v.2 (by ext i; fin_cases i <;> assumption)
            field_simp [h1]; ring
      right_inv := fun M => Subtype.ext (by
        let v : NZ := ⟨![M.1 0 0, M.1 1 0], fun h => by
          have h0 : M.1 0 0 = 0 := congr_fun h 0; have h1 : M.1 1 0 = 0 := congr_fun h 1
          have hdet := M.2; rw [Matrix.det_fin_two, h0, h1] at hdet; simp at hdet⟩
        have hdetM : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
          have h := M.2; rwa [Matrix.det_fin_two] at h
        have hdetW : M.1 0 0 * pickW v 1 - M.1 1 0 * pickW v 0 = 1 := hpickW_det v
        ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        · split_ifs with h0
          · change pickW v 0 + (M.1 0 1 - pickW v 0) / M.1 0 0 * M.1 0 0 = M.1 0 1
            rw [div_mul_cancel₀ _ h0]; ring
          · push Not at h0
            have h1 : M.1 1 0 ≠ 0 := fun h10 => by rw [h0, h10] at hdetM; simp at hdetM
            change pickW v 0 + (M.1 1 1 - pickW v 1) / M.1 1 0 * M.1 0 0 = M.1 0 1
            rw [h0, zero_mul, zero_sub] at hdetM hdetW
            rw [h0, mul_zero, add_zero]
            have : M.1 1 0 * (pickW v 0 - M.1 0 1) = 0 := by linear_combination hdetM - hdetW
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h1)
        · split_ifs with h0
          · change pickW v 1 + (M.1 0 1 - pickW v 0) / M.1 0 0 * M.1 1 0 = M.1 1 1
            have : M.1 0 0 * (M.1 1 1 - pickW v 1) = (M.1 0 1 - pickW v 0) * M.1 1 0 := by linear_combination hdetM - hdetW
            field_simp [h0]; linear_combination -this
          · push Not at h0
            have h1 : M.1 1 0 ≠ 0 := fun h10 => by rw [h0, h10] at hdetM; simp at hdetM
            change pickW v 1 + (M.1 1 1 - pickW v 1) / M.1 1 0 * M.1 1 0 = M.1 1 1
            rw [div_mul_cancel₀ _ h1]; ring) }
  rw [← Nat.card_congr e, Nat.card_prod, hNZ_card, Nat.card_eq_fintype_card, ZMod.card, mul_comm]

private lemma gl2_center_is_scalar {K : Type*} [Field K]
    (A : Matrix.GeneralLinearGroup (Fin 2) K)
    (hA : A ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K)) :
    A.1 0 1 = 0 ∧ A.1 1 0 = 0 ∧ A.1 0 0 = A.1 1 1 := by
  rw [Subgroup.mem_center_iff] at hA
  let E01 : Matrix.GeneralLinearGroup (Fin 2) K :=
    ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]],
      by ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let E10 : Matrix.GeneralLinearGroup (Fin 2) K :=
    ⟨Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![1, 0], ![-1, 1]],
      by ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have h1 := congr_arg Units.val (hA E01)
  have h2 := congr_arg Units.val (hA E10)
  have h10 : A.1 1 0 = 0 := by have := congr_fun (congr_fun h1 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
  have h01 : A.1 0 1 = 0 := by have := congr_fun (congr_fun h2 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
  have hdiag : A.1 0 0 = A.1 1 1 := by
    have := congr_fun (congr_fun h1 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this
    rw [h01, zero_add, add_zero] at this; exact this.symm
  exact ⟨h01, h10, hdiag⟩

lemma card_PGL2_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card (PGL(2, ZMod p)) = p * (p ^ 2 - 1) := by
  have hp : p.Prime := Fact.out
  have hGL_card : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) = (p - 1) * (p * (p ^ 2 - 1)) := by
    let detHom := Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ZMod p)
    have hdet_surj : Function.Surjective detHom := fun c =>
      ⟨⟨Matrix.of ![![(c : ZMod p), 0], ![0, 1]], Matrix.of ![![(c⁻¹ : ZMod p), 0], ![0, 1]],
        by ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
              mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_inv_cancel₀ c.ne_zero],
        by ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
              mul_zero, zero_mul, add_zero, zero_add, mul_one, inv_mul_cancel₀ c.ne_zero]⟩,
       Units.ext (by simp only [detHom, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
         Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero])⟩
    have hker_eq : Nat.card detHom.ker = p * (p ^ 2 - 1) := by
      let eSL : SL(2, ZMod p) ≃* detHom.ker :=
        { toFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, Units.ext A.2⟩
          invFun := fun A => ⟨A.1.1, congr_arg Units.val A.2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext (Units.ext rfl)
          map_mul' := fun _ _ => Subtype.ext (Units.ext rfl) }
      rw [← Nat.card_congr eSL.toEquiv, card_SL2_zmod p]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup detHom.ker
    have hcu : Nat.card (ZMod p)ˣ = p - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detHom hdet_surj).toEquiv,
      hcu, hker_eq] at h1
    exact h1
  have hZ_card : Nat.card (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))) = p - 1 := by
    let φ : (ZMod p)ˣ →* Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) :=
      { toFun := fun c => ⟨Units.map (Matrix.scalar (Fin 2)).toMonoidHom c, Subgroup.mem_center_iff.mpr fun B =>
          Units.ext (by ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, mul_comm])⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ a b) }
    have hφ_inj : Function.Injective φ := fun a b h => Units.ext (by
      have := congr_fun (congr_fun (congr_arg (fun z => z.1.1) h) 0) 0; simpa [φ, Matrix.scalar_apply] using this)
    have hφ_surj : Function.Surjective φ := fun ⟨A, hA⟩ => by
      obtain ⟨h01, h10, hdiag⟩ := gl2_center_is_scalar A hA
      have hne0 : A.1 0 0 ≠ 0 := fun h0 => by
        have hdet0 : A.1.det = 0 := by rw [Matrix.det_fin_two, h0, h01, h10]; simp
        exact (Matrix.GeneralLinearGroup.det A).ne_zero hdet0
      refine ⟨Units.mk0 (A.1 0 0) hne0, Subtype.ext (Units.ext ?_)⟩
      ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [φ, Matrix.scalar_apply, h01, h10, hdiag]
    rw [← Nat.card_congr (MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).toEquiv, Nat.card_eq_fintype_card, ZMod.card_units]
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)))
  rw [hGL_card, hZ_card] at h1
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_right hp1 (by
    change Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p) ⧸ Subgroup.center _) * (p - 1) = _
    rw [← h1, mul_comm])

theorem hasPropertyR_SL2_prime (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    HasPropertyR (SL(2, ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hchar2 : (2 : ZMod p) ≠ 0 := by
    intro h0; have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) this; omega
  have htop := hasPropertyR_of_le_SL2_odd_cyclic hchar2 (⊤ : Subgroup (SL(2, ZMod p))) (fun q hq hq2 Q => by
    by_cases hqp : q = p
    · subst q
      have hcard : Nat.card Q = p := by
        have h1 := Q.card_eq_multiplicity; change Nat.card Q = pPart p (Nat.card (⊤ : Subgroup (SL(2, ZMod p)))) at h1
        rw [h1, Nat.card_congr Subgroup.topEquiv.toEquiv, card_SL2_zmod p]; unfold pPart
        have hnot : ¬ p ∣ (p ^ 2 - 1) := fun hd => by
          have hd1 : p ∣ 1 := by
            have hsq : p ∣ p ^ 2 := dvd_pow_self p (by decide)
            have := Nat.dvd_sub hsq hd
            rwa [Nat.sub_sub_self (by nlinarith [hp.two_le])] at this
          exact hp.ne_one (Nat.dvd_one.mp hd1)
        have hne0 : p ^ 2 - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (by nlinarith [hp.two_le])
        rw [Nat.factorization_mul hp.ne_zero hne0, Finsupp.add_apply,
          hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnot, add_zero, pow_one]
      exact isCyclic_of_prime_card hcard
    · let eTop : (⊤ : Subgroup (SL(2, ZMod p))) ≃* SL(2, ZMod p) := Subgroup.topEquiv
      let Q_SL : Sylow q (SL(2, ZMod p)) := Sylow.mapSurjective (f := eTop.toMonoidHom) eTop.surjective Q
      have hQ_cyc : IsCyclic Q_SL := isCyclic_sylow_SL2_odd_coprime p q hq2 hqp Q_SL
      let eQ : Q ≃* Q_SL := (Q : Subgroup _).equivMapOfInjective eTop.toMonoidHom eTop.injective
      exact isCyclic_of_surjective eQ.symm.toMonoidHom eQ.symm.surjective)
  exact hasPropertyR_of_mulEquiv (Subgroup.topEquiv (G := SL(2, ZMod p))).symm htop

private lemma card_gl2ToPGL2Sq_range_dvd (p : ℕ) [Fact p.Prime] :
    Nat.card (gl2ToPGL2Sq p).range ∣ Nat.card (PGL(2, ZMod p)) := by
  let liftPGL : PGL(2, ZMod p) →* PGL(2, GaloisField p 2) :=
    QuotientGroup.lift (Subgroup.center _) (gl2ToPGL2Sq p) (fun A hA => by
      change QuotientGroup.mk (Units.map (RingHom.mapMatrix (algebraMap (ZMod p) (GaloisField p 2))).toMonoidHom A) =
        (1 : Matrix.GeneralLinearGroup (Fin 2) (GaloisField p 2) ⧸ Subgroup.center _)
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
      obtain ⟨h01, h10, hdiag⟩ := gl2_center_is_scalar A hA
      intro B; apply Units.ext; ext i j
      change ((B : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) *
        (A : Matrix (Fin 2) (Fin 2) (ZMod p)).map (algebraMap (ZMod p) (GaloisField p 2))) i j =
        ((A : Matrix (Fin 2) (Fin 2) (ZMod p)).map (algebraMap (ZMod p) (GaloisField p 2)) *
        (B : Matrix (Fin 2) (Fin 2) (GaloisField p 2))) i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, h01, h10, hdiag,
          map_zero, zero_mul, add_zero, zero_add, mul_comm])
  have hrange_eq : (gl2ToPGL2Sq p).range = liftPGL.range := by
    ext y; simp only [MonoidHom.mem_range]; constructor
    · rintro ⟨A, rfl⟩; exact ⟨QuotientGroup.mk A, rfl⟩
    · rintro ⟨q, rfl⟩; obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨A, rfl⟩
  have hdvd2 : Nat.card liftPGL.range ∣ Nat.card (PGL(2, ZMod p)) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup liftPGL.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange liftPGL).toEquiv] at h1
    exact ⟨Nat.card liftPGL.ker, h1⟩
  exact hrange_eq ▸ hdvd2

private lemma card_TwoMinusPGL2_toPGL_ker_le2 (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    Nat.card ((Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := GaloisField p 2)).comp
      (TwoMinusPGL2 p).subtype).ker ≤ 2 := by
  have hp : p.Prime := Fact.out
  have hchar2 : (2 : GaloisField p 2) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField p 2) p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  let π : TwoMinusPGL2 p →* PGL(2, GaloisField p 2) :=
    (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := GaloisField p 2)).comp (TwoMinusPGL2 p).subtype
  let emb : π.ker → Bool := fun x => x.1.1.1 = 1
  have hemb_inj : Function.Injective emb := fun a b h => by
    have hker_pm : ∀ x : π.ker, x.1.1 = 1 ∨ x.1.1 = -1 := fun x => by
      have hx_cent : Matrix.SpecialLinearGroup.toGL x.1.1 ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (GaloisField p 2)) :=
        (QuotientGroup.eq_one_iff _).mp x.2
      obtain ⟨h01, h10, hdiag⟩ := gl2_center_is_scalar (Matrix.SpecialLinearGroup.toGL x.1.1) hx_cent
      change x.1.1.1 0 1 = 0 at h01
      change x.1.1.1 1 0 = 0 at h10
      change x.1.1.1 0 0 = x.1.1.1 1 1 at hdiag
      have hc2 : (x.1.1.1 0 0) ^ 2 = 1 := by
        have hdet : x.1.1.1 0 0 * x.1.1.1 1 1 - x.1.1.1 0 1 * x.1.1.1 1 0 = 1 := by
          have h := x.1.1.2; rwa [Matrix.det_fin_two] at h
        rw [h01, h10, hdiag] at hdet; rw [hdiag]; linear_combination hdet
      rcases sq_eq_one_iff.mp hc2 with hc1 | hcm1
      · left; apply Subtype.ext; ext i j
        change x.1.1.1 i j = (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) i j
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp only [Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero, h01, h10, ← hdiag, hc1]
      · right; apply Subtype.ext; ext i j
        change x.1.1.1 i j = -(1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) i j
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp only [Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero, neg_zero, h01, h10, ← hdiag, hcm1]
    rcases hker_pm a with ha1 | ham1 <;> rcases hker_pm b with hb1 | hbm1
    · exact Subtype.ext (Subtype.ext (ha1.trans hb1.symm))
    · exfalso; have h1 : decide (a.1.1.1 = 1) = decide (b.1.1.1 = 1) := h
      rw [ha1, hbm1] at h1
      have hne : (-1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) ≠ 1 := fun heq => by
        have h00 := congr_fun (congr_fun heq 0) 0; simp at h00; exact hchar2 (by linear_combination -h00)
      simp [hne] at h1
    · exfalso; have h1 : decide (a.1.1.1 = 1) = decide (b.1.1.1 = 1) := h
      rw [ham1, hb1] at h1
      have hne : (-1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) ≠ 1 := fun heq => by
        have h00 := congr_fun (congr_fun heq 0) 0; simp at h00; exact hchar2 (by linear_combination -h00)
      simp [hne] at h1
    · exact Subtype.ext (Subtype.ext (ham1.trans hbm1.symm))
  exact (Nat.card_le_card_of_injective emb hemb_inj).trans_eq (by rw [Nat.card_eq_fintype_card]; decide : Nat.card Bool = 2)

set_option maxHeartbeats 600000 in
private lemma card_TwoMinusPGL2_sylow_p_le (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (Q : Sylow p (TwoMinusPGL2 p)) : Nat.card Q ≤ p := by
  have hp : p.Prime := Fact.out
  let π : TwoMinusPGL2 p →* PGL(2, GaloisField p 2) :=
    (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := GaloisField p 2)).comp (TwoMinusPGL2 p).subtype
  have hker_le2 : Nat.card π.ker ≤ 2 := card_TwoMinusPGL2_toPGL_ker_le2 p hp5
  have hrange_dvd : Nat.card π.range ∣ Nat.card (PGL(2, ZMod p)) := by
    have hle : π.range ≤ (gl2ToPGL2Sq p).range := by
      rintro _ ⟨x, rfl⟩; rcases x.2 with ⟨A, _, hA⟩; exact ⟨A, hA⟩
    exact (Subgroup.card_dvd_of_le hle).trans (card_gl2ToPGL2Sq_range_dvd p)
  have hPGL_card : Nat.card (PGL(2, ZMod p)) = p * (p ^ 2 - 1) := card_PGL2_zmod p
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv] at h1
  have hQ_dvd : Nat.card Q ∣ Nat.card (TwoMinusPGL2 p) :=
    Subgroup.card_subgroup_dvd_card (Q : Subgroup (TwoMinusPGL2 p))
  rw [h1] at hQ_dvd
  have hcop_ker : Nat.Coprime (Nat.card Q) (Nat.card π.ker) := by
    obtain ⟨k, hk⟩ := Q.isPGroup'.exists_card_eq
    rw [hk]; refine (hp.coprime_iff_not_dvd.mpr fun hd => ?_).pow_left k
    have hpos : 0 < Nat.card π.ker := Nat.card_pos
    have := Nat.le_of_dvd hpos hd; omega
  have hQ_dvd_r : Nat.card Q ∣ p * (p ^ 2 - 1) :=
    (hcop_ker.dvd_of_dvd_mul_right hQ_dvd).trans (hPGL_card ▸ hrange_dvd)
  have hcop2 : Nat.Coprime (Nat.card Q) (p ^ 2 - 1) := by
    obtain ⟨k, hk⟩ := Q.isPGroup'.exists_card_eq
    rw [hk]; refine (hp.coprime_iff_not_dvd.mpr fun hd => ?_).pow_left k
    have hd1 : p ∣ 1 := by
      have := Nat.dvd_sub (dvd_pow_self p (by decide : 2 ≠ 0)) hd
      rwa [Nat.sub_sub_self (by nlinarith [hp.two_le])] at this
    exact hp.ne_one (Nat.dvd_one.mp hd1)
  exact Nat.le_of_dvd hp.pos (hcop2.dvd_of_dvd_mul_right hQ_dvd_r)

theorem hasPropertyR_TwoMinusPGL2_prime (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    HasPropertyR (TwoMinusPGL2 p) := by
  have hp : p.Prime := Fact.out
  have hchar2 : (2 : GaloisField p 2) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField p 2) p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  apply hasPropertyR_of_le_SL2_odd_cyclic hchar2 (TwoMinusPGL2 p)
  intro q hq hq2 Q
  by_cases hqp : q = p
  · subst q
    exact isCyclic_of_card_le_prime hp Q.isPGroup' (card_TwoMinusPGL2_sylow_p_le p hp5 Q)
  · -- q odd, q ≠ p: Q embeds in a Sylow q-subgroup of SL(2, GaloisField p 2), which is cyclic!
    obtain ⟨Q_SL, hQ_le⟩ := (Q.isPGroup'.map (TwoMinusPGL2 p).subtype).exists_le_sylow
    have hQSL_cyc : IsCyclic Q_SL := isCyclic_sylow_SL2_odd_coprime p q hq2 hqp Q_SL
    let f : Q →* Q_SL := { toFun := fun x => ⟨x.1.1, hQ_le ⟨x.1, x.2, rfl⟩⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
    have hf_inj : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : Q_SL => z.1) h))
    let eQ : Q ≃* f.range := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
    exact isCyclic_of_surjective eQ.symm.toMonoidHom eQ.symm.surjective

end Prop52Sufficiency

end Rukolaine.Proofs
