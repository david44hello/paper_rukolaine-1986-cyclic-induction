/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring
public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.Prop42And43Matrix

/-!
# Complete CFSG-Free Exclusion of `PSU_3(p^f)` for All `p^f ≥ 3`

This CFSG-free module proves:
- `not_hasConditionF_PSU3_odd_of_odd_dvd`: for any odd prime `p`, `f ≥ 1`, and odd prime
  `q ∣ (p^f + 1)`, `PSU3 p f` fails Condition `(F)`.
- `not_hasConditionF_PSU3_odd_ge2`: for any odd prime `p` and `f ≥ 2`, `PSU3 p f` fails `(F)`.
- `psu3_mulEquiv_su3_of_mersenne`: for odd prime `p` with `p + 1 = 2^a`, `PSU3 p 1 ≃* SU3 p 1`.
- `not_hasPropertyR_PSU3_mersenne`: for odd prime `p` with `p + 1 = 2^a ≥ 4` (Proposition 4.3(1)),
  `PSU3 p 1` fails `(R)` via the exact closed-form inner product
  `⟨Res_U(χ), μ₁⟩_U = 1 + 4(p - 1)²` (odd), contradicting Lemma 2.5(1).
- `not_hasPropertyR_PSU3_all`: for EVERY prime power `p^f ≥ 3`, `¬ HasPropertyR (PSU3 p f)`
  (Remark 1.4 unitary family exclusion).
-/

@[expose] public section

noncomputable section

open scoped Classical Matrix MatrixGroups BigOperators

namespace Rukolaine.Proofs

private lemma fin3_cases_u (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · left; rfl
  · right; left; rfl
  · right; right; rfl

private lemma fin3_ne02 : (0 : Fin 3) ≠ 2 := by decide
private lemma fin3_ne20 : (2 : Fin 3) ≠ 0 := by decide
private lemma fin3_ne12 : (1 : Fin 3) ≠ 2 := by decide
private lemma fin3_ne21 : (2 : Fin 3) ≠ 1 := by decide

/-! ## Section 1: Condition `(F)` Failure for Odd `PSU_3(p^f)` with an Odd Divisor of `p^f + 1` -/

/-- If `p` is an odd prime, `f ≥ 1`, and `q` is an odd prime dividing `p^f + 1`,
then `PSU3 p f` fails Condition `(F)`. -/
theorem not_hasConditionF_PSU3_odd_of_odd_dvd (p f : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hf : 1 ≤ f)
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq_dvd : q ∣ p ^ f + 1) :
    ¬ HasConditionF (PSU3 p f) := by
  have hp : p.Prime := Fact.out
  let K := GaloisField p (2 * f)
  let _ : Fintype K := Fintype.ofFinite K
  let σ : K ≃+* K := (galoisFrobEquiv p (2 * f)) ^ f
  have hσ_hom : ∀ x : K, σ.toRingHom x = x ^ (p ^ f) := fun x => by
    dsimp only [σ]; exact galoisFrobEquiv_pow_apply p (2 * f) f x
  have hK_card : Fintype.card K = p ^ (2 * f) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (2 * f) (by omega)
  have hchar2 : (2 : K) ≠ 0 := by
    intro h0; have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; have := hp.two_le; omega
  have hneg1_ne1 : (-1 : K) ≠ 1 := fun h => hchar2 (by linear_combination -h)
  have hq_dvd_K : q ∣ Fintype.card Kˣ := by
    rw [Fintype.card_units, hK_card]
    have h1 : 1 ≤ p ^ f := pow_pos hp.pos f
    have hfac : p ^ (2 * f) - 1 = (p ^ f - 1) * (p ^ f + 1) := by
      rw [two_mul, pow_add]
      zify [h1, show 1 ≤ p ^ f * p ^ f by nlinarith]; ring
    rw [hfac]; exact dvd_mul_of_dvd_right hq_dvd (p ^ f - 1)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨ω, hω_ord⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) q (by rw [Nat.card_eq_fintype_card]; exact hq_dvd_K)
  have hωq_u : ω ^ q = 1 := by rw [← hω_ord]; exact pow_orderOf_eq_one ω
  have hωq : (ω : K) ^ q = 1 := congr_arg Units.val hωq_u
  have hω_ne1 : (ω : K) ≠ 1 := fun h => by
    have : ω = 1 := Units.ext h; rw [this, orderOf_one] at hω_ord; exact hq.ne_one hω_ord.symm
  have hω_norm : (ω : K) * (ω : K) ^ (p ^ f) = 1 := by
    rw [← pow_succ']; rcases hq_dvd with ⟨c, hc⟩; rw [hc, pow_mul, hωq, one_pow]
  have hωinv_norm : ((ω⁻¹ : Kˣ) : K) * ((ω⁻¹ : Kˣ) : K) ^ (p ^ f) = 1 := by
    rw [Units.val_inv_eq_inv_val, inv_pow, ← mul_inv, hω_norm, inv_one]
  have hcent_diag : ∀ (a b c : K) (hdet : (Matrix.diagonal ![a, b, c]).det = 1)
      (hu : (Matrix.diagonal ![a, b, c])ᵀ * Matrix.map (Matrix.diagonal ![a, b, c]) σ.toRingHom = 1),
      (⟨⟨Matrix.diagonal ![a, b, c], hdet⟩, hu⟩ : SU3 p f) ∈ Subgroup.center (SU3 p f) → a = b ∧ b = c := by
    intro a b c hdet hu hcent
    rw [Subgroup.mem_center_iff] at hcent
    let P01 : SU3 p f := ⟨⟨Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], by
      rw [Matrix.det_fin_three]; simp⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero, neg_one_mul] <;> ring⟩
    let P12 : SU3 p f := ⟨⟨Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], by
      rw [Matrix.det_fin_three]; simp⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero, neg_one_mul] <;> ring⟩
    have hP01_eq : P01.1.1 * Matrix.diagonal ![a, b, c] = Matrix.diagonal ![a, b, c] * P01.1.1 :=
      congr_arg (fun X : SU3 p f => X.1.1) (hcent P01)
    have hP12_eq : P12.1.1 * Matrix.diagonal ![a, b, c] = Matrix.diagonal ![a, b, c] * P12.1.1 :=
      congr_arg (fun X : SU3 p f => X.1.1) (hcent P12)
    have h1 := congr_fun (congr_fun hP01_eq 1) 0
    have h2 := congr_fun (congr_fun hP12_eq 2) 1
    simp only [P01, P12, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h1 h2
    exact ⟨h1, h2⟩
  let gSU : SU3 p f :=
    ⟨⟨Matrix.diagonal ![(ω : K), ((ω⁻¹ : Kˣ) : K), 1], by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Units.val_inv_eq_inv_val, mul_one, mul_inv_cancel₀ ω.ne_zero]⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
      · rw [hσ_hom]; exact hω_norm
      · rw [hσ_hom]; exact hωinv_norm⟩
  let e1SU : SU3 p f :=
    ⟨⟨Matrix.diagonal (![-1, -1, 1] : Fin 3 → K), by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero, neg_one_mul] <;> ring⟩
  let e2SU : SU3 p f :=
    ⟨⟨Matrix.diagonal (![-1, 1, -1] : Fin 3 → K), by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero, neg_one_mul] <;> ring⟩
  let g : PSU3 p f := QuotientGroup.mk gSU
  let e1 : PSU3 p f := QuotientGroup.mk e1SU
  let e2 : PSU3 p f := QuotientGroup.mk e2SU
  have hgq : g ^ q = 1 := by
    change QuotientGroup.mk (gSU ^ q) = 1
    have hωinv_q : ((ω⁻¹ : Kˣ) : K) ^ q = 1 := by
      rw [Units.val_inv_eq_inv_val, inv_pow, hωq, inv_one]
    have : gSU ^ q = 1 := Subtype.ext (Subtype.ext (by
      change (Matrix.diagonal ![(ω : K), ((ω⁻¹ : Kˣ) : K), 1]) ^ q = 1
      rw [Matrix.diagonal_pow]; ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp only [Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.pow_apply, hωq, hωinv_q, one_pow,
          ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21]))
    rw [this]; rfl
  have hg_ne1 : g ≠ 1 := fun h => by
    have hc := hcent_diag _ _ _ gSU.1.2 gSU.2 ((QuotientGroup.eq_one_iff gSU).mp h)
    exact hω_ne1 (hc.1.trans hc.2)
  have he1_sq : e1 ^ 2 = 1 := by
    change QuotientGroup.mk (e1SU ^ 2) = 1
    have : e1SU ^ 2 = 1 := Subtype.ext (Subtype.ext (by
      change (Matrix.diagonal (![-1, -1, 1] : Fin 3 → K)) ^ 2 = 1
      rw [Matrix.diagonal_pow]; ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp))
    rw [this]; rfl
  have he2_sq : e2 ^ 2 = 1 := by
    change QuotientGroup.mk (e2SU ^ 2) = 1
    have : e2SU ^ 2 = 1 := Subtype.ext (Subtype.ext (by
      change (Matrix.diagonal (![-1, 1, -1] : Fin 3 → K)) ^ 2 = 1
      rw [Matrix.diagonal_pow]; ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp))
    rw [this]; rfl
  have he1_ne1 : e1 ≠ 1 := fun h => hneg1_ne1 (hcent_diag _ _ _ e1SU.1.2 e1SU.2 ((QuotientGroup.eq_one_iff e1SU).mp h)).2
  have he2_ne1 : e2 ≠ 1 := fun h => hneg1_ne1 (hcent_diag _ _ _ e2SU.1.2 e2SU.2 ((QuotientGroup.eq_one_iff e2SU).mp h)).1
  have he12_ne : e1 ≠ e2 := fun h => by
    have hdiff : e1SU⁻¹ * e2SU ∈ Subgroup.center (SU3 p f) := QuotientGroup.eq.mp h
    let e3SU : SU3 p f :=
      ⟨⟨Matrix.diagonal (![1, -1, -1] : Fin 3 → K), by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩, by
        show _ᵀ * Matrix.map _ σ.toRingHom = 1
        ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
            Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero, neg_one_mul] <;> ring⟩
    have heq : e1SU⁻¹ * e2SU = e3SU := by
      have hinv : e1SU⁻¹ = e1SU := (eq_inv_of_mul_eq_one_right (by
        rw [← sq]; apply Subtype.ext; apply Subtype.ext
        change (Matrix.diagonal (![-1, -1, 1] : Fin 3 → K)) ^ 2 = 1
        rw [Matrix.diagonal_pow]; ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
          simp)).symm
      rw [hinv]; apply Subtype.ext; apply Subtype.ext
      change Matrix.diagonal (![-1, -1, 1] : Fin 3 → K) * Matrix.diagonal ![-1, 1, -1] = Matrix.diagonal ![1, -1, -1]
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
      rcases fin3_cases_u i with rfl | rfl | rfl <;> (simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
    rw [heq] at hdiff
    exact hneg1_ne1 (hcent_diag _ _ _ e3SU.1.2 e3SU.2 hdiff).1.symm
  have hdiag_comm : ∀ a b : SU3 p f,
      (∃ u : Fin 3 → K, a.1.1 = Matrix.diagonal u) →
      (∃ v : Fin 3 → K, b.1.1 = Matrix.diagonal v) → a * b = b * a := by
    rintro a b ⟨u, hu⟩ ⟨v, hv⟩; apply Subtype.ext; apply Subtype.ext
    change a.1.1 * b.1.1 = b.1.1 * a.1.1; rw [hu, hv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  exact not_hasConditionF_of_comm_odd_V4 q hq hq2 g e1 e2
    (orderOf_eq_prime hgq hg_ne1) he1_sq he2_sq he1_ne1 he2_ne1 he12_ne
    (congr_arg QuotientGroup.mk (hdiag_comm e1SU e2SU ⟨_, rfl⟩ ⟨_, rfl⟩))
    (congr_arg QuotientGroup.mk (hdiag_comm gSU e1SU ⟨_, rfl⟩ ⟨_, rfl⟩))
    (congr_arg QuotientGroup.mk (hdiag_comm gSU e2SU ⟨_, rfl⟩ ⟨_, rfl⟩))

/-- For every odd prime `p` and `f ≥ 2`, `p^f + 1` has an odd prime divisor, so `PSU3 p f`
fails Condition `(F)`. -/
theorem not_hasConditionF_PSU3_odd_ge2 (p f : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hf : 2 ≤ f) :
    ¬ HasConditionF (PSU3 p f) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hex_odd_prime : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ p ^ f + 1 := by
    rcases Nat.even_or_odd f with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- f = 2m: p^(2m) ≡ 1 (mod 4) => (p^f + 1)/2 is odd and ≥ 5 > 1!
      have hodd_pm : Odd (p ^ m) := (hp.odd_of_ne_two hp2).pow
      rcases hodd_pm with ⟨r, hr⟩
      have hpf : p ^ f + 1 = 2 * (2 * r * (r + 1) + 1) := by
        rw [hm, pow_add, hr]; ring
      have hgt1 : 1 < 2 * r * (r + 1) + 1 := by
        have hpm_ge3 : 3 ≤ p ^ m := le_trans hp3 (le_self_pow₀ hp.pos (by omega : m ≠ 0))
        have hr1 : 1 ≤ r := by omega
        nlinarith
      obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : 2 * r * (r + 1) + 1 ≠ 1)
      have hq2 : q ≠ 2 := fun h2 => by
        subst h2; rcases hq_dvd with ⟨c, hc⟩
        have h1 : 2 * (r * (r + 1)) + 1 = 2 * c := by linarith
        omega
      exact ⟨q, hq, hq2, hq_dvd.trans (hpf ▸ dvd_mul_left _ _)⟩
    · -- f = 2m + 1 (m ≥ 1): p^(2m+1) + 1 = (p + 1) * q0 with q0 odd and > 1!
      have hfac : ∀ k : ℕ, ∃ q0 : ℕ, p ^ (2 * k + 1) + 1 = (p + 1) * q0 ∧ Odd q0 := fun k => by
        induction k with
        | zero => exact ⟨1, by ring, odd_one⟩
        | succ k ih =>
          rcases ih with ⟨q0, hq0, ⟨r, hr⟩⟩
          have hge : p - 1 ≤ p ^ 2 * q0 := by
            have hq0_pos : 1 ≤ q0 := by omega
            have h1 : p ≤ p ^ 2 * q0 := by nlinarith [hp3, hq0_pos]
            omega
          refine ⟨p ^ 2 * q0 - (p - 1), ?_, ?_⟩
          · zify [show 1 ≤ p by omega, hge]
            have hq0z : (p : ℤ) ^ (2 * k + 1) + 1 = (p + 1) * q0 := by exact_mod_cast hq0
            have hstep : (p : ℤ) ^ (2 * (k + 1) + 1) + 1 = (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * k + 1) + 1) - ((p : ℤ) ^ 2 - 1) := by
              rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, pow_add]; ring
            rw [hstep, hq0z]; ring
          · rcases hp.odd_of_ne_two hp2 with ⟨s, hs⟩
            refine ⟨(2 * s + 1) ^ 2 * r + 2 * s ^ 2 + s, ?_⟩
            zify [show 1 ≤ p by omega, hge]
            have hsz : (p : ℤ) = 2 * s + 1 := by exact_mod_cast hs
            have hrz : (q0 : ℤ) = 2 * r + 1 := by exact_mod_cast hr
            rw [hsz, hrz]; ring
      obtain ⟨q0, hq0_eq, hq0_odd⟩ := hfac m
      rw [← hm] at hq0_eq
      have hq0_gt1 : 1 < q0 := by
        have h3 : p ^ 3 ≤ p ^ f := Nat.pow_le_pow_right hp.pos (by omega)
        have hlt : p + 1 < p ^ 3 + 1 := by
          have : p ^ 3 = p * p * p := by ring
          nlinarith [hp3]
        nlinarith
      obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : q0 ≠ 1)
      have hq2 : q ≠ 2 := fun h2 => by
        subst h2; rcases hq0_odd with ⟨r, hr⟩; rcases hq_dvd with ⟨c, hc⟩; omega
      exact ⟨q, hq, hq2, hq_dvd.trans (hq0_eq ▸ dvd_mul_left _ _)⟩
  obtain ⟨q, hq, hq2, hq_dvd⟩ := hex_odd_prime
  exact not_hasConditionF_PSU3_odd_of_odd_dvd p f hp2 (by omega) q hq hq2 hq_dvd

/-! ## Section 2: Unitary `SU_3(p)` Norm & Transitivity Helpers for Mersenne Primes -/

/-- For an odd prime `p` with `p + 1 = 2^a`, `SU3 p 1` has trivial center, so `PSU3 p 1 ≃* SU3 p 1`. -/
lemma psu3_mulEquiv_su3_of_mersenne (p a : ℕ) [Fact p.Prime] (hp : p + 1 = 2 ^ a) :
    Nonempty (PSU3 p 1 ≃* SU3 p 1) := by
  have hPrime : p.Prime := Fact.out
  let K := GaloisField p 2
  let _ : Fintype K := Fintype.ofFinite K
  let σ : K ≃+* K := (galoisFrobEquiv p 2) ^ 1
  have hσ_hom : ∀ x : K, σ.toRingHom x = x ^ p := fun x => by
    dsimp only [σ]; simpa [pow_one] using galoisFrobEquiv_pow_apply p 2 1 x
  have hZ_bot : Subgroup.center (SU3 p 1) = ⊥ := by
    rw [eq_bot_iff]; intro M hM
    rw [Subgroup.mem_center_iff] at hM
    have hP01_u : (Matrix.of (![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → K))ᵀ *
        Matrix.map (Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]) σ.toRingHom = 1 := by
      ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero, neg_one_mul] <;> ring
    have hP12_u : (Matrix.of (![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] : Fin 3 → Fin 3 → K))ᵀ *
        Matrix.map (Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]]) σ.toRingHom = 1 := by
      ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero, neg_one_mul] <;> ring
    let P01 : SU3 p 1 := ⟨⟨_, by rw [Matrix.det_fin_three]; simp⟩, hP01_u⟩
    let P12 : SU3 p 1 := ⟨⟨_, by rw [Matrix.det_fin_three]; simp⟩, hP12_u⟩
    let D01 : SU3 p 1 := ⟨⟨Matrix.diagonal (![-1, -1, 1] : Fin 3 → K), by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero, neg_one_mul] <;> ring⟩
    let D12 : SU3 p 1 := ⟨⟨Matrix.diagonal (![1, -1, -1] : Fin 3 → K), by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero, neg_one_mul] <;> ring⟩
    have hp2 : p ≠ 2 := fun h2 => by
      subst h2; have hle : a ≤ 2 := by
        by_contra hgt; push Not at hgt
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt; omega
      interval_cases a <;> omega
    have hchar2 : (2 : K) ≠ 0 := by
      intro h0; have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd; have := hPrime.two_le; omega
    have hD01 : D01.1.1 * M.1.1 = M.1.1 * D01.1.1 := congr_arg (fun X : SU3 p 1 => X.1.1) (hM D01)
    have hD12 : D12.1.1 * M.1.1 = M.1.1 * D12.1.1 := congr_arg (fun X : SU3 p 1 => X.1.1) (hM D12)
    have hP01 : P01.1.1 * M.1.1 = M.1.1 * P01.1.1 := congr_arg (fun X : SU3 p 1 => X.1.1) (hM P01)
    have hP12 : P12.1.1 * M.1.1 = M.1.1 * P12.1.1 := congr_arg (fun X : SU3 p 1 => X.1.1) (hM P12)
    have h02 : M.1.1 0 2 = 0 := by
      have h := congr_fun (congr_fun hD01 0) 2
      simp only [D01, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul] at h
      exact (mul_eq_zero.mp (show (2 : K) * M.1.1 0 2 = 0 by linear_combination -h)).resolve_left hchar2
    have h12 : M.1.1 1 2 = 0 := by
      have h := congr_fun (congr_fun hD01 1) 2
      simp only [D01, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul] at h
      exact (mul_eq_zero.mp (show (2 : K) * M.1.1 1 2 = 0 by linear_combination -h)).resolve_left hchar2
    have h20 : M.1.1 2 0 = 0 := by
      have h := congr_fun (congr_fun hD01 2) 0
      simp only [D01, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg] at h
      exact (mul_eq_zero.mp (show (2 : K) * M.1.1 2 0 = 0 by linear_combination h)).resolve_left hchar2
    have h21 : M.1.1 2 1 = 0 := by
      have h := congr_fun (congr_fun hD01 2) 1
      simp only [D01, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg] at h
      exact (mul_eq_zero.mp (show (2 : K) * M.1.1 2 1 = 0 by linear_combination h)).resolve_left hchar2
    have h01 : M.1.1 0 1 = 0 := by
      have h := congr_fun (congr_fun hD12 0) 1
      simp only [D12, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg] at h
      exact (mul_eq_zero.mp (show (2 : K) * M.1.1 0 1 = 0 by linear_combination h)).resolve_left hchar2
    have h10 : M.1.1 1 0 = 0 := by
      have h := congr_fun (congr_fun hD12 1) 0
      simp only [D12, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul] at h
      exact (mul_eq_zero.mp (show (2 : K) * M.1.1 1 0 = 0 by linear_combination -h)).resolve_left hchar2
    have hd01 : M.1.1 0 0 = M.1.1 1 1 := by
      have h := congr_fun (congr_fun hP01 1) 0
      simp only [P01, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, h01, h10] at h; exact h
    have hd12 : M.1.1 1 1 = M.1.1 2 2 := by
      have h := congr_fun (congr_fun hP12 2) 1
      simp only [P12, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, h12, h21] at h; exact h
    have hc3 : (M.1.1 0 0) ^ 3 = 1 := by
      have hdet := M.1.2
      rw [Matrix.det_fin_three, h01, h02, h10, h12, h20, h21, ← hd12, ← hd01] at hdet
      have h3 : M.1.1 0 0 * (M.1.1 0 0 * M.1.1 0 0) = 1 := by linear_combination hdet
      rwa [← pow_three] at h3
    have hc_norm : (M.1.1 0 0) ^ (p + 1) = 1 := by
      have hu00 := congr_fun (congr_fun M.2 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.one_apply, ↓reduceIte, h10, h20, map_zero, zero_mul, add_zero, hσ_hom] at hu00
      rwa [pow_succ']
    have hc_ne0 : M.1.1 0 0 ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide)] at hc3; exact zero_ne_one hc3
    let c : Kˣ := Units.mk0 (M.1.1 0 0) hc_ne0
    have hc_ord3 : orderOf c ∣ 3 := orderOf_dvd_of_pow_eq_one (Units.ext hc3)
    have hc_ord2a : orderOf c ∣ 2 ^ a := hp ▸ orderOf_dvd_of_pow_eq_one (Units.ext hc_norm)
    have hcop : Nat.Coprime 3 (2 ^ a) := (by decide : Nat.Coprime 3 2).pow_right a
    have hc1 : M.1.1 0 0 = 1 := congr_arg Units.val (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hc_ord3 hc_ord2a)))
    apply Subtype.ext; apply Subtype.ext; ext i j
    rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
      simp [h01, h02, h10, h12, h20, h21, ← hd12, ← hd01, hc1]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hZ_bot).trans QuotientGroup.quotientBot⟩

/-- Norm map properties on `K = GaloisField p 2`: `x ↦ x^(p+1)` maps `Kˣ` `(p+1)`-to-`1` onto
the fixed-point units `{s : Kˣ | s^p = s}` (of size `p - 1`). -/
private lemma galoisField_sq_norm_fiber (p : ℕ) [Fact p.Prime] :
    let K := GaloisField p 2
    let _ : Fintype K := Fintype.ofFinite K
    (∀ s : K, s ≠ 0 → s ^ p = s →
      (Finset.univ.filter fun x : K => x * x ^ p = s).card = p + 1) ∧
    (Finset.univ.filter fun s : K => s ≠ 0 ∧ s ^ p = s).card = p - 1 := by
  have hp : p.Prime := Fact.out
  let K := GaloisField p 2
  let _ : Fintype K := Fintype.ofFinite K
  have hK_card : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
  have hKu_card : Fintype.card Kˣ = p ^ 2 - 1 := by rw [Fintype.card_units, hK_card]
  have hfac : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    have hp2 : 2 ≤ p := hp.two_le
    have h1p2 : 1 ≤ p ^ 2 := by nlinarith
    zify [hp.one_le, h1p2]; ring
  let N : Kˣ →* Kˣ := powMonoidHom (p + 1)
  obtain ⟨g, hg⟩ := (inferInstance : IsCyclic Kˣ).exists_generator
  have hg_ord : orderOf g = (p + 1) * (p - 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hKu_card, hfac]
  have hN_ker : Nat.card N.ker = p + 1 := by
    let h0 : Kˣ := g ^ (p - 1)
    have hh0_ord : orderOf h0 = p + 1 := by
      rw [orderOf_pow, hg_ord, Nat.gcd_eq_right (dvd_mul_left _ _),
        Nat.mul_div_cancel _ (by have := hp.two_le; omega)]
    have hker_eq : N.ker = Subgroup.zpowers h0 := by
      apply le_antisymm
      · intro x hx
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
        have h1 : g ^ (((p + 1 : ℕ) : ℤ) * k) = 1 := by
          rw [mul_comm, zpow_mul, zpow_natCast]; exact hx
        have hdvd : (((p + 1) * (p - 1) : ℕ) : ℤ) ∣ ((p + 1 : ℕ) : ℤ) * k := by
          have := orderOf_dvd_iff_zpow_eq_one.mpr h1; rwa [hg_ord] at this
        have hpm1 : ((p - 1 : ℕ) : ℤ) ∣ k :=
          (mul_dvd_mul_iff_left (by positivity : ((p + 1 : ℕ) : ℤ) ≠ 0)).mp (by rwa [Nat.cast_mul] at hdvd)
        rcases hpm1 with ⟨m, rfl⟩
        exact ⟨m, by change (g ^ (p - 1)) ^ m = g ^ (((p - 1 : ℕ) : ℤ) * m); rw [← zpow_natCast, ← zpow_mul]⟩
      · rw [Subgroup.zpowers_le]; change h0 ^ (p + 1) = 1
        rw [← hh0_ord, pow_orderOf_eq_one]
    rw [hker_eq, Nat.card_zpowers, hh0_ord]
  have hN_range_card : Nat.card N.range = p - 1 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange N).toEquiv, hN_ker,
      Nat.card_eq_fintype_card, hKu_card, hfac] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p + 1) (by linarith)
  have hN_range_le_fix : ∀ y : Kˣ, y ∈ N.range → (y : K) ^ p = (y : K) := by
    rintro _ ⟨x, rfl⟩
    have hx_p2 : (x : K) ^ (p ^ 2) = (x : K) := by
      rw [← hK_card]; exact FiniteField.pow_card (x : K)
    change ((x : K) ^ (p + 1)) ^ p = (x : K) ^ (p + 1)
    rw [← pow_mul, show (p + 1) * p = p ^ 2 + p by ring, pow_add, hx_p2, pow_succ']
  let FixU : Finset Kˣ := Finset.univ.filter fun s : Kˣ => (s : K) ^ p = (s : K)
  have hFixU_le : FixU.card ≤ p - 1 := by
    -- Polynomial X^p - X has ≤ p roots in K (including 0!), so ≤ p - 1 nonzero roots!
    let P : Polynomial K := Polynomial.X ^ p - Polynomial.X
    have hP_ne0 : P ≠ 0 := by
      intro h0
      have hcoeff := congr_arg (fun q : Polynomial K => q.coeff p) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        ↓reduceIte, Polynomial.coeff_zero] at hcoeff
      have hp1 : p ≠ 1 := hp.ne_one
      simp [hp1.symm] at hcoeff
    have hdeg : P.natDegree ≤ p := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_X_pow_le p
      · exact (Polynomial.natDegree_X_le).trans hp.one_le
    have hroots : ∀ x ∈ (FixU.image (Units.val : Kˣ → K) ∪ {0}), x ∈ P.roots := fun x hx => by
      rw [Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx
      rcases hx with ⟨u, hu, rfl⟩ | rfl
      · exact (Finset.mem_filter.mp hu).2
      · exact zero_pow hp.ne_zero
    have hcard_le : (FixU.image (Units.val : Kˣ → K) ∪ {0}).card ≤ p := by
      calc (FixU.image (Units.val : Kˣ → K) ∪ {0}).card
          ≤ P.roots.toFinset.card := Finset.card_le_card fun x hx => Multiset.mem_toFinset.mpr (hroots x hx)
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ p := hdeg
    have h0_not : (0 : K) ∉ FixU.image (Units.val : Kˣ → K) := by
      simp only [Finset.mem_image, not_exists, not_and]; intro u _ h0; exact u.ne_zero h0
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr h0_not),
      Finset.card_singleton, Finset.card_image_of_injective _ Units.val_injective] at hcard_le
    omega
  have hN_range_eq_FixU : ∀ y : Kˣ, y ∈ N.range ↔ (y : K) ^ p = (y : K) := by
    let Rfin : Finset Kˣ := Finset.univ.filter fun y => y ∈ N.range
    have hR_sub : Rfin ⊆ FixU := fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN_range_le_fix y (Finset.mem_filter.mp hy).2⟩
    have hR_card : Rfin.card = p - 1 := by
      symm
      rw [← hN_range_card, Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_bij (fun x _ => x.1) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun a _ b _ h => Subtype.ext h) (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
    have hEq : Rfin = FixU := Finset.eq_of_subset_of_card_le hR_sub (by omega)
    intro y; have := Finset.ext_iff.mp hEq y; simp [Rfin, FixU] at this; exact this
  constructor
  · intro s hs0 hsp
    let su : Kˣ := Units.mk0 s hs0
    obtain ⟨x0, hx0⟩ := (hN_range_eq_FixU su).mpr hsp
    have hbij : (Finset.univ.filter fun x : K => x * x ^ p = s).card = Fintype.card N.ker := by
      refine Finset.card_bij (fun x hx => ⟨Units.mk0 x (by
          intro h0; have h1 := (Finset.mem_filter.mp hx).2; rw [h0, zero_mul] at h1; exact hs0 h1.symm) * x0⁻¹, by
        change (Units.mk0 x _ * x0⁻¹) ^ (p + 1) = 1
        rw [mul_pow, inv_pow, mul_inv_eq_one]; apply Units.ext
        have h1 := (Finset.mem_filter.mp hx).2
        change x ^ (p + 1) = (x0 : K) ^ (p + 1)
        rw [pow_succ', h1]; exact (congr_arg Units.val hx0).symm⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab
        have h1 : Units.mk0 a _ * x0⁻¹ = Units.mk0 b _ * x0⁻¹ := congr_arg Subtype.val hab
        exact congr_arg Units.val (mul_right_cancel h1)
      · rintro ⟨k, hk⟩ _
        refine ⟨((k * x0 : Kˣ) : K), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [← pow_succ']; change (((k * x0 : Kˣ) : K) ^ (p + 1)) = s
          rw [Units.val_mul, mul_pow, show (k : K) ^ (p + 1) = 1 from congr_arg Units.val hk, one_mul]
          exact congr_arg Units.val hx0
        · apply Subtype.ext; apply Units.ext; simp [mul_assoc]
    rw [hbij, ← Nat.card_eq_fintype_card, hN_ker]
  · have hbij : (Finset.univ.filter fun s : K => s ≠ 0 ∧ s ^ p = s).card = FixU.card := by
      refine Finset.card_bij (fun s hs => Units.mk0 s (Finset.mem_filter.mp hs).2.1) ?_ ?_ ?_
      · intro s hs; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.2⟩
      · intro a _ b _ h; exact congr_arg Units.val h
      · intro u hu; exact ⟨(u : K), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.ne_zero, (Finset.mem_filter.mp hu).2⟩, Units.ext rfl⟩
    have hFixU_ge : p - 1 ≤ FixU.card := by
      let Rfin : Finset Kˣ := Finset.univ.filter fun y => y ∈ N.range
      have hR_card : Rfin.card = p - 1 := by
        symm; rw [← hN_range_card, Nat.card_eq_fintype_card, ← Finset.card_univ]
        refine Finset.card_bij (fun x _ => x.1) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
          (fun a _ b _ h => Subtype.ext h) (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      rw [← hR_card]; exact Finset.card_le_card fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN_range_le_fix y (Finset.mem_filter.mp hy).2⟩
    rw [hbij]; omega

/-- Explicit transitivity of `SU3 p 1` (for odd prime `p`) on unit vectors in `(GaloisField p 2)^3`
via products of two `2 × 2` block unitary matrices (zero Witt theorem needed). -/
private lemma su3_exists_col0 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (v : Fin 3 → GaloisField p 2)
    (hv : v 0 * (v 0) ^ p + v 1 * (v 1) ^ p + v 2 * (v 2) ^ p = 1) :
    ∃ g : SU3 p 1, ∀ i : Fin 3, g.1.1 i 0 = v i := by
  have hp : p.Prime := Fact.out
  let K := GaloisField p 2
  let _ : Fintype K := Fintype.ofFinite K
  let σ : K ≃+* K := (galoisFrobEquiv p 2) ^ 1
  have hσ_hom : ∀ x : K, σ.toRingHom x = x ^ p := fun x => by
    dsimp only [σ]; simpa [pow_one] using galoisFrobEquiv_pow_apply p 2 1 x
  have hσ_inv : ∀ x : K, (x ^ p) ^ p = x := fun x => by
    rw [← pow_mul, ← sq]
    have hK_card : Fintype.card K = p ^ 2 := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
    rw [← hK_card]; exact FiniteField.pow_card x
  have hN_fix : ∀ x : K, (x * x ^ p) ^ p = x * x ^ p := fun x => by
    rw [mul_pow, hσ_inv, mul_comm]
  have hchar2 : (2 : K) ≠ 0 := by
    intro h0; have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; have := hp.two_le; omega
  have hnorm_surj : ∀ s : K, s ≠ 0 → s ^ p = s → ∃ c : K, c ≠ 0 ∧ c * c ^ p = s := fun s hs0 hsp => by
    have hcard := (galoisField_sq_norm_fiber p).1 s hs0 hsp
    have hne : (Finset.univ.filter fun x : K => x * x ^ p = s).Nonempty :=
      Finset.card_pos.mp (by rw [hcard]; omega)
    obtain ⟨c, hc⟩ := hne
    have hcs := (Finset.mem_filter.mp hc).2
    exact ⟨c, fun h0 => hs0 (by rw [h0, zero_mul] at hcs; exact hcs.symm), hcs⟩
  -- Three 2×2 block unitary constructors in SU3 p 1:
  let mkU01 (a b : K) (hab : a * a ^ p + b * b ^ p = 1) : SU3 p 1 :=
    ⟨⟨Matrix.of ![![a, -b ^ p, 0], ![b, a ^ p, 0], ![0, 0, 1]], by
      rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, zero_mul, add_zero, sub_zero, neg_mul]
      linear_combination hab⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero]
      · rw [hσ_hom, hσ_hom]; exact hab
      · rw [hσ_hom, hσ_hom, hσ_inv, hσ_inv]; ring
      · rw [hσ_hom, hσ_hom]; ring
      · rw [hσ_hom, hσ_hom, hσ_inv, hσ_inv]; linear_combination hab⟩
  let mkU02 (a b : K) (hab : a * a ^ p + b * b ^ p = 1) : SU3 p 1 :=
    ⟨⟨Matrix.of ![![a, 0, -b ^ p], ![0, 1, 0], ![b, 0, a ^ p]], by
      rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_mul]
      linear_combination hab⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero]
      · rw [hσ_hom, hσ_hom]; exact hab
      · rw [hσ_hom, hσ_hom, hσ_inv, hσ_inv]; ring
      · rw [hσ_hom, hσ_hom]; ring
      · rw [hσ_hom, hσ_hom, hσ_inv, hσ_inv]; linear_combination hab⟩
  let mkU12 (a b : K) (hab : a * a ^ p + b * b ^ p = 1) : SU3 p 1 :=
    ⟨⟨Matrix.of ![![1, 0, 0], ![0, a, -b ^ p], ![0, b, a ^ p]], by
      rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_mul]
      linear_combination hab⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero]
      · rw [hσ_hom, hσ_hom]; exact hab
      · rw [hσ_hom, hσ_hom, hσ_inv, hσ_inv]; ring
      · rw [hσ_hom, hσ_hom]; ring
      · rw [hσ_hom, hσ_hom, hσ_inv, hσ_inv]; linear_combination hab⟩
  by_cases h01 : v 0 * (v 0) ^ p + v 1 * (v 1) ^ p ≠ 0
  · have hfix : (v 0 * (v 0) ^ p + v 1 * (v 1) ^ p) ^ p = v 0 * (v 0) ^ p + v 1 * (v 1) ^ p := by
      rw [← hσ_hom, map_add, hσ_hom, hσ_hom, hN_fix, hN_fix]
    obtain ⟨c, hc0, hcN⟩ := hnorm_surj _ h01 hfix
    have hab1 : (v 0 / c) * (v 0 / c) ^ p + (v 1 / c) * (v 1 / c) ^ p = 1 := by
      rw [div_pow, div_pow]; field_simp [hc0, pow_ne_zero p hc0]
      linear_combination -hcN
    have hab2 : c * c ^ p + v 2 * (v 2) ^ p = 1 := by rw [hcN]; exact hv
    refine ⟨mkU01 (v 0 / c) (v 1 / c) hab1 * mkU02 c (v 2) hab2, fun i => ?_⟩
    change ((mkU01 (v 0 / c) (v 1 / c) hab1).1.1 * (mkU02 c (v 2) hab2).1.1) i 0 = v i
    rcases fin3_cases_u i with rfl | rfl | rfl <;>
      simp [mkU01, mkU02, Matrix.mul_apply, Fin.sum_univ_three, div_mul_cancel₀ _ hc0]
  · push Not at h01
    by_cases h02 : v 0 * (v 0) ^ p + v 2 * (v 2) ^ p ≠ 0
    · have hfix : (v 0 * (v 0) ^ p + v 2 * (v 2) ^ p) ^ p = v 0 * (v 0) ^ p + v 2 * (v 2) ^ p := by
        rw [← hσ_hom, map_add, hσ_hom, hσ_hom, hN_fix, hN_fix]
      obtain ⟨c, hc0, hcN⟩ := hnorm_surj _ h02 hfix
      have hab1 : (v 0 / c) * (v 0 / c) ^ p + (v 2 / c) * (v 2 / c) ^ p = 1 := by
        rw [div_pow, div_pow]; field_simp [hc0, pow_ne_zero p hc0]
        linear_combination -hcN
      have hab2 : c * c ^ p + v 1 * (v 1) ^ p = 1 := by rw [hcN]; linear_combination hv
      refine ⟨mkU02 (v 0 / c) (v 2 / c) hab1 * mkU01 c (v 1) hab2, fun i => ?_⟩
      change ((mkU02 (v 0 / c) (v 2 / c) hab1).1.1 * (mkU01 c (v 1) hab2).1.1) i 0 = v i
      rcases fin3_cases_u i with rfl | rfl | rfl <;>
        simp [mkU01, mkU02, Matrix.mul_apply, Fin.sum_univ_three, div_mul_cancel₀ _ hc0]
    · push Not at h02
      have h12 : v 1 * (v 1) ^ p + v 2 * (v 2) ^ p ≠ 0 := by
        have hsum : v 1 * (v 1) ^ p + v 2 * (v 2) ^ p = 2 := by linear_combination 2 * hv - h01 - h02
        rw [hsum]; exact hchar2
      have hfix : (v 1 * (v 1) ^ p + v 2 * (v 2) ^ p) ^ p = v 1 * (v 1) ^ p + v 2 * (v 2) ^ p := by
        rw [← hσ_hom, map_add, hσ_hom, hσ_hom, hN_fix, hN_fix]
      obtain ⟨c, hc0, hcN⟩ := hnorm_surj _ h12 hfix
      have hab1 : (v 1 / c) * (v 1 / c) ^ p + (v 2 / c) * (v 2 / c) ^ p = 1 := by
        rw [div_pow, div_pow]; field_simp [hc0, pow_ne_zero p hc0]
        linear_combination -hcN
      have hab2 : v 0 * (v 0) ^ p + c * c ^ p = 1 := by rw [hcN]; linear_combination hv
      refine ⟨mkU12 (v 1 / c) (v 2 / c) hab1 * mkU01 (v 0) c hab2, fun i => ?_⟩
      change ((mkU12 (v 1 / c) (v 2 / c) hab1).1.1 * (mkU01 (v 0) c hab2).1.1) i 0 = v i
      rcases fin3_cases_u i with rfl | rfl | rfl <;>
        simp [mkU01, mkU12, Matrix.mul_apply, Fin.sum_univ_three, div_mul_cancel₀ _ hc0]

/-! ## Section 3: Exact Closed-Form `charInner = 1 + 4(p - 1)²` Exclusion of Mersenne `PSU_3(p)` -/

private lemma charInner_mem_int_of_linearChar_u {U : Type*} [Group U] [Finite U]
    (hU_ab : IsMulCommutative U) (μ : LinearChar U) (β : U → ℂ) (hβ : β ∈ charRing U) :
    ∃ m : ℤ, charInner β μ.toFunC = (m : ℂ) := by
  have hact_int : ∀ φ, IsActualChar U φ → ∃ m : ℤ, charInner φ μ.toFunC = (m : ℂ) := by
    rintro φ ⟨d, ρ, rfl⟩
    let _ : Fintype U := Fintype.ofFinite U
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
          rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, show (ρ u).comp (ρ v) = ρ (u * v) from (map_mul ρ u v).symm]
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
      have hsum1 : ∑ i, b.repr (fP (b (Sum.inl i))) (Sum.inl i) = (Fintype.card (Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.range fP)) : ℂ) := by
        have hterm : ∀ i, b.repr (fP (b (Sum.inl i))) (Sum.inl i) = 1 := fun i => by
          have hfix : fP (b (Sum.inl i)) = b (Sum.inl i) := by
            have hmem : b (Sum.inl i) ∈ LinearMap.range fP := by
              have h1 : b (Sum.inl i) = (b1 i).1 := by
                dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
                exact add_zero (b1 i).1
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
                simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
                exact zero_add (b2 j).1
              rw [h1]; exact (b2 j).2
            exact LinearMap.mem_ker.mp hmem
          rw [h0, map_zero, Finsupp.zero_apply]
        simp [hterm]
      rw [hsum1, hsum2, add_zero]; congr 1; rw [← Module.finrank_eq_card_basis b1]
    exact ⟨Module.finrank ℂ (LinearMap.range fP), by rw [← hfP_tr, htr_nat]; simp⟩
  refine AddSubgroup.closure_induction (p := fun f _ => ∃ m : ℤ, charInner f μ.toFunC = (m : ℂ)) ?_ ?_ ?_ ?_ hβ
  · exact hact_int
  · exact ⟨0, by unfold charInner; simp⟩
  · rintro f g _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
    refine ⟨m₁ + m₂, ?_⟩
    have hadd : charInner (f + g) μ.toFunC = charInner f μ.toFunC + charInner g μ.toFunC := by
      unfold charInner; simp [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
    rw [hadd, hm₁, hm₂]; push_cast; ring
  · rintro f _ ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    have hneg : charInner (-f) μ.toFunC = -charInner f μ.toFunC := by
      unfold charInner; simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    rw [hneg, hm]; push_cast; ring

/-- Counting the 4 support strata of unit vectors `UnitVec` in `(GaloisField p 2)^3`. -/
private lemma su3_unit_vec_counts (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    let K := GaloisField p 2
    let _ : Fintype K := Fintype.ofFinite K
    let UV := {v : Fin 3 → K // v 0 * (v 0) ^ p + v 1 * (v 1) ^ p + v 2 * (v 2) ^ p = 1}
    let P1 : Finset UV := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 = 0
    let P2 : Finset UV := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 = 0
    let P3 : Finset UV := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 ≠ 0
    let P4 : Finset UV := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 ≠ 0
    P1.card = p + 1 ∧
    P2.card = (p + 1) ^ 2 * (p - 2) ∧
    P3.card = (p + 1) ^ 2 * (p - 2) ∧
    P4.card = (p + 1) ^ 3 * ((p - 1) + (p - 2) ^ 2) := by
  have hp : p.Prime := Fact.out
  let K := GaloisField p 2
  let _ : Fintype K := Fintype.ofFinite K
  let σ : K ≃+* K := (galoisFrobEquiv p 2) ^ 1
  have hσ_hom : ∀ x : K, σ.toRingHom x = x ^ p := fun x => by
    dsimp only [σ]; simpa [pow_one] using galoisFrobEquiv_pow_apply p 2 1 x
  have hσ_inv : ∀ x : K, (x ^ p) ^ p = x := fun x => by
    rw [← pow_mul, ← sq]
    have hK_card : Fintype.card K = p ^ 2 := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
    rw [← hK_card]; exact FiniteField.pow_card x
  have hN_fix : ∀ x : K, (x * x ^ p) ^ p = x * x ^ p := fun x => by rw [mul_pow, hσ_inv, mul_comm]
  have hN_ne0 : ∀ x : K, x ≠ 0 → x * x ^ p ≠ 0 := fun x hx => mul_ne_zero hx (pow_ne_zero p hx)
  have hfib := (galoisField_sq_norm_fiber p).1
  have hfix_card := (galoisField_sq_norm_fiber p).2
  let Fix : Finset K := Finset.univ.filter fun s : K => s ≠ 0 ∧ s ^ p = s
  have hFix_card : Fix.card = p - 1 := hfix_card
  have h1_in_Fix : (1 : K) ∈ Fix := Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_ne_zero, one_pow p⟩
  have hsub_fix : ∀ s t : K, s ^ p = s → t ^ p = t → (s - t) ^ p = s - t := fun s t hs ht => by
    rw [← hσ_hom, map_sub, hσ_hom, hσ_hom, hs, ht]
  have hneg_fix : ∀ s : K, s ^ p = s → (-s) ^ p = -s := fun s hs => by
    rw [← hσ_hom, map_neg, hσ_hom, hs]
  let UV := {v : Fin 3 → K // v 0 * (v 0) ^ p + v 1 * (v 1) ^ p + v 2 * (v 2) ^ p = 1}
  let P1 : Finset UV := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 = 0
  let P2 : Finset UV := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 = 0
  let P3 : Finset UV := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 ≠ 0
  let P4 : Finset UV := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 ≠ 0
  have hP1 : P1.card = p + 1 := by
    have hbij : P1.card = (Finset.univ.filter fun x : K => x * x ^ p = 1).card := by
      refine Finset.card_bij (fun v _ => v.1 0) ?_ ?_ ?_
      · intro v hv; have h := (Finset.mem_filter.mp hv).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hv1 := v.2; rw [h.2.1, h.2.2] at hv1; simpa using hv1
      · intro v₁ hv₁ v₂ hv₂ h0
        have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
        apply Subtype.ext; ext i; rcases fin3_cases_u i with rfl | rfl | rfl
        · exact h0
        · exact h1.2.1.trans h2.2.1.symm
        · exact h1.2.2.trans h2.2.2.symm
      · intro x hx; have hx1 := (Finset.mem_filter.mp hx).2
        have hx0 : x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hx1; exact zero_ne_one hx1
        refine ⟨⟨![x, 0, 0], by simp [hx1]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, rfl, rfl⟩, rfl⟩
    rw [hbij]; exact hfib 1 one_ne_zero (one_pow p)
  -- Helper: count pairs (x, y) ∈ K^2 with x ≠ 0, y ≠ 0, x*x^p + y*y^p = s (for s ∈ Fix):
  -- For each a ∈ Fix \ {s}, a ≠ 0 and s - a ∈ Fix, giving (p+1)^2 pairs; total = (p+1)^2 * (p - 2)!
  have hpair_count : ∀ s : K, s ≠ 0 → s ^ p = s →
      (Finset.univ.filter fun q : K × K => q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 * q.1 ^ p + q.2 * q.2 ^ p = s).card =
      (p + 1) ^ 2 * (p - 2) := fun s hs0 hsp => by
    let S := Finset.univ.filter fun q : K × K => q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 * q.1 ^ p + q.2 * q.2 ^ p = s
    have hpart : S.card = ∑ a ∈ Fix.erase s, (S.filter fun q => q.1 * q.1 ^ p = a).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext q; simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Fix, Finset.mem_univ, true_and]
        constructor
        · intro hq
          refine ⟨q.1 * q.1 ^ p, ⟨?_, hN_ne0 q.1 hq.1, hN_fix q.1⟩, hq, rfl⟩
          intro heq; rw [heq] at hq
          have : q.2 * q.2 ^ p = 0 := by linear_combination hq.2.2
          exact hN_ne0 q.2 hq.2.1 this
        · rintro ⟨_, _, hq, _⟩; exact hq
      · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro q hqa hqb
        exact hab ((Finset.mem_filter.mp hqa).2.symm.trans (Finset.mem_filter.mp hqb).2)
    have hterm : ∀ a ∈ Fix.erase s, (S.filter fun q => q.1 * q.1 ^ p = a).card = (p + 1) ^ 2 := fun a ha => by
      have ha_ne_s : a ≠ s := (Finset.mem_erase.mp ha).1
      have ha_fix := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
      have hsa_ne0 : s - a ≠ 0 := sub_ne_zero.mpr ha_ne_s.symm
      have hsa_fix : (s - a) ^ p = s - a := hsub_fix s a hsp ha_fix.2
      have hEq : (S.filter fun q => q.1 * q.1 ^ p = a) =
          (Finset.univ.filter fun x : K => x * x ^ p = a) ×ˢ (Finset.univ.filter fun y : K => y * y ^ p = s - a) := by
        ext ⟨x, y⟩; simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, _, hxy⟩, hxa⟩; exact ⟨hxa, by linear_combination hxy - hxa⟩
        · rintro ⟨hxa, hya⟩
          have hx0 : x ≠ 0 := fun h0 => ha_fix.1 (by rw [h0, zero_mul] at hxa; exact hxa.symm)
          have hy0 : y ≠ 0 := fun h0 => hsa_ne0 (by rw [h0, zero_mul] at hya; exact hya.symm)
          exact ⟨⟨hx0, hy0, by linear_combination hxa + hya⟩, hxa⟩
      rw [hEq, Finset.card_product, hfib a ha_fix.1 ha_fix.2, hfib (s - a) hsa_ne0 hsa_fix, sq]
    rw [hpart, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0, hsp⟩), hFix_card, mul_comm,
      show p - 1 - 1 = p - 2 by omega]
  have hP2 : P2.card = (p + 1) ^ 2 * (p - 2) := by
    have hbij : P2.card = (Finset.univ.filter fun q : K × K => q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 * q.1 ^ p + q.2 * q.2 ^ p = 1).card := by
      refine Finset.card_bij (fun v _ => (v.1 0, v.1 1)) ?_ ?_ ?_
      · intro v hv; have h := (Finset.mem_filter.mp hv).2
        have hv1 := v.2; rw [h.2.2] at hv1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1, by simpa using hv1⟩
      · intro v₁ hv₁ v₂ hv₂ hq
        have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
        apply Subtype.ext; ext i; rcases fin3_cases_u i with rfl | rfl | rfl
        · exact congr_arg Prod.fst hq
        · exact congr_arg Prod.snd hq
        · exact h1.2.2.trans h2.2.2.symm
      · rintro ⟨x, y⟩ hq; have h := (Finset.mem_filter.mp hq).2
        refine ⟨⟨![x, y, 0], by simp [h.2.2]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1, rfl⟩, rfl⟩
    rw [hbij]; exact hpair_count 1 one_ne_zero (one_pow p)
  have hP3 : P3.card = (p + 1) ^ 2 * (p - 2) := by
    have hbij : P3.card = (Finset.univ.filter fun q : K × K => q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 * q.1 ^ p + q.2 * q.2 ^ p = 1).card := by
      refine Finset.card_bij (fun v _ => (v.1 0, v.1 2)) ?_ ?_ ?_
      · intro v hv; have h := (Finset.mem_filter.mp hv).2
        have hv1 := v.2; rw [h.2.1] at hv1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.2, by simpa using hv1⟩
      · intro v₁ hv₁ v₂ hv₂ hq
        have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
        apply Subtype.ext; ext i; rcases fin3_cases_u i with rfl | rfl | rfl
        · exact congr_arg Prod.fst hq
        · exact h1.2.1.trans h2.2.1.symm
        · exact congr_arg Prod.snd hq
      · rintro ⟨x, z⟩ hq; have h := (Finset.mem_filter.mp hq).2
        refine ⟨⟨![x, 0, z], by simp [h.2.2]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, rfl, h.2.1⟩, rfl⟩
    rw [hbij]; exact hpair_count 1 one_ne_zero (one_pow p)
  have hP4 : P4.card = (p + 1) ^ 3 * ((p - 1) + (p - 2) ^ 2) := by
    -- Partition P4 by a = v 0 * (v 0)^p ∈ Fix:
    -- a = 1: v 1 * v 1^p + v 2 * v 2^p = 0 => (p + 1) * (p - 1) * (p + 1)^2 = (p + 1)^3 * (p - 1)!
    -- a ≠ 1 (p - 2 choices): v 1 * v 1^p + v 2 * v 2^p = 1 - a ∈ Fix => (p + 1) * (p + 1)^2 * (p - 2)!
    have hpart : P4.card = ∑ a ∈ Fix, (P4.filter fun v => v.1 0 * (v.1 0) ^ p = a).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v; simp only [P4, Finset.mem_biUnion, Finset.mem_filter, Fix, Finset.mem_univ, true_and]
        constructor
        · intro hv; exact ⟨v.1 0 * (v.1 0) ^ p, ⟨hN_ne0 _ hv.1, hN_fix _⟩, hv, rfl⟩
        · rintro ⟨_, _, hv, _⟩; exact hv
      · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro v hva hvb
        exact hab ((Finset.mem_filter.mp hva).2.symm.trans (Finset.mem_filter.mp hvb).2)
    have hterm1 : (P4.filter fun v => v.1 0 * (v.1 0) ^ p = 1).card = (p + 1) ^ 3 * (p - 1) := by
      -- v 0 in fiber of 1 (size p+1), v 1 nonzero with b = N(v 1) ∈ Fix (p-1 choices, p+1 each), v 2 in fiber of -b (p+1 choices)!
      let S0 := Finset.univ.filter fun q : K × K => q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 * q.1 ^ p + q.2 * q.2 ^ p = 0
      have hS0_card : S0.card = (p + 1) ^ 2 * (p - 1) := by
        have hpS : S0.card = ∑ b ∈ Fix, (S0.filter fun q => q.1 * q.1 ^ p = b).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext q; simp only [S0, Finset.mem_biUnion, Finset.mem_filter, Fix, Finset.mem_univ, true_and]
            constructor
            · intro hq; exact ⟨q.1 * q.1 ^ p, ⟨hN_ne0 _ hq.1, hN_fix _⟩, hq, rfl⟩
            · rintro ⟨_, _, hq, _⟩; exact hq
          · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro q hqa hqb
            exact hab ((Finset.mem_filter.mp hqa).2.symm.trans (Finset.mem_filter.mp hqb).2)
        have htS : ∀ b ∈ Fix, (S0.filter fun q => q.1 * q.1 ^ p = b).card = (p + 1) ^ 2 := fun b hb => by
          have hb_fix := (Finset.mem_filter.mp hb).2
          have hnb0 : -b ≠ 0 := neg_ne_zero.mpr hb_fix.1
          have hnb_fix : (-b) ^ p = -b := hneg_fix b hb_fix.2
          have hEq : (S0.filter fun q => q.1 * q.1 ^ p = b) =
              (Finset.univ.filter fun x : K => x * x ^ p = b) ×ˢ (Finset.univ.filter fun y : K => y * y ^ p = -b) := by
            ext ⟨x, y⟩; simp only [S0, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨_, _, hxy⟩, hxb⟩; exact ⟨hxb, by linear_combination hxy - hxb⟩
            · rintro ⟨hxb, hyb⟩
              have hx0 : x ≠ 0 := fun h0 => hb_fix.1 (by rw [h0, zero_mul] at hxb; exact hxb.symm)
              have hy0 : y ≠ 0 := fun h0 => hnb0 (by rw [h0, zero_mul] at hyb; exact hyb.symm)
              exact ⟨⟨hx0, hy0, by linear_combination hxb + hyb⟩, hxb⟩
          rw [hEq, Finset.card_product, hfib b hb_fix.1 hb_fix.2, hfib (-b) hnb0 hnb_fix, sq]
        rw [hpS, Finset.sum_congr rfl htS, Finset.sum_const, smul_eq_mul, hFix_card, mul_comm]
      have hbij : (P4.filter fun v => v.1 0 * (v.1 0) ^ p = 1).card =
          ((Finset.univ.filter fun x : K => x * x ^ p = 1) ×ˢ S0).card := by
        refine Finset.card_bij (fun v _ => (v.1 0, (v.1 1, v.1 2))) ?_ ?_ ?_
        · intro v hv; have h := Finset.mem_filter.mp hv; have hv4 := (Finset.mem_filter.mp h.1).2
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv4.2.1, hv4.2.2, by linear_combination v.2 - h.2⟩⟩
        · intro v₁ _ v₂ _ hq
          apply Subtype.ext; ext i; rcases fin3_cases_u i with rfl | rfl | rfl
          · exact congr_arg Prod.fst hq
          · exact congr_arg (fun z => z.2.1) hq
          · exact congr_arg (fun z => z.2.2) hq
        · rintro ⟨x, y, z⟩ hq
          have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
          have hx0 : x ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
          refine ⟨⟨![x, y, z], by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linear_combination h1 + h2.2.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, h2.1, h2.2.1⟩, h1⟩, rfl⟩
      rw [hbij, Finset.card_product, hfib 1 one_ne_zero (one_pow p), hS0_card]; ring
    have hterm_ne1 : ∀ a ∈ Fix.erase 1, (P4.filter fun v => v.1 0 * (v.1 0) ^ p = a).card = (p + 1) ^ 3 * (p - 2) := fun a ha => by
      have ha1 : a ≠ 1 := (Finset.mem_erase.mp ha).1
      have ha_fix := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
      have h1a0 : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
      have h1a_fix : (1 - a) ^ p = 1 - a := hsub_fix 1 a (one_pow p) ha_fix.2
      let Sa := Finset.univ.filter fun q : K × K => q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 * q.1 ^ p + q.2 * q.2 ^ p = 1 - a
      have hbij : (P4.filter fun v => v.1 0 * (v.1 0) ^ p = a).card =
          ((Finset.univ.filter fun x : K => x * x ^ p = a) ×ˢ Sa).card := by
        refine Finset.card_bij (fun v _ => (v.1 0, (v.1 1, v.1 2))) ?_ ?_ ?_
        · intro v hv; have h := Finset.mem_filter.mp hv; have hv4 := (Finset.mem_filter.mp h.1).2
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv4.2.1, hv4.2.2, by linear_combination v.2 - h.2⟩⟩
        · intro v₁ _ v₂ _ hq
          apply Subtype.ext; ext i; rcases fin3_cases_u i with rfl | rfl | rfl
          · exact congr_arg Prod.fst hq
          · exact congr_arg (fun z => z.2.1) hq
          · exact congr_arg (fun z => z.2.2) hq
        · rintro ⟨x, y, z⟩ hq
          have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
          have hx0 : x ≠ 0 := fun h0 => ha_fix.1 (by rw [h0, zero_mul] at h1; exact h1.symm)
          refine ⟨⟨![x, y, z], by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linear_combination h1 + h2.2.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, h2.1, h2.2.1⟩, h1⟩, rfl⟩
      rw [hbij, Finset.card_product, hfib a ha_fix.1 ha_fix.2, hpair_count (1 - a) h1a0 h1a_fix]; ring
    rw [hpart, ← Finset.add_sum_erase _ _ h1_in_Fix, hterm1, Finset.sum_congr rfl hterm_ne1,
      Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h1_in_Fix, hFix_card,
      show p - 1 - 1 = p - 2 by omega]; ring
  exact ⟨hP1, hP2, hP3, hP4⟩

set_option maxHeartbeats 1200000 in
/-- **Proposition 4.3(1) (`PSU_3(p)` for Mersenne primes `p = 2^a - 1 ≥ 3`)**:
`PSU3 p 1` does not satisfy `(R)`. -/
theorem not_hasPropertyR_PSU3_mersenne (p a : ℕ) [Fact p.Prime] (ha : 2 ≤ a) (hp : p + 1 = 2 ^ a) :
    ¬ HasPropertyR (PSU3 p 1) := by
  intro hR_PSU
  obtain ⟨ePSU⟩ := psu3_mulEquiv_su3_of_mersenne p a hp
  have hR : HasPropertyR (SU3 p 1) := hasPropertyR_of_mulEquiv ePSU.symm hR_PSU
  have hPrime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have : 4 ≤ 2 ^ a := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha); omega
  have hp2 : p ≠ 2 := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField p 2
  let _ : Fintype K := Fintype.ofFinite K
  let σ : K ≃+* K := (galoisFrobEquiv p 2) ^ 1
  have hσ_hom : ∀ x : K, σ.toRingHom x = x ^ p := fun x => by
    dsimp only [σ]; simpa [pow_one] using galoisFrobEquiv_pow_apply p 2 1 x
  let G := SU3 p 1
  let N1 : Subgroup Kˣ := (powMonoidHom (p + 1) : Kˣ →* Kˣ).ker
  let n : ℕ := 2 ^ a
  have hn_ge4 : 4 ≤ n := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha)
  have hn_pos : 0 < n := by omega
  have hN1_card : Nat.card N1 = n := by
    have hK_card : Fintype.card K = p ^ 2 := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
    have hKu_card : Fintype.card Kˣ = p ^ 2 - 1 := by rw [Fintype.card_units, hK_card]
    have hfac : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      have h1p2 : 1 ≤ p ^ 2 := by nlinarith [hPrime.two_le]
      zify [hPrime.one_le, h1p2]; ring
    obtain ⟨g, hg⟩ := (inferInstance : IsCyclic Kˣ).exists_generator
    have hg_ord : orderOf g = (p + 1) * (p - 1) := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hKu_card, hfac]
    let h0 : Kˣ := g ^ (p - 1)
    have hh0_ord : orderOf h0 = p + 1 := by
      rw [orderOf_pow, hg_ord, Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ (by omega)]
    have hker_eq : N1 = Subgroup.zpowers h0 := by
      apply le_antisymm
      · intro x hx; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
        have h1 : g ^ (((p + 1 : ℕ) : ℤ) * k) = 1 := by rw [mul_comm, zpow_mul, zpow_natCast]; exact hx
        have hdvd : (((p + 1) * (p - 1) : ℕ) : ℤ) ∣ ((p + 1 : ℕ) : ℤ) * k := by
          have := orderOf_dvd_iff_zpow_eq_one.mpr h1; rwa [hg_ord] at this
        have hpm1 : ((p - 1 : ℕ) : ℤ) ∣ k :=
          (mul_dvd_mul_iff_left (by positivity : ((p + 1 : ℕ) : ℤ) ≠ 0)).mp (by rwa [Nat.cast_mul] at hdvd)
        rcases hpm1 with ⟨m, rfl⟩
        exact ⟨m, by change (g ^ (p - 1)) ^ m = g ^ (((p - 1 : ℕ) : ℤ) * m); rw [← zpow_natCast, ← zpow_mul]⟩
      · rw [Subgroup.zpowers_le]; change h0 ^ (p + 1) = 1; rw [← hh0_ord, pow_orderOf_eq_one]
    rw [hker_eq, Nat.card_zpowers, hh0_ord, hp]
  have hN1_norm : ∀ x : N1, (x.1 : K) * (x.1 : K) ^ p = 1 := fun x => by
    rw [← pow_succ']; exact congr_arg Units.val x.2
  let mkDiag (x y : N1) : G :=
    ⟨⟨Matrix.diagonal ![(x.1 : K), (y.1 : K), (((x * y)⁻¹.1) : K)], by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Subgroup.coe_inv, Subgroup.coe_mul, Units.val_inv_eq_inv_val, Units.val_mul]
      exact mul_inv_cancel₀ (mul_ne_zero x.1.ne_zero y.1.ne_zero)⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
          mul_zero, zero_mul, add_zero, zero_add]
      · rw [hσ_hom]; exact hN1_norm x
      · rw [hσ_hom]; exact hN1_norm y
      · rw [hσ_hom]; exact hN1_norm (x * y)⁻¹⟩
  let diagHom : N1 × N1 →* G :=
    { toFun := fun q => mkDiag q.1 q.2
      map_one' := Subtype.ext (Subtype.ext (by
        ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
          simp [mkDiag, Matrix.diagonal_apply]))
      map_mul' := fun q₁ q₂ => Subtype.ext (Subtype.ext (by
        change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
        rcases fin3_cases_u i with rfl | rfl | rfl
        · simp
        · simp
        · simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.fst_mul, Prod.snd_mul,
            Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev]; ring)) }
  have hdiag_inj : Function.Injective diagHom := fun q₁ q₂ h => by
    have hM := congr_arg (fun g : G => g.1.1) h
    have h0 : (q₁.1.1 : K) = (q₂.1.1 : K) := by simpa [diagHom, mkDiag] using congr_fun (congr_fun hM 0) 0
    have h1 : (q₁.2.1 : K) = (q₂.2.1 : K) := by simpa [diagHom, mkDiag] using congr_fun (congr_fun hM 1) 1
    exact Prod.ext (Subtype.ext (Units.ext h0)) (Subtype.ext (Units.ext h1))
  let A : Subgroup G := diagHom.range
  let eA : N1 × N1 ≃* A :=
    MulEquiv.ofBijective diagHom.rangeRestrict ⟨fun a b h => hdiag_inj (congr_arg Subtype.val h), diagHom.rangeRestrict_surjective⟩
  have hA_card : Nat.card A = 2 ^ (2 * a) := by
    rw [← Nat.card_congr eA.toEquiv, Nat.card_prod, hN1_card, ← pow_add, two_mul]
  have hA_p2 : IsPGroup 2 A := IsPGroup.of_card (n := 2 * a) hA_card
  have hA_ab : IsMulCommutative A := ⟨⟨fun x y => eA.symm.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have hA_nc : ¬ IsCyclic A := fun hcyc => by
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hg_pow : g ^ n = 1 := eA.symm.injective (by
      rw [map_pow, map_one]; apply Prod.ext
      · let _ : Fintype N1 := Fintype.ofFinite N1
        change (eA.symm g).1 ^ n = 1; rw [← hN1_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      · let _ : Fintype N1 := Fintype.ofFinite N1
        change (eA.symm g).2 ^ n = 1; rw [← hN1_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one)
    have hle : Nat.card A ≤ 2 ^ a := by
      rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
      exact Nat.le_of_dvd (pow_pos (by decide) a) (orderOf_dvd_of_pow_eq_one hg_pow)
    rw [hA_card] at hle
    have hlt : 2 ^ a < 2 ^ (2 * a) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  obtain ⟨g0, hg0⟩ := (inferInstance : IsCyclic N1).exists_generator
  have hg0_ord : orderOf g0 = n := by rw [orderOf_eq_card_of_forall_mem_zpowers hg0, hN1_card]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  let ζu : ℂˣ := Units.mk0 ζ (Complex.exp_ne_zero _)
  have hζ_pow : ζ ^ n = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn_pos.ne')]; exact Complex.exp_two_pi_mul_I
  have hζu_pow : ζu ^ n = 1 := Units.ext (by simpa [ζu] using hζ_pow)
  have hζu_ord : orderOf ζu = n := by
    apply orderOf_eq_of_pow_and_pow_div_prime hn_pos hζu_pow
    intro q hq hqd h1
    have h1c : ζ ^ (n / q) = 1 := congr_arg Units.val h1
    dsimp only [ζ] at h1c; rw [← Complex.exp_nat_mul] at h1c
    have heq : ((n / q : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / ↑n) =
        ↑(2 * Real.pi * ((n / q : ℕ) : ℝ) / (n : ℝ)) * Complex.I := by push_cast; ring
    rw [heq, Complex.exp_eq_one_iff] at h1c
    rcases h1c with ⟨k, hk⟩
    have him := congr_arg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
      mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im] at him
    have hdiv_pos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn_pos hqd) hq.pos
    have hdiv_lt : n / q < n := Nat.div_lt_self hn_pos hq.one_lt
    have hk_eq : (k : ℝ) = ((n / q : ℕ) : ℝ) / (n : ℝ) := by
      apply mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      have him' : 2 * Real.pi * ((n / q : ℕ) : ℝ) / (n : ℝ) = (k : ℝ) * (2 * Real.pi) := by simpa [mul_assoc] using him
      linear_combination -him'
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by rw [hk_eq]; positivity)
    have hk1 : k < 1 := by
      exact_mod_cast (show (k : ℝ) < 1 by rw [hk_eq]; exact (div_lt_one (Nat.cast_pos.mpr hn_pos)).mpr (Nat.cast_lt.mpr hdiv_lt))
    omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  let eN1 : Multiplicative (ZMod n) ≃* N1 :=
    MulEquiv.ofBijective
      ({ toFun := fun k => g0 ^ (Multiplicative.toAdd k).val
         map_one' := by simp
         map_mul' := fun x y => by
           change g0 ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val = _
           rw [ZMod.val_add, ← pow_add]
           have hmod := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) n
           have hgn : g0 ^ n = 1 := hg0_ord ▸ pow_orderOf_eq_one g0
           conv_rhs => rw [← hmod, pow_add, pow_mul, hgn, one_pow, one_mul] } : Multiplicative (ZMod n) →* N1)
      (bijective_of_injective_of_card_eq
        (fun x y h => by
          have hmod := pow_eq_pow_iff_modEq.mp h
          rw [hg0_ord, Nat.ModEq, Nat.mod_eq_of_lt (Multiplicative.toAdd x).val_lt,
            Nat.mod_eq_of_lt (Multiplicative.toAdd y).val_lt] at hmod
          exact Multiplicative.toAdd.injective (ZMod.val_injective n hmod))
        (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card, hN1_card]))
  let lam : N1 →* ℂˣ :=
    { toFun := fun c => ζu ^ (Multiplicative.toAdd (eN1.symm c)).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul, toAdd_mul, ZMod.val_add, ← pow_add]
        have hmod := Nat.div_add_mod ((Multiplicative.toAdd (eN1.symm x)).val + (Multiplicative.toAdd (eN1.symm y)).val) n
        conv_rhs => rw [← hmod, pow_add, pow_mul, hζu_pow, one_pow, one_mul] }
  have hlam_inj : Function.Injective lam := by
    rw [injective_iff_map_eq_one]; intro c hc
    have hdvd : n ∣ (Multiplicative.toAdd (eN1.symm c)).val := by
      have hd := orderOf_dvd_of_pow_eq_one hc; rwa [hζu_ord] at hd
    have h0 : (Multiplicative.toAdd (eN1.symm c)).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd (eN1.symm c)).val_lt
    exact eN1.symm.injective (by rw [map_one]; exact Multiplicative.toAdd.injective (by rw [toAdd_one]; exact ZMod.val_injective n (h0.trans ZMod.val_zero.symm)))
  -- Line stabilizer M = {g ∈ SU3 p 1 | g 1 0 = 0 ∧ g 2 0 = 0} and linear character ψM(g) = lam(g 0 0)!
  let M : Subgroup G :=
    { carrier := {g : G | g.1.1 1 0 = 0 ∧ g.1.1 2 0 = 0}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hx.1, hx.2, hy.1, hy.2]
      inv_mem' := fun {x} hx => by
        have hx00_norm : x.1.1 0 0 * (x.1.1 0 0) ^ p = 1 := by
          have hu := congr_fun (congr_fun x.2 0) 0
          simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
            Matrix.one_apply, ↓reduceIte, hx.1, hx.2, map_zero, zero_mul, add_zero, hσ_hom] at hu; exact hu
        have hx00_ne0 : x.1.1 0 0 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hx00_norm; exact zero_ne_one hx00_norm
        have hmul : x⁻¹.1.1 * x.1.1 = 1 := congr_arg (fun g : G => g.1.1) (inv_mul_cancel x)
        have h10 : x⁻¹.1.1 1 0 * x.1.1 0 0 = 0 := by
          have h := congr_fun (congr_fun hmul 1) 0
          simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, ↓reduceIte, one_ne_zero,
            hx.1, hx.2, mul_zero, add_zero] at h; exact h
        have h20 : x⁻¹.1.1 2 0 * x.1.1 0 0 = 0 := by
          have h := congr_fun (congr_fun hmul 2) 0
          simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, ↓reduceIte, fin3_ne20,
            hx.1, hx.2, mul_zero, add_zero] at h; exact h
        exact ⟨(mul_eq_zero.mp h10).resolve_right hx00_ne0, (mul_eq_zero.mp h20).resolve_right hx00_ne0⟩ }
  have hM_norm00 : ∀ m : M, m.1.1.1 0 0 * (m.1.1.1 0 0) ^ p = 1 := fun m => by
    have hu := congr_fun (congr_fun m.1.2 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.one_apply, ↓reduceIte, m.2.1, m.2.2, map_zero, zero_mul, add_zero, hσ_hom] at hu; exact hu
  have hM_ne0 : ∀ m : M, m.1.1.1 0 0 ≠ 0 := fun m h0 => by
    have := hM_norm00 m; rw [h0, zero_mul] at this; exact zero_ne_one this
  let m00_N1 (m : M) : N1 := ⟨Units.mk0 (m.1.1.1 0 0) (hM_ne0 m), Units.ext (by
    change (m.1.1.1 0 0) ^ (p + 1) = 1; rw [pow_succ']; exact hM_norm00 m)⟩
  let ψM : LinearChar M :=
    { toFun := fun m => lam (m00_N1 m)
      map_one' := by have : m00_N1 1 = 1 := Subtype.ext (Units.ext rfl); rw [this, map_one]
      map_mul' := fun m₁ m₂ => by
        rw [← map_mul]; congr 1; apply Subtype.ext; apply Units.ext
        change (m₁.1.1.1 * m₂.1.1.1) 0 0 = m₁.1.1.1 0 0 * m₂.1.1.1 0 0
        simp only [Matrix.mul_apply, Fin.sum_univ_three, m₂.2.1, m₂.2.2, mul_zero, add_zero] }
  let χ : G → ℂ := indChar M ψM.toFunC
  have hχ_mem : χ ∈ charRing G := indChar_mem_charRing M (linearChar_mem_charRing ψM)
  -- Step A: Apply Lemma 2.5(1) on U := A^2 ≤ A to get ⟨resChar U (resChar A χ), μ₁⟩_U is EVEN!
  obtain ⟨k, hα_I⟩ := hR χ hχ_mem
  let α : G → ℂ := χ - (k : ℂ) • trivChar G
  have hαA : resChar A α ∈ cyclicIndSubgroup A := lem_2_1_basics_proved.2.1 A α hα_I
  obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 G))
  have hP2_nc : ¬ IsCyclic P2 := fun hcyc => by
    obtain ⟨Q2, hA_le⟩ := hA_p2.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P2 Q2
    have hQ2_cyc : IsCyclic Q2 := by
      let eC : P2 ≃* Q2 :=
        { toFun := fun x => ⟨g * x.1 * g⁻¹, hg ▸ (by rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨x.1, x.2, rfl⟩)⟩
          invFun := fun y => ⟨g⁻¹ * y.1 * g, by
            have hy : y.1 ∈ ((g • P2 : Sylow 2 G) : Subgroup G) := hg ▸ y.2
            rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hy
            rcases hy with ⟨z, hz, heq⟩; exact (show g⁻¹ * y.1 * g = z by rw [← heq]; simp [MulAut.conj_apply, mul_assoc]) ▸ hz⟩
          left_inv := fun _ => Subtype.ext (by group)
          right_inv := fun _ => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
      exact isCyclic_of_surjective eC.toMonoidHom eC.surjective
    let emb : A ≃* A.subgroupOf (Q2 : Subgroup G) :=
      { toFun := fun x => ⟨⟨x.1, hA_le x.2⟩, x.2⟩, invFun := fun x => ⟨x.1.1, x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
    exact hA_nc (isCyclic_of_surjective emb.symm.toMonoidHom emb.symm.surjective)
  have h2_dvd_G : 2 ∣ Nat.card G :=
    (dvd_pow_self 2 (by omega : 2 * a ≠ 0)).trans (hA_card ▸ Subgroup.card_subgroup_dvd_card A)
  have hloc2 : HasLocalPropertyR G 2 := (lem_2_1_basics_proved.2.2.mp hR) 2 Nat.prime_two h2_dvd_G
  let U : Subgroup A := Subgroup.closure {y : A | ∃ x : A, y = x ^ 2}
  obtain ⟨β, hβ_char, hαU⟩ := (lem_2_5_small_support_proved 2 Nat.prime_two P2 hP2_nc hloc2).1 A hA_p2 hA_ab hA_nc (resChar A α) hαA
  let μ₁ : LinearChar U :=
    { toFun := fun u => lam (eA.symm u.1).1
      map_one' := by simp
      map_mul' := fun u₁ u₂ => by simp [map_mul] }
  have hμ₁_ne1 : μ₁ ≠ 1 := fun h1 => by
    let u0 : A := eA (g0, 1) ^ 2
    have hu0_mem : u0 ∈ U := Subgroup.subset_closure ⟨eA (g0, 1), rfl⟩
    have hv := DFunLike.congr_fun h1 ⟨u0, hu0_mem⟩
    have heq : (eA.symm u0).1 = g0 ^ 2 := by
      change (eA.symm (eA (g0, 1) ^ 2)).1 = g0 ^ 2; rw [map_pow, eA.symm_apply_apply]; rfl
    change lam (eA.symm u0).1 = 1 at hv; rw [heq] at hv
    have hg02 : g0 ^ 2 = 1 := hlam_inj (hv.trans (map_one lam).symm)
    have hdvd := orderOf_dvd_of_pow_eq_one hg02; rw [hg0_ord] at hdvd
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have hinner_even : ∃ m : ℤ, charInner (resChar U (resChar A χ)) μ₁.toFunC = (2 * m : ℂ) := by
    have hres_eq : resChar U (resChar A χ) = (k : ℂ) • trivChar U + (2 : ℂ) • β := by
      funext u; have h1 := congr_fun hαU u
      change χ u.1.1 - (k : ℂ) * 1 = (2 : ℂ) * β u at h1
      change χ u.1.1 = (k : ℂ) * 1 + (2 : ℂ) * β u; linear_combination h1
    rw [hres_eq]
    have hU_ab : IsMulCommutative U := ⟨⟨fun x y => Subtype.ext (hA_ab.is_comm.comm x.1 y.1)⟩⟩
    have htriv_orth : charInner (trivChar U) μ₁.toFunC = 0 := by
      unfold charInner trivChar LinearChar.toFunC
      have hsum : ∑ u : U, (1 : ℂ) * (μ₁ u⁻¹ : ℂ) = 0 := by
        obtain ⟨u₀, hu₀⟩ : ∃ u₀ : U, μ₁ u₀ ≠ 1 := by
          by_contra hall; push Not at hall; exact hμ₁_ne1 (MonoidHom.ext hall)
        have hshift : (μ₁ u₀⁻¹ : ℂ) * ∑ u : U, (μ₁ u⁻¹ : ℂ) = ∑ u : U, (μ₁ u⁻¹ : ℂ) := by
          rw [Finset.mul_sum]
          have hrew : ∀ u : U, (μ₁ u₀⁻¹ : ℂ) * (μ₁ u⁻¹ : ℂ) = (μ₁ (u * u₀)⁻¹ : ℂ) := fun u => by
            rw [mul_inv_rev, map_mul, Units.val_mul]
          simp_rw [hrew]; exact Fintype.sum_equiv (Equiv.mulRight u₀) _ _ (fun _ => rfl)
        have hne : (μ₁ u₀⁻¹ : ℂ) - 1 ≠ 0 := by
          intro h0; apply hu₀
          have h2 : μ₁ u₀⁻¹ = 1 := Units.ext (sub_eq_zero.mp h0)
          rw [map_inv, inv_eq_one] at h2; exact h2
        have hmul0 : ((μ₁ u₀⁻¹ : ℂ) - 1) * ∑ u : U, (μ₁ u⁻¹ : ℂ) = 0 := by linear_combination hshift
        simpa using (mul_eq_zero.mp hmul0).resolve_left hne
      simp only [Pi.one_apply]
      exact mul_eq_zero_of_right _ (by convert hsum)
    obtain ⟨m, hm⟩ := charInner_mem_int_of_linearChar_u hU_ab μ₁ β hβ_char
    refine ⟨m, ?_⟩
    have hlin : charInner ((k : ℂ) • trivChar U + (2 : ℂ) • β) μ₁.toFunC =
        (k : ℂ) * charInner (trivChar U) μ₁.toFunC + (2 : ℂ) * charInner β μ₁.toFunC := by
      unfold charInner; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]; ring
    rw [hlin, htriv_orth, hm, mul_zero, zero_add]
  -- Step B: Compute the exact closed form charInner (resChar U (resChar A χ)) μ₁.toFunC = 1 + 4 * (p - 1)^2!
  let SqN1 : Subgroup N1 := (powMonoidHom 2 : N1 →* N1).range
  have hSqN1_card : Nat.card SqN1 = 2 ^ (a - 1) := by
    let sqN : N1 →* N1 := powMonoidHom 2
    have hker2 : Nat.card sqN.ker = 2 := by
      let f : Bool → sqN.ker := fun b =>
        if b then ⟨1, one_pow 2⟩ else ⟨g0 ^ (n / 2), by
          change (g0 ^ (n / 2)) ^ 2 = 1
          rw [← pow_mul, show n / 2 * 2 = n by
            dsimp only [n]; rw [show 2 ^ a = 2 ^ (a - 1) * 2 by rw [← pow_succ, show a - 1 + 1 = a by omega],
              Nat.mul_div_cancel _ (by decide)], ← hg0_ord, pow_orderOf_eq_one]⟩
      have hf_bij : Function.Bijective f := by
        refine ⟨fun b₁ b₂ h => ?_, fun ⟨x, hx⟩ => ?_⟩
        · cases b₁ <;> cases b₂ <;> try rfl
          · exfalso; dsimp only [f] at h; simp only [↓reduceIte, Bool.false_eq_true] at h
            have h1 : (g0 ^ (n / 2)) = 1 := Subtype.mk.inj h
            have hd : n ∣ n / 2 := by have := orderOf_dvd_of_pow_eq_one h1; rwa [hg0_ord] at this
            have := Nat.le_of_dvd (by omega) hd; omega
          · exfalso; dsimp only [f] at h; simp only [↓reduceIte, Bool.false_eq_true] at h
            have h1 : (g0 ^ (n / 2)) = 1 := (Subtype.mk.inj h).symm
            have hd : n ∣ n / 2 := by have := orderOf_dvd_of_pow_eq_one h1; rwa [hg0_ord] at this
            have := Nat.le_of_dvd (by omega) hd; omega
        · obtain ⟨m, hm⟩ := eN1.surjective x
          have hm2 : g0 ^ (2 * (Multiplicative.toAdd m).val) = 1 := by
            rw [mul_comm, pow_mul]; change (eN1 m) ^ 2 = 1; rw [hm]; exact hx
          have hdvd : n ∣ 2 * (Multiplicative.toAdd m).val := by
            have := orderOf_dvd_of_pow_eq_one hm2; rwa [hg0_ord] at this
          rcases hdvd with ⟨c, hc⟩
          have hdiv : 2 * (n / 2) = n := by
            dsimp only [n]; rw [show 2 ^ a = 2 * 2 ^ (a - 1) by rw [← pow_succ', show a - 1 + 1 = a by omega],
              Nat.mul_div_cancel_left _ (by decide)]
          have hval : (Multiplicative.toAdd m).val = (n / 2) * c :=
            Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
              (calc 2 * (Multiplicative.toAdd m).val = n * c := hc
                _ = 2 * (n / 2) * c := by rw [hdiv]
                _ = 2 * ((n / 2) * c) := by ring)
          have hlt := (Multiplicative.toAdd m).val_lt; rw [hval] at hlt
          have hc_lt : c < 2 := by by_contra hge; have := Nat.mul_le_mul_left (n / 2) (show 2 ≤ c by omega); omega
          interval_cases c
          · exact ⟨true, Subtype.ext (by simp [f, ← hm, eN1, hval])⟩
          · exact ⟨false, Subtype.ext (by simp [f, ← hm, eN1, hval])⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card]; decide
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup sqN.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange sqN).toEquiv, hker2, hN1_card] at h1
    have h2 : n = 2 ^ (a - 1) * 2 := by
      dsimp only [n]; rw [← pow_succ, show a - 1 + 1 = a by omega]
    rw [h2] at h1; exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h1.symm
  let eU_sq : SqN1 × SqN1 ≃* U :=
    MulEquiv.ofBijective
      ({ toFun := fun q => ⟨eA (q.1.1, q.2.1), by
          rcases q.1.2 with ⟨x, hx⟩; rcases q.2.2 with ⟨y, hy⟩
          exact Subgroup.subset_closure ⟨eA (x, y), by
            rw [← map_pow]; congr 1; apply Prod.ext
            · exact hx.symm
            · exact hy.symm⟩⟩
         map_one' := Subtype.ext (map_one eA)
         map_mul' := fun q₁ q₂ => Subtype.ext (by
           change eA (q₁.1.1 * q₂.1.1, q₁.2.1 * q₂.2.1) = eA (q₁.1.1, q₁.2.1) * eA (q₂.1.1, q₂.2.1)
           exact map_mul eA (q₁.1.1, q₁.2.1) (q₂.1.1, q₂.2.1)) } : SqN1 × SqN1 →* U)
      ⟨fun q₁ q₂ h => by
        have h1 := eA.injective (congr_arg Subtype.val h)
        exact Prod.ext (Subtype.ext (congr_arg Prod.fst h1)) (Subtype.ext (congr_arg Prod.snd h1)),
       fun ⟨u, hu⟩ => by
        have hmem : ∀ w ∈ U, (eA.symm w).1 ∈ SqN1 ∧ (eA.symm w).2 ∈ SqN1 := fun w hw => by
          induction hw using Subgroup.closure_induction with
          | mem _ h => rcases h with ⟨x, rfl⟩; rw [map_pow]; exact ⟨⟨(eA.symm x).1, rfl⟩, ⟨(eA.symm x).2, rfl⟩⟩
          | one => rw [map_one]; exact ⟨SqN1.one_mem, SqN1.one_mem⟩
          | mul a b _ _ iha ihb => rw [map_mul]; exact ⟨SqN1.mul_mem iha.1 ihb.1, SqN1.mul_mem iha.2 ihb.2⟩
          | inv a _ iha => rw [map_inv]; exact ⟨SqN1.inv_mem iha.1, SqN1.inv_mem iha.2⟩
        obtain ⟨h1, h2⟩ := hmem u hu
        exact ⟨(⟨(eA.symm u).1, h1⟩, ⟨(eA.symm u).2, h2⟩), Subtype.ext (eA.apply_symm_apply u)⟩⟩
  have hU_card : Nat.card U = 2 ^ (2 * a - 2) := by
    rw [← Nat.card_congr eU_sq.toEquiv, Nat.card_prod, hSqN1_card, ← pow_add]; congr 1; omega
  have hinner_odd : charInner (resChar U (resChar A χ)) μ₁.toFunC = (1 + 4 * ((p - 1 : ℕ) : ℂ) ^ 2) := by
    let _ : Fintype G := Fintype.ofFinite G
    let _ : Fintype M := Fintype.ofFinite M
    let _ : Fintype U := Fintype.ofFinite U
    let _ : Fintype SqN1 := Fintype.ofFinite SqN1
    -- Expand charInner (resChar U (resChar A (indChar M ψM))) μ₁ and swap sums!
    have hswap : charInner (resChar U (resChar A χ)) μ₁.toFunC =
        ((Nat.card U : ℂ) * (Nat.card M : ℂ))⁻¹ *
          ∑ g : G, ∑ u : U, if h : g⁻¹ * u.1.1 * g ∈ M then (ψM ⟨g⁻¹ * u.1.1 * g, h⟩ : ℂ) * (μ₁ u⁻¹ : ℂ) else 0 := by
      unfold charInner resChar χ indChar LinearChar.toFunC
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun u _ => ?_
      split_ifs with h <;> rw [mul_inv] <;> ring
    rw [hswap]
    -- Group g ∈ G by its 0-th column v = (fun i => g.1.1 i 0) ∈ UV!
    let UV := {v : Fin 3 → K // v 0 * (v 0) ^ p + v 1 * (v 1) ^ p + v 2 * (v 2) ^ p = 1}
    let col0 (g : G) : UV := ⟨fun i => g.1.1 i 0, by
      have hu := congr_fun (congr_fun g.2 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.one_apply, ↓reduceIte, hσ_hom] at hu; exact hu⟩
    -- Define the inner sum S(v) depending ONLY on v = col0 g!
    let S_vec (v : UV) : ℂ :=
      ∑ u : U, if h : (∃ c : N1, (eA.symm u.1).1.1 * v.1 0 = c.1 * v.1 0 ∧
            (eA.symm u.1).2.1 * v.1 1 = c.1 * v.1 1 ∧
            (((eA.symm u.1).1 * (eA.symm u.1).2)⁻¹.1 : K) * v.1 2 = c.1 * v.1 2)
        then (lam h.choose : ℂ) * (μ₁ u⁻¹ : ℂ) else 0
    have hinner_eq_S : ∀ g : G,
        (∑ u : U, if h : g⁻¹ * u.1.1 * g ∈ M then (ψM ⟨g⁻¹ * u.1.1 * g, h⟩ : ℂ) * (μ₁ u⁻¹ : ℂ) else 0) =
        S_vec (col0 g) := fun g => by
      refine Finset.sum_congr rfl fun u _ => ?_
      let x := (eA.symm u.1).1; let y := (eA.symm u.1).2
      have huM : u.1.1.1.1 = Matrix.diagonal ![(x.1 : K), (y.1 : K), (((x * y)⁻¹.1) : K)] := by
        have := congr_arg (fun a : A => a.1.1.1) (eA.apply_symm_apply u.1); exact this.symm
      have hconj_iff : (g⁻¹ * u.1.1 * g ∈ M) ↔
          ∃ c : N1, (x.1 : K) * g.1.1 0 0 = (c.1 : K) * g.1.1 0 0 ∧
            (y.1 : K) * g.1.1 1 0 = (c.1 : K) * g.1.1 1 0 ∧
            (((x * y)⁻¹.1) : K) * g.1.1 2 0 = (c.1 : K) * g.1.1 2 0 := by
        constructor
        · intro hm
          let c : N1 := m00_N1 ⟨g⁻¹ * u.1.1 * g, hm⟩
          refine ⟨c, ?_⟩
          have hmul : u.1.1.1.1 * g.1.1 = g.1.1 * (g⁻¹ * u.1.1 * g).1.1 := by
            have := congr_arg (fun z : G => z.1.1) (show u.1.1 * g = g * (g⁻¹ * u.1.1 * g) by group)
            exact this
          have hcol : ∀ i : Fin 3, (u.1.1.1.1 * g.1.1) i 0 = (c.1 : K) * g.1.1 i 0 := fun i => by
            rw [congr_fun (congr_fun hmul i) 0]
            simp only [Matrix.mul_apply, Fin.sum_univ_three, hm.1, hm.2, mul_zero, add_zero]
            change g.1.1 i 0 * (c.1 : K) = (c.1 : K) * g.1.1 i 0; exact mul_comm _ _
          have h0 := hcol 0; have h1 := hcol 1; have h2 := hcol 2
          rw [huM] at h0 h1 h2
          simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
            zero_mul, add_zero, zero_add] at h0 h1 h2
          exact ⟨h0, h1, h2⟩
        · rintro ⟨c, hc0, hc1, hc2⟩
          have hmul : u.1.1.1.1 * g.1.1 = g.1.1 * (g⁻¹ * u.1.1 * g).1.1 := by
            exact congr_arg (fun z : G => z.1.1) (show u.1.1 * g = g * (g⁻¹ * u.1.1 * g) by group)
          have heig : ∀ i : Fin 3, (u.1.1.1.1 * g.1.1) i 0 = g.1.1 i 0 * (c.1 : K) := fun i => by
            rw [huM]; rcases fin3_cases_u i with rfl | rfl | rfl
            · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
                ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
                zero_mul, add_zero, zero_add]; rw [mul_comm (g.1.1 0 0)]; exact hc0
            · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
                ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
                zero_mul, add_zero, zero_add]; rw [mul_comm (g.1.1 1 0)]; exact hc1
            · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
                ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
                zero_mul, add_zero, zero_add]; rw [mul_comm (g.1.1 2 0)]; exact hc2
          have hinv_g : g⁻¹.1.1 * g.1.1 = 1 := congr_arg (fun z : G => z.1.1) (inv_mul_cancel g)
          have hcol_res : ∀ j : Fin 3, (g⁻¹ * u.1.1 * g).1.1 j 0 = (if j = 0 then (c.1 : K) else 0) := fun j => by
            have h1 : (g⁻¹ * u.1.1 * g).1.1 = g⁻¹.1.1 * (u.1.1.1.1 * g.1.1) := by
              have := congr_arg (fun z : G => z.1.1) (show g⁻¹ * u.1.1 * g = g⁻¹ * (u.1.1 * g) by group); exact this
            rw [h1, Matrix.mul_apply]
            simp_rw [heig, ← mul_assoc, ← Finset.sum_mul]
            have h2 := congr_fun (congr_fun hinv_g j) 0
            rw [Matrix.mul_apply] at h2; rw [h2, Matrix.one_apply]
            split_ifs <;> simp
          exact ⟨by simpa using hcol_res 1, by simpa using hcol_res 2⟩
      by_cases hm : g⁻¹ * u.1.1 * g ∈ M
      · have hEx := hconj_iff.mp hm
        rw [dif_pos hm, dif_pos hEx]
        congr 1; congr 1
        -- Uniqueness of c: since col0 g ≠ 0, c = m00_N1 ⟨g⁻¹ * u * g, hm⟩!
        have hce := hEx.choose_spec
        have hcm : (x.1 : K) * g.1.1 0 0 = ((m00_N1 ⟨g⁻¹ * u.1.1 * g, hm⟩).1 : K) * g.1.1 0 0 ∧
            (y.1 : K) * g.1.1 1 0 = ((m00_N1 ⟨g⁻¹ * u.1.1 * g, hm⟩).1 : K) * g.1.1 1 0 ∧
            (((x * y)⁻¹.1) : K) * g.1.1 2 0 = ((m00_N1 ⟨g⁻¹ * u.1.1 * g, hm⟩).1 : K) * g.1.1 2 0 := by
          have hmul : u.1.1.1.1 * g.1.1 = g.1.1 * (g⁻¹ * u.1.1 * g).1.1 :=
            congr_arg (fun z : G => z.1.1) (show u.1.1 * g = g * (g⁻¹ * u.1.1 * g) by group)
          have hcol : ∀ i : Fin 3, (u.1.1.1.1 * g.1.1) i 0 = ((m00_N1 ⟨g⁻¹ * u.1.1 * g, hm⟩).1 : K) * g.1.1 i 0 := fun i => by
            rw [congr_fun (congr_fun hmul i) 0]
            simp only [Matrix.mul_apply, Fin.sum_univ_three, hm.1, hm.2, mul_zero, add_zero]
            change g.1.1 i 0 * ((m00_N1 ⟨g⁻¹ * u.1.1 * g, hm⟩).1 : K) = _; exact mul_comm _ _
          have h0 := hcol 0; have h1 := hcol 1; have h2 := hcol 2; rw [huM] at h0 h1 h2
          simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            ↓reduceIte, zero_ne_one, one_ne_zero, fin3_ne02, fin3_ne20, fin3_ne12, fin3_ne21,
            zero_mul, add_zero, zero_add] at h0 h1 h2
          exact ⟨h0, h1, h2⟩
        have hnz : g.1.1 0 0 ≠ 0 ∨ g.1.1 1 0 ≠ 0 ∨ g.1.1 2 0 ≠ 0 := by
          by_contra hall; push Not at hall
          have hv := (col0 g).2; change g.1.1 0 0 * _ + g.1.1 1 0 * _ + g.1.1 2 0 * _ = 1 at hv
          rw [hall.1, hall.2.1, hall.2.2] at hv; simp at hv
        have heqc : m00_N1 ⟨g⁻¹ * u.1.1 * g, hm⟩ = hEx.choose := by
          apply Subtype.ext; apply Units.ext
          rcases hnz with h0 | h1 | h2
          · exact mul_right_cancel₀ h0 (hcm.1.symm.trans hce.1)
          · exact mul_right_cancel₀ h1 (hcm.2.1.symm.trans hce.2.1)
          · exact mul_right_cancel₀ h2 (hcm.2.2.symm.trans hce.2.2)
        change lam (m00_N1 ⟨g⁻¹ * u.1.1 * g, hm⟩) = lam hEx.choose; rw [heqc]
      · rw [dif_neg hm, dif_neg (mt hconj_iff.mpr hm)]
    simp_rw [hinner_eq_S]
    -- Every fiber of col0 : G → UV has size |M0| = |M| / n!
    let M0 : Subgroup G :=
      { carrier := {g : G | g.1.1 0 0 = 1 ∧ g.1.1 1 0 = 0 ∧ g.1.1 2 0 = 0}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy => by
          refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
        inv_mem' := fun {x} hx => by
          have hm : x⁻¹ ∈ M := M.inv_mem ⟨hx.2.1, hx.2.2⟩
          have hmul : x⁻¹.1.1 * x.1.1 = 1 := congr_arg (fun z : G => z.1.1) (inv_mul_cancel x)
          have h00 := congr_fun (congr_fun hmul 0) 0
          simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, ↓reduceIte,
            hx.1, hx.2.1, hx.2.2, mul_one, mul_zero, add_zero] at h00
          exact ⟨h00, hm.1, hm.2⟩ }
    have hM_card_eq : Nat.card M = n * Nat.card M0 := by
      let f : M →* N1 :=
        { toFun := m00_N1
          map_one' := Subtype.ext (Units.ext rfl)
          map_mul' := fun m₁ m₂ => Subtype.ext (Units.ext (by
            change (m₁.1.1.1 * m₂.1.1.1) 0 0 = m₁.1.1.1 0 0 * m₂.1.1.1 0 0
            simp only [Matrix.mul_apply, Fin.sum_univ_three, m₂.2.1, m₂.2.2, mul_zero, add_zero])) }
      have hf_surj : Function.Surjective f := fun c =>
        ⟨⟨mkDiag c 1, by simp [M, mkDiag]⟩, Subtype.ext (Units.ext (by simp [f, m00_N1, mkDiag]))⟩
      have hf_ker : Nat.card f.ker = Nat.card M0 := by
        let e : f.ker ≃ M0 :=
          { toFun := fun x => ⟨x.1.1, congr_arg (fun c : N1 => (c.1 : K)) x.2, x.1.2.1, x.1.2.2⟩
            invFun := fun y => ⟨⟨y.1, y.2.2.1, y.2.2.2⟩, Subtype.ext (Units.ext y.2.1)⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact Nat.card_congr e
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv, hN1_card, hf_ker] at h1
      exact h1
    have hfiber_card : ∀ v : UV, (Finset.univ.filter fun g : G => col0 g = v).card = Nat.card M0 := fun v => by
      obtain ⟨g0v, hg0v⟩ := su3_exists_col0 p hp2 v.1 v.2
      have hbij : (Finset.univ.filter fun g : G => col0 g = v).card = Fintype.card M0 := by
        refine Finset.card_bij (fun g hg => ⟨g0v⁻¹ * g, ?_⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · have hgv : ∀ i : Fin 3, g.1.1 i 0 = g0v.1.1 i 0 := fun i =>
            (congr_fun (congr_arg Subtype.val (Finset.mem_filter.mp hg).2) i).trans (hg0v i).symm
          have hinv : g0v⁻¹.1.1 * g0v.1.1 = 1 := congr_arg (fun z : G => z.1.1) (inv_mul_cancel g0v)
          have hcol : ∀ j : Fin 3, (g0v⁻¹ * g).1.1 j 0 = (if j = 0 then (1 : K) else 0) := fun j => by
            change (g0v⁻¹.1.1 * g.1.1) j 0 = _; rw [Matrix.mul_apply]; simp_rw [hgv]
            have h2 := congr_fun (congr_fun hinv j) 0; rw [Matrix.mul_apply] at h2; rw [h2, Matrix.one_apply]
          exact ⟨by simpa using hcol 0, by simpa using hcol 1, by simpa using hcol 2⟩
        · intro g₁ _ g₂ _ h; exact mul_left_cancel (congr_arg Subtype.val h)
        · rintro ⟨m, hm⟩ _
          refine ⟨g0v * m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (funext fun i => ?_)⟩, Subtype.ext (by group)⟩
          change (g0v.1.1 * m.1.1) i 0 = v.1 i
          simp only [Matrix.mul_apply, Fin.sum_univ_three, hm.1, hm.2.1, hm.2.2, mul_one, mul_zero, add_zero]
          exact hg0v i
      rw [hbij, ← Nat.card_eq_fintype_card]
    have hsum_G : ∑ g : G, S_vec (col0 g) = (Nat.card M0 : ℂ) * ∑ v : UV, S_vec v := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := col0) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have hfib_sum : ∀ v : UV, ∑ g ∈ Finset.univ.filter (fun g : G => col0 g = v), S_vec (col0 g) =
          (Nat.card M0 : ℂ) * S_vec v := fun v => by
        rw [Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
          Finset.sum_const, hfiber_card v, nsmul_eq_mul]
      simp_rw [hfib_sum, ← Finset.mul_sum]
    rw [hsum_G, hM_card_eq]
    have hM0_ne0 : (Nat.card M0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hcancel : ((Nat.card U : ℂ) * ((n * Nat.card M0 : ℕ) : ℂ))⁻¹ * ((Nat.card M0 : ℂ) * ∑ v : UV, S_vec v) =
        ((Nat.card U : ℂ) * (n : ℂ))⁻¹ * ∑ v : UV, S_vec v := by
      push_cast; field_simp [hM0_ne0]
    rw [hcancel]
    -- Evaluate S_vec v for EVERY v ∈ UV (exact same 7 support cases as PSL3Fermat)!
    have hsum_Sq_zero : ∀ k : ℕ, k = 1 ∨ k = 3 → ∑ x : SqN1, ((lam x.1 : ℂ) ^ k) = 0 := fun k hk => by
      let x₀ : SqN1 := ⟨g0 ^ 2, ⟨g0, rfl⟩⟩
      have hx0_ne1 : (lam x₀.1 : ℂ) ^ k ≠ 1 := fun h1 => by
        have h1u : lam (g0 ^ 2) ^ k = 1 := Units.ext (by simpa [x₀, Units.val_pow_eq_pow_val] using h1)
        have hgk : g0 ^ (2 * k) = 1 := hlam_inj (by rw [pow_mul, map_pow, map_one]; exact h1u)
        have hdvd : n ∣ 2 * k := hg0_ord ▸ orderOf_dvd_of_pow_eq_one hgk
        rcases hk with rfl | rfl
        · have := Nat.le_of_dvd (by decide) hdvd; omega
        · have hcop : Nat.Coprime n 3 := by dsimp only [n]; exact (by decide : Nat.Coprime 2 3).pow_left a
          have hdvd2 : n ∣ 2 := hcop.dvd_of_dvd_mul_right hdvd
          have := Nat.le_of_dvd (by decide) hdvd2; omega
      have hshift : (lam x₀.1 : ℂ) ^ k * ∑ x : SqN1, ((lam x.1 : ℂ) ^ k) = ∑ x : SqN1, ((lam x.1 : ℂ) ^ k) := by
        rw [Finset.mul_sum]
        have hrew : ∀ x : SqN1, (lam x₀.1 : ℂ) ^ k * (lam x.1 : ℂ) ^ k = (lam (x₀ * x).1 : ℂ) ^ k := fun x => by
          rw [← mul_pow, Subgroup.coe_mul, map_mul, Units.val_mul]
        simp_rw [hrew]; exact Fintype.sum_equiv (Equiv.mulLeft x₀) _ _ (fun _ => rfl)
      have hmul0 : ((lam x₀.1 : ℂ) ^ k - 1) * ∑ x : SqN1, ((lam x.1 : ℂ) ^ k) = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hx0_ne1)
    have hsum_Sq_inv_zero : ∑ x : SqN1, (lam x.1⁻¹ : ℂ) = 0 := by
      have hrew : ∀ x : SqN1, (lam x.1⁻¹ : ℂ) = (lam (x⁻¹ : SqN1).1 : ℂ) ^ 1 := fun x => by simp
      simp_rw [hrew]
      exact (Fintype.sum_equiv (Equiv.inv SqN1) _ _ (fun _ => rfl)).trans (hsum_Sq_zero 1 (Or.inl rfl))
    have hS_rew : ∀ v : UV, S_vec v =
        ∑ x : SqN1, ∑ y : SqN1,
          if h : (∃ c : N1, (x.1.1 : K) * v.1 0 = (c.1 : K) * v.1 0 ∧
              (y.1.1 : K) * v.1 1 = (c.1 : K) * v.1 1 ∧
              (((x.1 * y.1)⁻¹.1) : K) * v.1 2 = (c.1 : K) * v.1 2)
          then (lam h.choose : ℂ) * (lam x.1⁻¹ : ℂ) else 0 := fun v => by
      dsimp only [S_vec]
      let fSq : SqN1 × SqN1 → ℂ := fun q =>
        if h : (∃ c : N1, (q.1.1.1 : K) * v.1 0 = (c.1 : K) * v.1 0 ∧
            (q.2.1.1 : K) * v.1 1 = (c.1 : K) * v.1 1 ∧
            (((q.1.1 * q.2.1)⁻¹.1) : K) * v.1 2 = (c.1 : K) * v.1 2)
        then (lam h.choose : ℂ) * (lam q.1.1⁻¹ : ℂ) else 0
      have hterm : ∀ q : SqN1 × SqN1,
          (if h : (∃ c : N1, ((eA.symm (eU_sq q).1).1.1 : K) * v.1 0 = (c.1 : K) * v.1 0 ∧
              ((eA.symm (eU_sq q).1).2.1 : K) * v.1 1 = (c.1 : K) * v.1 1 ∧
              ((((eA.symm (eU_sq q).1).1 * (eA.symm (eU_sq q).1).2)⁻¹.1) : K) * v.1 2 = (c.1 : K) * v.1 2)
           then (lam h.choose : ℂ) * (μ₁ (eU_sq q)⁻¹ : ℂ) else 0) = fSq q := fun q => by
        dsimp only [fSq]
        have heqA : eA.symm (eU_sq q).1 = (q.1.1, q.2.1) := by
          change eA.symm (eA (q.1.1, q.2.1)) = (q.1.1, q.2.1); exact eA.symm_apply_apply _
        have hμq : μ₁ (eU_sq q)⁻¹ = lam q.1.1⁻¹ := by
          change lam (eA.symm (eU_sq q).1⁻¹).1 = lam q.1.1⁻¹
          rw [map_inv, heqA]; rfl
        have h1 : (eA.symm (eU_sq q).1).1 = q.1.1 := congr_arg Prod.fst heqA
        have h2 : (eA.symm (eU_sq q).1).2 = q.2.1 := congr_arg Prod.snd heqA
        rw [hμq]
        generalize (eA.symm (eU_sq q).1).1 = x' at h1 ⊢
        generalize (eA.symm (eU_sq q).1).2 = y' at h2 ⊢
        subst h1; subst h2; rfl
      rw [← Fintype.sum_equiv eU_sq.toEquiv fSq _ (fun q => (hterm q).symm)]
      exact Fintype.sum_prod_type fSq
    have hS_eval : ∀ v : UV, S_vec v =
        if v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 = 0 then (Nat.card U : ℂ)
        else if v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 = 0 then (2 ^ (a - 1) : ℂ)
        else if v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 ≠ 0 then (2 ^ (a - 1) : ℂ)
        else if v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 ≠ 0 then 1
        else 0 := fun v => by
      rw [hS_rew v]
      by_cases hv0 : v.1 0 = 0 <;> by_cases hv1 : v.1 1 = 0 <;> by_cases hv2 : v.1 2 = 0
      · exfalso; have hv := v.2; rw [hv0, hv1, hv2] at hv; simp at hv
      · -- {2}: c = (xy)⁻¹, sum over y gives ∑ y, lam(y⁻¹) = 0!
        conv_rhs => simp [hv0, hv1, hv2]
        simp only [hv0, hv1]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hstep : ∀ y : SqN1,
            (if h : ∃ c : N1, (x.1.1 : K) * 0 = (c.1 : K) * 0 ∧ (y.1.1 : K) * 0 = (c.1 : K) * 0 ∧
                (((x.1 * y.1)⁻¹.1) : K) * v.1 2 = (c.1 : K) * v.1 2
             then (lam h.choose : ℂ) * (lam x.1⁻¹ : ℂ) else 0) =
            ((lam x.1⁻¹ : ℂ) * (lam x.1⁻¹ : ℂ)) * (lam y.1⁻¹ : ℂ) := fun y => by
          have hex : ∃ c : N1, (x.1.1 : K) * 0 = (c.1 : K) * 0 ∧ (y.1.1 : K) * 0 = (c.1 : K) * 0 ∧
              (((x.1 * y.1)⁻¹.1) : K) * v.1 2 = (c.1 : K) * v.1 2 := ⟨(x.1 * y.1)⁻¹, by simp⟩
          rw [dif_pos hex]
          have hceq : hex.choose = (x.1 * y.1)⁻¹ := Subtype.ext (Units.ext (mul_right_cancel₀ hv2 hex.choose_spec.2.2.symm))
          rw [hceq, mul_inv_rev, map_mul, Units.val_mul]; ring
        simp_rw [hstep, ← Finset.mul_sum, hsum_Sq_inv_zero, mul_zero]
      · -- {1}: c = y, sum over y gives ∑ y, lam(y) = 0!
        conv_rhs => simp [hv0, hv1, hv2]
        simp only [hv0, hv2]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hstep : ∀ y : SqN1,
            (if h : ∃ c : N1, (x.1.1 : K) * 0 = (c.1 : K) * 0 ∧ (y.1.1 : K) * v.1 1 = (c.1 : K) * v.1 1 ∧
                (((x.1 * y.1)⁻¹.1) : K) * 0 = (c.1 : K) * 0
             then (lam h.choose : ℂ) * (lam x.1⁻¹ : ℂ) else 0) =
            (lam x.1⁻¹ : ℂ) * ((lam y.1 : ℂ) ^ 1) := fun y => by
          have hex : ∃ c : N1, (x.1.1 : K) * 0 = (c.1 : K) * 0 ∧ (y.1.1 : K) * v.1 1 = (c.1 : K) * v.1 1 ∧
              (((x.1 * y.1)⁻¹.1) : K) * 0 = (c.1 : K) * 0 := ⟨y.1, by simp⟩
          rw [dif_pos hex]
          have hceq : hex.choose = y.1 := Subtype.ext (Units.ext (mul_right_cancel₀ hv1 hex.choose_spec.2.1.symm))
          rw [hceq, pow_one, mul_comm]
        simp_rw [hstep, ← Finset.mul_sum, hsum_Sq_zero 1 (Or.inl rfl), mul_zero]
      · -- {1, 2}: requires x = y⁻², c = y, sum over y gives ∑ y, lam(y)^3 = 0!
        conv_rhs => simp [hv0, hv1, hv2]
        simp only [hv0]
        rw [Finset.sum_comm]
        have hinner : ∀ y : SqN1,
            ∑ x : SqN1, (if h : ∃ c : N1, (x.1.1 : K) * 0 = (c.1 : K) * 0 ∧
                (y.1.1 : K) * v.1 1 = (c.1 : K) * v.1 1 ∧
                (((x.1 * y.1)⁻¹.1) : K) * v.1 2 = (c.1 : K) * v.1 2
              then (lam h.choose : ℂ) * (lam x.1⁻¹ : ℂ) else 0) = (lam y.1 : ℂ) ^ 3 := fun y => by
          rw [Finset.sum_eq_single (y⁻¹ ^ 2)]
          · have hex : ∃ c : N1, (((y⁻¹ ^ 2 : SqN1).1.1) : K) * 0 = (c.1 : K) * 0 ∧
                (y.1.1 : K) * v.1 1 = (c.1 : K) * v.1 1 ∧
                ((((y⁻¹ ^ 2 : SqN1).1 * y.1)⁻¹.1) : K) * v.1 2 = (c.1 : K) * v.1 2 := by
              refine ⟨y.1, by simp, rfl, ?_⟩
              have : ((y⁻¹ ^ 2 : SqN1).1 * y.1)⁻¹ = y.1 := by
                change ((y.1⁻¹ ^ 2) * y.1)⁻¹ = y.1; group
              rw [this]
            rw [dif_pos hex]
            have hceq : hex.choose = y.1 := Subtype.ext (Units.ext (mul_right_cancel₀ hv1 hex.choose_spec.2.1.symm))
            rw [hceq]
            have hxinv : (y⁻¹ ^ 2 : SqN1).1⁻¹ = y.1 ^ 2 := by change (y.1⁻¹ ^ 2)⁻¹ = y.1 ^ 2; group
            rw [hxinv, map_pow, Units.val_pow_eq_pow_val]; ring
          · intro x _ hne
            have hnot : ¬ ∃ c : N1, (x.1.1 : K) * 0 = (c.1 : K) * 0 ∧
                (y.1.1 : K) * v.1 1 = (c.1 : K) * v.1 1 ∧
                (((x.1 * y.1)⁻¹.1) : K) * v.1 2 = (c.1 : K) * v.1 2 := by
              rintro ⟨c, _, hc1, hc2⟩
              have hcy : c = y.1 := Subtype.ext (Units.ext (mul_right_cancel₀ hv1 hc1.symm))
              have hxy : (x.1 * y.1)⁻¹ = y.1 := Subtype.ext (Units.ext ((mul_right_cancel₀ hv2 hc2).trans (congr_arg (fun z : N1 => (z.1 : K)) hcy)))
              apply hne; apply Subtype.ext; change x.1 = y.1⁻¹ ^ 2
              calc x.1 = ((x.1 * y.1)⁻¹)⁻¹ * y.1⁻¹ := by group
                _ = y.1⁻¹ ^ 2 := by rw [hxy, sq]
            rw [dif_neg hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner]; exact hsum_Sq_zero 3 (Or.inr rfl)
      · -- {0}: c = x, summand = lam(x) * lam(x⁻¹) = 1 -> sum = |U|!
        conv_rhs => simp [hv0, hv1, hv2]
        simp only [hv1, hv2]
        have hstep : ∀ x y : SqN1,
            (if h : ∃ c : N1, (x.1.1 : K) * v.1 0 = (c.1 : K) * v.1 0 ∧
                (y.1.1 : K) * 0 = (c.1 : K) * 0 ∧ (((x.1 * y.1)⁻¹.1) : K) * 0 = (c.1 : K) * 0
             then (lam h.choose : ℂ) * (lam x.1⁻¹ : ℂ) else 0) = 1 := fun x y => by
          have hex : ∃ c : N1, (x.1.1 : K) * v.1 0 = (c.1 : K) * v.1 0 ∧
              (y.1.1 : K) * 0 = (c.1 : K) * 0 ∧ (((x.1 * y.1)⁻¹.1) : K) * 0 = (c.1 : K) * 0 := ⟨x.1, by simp⟩
          rw [dif_pos hex]
          have hceq : hex.choose = x.1 := Subtype.ext (Units.ext (mul_right_cancel₀ hv0 hex.choose_spec.1.symm))
          rw [hceq, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
        simp_rw [hstep, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.cast_mul]
        congr 1; simp_rw [← Nat.card_eq_fintype_card, hSqN1_card]; rw [hU_card, ← pow_add]; congr 1; omega
      · -- {0, 2}: requires y = x⁻², c = x, summand = 1 -> sum = |SqN1| = 2^(a-1)!
        conv_rhs => simp [hv0, hv1, hv2]
        simp only [hv1]
        have hinner : ∀ x : SqN1,
            ∑ y : SqN1, (if h : ∃ c : N1, (x.1.1 : K) * v.1 0 = (c.1 : K) * v.1 0 ∧
                (y.1.1 : K) * 0 = (c.1 : K) * 0 ∧
                (((x.1 * y.1)⁻¹.1) : K) * v.1 2 = (c.1 : K) * v.1 2
              then (lam h.choose : ℂ) * (lam x.1⁻¹ : ℂ) else 0) = 1 := fun x => by
          rw [Finset.sum_eq_single (x⁻¹ ^ 2)]
          · have hex : ∃ c : N1, (x.1.1 : K) * v.1 0 = (c.1 : K) * v.1 0 ∧
                (((x⁻¹ ^ 2 : SqN1).1.1) : K) * 0 = (c.1 : K) * 0 ∧
                (((x.1 * (x⁻¹ ^ 2 : SqN1).1)⁻¹.1) : K) * v.1 2 = (c.1 : K) * v.1 2 := by
              refine ⟨x.1, rfl, by simp, ?_⟩
              have : (x.1 * (x⁻¹ ^ 2 : SqN1).1)⁻¹ = x.1 := by change (x.1 * x.1⁻¹ ^ 2)⁻¹ = x.1; group
              rw [this]
            rw [dif_pos hex]
            have hceq : hex.choose = x.1 := Subtype.ext (Units.ext (mul_right_cancel₀ hv0 hex.choose_spec.1.symm))
            rw [hceq, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
          · intro y _ hne
            have hnot : ¬ ∃ c : N1, (x.1.1 : K) * v.1 0 = (c.1 : K) * v.1 0 ∧
                (y.1.1 : K) * 0 = (c.1 : K) * 0 ∧
                (((x.1 * y.1)⁻¹.1) : K) * v.1 2 = (c.1 : K) * v.1 2 := by
              rintro ⟨c, hc0, _, hc2⟩
              have hcx : c = x.1 := Subtype.ext (Units.ext (mul_right_cancel₀ hv0 hc0.symm))
              have hxy : (x.1 * y.1)⁻¹ = x.1 := Subtype.ext (Units.ext ((mul_right_cancel₀ hv2 hc2).trans (congr_arg (fun z : N1 => (z.1 : K)) hcx)))
              apply hne; apply Subtype.ext; change y.1 = x.1⁻¹ ^ 2
              calc y.1 = x.1⁻¹ * ((x.1 * y.1)⁻¹)⁻¹ := by group
                _ = x.1⁻¹ ^ 2 := by rw [hxy, sq]
            rw [dif_neg hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, hSqN1_card]
        push_cast; rfl
      · -- {0, 1}: requires y = x, c = x, summand = 1 -> sum = |SqN1| = 2^(a-1)!
        conv_rhs => simp [hv0, hv1, hv2]
        simp only [hv2]
        have hinner : ∀ x : SqN1,
            ∑ y : SqN1, (if h : ∃ c : N1, (x.1.1 : K) * v.1 0 = (c.1 : K) * v.1 0 ∧
                (y.1.1 : K) * v.1 1 = (c.1 : K) * v.1 1 ∧
                (((x.1 * y.1)⁻¹.1) : K) * 0 = (c.1 : K) * 0
              then (lam h.choose : ℂ) * (lam x.1⁻¹ : ℂ) else 0) = 1 := fun x => by
          rw [Finset.sum_eq_single x]
          · have hex : ∃ c : N1, (x.1.1 : K) * v.1 0 = (c.1 : K) * v.1 0 ∧
                (x.1.1 : K) * v.1 1 = (c.1 : K) * v.1 1 ∧
                (((x.1 * x.1)⁻¹.1) : K) * 0 = (c.1 : K) * 0 := ⟨x.1, rfl, rfl, by simp⟩
            rw [dif_pos hex]
            have hceq : hex.choose = x.1 := Subtype.ext (Units.ext (mul_right_cancel₀ hv0 hex.choose_spec.1.symm))
            rw [hceq, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
          · intro y _ hne
            have hnot : ¬ ∃ c : N1, (x.1.1 : K) * v.1 0 = (c.1 : K) * v.1 0 ∧
                (y.1.1 : K) * v.1 1 = (c.1 : K) * v.1 1 ∧
                (((x.1 * y.1)⁻¹.1) : K) * 0 = (c.1 : K) * 0 := by
              rintro ⟨c, hc0, hc1, _⟩
              have hcx : c = x.1 := Subtype.ext (Units.ext (mul_right_cancel₀ hv0 hc0.symm))
              have hcy : c = y.1 := Subtype.ext (Units.ext (mul_right_cancel₀ hv1 hc1.symm))
              exact hne (Subtype.ext (hcy.symm.trans hcx))
            rw [dif_neg hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, hSqN1_card]
        push_cast; rfl
      · -- {0, 1, 2}: requires x = y = (xy)⁻¹ <=> x^3 = 1 <=> x = 1 (gcd(3, 2^a) = 1) -> sum = 1!
        conv_rhs => simp [hv0, hv1, hv2]
        rw [Finset.sum_eq_single 1]
        · rw [Finset.sum_eq_single 1]
          · have hex : ∃ c : N1, (((1 : SqN1).1.1) : K) * v.1 0 = (c.1 : K) * v.1 0 ∧
                (((1 : SqN1).1.1) : K) * v.1 1 = (c.1 : K) * v.1 1 ∧
                ((((1 : SqN1).1 * (1 : SqN1).1)⁻¹.1) : K) * v.1 2 = (c.1 : K) * v.1 2 := ⟨1, by simp⟩
            rw [dif_pos hex]
            have hceq : hex.choose = 1 := Subtype.ext (Units.ext (mul_right_cancel₀ hv0 hex.choose_spec.1.symm))
            rw [hceq, map_one]; simp
          · intro y _ hne
            have hnot : ¬ ∃ c : N1, (((1 : SqN1).1.1) : K) * v.1 0 = (c.1 : K) * v.1 0 ∧
                (y.1.1 : K) * v.1 1 = (c.1 : K) * v.1 1 ∧
                ((((1 : SqN1).1 * y.1)⁻¹.1) : K) * v.1 2 = (c.1 : K) * v.1 2 := by
              rintro ⟨c, hc0, hc1, _⟩
              have hc1' : c = 1 := Subtype.ext (Units.ext (mul_right_cancel₀ hv0 hc0.symm))
              have hy1 : y.1 = 1 := Subtype.ext (Units.ext ((mul_right_cancel₀ hv1 hc1).trans (congr_arg (fun z : N1 => (z.1 : K)) hc1')))
              exact hne (Subtype.ext hy1)
            rw [dif_neg hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hne
          refine Finset.sum_eq_zero fun y _ => ?_
          have hnot : ¬ ∃ c : N1, (x.1.1 : K) * v.1 0 = (c.1 : K) * v.1 0 ∧
              (y.1.1 : K) * v.1 1 = (c.1 : K) * v.1 1 ∧
              (((x.1 * y.1)⁻¹.1) : K) * v.1 2 = (c.1 : K) * v.1 2 := by
            rintro ⟨c, hc0, hc1, hc2⟩
            have hcx : c = x.1 := Subtype.ext (Units.ext (mul_right_cancel₀ hv0 hc0.symm))
            have hcy : y.1 = x.1 := Subtype.ext (Units.ext ((mul_right_cancel₀ hv1 hc1).trans (congr_arg (fun z : N1 => (z.1 : K)) hcx)))
            have hx3 : x.1 ^ 3 = 1 := by
              have h2 : (x.1 * y.1)⁻¹ = x.1 := Subtype.ext (Units.ext ((mul_right_cancel₀ hv2 hc2).trans (congr_arg (fun z : N1 => (z.1 : K)) hcx)))
              rw [hcy] at h2
              calc x.1 ^ 3 = (x.1 * x.1) * x.1 := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, sq, pow_one]
                _ = (x.1 * x.1) * (x.1 * x.1)⁻¹ := by rw [h2]
                _ = 1 := mul_inv_cancel _
            have hdvd3 : orderOf x.1 ∣ 3 := orderOf_dvd_of_pow_eq_one hx3
            have hdvd2a : orderOf x.1 ∣ 2 ^ a := by
              let _ : Fintype N1 := Fintype.ofFinite N1
              rw [show 2 ^ a = Fintype.card N1 by rw [← Nat.card_eq_fintype_card, hN1_card]]
              exact orderOf_dvd_card
            have hcop : Nat.Coprime 3 (2 ^ a) := (by decide : Nat.Coprime 3 2).pow_right a
            exact hne (Subtype.ext (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hdvd3 hdvd2a))))
          rw [dif_neg hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
    -- Combine hS_eval with su3_unit_vec_counts to obtain 1 + 4 * (p - 1)^2!
    simp_rw [hS_eval]
    let P1 : Finset UV := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 = 0
    let P2 : Finset UV := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 = 0
    let P3 : Finset UV := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 ≠ 0
    let P4 : Finset UV := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 ≠ 0
    obtain ⟨hP1, hP2, hP3, hP4⟩ := su3_unit_vec_counts p hp3
    have hsum_val : ∑ v : UV,
        (if v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 = 0 then (Nat.card U : ℂ)
         else if v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 = 0 then (2 ^ (a - 1) : ℂ)
         else if v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 ≠ 0 then (2 ^ (a - 1) : ℂ)
         else if v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 ≠ 0 then 1
         else 0) =
        (P1.card : ℂ) * (Nat.card U : ℂ) + (P2.card : ℂ) * (2 ^ (a - 1) : ℂ) +
        (P3.card : ℂ) * (2 ^ (a - 1) : ℂ) + (P4.card : ℂ) * 1 := by
      have hdecomp : ∀ v : UV,
          (if v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 = 0 then (Nat.card U : ℂ)
           else if v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 = 0 then (2 ^ (a - 1) : ℂ)
           else if v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 ≠ 0 then (2 ^ (a - 1) : ℂ)
           else if v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 ≠ 0 then 1
           else 0) =
          (if v ∈ P1 then (Nat.card U : ℂ) else 0) +
          (if v ∈ P2 then (2 ^ (a - 1) : ℂ) else 0) +
          (if v ∈ P3 then (2 ^ (a - 1) : ℂ) else 0) +
          (if v ∈ P4 then (1 : ℂ) else 0) := fun v => by
        simp only [P1, P2, P3, P4, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h0 : v.1 0 = 0 <;> by_cases h1 : v.1 1 = 0 <;> by_cases h2 : v.1 2 = 0 <;> simp [h0, h1, h2]
      simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_val, hP1, hP2, hP3, hP4, hU_card]
    have hpow_rel1 : ((p + 1 : ℕ) : ℂ) = 2 * (2 : ℂ) ^ (a - 1) := by
      rw [hp, show 2 ^ a = 2 * 2 ^ (a - 1) by rw [← pow_succ', show a - 1 + 1 = a by omega]]; push_cast; ring
    have hpow_rel2 : ((2 ^ (2 * a - 2) : ℕ) : ℂ) = ((2 : ℂ) ^ (a - 1)) ^ 2 := by
      rw [← pow_mul]; push_cast; congr 1; omega
    have hne_U : ((2 ^ (2 * a - 2) : ℕ) : ℂ) * (n : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))) (Nat.cast_ne_zero.mpr hn_pos.ne')
    have hp_m1 : ((p - 1 : ℕ) : ℂ) = ((p - 2 : ℕ) : ℂ) + 1 := by
      rw [show p - 1 = (p - 2) + 1 by omega]; push_cast; ring
    have hn_eq : (n : ℂ) = 2 * (2 : ℂ) ^ (a - 1) := by dsimp only [n]; rw [← hp]; exact hpow_rel1
    rw [inv_mul_eq_iff_eq_mul₀ hne_U, hpow_rel2, hn_eq]
    push_cast
    rw [show (p : ℂ) + 1 = 2 * (2 : ℂ) ^ (a - 1) by exact_mod_cast hpow_rel1, hp_m1]
    ring
  -- Contradiction: 1 + 4 * (p - 1)^2 = 2 * m in ℂ implies an odd integer equals an even integer!
  obtain ⟨m, hm⟩ := hinner_even
  rw [hinner_odd] at hm
  have hm_int : (1 + 4 * ((p - 1 : ℕ) : ℤ) ^ 2 : ℤ) = 2 * m := by exact_mod_cast hm
  omega

/-- **Complete CFSG-free exclusion of `PSU_3(q)` for all prime powers `q = p^f ≥ 3`**
(Proposition 4.3(1) + Remark 1.4): no simple `PSU_3(q)` satisfies `(R)`. -/
theorem not_hasPropertyR_PSU3_all (p f : ℕ) [Fact p.Prime] (hf : 1 ≤ f) (hq : 3 ≤ p ^ f) :
    ¬ HasPropertyR (PSU3 p f) := by
  have hCF : ∀ {H : Type} [Group H] [Finite H], HasPropertyR H → HasConditionF H := fun hR =>
    (hasConditionF_tfae_proved.1).mpr fun q hq hdvd =>
      (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hR) q hq hdvd)
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    have hf2 : 2 ≤ f := by
      by_contra hlt; have hf1 : f = 1 := by omega
      rw [hf1, pow_one] at hq; omega
    exact fun hR => not_hasConditionF_PSU3_even f hf2 (hCF hR)
  · by_cases hf2 : 2 ≤ f
    · exact fun hR => not_hasConditionF_PSU3_odd_ge2 p f hp2 hf2 (hCF hR)
    · have hf1 : f = 1 := by omega
      subst hf1
      by_cases hodd : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ p + 1
      · rcases hodd with ⟨q, hq_p, hq2, hqd⟩
        exact fun hR => not_hasConditionF_PSU3_odd_of_odd_dvd p 1 hp2 (by omega) q hq_p hq2 (by simpa using hqd) (hCF hR)
      · push Not at hodd
        -- Every prime divisor of p + 1 is 2, so p + 1 = 2^a with a ≥ 2 (Mersenne prime p ≥ 3)!
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hpow2_aux : ∀ m : ℕ, 1 ≤ m → (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ m) → ∃ a : ℕ, m = 2 ^ a := fun m => by
          induction m using Nat.strong_induction_on with
          | h m ih =>
            intro hm1 hno
            by_cases h1 : m = 1
            · exact ⟨0, h1⟩
            · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
              have hq2 : q = 2 := by by_contra hne; exact hno q hq hne hqd
              subst hq2; rcases hqd with ⟨m', rfl⟩
              obtain ⟨a, ha⟩ := ih m' (by omega) (by omega) (fun r hr hr2 hrd => hno r hr hr2 (hrd.trans (dvd_mul_left _ _)))
              exact ⟨a + 1, by rw [ha, pow_succ']⟩
        obtain ⟨a, ha_eq⟩ := hpow2_aux (p + 1) (by omega) hodd
        have ha2 : 2 ≤ a := by
          by_contra hlt; push Not at hlt
          have hle1 : a ≤ 1 := by omega
          have : p + 1 ≤ 2 := by rw [ha_eq]; exact (Nat.pow_le_pow_right (by decide) hle1).trans_eq (by decide)
          omega
        exact not_hasPropertyR_PSU3_mersenne p a ha2 ha_eq

end Rukolaine.Proofs

