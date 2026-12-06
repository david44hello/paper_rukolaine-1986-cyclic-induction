/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module
public import Rukolaine.Defs.CharacterRing
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
namespace Rukolaine.Proofs

theorem lem_2_5_poly_nonvanishing_proved (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d)
    (F : MvPolynomial (Fin d) (ZMod p)) (hF : F ≠ 0) (hdeg : F.totalDegree ≤ p - 1) :
    (p - F.totalDegree) * p ^ (d - 1) ≤
      Nat.card {x : Fin d → ZMod p // MvPolynomial.eval x F ≠ 0} := by
  classical
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hp := (Fact.out : Nat.Prime p).pos
  let z := #{v : Fin (e+1) → ZMod p | eval v F = 0}
  have hz := schwartz_zippel_totalDegree hF (univ : Finset (ZMod p))
  simp only [Fintype.piFinset_univ, card_univ, ZMod.card] at hz
  change (z : ℚ≥0) / (p : ℚ≥0) ^ (e+1) ≤ (F.totalDegree : ℚ≥0) / p at hz
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ, ← mul_assoc] at hz
  have hz' : z ≤ F.totalDegree * p ^ e := by
    exact_mod_cast (le_of_mul_le_mul_right hz (by positivity : (0 : ℚ≥0) < p))
  have hsum := card_filter_add_card_filter_not (s := univ) (fun v : Fin (e+1) → ZMod p => eval v F = 0)
  change z + _ = _ at hsum
  simp only [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_succ] at hsum
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.succ_sub_one, Nat.sub_mul]
  rw [Nat.mul_comm p (p ^ e)]
  convert_to p ^ e * p - F.totalDegree * p ^ e ≤ #{v : Fin (e+1) → ZMod p | ¬ eval v F = 0}
  omega

theorem small_support_dimension {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    (g : (Fin d → ZMod p) → ZMod p)
    (hg : Nat.card {v // g v ≠ 0} ≤ 2)
    (F : MvPolynomial (Fin d) (ZMod p)) (hF : F ≠ 0)
    (hdeg : F.totalDegree ≤ p - 1) (hrep : ∀ v, g v = eval v F) :
    p = 2 ∧ d = 2 := by
  have hp := (Fact.out : Nat.Prime p).two_le
  have h := lem_2_5_poly_nonvanishing_proved p d (by omega) F hF hdeg
  simp only [hrep] at hg
  have hpow : p ^ (d - 1) ≤ 2 :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < p - F.totalDegree)).trans (h.trans hg)
  have hp' : p ^ 1 ≤ p ^ (d-1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_one] at hp'
  obtain rfl : p = 2 := by omega
  refine ⟨rfl, ?_⟩
  by_contra! hn
  have : 2 ^ 2 ≤ 2 ^ (d-1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega


/-- Below the grid's top degree, each monomial has a variable with zero power sum. -/
theorem sum_eval_eq_zero_of_totalDegree_lt {p f : ℕ} [Fact p.Prime]
    (F : MvPolynomial (Fin f) (ZMod p)) (hdeg : F.totalDegree < f * (p-1)) :
    ∑ v : Fin f → ZMod p, eval v F = 0 := by
  classical
  conv_lhs => enter [2, v, 2]; rw [F.as_sum]
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s hs
  have ht := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp)] at ht
  obtain ⟨i, hi⟩ : ∃ i, s i < p - 1 := by
    by_contra! hall
    have hb := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin f))) => hall i
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hb
    omega
  simp_rw [eval_monomial, show ∀ v : Fin f → ZMod p, s.prod (fun n e => v n ^ e) = ∏ n, v n ^ s n from fun v => Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (i : Fin f) (x : ZMod p) => x ^ s i)]
  have hz : ∑ x : ZMod p, x ^ s i = 0 :=
    FiniteField.sum_pow_lt_card_sub_one _ _ (by simpa using hi)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]

theorem sum_eval_mul_eq_zero {p f : ℕ} [Fact p.Prime] (hf : 3 ≤ f)
    (F H : MvPolynomial (Fin f) (ZMod p))
    (hF : F.totalDegree ≤ p - 1) (hH : H.totalDegree ≤ p - 1) :
    ∑ v : Fin f → ZMod p, eval v F * eval v H = 0 := by
  simp_rw [← map_mul]
  apply sum_eval_eq_zero_of_totalDegree_lt
  have h := totalDegree_mul F H
  have hp := (Fact.out : Nat.Prime p).two_le
  have ht : 2 * (p-1) < f * (p-1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

theorem delta_zero_has_no_low_degree {p f : ℕ} [Fact p.Prime] (hf : 2 ≤ f)
    (F : MvPolynomial (Fin f) (ZMod p)) (hdeg : F.totalDegree ≤ p - 1) :
    ¬ (∀ v, eval v F = if v = 0 then 1 else 0) := by
  classical
  intro h
  have hp := (Fact.out : Nat.Prime p).two_le
  have ht : 1 * (p-1) < f * (p-1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hz := sum_eval_eq_zero_of_totalDegree_lt F (by simpa using lt_of_le_of_lt hdeg (by simpa using ht))
  simp [h] at hz

/-- Positive opposite scalar weights represented by homogeneous polynomials of the
specified degrees have zero dot product on the punctured plane. -/
theorem opposite_weights_dot_eq_zero {p j : ℕ} [Fact p.Prime] (hj : 1 ≤ j)
    (hj' : j ≤ p - 2) (F H : MvPolynomial (Fin 2) (ZMod p))
    (hF : F.IsHomogeneous j) (hH : H.IsHomogeneous (p-1-j)) :
    ∑ v ∈ (univ : Finset (Fin 2 → ZMod p)).erase 0, eval v F * eval v H = 0 := by
  classical
  have hp := (Fact.out : Nat.Prime p).two_le
  have hdeg := totalDegree_mul F H
  have h₁ := hF.totalDegree_le
  have h₂ := hH.totalDegree_le
  have hz := sum_eval_eq_zero_of_totalDegree_lt (F * H) (by omega)
  simp only [map_mul] at hz
  have hzero : eval (0 : Fin 2 → ZMod p) F = 0 := by
    rw [eval_zero]
    rw [constantCoeff_eq]
    by_contra h
    have he := hF h
    simp at he
    omega
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : Fin 2 → ZMod p)), hzero, zero_mul, add_zero] at hz
  exact hz


/-- Span of the indicators of affine lines in the plane. Coefficients (a,c)
describe the nonzero linear form (x,y) ↦ ax+cy. -/
def affineLineSpan (p : ℕ) [Fact p.Prime] :
    Submodule (ZMod p) ((Fin 2 → ZMod p) → ZMod p) :=
  Submodule.span _ {g | ∃ a c b : ZMod p, (a ≠ 0 ∨ c ≠ 0) ∧
    g = fun v => 1 - (a * v 0 + c * v 1 - b) ^ (p-1)}

private theorem linear_power_mem {p : ℕ} [Fact p.Prime] (a : ZMod p) (n : ℕ) :
    (fun v : Fin 2 → ZMod p => (a * v 0 + v 1)^n) ∈ affineLineSpan p := by
  classical
  let I := fun (b : ZMod p) (v : Fin 2 → ZMod p) =>
    1 - (a * v 0 + v 1 - b) ^ (p-1)
  have hI (b : ZMod p) : I b ∈ affineLineSpan p :=
    Submodule.subset_span ⟨a, 1, b, Or.inr one_ne_zero, by simp [I]⟩
  have h := (affineLineSpan p).sum_mem fun b (_ : b ∈ (univ : Finset (ZMod p))) =>
    (affineLineSpan p).smul_mem (b ^ n) (hI b)
  convert h using 1
  ext v
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, I, ZMod.pow_card_sub_one]
  rw [Finset.sum_eq_single (a * v 0 + v 1)]
  · simp
  · intro b _ hne
    simp [sub_ne_zero.mpr (Ne.symm hne)]
  · simp

private theorem plane_monomial_mem {p : ℕ} [Fact p.Prime] (k l : ℕ) (hn : k+l < p) :
    (fun v : Fin 2 → ZMod p => v 0 ^ k * v 1 ^ l) ∈ affineLineSpan p := by
  classical
  let n := k+l
  obtain ⟨t⟩ : Nonempty (Fin (n+1) ↪ ZMod p) :=
    Function.Embedding.nonempty_of_card_le (by simp [n]; omega)
  let A := Matrix.vandermonde (t : Fin (n+1) → ZMod p)
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr t.injective)
  let j : Fin (n+1) := ⟨k, by dsimp [n]; omega⟩
  let c : ZMod p := n.choose k
  have hc : c ≠ 0 := by
    have hcop := (Fact.out : p.Prime).coprime_choose_of_lt hn (Nat.le_add_right k l)
    change (n.choose k : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp hcop
  let U (v : Fin 2 → ZMod p) (i : Fin (n+1)) : ZMod p :=
    (n.choose i : ZMod p) * v 0 ^ (i : ℕ) * v 1 ^ (n-i)
  have hrow (v : Fin 2 → ZMod p) (i : Fin (n+1)) :
      (A.mulVec (U v)) i = (t i * v 0 + v 1)^n := by
    rw [add_pow, ← Fin.sum_univ_eq_sum_range]
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro b _
    simp [A, U, Matrix.vandermonde_apply, mul_pow, mul_comm, mul_left_comm, mul_assoc]
  have hmem : (fun v => U v j) ∈ affineLineSpan p := by
    have h := (affineLineSpan p).sum_mem fun i (_ : i ∈ (univ : Finset (Fin (n+1)))) =>
      (affineLineSpan p).smul_mem (A⁻¹ j i) (linear_power_mem (t i) n)
    convert h using 1
    ext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hrow]
    change U v j = (A⁻¹.mulVec (A.mulVec (U v))) j
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hh := (affineLineSpan p).smul_mem c⁻¹ hmem
  convert hh using 1
  ext v
  simp [U, j, n, c, ← mul_assoc, hc, Pi.smul_apply, smul_eq_mul] at *

theorem affine_line_indicators_span_low_degree {p : ℕ} [Fact p.Prime]
    (F : MvPolynomial (Fin 2) (ZMod p)) (hdeg : F.totalDegree ≤ p - 1) :
    (fun v => eval v F) ∈ affineLineSpan p := by
  classical
  conv in (eval _ F) => rw [F.as_sum]
  simp_rw [map_sum]
  rw [show (fun v => ∑ s ∈ F.support, (eval v) (monomial s (F.coeff s))) =
      ∑ s ∈ F.support, (fun v => (eval v) (monomial s (F.coeff s))) by ext; simp]
  apply Submodule.sum_mem
  intro s hs
  have ht := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at ht
  have hp := (Fact.out : Nat.Prime p).pos
  have hm := (affineLineSpan p).smul_mem (F.coeff s) (plane_monomial_mem (p := p) (s 0) (s 1) (by omega))
  convert hm using 1
  ext v
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  rfl


/-- A scalar weight strictly between zero and p−1 selects exactly one homogeneous
component of a low-degree representative on the punctured space. -/
theorem eval_weight_component {p f j : ℕ} [Fact p.Prime] (hj : 0 < j) (hj' : j < p-1)
    (F : MvPolynomial (Fin f) (ZMod p)) (hF : F.totalDegree ≤ p-1)
    (hw : ∀ (u : (ZMod p)ˣ) (v : Fin f → ZMod p), v ≠ 0 →
      eval (fun i => (u : ZMod p) * v i) F = (u : ZMod p)^j * eval v F)
    (v : Fin f → ZMod p) (hv : v ≠ 0) :
    eval v (homogeneousComponent j F) = eval v F := by
  classical
  let k := p-1-j
  have hp := (Fact.out : p.Prime).two_le
  have hs {n : ℕ} (hn : n ≤ p-1) :
      (∑ u : (ZMod p)ˣ, (u : ZMod p)^(k+n)) = if n = j then -1 else 0 := by
    rw [FiniteField.sum_pow_units, ZMod.card]
    congr 1
    apply propext
    constructor
    · rintro ⟨a,ha⟩
      dsimp [k] at ha
      have ha₀ : a ≠ 0 := by rintro rfl; simp at ha; omega
      have ha₁ : a < 2 := by
        by_contra! h
        have hm := Nat.mul_le_mul_left (p-1) h
        omega
      have he : a = 1 := by omega
      subst a
      simp at ha
      omega
    · rintro rfl
      apply dvd_of_eq
      dsimp [k]; omega
  let term (s : Fin f →₀ ℕ) := eval v (monomial s (F.coeff s))
  have mon (u : (ZMod p)ˣ) (s : Fin f →₀ ℕ) :
      eval (fun i => (u : ZMod p) * v i) (monomial s (F.coeff s)) =
      (u : ZMod p)^s.degree * term s := by
    simp only [term, eval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
    ring
  have expand (u : (ZMod p)ˣ) :
      (u : ZMod p)^k * eval (fun i => (u : ZMod p) * v i) F =
        ∑ s ∈ F.support, (u : ZMod p)^(k+s.degree) * term s := by
    conv_lhs => enter [2,2]; rw [F.as_sum]
    simp only [map_sum, Finset.mul_sum, mon, ← mul_assoc, ← pow_add]
  have left : (∑ u : (ZMod p)ˣ, (u : ZMod p)^k * eval (fun i => (u : ZMod p) * v i) F) =
      -eval v F := by
    simp_rw [hw _ _ hv, ← mul_assoc, ← pow_add, ← Finset.sum_mul]
    rw [hs (n := j) (by omega)]
    simp
  rw [Finset.sum_congr rfl (fun u _ => expand u), Finset.sum_comm] at left
  have project (s : Fin f →₀ ℕ) (hm : s ∈ F.support) :
      (∑ u : (ZMod p)ˣ, (u : ZMod p)^(k+s.degree) * term s) =
        if s.degree = j then -term s else 0 := by
    rw [← Finset.sum_mul, hs (show s.degree ≤ p-1 from (le_totalDegree hm).trans hF)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl project, ← Finset.sum_filter, Finset.sum_neg_distrib] at left
  simpa only [homogeneousComponent_apply, map_sum] using neg_injective left

theorem punctured_opposite_weights_dot_eq_zero {p j : ℕ} [Fact p.Prime]
    (hj : 1 ≤ j) (hj' : j ≤ p-2) (F H : MvPolynomial (Fin 2) (ZMod p))
    (hF : F.totalDegree ≤ p-1) (hH : H.totalDegree ≤ p-1)
    (wF : ∀ (u : (ZMod p)ˣ) (v : Fin 2 → ZMod p), v ≠ 0 →
      eval (fun i => (u : ZMod p) * v i) F = (u : ZMod p)^j * eval v F)
    (wH : ∀ (u : (ZMod p)ˣ) (v : Fin 2 → ZMod p), v ≠ 0 →
      eval (fun i => (u : ZMod p) * v i) H = (u : ZMod p)^(p-1-j) * eval v H) :
    ∑ v ∈ (univ : Finset (Fin 2 → ZMod p)).erase 0, eval v F * eval v H = 0 := by
  classical
  have h := opposite_weights_dot_eq_zero hj hj' _ _
    (homogeneousComponent_isHomogeneous j F) (homogeneousComponent_isHomogeneous (p-1-j) H)
  refine Eq.trans (Finset.sum_congr rfl (fun v hv => ?_)) h
  have hv' := (Finset.mem_erase.mp hv).1
  rw [eval_weight_component (by omega) (by omega) F hF wF v hv',
      eval_weight_component (by omega) (by omega) H hH wH v hv']

end Rukolaine.Proofs
