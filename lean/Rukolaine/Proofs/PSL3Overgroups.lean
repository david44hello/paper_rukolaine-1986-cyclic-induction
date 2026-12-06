/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.SolvableBaseGroups
public import Rukolaine.Proofs.PSL3Fermat

/-!
# Section 4: Overgroup Exclusion for `PSL_3(p)` (`p - 1 = 2^a ≥ 2`, including `PSL_3(3).2`)

This module proves (100% CFSG-free):
1. `aut_SL3_fermat_eq_inn_or_graph`: for odd prime `p` with `p - 1 = 2^a`, every automorphism
   of `SL(3, ZMod p)` is either inner or inner composed with inverse-transpose `(Aᵀ)⁻¹`
   (using the Borel `UT_3(p) ⋊ T_3` normalizer and `1 - μ = 0` root rigidity).
2. `not_hasPropertyR_PSL3_fermat_overgroup`: no proper almost-simple overgroup `G > S ≃* PSL(3, ZMod p)`
   (`p - 1 = 2^a`) satisfies Property `(R)`:
   - for `p ≥ 5`: `⟨c, s⟩ ≅ Q_8` centralizes `E_{01}(1)` of odd order `p`, violating Condition `(F)`;
   - for `p = 3` (`PSL_3(3).2`): `P = ⟨b, s, c⟩ ∈ Syl_2(G)` has `P / ⟨b^2⟩ ≅ C_2^3` (`genRank 2 P ≥ 3`)
     while `G / S ≅ C_2`, violating Lemma 2.5(2).
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical BigOperators Matrix

namespace Rukolaine.Proofs

section SL3Automorphisms

private lemma fin3_cases_o (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma sl3_val_mul {R : Type*} [CommRing R] (A B : SL(3, R)) : (A * B).1 = A.1 * B.1 := rfl

private lemma sl3_val_one {R : Type*} [CommRing R] : (1 : SL(3, R)).1 = 1 := rfl

private lemma sl3_center_bot_of_fermat (p a : ℕ) [Fact p.Prime] (hp : p - 1 = 2 ^ a) :
    Subgroup.center (SL(3, ZMod p)) = ⊥ := by
  have hp_prime : p.Prime := Fact.out
  rw [eq_bot_iff]; intro A hA
  have hmem := Subgroup.mem_center_iff.mp hA
  let E01 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]], by
    rw [Matrix.det_fin_three]; simp⟩
  let E12 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]], by
    rw [Matrix.det_fin_three]; simp⟩
  let E10 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]], by
    rw [Matrix.det_fin_three]; simp⟩
  let E21 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]], by
    rw [Matrix.det_fin_three]; simp⟩
  have h01 := congr_arg Subtype.val (hmem E01)
  have h12 := congr_arg Subtype.val (hmem E12)
  have h10 := congr_arg Subtype.val (hmem E10)
  have h21 := congr_arg Subtype.val (hmem E21)
  have ha10 : A.1 1 0 = 0 := by
    have := congr_fun (congr_fun h01 1) 1; simp [E01, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
  have ha20 : A.1 2 0 = 0 := by
    have := congr_fun (congr_fun h01 2) 1; simp [E01, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
  have ha21 : A.1 2 1 = 0 := by
    have := congr_fun (congr_fun h12 2) 2; simp [E12, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
  have ha01 : A.1 0 1 = 0 := by
    have := congr_fun (congr_fun h10 0) 0; simp [E10, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
  have ha02 : A.1 0 2 = 0 := by
    have := congr_fun (congr_fun h10 1) 2; simp [E10, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
  have ha12 : A.1 1 2 = 0 := by
    have := congr_fun (congr_fun h21 1) 1; simp [E21, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
  have hd01 : A.1 0 0 = A.1 1 1 := by
    have := congr_fun (congr_fun h01 0) 1; simp [E01, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, ha01] at this; exact this.symm
  have hd12 : A.1 1 1 = A.1 2 2 := by
    have := congr_fun (congr_fun h12 1) 2; simp [E12, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, ha12] at this; exact this.symm
  have hdet : A.1.det = (A.1 0 0) ^ 3 := by
    rw [Matrix.det_fin_three, ha01, ha02, ha10, ha12, ha20, ha21, ← hd01, ← hd12, ← hd01]; ring
  have hcube : (A.1 0 0) ^ 3 = 1 := hdet.symm.trans A.2
  have ha00_ne : A.1 0 0 ≠ 0 := fun h => by rw [h, zero_pow (by decide)] at hcube; exact zero_ne_one hcube
  let u : (ZMod p)ˣ := Units.mk0 (A.1 0 0) ha00_ne
  have hu3 : u ^ 3 = 1 := Units.ext (by simpa [u] using hcube)
  have hu_pow : u ^ (2 ^ a) = 1 := by
    have hc : Fintype.card (ZMod p)ˣ = 2 ^ a := by rw [Fintype.card_units, ZMod.card, hp]
    rw [← hc]; exact pow_card_eq_one
  have hcop : Nat.Coprime 3 (2 ^ a) := (by decide : Nat.Coprime 3 2).pow_right a
  have hu1 : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu3) (orderOf_dvd_of_pow_eq_one hu_pow)))
  have ha00 : A.1 0 0 = 1 := congr_arg Units.val hu1
  apply Subtype.ext; ext i j
  rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
    simp [ha00, ← hd01, ← hd12, ha01, ha02, ha10, ha12, ha20, ha21]

/-- Inverse-transpose outer automorphism `A ↦ (Aᵀ)⁻¹` of `SL(3, ZMod p)`. -/
private def invTransposeAut (p : ℕ) [Fact p.Prime] : MulAut (SL(3, ZMod p)) where
  toFun A := ⟨(A⁻¹.1)ᵀ, by rw [Matrix.det_transpose]; exact A⁻¹.2⟩
  invFun A := ⟨(A⁻¹.1)ᵀ, by rw [Matrix.det_transpose]; exact A⁻¹.2⟩
  left_inv A := by
    let B : SL(3, ZMod p) := ⟨(A⁻¹.1)ᵀ, by rw [Matrix.det_transpose]; exact A⁻¹.2⟩
    have hBinv : B⁻¹ = ⟨A.1ᵀ, by rw [Matrix.det_transpose]; exact A.2⟩ := by
      apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
      change A.1ᵀ * (A⁻¹.1)ᵀ = 1
      have hmul : A⁻¹.1 * A.1 = 1 := congr_arg Subtype.val (inv_mul_cancel A)
      rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    apply Subtype.ext; change (B⁻¹.1)ᵀ = A.1
    rw [hBinv, Matrix.transpose_transpose]
  right_inv A := by
    let B : SL(3, ZMod p) := ⟨(A⁻¹.1)ᵀ, by rw [Matrix.det_transpose]; exact A⁻¹.2⟩
    have hBinv : B⁻¹ = ⟨A.1ᵀ, by rw [Matrix.det_transpose]; exact A.2⟩ := by
      apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
      change A.1ᵀ * (A⁻¹.1)ᵀ = 1
      have hmul : A⁻¹.1 * A.1 = 1 := congr_arg Subtype.val (inv_mul_cancel A)
      rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    apply Subtype.ext; change (B⁻¹.1)ᵀ = A.1
    rw [hBinv, Matrix.transpose_transpose]
  map_mul' A B := by
    apply Subtype.ext
    change (((A * B)⁻¹).1)ᵀ = (A⁻¹.1)ᵀ * (B⁻¹.1)ᵀ
    rw [mul_inv_rev, sl3_val_mul, Matrix.transpose_mul]

/-- Elementary transvections `e01 t, e12 t, e02 t, e10 t, e21 t ∈ SL(3, ZMod p)`. -/
def sl3E01 (p : ℕ) (t : ZMod p) : SL(3, ZMod p) :=
  ⟨Matrix.of ![![1, t, 0], ![0, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩

def sl3E12 (p : ℕ) (t : ZMod p) : SL(3, ZMod p) :=
  ⟨Matrix.of ![![1, 0, 0], ![0, 1, t], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩

def sl3E02 (p : ℕ) (t : ZMod p) : SL(3, ZMod p) :=
  ⟨Matrix.of ![![1, 0, t], ![0, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩

def sl3E10 (p : ℕ) (t : ZMod p) : SL(3, ZMod p) :=
  ⟨Matrix.of ![![1, 0, 0], ![t, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩

def sl3E21 (p : ℕ) (t : ZMod p) : SL(3, ZMod p) :=
  ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, t, 1]], by rw [Matrix.det_fin_three]; simp⟩

def sl3E20 (p : ℕ) (t : ZMod p) : SL(3, ZMod p) :=
  ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![t, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩

lemma sl3E01_mul (p : ℕ) (s t : ZMod p) : sl3E01 p s * sl3E01 p t = sl3E01 p (s + t) := by
  apply Subtype.ext; ext i j
  rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
    simp [sl3E01, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma sl3E12_mul (p : ℕ) (s t : ZMod p) : sl3E12 p s * sl3E12 p t = sl3E12 p (s + t) := by
  apply Subtype.ext; ext i j
  rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
    simp [sl3E12, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma sl3E02_mul (p : ℕ) (s t : ZMod p) : sl3E02 p s * sl3E02 p t = sl3E02 p (s + t) := by
  apply Subtype.ext; ext i j
  rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
    simp [sl3E02, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma sl3E10_mul (p : ℕ) (s t : ZMod p) : sl3E10 p s * sl3E10 p t = sl3E10 p (s + t) := by
  apply Subtype.ext; ext i j
  rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
    simp [sl3E10, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]

lemma sl3E21_mul (p : ℕ) (s t : ZMod p) : sl3E21 p s * sl3E21 p t = sl3E21 p (s + t) := by
  apply Subtype.ext; ext i j
  rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
    simp [sl3E21, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]

lemma sl3E20_mul (p : ℕ) (s t : ZMod p) : sl3E20 p s * sl3E20 p t = sl3E20 p (s + t) := by
  apply Subtype.ext; ext i j
  rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
    simp [sl3E20, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]

lemma sl3E01_zero (p : ℕ) : sl3E01 p 0 = 1 := by
  apply Subtype.ext; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp [sl3E01]

lemma sl3E12_zero (p : ℕ) : sl3E12 p 0 = 1 := by
  apply Subtype.ext; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp [sl3E12]

lemma sl3E02_zero (p : ℕ) : sl3E02 p 0 = 1 := by
  apply Subtype.ext; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp [sl3E02]

lemma sl3E10_zero (p : ℕ) : sl3E10 p 0 = 1 := by
  apply Subtype.ext; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp [sl3E10]

lemma sl3E21_zero (p : ℕ) : sl3E21 p 0 = 1 := by
  apply Subtype.ext; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp [sl3E21]

lemma sl3E20_zero (p : ℕ) : sl3E20 p 0 = 1 := by
  apply Subtype.ext; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp [sl3E20]

/-- `{sl3E01 1, sl3E12 1, sl3E10 1, sl3E21 1}` generate `SL(3, ZMod p)` for every prime `p`. -/
lemma sl3_eq_closure_four_transv (p : ℕ) [Fact p.Prime] :
    Subgroup.closure ({sl3E01 p 1, sl3E12 p 1, sl3E10 p 1, sl3E21 p 1} : Set (SL(3, ZMod p))) = ⊤ := by
  set H := Subgroup.closure ({sl3E01 p 1, sl3E12 p 1, sl3E10 p 1, sl3E21 p 1} : Set (SL(3, ZMod p)))
  have hE01 : ∀ t : ZMod p, sl3E01 p t ∈ H := fun t => by
    have hpow : ∀ n : ℕ, (sl3E01 p 1) ^ n = sl3E01 p (n : ZMod p) := fun n => by
      induction n with
      | zero => simp [sl3E01_zero]
      | succ n ih => rw [pow_succ, ih, sl3E01_mul, Nat.cast_succ]
    rw [← ZMod.natCast_zmod_val t, ← hpow t.val]
    exact H.pow_mem (Subgroup.subset_closure (by simp)) t.val
  have hE12 : ∀ t : ZMod p, sl3E12 p t ∈ H := fun t => by
    have hpow : ∀ n : ℕ, (sl3E12 p 1) ^ n = sl3E12 p (n : ZMod p) := fun n => by
      induction n with
      | zero => simp [sl3E12_zero]
      | succ n ih => rw [pow_succ, ih, sl3E12_mul, Nat.cast_succ]
    rw [← ZMod.natCast_zmod_val t, ← hpow t.val]
    exact H.pow_mem (Subgroup.subset_closure (by simp)) t.val
  have hE10 : ∀ t : ZMod p, sl3E10 p t ∈ H := fun t => by
    have hpow : ∀ n : ℕ, (sl3E10 p 1) ^ n = sl3E10 p (n : ZMod p) := fun n => by
      induction n with
      | zero => simp [sl3E10_zero]
      | succ n ih => rw [pow_succ, ih, sl3E10_mul, Nat.cast_succ]
    rw [← ZMod.natCast_zmod_val t, ← hpow t.val]
    exact H.pow_mem (Subgroup.subset_closure (by simp)) t.val
  have hE21 : ∀ t : ZMod p, sl3E21 p t ∈ H := fun t => by
    have hpow : ∀ n : ℕ, (sl3E21 p 1) ^ n = sl3E21 p (n : ZMod p) := fun n => by
      induction n with
      | zero => simp [sl3E21_zero]
      | succ n ih => rw [pow_succ, ih, sl3E21_mul, Nat.cast_succ]
    rw [← ZMod.natCast_zmod_val t, ← hpow t.val]
    exact H.pow_mem (Subgroup.subset_closure (by simp)) t.val
  have hE02 : ∀ t : ZMod p, sl3E02 p t ∈ H := fun t => by
    have heq : sl3E02 p t = sl3E01 p t * sl3E12 p 1 * sl3E01 p (-t) * sl3E12 p (-1) := by
      apply Subtype.ext; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [sl3E02, sl3E01, sl3E12, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    rw [heq]; exact H.mul_mem (H.mul_mem (H.mul_mem (hE01 t) (hE12 1)) (hE01 (-t))) (hE12 (-1))
  have hE20 : ∀ t : ZMod p, sl3E20 p t ∈ H := fun t => by
    have heq : sl3E20 p t = sl3E21 p t * sl3E10 p 1 * sl3E21 p (-t) * sl3E10 p (-1) := by
      apply Subtype.ext; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [sl3E20, sl3E21, sl3E10, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    rw [heq]; exact H.mul_mem (H.mul_mem (H.mul_mem (hE21 t) (hE10 1)) (hE21 (-t))) (hE10 (-1))
  -- Also diagonal matrices diag(u, u⁻¹, 1) and diag(1, u, u⁻¹) lie in H (Whitehead's identity)!
  have hD01 : ∀ u : (ZMod p)ˣ,
      (⟨Matrix.diagonal ![(u : ZMod p), (u : ZMod p)⁻¹, 1], by
        rw [Matrix.det_diagonal, Fin.prod_univ_three]
        change (u : ZMod p) * (u : ZMod p)⁻¹ * 1 = 1
        rw [mul_one, mul_inv_cancel₀ u.ne_zero]⟩ : SL(3, ZMod p)) ∈ H := fun u => by
    let u0 : ZMod p := u
    let ui : ZMod p := (u : ZMod p)⁻¹
    have hu : u0 ≠ 0 := u.ne_zero
    let w : ZMod p → SL(3, ZMod p) := fun t => sl3E01 p t * sl3E10 p (-t⁻¹) * sl3E01 p t
    have hui : ui = u0⁻¹ := rfl
    have heq : (⟨Matrix.diagonal ![u0, ui, 1], by
        rw [Matrix.det_diagonal, Fin.prod_univ_three]
        change u0 * ui * 1 = 1; rw [mul_one, hui, mul_inv_cancel₀ hu]⟩ : SL(3, ZMod p)) =
        w u0 * w (-1) := by
      apply Subtype.ext; dsimp only [w]; simp only [sl3_val_mul]; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [sl3E01, sl3E10, Matrix.mul_apply, Fin.sum_univ_three] <;>
        (try exact hui) <;> (try (rw [hui]; field_simp [hu]; ring)) <;> (field_simp [hu]; ring)
    rw [heq]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hE01 _) (hE10 _)) (hE01 _))
      (H.mul_mem (H.mul_mem (hE01 _) (hE10 _)) (hE01 _))
  have hD12 : ∀ u : (ZMod p)ˣ,
      (⟨Matrix.diagonal ![1, (u : ZMod p), (u : ZMod p)⁻¹], by
        rw [Matrix.det_diagonal, Fin.prod_univ_three]
        change 1 * (u : ZMod p) * (u : ZMod p)⁻¹ = 1
        rw [one_mul, mul_inv_cancel₀ u.ne_zero]⟩ : SL(3, ZMod p)) ∈ H := fun u => by
    let u0 : ZMod p := u
    let ui : ZMod p := (u : ZMod p)⁻¹
    have hu : u0 ≠ 0 := u.ne_zero
    let w : ZMod p → SL(3, ZMod p) := fun t => sl3E12 p t * sl3E21 p (-t⁻¹) * sl3E12 p t
    have hui : ui = u0⁻¹ := rfl
    have heq : (⟨Matrix.diagonal ![1, u0, ui], by
        rw [Matrix.det_diagonal, Fin.prod_univ_three]
        change 1 * u0 * ui = 1; rw [one_mul, hui, mul_inv_cancel₀ hu]⟩ : SL(3, ZMod p)) =
        w u0 * w (-1) := by
      apply Subtype.ext; dsimp only [w]; simp only [sl3_val_mul]; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [sl3E12, sl3E21, Matrix.mul_apply, Fin.sum_univ_three] <;>
        (try exact hui) <;> (try (rw [hui]; field_simp [hu]; ring)) <;> (field_simp [hu]; ring)
    rw [heq]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hE12 _) (hE21 _)) (hE12 _))
      (H.mul_mem (H.mul_mem (hE12 _) (hE21 _)) (hE12 _))
  -- Gaussian elimination: reduce any A ∈ SL(3, ZMod p) into H by multiplying on the left by elements of H!
  rw [eq_top_iff]; intro A _
  -- Step 1: Ensure (0, 0) entry ≠ 0 by multiplying on left by E01 or E02 if needed!
  have hstep1 : ∃ L ∈ H, (L * A).1 0 0 ≠ 0 := by
    by_cases h00 : A.1 0 0 ≠ 0
    · exact ⟨1, H.one_mem, by simpa using h00⟩
    · push Not at h00
      by_cases h10 : A.1 1 0 ≠ 0
      · exact ⟨sl3E01 p 1, hE01 1, by simp [sl3E01, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, h00, h10]⟩
      · push Not at h10
        have h20 : A.1 2 0 ≠ 0 := fun h20 => by
          have hdet := A.2; rw [Matrix.det_fin_three, h00, h10, h20] at hdet; simp at hdet
        exact ⟨sl3E02 p 1, hE02 1, by simp [sl3E02, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, h00, h20]⟩
  obtain ⟨L1, hL1, hA1_00⟩ := hstep1
  set A1 := L1 * A
  -- Step 2: Clear (1, 0) and (2, 0) entries!
  let L2 := sl3E20 p (-(A1.1 2 0 / A1.1 0 0)) * sl3E10 p (-(A1.1 1 0 / A1.1 0 0))
  have hL2 : L2 ∈ H := H.mul_mem (hE20 _) (hE10 _)
  set A2 := L2 * A1
  have hA2_00 : A2.1 0 0 = A1.1 0 0 := by
    simp [A2, L2, sl3E20, sl3E10, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
  have hA2_10 : A2.1 1 0 = 0 := by
    simp [A2, L2, sl3E20, sl3E10, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]; field_simp [hA1_00]; ring
  have hA2_20 : A2.1 2 0 = 0 := by
    simp [A2, L2, sl3E20, sl3E10, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]; field_simp [hA1_00]; ring
  -- Step 3: Ensure (1, 1) entry ≠ 0 by multiplying on left by E12 if needed!
  have hstep3 : ∃ L ∈ H, (L * A2).1 0 0 = A1.1 0 0 ∧ (L * A2).1 1 0 = 0 ∧ (L * A2).1 2 0 = 0 ∧ (L * A2).1 1 1 ≠ 0 := by
    by_cases h11 : A2.1 1 1 ≠ 0
    · exact ⟨1, H.one_mem, by simpa using hA2_00, by simpa using hA2_10, by simpa using hA2_20, by simpa using h11⟩
    · push Not at h11
      have h21 : A2.1 2 1 ≠ 0 := fun h21 => by
        have hdet := A2.2; rw [Matrix.det_fin_three, hA2_10, hA2_20, h11, h21] at hdet; simp at hdet
      exact ⟨sl3E12 p 1, hE12 1,
        by simp [sl3E12, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, hA2_00],
        by simp [sl3E12, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, hA2_10, hA2_20],
        by simp [sl3E12, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, hA2_20],
        by simp [sl3E12, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, h11, h21]⟩
  obtain ⟨L3, hL3, hA3_00, hA3_10, hA3_20, hA3_11⟩ := hstep3
  set A3 := L3 * A2
  -- Step 4: Clear (2, 1) entry using E21, getting upper triangular A4!
  let L4 := sl3E21 p (-(A3.1 2 1 / A3.1 1 1))
  have hL4 : L4 ∈ H := hE21 _
  set A4 := L4 * A3
  have hA4_10 : A4.1 1 0 = 0 := by simp [A4, L4, sl3E21, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, hA3_10]
  have hA4_20 : A4.1 2 0 = 0 := by simp [A4, L4, sl3E21, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, hA3_10, hA3_20]
  have hA4_21 : A4.1 2 1 = 0 := by
    simp only [A4, L4, sl3_val_mul]; simp [sl3E21, Matrix.mul_apply, Fin.sum_univ_three]; field_simp [hA3_11]; ring
  have hA4_00_ne : A4.1 0 0 ≠ 0 := by
    have : A4.1 0 0 = A1.1 0 0 := by simp [A4, L4, sl3E21, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, hA3_00]
    rw [this]; exact hA1_00
  have hA4_11_ne : A4.1 1 1 ≠ 0 := by
    have : A4.1 1 1 = A3.1 1 1 := by simp [A4, L4, sl3E21, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    rw [this]; exact hA3_11
  -- Step 5: Multiply by diagonal matrices D01 and D12 to make diagonal (1, 1, 1), then clear upper entries!
  let u0 : (ZMod p)ˣ := Units.mk0 (A4.1 0 0) hA4_00_ne
  let u1 : (ZMod p)ˣ := Units.mk0 (A4.1 0 0 * A4.1 1 1) (mul_ne_zero hA4_00_ne hA4_11_ne)
  let a0 : ZMod p := A4.1 0 0
  let a1 : ZMod p := A4.1 1 1
  let D1 : SL(3, ZMod p) := ⟨Matrix.diagonal ![a0⁻¹, a0, 1], by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]; change a0⁻¹ * a0 * 1 = 1; rw [mul_one, inv_mul_cancel₀ hA4_00_ne]⟩
  let D2 : SL(3, ZMod p) := ⟨Matrix.diagonal ![1, (a0 * a1)⁻¹, a0 * a1], by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]; change 1 * (a0 * a1)⁻¹ * (a0 * a1) = 1
    rw [one_mul, inv_mul_cancel₀ (mul_ne_zero hA4_00_ne hA4_11_ne)]⟩
  let D : SL(3, ZMod p) := D1 * D2
  have hD1_mem : D1 ∈ H := by
    have h1 := hD01 u0⁻¹
    have hEq : D1 = ⟨Matrix.diagonal ![((u0⁻¹ : (ZMod p)ˣ) : ZMod p), ((u0⁻¹ : (ZMod p)ˣ) : ZMod p)⁻¹, 1], by
        rw [Matrix.det_diagonal, Fin.prod_univ_three]
        change ((u0⁻¹ : (ZMod p)ˣ) : ZMod p) * ((u0⁻¹ : (ZMod p)ˣ) : ZMod p)⁻¹ * 1 = 1
        rw [mul_one, mul_inv_cancel₀ u0⁻¹.ne_zero]⟩ := by
      have hi : ((u0⁻¹ : (ZMod p)ˣ) : ZMod p) = a0⁻¹ := Units.val_inv_eq_inv_val u0
      apply Subtype.ext; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [D1, hi]
    exact hEq ▸ h1
  have hD2_mem : D2 ∈ H := by
    have h1 := hD12 u1⁻¹
    have hEq : D2 = ⟨Matrix.diagonal ![1, ((u1⁻¹ : (ZMod p)ˣ) : ZMod p), ((u1⁻¹ : (ZMod p)ˣ) : ZMod p)⁻¹], by
        rw [Matrix.det_diagonal, Fin.prod_univ_three]
        change 1 * ((u1⁻¹ : (ZMod p)ˣ) : ZMod p) * ((u1⁻¹ : (ZMod p)ˣ) : ZMod p)⁻¹ = 1
        rw [one_mul, mul_inv_cancel₀ u1⁻¹.ne_zero]⟩ := by
      have hi : ((u1⁻¹ : (ZMod p)ˣ) : ZMod p) = (a0 * a1)⁻¹ := Units.val_inv_eq_inv_val u1
      apply Subtype.ext; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [D2, hi]
    exact hEq ▸ h1
  have hD_mem : D ∈ H := H.mul_mem hD1_mem hD2_mem
  set U := D * A4
  have hU_00 : U.1 0 0 = 1 := by
    simp only [U, D, sl3_val_mul]; simp [D1, D2, Matrix.mul_apply, Fin.sum_univ_three]
    change a0⁻¹ * a0 = 1; exact inv_mul_cancel₀ hA4_00_ne
  have hU_10 : U.1 1 0 = 0 := by simp only [U, D, sl3_val_mul]; simp [D1, D2, Matrix.mul_apply, Fin.sum_univ_three, hA4_10]
  have hU_20 : U.1 2 0 = 0 := by simp only [U, D, sl3_val_mul]; simp [D1, D2, Matrix.mul_apply, Fin.sum_univ_three, hA4_20]
  have hU_21 : U.1 2 1 = 0 := by simp only [U, D, sl3_val_mul]; simp [D1, D2, Matrix.mul_apply, Fin.sum_univ_three, hA4_21]
  have hU_11 : U.1 1 1 = 1 := by
    simp only [U, D, sl3_val_mul]; simp [D1, D2, Matrix.mul_apply, Fin.sum_univ_three]
    dsimp only [a0, a1]; field_simp [hA4_00_ne, hA4_11_ne]
  have hU_22 : U.1 2 2 = 1 := by
    have hdet := U.2
    rw [Matrix.det_fin_three, hU_00, hU_10, hU_20, hU_21, hU_11] at hdet
    simpa using hdet
  have hU_eq : U = sl3E12 p (U.1 1 2) * sl3E01 p (U.1 0 1) * sl3E02 p (U.1 0 2) := by
    apply Subtype.ext; simp only [sl3_val_mul]; ext i j
    rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
      simp [sl3E12, sl3E01, sl3E02, Matrix.mul_apply, Fin.sum_univ_three, hU_00, hU_10, hU_20, hU_21, hU_11, hU_22]
  have hU_mem : U ∈ H := by rw [hU_eq]; exact H.mul_mem (H.mul_mem (hE12 _) (hE01 _)) (hE02 _)
  have hL_mem : D * L4 * L3 * L2 * L1 ∈ H := H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hD_mem hL4) hL3) hL2) hL1
  have hA_eq : A = (D * L4 * L3 * L2 * L1)⁻¹ * U := by dsimp only [U, A4, A3, A2, A1]; group
  rw [hA_eq]; exact H.mul_mem (H.inv_mem hL_mem) hU_mem

/-- Commutator of two upper unitriangular matrices in `SL(3, ZMod p)`. -/
private lemma sl3_ut3_comm (p : ℕ) [Fact p.Prime] (U1 U2 : SL(3, ZMod p))
    (a00 : U1.1 0 0 = 1) (a11 : U1.1 1 1 = 1) (a22 : U1.1 2 2 = 1)
    (a10 : U1.1 1 0 = 0) (a20 : U1.1 2 0 = 0) (a21 : U1.1 2 1 = 0)
    (b00 : U2.1 0 0 = 1) (b11 : U2.1 1 1 = 1) (b22 : U2.1 2 2 = 1)
    (b10 : U2.1 1 0 = 0) (b20 : U2.1 2 0 = 0) (b21 : U2.1 2 1 = 0) :
    U1 * U2 * U1⁻¹ * U2⁻¹ = sl3E02 p (U1.1 0 1 * U2.1 1 2 - U2.1 0 1 * U1.1 1 2) := by
  have hmul : U1 * U2 = sl3E02 p (U1.1 0 1 * U2.1 1 2 - U2.1 0 1 * U1.1 1 2) * U2 * U1 := by
    apply Subtype.ext; simp only [sl3_val_mul]; ext i j
    rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
      simp [sl3E02, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, a00, a11, a22, a10, a20, a21,
        b00, b11, b22, b10, b20, b21] <;> ring
  calc U1 * U2 * U1⁻¹ * U2⁻¹
      = (sl3E02 p (U1.1 0 1 * U2.1 1 2 - U2.1 0 1 * U1.1 1 2) * U2 * U1) * U1⁻¹ * U2⁻¹ := by rw [hmul]
    _ = sl3E02 p (U1.1 0 1 * U2.1 1 2 - U2.1 0 1 * U1.1 1 2) := by group

private def sl3UT3 (p : ℕ) [Fact p.Prime] : Subgroup (SL(3, ZMod p)) :=
  { carrier := {A | A.1 0 0 = 1 ∧ A.1 1 1 = 1 ∧ A.1 2 2 = 1 ∧ A.1 1 0 = 0 ∧ A.1 2 0 = 0 ∧ A.1 2 1 = 0}
    one_mem' := by simp
    mul_mem' := by
      rintro A B ⟨hA00, hA11, hA22, hA10, hA20, hA21⟩ ⟨hB00, hB11, hB22, hB10, hB20, hB21⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, hA00, hA11, hA22, hA10, hA20, hA21, hB00, hB11, hB22, hB10, hB20, hB21]
    inv_mem' := by
      rintro A ⟨hA00, hA11, hA22, hA10, hA20, hA21⟩
      have hinv : A⁻¹ = ⟨Matrix.of ![![1, -A.1 0 1, A.1 0 1 * A.1 1 2 - A.1 0 2], ![0, 1, -A.1 1 2], ![0, 0, 1]], by
          rw [Matrix.det_fin_three]; simp⟩ := by
        apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
        change Matrix.of ![![1, -A.1 0 1, A.1 0 1 * A.1 1 2 - A.1 0 2], ![0, 1, -A.1 1 2], ![0, 0, 1]] * A.1 = 1
        ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hA00, hA11, hA22, hA10, hA20, hA21] <;> ring
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hinv]; simp) }

private def sl3T3 (p : ℕ) [Fact p.Prime] : Subgroup (SL(3, ZMod p)) :=
  { carrier := {D | D.1 0 1 = 0 ∧ D.1 0 2 = 0 ∧ D.1 1 0 = 0 ∧ D.1 1 2 = 0 ∧ D.1 2 0 = 0 ∧ D.1 2 1 = 0}
    one_mem' := by simp
    mul_mem' := by
      rintro A B ⟨h1, h2, h3, h4, h5, h6⟩ ⟨g1, g2, g3, g4, g5, g6⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, h1, h2, h3, h4, h5, h6, g1, g2, g3, g4, g5, g6]
    inv_mem' := by
      rintro A ⟨h1, h2, h3, h4, h5, h6⟩
      have hdet := A.2; rw [Matrix.det_fin_three, h1, h2, h3, h4, h5, h6] at hdet
      simp only [mul_zero, zero_mul, sub_zero, add_zero] at hdet
      have ha0 : A.1 0 0 ≠ 0 := fun h => by rw [h, zero_mul, zero_mul] at hdet; exact zero_ne_one hdet
      have ha1 : A.1 1 1 ≠ 0 := fun h => by rw [h, mul_zero, zero_mul] at hdet; exact zero_ne_one hdet
      have ha2 : A.1 2 2 ≠ 0 := fun h => by rw [h, mul_zero] at hdet; exact zero_ne_one hdet
      have hinv : A⁻¹ = ⟨Matrix.diagonal ![(A.1 0 0)⁻¹, (A.1 1 1)⁻¹, (A.1 2 2)⁻¹], by
          rw [Matrix.det_diagonal, Fin.prod_univ_three]
          change (A.1 0 0)⁻¹ * (A.1 1 1)⁻¹ * (A.1 2 2)⁻¹ = 1
          field_simp [ha0, ha1, ha2]; exact hdet.symm⟩ := by
        apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
        change Matrix.diagonal ![(A.1 0 0)⁻¹, (A.1 1 1)⁻¹, (A.1 2 2)⁻¹] * A.1 = 1
        ext i j
        rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, h1, h2, h3, h4, h5, h6,
            inv_mul_cancel₀ ha0, inv_mul_cancel₀ ha1, inv_mul_cancel₀ ha2]
      rw [hinv]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp }

set_option maxHeartbeats 1600000 in
private lemma aut_SL3_fermat_core_inner (p a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp : p - 1 = 2 ^ a)
    (β : MulAut (SL(3, ZMod p)))
    (hβU : ∀ U, U ∈ sl3UT3 p ↔ β U ∈ sl3UT3 p)
    (hβT : ∀ D, D ∈ sl3T3 p ↔ β D ∈ sl3T3 p)
    (h01_no12 : (β (sl3E01 p 1)).1 1 2 = 0) :
    ∃ D : SL(3, ZMod p), β = MulAut.conj D := by
  have hp_prime : p.Prime := Fact.out
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  let UT3 := sl3UT3 p
  let T3 := sl3T3 p
  let d1 : SL(3, ZMod p) := ⟨Matrix.diagonal ![-1, 1, -1], by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩
  let d2 : SL(3, ZMod p) := ⟨Matrix.diagonal ![1, -1, -1], by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩
  have hd1_sq : d1 ^ 2 = 1 := by
    apply Subtype.ext; rw [sq, sl3_val_mul]; ext i j
    rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
      simp [d1, Matrix.mul_apply, Fin.sum_univ_three]
  have hd2_sq : d2 ^ 2 = 1 := by
    apply Subtype.ext; rw [sq, sl3_val_mul]; ext i j
    rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
      simp [d2, Matrix.mul_apply, Fin.sum_univ_three]
  have hd1_T3 : d1 ∈ T3 := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [d1, T3, sl3T3]
  have hd2_T3 : d2 ∈ T3 := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [d2, T3, sl3T3]
  have hT3_norm_UT3 : ∀ D ∈ T3, ∀ U ∈ UT3, D * U * D⁻¹ ∈ UT3 := by
    intro D hD U hU
    rcases hD with ⟨h1, h2, h3, h4, h5, h6⟩
    rcases hU with ⟨u00, u11, u22, u10, u20, u21⟩
    rcases T3.inv_mem ⟨h1, h2, h3, h4, h5, h6⟩ with ⟨i1, i2, i3, i4, i5, i6⟩
    have hmul : D.1 * D⁻¹.1 = 1 := congr_arg Subtype.val (mul_inv_cancel D)
    have hd0 : D.1 0 0 * D⁻¹.1 0 0 = 1 := by
      have := congr_fun (congr_fun hmul 0) 0; simpa [↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, h1, h2, i3, i5] using this
    have hd1 : D.1 1 1 * D⁻¹.1 1 1 = 1 := by
      have := congr_fun (congr_fun hmul 1) 1; simpa [↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, h3, h4, i1, i6] using this
    have hd2 : D.1 2 2 * D⁻¹.1 2 2 = 1 := by
      have := congr_fun (congr_fun hmul 2) 2; simpa [↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, h5, h6, i2, i4] using this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [sl3_val_mul]; simp [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three,
        h1, h2, h3, h4, h5, h6, i1, i2, i3, i4, i5, i6, u00, u11, u22, u10, u20, u21, hd0, hd1, hd2])
  have hE01_U : sl3E01 p 1 ∈ UT3 := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sl3E01]
  have hE12_U : sl3E12 p 1 ∈ UT3 := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sl3E12]
  have hβ01_U : β (sl3E01 p 1) ∈ UT3 := (hβU _).mp hE01_U
  have hβ12_U : β (sl3E12 p 1) ∈ UT3 := (hβU _).mp hE12_U
  -- First show (β (sl3E12 1)).1 0 1 = 0 AND (β (sl3E01 1)).1 0 1 ≠ 0 AND (β (sl3E12 1)).1 1 2 ≠ 0!
  -- Because E02(1) = [E01(1), E12(1)] ≠ 1, its image [β E01(1), β E12(1)] = E02(x1 * y2 - x2 * y1) ≠ 1!
  -- With y1 = (β E01(1)) 1 2 = 0, this immediately forces x1 ≠ 0 and y2 ≠ 0!
  set U1 := β (sl3E01 p 1); set U2 := β (sl3E12 p 1)
  have hcomm_ne1 : U1.1 0 1 * U2.1 1 2 - U2.1 0 1 * U1.1 1 2 ≠ 0 := by
    intro h0
    have hcomm_orig : sl3E01 p 1 * sl3E12 p 1 * (sl3E01 p 1)⁻¹ * (sl3E12 p 1)⁻¹ = sl3E02 p 1 := by
      have h1 : (sl3E01 p 1)⁻¹ = sl3E01 p (-1) := inv_eq_of_mul_eq_one_left (by rw [sl3E01_mul, neg_add_cancel, sl3E01_zero])
      have h2 : (sl3E12 p 1)⁻¹ = sl3E12 p (-1) := inv_eq_of_mul_eq_one_left (by rw [sl3E12_mul, neg_add_cancel, sl3E12_zero])
      rw [h1, h2]; apply Subtype.ext; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [sl3E02, sl3E01, sl3E12, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    have hU_comm : U1 * U2 * U1⁻¹ * U2⁻¹ = sl3E02 p (U1.1 0 1 * U2.1 1 2 - U2.1 0 1 * U1.1 1 2) := by
      rcases hβ01_U with ⟨a00, a11, a22, a10, a20, a21⟩
      rcases hβ12_U with ⟨b00, b11, b22, b10, b20, b21⟩
      have hU1_f : U1 = sl3E12 p (U1.1 1 2) * sl3E01 p (U1.1 0 1) * sl3E02 p (U1.1 0 2) := by
        apply Subtype.ext; ext i j
        rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [sl3E12, sl3E01, sl3E02, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, a00, a11, a22, a10, a20, a21]
      have hU2_f : U2 = sl3E12 p (U2.1 1 2) * sl3E01 p (U2.1 0 1) * sl3E02 p (U2.1 0 2) := by
        apply Subtype.ext; ext i j
        rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [sl3E12, sl3E01, sl3E02, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, b00, b11, b22, b10, b20, b21]
      have hU1_inv : U1⁻¹ = sl3E02 p (-U1.1 0 2) * sl3E01 p (-U1.1 0 1) * sl3E12 p (-U1.1 1 2) := by
        apply inv_eq_of_mul_eq_one_left; rw [hU1_f]; apply Subtype.ext; simp only [sl3_val_mul, sl3_val_one]; ext i j
        rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [sl3E12, sl3E01, sl3E02, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      have hU2_inv : U2⁻¹ = sl3E02 p (-U2.1 0 2) * sl3E01 p (-U2.1 0 1) * sl3E12 p (-U2.1 1 2) := by
        apply inv_eq_of_mul_eq_one_left; rw [hU2_f]; apply Subtype.ext; simp only [sl3_val_mul, sl3_val_one]; ext i j
        rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [sl3E12, sl3E01, sl3E02, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      rw [hU1_inv, hU2_inv, hU1_f, hU2_f]
      apply Subtype.ext; simp only [sl3_val_mul]; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [sl3E12, sl3E01, sl3E02, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    rw [h0, sl3E02_zero] at hU_comm
    have hE02_1 : sl3E02 p 1 = 1 := β.injective (by
      rw [← hcomm_orig, map_mul, map_mul, map_mul, map_inv, map_inv, map_one]; exact hU_comm)
    have := congr_fun (congr_fun (congr_arg Subtype.val hE02_1) 0) 2; simp [sl3E02] at this
  rw [h01_no12, mul_zero, sub_zero] at hcomm_ne1
  have hx1_ne : U1.1 0 1 ≠ 0 := left_ne_zero_of_mul hcomm_ne1
  have hy2_ne : U2.1 1 2 ≠ 0 := right_ne_zero_of_mul hcomm_ne1
  -- Also U2.1 0 1 = 0 because d2 fixes E12(1) and inverts E01(1), so β(d2) ∈ T3 fixes U2 and inverts U1!
  -- Wait: β(d2) ∈ T3 has diagonal (a, b, c) with a/b = -1 (inverts U1 since x1 ≠ 0) and b/c = 1 (fixes U2 since y2 ≠ 0)!
  -- Therefore a/b = -1 ≠ 1 kills U2.1 0 1!!
  have hU2_01 : U2.1 0 1 = 0 := by
    have hd2_E01 : d2 * sl3E01 p 1 * d2⁻¹ = (sl3E01 p 1)⁻¹ := by
      have hinv : d2⁻¹ = d2 := inv_eq_of_mul_eq_one_left (by rwa [← sq])
      have h1 : (sl3E01 p 1)⁻¹ = sl3E01 p (-1) := inv_eq_of_mul_eq_one_left (by rw [sl3E01_mul, neg_add_cancel, sl3E01_zero])
      rw [hinv, h1]; apply Subtype.ext; simp only [sl3_val_mul]; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [d2, sl3E01, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    have hd2_E12 : d2 * sl3E12 p 1 * d2⁻¹ = sl3E12 p 1 := by
      have hinv : d2⁻¹ = d2 := inv_eq_of_mul_eq_one_left (by rwa [← sq])
      rw [hinv]; apply Subtype.ext; simp only [sl3_val_mul]; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [d2, sl3E12, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    set D := β d2
    have hD_T3 : D ∈ T3 := (hβT d2).mp hd2_T3
    have hD_inv_T3 : D⁻¹ ∈ T3 := T3.inv_mem hD_T3
    rcases hD_T3 with ⟨d01, d02, d10, d12, d20, d21⟩
    rcases hD_inv_T3 with ⟨i01, i02, i10, i12, i20, i21⟩
    have hD_U1 : D * U1 * D⁻¹ = U1⁻¹ := by
      dsimp only [D, U1]; rw [← map_inv, ← map_mul, ← map_mul, hd2_E01, map_inv]
    have hD_U2 : D * U2 * D⁻¹ = U2 := by
      dsimp only [D, U2]; rw [← map_inv, ← map_mul, ← map_mul, hd2_E12]
    have hU1_inv01 : U1⁻¹.1 0 1 = -U1.1 0 1 := by
      have hm := congr_fun (congr_fun (congr_arg Subtype.val (mul_inv_cancel U1)) 0) 1
      have hU1_U : U1 ∈ UT3 := hβ01_U
      have hU1_inv_U : U1⁻¹ ∈ UT3 := UT3.inv_mem hU1_U
      rcases hU1_U with ⟨a00, a11, a22, a10, a20, a21⟩
      rcases hU1_inv_U with ⟨b00, b11, b22, b10, b20, b21⟩
      simp only [sl3_val_mul, sl3_val_one] at hm
      simp [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, a00, a11, a22, a10, a20, a21, b00, b11, b22, b10, b20, b21] at hm
      linear_combination hm
    have hratio : D.1 0 0 * D⁻¹.1 1 1 = -1 := by
      have hm := congr_fun (congr_fun (congr_arg Subtype.val hD_U1) 0) 1
      simp only [sl3_val_mul] at hm
      simp [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, d01, d02, d10, d12, d20, d21, i01, i02, i10, i12, i20, i21, hU1_inv01] at hm
      exact mul_right_cancel₀ hx1_ne (by linear_combination hm)
    have hm2 := congr_fun (congr_fun (congr_arg Subtype.val hD_U2) 0) 1
    simp only [sl3_val_mul] at hm2
    simp [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, d01, d02, d10, d12, d20, d21, i01, i02, i10, i12, i20, i21] at hm2
    have hm2' : (D.1 0 0 * D⁻¹.1 1 1) * U2.1 0 1 = U2.1 0 1 := by linear_combination hm2
    rw [hratio] at hm2'
    exact (mul_eq_zero.mp (by linear_combination -hm2' : (2 : ZMod p) * U2.1 0 1 = 0)).resolve_left h2ne0
  -- Choose D0 ∈ T3 conjugating U1 0 1 ↦ 1 and U2 1 2 ↦ 1 (possible because cube map on (ZMod p)ˣ is bijective since p - 1 = 2^a)!
  have hcube_surj : Function.Surjective (fun u : (ZMod p)ˣ => u ^ 3) := by
    have hinj : Function.Injective (fun u : (ZMod p)ˣ => u ^ 3) := fun u v huv => by
      dsimp only at huv
      have h3 : (u * v⁻¹) ^ 3 = 1 := by rw [mul_pow, inv_pow, huv, mul_inv_cancel]
      have h2a : (u * v⁻¹) ^ (2 ^ a) = 1 := by
        have hc : Fintype.card (ZMod p)ˣ = 2 ^ a := by rw [Fintype.card_units, ZMod.card, hp]
        rw [← hc]; exact pow_card_eq_one
      have hcop : Nat.Coprime 3 (2 ^ a) := (by decide : Nat.Coprime 3 2).pow_right a
      have h1 : u * v⁻¹ = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h3) (orderOf_dvd_of_pow_eq_one h2a)))
      calc u = (u * v⁻¹) * v := by group
        _ = v := by rw [h1, one_mul]
    exact Finite.injective_iff_surjective.mp hinj
  let ux : (ZMod p)ˣ := Units.mk0 (U1.1 0 1) hx1_ne
  let uy : (ZMod p)ˣ := Units.mk0 (U2.1 1 2) hy2_ne
  -- Want D0 = diag(r, s, (r*s)⁻¹) with (r / s) * ux = 1 and (s / (r*s)⁻¹) * uy = 1, i.e., r/s = ux⁻¹, r*s^2 = uy⁻¹ ⇒ s^3 = ux * uy⁻¹!
  obtain ⟨s, hs⟩ := hcube_surj (ux * uy⁻¹)
  let r : (ZMod p)ˣ := s * ux⁻¹
  let D0 : SL(3, ZMod p) := ⟨Matrix.diagonal ![(r : ZMod p), (s : ZMod p), (((r * s)⁻¹ : (ZMod p)ˣ) : ZMod p)], by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    change (r : ZMod p) * (s : ZMod p) * (((r * s)⁻¹ : (ZMod p)ˣ) : ZMod p) = 1
    rw [← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
  have hD0_val : D0.1 = Matrix.diagonal ![(r : ZMod p), (s : ZMod p), (((r * s)⁻¹ : (ZMod p)ˣ) : ZMod p)] := rfl
  have hD0_T3 : D0 ∈ T3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hD0_val]; simp only [Matrix.diagonal_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide])
  let β1 : MulAut (SL(3, ZMod p)) := β.trans (MulAut.conj D0)
  have hβ1_UT : ∀ U, U ∈ UT3 ↔ β1 U ∈ UT3 := fun U => by
    change U ∈ UT3 ↔ D0 * β U * D0⁻¹ ∈ UT3
    rw [hβU U]
    exact ⟨hT3_norm_UT3 D0 hD0_T3 _, fun h => by
      have : β U = D0⁻¹ * (D0 * β U * D0⁻¹) * (D0⁻¹)⁻¹ := by group
      rw [this]; exact hT3_norm_UT3 D0⁻¹ (T3.inv_mem hD0_T3) _ h⟩
  have hβ1_T3 : ∀ D, D ∈ T3 ↔ β1 D ∈ T3 := fun D => by
    change D ∈ T3 ↔ D0 * β D * D0⁻¹ ∈ T3
    rw [hβT D]
    exact ⟨fun h => T3.mul_mem (T3.mul_mem hD0_T3 h) (T3.inv_mem hD0_T3), fun h => by
      have : β D = D0⁻¹ * (D0 * β D * D0⁻¹) * D0 := by group
      rw [this]; exact T3.mul_mem (T3.mul_mem (T3.inv_mem hD0_T3) h) hD0_T3⟩
  -- Check β1 (E01 1) has (0,1)=1, (1,2)=0; and β1 (E12 1) has (0,1)=0, (1,2)=1!
  have hD0_inv_val : D0⁻¹.1 = Matrix.diagonal ![((r⁻¹ : (ZMod p)ˣ) : ZMod p), ((s⁻¹ : (ZMod p)ˣ) : ZMod p), ((r * s : (ZMod p)ˣ) : ZMod p)] := by
    have hinv : D0⁻¹ = ⟨Matrix.diagonal ![((r⁻¹ : (ZMod p)ˣ) : ZMod p), ((s⁻¹ : (ZMod p)ˣ) : ZMod p), ((r * s : (ZMod p)ˣ) : ZMod p)], by
        rw [Matrix.det_diagonal, Fin.prod_univ_three]
        change ((r⁻¹ : (ZMod p)ˣ) : ZMod p) * ((s⁻¹ : (ZMod p)ˣ) : ZMod p) * ((r * s : (ZMod p)ˣ) : ZMod p) = 1
        rw [← Units.val_mul, ← Units.val_mul, show r⁻¹ * s⁻¹ * (r * s) = 1 by rw [mul_comm r s, ← mul_inv_rev, inv_mul_cancel], Units.val_one]⟩ := by
      apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
      change (Matrix.diagonal ![((r⁻¹ : (ZMod p)ˣ) : ZMod p), ((s⁻¹ : (ZMod p)ˣ) : ZMod p), ((r * s : (ZMod p)ˣ) : ZMod p)]) * D0.1 = 1
      rw [hD0_val]; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.one_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          ↓reduceIte, zero_ne_one, one_ne_zero, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, mul_zero, zero_mul, add_zero, zero_add,
          ← Units.val_mul, inv_mul_cancel, mul_inv_cancel, Units.val_one]
    exact congr_arg Subtype.val hinv
  have hβ1_01_vals : (β1 (sl3E01 p 1)).1 0 1 = 1 ∧ (β1 (sl3E01 p 1)).1 1 2 = 0 := by
    change (D0 * U1 * D0⁻¹).1 0 1 = 1 ∧ (D0 * U1 * D0⁻¹).1 1 2 = 0
    simp only [sl3_val_mul, hD0_val, hD0_inv_val]
    constructor
    · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ↓reduceIte, zero_ne_one, one_ne_zero, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, mul_zero, zero_mul, add_zero, zero_add]
      change ((r : (ZMod p)ˣ) : ZMod p) * (ux : ZMod p) * ((s⁻¹ : (ZMod p)ˣ) : ZMod p) = 1
      rw [← Units.val_mul, ← Units.val_mul]
      have hr1 : r * ux * s⁻¹ = 1 := by dsimp only [r]; group
      rw [hr1, Units.val_one]
    · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ↓reduceIte, zero_ne_one, one_ne_zero, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, mul_zero, zero_mul, add_zero, zero_add, h01_no12]
  have hβ1_12_vals : (β1 (sl3E12 p 1)).1 0 1 = 0 ∧ (β1 (sl3E12 p 1)).1 1 2 = 1 := by
    change (D0 * U2 * D0⁻¹).1 0 1 = 0 ∧ (D0 * U2 * D0⁻¹).1 1 2 = 1
    simp only [sl3_val_mul, hD0_val, hD0_inv_val]
    constructor
    · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ↓reduceIte, zero_ne_one, one_ne_zero, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, mul_zero, zero_mul, add_zero, zero_add, hU2_01]
    · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ↓reduceIte, zero_ne_one, one_ne_zero, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, mul_zero, zero_mul, add_zero, zero_add]
      change ((s : (ZMod p)ˣ) : ZMod p) * (uy : ZMod p) * ((r * s : (ZMod p)ˣ) : ZMod p) = 1
      rw [← Units.val_mul, ← Units.val_mul]
      have h1 : s * uy * (r * s) = 1 := by
        dsimp only [r]; dsimp only at hs
        calc s * uy * (s * ux⁻¹ * s) = s ^ 3 * (ux⁻¹ * uy) := by rw [pow_three]; ac_rfl
          _ = (ux * uy⁻¹) * (ux⁻¹ * uy) := by rw [hs]
          _ = (ux * ux⁻¹) * (uy⁻¹ * uy) := by ac_rfl
          _ = 1 := by rw [mul_inv_cancel, inv_mul_cancel, mul_one]
      rw [h1, Units.val_one]
  -- Now β1 fixes EVERY D ∈ T3 (since D is determined uniquely by its eigenvalues on E01(1) and E12(1) mod Z(UT3))!
  have hβ1_fix_T3 : ∀ D ∈ T3, β1 D = D := by
    intro D hD
    have hD' := (hβ1_T3 D).mp hD
    rcases hD with ⟨a01, a02, a10, a12, a20, a21⟩
    rcases hD' with ⟨b01, b02, b10, b12, b20, b21⟩
    have hD_inv := T3.inv_mem ⟨a01, a02, a10, a12, a20, a21⟩
    have hD'_inv := T3.inv_mem ⟨b01, b02, b10, b12, b20, b21⟩
    -- Compare D * E01(1) * D⁻¹ = E01(D 0 0 * D⁻¹ 1 1) under β1!
    have hconj01 : ∀ (X : SL(3, ZMod p)) (hX : X ∈ T3) (W : SL(3, ZMod p)),
        (X * W * X⁻¹).1 0 1 = X.1 0 0 * W.1 0 1 * X⁻¹.1 1 1 ∧
        (X * W * X⁻¹).1 1 2 = X.1 1 1 * W.1 1 2 * X⁻¹.1 2 2 := fun X hX W => by
      rcases hX with ⟨x01, x02, x10, x12, x20, x21⟩
      rcases T3.inv_mem ⟨x01, x02, x10, x12, x20, x21⟩ with ⟨y01, y02, y10, y12, y20, y21⟩
      constructor <;> (simp only [sl3_val_mul]; simp [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, x01, x02, x10, x12, x20, x21, y01, y02, y10, y12, y20, y21])
    have hpow01 : ∀ n : ℕ, (β1 (sl3E01 p (n : ZMod p))).1 0 1 = (n : ZMod p) := fun n => by
      have h1 : sl3E01 p (n : ZMod p) = (sl3E01 p 1) ^ n := by
        induction n with
        | zero => simp [sl3E01_zero]
        | succ n ih => rw [pow_succ, ← ih, sl3E01_mul, Nat.cast_succ]
      rw [h1, map_pow]
      have hU_pow : ∀ k : ℕ, ∀ W ∈ UT3, (W ^ k).1 0 1 = (k : ZMod p) * W.1 0 1 := fun k W hW => by
        induction k with
        | zero => simp
        | succ k ih =>
          have hWk : W ^ k ∈ UT3 := UT3.pow_mem hW k
          rw [pow_succ, sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three,
            hWk.1, hW.2.1, hW.2.2.2.2.2, ih]
          push_cast; ring
      rw [hU_pow n _ ((hβ1_UT _).mp hE01_U), hβ1_01_vals.1, mul_one]
    have hpow12 : ∀ n : ℕ, (β1 (sl3E12 p (n : ZMod p))).1 1 2 = (n : ZMod p) := fun n => by
      have h1 : sl3E12 p (n : ZMod p) = (sl3E12 p 1) ^ n := by
        induction n with
        | zero => simp [sl3E12_zero]
        | succ n ih => rw [pow_succ, ← ih, sl3E12_mul, Nat.cast_succ]
      rw [h1, map_pow]
      have hU_pow : ∀ k : ℕ, ∀ W ∈ UT3, (W ^ k).1 1 2 = (k : ZMod p) * W.1 1 2 := fun k W hW => by
        induction k with
        | zero => simp
        | succ k ih =>
          have hWk : W ^ k ∈ UT3 := UT3.pow_mem hW k
          rw [pow_succ, sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three,
            hWk.2.2.2.1, hWk.2.1, hW.2.2.1, ih]
          push_cast; ring
      rw [hU_pow n _ ((hβ1_UT _).mp hE12_U), hβ1_12_vals.2, mul_one]
    have hDE01 : D * sl3E01 p 1 * D⁻¹ = sl3E01 p (D.1 0 0 * D⁻¹.1 1 1) := by
      apply Subtype.ext; simp only [sl3_val_mul]; ext i j
      have hmul := congr_arg Subtype.val (mul_inv_cancel D)
      simp only [sl3_val_mul, sl3_val_one] at hmul
      have h00 : D.1 0 0 * D⁻¹.1 0 0 = 1 := by have := congr_fun (congr_fun hmul 0) 0; simpa [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, a01, a02, hD_inv.2.2.1, hD_inv.2.2.2.2.1] using this
      have h11 : D.1 1 1 * D⁻¹.1 1 1 = 1 := by have := congr_fun (congr_fun hmul 1) 1; simpa [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, a10, a12, hD_inv.1, hD_inv.2.2.2.2.2] using this
      have h22 : D.1 2 2 * D⁻¹.1 2 2 = 1 := by have := congr_fun (congr_fun hmul 2) 2; simpa [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, a20, a21, hD_inv.2.1, hD_inv.2.2.2.1] using this
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [-Matrix.SpecialLinearGroup.coe_inv, sl3E01, Matrix.mul_apply, Fin.sum_univ_three, a01, a02, a10, a12, a20, a21,
          hD_inv.1, hD_inv.2.1, hD_inv.2.2.1, hD_inv.2.2.2.1, hD_inv.2.2.2.2.1, hD_inv.2.2.2.2.2, h00, h11, h22]
    have hDE12 : D * sl3E12 p 1 * D⁻¹ = sl3E12 p (D.1 1 1 * D⁻¹.1 2 2) := by
      apply Subtype.ext; simp only [sl3_val_mul]; ext i j
      have hmul := congr_arg Subtype.val (mul_inv_cancel D)
      simp only [sl3_val_mul, sl3_val_one] at hmul
      have h00 : D.1 0 0 * D⁻¹.1 0 0 = 1 := by have := congr_fun (congr_fun hmul 0) 0; simpa [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, a01, a02, hD_inv.2.2.1, hD_inv.2.2.2.2.1] using this
      have h11 : D.1 1 1 * D⁻¹.1 1 1 = 1 := by have := congr_fun (congr_fun hmul 1) 1; simpa [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, a10, a12, hD_inv.1, hD_inv.2.2.2.2.2] using this
      have h22 : D.1 2 2 * D⁻¹.1 2 2 = 1 := by have := congr_fun (congr_fun hmul 2) 2; simpa [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, a20, a21, hD_inv.2.1, hD_inv.2.2.2.1] using this
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [-Matrix.SpecialLinearGroup.coe_inv, sl3E12, Matrix.mul_apply, Fin.sum_univ_three, a01, a02, a10, a12, a20, a21,
          hD_inv.1, hD_inv.2.1, hD_inv.2.2.1, hD_inv.2.2.2.1, hD_inv.2.2.2.2.1, hD_inv.2.2.2.2.2, h00, h11, h22]
    have hr01 : (β1 D).1 0 0 * (β1 D)⁻¹.1 1 1 = D.1 0 0 * D⁻¹.1 1 1 := by
      have h1 := congr_fun (congr_fun (congr_arg Subtype.val (congr_arg β1 hDE01)) 0) 1
      rw [map_mul, map_mul, map_inv, (hconj01 (β1 D) ⟨b01, b02, b10, b12, b20, b21⟩ _).1, hβ1_01_vals.1, mul_one] at h1
      rw [← ZMod.natCast_zmod_val (D.1 0 0 * D⁻¹.1 1 1), hpow01, ZMod.natCast_zmod_val] at h1
      exact h1
    have hr12 : (β1 D).1 1 1 * (β1 D)⁻¹.1 2 2 = D.1 1 1 * D⁻¹.1 2 2 := by
      have h1 := congr_fun (congr_fun (congr_arg Subtype.val (congr_arg β1 hDE12)) 1) 2
      rw [map_mul, map_mul, map_inv, (hconj01 (β1 D) ⟨b01, b02, b10, b12, b20, b21⟩ _).2, hβ1_12_vals.2, mul_one] at h1
      rw [← ZMod.natCast_zmod_val (D.1 1 1 * D⁻¹.1 2 2), hpow12, ZMod.natCast_zmod_val] at h1
      exact h1
    -- Since D⁻¹ * β1 D ∈ T3 has equal diagonal entries (a0/a1 = 1 and a1/a2 = 1), it lies in Z(SL_3(p)) = ⊥!
    have hdiff_cent : D⁻¹ * β1 D ∈ Subgroup.center (SL(3, ZMod p)) := by
      have hmemT := T3.mul_mem hD_inv ⟨b01, b02, b10, b12, b20, b21⟩
      have hq01 : (D⁻¹ * β1 D).1 0 0 = (D⁻¹ * β1 D).1 1 1 := by
        have hDmul := congr_arg Subtype.val (mul_inv_cancel D)
        have hBmul := congr_arg Subtype.val (mul_inv_cancel (β1 D))
        simp only [sl3_val_mul, sl3_val_one] at hDmul hBmul
        have hd0 : D.1 0 0 * D⁻¹.1 0 0 = 1 := by have := congr_fun (congr_fun hDmul 0) 0; simpa [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, a01, a02, hD_inv.2.2.1, hD_inv.2.2.2.2.1] using this
        have hd1 : D.1 1 1 * D⁻¹.1 1 1 = 1 := by have := congr_fun (congr_fun hDmul 1) 1; simpa [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, a10, a12, hD_inv.1, hD_inv.2.2.2.2.2] using this
        have hb1 : (β1 D).1 1 1 * (β1 D)⁻¹.1 1 1 = 1 := by have := congr_fun (congr_fun hBmul 1) 1; simpa [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, b10, b12, hD'_inv.1, hD'_inv.2.2.2.2.2] using this
        simp only [sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three,
          hD_inv.1, hD_inv.2.1, hD_inv.2.2.1, hD_inv.2.2.2.1, hD_inv.2.2.2.2.1, hD_inv.2.2.2.2.2,
          b01, b02, b10, b12, b20, b21, mul_zero, zero_mul, add_zero, zero_add]
        have h0ne : D.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd0
        have hb1ne : (β1 D)⁻¹.1 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hb1
        apply mul_left_cancel₀ h0ne; apply mul_right_cancel₀ hb1ne
        calc D.1 0 0 * (D⁻¹.1 0 0 * (β1 D).1 0 0) * (β1 D)⁻¹.1 1 1
            = (D.1 0 0 * D⁻¹.1 0 0) * ((β1 D).1 0 0 * (β1 D)⁻¹.1 1 1) := by ring
          _ = 1 * (D.1 0 0 * D⁻¹.1 1 1) := by rw [hd0, hr01]
          _ = D.1 0 0 * (D⁻¹.1 1 1 * ((β1 D).1 1 1 * (β1 D)⁻¹.1 1 1)) := by rw [hb1]; ring
          _ = D.1 0 0 * (D⁻¹.1 1 1 * (β1 D).1 1 1) * (β1 D)⁻¹.1 1 1 := by ring
      have hq12 : (D⁻¹ * β1 D).1 1 1 = (D⁻¹ * β1 D).1 2 2 := by
        have hDmul := congr_arg Subtype.val (mul_inv_cancel D)
        have hBmul := congr_arg Subtype.val (mul_inv_cancel (β1 D))
        simp only [sl3_val_mul, sl3_val_one] at hDmul hBmul
        have hd1 : D.1 1 1 * D⁻¹.1 1 1 = 1 := by have := congr_fun (congr_fun hDmul 1) 1; simpa [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, a10, a12, hD_inv.1, hD_inv.2.2.2.2.2] using this
        have hb2 : (β1 D).1 2 2 * (β1 D)⁻¹.1 2 2 = 1 := by have := congr_fun (congr_fun hBmul 2) 2; simpa [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, b20, b21, hD'_inv.2.1, hD'_inv.2.2.2.1] using this
        simp only [sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three,
          hD_inv.1, hD_inv.2.1, hD_inv.2.2.1, hD_inv.2.2.2.1, hD_inv.2.2.2.2.1, hD_inv.2.2.2.2.2,
          b01, b02, b10, b12, b20, b21, mul_zero, zero_mul, add_zero, zero_add]
        have h1ne : D.1 1 1 ≠ 0 := left_ne_zero_of_mul_eq_one hd1
        have hb2ne : (β1 D)⁻¹.1 2 2 ≠ 0 := right_ne_zero_of_mul_eq_one hb2
        apply mul_left_cancel₀ h1ne; apply mul_right_cancel₀ hb2ne
        calc D.1 1 1 * (D⁻¹.1 1 1 * (β1 D).1 1 1) * (β1 D)⁻¹.1 2 2
            = (D.1 1 1 * D⁻¹.1 1 1) * ((β1 D).1 1 1 * (β1 D)⁻¹.1 2 2) := by ring
          _ = 1 * (D.1 1 1 * D⁻¹.1 2 2) := by rw [hd1, hr12]
          _ = D.1 1 1 * (D⁻¹.1 2 2 * ((β1 D).1 2 2 * (β1 D)⁻¹.1 2 2)) := by rw [hb2]; ring
          _ = D.1 1 1 * (D⁻¹.1 2 2 * (β1 D).1 2 2) * (β1 D)⁻¹.1 2 2 := by ring
      rw [Subgroup.mem_center_iff]; intro X; apply Subtype.ext; set Q := D⁻¹ * β1 D
      simp only [sl3_val_mul]; ext i j
      rcases hmemT with ⟨c01, c02, c10, c12, c20, c21⟩
      change Q.1 0 1 = 0 at c01; change Q.1 0 2 = 0 at c02; change Q.1 1 0 = 0 at c10
      change Q.1 1 2 = 0 at c12; change Q.1 2 0 = 0 at c20; change Q.1 2 1 = 0 at c21
      change Q.1 0 0 = Q.1 1 1 at hq01; change Q.1 1 1 = Q.1 2 2 at hq12
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, c01, c02, c10, c12, c20, c21, ← hq01, ← hq12, mul_comm]
    rw [sl3_center_bot_of_fermat p a hp, Subgroup.mem_bot] at hdiff_cent
    exact (eq_of_inv_mul_eq_one hdiff_cent).symm
  -- Now β1 fixes E01(1) and E12(1) EXACTLY (conjugate by d1: fixes E02, inverts E01 and E12)!
  have hβ1_fix_E01 : β1 (sl3E01 p 1) = sl3E01 p 1 := by
    have hd1_inv : d1⁻¹ = d1 := inv_eq_of_mul_eq_one_left (by rwa [← sq])
    have hd1_01 : d1 * sl3E01 p 1 * d1⁻¹ = (sl3E01 p 1)⁻¹ := by
      have h1 : (sl3E01 p 1)⁻¹ = sl3E01 p (-1) := inv_eq_of_mul_eq_one_left (by rw [sl3E01_mul, neg_add_cancel, sl3E01_zero])
      rw [hd1_inv, h1]; apply Subtype.ext; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [d1, sl3E01, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    set W := β1 (sl3E01 p 1)
    have hW_U : W ∈ UT3 := (hβ1_UT _).mp hE01_U
    have hconj : d1 * W * d1⁻¹ = W⁻¹ := by
      rw [← hβ1_fix_T3 d1 hd1_T3]; dsimp only [W]; rw [← map_inv, ← map_mul, ← map_mul, hd1_01, map_inv]
    have hW_inv : W⁻¹ = sl3E02 p (-W.1 0 2) * sl3E01 p (-1) := by
      apply inv_eq_of_mul_eq_one_left; apply Subtype.ext; ext i j
      rcases hW_U with ⟨w00, w11, w22, w10, w20, w21⟩
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [sl3E02, sl3E01, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, w00, w11, w22, w10, w20, w21,
          hβ1_01_vals.1, hβ1_01_vals.2]
    have h02 : W.1 0 2 = 0 := by
      have hm := congr_fun (congr_fun (congr_arg Subtype.val hconj) 0) 2
      rw [hd1_inv, hW_inv] at hm
      simp [d1, sl3E02, sl3E01, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at hm
      exact (mul_eq_zero.mp (by linear_combination hm : (2 : ZMod p) * W.1 0 2 = 0)).resolve_left h2ne0
    apply Subtype.ext; ext i j
    rcases hW_U with ⟨w00, w11, w22, w10, w20, w21⟩
    rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
      simp [sl3E01, w00, w11, w22, w10, w20, w21, hβ1_01_vals.1, hβ1_01_vals.2, h02]
  have hβ1_fix_E12 : β1 (sl3E12 p 1) = sl3E12 p 1 := by
    have hd1_inv : d1⁻¹ = d1 := inv_eq_of_mul_eq_one_left (by rwa [← sq])
    have hd1_12 : d1 * sl3E12 p 1 * d1⁻¹ = (sl3E12 p 1)⁻¹ := by
      have h1 : (sl3E12 p 1)⁻¹ = sl3E12 p (-1) := inv_eq_of_mul_eq_one_left (by rw [sl3E12_mul, neg_add_cancel, sl3E12_zero])
      rw [hd1_inv, h1]; apply Subtype.ext; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [d1, sl3E12, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    set W := β1 (sl3E12 p 1)
    have hW_U : W ∈ UT3 := (hβ1_UT _).mp hE12_U
    have hconj : d1 * W * d1⁻¹ = W⁻¹ := by
      rw [← hβ1_fix_T3 d1 hd1_T3]; dsimp only [W]; rw [← map_inv, ← map_mul, ← map_mul, hd1_12, map_inv]
    have hW_inv : W⁻¹ = sl3E02 p (-W.1 0 2) * sl3E12 p (-1) := by
      apply inv_eq_of_mul_eq_one_left; apply Subtype.ext; ext i j
      rcases hW_U with ⟨w00, w11, w22, w10, w20, w21⟩
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [sl3E02, sl3E12, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, w00, w11, w22, w10, w20, w21,
          hβ1_12_vals.1, hβ1_12_vals.2]
    have h02 : W.1 0 2 = 0 := by
      have hm := congr_fun (congr_fun (congr_arg Subtype.val hconj) 0) 2
      rw [hd1_inv, hW_inv] at hm
      simp [d1, sl3E02, sl3E12, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at hm
      exact (mul_eq_zero.mp (by linear_combination hm : (2 : ZMod p) * W.1 0 2 = 0)).resolve_left h2ne0
    apply Subtype.ext; ext i j
    rcases hW_U with ⟨w00, w11, w22, w10, w20, w21⟩
    rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
      simp [sl3E12, w00, w11, w22, w10, w20, w21, hβ1_12_vals.1, hβ1_12_vals.2, h02]
  -- Now β1 fixes E10(1) and E21(1) via s1 = E01(1) * E10(-1) * E01(1) and 1 - μ = 0!
  have hβ1_fix_E10 : β1 (sl3E10 p 1) = sl3E10 p 1 := by
    let s1 : SL(3, ZMod p) := ⟨Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
    have hs1_eq : s1 = sl3E01 p 1 * sl3E10 p (-1) * sl3E01 p 1 := by
      apply Subtype.ext; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [s1, sl3E01, sl3E10, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    have hs1_conj_01 : s1 * sl3E01 p 1 * s1⁻¹ = sl3E10 p (-1) := by
      have hs1_inv : s1⁻¹ = ⟨Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩ := by
        apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
        change Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] * s1.1 = 1
        ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [s1, Matrix.mul_apply, Fin.sum_univ_three]
      rw [hs1_inv]; apply Subtype.ext
      change s1.1 * (sl3E01 p 1).1 * Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] = (sl3E10 p (-1)).1
      ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [s1, sl3E01, sl3E10, Matrix.mul_apply, Fin.sum_univ_three]
    -- s1 normalizes T3 (swapping 0 ↔ 1), so β1 s1 also swaps 0 ↔ 1 on T3!
    -- Specifically: s1 * d1 * s1⁻¹ = d2 and s1 * d2 * s1⁻¹ = d1!
    have hs1_d1 : s1 * d1 = d2 * s1 := by
      apply Subtype.ext; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [s1, d1, d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    have hs1_d2 : s1 * d2 = d1 * s1 := by
      apply Subtype.ext; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [s1, d1, d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    set S1 := β1 s1
    have hS1_d1 : S1 * d1 = d2 * S1 := by
      dsimp only [S1]; rw [← hβ1_fix_T3 d1 hd1_T3, ← hβ1_fix_T3 d2 hd2_T3, ← map_mul, ← map_mul, hs1_d1]
    have hS1_d2 : S1 * d2 = d1 * S1 := by
      dsimp only [S1]; rw [← hβ1_fix_T3 d1 hd1_T3, ← hβ1_fix_T3 d2 hd2_T3, ← map_mul, ← map_mul, hs1_d2]
    have hS1_form : S1.1 0 0 = 0 ∧ S1.1 0 2 = 0 ∧ S1.1 1 1 = 0 ∧ S1.1 1 2 = 0 ∧ S1.1 2 0 = 0 ∧ S1.1 2 1 = 0 := by
      have hc1 := congr_arg Subtype.val hS1_d1
      have hc2 := congr_arg Subtype.val hS1_d2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have := congr_fun (congr_fun hc1 0) 0; simp [d1, d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
        exact (mul_eq_zero.mp (by linear_combination -this : (2 : ZMod p) * S1.1 0 0 = 0)).resolve_left h2ne0
      · have := congr_fun (congr_fun hc1 0) 2; simp [d1, d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
        exact (mul_eq_zero.mp (by linear_combination -this : (2 : ZMod p) * S1.1 0 2 = 0)).resolve_left h2ne0
      · have := congr_fun (congr_fun hc1 1) 1; simp [d1, d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
        exact (mul_eq_zero.mp (by linear_combination this : (2 : ZMod p) * S1.1 1 1 = 0)).resolve_left h2ne0
      · have := congr_fun (congr_fun hc2 1) 2; simp [d1, d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
        exact (mul_eq_zero.mp (by linear_combination -this : (2 : ZMod p) * S1.1 1 2 = 0)).resolve_left h2ne0
      · have := congr_fun (congr_fun hc2 2) 0; simp [d1, d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
        exact (mul_eq_zero.mp (by linear_combination this : (2 : ZMod p) * S1.1 2 0 = 0)).resolve_left h2ne0
      · have := congr_fun (congr_fun hc1 2) 1; simp [d1, d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
        exact (mul_eq_zero.mp (by linear_combination this : (2 : ZMod p) * S1.1 2 1 = 0)).resolve_left h2ne0
    -- Hence S1 * E01(1) * S1⁻¹ = E10(S1 1 0 * S1⁻¹ 0 1)!
    have hS1_det : -(S1.1 0 1 * S1.1 1 0 * S1.1 2 2) = 1 := by
      have := S1.2; rw [Matrix.det_fin_three, hS1_form.1, hS1_form.2.1, hS1_form.2.2.1, hS1_form.2.2.2.1,
        hS1_form.2.2.2.2.1, hS1_form.2.2.2.2.2] at this; linear_combination this
    have h01ne : S1.1 0 1 ≠ 0 := fun h => by rw [h, zero_mul, zero_mul, neg_zero] at hS1_det; exact zero_ne_one hS1_det
    have h10ne : S1.1 1 0 ≠ 0 := fun h => by rw [h, mul_zero, zero_mul, neg_zero] at hS1_det; exact zero_ne_one hS1_det
    have h22ne : S1.1 2 2 ≠ 0 := fun h => by rw [h, mul_zero, neg_zero] at hS1_det; exact zero_ne_one hS1_det
    have hS1_inv_val : S1⁻¹.1 = Matrix.of ![![0, (S1.1 1 0)⁻¹, 0], ![(S1.1 0 1)⁻¹, 0, 0], ![0, 0, (S1.1 2 2)⁻¹]] := by
      have hinv : S1⁻¹ = ⟨Matrix.of ![![0, (S1.1 1 0)⁻¹, 0], ![(S1.1 0 1)⁻¹, 0, 0], ![0, 0, (S1.1 2 2)⁻¹]], by
          rw [Matrix.det_fin_three]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, sub_zero, add_zero, zero_add, zero_sub]
          field_simp [h01ne, h10ne, h22ne]; linear_combination hS1_det⟩ := by
        apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
        change Matrix.of ![![0, (S1.1 1 0)⁻¹, 0], ![(S1.1 0 1)⁻¹, 0, 0], ![0, 0, (S1.1 2 2)⁻¹]] * S1.1 = 1
        ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hS1_form.1, hS1_form.2.1, hS1_form.2.2.1,
            hS1_form.2.2.2.1, hS1_form.2.2.2.2.1, hS1_form.2.2.2.2.2,
            inv_mul_cancel₀ h01ne, inv_mul_cancel₀ h10ne, inv_mul_cancel₀ h22ne]
      exact congr_arg Subtype.val hinv
    set μ := -(S1.1 1 0 * (S1.1 0 1)⁻¹)
    have hβ1_E10m : β1 (sl3E10 p (-1)) = sl3E10 p (-μ) := by
      rw [← hs1_conj_01, map_mul, map_mul, map_inv, hβ1_fix_E01]
      change S1 * sl3E01 p 1 * S1⁻¹ = _
      apply Subtype.ext; simp only [sl3_val_mul, hS1_inv_val]; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [sl3E01, sl3E10, Matrix.mul_apply, Fin.sum_univ_three, hS1_form.1, hS1_form.2.1, hS1_form.2.2.1,
          hS1_form.2.2.2.1, hS1_form.2.2.2.2.1, hS1_form.2.2.2.2.2,
          mul_inv_cancel₀ h01ne, mul_inv_cancel₀ h10ne, mul_inv_cancel₀ h22ne, μ]
    have hS1_eq : S1 = sl3E01 p 1 * sl3E10 p (-μ) * sl3E01 p 1 := by
      dsimp only [S1]; rw [hs1_eq, map_mul, map_mul, hβ1_fix_E01, hβ1_E10m]
    have hμ1 : μ = 1 := by
      have h00 := congr_fun (congr_fun (congr_arg Subtype.val hS1_eq) 0) 0
      rw [hS1_form.1] at h00
      simp [sl3E01, sl3E10, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at h00
      linear_combination h00
    rw [hμ1] at hβ1_E10m
    have hinv10 : sl3E10 p 1 = (sl3E10 p (-1))⁻¹ :=
      eq_inv_of_mul_eq_one_left (a := sl3E10 p 1) (b := sl3E10 p (-1))
        (by rw [sl3E10_mul, add_neg_cancel, sl3E10_zero])
    rw [hinv10, map_inv, hβ1_E10m]
  have hβ1_fix_E21 : β1 (sl3E21 p 1) = sl3E21 p 1 := by
    let s2 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]], by rw [Matrix.det_fin_three]; simp⟩
    have hs2_eq : s2 = sl3E12 p 1 * sl3E21 p (-1) * sl3E12 p 1 := by
      apply Subtype.ext; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [s2, sl3E12, sl3E21, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    have hs2_conj_12 : s2 * sl3E12 p 1 * s2⁻¹ = sl3E21 p (-1) := by
      have hs2_inv : s2⁻¹ = ⟨Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], by rw [Matrix.det_fin_three]; simp⟩ := by
        apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
        change Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] * s2.1 = 1
        ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [s2, Matrix.mul_apply, Fin.sum_univ_three]
      rw [hs2_inv]; apply Subtype.ext
      change s2.1 * (sl3E12 p 1).1 * Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] = (sl3E21 p (-1)).1
      ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [s2, sl3E12, sl3E21, Matrix.mul_apply, Fin.sum_univ_three]
    let d3 : SL(3, ZMod p) := ⟨Matrix.diagonal ![-1, -1, 1], by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩
    have hd3_T3 : d3 ∈ T3 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [d3]
    have hs2_d1 : s2 * d1 = d3 * s2 := by
      apply Subtype.ext; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [s2, d1, d3, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    have hs2_d2 : s2 * d2 = d2 * s2 := by
      apply Subtype.ext; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [s2, d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    set S2 := β1 s2
    have hS2_d1 : S2 * d1 = d3 * S2 := by
      dsimp only [S2]; rw [← hβ1_fix_T3 d1 hd1_T3, ← hβ1_fix_T3 d3 hd3_T3, ← map_mul, ← map_mul, hs2_d1]
    have hS2_d2 : S2 * d2 = d2 * S2 := by
      dsimp only [S2]; rw [← hβ1_fix_T3 d2 hd2_T3, ← map_mul, ← map_mul, hs2_d2]
    have hS2_form : S2.1 0 1 = 0 ∧ S2.1 0 2 = 0 ∧ S2.1 1 0 = 0 ∧ S2.1 1 1 = 0 ∧ S2.1 2 0 = 0 ∧ S2.1 2 2 = 0 := by
      have hc1 := congr_arg Subtype.val hS2_d1
      have hc2 := congr_arg Subtype.val hS2_d2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have := congr_fun (congr_fun hc2 0) 1; simp [d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
        exact (mul_eq_zero.mp (by linear_combination -this : (2 : ZMod p) * S2.1 0 1 = 0)).resolve_left h2ne0
      · have := congr_fun (congr_fun hc2 0) 2; simp [d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
        exact (mul_eq_zero.mp (by linear_combination -this : (2 : ZMod p) * S2.1 0 2 = 0)).resolve_left h2ne0
      · have := congr_fun (congr_fun hc2 1) 0; simp [d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
        exact (mul_eq_zero.mp (by linear_combination this : (2 : ZMod p) * S2.1 1 0 = 0)).resolve_left h2ne0
      · have := congr_fun (congr_fun hc1 1) 1; simp [d1, d3, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
        exact (mul_eq_zero.mp (by linear_combination this : (2 : ZMod p) * S2.1 1 1 = 0)).resolve_left h2ne0
      · have := congr_fun (congr_fun hc2 2) 0; simp [d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
        exact (mul_eq_zero.mp (by linear_combination this : (2 : ZMod p) * S2.1 2 0 = 0)).resolve_left h2ne0
      · have := congr_fun (congr_fun hc1 2) 2; simp [d1, d3, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
        exact (mul_eq_zero.mp (by linear_combination -this : (2 : ZMod p) * S2.1 2 2 = 0)).resolve_left h2ne0
    have hS2_det : -(S2.1 0 0 * S2.1 1 2 * S2.1 2 1) = 1 := by
      have := S2.2; rw [Matrix.det_fin_three, hS2_form.1, hS2_form.2.1, hS2_form.2.2.1, hS2_form.2.2.2.1,
        hS2_form.2.2.2.2.1, hS2_form.2.2.2.2.2] at this; linear_combination this
    have h00ne : S2.1 0 0 ≠ 0 := fun h => by rw [h, zero_mul, zero_mul, neg_zero] at hS2_det; exact zero_ne_one hS2_det
    have h12ne : S2.1 1 2 ≠ 0 := fun h => by rw [h, mul_zero, zero_mul, neg_zero] at hS2_det; exact zero_ne_one hS2_det
    have h21ne : S2.1 2 1 ≠ 0 := fun h => by rw [h, mul_zero, neg_zero] at hS2_det; exact zero_ne_one hS2_det
    have hS2_inv_val : S2⁻¹.1 = Matrix.of ![![(S2.1 0 0)⁻¹, 0, 0], ![0, 0, (S2.1 2 1)⁻¹], ![0, (S2.1 1 2)⁻¹, 0]] := by
      have hinv : S2⁻¹ = ⟨Matrix.of ![![(S2.1 0 0)⁻¹, 0, 0], ![0, 0, (S2.1 2 1)⁻¹], ![0, (S2.1 1 2)⁻¹, 0]], by
          rw [Matrix.det_fin_three]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, sub_zero, add_zero, zero_add, zero_sub]
          field_simp [h00ne, h12ne, h21ne]; linear_combination hS2_det⟩ := by
        apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
        change Matrix.of ![![(S2.1 0 0)⁻¹, 0, 0], ![0, 0, (S2.1 2 1)⁻¹], ![0, (S2.1 1 2)⁻¹, 0]] * S2.1 = 1
        ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hS2_form.1, hS2_form.2.1, hS2_form.2.2.1,
            hS2_form.2.2.2.1, hS2_form.2.2.2.2.1, hS2_form.2.2.2.2.2,
            inv_mul_cancel₀ h00ne, inv_mul_cancel₀ h12ne, inv_mul_cancel₀ h21ne]
      exact congr_arg Subtype.val hinv
    set μ := -(S2.1 2 1 * (S2.1 1 2)⁻¹)
    have hβ1_E21m : β1 (sl3E21 p (-1)) = sl3E21 p (-μ) := by
      rw [← hs2_conj_12, map_mul, map_mul, map_inv, hβ1_fix_E12]
      change S2 * sl3E12 p 1 * S2⁻¹ = _
      apply Subtype.ext; simp only [sl3_val_mul, hS2_inv_val]; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [sl3E12, sl3E21, Matrix.mul_apply, Fin.sum_univ_three, hS2_form.1, hS2_form.2.1, hS2_form.2.2.1,
          hS2_form.2.2.2.1, hS2_form.2.2.2.2.1, hS2_form.2.2.2.2.2,
          mul_inv_cancel₀ h00ne, mul_inv_cancel₀ h12ne, mul_inv_cancel₀ h21ne, μ]
    have hS2_eq : S2 = sl3E12 p 1 * sl3E21 p (-μ) * sl3E12 p 1 := by
      dsimp only [S2]; rw [hs2_eq, map_mul, map_mul, hβ1_fix_E12, hβ1_E21m]
    have hμ1 : μ = 1 := by
      have h11 := congr_fun (congr_fun (congr_arg Subtype.val hS2_eq) 1) 1
      rw [hS2_form.2.2.2.1] at h11
      simp [sl3E12, sl3E21, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at h11
      linear_combination h11
    rw [hμ1] at hβ1_E21m
    have hinv21 : sl3E21 p 1 = (sl3E21 p (-1))⁻¹ :=
      eq_inv_of_mul_eq_one_left (a := sl3E21 p 1) (b := sl3E21 p (-1))
        (by rw [sl3E21_mul, add_neg_cancel, sl3E21_zero])
    rw [hinv21, map_inv, hβ1_E21m]
  -- Since β1 fixes all 4 generators of SL(3, ZMod p), β1 = 1, hence β = MulAut.conj D0⁻¹!
  have hβ1_eq1 : β1 = 1 := by
    apply MulEquiv.ext; intro X
    have hX_mem : X ∈ Subgroup.closure ({sl3E01 p 1, sl3E12 p 1, sl3E10 p 1, sl3E21 p 1} : Set (SL(3, ZMod p))) :=
      (sl3_eq_closure_four_transv p).symm ▸ Subgroup.mem_top X
    induction hX_mem using Subgroup.closure_induction with
    | mem Y hY =>
      rcases hY with rfl | rfl | rfl | rfl
      · exact hβ1_fix_E01
      · exact hβ1_fix_E12
      · exact hβ1_fix_E10
      · exact hβ1_fix_E21
    | one => exact map_one β1
    | mul A B _ _ ihA ihB => rw [map_mul, ihA, ihB]; rfl
    | inv A _ ihA => rw [map_inv, ihA]; rfl
  refine ⟨D0⁻¹, MulEquiv.ext fun X => ?_⟩
  have h1 := MulEquiv.congr_fun hβ1_eq1 X
  change D0 * β X * D0⁻¹ = X at h1
  change β X = D0⁻¹ * X * (D0⁻¹)⁻¹
  calc β X = D0⁻¹ * (D0 * β X * D0⁻¹) * (D0⁻¹)⁻¹ := by group
    _ = D0⁻¹ * X * (D0⁻¹)⁻¹ := by rw [h1]

set_option maxHeartbeats 1600000 in
/-- Every automorphism of `SL(3, ZMod p)` (`p` odd prime, `p - 1 = 2^a`) is either inner or
inner composed with `invTransposeAut p`. -/
private lemma aut_SL3_fermat_eq_inn_or_graph (p a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp : p - 1 = 2 ^ a)
    (α : MulAut (SL(3, ZMod p))) :
    (∃ A : SL(3, ZMod p), α = MulAut.conj A) ∨
    (∃ A : SL(3, ZMod p), α = (MulAut.conj A).trans (invTransposeAut p)) := by
  have hp_prime : p.Prime := Fact.out
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  -- Step 1: Upper unitriangular Sylow p-subgroup UT3 (order p^3) and diagonal torus T3 (order (p-1)^2)!
  let UT3 : Subgroup (SL(3, ZMod p)) := sl3UT3 p
  have hUT3_card : Nat.card UT3 = p ^ 3 := by
    let e : (ZMod p × ZMod p × ZMod p) ≃ UT3 :=
      Equiv.ofBijective
        (fun q => ⟨sl3E12 p q.2.1 * sl3E01 p q.1 * sl3E02 p q.2.2, by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [sl3_val_mul]; simp [sl3E12, sl3E01, sl3E02, Matrix.mul_apply, Fin.sum_univ_three])⟩)
        ⟨fun q₁ q₂ h => by
          have hm := congr_arg (fun z : UT3 => z.1.1) h
          have h01 := congr_fun (congr_fun hm 0) 1
          have h12 := congr_fun (congr_fun hm 1) 2
          have h02 := congr_fun (congr_fun hm 0) 2
          simp only [sl3_val_mul] at h01 h12 h02
          simp [sl3E12, sl3E01, sl3E02, Matrix.mul_apply, Fin.sum_univ_three] at h01 h12 h02
          exact Prod.ext h01 (Prod.ext h12 h02),
         fun ⟨A, hA00, hA11, hA22, hA10, hA20, hA21⟩ => by
          refine ⟨(A.1 0 1, A.1 1 2, A.1 0 2), Subtype.ext (Subtype.ext (by
            simp only [sl3_val_mul]; ext i j
            rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
              simp [sl3E12, sl3E01, sl3E02, Matrix.mul_apply, Fin.sum_univ_three, hA00, hA11, hA22, hA10, hA20, hA21]))⟩⟩
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring
  have hUT3_p : IsPGroup p UT3 := IsPGroup.of_card hUT3_card
  -- |SL(3, ZMod p)| = p^3 * (p-1)^2 * (p+1) * (p^2+p+1), so UT3 is a Sylow p-subgroup!
  have hUT3_ppart : Nat.card UT3 = pPart p (Nat.card (SL(3, ZMod p))) := by
    have hGL_card : Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) =
        (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2) := by
      rw [Matrix.card_GL_field, Fin.prod_univ_three, ZMod.card]
      simp [mul_assoc]
    let detHom : Matrix.GeneralLinearGroup (Fin 3) (ZMod p) →* (ZMod p)ˣ := Matrix.GeneralLinearGroup.det
    have hdet_surj : Function.Surjective detHom := fun u =>
      let u0 : ZMod p := u
      let ui : ZMod p := (u : ZMod p)⁻¹
      have hu1 : u0 * ui = 1 := mul_inv_cancel₀ u.ne_zero
      have hu2 : ui * u0 = 1 := inv_mul_cancel₀ u.ne_zero
      ⟨⟨Matrix.diagonal ![u0, 1, 1], Matrix.diagonal ![ui, 1, 1],
        by ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hu1],
        by ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hu2]⟩,
       Units.ext (by simp [detHom, Matrix.det_diagonal, Fin.prod_univ_three, u0])⟩
    have eKer : SL(3, ZMod p) ≃* detHom.ker :=
      MulEquiv.ofBijective
        ({ toFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, Units.ext A.2⟩
           map_one' := Subtype.ext (Units.ext rfl)
           map_mul' := fun _ _ => Subtype.ext (Units.ext rfl) } : SL(3, ZMod p) →* detHom.ker)
        ⟨fun a b h => Subtype.ext (congr_arg (fun z : detHom.ker => z.1.1) h),
         fun ⟨A, hA⟩ => ⟨⟨A.1, congr_arg Units.val hA⟩, Subtype.ext (Units.ext rfl)⟩⟩
    have hSL_mul : (p - 1) * Nat.card (SL(3, ZMod p)) = (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup detHom.ker
      have hu_card : Nat.card (ZMod p)ˣ = p - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detHom hdet_surj).toEquiv,
        ← Nat.card_congr eKer.toEquiv, hu_card, hGL_card] at h1
      exact h1.symm
    have hSL_card : Nat.card (SL(3, ZMod p)) = p ^ 3 * ((p ^ 2 - 1) * (p ^ 3 - 1)) := by
      have hp1 : 1 ≤ p := hp_prime.one_le
      have hp2' : 1 < p := hp_prime.one_lt
      have hpm1_pos : 0 < p - 1 := by omega
      have hp2_ge : p ≤ p ^ 2 := by nlinarith
      have hp3_ge : p ^ 2 ≤ p ^ 3 := by nlinarith
      apply Nat.eq_of_mul_eq_mul_left hpm1_pos
      rw [hSL_mul]
      zify [hp1, show 1 ≤ p ^ 2 by omega, show 1 ≤ p ^ 3 by omega,
        show p ≤ p ^ 3 by omega, hp3_ge]
      ring
    rw [hUT3_card, hSL_card]; unfold pPart
    have hnd : ¬ p ∣ (p ^ 2 - 1) * (p ^ 3 - 1) := by
      intro hd
      have hp1 : 1 ≤ p := hp_prime.one_le
      have hp2_ge : p ≤ p ^ 2 := by nlinarith
      have hp3_ge : p ^ 2 ≤ p ^ 3 := by nlinarith
      rcases hp_prime.dvd_mul.mp hd with h2 | h3
      · have : p ∣ 1 := (Nat.dvd_add_right h2).mp (by
          rw [Nat.sub_add_cancel (show 1 ≤ p ^ 2 by omega)]; exact dvd_pow_self p two_ne_zero)
        exact hp_prime.ne_one (Nat.dvd_one.mp this)
      · have : p ∣ 1 := (Nat.dvd_add_right h3).mp (by
          rw [Nat.sub_add_cancel (show 1 ≤ p ^ 3 by omega)]; exact dvd_pow_self p (by decide))
        exact hp_prime.ne_one (Nat.dvd_one.mp this)
    have hne0 : (p ^ 2 - 1) * (p ^ 3 - 1) ≠ 0 := fun h => hnd (h ▸ dvd_zero p)
    rw [Nat.factorization_mul (pow_ne_zero 3 hp_prime.ne_zero) hne0, Finsupp.add_apply,
      hp_prime.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  let P0 : Sylow p (SL(3, ZMod p)) := sylowOfCardEqPPart UT3 hUT3_p hUT3_ppart
  -- Step 2: By Sylow conjugacy, compose α with MulAut.conj A1 so that α₁ fixes UT3!
  have hαUT_p : IsPGroup p (UT3.map α.toMonoidHom) :=
    hUT3_p.of_surjective (UT3.equivMapOfInjective α.toMonoidHom α.injective).toMonoidHom
      (UT3.equivMapOfInjective α.toMonoidHom α.injective).surjective
  obtain ⟨P1, hP1⟩ := hαUT_p.exists_le_sylow
  obtain ⟨A1, hA1⟩ := MulAction.exists_smul_eq (SL(3, ZMod p)) P1 P0
  have hP1_eq : (P1 : Subgroup (SL(3, ZMod p))) = UT3.map α.toMonoidHom :=
    (Subgroup.eq_of_le_of_card_ge hP1 (by
      rw [← Nat.card_congr (UT3.equivMapOfInjective α.toMonoidHom α.injective).toEquiv,
        P1.card_eq_multiplicity, hUT3_ppart]; rfl)).symm
  let α1 : MulAut (SL(3, ZMod p)) := α.trans (MulAut.conj A1)
  have hα1_UT3 : ∀ U : SL(3, ZMod p), U ∈ UT3 ↔ α1 U ∈ UT3 := fun U => by
    constructor
    · intro hU
      have h1 : α U ∈ (P1 : Subgroup (SL(3, ZMod p))) := hP1_eq ▸ ⟨U, hU, rfl⟩
      change A1 * α U * A1⁻¹ ∈ (P0 : Subgroup (SL(3, ZMod p)))
      rw [← hA1, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      change A1⁻¹ * (A1 * α U * A1⁻¹) * A1 ∈ (P1 : Subgroup (SL(3, ZMod p)))
      rw [show A1⁻¹ * (A1 * α U * A1⁻¹) * A1 = α U by group]; exact h1
    · intro hU
      change α1 U ∈ (P0 : Subgroup (SL(3, ZMod p))) at hU
      rw [← hA1, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hU
      have h1 : A1⁻¹ * (A1 * α U * A1⁻¹) * A1 ∈ (P1 : Subgroup (SL(3, ZMod p))) := hU
      rw [show A1⁻¹ * (A1 * α U * A1⁻¹) * A1 = α U by group, hP1_eq] at h1
      rcases h1 with ⟨V, hV, hVU⟩; exact (α.injective hVU) ▸ hV
  -- Step 3: Diagonal torus T3 ≤ N(UT3); every element normalizing UT3 is upper triangular!
  let T3 : Subgroup (SL(3, ZMod p)) := sl3T3 p
  have hnorm_UT3_upper : ∀ M : SL(3, ZMod p), (∀ U ∈ UT3, M * U * M⁻¹ ∈ UT3) →
      M.1 1 0 = 0 ∧ M.1 2 0 = 0 ∧ M.1 2 1 = 0 := by
    intro M hM
    -- M * E02(1) * M⁻¹ ∈ UT3 has (M * E02(1)) = (U * M) with U ∈ Z(UT3)? Even simpler:
    -- Let U1 := M * E01(1) * M⁻¹ ∈ UT3, U2 := M * E12(1) * M⁻¹ ∈ UT3, U3 := M * E02(1) * M⁻¹ ∈ UT3!
    -- Wait: E02(1) = [E01(1), E12(1)], so U3 = [U1, U2] = E02(t) for some t ≠ 0!
    have hE01_mem : sl3E01 p 1 ∈ UT3 := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sl3E01]
    have hE12_mem : sl3E12 p 1 ∈ UT3 := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sl3E12]
    have hU1 := hM _ hE01_mem
    have hU2 := hM _ hE12_mem
    have hcomm : sl3E02 p 1 = sl3E01 p 1 * sl3E12 p 1 * (sl3E01 p 1)⁻¹ * (sl3E12 p 1)⁻¹ := by
      have h1 : (sl3E01 p 1)⁻¹ = sl3E01 p (-1) := inv_eq_of_mul_eq_one_left (by rw [sl3E01_mul, neg_add_cancel, sl3E01_zero])
      have h2 : (sl3E12 p 1)⁻¹ = sl3E12 p (-1) := inv_eq_of_mul_eq_one_left (by rw [sl3E12_mul, neg_add_cancel, sl3E12_zero])
      rw [h1, h2]; apply Subtype.ext; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [sl3E02, sl3E01, sl3E12, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    set U1 := M * sl3E01 p 1 * M⁻¹
    set U2 := M * sl3E12 p 1 * M⁻¹
    set U3 := M * sl3E02 p 1 * M⁻¹
    have hU3_eq : U3 = sl3E02 p (U1.1 0 1 * U2.1 1 2 - U2.1 0 1 * U1.1 1 2) := by
      have h1 : U3 = U1 * U2 * U1⁻¹ * U2⁻¹ := by dsimp only [U3, U1, U2]; rw [hcomm]; group
      rcases hU1 with ⟨a00, a11, a22, a10, a20, a21⟩
      rcases hU2 with ⟨b00, b11, b22, b10, b20, b21⟩
      rw [h1]
      exact sl3_ut3_comm p U1 U2 a00 a11 a22 a10 a20 a21 b00 b11 b22 b10 b20 b21
    set t := U1.1 0 1 * U2.1 1 2 - U2.1 0 1 * U1.1 1 2
    have ht_ne : t ≠ 0 := fun ht0 => by
      rw [ht0, sl3E02_zero] at hU3_eq
      have h1 : sl3E02 p 1 = 1 := by
        calc sl3E02 p 1 = M⁻¹ * U3 * M := by dsimp only [U3]; group
          _ = 1 := by rw [hU3_eq]; group
      have := congr_fun (congr_fun (congr_arg Subtype.val h1) 0) 2
      simp [sl3E02] at this
    have hME : M * sl3E02 p 1 = sl3E02 p t * M := by
      calc M * sl3E02 p 1 = U3 * M := by dsimp only [U3]; group
        _ = sl3E02 p t * M := by rw [hU3_eq]
    have hME_mat := congr_arg Subtype.val hME
    have hM10 : M.1 1 0 = 0 := by
      have := congr_fun (congr_fun hME_mat 1) 2
      simp [sl3E02, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
    have hM20 : M.1 2 0 = 0 := by
      have := congr_fun (congr_fun hME_mat 2) 2
      simp [sl3E02, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
    have hM21 : M.1 2 1 = 0 := by
      have := congr_fun (congr_fun hME_mat 0) 1
      simp [sl3E02, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
      exact this.resolve_left ht_ne
    exact ⟨hM10, hM20, hM21⟩
  -- Step 4: Conjugate α1 by an explicit element U0 ∈ UT3 so that α2 fixes BOTH UT3 AND T3!
  let d1 : SL(3, ZMod p) := ⟨Matrix.diagonal ![-1, 1, -1], by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩
  let d2 : SL(3, ZMod p) := ⟨Matrix.diagonal ![1, -1, -1], by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩
  have hd1_T3 : d1 ∈ T3 := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [d1]
  have hd2_T3 : d2 ∈ T3 := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [d2]
  have hT3_norm_UT3 : ∀ D ∈ T3, ∀ U ∈ UT3, D * U * D⁻¹ ∈ UT3 := by
    intro D hD U hU
    rcases hD with ⟨h1, h2, h3, h4, h5, h6⟩
    rcases hU with ⟨u00, u11, u22, u10, u20, u21⟩
    rcases T3.inv_mem ⟨h1, h2, h3, h4, h5, h6⟩ with ⟨i1, i2, i3, i4, i5, i6⟩
    have hmul : D.1 * D⁻¹.1 = 1 := congr_arg Subtype.val (mul_inv_cancel D)
    have hd0 : D.1 0 0 * D⁻¹.1 0 0 = 1 := by
      have := congr_fun (congr_fun hmul 0) 0; simpa [↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, h1, h2, i3, i5] using this
    have hd1 : D.1 1 1 * D⁻¹.1 1 1 = 1 := by
      have := congr_fun (congr_fun hmul 1) 1; simpa [↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, h3, h4, i1, i6] using this
    have hd2 : D.1 2 2 * D⁻¹.1 2 2 = 1 := by
      have := congr_fun (congr_fun hmul 2) 2; simpa [↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, h5, h6, i2, i4] using this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [sl3_val_mul]; simp [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three,
        h1, h2, h3, h4, h5, h6, i1, i2, i3, i4, i5, i6, u00, u11, u22, u10, u20, u21, hd0, hd1, hd2])
  -- Every α1 D (D ∈ T3) normalizes UT3, hence is upper triangular!
  have hα1_T3_upper : ∀ D ∈ T3, (α1 D).1 1 0 = 0 ∧ (α1 D).1 2 0 = 0 ∧ (α1 D).1 2 1 = 0 := fun D hD =>
    hnorm_UT3_upper (α1 D) fun U hU => by
      have hpre : α1.symm U ∈ UT3 := (hα1_UT3 _).mpr (by simpa using hU)
      have hconj := hT3_norm_UT3 D hD (α1.symm U) hpre
      have hmap := (hα1_UT3 _).mp hconj
      simpa [map_mul, map_inv] using hmap
  -- Look at the diagonal of α1 d1 and α1 d2 (both have order 2 and commute, and are distinct non-identity involutions)!
  have hdiag_inv : ∀ M : SL(3, ZMod p), M.1 1 0 = 0 → M.1 2 0 = 0 → M.1 2 1 = 0 → M ^ 2 = 1 →
      (M.1 0 0) ^ 2 = 1 ∧ (M.1 1 1) ^ 2 = 1 ∧ (M.1 2 2) ^ 2 = 1 := by
    intro M h10 h20 h21 hsq
    have hm := congr_arg Subtype.val hsq
    refine ⟨?_, ?_, ?_⟩
    · have := congr_fun (congr_fun hm 0) 0; simpa [sq, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, h10, h20] using this
    · have := congr_fun (congr_fun hm 1) 1; simpa [sq, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, h10, h21] using this
    · have := congr_fun (congr_fun hm 2) 2; simpa [sq, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, h20, h21] using this
  -- Since α1 d1, α1 d2 are distinct commuting upper-triangular involutions of det 1,
  -- their diagonal triples lie in {(-1, 1, -1), (1, -1, -1), (-1, -1, 1)}, so at least two of the 3
  -- coordinates have distinct eigenvalues on ⟨α1 d1, α1 d2⟩ — in fact ALL THREE characters on ⟨α1 d1, α1 d2⟩ are distinct!
  -- Specifically, for any two distinct elements of {(-1,1,-1), (1,-1,-1), (-1,-1,1)},
  -- the 3 pairs of eigenvalues (e0, f0), (e1, f1), (e2, f2) are ALL DISTINCT!
  have hd1_sq : d1 ^ 2 = 1 := by rw [sq]; apply Subtype.ext; simp only [sl3_val_mul]; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp [d1, Matrix.mul_apply, Fin.sum_univ_three]
  have hd2_sq : d2 ^ 2 = 1 := by rw [sq]; apply Subtype.ext; simp only [sl3_val_mul]; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp [d2, Matrix.mul_apply, Fin.sum_univ_three]
  have hd12_comm : d1 * d2 = d2 * d1 := by apply Subtype.ext; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp [d1, d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
  have hd1_ne1 : d1 ≠ 1 := fun h => by
    have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0; simp [d1] at this
    exact h2ne0 (by linear_combination -this)
  have hd2_ne1 : d2 ≠ 1 := fun h => by
    have := congr_fun (congr_fun (congr_arg Subtype.val h) 1) 1; simp [d2] at this
    exact h2ne0 (by linear_combination -this)
  have hd1_ne_d2 : d1 ≠ d2 := fun h => by
    have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0; simp [d1, d2] at this
    exact h2ne0 (by linear_combination -this)
  -- For any upper-triangular involution M ≠ 1 of det 1, its diagonal is (-1,1,-1), (1,-1,-1), or (-1,-1,1)!
  have hinv_diag_cases : ∀ M : SL(3, ZMod p), M.1 1 0 = 0 → M.1 2 0 = 0 → M.1 2 1 = 0 → M ^ 2 = 1 → M ≠ 1 →
      (M.1 0 0 = -1 ∧ M.1 1 1 = 1 ∧ M.1 2 2 = -1) ∨
      (M.1 0 0 = 1 ∧ M.1 1 1 = -1 ∧ M.1 2 2 = -1) ∨
      (M.1 0 0 = -1 ∧ M.1 1 1 = -1 ∧ M.1 2 2 = 1) := by
    intro M h10 h20 h21 hsq hne1
    obtain ⟨h0, h1, h2⟩ := hdiag_inv M h10 h20 h21 hsq
    have hdet : M.1 0 0 * M.1 1 1 * M.1 2 2 = 1 := by
      have := M.2; rw [Matrix.det_fin_three, h10, h20, h21] at this; simpa using this
    rcases sq_eq_one_iff.mp h0 with c0 | c0 <;> rcases sq_eq_one_iff.mp h1 with c1 | c1 <;>
      rcases sq_eq_one_iff.mp h2 with c2 | c2
    · -- (1, 1, 1) with M^2 = 1 ⇒ M = 1 (since 2 ≠ 0)!
      exfalso; apply hne1; apply Subtype.ext
      have hm := congr_arg Subtype.val hsq
      have hm01 := congr_fun (congr_fun hm 0) 1
      have hm12 := congr_fun (congr_fun hm 1) 2
      have hm02 := congr_fun (congr_fun hm 0) 2
      simp [sq, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, h10, h20, h21, c0, c1, c2] at hm01 hm12 hm02
      have h01 : M.1 0 1 = 0 := (mul_eq_zero.mp (by linear_combination hm01 : (2 : ZMod p) * M.1 0 1 = 0)).resolve_left h2ne0
      have h12 : M.1 1 2 = 0 := (mul_eq_zero.mp (by linear_combination hm12 : (2 : ZMod p) * M.1 1 2 = 0)).resolve_left h2ne0
      rw [h01, zero_mul, add_zero] at hm02
      have h02 : M.1 0 2 = 0 := (mul_eq_zero.mp (by linear_combination hm02 : (2 : ZMod p) * M.1 0 2 = 0)).resolve_left h2ne0
      ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [c0, c1, c2, h10, h20, h21, h01, h12, h02]
    · rw [c0, c1, c2] at hdet; exfalso; exact h2ne0 (by linear_combination -hdet)
    · rw [c0, c1, c2] at hdet; exfalso; exact h2ne0 (by linear_combination -hdet)
    · exact Or.inr (Or.inl ⟨c0, c1, c2⟩)
    · rw [c0, c1, c2] at hdet; exfalso; exact h2ne0 (by linear_combination -hdet)
    · exact Or.inl ⟨c0, c1, c2⟩
    · exact Or.inr (Or.inr ⟨c0, c1, c2⟩)
    · rw [c0, c1, c2] at hdet; exfalso; exact h2ne0 (by linear_combination -hdet)
  -- The diagonal map on upper-triangular 2-elements is injective (since UT3 has odd order p^3)!
  -- Hence the 3 involutions α1 d1, α1 d2, α1 (d1 * d2) have the 3 DISTINCT diagonal triples!
  -- Pick the unique one M1 ∈ {α1 d1, α1 d2, α1 (d1*d2)} with diag (-1, 1, -1), and M2 with diag (1, -1, -1)!
  let S3_inv : Finset (SL(3, ZMod p)) := {α1 d1, α1 d2, α1 (d1 * d2)}
  have hM_exists : ∃ (M1 M2 : SL(3, ZMod p)), M1 ∈ T3.map α1.toMonoidHom ∧ M2 ∈ T3.map α1.toMonoidHom ∧
      M1 ^ 2 = 1 ∧ M2 ^ 2 = 1 ∧ M1 * M2 = M2 * M1 ∧
      M1.1 1 0 = 0 ∧ M1.1 2 0 = 0 ∧ M1.1 2 1 = 0 ∧
      M2.1 1 0 = 0 ∧ M2.1 2 0 = 0 ∧ M2.1 2 1 = 0 ∧
      (M1.1 0 0 = -1 ∧ M1.1 1 1 = 1 ∧ M1.1 2 2 = -1) ∧
      (M2.1 0 0 = 1 ∧ M2.1 1 1 = -1 ∧ M2.1 2 2 = -1) := by
    have hupper_diag_inj : ∀ A B : SL(3, ZMod p),
        A.1 1 0 = 0 → A.1 2 0 = 0 → A.1 2 1 = 0 → A ^ 2 = 1 →
        B.1 1 0 = 0 → B.1 2 0 = 0 → B.1 2 1 = 0 → B ^ 2 = 1 → A * B = B * A →
        A.1 0 0 = B.1 0 0 → A.1 1 1 = B.1 1 1 → A.1 2 2 = B.1 2 2 → A = B := by
      intro A B a10 a20 a21 a2 b10 b20 b21 b2 hab h00 h11 h22
      have hAB_sq : (A * B⁻¹) ^ 2 = 1 := by
        have hcomm : B⁻¹ * A = A * B⁻¹ := by
          calc B⁻¹ * A = B⁻¹ * (A * B) * B⁻¹ := by rw [mul_assoc, mul_inv_cancel_right]
            _ = B⁻¹ * (B * A) * B⁻¹ := by rw [hab]
            _ = A * B⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
        calc (A * B⁻¹) ^ 2 = A * (B⁻¹ * A) * B⁻¹ := by rw [sq]; simp only [mul_assoc]
          _ = A * (A * B⁻¹) * B⁻¹ := by rw [hcomm]
          _ = (A * A) * (B⁻¹ * B⁻¹) := by simp only [mul_assoc]
          _ = A ^ 2 * (B ^ 2)⁻¹ := by rw [← sq, ← mul_inv_rev, ← sq]
          _ = 1 := by rw [a2, b2, inv_one, mul_one]
      have hBinv : B⁻¹ = B := inv_eq_of_mul_eq_one_left (by rwa [← sq])
      rw [hBinv] at hAB_sq
      have hAB_UT : A * B ∈ UT3 := by
        obtain ⟨d0, d1', d2'⟩ := hdiag_inv B b10 b20 b21 b2
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, a10, a20, a21, b10, b20, b21, h00, h11, h22,
            show B.1 0 0 * B.1 0 0 = 1 by simpa [sq] using d0,
            show B.1 1 1 * B.1 1 1 = 1 by simpa [sq] using d1',
            show B.1 2 2 * B.1 2 2 = 1 by simpa [sq] using d2']
      have hAB_1 : A * B = 1 := by
        obtain ⟨k, hk⟩ := hUT3_p.exists_orderOf_eq_pow ⟨A * B, hAB_UT⟩
        have hord_p : orderOf (A * B) = p ^ k := (Subgroup.orderOf_coe (⟨A * B, hAB_UT⟩ : UT3)).trans hk
        have hord_2 : orderOf (A * B) ∣ 2 := orderOf_dvd_of_pow_eq_one hAB_sq
        have hcop : Nat.Coprime (p ^ k) 2 := ((Nat.coprime_primes hp_prime Nat.prime_two).mpr hp2).pow_left k
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (dvd_of_eq hord_p) hord_2))
      calc A = (A * B) * B⁻¹ := (mul_inv_cancel_right A B).symm
        _ = B := by rw [hAB_1, one_mul, hBinv]
    set X1 := α1 d1; set X2 := α1 d2; set X3 := α1 (d1 * d2)
    have hX1_u := hα1_T3_upper d1 hd1_T3
    have hX2_u := hα1_T3_upper d2 hd2_T3
    have hX3_u := hα1_T3_upper (d1 * d2) (T3.mul_mem hd1_T3 hd2_T3)
    have hX1_2 : X1 ^ 2 = 1 := by dsimp only [X1]; rw [← map_pow, hd1_sq, map_one]
    have hX2_2 : X2 ^ 2 = 1 := by dsimp only [X2]; rw [← map_pow, hd2_sq, map_one]
    have hX3_2 : X3 ^ 2 = 1 := by
      dsimp only [X3]; rw [← map_pow, sq, show d1 * d2 * (d1 * d2) = d1 ^ 2 * d2 ^ 2 by
        calc d1 * d2 * (d1 * d2) = d1 * (d2 * d1) * d2 := by group
          _ = d1 * (d1 * d2) * d2 := by rw [hd12_comm]
          _ = d1 ^ 2 * d2 ^ 2 := by rw [sq, sq]; group, hd1_sq, hd2_sq, mul_one, map_one]
    have hX1_ne1 : X1 ≠ 1 := fun h => hd1_ne1 (α1.injective (h.trans (map_one α1).symm))
    have hX2_ne1 : X2 ≠ 1 := fun h => hd2_ne1 (α1.injective (h.trans (map_one α1).symm))
    have hX3_ne1 : X3 ≠ 1 := fun h => hd1_ne_d2 (by
      have h1 : d1 * d2 = 1 := α1.injective (h.trans (map_one α1).symm)
      have hinv : d2⁻¹ = d2 := inv_eq_of_mul_eq_one_left (by rwa [← sq])
      calc d1 = (d1 * d2) * d2⁻¹ := by group
        _ = d2 := by rw [h1, one_mul, hinv])
    have hX12_comm : X1 * X2 = X2 * X1 := by dsimp only [X1, X2]; rw [← map_mul, ← map_mul, hd12_comm]
    have hX13_comm : X1 * X3 = X3 * X1 := by
      have hX3_eq : X3 = X1 * X2 := map_mul α1 d1 d2
      rw [hX3_eq]
      calc X1 * (X1 * X2) = X1 * (X2 * X1) := by rw [hX12_comm]
        _ = (X1 * X2) * X1 := (mul_assoc _ _ _).symm
    have hX23_comm : X2 * X3 = X3 * X2 := by
      have hX3_eq : X3 = X1 * X2 := map_mul α1 d1 d2
      rw [hX3_eq]
      calc X2 * (X1 * X2) = (X2 * X1) * X2 := (mul_assoc _ _ _).symm
        _ = (X1 * X2) * X2 := by rw [hX12_comm]
    have hX1_ne_X2 : X1 ≠ X2 := fun h => hd1_ne_d2 (α1.injective h)
    have hX1_ne_X3 : X1 ≠ X3 := fun h => hd2_ne1 (mul_left_cancel ((α1.injective h).symm.trans (mul_one d1).symm))
    have hX2_ne_X3 : X2 ≠ X3 := fun h => hd1_ne1 (mul_right_cancel ((α1.injective h).symm.trans (one_mul d2).symm))
    have hX1_m : X1 ∈ T3.map α1.toMonoidHom := ⟨d1, hd1_T3, rfl⟩
    have hX2_m : X2 ∈ T3.map α1.toMonoidHom := ⟨d2, hd2_T3, rfl⟩
    have hX3_m : X3 ∈ T3.map α1.toMonoidHom := ⟨d1 * d2, T3.mul_mem hd1_T3 hd2_T3, rfl⟩
    rcases hinv_diag_cases X1 hX1_u.1 hX1_u.2.1 hX1_u.2.2 hX1_2 hX1_ne1 with c1 | c1 | c1 <;>
    rcases hinv_diag_cases X2 hX2_u.1 hX2_u.2.1 hX2_u.2.2 hX2_2 hX2_ne1 with c2 | c2 | c2 <;>
    rcases hinv_diag_cases X3 hX3_u.1 hX3_u.2.1 hX3_u.2.2 hX3_2 hX3_ne1 with c3 | c3 | c3
    all_goals first
      | exact absurd (hupper_diag_inj X1 X2 hX1_u.1 hX1_u.2.1 hX1_u.2.2 hX1_2 hX2_u.1 hX2_u.2.1 hX2_u.2.2 hX2_2 hX12_comm
          (c1.1.trans c2.1.symm) (c1.2.1.trans c2.2.1.symm) (c1.2.2.trans c2.2.2.symm)) hX1_ne_X2
      | exact absurd (hupper_diag_inj X1 X3 hX1_u.1 hX1_u.2.1 hX1_u.2.2 hX1_2 hX3_u.1 hX3_u.2.1 hX3_u.2.2 hX3_2 hX13_comm
          (c1.1.trans c3.1.symm) (c1.2.1.trans c3.2.1.symm) (c1.2.2.trans c3.2.2.symm)) hX1_ne_X3
      | exact absurd (hupper_diag_inj X2 X3 hX2_u.1 hX2_u.2.1 hX2_u.2.2 hX2_2 hX3_u.1 hX3_u.2.1 hX3_u.2.2 hX3_2 hX23_comm
          (c2.1.trans c3.1.symm) (c2.2.1.trans c3.2.1.symm) (c2.2.2.trans c3.2.2.symm)) hX2_ne_X3
      | exact ⟨X1, X2, hX1_m, hX2_m, hX1_2, hX2_2, hX12_comm, hX1_u.1, hX1_u.2.1, hX1_u.2.2, hX2_u.1, hX2_u.2.1, hX2_u.2.2, c1, c2⟩
      | exact ⟨X1, X3, hX1_m, hX3_m, hX1_2, hX3_2, hX13_comm, hX1_u.1, hX1_u.2.1, hX1_u.2.2, hX3_u.1, hX3_u.2.1, hX3_u.2.2, c1, c3⟩
      | exact ⟨X2, X1, hX2_m, hX1_m, hX2_2, hX1_2, hX12_comm.symm, hX2_u.1, hX2_u.2.1, hX2_u.2.2, hX1_u.1, hX1_u.2.1, hX1_u.2.2, c2, c1⟩
      | exact ⟨X2, X3, hX2_m, hX3_m, hX2_2, hX3_2, hX23_comm, hX2_u.1, hX2_u.2.1, hX2_u.2.2, hX3_u.1, hX3_u.2.1, hX3_u.2.2, c2, c3⟩
      | exact ⟨X3, X1, hX3_m, hX1_m, hX3_2, hX1_2, hX13_comm.symm, hX3_u.1, hX3_u.2.1, hX3_u.2.2, hX1_u.1, hX1_u.2.1, hX1_u.2.2, c3, c1⟩
      | exact ⟨X3, X2, hX3_m, hX2_m, hX3_2, hX2_2, hX23_comm.symm, hX3_u.1, hX3_u.2.1, hX3_u.2.2, hX2_u.1, hX2_u.2.1, hX2_u.2.2, c3, c2⟩
  rcases hM_exists with ⟨M1, M2, hM1_m, hM2_m, hM1_2, hM2_2, hM12, hM1_10, hM1_20, hM1_21,
    hM2_10, hM2_20, hM2_21, ⟨hM1_00, hM1_11, hM1_22⟩, ⟨hM2_00, hM2_11, hM2_22⟩⟩
  -- Conjugate M1 to d1 using Ua := E01(-M1 0 1 / 2) * E12(M1 1 2 / 2) ∈ UT3!
  let Ua : SL(3, ZMod p) := sl3E01 p (-(M1.1 0 1 / 2)) * sl3E12 p (M1.1 1 2 / 2)
  have hUa_UT : Ua ∈ UT3 := UT3.mul_mem (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sl3E01])
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sl3E12])
  have hM1_conj : Ua * M1 * Ua⁻¹ = d1 := by
    have hUa_inv : Ua⁻¹ = sl3E12 p (-(M1.1 1 2 / 2)) * sl3E01 p (M1.1 0 1 / 2) := by
      apply inv_eq_of_mul_eq_one_left; dsimp only [Ua]
      calc sl3E12 p (-(M1.1 1 2 / 2)) * sl3E01 p (M1.1 0 1 / 2) * (sl3E01 p (-(M1.1 0 1 / 2)) * sl3E12 p (M1.1 1 2 / 2))
          = sl3E12 p (-(M1.1 1 2 / 2)) * (sl3E01 p (M1.1 0 1 / 2) * sl3E01 p (-(M1.1 0 1 / 2))) * sl3E12 p (M1.1 1 2 / 2) := by group
        _ = 1 := by rw [sl3E01_mul, add_neg_cancel, sl3E01_zero, mul_one, sl3E12_mul, neg_add_cancel, sl3E12_zero]
    -- Also (Ua * M1 * Ua⁻¹)^2 = 1 kills its (0, 2) entry!
    set N1 := Ua * M1 * Ua⁻¹
    have hN1_sq : N1 ^ 2 = 1 := by dsimp only [N1]; rw [conj_pow, hM1_2]; group
    have hN1_00 : N1.1 0 0 = -1 := by simp only [N1, Ua, hUa_inv, sl3_val_mul]; simp [sl3E01, sl3E12, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hM1_00, hM1_10, hM1_20]
    have hN1_11 : N1.1 1 1 = 1 := by simp only [N1, Ua, hUa_inv, sl3_val_mul]; simp [sl3E01, sl3E12, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hM1_11, hM1_10, hM1_20, hM1_21]
    have hN1_22 : N1.1 2 2 = -1 := by simp only [N1, Ua, hUa_inv, sl3_val_mul]; simp [sl3E01, sl3E12, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hM1_22, hM1_20, hM1_21]
    have hN1_10 : N1.1 1 0 = 0 := by simp only [N1, Ua, hUa_inv, sl3_val_mul]; simp [sl3E01, sl3E12, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hM1_10, hM1_20]
    have hN1_20 : N1.1 2 0 = 0 := by simp only [N1, Ua, hUa_inv, sl3_val_mul]; simp [sl3E01, sl3E12, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hM1_20]
    have hN1_21 : N1.1 2 1 = 0 := by simp only [N1, Ua, hUa_inv, sl3_val_mul]; simp [sl3E01, sl3E12, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hM1_20, hM1_21]
    have hN1_01 : N1.1 0 1 = 0 := by
      simp only [N1, Ua, hUa_inv, sl3_val_mul]
      simp [sl3E01, sl3E12, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hM1_00, hM1_11, hM1_10, hM1_20, hM1_21]
      field_simp [h2ne0]; ring
    have hN1_12 : N1.1 1 2 = 0 := by
      simp only [N1, Ua, hUa_inv, sl3_val_mul]
      simp [sl3E01, sl3E12, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hM1_11, hM1_22, hM1_10, hM1_20, hM1_21]
      field_simp [h2ne0]; ring
    have hN1_02 : N1.1 0 2 = 0 := by
      have hm := congr_fun (congr_fun (congr_arg Subtype.val hN1_sq) 0) 2
      simp [sq, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, hN1_00, hN1_11, hN1_22, hN1_10, hN1_20, hN1_21, hN1_01, hN1_12] at hm
      exact (mul_eq_zero.mp (by linear_combination -hm : (2 : ZMod p) * N1.1 0 2 = 0)).resolve_left h2ne0
    apply Subtype.ext; ext i j
    rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
      simp [d1, hN1_00, hN1_11, hN1_22, hN1_10, hN1_20, hN1_21, hN1_01, hN1_12, hN1_02]
  -- Now N2 := Ua * M2 * Ua⁻¹ commutes with d1, so N2 0 1 = N2 1 2 = 0; conjugate by Ub := E02(N2 0 2 / 2) (commutes with d1) to get d2!
  set N2 := Ua * M2 * Ua⁻¹
  have hN2_comm : d1 * N2 = N2 * d1 := by rw [← hM1_conj]; dsimp only [N2]; calc Ua * M1 * Ua⁻¹ * (Ua * M2 * Ua⁻¹) = Ua * (M1 * M2) * Ua⁻¹ := by group
    _ = Ua * (M2 * M1) * Ua⁻¹ := by rw [hM12]
    _ = _ := by group
  have hN2_00 : N2.1 0 0 = 1 := by
    have hUa_inv_u := UT3.inv_mem hUa_UT
    simp only [N2, sl3_val_mul]
    simp [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, hUa_UT.1, hUa_UT.2.2.2.1, hUa_UT.2.2.2.2.1,
      hUa_inv_u.1, hUa_inv_u.2.2.2.1, hUa_inv_u.2.2.2.2.1, hM2_00, hM2_10, hM2_20]
  have hN2_11 : N2.1 1 1 = -1 := by
    have hUa_inv_u := UT3.inv_mem hUa_UT
    simp only [N2, sl3_val_mul]
    simp [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, hUa_UT.2.1, hUa_UT.2.2.2.1, hUa_UT.2.2.2.2.1, hUa_UT.2.2.2.2.2,
      hUa_inv_u.2.1, hUa_inv_u.2.2.2.1, hUa_inv_u.2.2.2.2.1, hUa_inv_u.2.2.2.2.2, hM2_11, hM2_10, hM2_20, hM2_21]
  have hN2_22 : N2.1 2 2 = -1 := by
    have hUa_inv_u := UT3.inv_mem hUa_UT
    simp only [N2, sl3_val_mul]
    simp [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, hUa_UT.2.2.1, hUa_UT.2.2.2.2.1, hUa_UT.2.2.2.2.2,
      hUa_inv_u.2.2.1, hUa_inv_u.2.2.2.2.1, hUa_inv_u.2.2.2.2.2, hM2_22, hM2_20, hM2_21]
  have hN2_10 : N2.1 1 0 = 0 := by
    have hUa_inv_u := UT3.inv_mem hUa_UT
    simp only [N2, sl3_val_mul]
    simp [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, hUa_UT.2.2.2.1, hUa_UT.2.2.2.2.1,
      hUa_inv_u.2.2.2.1, hUa_inv_u.2.2.2.2.1, hM2_10, hM2_20]
  have hN2_20 : N2.1 2 0 = 0 := by
    have hUa_inv_u := UT3.inv_mem hUa_UT
    simp only [N2, sl3_val_mul]
    simp [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, hUa_UT.2.2.2.2.1, hUa_UT.2.2.2.2.2,
      hUa_inv_u.2.2.2.1, hUa_inv_u.2.2.2.2.1, hUa_inv_u.2.2.2.2.2, hM2_20, hM2_21]
  have hN2_21 : N2.1 2 1 = 0 := by
    have hUa_inv_u := UT3.inv_mem hUa_UT
    simp only [N2, sl3_val_mul]
    simp [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hUa_UT.2.2.2.2.1, hUa_UT.2.2.2.2.2,
      hUa_inv_u.2.2.2.1, hUa_inv_u.2.2.2.2.1, hUa_inv_u.2.2.2.2.2, hM2_20, hM2_21]
  have hN2_01 : N2.1 0 1 = 0 := by
    have := congr_fun (congr_fun (congr_arg Subtype.val hN2_comm) 0) 1
    simp [d1, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
    exact (mul_eq_zero.mp (by linear_combination -this : (2 : ZMod p) * N2.1 0 1 = 0)).resolve_left h2ne0
  have hN2_12 : N2.1 1 2 = 0 := by
    have := congr_fun (congr_fun (congr_arg Subtype.val hN2_comm) 1) 2
    simp [d1, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
    exact (mul_eq_zero.mp (by linear_combination this : (2 : ZMod p) * N2.1 1 2 = 0)).resolve_left h2ne0
  let Ub : SL(3, ZMod p) := sl3E02 p (N2.1 0 2 / 2)
  have hUb_UT : Ub ∈ UT3 := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Ub, sl3E02]
  have hUb_inv : Ub⁻¹ = sl3E02 p (-(N2.1 0 2 / 2)) :=
    inv_eq_of_mul_eq_one_left (by dsimp only [Ub]; rw [sl3E02_mul, neg_add_cancel, sl3E02_zero])
  have hUb_d1 : Ub * d1 * Ub⁻¹ = d1 := by
    rw [hUb_inv]; apply Subtype.ext; simp only [sl3_val_mul]; ext i j
    rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
      simp [Ub, d1, sl3E02, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hUb_N2 : Ub * N2 * Ub⁻¹ = d2 := by
    rw [hUb_inv]; apply Subtype.ext; simp only [sl3_val_mul]; ext i j
    rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
      simp [Ub, d2, sl3E02, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hN2_00, hN2_11, hN2_22, hN2_10, hN2_20, hN2_21, hN2_01, hN2_12]
    field_simp [h2ne0]; ring
  let U0 := Ub * Ua
  have hU0_UT : U0 ∈ UT3 := UT3.mul_mem hUb_UT hUa_UT
  let α2 : MulAut (SL(3, ZMod p)) := α1.trans (MulAut.conj U0)
  have hα2_UT3 : ∀ U : SL(3, ZMod p), U ∈ UT3 ↔ α2 U ∈ UT3 := fun U => by
    change U ∈ UT3 ↔ U0 * α1 U * U0⁻¹ ∈ UT3
    rw [hα1_UT3 U]
    exact ⟨fun h => UT3.mul_mem (UT3.mul_mem hU0_UT h) (UT3.inv_mem hU0_UT), fun h => by
      have : α1 U = U0⁻¹ * (U0 * α1 U * U0⁻¹) * U0 := by group
      rw [this]; exact UT3.mul_mem (UT3.mul_mem (UT3.inv_mem hU0_UT) h) hU0_UT⟩
  have hd1_in_im : d1 ∈ T3.map α2.toMonoidHom := by
    rcases hM1_m with ⟨D, hD, hDM⟩
    refine ⟨D, hD, ?_⟩
    change U0 * α1 D * U0⁻¹ = d1
    have hDM' : α1 D = M1 := hDM
    rw [hDM']; dsimp only [U0]; rw [show Ub * Ua * M1 * (Ub * Ua)⁻¹ = Ub * (Ua * M1 * Ua⁻¹) * Ub⁻¹ by group, hM1_conj, hUb_d1]
  have hd2_in_im : d2 ∈ T3.map α2.toMonoidHom := by
    rcases hM2_m with ⟨D, hD, hDM⟩
    refine ⟨D, hD, ?_⟩
    change U0 * α1 D * U0⁻¹ = d2
    have hDM' : α1 D = M2 := hDM
    rw [hDM']; dsimp only [U0]; rw [show Ub * Ua * M2 * (Ub * Ua)⁻¹ = Ub * (Ua * M2 * Ua⁻¹) * Ub⁻¹ by group]; exact hUb_N2
  -- Since T3 is abelian and d1, d2 ∈ α2(T3), EVERY element of α2(T3) commutes with d1 and d2, hence lies in T3!
  have hT3_ab : IsMulCommutative T3 := ⟨⟨fun x y => by
    rcases x.2 with ⟨x1, x2, x3, x4, x5, x6⟩; rcases y.2 with ⟨y1, y2, y3, y4, y5, y6⟩
    apply Subtype.ext; apply Subtype.ext; ext i j
    rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
      simp [↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three, x1, x2, x3, x4, x5, x6, y1, y2, y3, y4, y5, y6, mul_comm]⟩⟩
  have hα2_T3_le : T3.map α2.toMonoidHom ≤ T3 := by
    rintro _ ⟨D, hD, rfl⟩
    have hcomm1 : α2 D * d1 = d1 * α2 D := by
      rcases hd1_in_im with ⟨D1, hD1, hD1_eq⟩
      have hD1' : α2 D1 = d1 := hD1_eq
      rw [← hD1', ← map_mul, ← map_mul]
      exact congr_arg α2 (congr_arg Subtype.val (hT3_ab.is_comm.comm ⟨D, hD⟩ ⟨D1, hD1⟩))
    have hcomm2 : α2 D * d2 = d2 * α2 D := by
      rcases hd2_in_im with ⟨D2, hD2, hD2_eq⟩
      have hD2' : α2 D2 = d2 := hD2_eq
      rw [← hD2', ← map_mul, ← map_mul]
      exact congr_arg α2 (congr_arg Subtype.val (hT3_ab.is_comm.comm ⟨D, hD⟩ ⟨D2, hD2⟩))
    have hc1 := congr_arg Subtype.val hcomm1
    have hc2 := congr_arg Subtype.val hcomm2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := congr_fun (congr_fun hc1 0) 1; simp [d1, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
      exact (mul_eq_zero.mp (by linear_combination this : (2 : ZMod p) * (α2 D).1 0 1 = 0)).resolve_left h2ne0
    · have := congr_fun (congr_fun hc2 0) 2; simp [d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
      exact (mul_eq_zero.mp (by linear_combination -this : (2 : ZMod p) * (α2 D).1 0 2 = 0)).resolve_left h2ne0
    · have := congr_fun (congr_fun hc1 1) 0; simp [d1, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
      exact (mul_eq_zero.mp (by linear_combination -this : (2 : ZMod p) * (α2 D).1 1 0 = 0)).resolve_left h2ne0
    · have := congr_fun (congr_fun hc1 1) 2; simp [d1, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
      exact (mul_eq_zero.mp (by linear_combination -this : (2 : ZMod p) * (α2 D).1 1 2 = 0)).resolve_left h2ne0
    · have := congr_fun (congr_fun hc2 2) 0; simp [d2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
      exact (mul_eq_zero.mp (by linear_combination this : (2 : ZMod p) * (α2 D).1 2 0 = 0)).resolve_left h2ne0
    · have := congr_fun (congr_fun hc1 2) 1; simp [d1, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
      exact (mul_eq_zero.mp (by linear_combination this : (2 : ZMod p) * (α2 D).1 2 1 = 0)).resolve_left h2ne0
  have hα2_T3_eq : T3.map α2.toMonoidHom = T3 :=
    Subgroup.eq_of_le_of_card_ge hα2_T3_le (by
      rw [Nat.card_congr (T3.equivMapOfInjective α2.toMonoidHom α2.injective).symm.toEquiv])
  have hα2_T3 : ∀ D : SL(3, ZMod p), D ∈ T3 ↔ α2 D ∈ T3 := fun D => by
    constructor
    · intro hD; exact hα2_T3_le ⟨D, hD, rfl⟩
    · intro hD; rw [← hα2_T3_eq] at hD; rcases hD with ⟨D', hD', hEq⟩; exact (α2.injective hEq) ▸ hD'
  -- Step 5: Either α2 preserves the two T3-eigenspaces L01 and L12 of UT3/Z(UT3), or swaps them!
  -- Define graph automorphism γ(A) = J3 * (Aᵀ)⁻¹ * J3⁻¹ (with J3 = [[0,0,1],[0,-1,0],[1,0,0]] ∈ SL_3),
  -- which preserves UT3 and T3 and SWAPS E01(1) ↔ E12(1)!
  let J3 : SL(3, ZMod p) := ⟨Matrix.of ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]], by rw [Matrix.det_fin_three]; simp⟩
  have hJ3_sq : J3 * J3 = 1 := by
    apply Subtype.ext; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
      simp [J3, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
  have hJ3_inv : J3⁻¹ = J3 := (eq_inv_of_mul_eq_one_left hJ3_sq).symm
  let γ : MulAut (SL(3, ZMod p)) := (invTransposeAut p).trans (MulAut.conj J3)
  have hγ_UT3 : ∀ U : SL(3, ZMod p), U ∈ UT3 ↔ γ U ∈ UT3 := by
    have hdir : ∀ U ∈ UT3, γ U ∈ UT3 := by
      rintro U ⟨u00, u11, u22, u10, u20, u21⟩
      have hUi := UT3.inv_mem ⟨u00, u11, u22, u10, u20, u21⟩
      rcases hUi with ⟨i00, i11, i22, i10, i20, i21⟩
      have hUi_T : (invTransposeAut p U).1 = (U⁻¹.1)ᵀ := rfl
      change J3 * invTransposeAut p U * J3⁻¹ ∈ UT3
      rw [hJ3_inv]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [sl3_val_mul, hUi_T]; simp [-Matrix.SpecialLinearGroup.coe_inv, J3, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
          Fin.sum_univ_three, i00, i11, i22, i10, i20, i21])
    have hγ2 : γ * γ = 1 := by
      apply MulEquiv.ext; intro A; apply Subtype.ext
      change (J3 * invTransposeAut p (J3 * invTransposeAut p A * J3⁻¹) * J3⁻¹).1 = A.1
      have hJ3_it : invTransposeAut p J3 = J3 := by
        apply Subtype.ext; change (J3⁻¹.1)ᵀ = J3.1; rw [hJ3_inv]; ext i j
        rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp [J3]
      rw [map_mul, map_mul, map_inv, hJ3_it, hJ3_inv]
      have hit2 : invTransposeAut p (invTransposeAut p A) = A := (invTransposeAut p).left_inv A
      rw [hit2, ← mul_assoc, ← mul_assoc, hJ3_sq, one_mul, mul_assoc, hJ3_sq, mul_one]
    intro U; refine ⟨hdir U, fun h => ?_⟩
    have h2 := hdir (γ U) h
    have heq : γ (γ U) = U := by
      have := MulEquiv.congr_fun hγ2 U; simpa [MulAut.mul_apply] using this
    rwa [heq] at h2
  have hγ_T3 : ∀ D : SL(3, ZMod p), D ∈ T3 ↔ γ D ∈ T3 := by
    have hdir : ∀ D ∈ T3, γ D ∈ T3 := by
      rintro D hD
      rcases T3.inv_mem hD with ⟨i1, i2, i3, i4, i5, i6⟩
      have hDi_T : (invTransposeAut p D).1 = (D⁻¹.1)ᵀ := rfl
      change J3 * invTransposeAut p D * J3⁻¹ ∈ T3
      rw [hJ3_inv]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [sl3_val_mul, hDi_T]; simp [-Matrix.SpecialLinearGroup.coe_inv, J3, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
          Fin.sum_univ_three, i1, i2, i3, i4, i5, i6])
    have hγ2 : γ * γ = 1 := by
      apply MulEquiv.ext; intro A; apply Subtype.ext
      change (J3 * invTransposeAut p (J3 * invTransposeAut p A * J3⁻¹) * J3⁻¹).1 = A.1
      have hJ3_it : invTransposeAut p J3 = J3 := by
        apply Subtype.ext; change (J3⁻¹.1)ᵀ = J3.1; rw [hJ3_inv]; ext i j
        rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp [J3]
      have hit2 : invTransposeAut p (invTransposeAut p A) = A := (invTransposeAut p).left_inv A
      rw [map_mul, map_mul, map_inv, hJ3_it, hJ3_inv, hit2,
        ← mul_assoc, ← mul_assoc, hJ3_sq, one_mul, mul_assoc, hJ3_sq, mul_one]
    intro D; refine ⟨hdir D, fun h => ?_⟩
    have h2 := hdir (γ D) h
    have heq : γ (γ D) = D := by
      have := MulEquiv.congr_fun hγ2 D; simpa [MulAut.mul_apply] using this
    rwa [heq] at h2
  have hγ_E01 : γ (sl3E01 p 1) = sl3E12 p 1 := by
    have hinv : (sl3E01 p 1)⁻¹ = sl3E01 p (-1) := inv_eq_of_mul_eq_one_left (by rw [sl3E01_mul, neg_add_cancel, sl3E01_zero])
    have hE_T : (invTransposeAut p (sl3E01 p 1)).1 = ((sl3E01 p 1)⁻¹.1)ᵀ := rfl
    apply Subtype.ext; change (J3 * invTransposeAut p (sl3E01 p 1) * J3⁻¹).1 = (sl3E12 p 1).1
    rw [hJ3_inv]; simp only [sl3_val_mul, hE_T, hinv]; ext i j
    rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
      simp [J3, sl3E01, sl3E12, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hcore_inner : ∀ (β : MulAut (SL(3, ZMod p))), (∀ U, U ∈ UT3 ↔ β U ∈ UT3) → (∀ D, D ∈ T3 ↔ β D ∈ T3) → (β (sl3E01 p 1)).1 1 2 = 0 → ∃ D : SL(3, ZMod p), β = MulAut.conj D :=
    aut_SL3_fermat_core_inner p a hp2 hp
  -- Finally, check whether (α2 (sl3E01 1)) 1 2 = 0 or (α2 (sl3E01 1)) 0 1 = 0!
  -- Because d2 inverts E01(1) and fixes E12(1), α2(d2) ∈ T3 has eigenvalues on E01 and E12 equal to (-1, 1) or (1, -1),
  -- so (α2 (E01 1)) has EITHER (1, 2) = 0 OR (0, 1) = 0!
  have hα2_split : (α2 (sl3E01 p 1)).1 1 2 = 0 ∨ (α2 (sl3E01 p 1)).1 0 1 = 0 := by
    set W := α2 (sl3E01 p 1)
    let d3 : SL(3, ZMod p) := ⟨Matrix.diagonal ![-1, -1, 1], by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩
    have hd3_T3 : d3 ∈ T3 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [d3]
    have hd3_sq : d3 ^ 2 = 1 := by
      apply Subtype.ext; rw [sq, sl3_val_mul]; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [d3, Matrix.mul_apply, Fin.sum_univ_three]
    have hd3_ne1 : d3 ≠ 1 := fun h => by
      have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0; simp [d3] at this
      exact h2ne0 (by linear_combination -this)
    have hd3_01 : d3 * sl3E01 p 1 * d3⁻¹ = sl3E01 p 1 := by
      have hinv : d3⁻¹ = d3 := inv_eq_of_mul_eq_one_left (by rwa [← sq])
      rw [hinv]; apply Subtype.ext; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [d3, sl3E01, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    set D3 := α2 d3
    have hD3_T3 : D3 ∈ T3 := (hα2_T3 d3).mp hd3_T3
    have hD3_sq : D3 ^ 2 = 1 := by dsimp only [D3]; rw [← map_pow, hd3_sq, map_one]
    have hD3_ne1 : D3 ≠ 1 := fun h => hd3_ne1 (α2.injective (h.trans (map_one α2).symm))
    have hD3_inv : D3⁻¹ = D3 := inv_eq_of_mul_eq_one_left (by rwa [← sq])
    have hconj3 : D3 * W * D3⁻¹ = W := by dsimp only [D3, W]; rw [← map_inv, ← map_mul, ← map_mul, hd3_01]
    rcases hD3_T3 with ⟨e01, e02, e10, e12, e20, e21⟩
    have hm301 := congr_fun (congr_fun (congr_arg Subtype.val hconj3) 0) 1
    have hm312 := congr_fun (congr_fun (congr_arg Subtype.val hconj3) 1) 2
    rw [hD3_inv] at hm301 hm312
    simp only [sl3_val_mul] at hm301 hm312
    simp [Matrix.mul_apply, Fin.sum_univ_three, e01, e02, e10, e12, e20, e21] at hm301 hm312
    rcases hinv_diag_cases D3 e10 e20 e21 hD3_sq hD3_ne1 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rw [h1, h2] at hm312
      exact Or.inl ((mul_eq_zero.mp (by linear_combination -hm312 : (2 : ZMod p) * W.1 1 2 = 0)).resolve_left h2ne0)
    · rw [h0, h1] at hm301
      exact Or.inr ((mul_eq_zero.mp (by linear_combination -hm301 : (2 : ZMod p) * W.1 0 1 = 0)).resolve_left h2ne0)
    · rw [h1, h2] at hm312
      exact Or.inl ((mul_eq_zero.mp (by linear_combination -hm312 : (2 : ZMod p) * W.1 1 2 = 0)).resolve_left h2ne0)
  rcases hα2_split with h12_zero | h01_zero
  · obtain ⟨D, hD⟩ := hcore_inner α2 hα2_UT3 hα2_T3 h12_zero
    left
    refine ⟨(U0 * A1)⁻¹ * D, MulEquiv.ext fun X => ?_⟩
    have h1 := MulEquiv.congr_fun hD X
    change U0 * (A1 * α X * A1⁻¹) * U0⁻¹ = D * X * D⁻¹ at h1
    change α X = ((U0 * A1)⁻¹ * D) * X * ((U0 * A1)⁻¹ * D)⁻¹
    calc α X = (U0 * A1)⁻¹ * (U0 * (A1 * α X * A1⁻¹) * U0⁻¹) * (U0 * A1) := by group
      _ = (U0 * A1)⁻¹ * (D * X * D⁻¹) * (U0 * A1) := by rw [h1]
      _ = ((U0 * A1)⁻¹ * D) * X * ((U0 * A1)⁻¹ * D)⁻¹ := by group
  · -- Swap via γ: (α2.trans γ) fixes UT3 and T3 and has ((α2.trans γ) (E01 1)) 1 2 = 0!
    let α3 : MulAut (SL(3, ZMod p)) := α2.trans γ
    have hα3_UT3 : ∀ U, U ∈ UT3 ↔ α3 U ∈ UT3 := fun U => (hα2_UT3 U).trans (hγ_UT3 (α2 U))
    have hα3_T3 : ∀ D, D ∈ T3 ↔ α3 D ∈ T3 := fun D => (hα2_T3 D).trans (hγ_T3 (α2 D))
    have hα3_12_zero : (α3 (sl3E01 p 1)).1 1 2 = 0 := by
      have hW_U : α2 (sl3E01 p 1) ∈ UT3 := (hα2_UT3 _).mp (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sl3E01])
      have hW_inv_U : (α2 (sl3E01 p 1))⁻¹ ∈ UT3 := UT3.inv_mem hW_U
      have hWi_01 : (α2 (sl3E01 p 1))⁻¹.1 0 1 = 0 := by
        have hm := congr_fun (congr_fun (congr_arg Subtype.val (mul_inv_cancel (α2 (sl3E01 p 1)))) 0) 1
        simp only [sl3_val_mul, sl3_val_one] at hm
        rcases hW_U with ⟨a00, a11, a22, a10, a20, a21⟩
        rcases hW_inv_U with ⟨b00, b11, b22, b10, b20, b21⟩
        simp [-Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_three, a00, a11, a22, a10, a20, a21, b00, b11, b22, b10, b20, b21, h01_zero] at hm
        exact hm
      change (J3.1 * ((α2 (sl3E01 p 1))⁻¹.1)ᵀ * J3⁻¹.1) 1 2 = 0
      rw [hJ3_inv]
      simp [-Matrix.SpecialLinearGroup.coe_inv, J3, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hWi_01]
    obtain ⟨D, hD⟩ := hcore_inner α3 hα3_UT3 hα3_T3 hα3_12_zero
    right
    -- α3 = MulAut.conj D ⇒ α2 = (MulAut.conj D).trans γ (since γ^2 = 1) = (MulAut.conj (D * J3)).trans (invTransposeAut p)?
    -- Careful with composition order: (invTransposeAut p) (J3⁻¹ * D * X * D⁻¹ * J3) = (invTransposeAut p (J3⁻¹ * D)) * (invTransposeAut p X) * ...!
    let B : SL(3, ZMod p) := invTransposeAut p (J3 * D⁻¹)
    -- Check: α2 X = γ (D * X * D⁻¹) = J3 * invTransposeAut (D * X * D⁻¹) * J3⁻¹
    --            = (J3 * invTransposeAut D) * (invTransposeAut X) * (J3 * invTransposeAut D)⁻¹!
    -- Thus α X = (U0 * A1)⁻¹ * α2 X * (U0 * A1) = invTransposeAut (A * X * A⁻¹) for A = invTransposeAut ((U0 * A1)⁻¹ * J3 * invTransposeAut D)!
    let A_out : SL(3, ZMod p) := invTransposeAut p ((U0 * A1)⁻¹ * J3 * invTransposeAut p D)
    refine ⟨A_out, MulEquiv.ext fun X => ?_⟩
    have h1 := MulEquiv.congr_fun hD X
    change J3 * invTransposeAut p (U0 * (A1 * α X * A1⁻¹) * U0⁻¹) * J3⁻¹ = D * X * D⁻¹ at h1
    have h2 : invTransposeAut p (U0 * (A1 * α X * A1⁻¹) * U0⁻¹) = J3⁻¹ * D * X * D⁻¹ * J3 := by
      calc invTransposeAut p (U0 * (A1 * α X * A1⁻¹) * U0⁻¹)
          = J3⁻¹ * (J3 * invTransposeAut p (U0 * (A1 * α X * A1⁻¹) * U0⁻¹) * J3⁻¹) * J3 := by group
        _ = J3⁻¹ * (D * X * D⁻¹) * J3 := by rw [h1]
        _ = J3⁻¹ * D * X * D⁻¹ * J3 := by group
    have h3 := congr_arg (invTransposeAut p) h2
    change (invTransposeAut p).invFun ((invTransposeAut p).toFun _) = _ at h3
    rw [(invTransposeAut p).left_inv] at h3
    have hJ3_it : invTransposeAut p J3 = J3 := by
      apply Subtype.ext; change (J3⁻¹.1)ᵀ = J3.1; rw [hJ3_inv]; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp [J3]
    have hα_eq : α X = ((U0 * A1)⁻¹ * J3 * invTransposeAut p D) * invTransposeAut p X *
        ((U0 * A1)⁻¹ * J3 * invTransposeAut p D)⁻¹ := by
      rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hJ3_it, hJ3_inv] at h3
      calc α X = (U0 * A1)⁻¹ * (U0 * (A1 * α X * A1⁻¹) * U0⁻¹) * (U0 * A1) := by group
        _ = (U0 * A1)⁻¹ * (J3 * invTransposeAut p D * invTransposeAut p X * (invTransposeAut p D)⁻¹ * J3) * (U0 * A1) := by rw [h3]
        _ = (U0 * A1)⁻¹ * (J3 * invTransposeAut p D * invTransposeAut p X * (invTransposeAut p D)⁻¹ * J3⁻¹) * (U0 * A1) := by rw [hJ3_inv]
        _ = ((U0 * A1)⁻¹ * J3 * invTransposeAut p D) * invTransposeAut p X *
            ((U0 * A1)⁻¹ * J3 * invTransposeAut p D)⁻¹ := by group
    rw [hα_eq]
    change _ = invTransposeAut p (A_out * X * A_out⁻¹)
    rw [map_mul, map_mul, map_inv]
    have hinv_it : ∀ Y, invTransposeAut p (invTransposeAut p Y) = Y := fun Y => (invTransposeAut p).left_inv Y
    dsimp only [A_out]; rw [hinv_it]

end SL3Automorphisms

section PSL3OvergroupExclusion

set_option maxHeartbeats 800000 in
/-- **Proposition 4.3(1)–(2) (proper overgroup case)**: for every odd prime `p` with `p - 1 = 2^a`,
no proper almost-simple overgroup `G > S ≃* PSL(3, ZMod p)` satisfies Property `(R)`. -/
theorem not_hasPropertyR_PSL3_fermat_overgroup (p a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hp : p - 1 = 2 ^ a) (G : Type*) [Group G] [Finite G] (S : Subgroup G)
    (hAS : IsAlmostSimpleWithSocle G S) (eS : S ≃* PSL(3, ZMod p)) (hprop : S ≠ ⊤) :
    ¬ HasPropertyR G := by
  intro hR
  haveI : S.Normal := hAS.1
  have hp_prime : p.Prime := Fact.out
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  -- Identify S with SL(3, ZMod p) (since Z(SL_3(p)) = ⊥)!
  let ePSL_SL : PSL(3, ZMod p) ≃* SL(3, ZMod p) :=
    (QuotientGroup.quotientMulEquivOfEq (sl3_center_bot_of_fermat p a hp)).trans QuotientGroup.quotientBot
  let eSL : S ≃* SL(3, ZMod p) := eS.trans ePSL_SL
  let ι : SL(3, ZMod p) →* G := S.subtype.comp eSL.symm.toMonoidHom
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp eSL.symm.injective
  -- Pick g0 ∈ G \ S!
  have hex_out : ∃ g0 : G, g0 ∉ S := by
    by_contra hall; push Not at hall
    exact hprop (eq_top_iff.mpr fun g _ => hall g)
  obtain ⟨g0, hg0_notS⟩ := hex_out
  -- Conjugation by g0 on S ≃* SL(3, ZMod p) is an outer automorphism, hence (MulAut.conj A0).trans (invTransposeAut p)!
  let α0 : MulAut (SL(3, ZMod p)) :=
    { toFun := fun X => eSL ⟨g0 * ι X * g0⁻¹, hAS.1.conj_mem (ι X) (eSL.symm X).2 g0⟩
      invFun := fun X => eSL ⟨g0⁻¹ * ι X * g0, by simpa [mul_assoc] using hAS.1.conj_mem' (ι X) (eSL.symm X).2 g0⟩
      left_inv := fun X => by
        apply eSL.symm.injective; apply Subtype.ext
        simp only [ι, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]; group
      right_inv := fun X => by
        apply eSL.symm.injective; apply Subtype.ext
        simp only [ι, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]; group
      map_mul' := fun X Y => by
        apply eSL.symm.injective; apply Subtype.ext
        simp only [map_mul, ι, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
          Subgroup.coe_mul]; group }
  have hα0_outer : ∃ A0 : SL(3, ZMod p), α0 = (MulAut.conj A0).trans (invTransposeAut p) := by
    rcases aut_SL3_fermat_eq_inn_or_graph p a hp2 hp α0 with ⟨A0, hA0⟩ | h
    · exfalso
      have hcent : (ι A0)⁻¹ * g0 ∈ Subgroup.centralizer (S : Set G) := by
        rw [Subgroup.mem_centralizer_iff]; intro s hs
        have h1 := MulEquiv.congr_fun hA0 (eSL ⟨s, hs⟩)
        have h2 : g0 * s * g0⁻¹ = ι A0 * s * (ι A0)⁻¹ := by
          have := congr_arg ι h1; simpa [α0, ι] using this
        calc s * ((ι A0)⁻¹ * g0) = (ι A0)⁻¹ * (ι A0 * s * (ι A0)⁻¹) * g0 := by group
          _ = (ι A0)⁻¹ * (g0 * s * g0⁻¹) * g0 := by rw [← h2]
          _ = (ι A0)⁻¹ * g0 * s := by group
      rw [hAS.2.2.2, Subgroup.mem_bot] at hcent
      have hg0_eq : g0 = ι A0 := eq_of_inv_mul_eq_one hcent |>.symm
      exact hg0_notS (hg0_eq ▸ (eSL.symm A0).2)
    · exact h
  obtain ⟨A0, hA0⟩ := hα0_outer
  -- Adjust g0 to c := ι (diag(J2, 1)) * (ι (invTransposeAut A0))⁻¹ * g0 so that c acts on SL_3(p) as diag(J2, 1) * (Xᵀ)⁻¹ * diag(J2, 1)⁻¹!
  let J2 : SL(3, ZMod p) := ⟨Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
  let c : G := ι J2 * (ι (invTransposeAut p A0))⁻¹ * g0
  have hc_notS : c ∉ S := fun hcS => hg0_notS (by
    have h1 : g0 = (ι J2 * (ι (invTransposeAut p A0))⁻¹)⁻¹ * c := by dsimp only [c]; group
    rw [h1]; exact S.mul_mem (S.inv_mem (S.mul_mem (eSL.symm J2).2 (S.inv_mem (eSL.symm _).2))) hcS)
  have hc_act : ∀ X : SL(3, ZMod p), c * ι X * c⁻¹ = ι (J2 * invTransposeAut p X * J2⁻¹) := fun X => by
    have hg0_X : g0 * ι X * g0⁻¹ = ι (invTransposeAut p (A0 * X * A0⁻¹)) := by
      have := congr_arg ι (MulEquiv.congr_fun hA0 X); simpa [α0, ι] using this
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv] at hg0_X
    rw [map_mul, map_mul, map_inv]
    dsimp only [c]
    calc ι J2 * (ι (invTransposeAut p A0))⁻¹ * g0 * ι X * (ι J2 * (ι (invTransposeAut p A0))⁻¹ * g0)⁻¹
        = ι J2 * (ι (invTransposeAut p A0))⁻¹ * (g0 * ι X * g0⁻¹) * ι (invTransposeAut p A0) * (ι J2)⁻¹ := by group
      _ = ι J2 * (ι (invTransposeAut p A0))⁻¹ * (ι (invTransposeAut p A0) * ι (invTransposeAut p X) * (ι (invTransposeAut p A0))⁻¹) *
            ι (invTransposeAut p A0) * (ι J2)⁻¹ := by rw [hg0_X]
      _ = ι J2 * ι (invTransposeAut p X) * (ι J2)⁻¹ := by group
  -- Compute c^2 = ι (diag(-1, -1, 1))!
  let negI2 : SL(3, ZMod p) := ⟨Matrix.diagonal ![-1, -1, 1], by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩
  have hJ2_it : invTransposeAut p J2 = J2 := by
    have hinv : J2⁻¹ = ⟨Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩ := by
      apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
      change Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] * J2.1 = 1
      ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [J2, Matrix.mul_apply, Fin.sum_univ_three]
    apply Subtype.ext; change (J2⁻¹.1)ᵀ = J2.1; rw [hinv]; ext i j
    rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp [J2]
  have hJ2_sq : J2 * J2 = negI2 := by
    apply Subtype.ext; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
      simp [J2, negI2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
  have hc_sq : c ^ 2 = ι negI2 := by
    have hcent : (ι negI2)⁻¹ * c ^ 2 ∈ Subgroup.centralizer (S : Set G) := by
      rw [Subgroup.mem_centralizer_iff]; intro s hs
      set X := eSL ⟨s, hs⟩
      have hs_eq : ι X = s := by simp [ι, X]
      have hc2_X : c ^ 2 * s * (c ^ 2)⁻¹ = ι negI2 * s * (ι negI2)⁻¹ := by
        rw [← hs_eq, sq]
        calc c * c * ι X * (c * c)⁻¹ = c * (c * ι X * c⁻¹) * c⁻¹ := by group
          _ = c * ι (J2 * invTransposeAut p X * J2⁻¹) * c⁻¹ := by rw [hc_act X]
          _ = ι (J2 * invTransposeAut p (J2 * invTransposeAut p X * J2⁻¹) * J2⁻¹) := hc_act _
          _ = ι (negI2 * X * negI2⁻¹) := by
              congr 1
              have hit2 : invTransposeAut p (invTransposeAut p X) = X := (invTransposeAut p).left_inv X
              calc J2 * invTransposeAut p (J2 * invTransposeAut p X * J2⁻¹) * J2⁻¹
                  = J2 * (J2 * X * J2⁻¹) * J2⁻¹ := by rw [map_mul, map_mul, map_inv, hJ2_it, hit2]
                _ = (J2 * J2) * X * (J2 * J2)⁻¹ := by group
                _ = negI2 * X * negI2⁻¹ := by rw [hJ2_sq]
          _ = ι negI2 * ι X * (ι negI2)⁻¹ := by rw [map_mul, map_mul, map_inv]
      calc s * ((ι negI2)⁻¹ * c ^ 2) = (ι negI2)⁻¹ * (ι negI2 * s * (ι negI2)⁻¹) * c ^ 2 := by group
        _ = (ι negI2)⁻¹ * (c ^ 2 * s * (c ^ 2)⁻¹) * c ^ 2 := by rw [← hc2_X]
        _ = (ι negI2)⁻¹ * c ^ 2 * s := by group
    rw [hAS.2.2.2, Subgroup.mem_bot] at hcent
    exact (eq_of_inv_mul_eq_one hcent).symm
  -- Also G / S ≃* C_2 (every g ∈ G either lies in S or g * c⁻¹ ∈ S)!
  have hGS_card2 : Nat.card (G ⧸ S) = 2 := by
    have hsurj : ∀ g : G, g ∈ S ∨ c⁻¹ * g ∈ S := by
      intro g
      let αg : MulAut (SL(3, ZMod p)) :=
        { toFun := fun X => eSL ⟨g * ι X * g⁻¹, hAS.1.conj_mem (ι X) (eSL.symm X).2 g⟩
          invFun := fun X => eSL ⟨g⁻¹ * ι X * g, by simpa [mul_assoc] using hAS.1.conj_mem' (ι X) (eSL.symm X).2 g⟩
          left_inv := fun X => by
            apply eSL.symm.injective; apply Subtype.ext
            simp only [ι, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]; group
          right_inv := fun X => by
            apply eSL.symm.injective; apply Subtype.ext
            simp only [ι, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]; group
          map_mul' := fun X Y => by
            apply eSL.symm.injective; apply Subtype.ext
            simp only [map_mul, ι, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
              Subgroup.coe_mul]; group }
      rcases aut_SL3_fermat_eq_inn_or_graph p a hp2 hp αg with ⟨A, hA⟩ | ⟨A, hA⟩
      · left
        have hcent : (ι A)⁻¹ * g ∈ Subgroup.centralizer (S : Set G) := by
          rw [Subgroup.mem_centralizer_iff]; intro s hs
          have h1 := congr_arg ι (MulEquiv.congr_fun hA (eSL ⟨s, hs⟩))
          have h2 : g * s * g⁻¹ = ι A * s * (ι A)⁻¹ := by simpa [αg, ι] using h1
          calc s * ((ι A)⁻¹ * g) = (ι A)⁻¹ * (ι A * s * (ι A)⁻¹) * g := by group
            _ = (ι A)⁻¹ * (g * s * g⁻¹) * g := by rw [← h2]
            _ = (ι A)⁻¹ * g * s := by group
        rw [hAS.2.2.2, Subgroup.mem_bot] at hcent
        exact (eq_of_inv_mul_eq_one hcent).symm ▸ (eSL.symm A).2
      · right
        -- c⁻¹ * g acts on SL_3(p) by an inner automorphism!
        let B : SL(3, ZMod p) := J2⁻¹ * A
        have hcent : (ι B)⁻¹ * (c⁻¹ * g) ∈ Subgroup.centralizer (S : Set G) := by
          rw [Subgroup.mem_centralizer_iff]; intro s hs
          set X := eSL ⟨s, hs⟩
          have hs_eq : ι X = s := by simp [ι, X]
          have hgX : g * s * g⁻¹ = ι (invTransposeAut p (A * X * A⁻¹)) := by
            have := congr_arg ι (MulEquiv.congr_fun hA X); rw [← hs_eq]; simpa [αg, ι] using this
          have hcgX : (c⁻¹ * g) * s * (c⁻¹ * g)⁻¹ = ι B * s * (ι B)⁻¹ := by
            have h1 : c * (ι (B * X * B⁻¹)) * c⁻¹ = g * s * g⁻¹ := by
              rw [hc_act, hgX]; congr 1
              calc J2 * invTransposeAut p (B * X * B⁻¹) * J2⁻¹
                  = J2 * (invTransposeAut p B * invTransposeAut p X * (invTransposeAut p B)⁻¹) * J2⁻¹ := by rw [map_mul, map_mul, map_inv]
                _ = J2 * (J2⁻¹ * invTransposeAut p A * invTransposeAut p X * (invTransposeAut p A)⁻¹ * J2) * J2⁻¹ := by
                    dsimp only [B]; rw [map_mul, map_inv, hJ2_it]; group
                _ = invTransposeAut p A * invTransposeAut p X * (invTransposeAut p A)⁻¹ := by group
                _ = invTransposeAut p (A * X * A⁻¹) := by rw [map_mul, map_mul, map_inv]
            have h2 : (c⁻¹ * g) * s * (c⁻¹ * g)⁻¹ = ι (B * X * B⁻¹) := by
              calc (c⁻¹ * g) * s * (c⁻¹ * g)⁻¹ = c⁻¹ * (g * s * g⁻¹) * c := by group
                _ = c⁻¹ * (c * ι (B * X * B⁻¹) * c⁻¹) * c := by rw [← h1]
                _ = ι (B * X * B⁻¹) := by group
            rw [h2, map_mul, map_mul, map_inv, hs_eq]
          calc s * ((ι B)⁻¹ * (c⁻¹ * g)) = (ι B)⁻¹ * (ι B * s * (ι B)⁻¹) * (c⁻¹ * g) := by group
            _ = (ι B)⁻¹ * ((c⁻¹ * g) * s * (c⁻¹ * g)⁻¹) * (c⁻¹ * g) := by rw [← hcgX]
            _ = (ι B)⁻¹ * (c⁻¹ * g) * s := by group
        rw [hAS.2.2.2, Subgroup.mem_bot] at hcent
        exact (eq_of_inv_mul_eq_one hcent).symm ▸ (eSL.symm B).2
    let e2 : Bool ≃ G ⧸ S :=
      Equiv.ofBijective (fun b => if b then QuotientGroup.mk c else 1)
        ⟨fun b₁ b₂ h => by
          cases b₁ <;> cases b₂ <;> try rfl
          · exfalso; simp only [↓reduceIte, Bool.false_eq_true] at h
            exact hc_notS ((QuotientGroup.eq_one_iff c).mp h.symm)
          · exfalso; simp only [↓reduceIte, Bool.false_eq_true] at h
            exact hc_notS ((QuotientGroup.eq_one_iff c).mp h),
         fun q => by
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
          rcases hsurj g with hS | hcS
          · exact ⟨false, by simp [(QuotientGroup.eq_one_iff g).mpr hS]⟩
          · exact ⟨true, by simp only [↓reduceIte]; exact QuotientGroup.eq.mpr hcS⟩⟩
    rw [← Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_bool]
  -- Now split: p ≥ 5 (a ≥ 2) vs p = 3 (a = 1)!
  by_cases ha2 : 2 ≤ a
  · -- Case p ≥ 5 (4 ∣ p - 1): pick u ∈ (ZMod p)ˣ of order 4 (u^2 = -1), s := ι(diag(u, u, -1))!
    -- Then ⟨c, s⟩ ≅ Q_8 centralizes ι(sl3E01 1) of odd order p, violating HasConditionF G!
    have h4_dvd : 4 ∣ Nat.card (ZMod p)ˣ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card, hp]
      exact Nat.pow_dvd_pow 2 ha2
    obtain ⟨g0_u, hg0_gen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord_g0 : orderOf g0_u = 2 ^ a := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg0_gen, Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card, hp]
    let u : (ZMod p)ˣ := g0_u ^ (2 ^ (a - 2))
    have hu_ord : orderOf u = 4 := by
      rw [orderOf_pow, hord_g0]
      have hd : 2 ^ (a - 2) ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.gcd_eq_right hd]
      have : 2 ^ a = 2 ^ (a - 2) * 4 := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show a - 2 + 2 = a by omega]
      rw [this, Nat.mul_div_cancel_left _ (pow_pos (by decide) _)]
    have hu_sq : (u : ZMod p) ^ 2 = -1 := by
      have hu4 : (u : ZMod p) ^ 4 = 1 := by
        have := pow_orderOf_eq_one u; rw [hu_ord] at this; simpa using congr_arg Units.val this
      have hsq : ((u : ZMod p) ^ 2) ^ 2 = 1 := by linear_combination hu4
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exfalso
        have hu2 : u ^ 2 = 1 := Units.ext (by simpa using h1)
        have := orderOf_dvd_of_pow_eq_one hu2; rw [hu_ord] at this; exact (by decide : ¬ 4 ∣ 2) this
      · exact hm1
    let sM : SL(3, ZMod p) := ⟨Matrix.diagonal ![(u : ZMod p), (u : ZMod p), -1], by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      change (u : ZMod p) * (u : ZMod p) * (-1) = 1; rw [← sq, hu_sq]; ring⟩
    let s : G := ι sM
    have hs_sq : s ^ 2 = ι negI2 := by
      dsimp only [s]; rw [← map_pow, sq]; congr 1; apply Subtype.ext; simp only [sl3_val_mul]; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [sM, negI2, Matrix.mul_apply, Fin.sum_univ_three, show (u : ZMod p) * (u : ZMod p) = -1 by simpa [sq] using hu_sq]
    have hcs_inv : c * s * c⁻¹ = s⁻¹ := by
      dsimp only [s]; rw [hc_act sM, ← map_inv]; congr 1
      have hsM_inv : sM⁻¹ = ⟨Matrix.diagonal ![-(u : ZMod p), -(u : ZMod p), -1], by
          rw [Matrix.det_diagonal, Fin.prod_univ_three]
          change -(u : ZMod p) * -(u : ZMod p) * (-1) = 1; linear_combination -(hu_sq)⟩ := by
        apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
        change Matrix.diagonal ![-(u : ZMod p), -(u : ZMod p), -1] * sM.1 = 1
        ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [sM, Matrix.mul_apply, Fin.sum_univ_three, show (u : ZMod p) * (u : ZMod p) = -1 by simpa [sq] using hu_sq]
      have hJ2_inv : J2⁻¹ = ⟨Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩ := by
        apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
        change Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] * J2.1 = 1
        ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [J2, Matrix.mul_apply, Fin.sum_univ_three]
      have hsM_it : invTransposeAut p sM = sM⁻¹ := by
        apply Subtype.ext; change (sM⁻¹.1)ᵀ = sM⁻¹.1; rw [hsM_inv]; ext i j
        rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp
      rw [hsM_it]; apply Subtype.ext; simp only [sl3_val_mul]; rw [hsM_inv, hJ2_inv]; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [J2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    -- Both c and s commute with x := ι (sl3E01 p 1) (order p, odd)!
    let x : G := ι (sl3E01 p 1)
    have hx_ord : orderOf x = p := by
      rw [orderOf_injective ι hι_inj]
      have hp_pow : (sl3E01 p 1) ^ p = 1 := by
        have hpow : ∀ n : ℕ, (sl3E01 p 1) ^ n = sl3E01 p (n : ZMod p) := fun n => by
          induction n with
          | zero => simp [sl3E01_zero]
          | succ n ih => rw [pow_succ, ih, sl3E01_mul, Nat.cast_succ]
        rw [hpow p, ZMod.natCast_self, sl3E01_zero]
      exact orderOf_eq_prime hp_pow (fun h => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [sl3E01] using congr_fun (congr_fun (congr_arg Subtype.val h) 0) 1))
    have hx_ne1 : x ≠ 1 := fun h => hp_prime.ne_one (by rw [h, orderOf_one] at hx_ord; exact hx_ord.symm)
    have hx_cop : Nat.Coprime (orderOf x) 2 := by rw [hx_ord]; exact (Nat.coprime_primes hp_prime Nat.prime_two).mpr hp2
    have hc_comm_x : x * c = c * x := by
      have h1 : c * x * c⁻¹ = x := by
        dsimp only [x]; rw [hc_act]; congr 1
        have hinv1 : (sl3E01 p 1)⁻¹ = sl3E01 p (-1) := inv_eq_of_mul_eq_one_left (by rw [sl3E01_mul, neg_add_cancel, sl3E01_zero])
        have hJ2_inv : J2⁻¹ = ⟨Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩ := by
          apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
          change Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] * J2.1 = 1
          ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
            simp [J2, Matrix.mul_apply, Fin.sum_univ_three]
        have hE01_it : invTransposeAut p (sl3E01 p 1) = sl3E10 p (-1) := by
          apply Subtype.ext; change ((sl3E01 p 1)⁻¹.1)ᵀ = (sl3E10 p (-1)).1; rw [hinv1]; ext i j
          rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp [sl3E01, sl3E10]
        rw [hE01_it]; apply Subtype.ext; simp only [sl3_val_mul]; rw [hJ2_inv]; ext i j
        rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [J2, sl3E01, sl3E10, Matrix.mul_apply, Fin.sum_univ_three]
      calc x * c = (c * x * c⁻¹) * c := by rw [h1]
        _ = c * x := by group
    have hs_comm_x : x * s = s * x := by
      dsimp only [x, s]; rw [← map_mul, ← map_mul]; congr 1
      apply Subtype.ext; simp only [sl3_val_mul]; dsimp only [sM]; generalize (u : ZMod p) = uv
      ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [sl3E01, Matrix.mul_apply, Fin.sum_univ_three]
    -- The subgroup K = ⟨c, s⟩ ≤ C_G(x) is a nonabelian 2-group (since c*s*c⁻¹ = s⁻¹ ≠ s, s^4 = 1, c^2 = s^2), contradicting HasConditionF G!
    have hs_ne_inv : s ≠ s⁻¹ := fun h => by
      have hs2_1 : s ^ 2 = 1 := by rw [sq]; conv_rhs => rw [← mul_inv_cancel s, ← h]
      rw [hs_sq] at hs2_1
      have hneg1 : negI2 = 1 := hι_inj (hs2_1.trans (map_one ι).symm)
      have := congr_fun (congr_fun (congr_arg Subtype.val hneg1) 0) 0; simp [negI2] at this
      exact h2ne0 (by linear_combination -this)
    have hcs_ncomm : c * s ≠ s * c := fun h => hs_ne_inv (by
      have h1 : c * s * c⁻¹ = s := calc c * s * c⁻¹ = s * c * c⁻¹ := by rw [h]
        _ = s := by group
      exact h1.symm.trans hcs_inv)
    let C := Subgroup.centralizer ({x} : Set G)
    let cC : C := ⟨c, Subgroup.mem_centralizer_iff.mpr fun w hw => by rw [Set.mem_singleton_iff] at hw; subst hw; exact hc_comm_x⟩
    let sC : C := ⟨s, Subgroup.mem_centralizer_iff.mpr fun w hw => by rw [Set.mem_singleton_iff] at hw; subst hw; exact hs_comm_x⟩
    let Q8 : Subgroup C := Subgroup.closure {cC, sC}
    have hQ8_2p : IsPGroup 2 Q8 := by
      have hs4 : sC ^ 4 = 1 := Subtype.ext (by
        change s ^ 4 = 1; rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, hs_sq, ← map_mul]
        have : negI2 * negI2 = 1 := by
          apply Subtype.ext; ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
            simp [negI2, ↓sl3_val_mul, Matrix.mul_apply, Fin.sum_univ_three]
        rw [this, map_one])
      have hc2_s2 : cC ^ 2 = sC ^ 2 := Subtype.ext (hc_sq.trans hs_sq.symm)
      have hcs : cC * sC = sC ^ 3 * cC := Subtype.ext (by
        change c * s = s ^ 3 * c
        have h1 : c * s = s⁻¹ * c := by rw [← hcs_inv]; group
        have hs3 : s⁻¹ = s ^ 3 := by
          apply inv_eq_of_mul_eq_one_left; rw [← pow_succ]; exact congr_arg Subtype.val hs4
        rw [h1, hs3])
      let Sset : Set C := {g | ∃ (i : Fin 4) (j : Fin 2), g = sC ^ i.val * cC ^ j.val}
      have hQ8_le : ∀ g ∈ Q8, g ∈ Sset := by
        have hmul_s : ∀ g ∈ Sset, g * sC ∈ Sset := by
          rintro _ ⟨i, j, rfl⟩
          fin_cases j
          · refine ⟨⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩, 0, ?_⟩
            simp only [Fin.val_zero, pow_zero, mul_one, ← pow_succ]
            by_cases hi : i.val + 1 < 4
            · rw [Nat.mod_eq_of_lt hi]
            · rw [show i.val + 1 = 4 by omega, Nat.mod_self, pow_zero, hs4]
          · refine ⟨⟨(i.val + 3) % 4, Nat.mod_lt _ (by decide)⟩, 1, ?_⟩
            simp only [Fin.val_one, pow_one]
            rw [mul_assoc, hcs, ← mul_assoc, ← pow_add]
            congr 1
            calc sC ^ (i.val + 3) = sC ^ (4 * ((i.val + 3) / 4) + (i.val + 3) % 4) := by rw [Nat.div_add_mod]
              _ = (sC ^ 4) ^ ((i.val + 3) / 4) * sC ^ ((i.val + 3) % 4) := by rw [pow_add, pow_mul]
              _ = sC ^ ((i.val + 3) % 4) := by rw [hs4, one_pow, one_mul]
        have hmul_c : ∀ g ∈ Sset, g * cC ∈ Sset := by
          rintro _ ⟨i, j, rfl⟩
          fin_cases j
          · exact ⟨i, 1, by simp⟩
          · refine ⟨⟨(i.val + 2) % 4, Nat.mod_lt _ (by decide)⟩, 0, ?_⟩
            simp only [Fin.val_one, Fin.val_zero, pow_one, pow_zero, mul_one, mul_assoc, ← sq, hc2_s2, ← pow_add]
            calc sC ^ (i.val + 2) = sC ^ (4 * ((i.val + 2) / 4) + (i.val + 2) % 4) := by rw [Nat.div_add_mod]
              _ = (sC ^ 4) ^ ((i.val + 2) / 4) * sC ^ ((i.val + 2) % 4) := by rw [pow_add, pow_mul]
              _ = sC ^ ((i.val + 2) % 4) := by rw [hs4, one_pow, one_mul]
        intro g hg
        have hright : ∀ g ∈ Q8, ∀ y ∈ Sset, y * g ∈ Sset := fun g hg => by
          induction hg using Subgroup.closure_induction with
          | mem a ha =>
            intro y hy; rcases ha with rfl | rfl
            · exact hmul_c y hy
            · exact hmul_s y hy
          | one => intro y hy; simpa using hy
          | mul a b _ _ iha ihb => intro y hy; rw [← mul_assoc]; exact ihb _ (iha y hy)
          | inv a _ iha =>
            intro y hy
            let _ : Fintype C := Fintype.ofFinite C
            have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
              apply inv_eq_of_mul_eq_one_left; rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
            rw [hinv]
            have hpow : ∀ k : ℕ, ∀ z ∈ Sset, z * a ^ k ∈ Sset := fun k => by
              induction k with
              | zero => intro z hz; simpa using hz
              | succ k ihk => intro z hz; rw [pow_succ, ← mul_assoc]; exact iha _ (ihk z hz)
            exact hpow (orderOf a - 1) y hy
        simpa using hright g hg 1 ⟨0, 0, by simp⟩
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      intro ⟨g, hg⟩
      rcases hQ8_le g hg with ⟨i, j, rfl⟩
      have hg4 : (sC ^ i.val * cC ^ j.val) ^ 4 = 1 := by
        fin_cases j
        · simp only [Fin.val_zero, pow_zero, mul_one]
          rw [← pow_mul, mul_comm i.val 4, pow_mul, hs4, one_pow]
        · simp only [Fin.val_one, pow_one]
          have h2 : (sC ^ i.val * cC) ^ 2 = sC ^ 2 := by
            have hsc_comm : cC * sC ^ i.val = sC ^ (3 * i.val) * cC := by
              induction i.val with
              | zero => simp
              | succ k ih =>
                rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcs, ← mul_assoc, ← pow_add, show 3 * k + 3 = 3 * (k + 1) by omega]
            rw [sq, mul_assoc, ← mul_assoc cC, hsc_comm, ← mul_assoc, ← mul_assoc, ← pow_add, mul_assoc, ← sq, hc2_s2, ← pow_add]
            rw [show i.val + 3 * i.val + 2 = 4 * i.val + 2 by omega, pow_add, pow_mul, hs4, one_pow, one_mul]
          calc (sC ^ i.val * cC) ^ 4 = ((sC ^ i.val * cC) ^ 2) ^ 2 := by rw [← pow_mul]
            _ = (sC ^ 2) ^ 2 := by rw [h2]
            _ = sC ^ 4 := by rw [← pow_mul]
            _ = 1 := hs4
      have hg4' : (⟨sC ^ i.val * cC ^ j.val, hg⟩ : Q8) ^ 4 = 1 := Subtype.ext hg4
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf (⟨sC ^ i.val * cC ^ j.val, hg⟩ : Q8) ∣ 2 ^ 2 from orderOf_dvd_of_pow_eq_one hg4')
      exact ⟨k, by rw [← hk, pow_orderOf_eq_one]⟩
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨Q2, hQ2⟩ := hQ8_2p.exists_le_sylow
    have h2_dvd_G : 2 ∣ Nat.card G := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup S; rw [hGS_card2] at h1; exact ⟨Nat.card S, h1⟩
    have hQ8G_p : IsPGroup 2 (Q8.map C.subtype) :=
      hQ8_2p.of_surjective (Q8.equivMapOfInjective C.subtype C.subtype_injective).toMonoidHom
        (Q8.equivMapOfInjective C.subtype C.subtype_injective).surjective
    obtain ⟨P2G, hP2G⟩ := hQ8G_p.exists_le_sylow
    have hP2G_nc : ¬ IsCyclic P2G := fun hcyc => by
      have hab := hcyc.isMulCommutative
      have hcP : c ∈ (P2G : Subgroup G) := hP2G ⟨cC, Subgroup.subset_closure (by simp), rfl⟩
      have hsP : s ∈ (P2G : Subgroup G) := hP2G ⟨sC, Subgroup.subset_closure (by simp), rfl⟩
      exact hcs_ncomm (congr_arg Subtype.val (hab.is_comm.comm ⟨c, hcP⟩ ⟨s, hsP⟩))
    have hF2 : HasLocalConditionF G 2 := (thm_1_1_local_proved.1.mp hR 2 h2_dvd_G P2G hP2G_nc).1
    have hQ2_cyc : IsCyclic Q2 := hF2 x hx_ne1 hx_cop Q2
    have hQ2_ab : IsMulCommutative Q2 := inferInstance
    have hcQ : cC ∈ (Q2 : Subgroup C) := hQ2 (Subgroup.subset_closure (by simp))
    have hsQ : sC ∈ (Q2 : Subgroup C) := hQ2 (Subgroup.subset_closure (by simp))
    have hcomm_cs : c * s = s * c := congr_arg (fun z : Q2 => z.1.1) (hQ2_ab.is_comm.comm ⟨cC, hcQ⟩ ⟨sC, hsQ⟩)
    exact hcs_ncomm hcomm_cs
  · -- Case p = 3 (a = 1): G = PSL_3(3).2!
    -- Show P = ⟨b, s, c⟩ ∈ Syl_2(G) has genRank 2 P ≥ 3 while G / S ≃* C_2, contradicting lem_2_5_small_support_proved!
    have hp3 : p = 3 := by
      have hp_ge3 : 3 ≤ p := by have := hp_prime.two_le; omega
      have ha1 : a = 1 := by
        by_contra hne
        have ha0 : a = 0 := by omega
        rw [ha0, pow_zero] at hp; omega
      rw [ha1, pow_one] at hp; omega
    subst hp3
    have h2_dvd_G : 2 ∣ Nat.card G := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup S
      rw [hGS_card2] at h1; exact ⟨Nat.card S, h1⟩
    have hloc2 : HasLocalPropertyR G 2 := (lem_2_1_basics_proved.2.2.mp hR) 2 Nat.prime_two h2_dvd_G
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    -- Build P0 = ⟨b, s, c⟩ ≤ G of order 32 = pPart 2 |G|, with P0 / ⟨b^2⟩ ≅ C_2^3!
    have h3z : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    let bM : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 1, 0], ![-1, 1, 0], ![0, 0, -1]], by rw [Matrix.det_fin_three]; simp; linear_combination -h3z⟩
    let sM : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], by rw [Matrix.det_fin_three]; simp⟩
    have hneg_ne1 : negI2 ≠ 1 := fun h => by
      have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0; simp [negI2] at this
      exact h2ne0 (by linear_combination -this)
    have hbM2 : bM ^ 2 = ⟨Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩ := by
      rw [sq]; apply Subtype.ext; simp only [sl3_val_mul]; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [bM, Matrix.mul_apply, Fin.sum_univ_three] <;> first | linear_combination h3z | linear_combination -h3z
    have hbM4 : bM ^ 4 = negI2 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hbM2]
      apply Subtype.ext
      change Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] * Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] = negI2.1
      ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [negI2, Matrix.mul_apply, Fin.sum_univ_three]
    have hnegI2_sq : negI2 * negI2 = 1 := by
      apply Subtype.ext; simp only [sl3_val_mul]; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [negI2, Matrix.mul_apply, Fin.sum_univ_three]
    have hbM8 : bM ^ 8 = 1 := by rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, hbM4, hnegI2_sq]
    have hsM2 : sM ^ 2 = 1 := by
      rw [sq]; apply Subtype.ext; simp only [sl3_val_mul]; ext i j
      rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [sM, Matrix.mul_apply, Fin.sum_univ_three]
    have hsM_inv : sM⁻¹ = sM := inv_eq_of_mul_eq_one_left (by simpa [sq] using hsM2)
    have hbM_ord8 : orderOf bM = 8 := by
      have hb4_ne : bM ^ 4 ≠ 1 := by rw [hbM4]; exact hneg_ne1
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf bM ∣ 2 ^ 3 from orderOf_dvd_of_pow_eq_one hbM8) with ⟨t, ht3, ht⟩
      have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exfalso; exact hb4_ne (by rw [orderOf_eq_one_iff.mp ht, one_pow])
      · exfalso; have h2 := pow_orderOf_eq_one bM; rw [ht, pow_one] at h2
        exact hb4_ne (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, one_pow])
      · exfalso; have h4 := pow_orderOf_eq_one bM; rw [ht] at h4; exact hb4_ne h4
      · exact ht
    let b : G := ι bM
    let s : G := ι sM
    -- Check exact relations of b, s, c in G:
    -- b^8 = 1, b^4 = ι negI2 ≠ 1, s^2 = 1, s*b*s⁻¹ = b^3, c^2 = b^4, c*b*c⁻¹ = b^5, c*s*c⁻¹ = b^4 * s!
    have hb4 : b ^ 4 = ι negI2 := by dsimp only [b]; rw [← map_pow, hbM4]
    have hb8 : b ^ 8 = 1 := by dsimp only [b]; rw [← map_pow, hbM8, map_one]
    have hs2 : s ^ 2 = 1 := by dsimp only [s]; rw [← map_pow, hsM2, map_one]
    have hsb : s * b * s⁻¹ = b ^ 3 := by
      dsimp only [s, b]; rw [← map_inv, ← map_mul, ← map_mul, ← map_pow]
      refine congr_arg ι ?_
      rw [hsM_inv, pow_succ, hbM2]
      apply Subtype.ext
      change sM.1 * bM.1 * sM.1 = Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] * bM.1
      ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [sM, bM, Matrix.mul_apply, Fin.sum_univ_three]
    have hJinv : J2⁻¹ = ⟨Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩ := by
      apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
      change Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] * J2.1 = 1
      ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [J2, Matrix.mul_apply, Fin.sum_univ_three]
    have hcb : c * b * c⁻¹ = b ^ 5 := by
      dsimp only [b]; rw [hc_act bM, ← map_pow]
      refine congr_arg ι ?_
      have hbinv : bM⁻¹ = ⟨Matrix.of ![![-1, 1, 0], ![-1, -1, 0], ![0, 0, -1]], by rw [Matrix.det_fin_three]; simp; linear_combination -h3z⟩ := by
        apply inv_eq_of_mul_eq_one_left; apply Subtype.ext
        change Matrix.of ![![-1, 1, 0], ![-1, -1, 0], ![0, 0, -1]] * bM.1 = 1
        ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
          simp [bM, Matrix.mul_apply, Fin.sum_univ_three] <;> first | linear_combination h3z | linear_combination -h3z
      have hbit : invTransposeAut 3 bM = ⟨Matrix.of ![![-1, -1, 0], ![1, -1, 0], ![0, 0, -1]], by rw [Matrix.det_fin_three]; simp; linear_combination -h3z⟩ := by
        apply Subtype.ext; change (bM⁻¹.1)ᵀ = _; rw [hbinv]; ext i j
        rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp
      rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, hbM4, hbit, hJinv]
      apply Subtype.ext
      change J2.1 * Matrix.of ![![-1, -1, 0], ![1, -1, 0], ![0, 0, -1]] * Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] = negI2.1 * bM.1
      ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [J2, negI2, bM, Matrix.mul_apply, Fin.sum_univ_three]
    have hcs : c * s * c⁻¹ = b ^ 4 * s := by
      rw [hb4]; dsimp only [s]; rw [hc_act sM, ← map_mul]
      refine congr_arg ι ?_
      have hsit : invTransposeAut 3 sM = sM := by
        apply Subtype.ext; change (sM⁻¹.1)ᵀ = sM.1; rw [hsM_inv]; ext i j
        rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;> simp [sM]
      rw [hsit, hJinv]
      apply Subtype.ext
      change J2.1 * sM.1 * Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] = negI2.1 * sM.1
      ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
        simp [J2, negI2, sM, Matrix.mul_apply, Fin.sum_univ_three]
    have hconj_pow : ∀ (x y : G) (n : ℕ), x * y ^ n * x⁻¹ = (x * y * x⁻¹) ^ n := fun x y n => by
      rw [← MulAut.conj_apply, map_pow, MulAut.conj_apply]
    have hconj_zpow : ∀ (x y : G) (k : ℤ), x * y ^ k * x⁻¹ = (x * y * x⁻¹) ^ k := fun x y k => by
      rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply]
    have hb_mod : ∀ n : ℕ, b ^ n = b ^ (n % 8) := fun n => by
      conv_lhs => rw [← Nat.div_add_mod n 8, pow_add, pow_mul, hb8, one_pow, one_mul]
    have hbM_mod : ∀ n : ℕ, bM ^ n = bM ^ (n % 8) := fun n => by
      conv_lhs => rw [← Nat.div_add_mod n 8, pow_add, pow_mul, hbM8, one_pow, one_mul]
    let P0 : Subgroup G := Subgroup.closure {b, s, c}
    have hP0_card : Nat.card P0 = 32 := by
      -- Map Fin 8 × Fin 2 × Fin 2 → P0 via (i, j, k) ↦ b^i * s^j * c^k is bijective!
      have hb_ord8 : orderOf b = 8 := by rw [orderOf_injective ι hι_inj]; exact hbM_ord8
      let f : Fin 8 × Fin 2 × Fin 2 → P0 := fun q =>
        ⟨b ^ q.1.val * s ^ q.2.1.val * c ^ q.2.2.val,
          P0.mul_mem (P0.mul_mem (P0.pow_mem (Subgroup.subset_closure (by simp)) _)
            (P0.pow_mem (Subgroup.subset_closure (by simp)) _))
            (P0.pow_mem (Subgroup.subset_closure (by simp)) _)⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ heq
        have hG : b ^ i₁.val * s ^ j₁.val * c ^ k₁.val = b ^ i₂.val * s ^ j₂.val * c ^ k₂.val :=
          congr_arg Subtype.val heq
        have hk : k₁ = k₂ := by
          fin_cases k₁ <;> fin_cases k₂ <;> try rfl
          · exfalso; simp only [Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one] at hG
            have hcS : c ∈ S := by
              have : c = (b ^ i₂.val * s ^ j₂.val)⁻¹ * (b ^ i₁.val * s ^ j₁.val) := eq_inv_mul_of_mul_eq hG.symm
              rw [this]; exact S.mul_mem (S.inv_mem (S.mul_mem (S.pow_mem (eSL.symm bM).2 _) (S.pow_mem (eSL.symm sM).2 _)))
                (S.mul_mem (S.pow_mem (eSL.symm bM).2 _) (S.pow_mem (eSL.symm sM).2 _))
            exact hc_notS hcS
          · exfalso; simp only [Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one] at hG
            have hcS : c ∈ S := by
              have : c = (b ^ i₁.val * s ^ j₁.val)⁻¹ * (b ^ i₂.val * s ^ j₂.val) := eq_inv_mul_of_mul_eq hG
              rw [this]; exact S.mul_mem (S.inv_mem (S.mul_mem (S.pow_mem (eSL.symm bM).2 _) (S.pow_mem (eSL.symm sM).2 _)))
                (S.mul_mem (S.pow_mem (eSL.symm bM).2 _) (S.pow_mem (eSL.symm sM).2 _))
            exact hc_notS hcS
        subst hk
        have hBS : bM ^ i₁.val * sM ^ j₁.val = bM ^ i₂.val * sM ^ j₂.val := hι_inj (by
          rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]; exact mul_right_cancel hG)
        have hbM_diag_eq : ∀ k : ℕ, (bM ^ k).1 0 0 = (bM ^ k).1 1 1 ∧ (bM ^ k).1 0 1 = -((bM ^ k).1 1 0) ∧
            (bM ^ k).1 0 2 = 0 ∧ (bM ^ k).1 1 2 = 0 ∧ (bM ^ k).1 2 0 = 0 ∧ (bM ^ k).1 2 1 = 0 := fun k => by
          induction k with
          | zero => simp [sl3_val_one]
          | succ k ih =>
            rcases ih with ⟨h00, h01, h02, h12, h20, h21⟩
            rw [pow_succ]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              (simp only [sl3_val_mul]; simp [bM, Matrix.mul_apply, Fin.sum_univ_three, h00, h01, h02, h12, h20, h21]; try ring)
        have hj : j₁ = j₂ := by
          fin_cases j₁ <;> fin_cases j₂ <;> try rfl
          · exfalso
            have hs_pow : sM = bM ^ ((8 + i₁.val - i₂.val) % 8) := by
              have h1 : sM = bM ^ (8 - i₂.val) * bM ^ i₁.val := by
                have hb_inv : (bM ^ i₂.val)⁻¹ = bM ^ (8 - i₂.val) :=
                  inv_eq_of_mul_eq_one_left (by rw [← pow_add, show 8 - i₂.val + i₂.val = 8 by omega, hbM8])
                calc sM = (bM ^ i₂.val)⁻¹ * (bM ^ i₂.val * sM) := by group
                  _ = bM ^ (8 - i₂.val) * bM ^ i₁.val := by rw [hb_inv]; simpa using hBS.symm
              rw [h1, ← pow_add, show 8 - i₂.val + i₁.val = 8 + i₁.val - i₂.val by omega, hbM_mod]
            have h00 := (hbM_diag_eq ((8 + i₁.val - i₂.val) % 8)).1
            rw [← hs_pow] at h00; simp [sM] at h00; exact h2ne0 (by linear_combination h00)
          · exfalso
            have hs_pow : sM = bM ^ ((8 + i₂.val - i₁.val) % 8) := by
              have h1 : sM = bM ^ (8 - i₁.val) * bM ^ i₂.val := by
                have hb_inv : (bM ^ i₁.val)⁻¹ = bM ^ (8 - i₁.val) :=
                  inv_eq_of_mul_eq_one_left (by rw [← pow_add, show 8 - i₁.val + i₁.val = 8 by omega, hbM8])
                calc sM = (bM ^ i₁.val)⁻¹ * (bM ^ i₁.val * sM) := by group
                  _ = bM ^ (8 - i₁.val) * bM ^ i₂.val := by rw [hb_inv]; simpa using hBS
              rw [h1, ← pow_add, show 8 - i₁.val + i₂.val = 8 + i₂.val - i₁.val by omega, hbM_mod]
            have h00 := (hbM_diag_eq ((8 + i₂.val - i₁.val) % 8)).1
            rw [← hs_pow] at h00; simp [sM] at h00; exact h2ne0 (by linear_combination h00)
        subst hj
        have hbi : bM ^ i₁.val = bM ^ i₂.val := mul_right_cancel hBS
        have hi : i₁ = i₂ := Fin.ext (by
          have h1 := pow_eq_pow_iff_modEq.mp hbi
          rw [hbM_ord8] at h1
          change i₁.val % 8 = i₂.val % 8 at h1
          rwa [Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at h1)
        exact Prod.ext hi (Prod.ext rfl rfl)
      have hf_surj : Function.Surjective f := by
        let Sset : Set G := {g | ∃ (i : Fin 8) (j k : Fin 2), g = b ^ i.val * s ^ j.val * c ^ k.val}
        have hsb' : s * b = b ^ 3 * s := by rw [← hsb]; group
        have hcb' : c * b = b ^ 5 * c := by rw [← hcb]; group
        have hcs' : c * s = b ^ 4 * s * c := by rw [← hcs]; group
        have hc2_b4 : c ^ 2 = b ^ 4 := hc_sq.trans hb4.symm
        have hmul_b : ∀ g ∈ Sset, g * b ∈ Sset := by
          rintro _ ⟨i, j, k, rfl⟩
          fin_cases j <;> fin_cases k
          · refine ⟨⟨(i.val + 1) % 8, Nat.mod_lt _ (by decide)⟩, 0, 0, ?_⟩
            simp only [Fin.val_zero, pow_zero, mul_one, ← pow_succ]; exact hb_mod _
          · refine ⟨⟨(i.val + 5) % 8, Nat.mod_lt _ (by decide)⟩, 0, 1, ?_⟩
            simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
            calc b ^ i.val * c * b = b ^ i.val * (c * b) := mul_assoc (b ^ i.val) c b
              _ = b ^ i.val * (b ^ 5 * c) := by rw [hcb']
              _ = b ^ (i.val + 5) * c := by rw [← mul_assoc, ← pow_add]
              _ = b ^ ((i.val + 5) % 8) * c := by rw [hb_mod]
          · refine ⟨⟨(i.val + 3) % 8, Nat.mod_lt _ (by decide)⟩, 1, 0, ?_⟩
            simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
            calc b ^ i.val * s * b = b ^ i.val * (s * b) := mul_assoc (b ^ i.val) s b
              _ = b ^ i.val * (b ^ 3 * s) := by rw [hsb']
              _ = b ^ (i.val + 3) * s := by rw [← mul_assoc, ← pow_add]
              _ = b ^ ((i.val + 3) % 8) * s := by rw [hb_mod]
          · refine ⟨⟨(i.val + 7) % 8, Nat.mod_lt _ (by decide)⟩, 1, 1, ?_⟩
            simp only [Fin.val_one, pow_one]
            have h1 : b ^ i.val * s * c * b = b ^ i.val * (s * b ^ 5) * c := by
              calc b ^ i.val * s * c * b = b ^ i.val * s * (c * b) := mul_assoc _ c b
                _ = b ^ i.val * s * (b ^ 5 * c) := by rw [hcb']
                _ = b ^ i.val * (s * b ^ 5) * c := by group
            have hsb5 : s * b ^ 5 = b ^ 7 * s := by
              have : s * b ^ 5 = (s * b * s⁻¹) ^ 5 * s := by rw [← hconj_pow]; group
              rw [this, hsb, ← pow_mul, show 3 * 5 = 8 + 7 by decide, pow_add, hb8, one_mul]
            calc b ^ i.val * s * c * b = b ^ i.val * (b ^ 7 * s) * c := by rw [h1, hsb5]
              _ = b ^ (i.val + 7) * s * c := by rw [← mul_assoc (b ^ i.val) (b ^ 7) s, ← pow_add]
              _ = b ^ ((i.val + 7) % 8) * s * c := by rw [hb_mod]
        have hmul_s : ∀ g ∈ Sset, g * s ∈ Sset := by
          rintro _ ⟨i, j, k, rfl⟩
          fin_cases j <;> fin_cases k
          · exact ⟨i, 1, 0, by simp⟩
          · refine ⟨⟨(i.val + 4) % 8, Nat.mod_lt _ (by decide)⟩, 1, 1, ?_⟩
            simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
            calc b ^ i.val * c * s = b ^ i.val * (c * s) := mul_assoc (b ^ i.val) c s
              _ = b ^ i.val * (b ^ 4 * s * c) := by rw [hcs']
              _ = b ^ (i.val + 4) * s * c := by rw [← mul_assoc (b ^ i.val) (b ^ 4 * s) c, ← mul_assoc (b ^ i.val) (b ^ 4) s, ← pow_add]
              _ = b ^ ((i.val + 4) % 8) * s * c := by rw [hb_mod]
          · exact ⟨i, 0, 0, by simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, mul_assoc, ← sq, hs2]⟩
          · refine ⟨⟨(i.val + 4) % 8, Nat.mod_lt _ (by decide)⟩, 0, 1, ?_⟩
            simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
            have h1 : b ^ i.val * s * c * s = b ^ i.val * (s * b ^ 4 * s) * c := by
              calc b ^ i.val * s * c * s = b ^ i.val * s * (c * s) := mul_assoc _ c s
                _ = b ^ i.val * s * (b ^ 4 * s * c) := by rw [hcs']
                _ = b ^ i.val * (s * b ^ 4 * s) * c := by group
            have hsb4 : s * b ^ 4 * s = b ^ 4 := by
              have : s * b ^ 4 * s⁻¹ = b ^ 4 := by rw [hconj_pow, hsb, ← pow_mul, show 3 * 4 = 8 + 4 by decide, pow_add, hb8, one_mul]
              have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_left (by rwa [← sq])
              rwa [hsi] at this
            calc b ^ i.val * s * c * s = b ^ i.val * b ^ 4 * c := by rw [h1, hsb4]
              _ = b ^ (i.val + 4) * c := by rw [← pow_add]
              _ = b ^ ((i.val + 4) % 8) * c := by rw [hb_mod]
        have hmul_c : ∀ g ∈ Sset, g * c ∈ Sset := by
          rintro _ ⟨i, j, k, rfl⟩
          fin_cases j <;> fin_cases k
          · exact ⟨i, 0, 1, by simp⟩
          · refine ⟨⟨(i.val + 4) % 8, Nat.mod_lt _ (by decide)⟩, 0, 0, ?_⟩
            simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, mul_assoc, ← sq, hc2_b4, ← pow_add]
            exact hb_mod _
          · exact ⟨i, 1, 1, by simp⟩
          · refine ⟨⟨(i.val + 4) % 8, Nat.mod_lt _ (by decide)⟩, 1, 0, ?_⟩
            simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
            have hsb4 : s * b ^ 4 = b ^ 4 * s := by
              have : s * b ^ 4 * s⁻¹ = b ^ 4 := by rw [hconj_pow, hsb, ← pow_mul, show 3 * 4 = 8 + 4 by decide, pow_add, hb8, one_mul]
              calc s * b ^ 4 = (s * b ^ 4 * s⁻¹) * s := by group
                _ = b ^ 4 * s := by rw [this]
            calc b ^ i.val * s * c * c = b ^ i.val * s * c ^ 2 := by rw [sq]; group
              _ = b ^ i.val * (s * b ^ 4) := by rw [hc2_b4]; group
              _ = b ^ (i.val + 4) * s := by rw [hsb4, ← mul_assoc, ← pow_add]
              _ = _ := by rw [hb_mod]
        have hP0_le : ∀ g ∈ P0, g ∈ Sset := fun g hg => by
          have hright : ∀ g ∈ P0, ∀ y ∈ Sset, y * g ∈ Sset := fun g hg => by
            induction hg using Subgroup.closure_induction with
            | mem a ha =>
              intro y hy; rcases ha with rfl | rfl | rfl
              · exact hmul_b y hy
              · exact hmul_s y hy
              · exact hmul_c y hy
            | one => intro y hy; simpa using hy
            | mul a₁ a₂ _ _ ih1 ih2 => intro y hy; rw [← mul_assoc]; exact ih2 _ (ih1 y hy)
            | inv a _ iha =>
              intro y hy; let _ : Fintype G := Fintype.ofFinite G
              have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
                apply inv_eq_of_mul_eq_one_left; rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
              rw [hinv]
              have hpow : ∀ n : ℕ, ∀ z ∈ Sset, z * a ^ n ∈ Sset := fun n => by
                induction n with
                | zero => intro z hz; simpa using hz
                | succ n ihn => intro z hz; rw [pow_succ, ← mul_assoc]; exact iha _ (ihn z hz)
              exact hpow (orderOf a - 1) y hy
          simpa using hright g hg 1 ⟨0, 0, 0, by simp⟩
        intro ⟨g, hg⟩
        rcases hP0_le g hg with ⟨i, j, k, rfl⟩
        exact ⟨(i, j, k), rfl⟩
      rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)]
      simp
    have hP0_p2 : IsPGroup 2 P0 := IsPGroup.of_card (hP0_card.trans (by decide : 32 = 2 ^ 5))
    -- |G| = 2 * |SL(3, ZMod 3)| = 2 * 5616 = 11232 = 32 * 351, so pPart 2 |G| = 32 and P0 ∈ Syl_2(G)!
    have hP0_ppart : Nat.card P0 = pPart 2 (Nat.card G) := by
      have hcardS : Nat.card S = 5616 := by
        rw [Nat.card_congr eSL.toEquiv]
        -- Compute |SL(3, ZMod 3)| = 5616 via card_GL_field!
        have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 3)) = 11232 := by
          rw [Matrix.card_GL_field, Fin.prod_univ_three, ZMod.card]; decide
        let detHom : Matrix.GeneralLinearGroup (Fin 3) (ZMod 3) →* (ZMod 3)ˣ := Matrix.GeneralLinearGroup.det
        have hdet_surj : Function.Surjective detHom := fun u =>
          let u0 : ZMod 3 := u
          let ui : ZMod 3 := (u : ZMod 3)⁻¹
          have hu1 : u0 * ui = 1 := mul_inv_cancel₀ u.ne_zero
          have hu2 : ui * u0 = 1 := inv_mul_cancel₀ u.ne_zero
          ⟨⟨Matrix.diagonal ![u0, 1, 1], Matrix.diagonal ![ui, 1, 1],
            by ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
              simp [Matrix.mul_apply, Fin.sum_univ_three, hu1],
            by ext i j; rcases fin3_cases_o i with rfl | rfl | rfl <;> rcases fin3_cases_o j with rfl | rfl | rfl <;>
              simp [Matrix.mul_apply, Fin.sum_univ_three, hu2]⟩,
           Units.ext (by simp [detHom, Matrix.det_diagonal, Fin.prod_univ_three, u0])⟩
        have eKer : SL(3, ZMod 3) ≃* detHom.ker :=
          MulEquiv.ofBijective
            ({ toFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, Units.ext A.2⟩
               map_one' := Subtype.ext (Units.ext rfl)
               map_mul' := fun _ _ => Subtype.ext (Units.ext rfl) } : SL(3, ZMod 3) →* detHom.ker)
            ⟨fun a b h => Subtype.ext (congr_arg (fun z : detHom.ker => z.1.1) h),
             fun ⟨A, hA⟩ => ⟨⟨A.1, congr_arg Units.val hA⟩, Subtype.ext (Units.ext rfl)⟩⟩
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup detHom.ker
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detHom hdet_surj).toEquiv,
          ← Nat.card_congr eKer.toEquiv, hGL] at h1
        have h2 : Nat.card (ZMod 3)ˣ = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
        rw [h2] at h1
        omega
      have hcardG : Nat.card G = 11232 := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup S
        rw [hGS_card2, hcardS] at h1; omega
      rw [hP0_card, hcardG]; unfold pPart
      have : (11232 : ℕ).factorization 2 = 5 := by
        have h1 : (11232 : ℕ) = 2 ^ 5 * 351 := by decide
        rw [h1, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 351), add_zero]
      rw [this]; decide
    let P2 : Sylow 2 G := sylowOfCardEqPPart P0 hP0_p2 hP0_ppart
    -- P2 is noncyclic (since s*b*s⁻¹ = b^3 ≠ b)!
    have hP2_nc : ¬ IsCyclic P2 := fun hcyc => by
      have hab := hcyc.isMulCommutative
      let bP : P2 := ⟨b, Subgroup.subset_closure (by simp)⟩
      let sP : P2 := ⟨s, Subgroup.subset_closure (by simp)⟩
      have hcomm : s * b = b * s := congr_arg Subtype.val (hab.is_comm.comm sP bP)
      have hb2_1 : b ^ 2 = 1 := by
        have h1 : b ^ 3 = b := by rw [← hsb, hcomm]; group
        calc b ^ 2 = b ^ 3 * b⁻¹ := by rw [pow_succ]; group
          _ = 1 := by rw [h1, mul_inv_cancel]
      have hb4_1 : b ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hb2_1, one_pow]
      rw [hb4] at hb4_1
      exact hneg_ne1 (hι_inj (hb4_1.trans (map_one ι).symm))
    -- By lem_2_5_small_support_proved (2), surjection G →* C_2 forces genRank 2 P2 = 2!
    have hsurj_C2 : ∃ φ : G →* Multiplicative (ZMod 2), Function.Surjective φ := by
      haveI : IsCyclic (G ⧸ S) := isCyclic_of_prime_card hGS_card2
      obtain ⟨q, hq_gen⟩ := IsCyclic.exists_generator (α := G ⧸ S)
      have hq_ord : orderOf q = 2 := by rw [orderOf_eq_card_of_forall_mem_zpowers hq_gen, hGS_card2]
      let eC2 : Multiplicative (ZMod 2) ≃* G ⧸ S :=
        MulEquiv.ofBijective
          ({ toFun := fun k => q ^ (Multiplicative.toAdd k).val
             map_one' := by simp
             map_mul' := fun x y => by
               simp only [toAdd_mul, ZMod.val_add, ← pow_add]
               have hpow_mod : ∀ n : ℕ, q ^ n = q ^ (n % 2) := fun n => by
                 conv_lhs => rw [← Nat.div_add_mod n 2]
                 rw [pow_add, pow_mul, ← hq_ord, pow_orderOf_eq_one, one_pow, one_mul]
               exact (hpow_mod _).symm } :
            Multiplicative (ZMod 2) →* G ⧸ S)
          ⟨fun x y hxy => by
            apply Multiplicative.toAdd.injective
            have hmod := pow_eq_pow_iff_modEq.mp hxy
            rw [hq_ord] at hmod
            change (Multiplicative.toAdd x).val % 2 = (Multiplicative.toAdd y).val % 2 at hmod
            rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
            exact ZMod.val_injective 2 hmod,
           fun z => by
            rcases hq_gen z with ⟨k, rfl⟩
            refine ⟨Multiplicative.ofAdd ((k % 2).toNat : ZMod 2), ?_⟩
            have hlt : (k % 2).toNat < 2 := by omega
            change q ^ (((k % 2).toNat : ZMod 2).val) = q ^ k
            rw [ZMod.val_natCast_of_lt hlt, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]
            have hdiv := Int.emod_add_mul_ediv k 2
            have hq2z : q ^ (2 : ℤ) = 1 := by
              have := pow_orderOf_eq_one q; rw [hq_ord] at this; exact_mod_cast this
            conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hq2z, one_zpow, mul_one]⟩
      exact ⟨eC2.symm.toMonoidHom.comp (QuotientGroup.mk' S), eC2.symm.surjective.comp (QuotientGroup.mk'_surjective S)⟩
    have hrank2 : genRank 2 P2 = 2 := ((lem_2_5_small_support_proved 2 Nat.prime_two P2 hP2_nc hloc2).2.2 hsurj_C2).2
    -- Yet P2 / ⟨b^2⟩ has order 8 and is elementary abelian (every square and commutator lies in ⟨b^2⟩), so genRank 2 P2 ≥ 3!
    let bP : P2 := ⟨b, Subgroup.subset_closure (by simp)⟩
    let sP : P2 := ⟨s, Subgroup.subset_closure (by simp)⟩
    let cP : P2 := ⟨c, Subgroup.subset_closure (by simp)⟩
    let K : Subgroup P2 := Subgroup.zpowers (bP ^ 2)
    have hK_norm : K.Normal := by
      constructor; intro y hy g
      rcases hy with ⟨k, rfl⟩
      have hconj_b2 : ∀ x ∈ P0, x * b ^ 2 * x⁻¹ ∈ Subgroup.zpowers (b ^ 2) := fun x hx => by
        induction hx using Subgroup.closure_induction with
        | mem a ha =>
          rcases ha with rfl | rfl | rfl
          · exact ⟨1, by simp; group⟩
          · refine ⟨3, ?_⟩
            change (b ^ 2) ^ (3 : ℤ) = s * b ^ 2 * s⁻¹
            rw [hconj_pow, hsb, ← pow_mul, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, ← pow_mul]
          · refine ⟨1, ?_⟩
            change (b ^ 2) ^ (1 : ℤ) = c * b ^ 2 * c⁻¹
            rw [zpow_one, hconj_pow, hcb, ← pow_mul, show 5 * 2 = 8 + 2 by decide, pow_add, hb8, one_mul]
        | one => exact ⟨1, by simp⟩
        | mul a₁ a₂ _ _ ih1 ih2 =>
          rcases ih2 with ⟨k2, hk2⟩; rcases ih1 with ⟨k1, hk1⟩
          dsimp only at hk1 hk2
          refine ⟨k1 * k2, ?_⟩
          calc (b ^ 2) ^ (k1 * k2) = ((b ^ 2) ^ k1) ^ k2 := by rw [zpow_mul]
            _ = (a₁ * b ^ 2 * a₁⁻¹) ^ k2 := by rw [hk1]
            _ = a₁ * (b ^ 2) ^ k2 * a₁⁻¹ := (hconj_zpow a₁ (b ^ 2) k2).symm
            _ = a₁ * (a₂ * b ^ 2 * a₂⁻¹) * a₁⁻¹ := by rw [hk2]
            _ = (a₁ * a₂) * b ^ 2 * (a₁ * a₂)⁻¹ := by group
        | inv a ha iha =>
          rcases iha with ⟨k1, hk1⟩
          dsimp only at hk1
          -- Since (b^2) has order 4 and k1 is odd, (b^2)^(k1^2) = b^2, so a⁻¹ * b^2 * a = (b^2)^k1!
          have hord4 : (b ^ 2) ^ 4 = 1 := by rw [← pow_mul]; exact hb8
          have hcop : k1 % 2 = 1 ∨ k1 % 2 = -1 := by
            by_contra hev
            have h2k : (2 : ℤ) ∣ k1 := by omega
            rcases h2k with ⟨t, rfl⟩
            have h2 : (a * b ^ 2 * a⁻¹) ^ 2 = 1 := by
              have h1' : ((b ^ 2) ^ (2 * t)) ^ (2 : ℕ) = 1 := by
                rw [← zpow_natCast, ← zpow_mul, show (2 * t) * ((2 : ℕ) : ℤ) = 4 * t by ring, zpow_mul]
                have h4z : (b ^ 2) ^ (4 : ℤ) = 1 := by exact_mod_cast hord4
                rw [h4z, one_zpow]
              rwa [hk1] at h1'
            rw [← hconj_pow] at h2
            have hb4_1 : b ^ 4 = 1 := by
              calc b ^ 4 = a⁻¹ * (a * (b ^ 2) ^ 2 * a⁻¹) * a := by rw [← pow_mul]; group
                _ = 1 := by rw [h2]; group
            rw [hb4] at hb4_1
            exact hneg_ne1 (hι_inj (hb4_1.trans (map_one ι).symm))
          refine ⟨k1, ?_⟩
          have hk1_sq : (b ^ 2) ^ (k1 * k1) = b ^ 2 := by
            have h4dvd : (4 : ℤ) ∣ k1 * k1 - 1 := by
              have : ∃ t : ℤ, k1 = 2 * t + 1 := by
                rcases hcop with h | h <;> [exact ⟨k1 / 2, by omega⟩; exact ⟨k1 / 2 - 1, by omega⟩]
              rcases this with ⟨t, rfl⟩
              exact ⟨t * (t + 1), by ring⟩
            rcases h4dvd with ⟨u, hu⟩
            have heq : k1 * k1 = 4 * u + 1 := by omega
            have h4z : (b ^ 2) ^ (4 : ℤ) = 1 := by exact_mod_cast hord4
            rw [heq, zpow_add, zpow_mul, h4z, one_zpow, one_mul, zpow_one]
          change (b ^ 2) ^ k1 = a⁻¹ * b ^ 2 * a⁻¹⁻¹
          calc (b ^ 2) ^ k1 = a⁻¹ * (a * (b ^ 2) ^ k1 * a⁻¹) * a := by group
            _ = a⁻¹ * (a * b ^ 2 * a⁻¹) ^ k1 * a := by rw [hconj_zpow]
            _ = a⁻¹ * ((b ^ 2) ^ k1) ^ k1 * a := by rw [← hk1]
            _ = a⁻¹ * b ^ 2 * a := by rw [← zpow_mul, hk1_sq]
            _ = a⁻¹ * b ^ 2 * a⁻¹⁻¹ := by rw [inv_inv]
      rcases hconj_b2 g.1 g.2 with ⟨k', hk'⟩
      dsimp only at hk'
      refine ⟨k' * k, Subtype.ext ?_⟩
      change ((b ^ 2) ^ (k' * k)) = g.1 * (b ^ 2) ^ k * g.1⁻¹
      rw [zpow_mul, hk', ← hconj_zpow]
    -- Show P2 / K is abelian of exponent 2 (hence frattini P2 ≤ K)!
    have hgen_P2 : ∀ x : P2, x ∈ Subgroup.closure ({bP, sP, cP} : Set P2) := fun x => by
      have h1 : P0 ≤ (Subgroup.closure ({bP, sP, cP} : Set P2)).map P0.subtype := by
        rw [Subgroup.closure_le]; rintro a (rfl | rfl | rfl)
        · exact ⟨bP, Subgroup.subset_closure (Set.mem_insert _ _), rfl⟩
        · exact ⟨sP, Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), rfl⟩
        · exact ⟨cP, Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))), rfl⟩
      rcases h1 x.2 with ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx) ▸ hy
    have hPK_ab : IsMulCommutative (P2 ⧸ K) := ⟨⟨fun q₁ q₂ => by
      obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      have hgen_comm : ∀ u v : P2, u ∈ ({bP, sP, cP} : Set P2) → v ∈ ({bP, sP, cP} : Set P2) →
          (QuotientGroup.mk u : P2 ⧸ K) * QuotientGroup.mk v = QuotientGroup.mk v * QuotientGroup.mk u := by
        intro u v hu hv
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have hb2_2z : (b ^ 2) ^ (2 : ℤ) = b ^ 4 := by
          rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, ← pow_mul]
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · rw [inv_mul_cancel]; exact K.one_mem
        · refine ⟨-1, Subtype.ext ?_⟩
          change (b ^ 2) ^ (-1 : ℤ) = (b * s)⁻¹ * (s * b)
          have h1 : s * b = b ^ 3 * s := by rw [← hsb]; group
          rw [h1, show (b ^ 2) ^ (-1 : ℤ) = (b ^ 2)⁻¹ by rw [zpow_neg_one]]
          calc (b ^ 2)⁻¹ = b⁻¹ * b⁻¹ := by rw [sq, mul_inv_rev]
            _ = (s⁻¹ * b⁻¹) * (b ^ 3 * s) := by
              have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_left (by rwa [← sq])
              have hsb2 : s * b ^ 2 * s⁻¹ = b ^ 6 := by rw [hconj_pow, hsb, ← pow_mul]
              have h2 : s⁻¹ * (b ^ 2 * s) = b ^ 6 := by rw [hsi]; simpa [hsi, mul_assoc] using hsb2
              have h6 : b ^ 6 = (b ^ 2)⁻¹ := (inv_eq_of_mul_eq_one_left (show b ^ 6 * b ^ 2 = 1 by rw [← pow_add]; exact hb8)).symm
              calc b⁻¹ * b⁻¹ = (b ^ 2)⁻¹ := by rw [sq, mul_inv_rev]
                _ = b ^ 6 := h6.symm
                _ = s⁻¹ * (b ^ 2 * s) := h2.symm
                _ = s⁻¹ * b⁻¹ * (b ^ 3 * s) := by rw [pow_succ']; group
            _ = (b * s)⁻¹ * (b ^ 3 * s) := by rw [mul_inv_rev]
        · refine ⟨2, Subtype.ext ?_⟩
          change (b ^ 2) ^ (2 : ℤ) = (b * c)⁻¹ * (c * b)
          have h1 : c * b = b ^ 5 * c := by rw [← hcb]; group
          rw [h1, hb2_2z]
          have hcb4 : c⁻¹ * b ^ 4 * c = b ^ 4 := by
            have : c * b ^ 4 * c⁻¹ = b ^ 4 := by rw [hconj_pow, hcb, ← pow_mul, show 5 * 4 = 8 * 2 + 4 by decide, pow_add, pow_mul, hb8, one_pow, one_mul]
            calc c⁻¹ * b ^ 4 * c = c⁻¹ * (c * b ^ 4 * c⁻¹) * c := by rw [this]
              _ = b ^ 4 := by group
          calc b ^ 4 = c⁻¹ * b ^ 4 * c := hcb4.symm
            _ = c⁻¹ * (b⁻¹ * (b * b ^ 4)) * c := by rw [inv_mul_cancel_left]
            _ = (b * c)⁻¹ * (b ^ 5 * c) := by rw [mul_inv_rev b c, show b ^ 5 = b * b ^ 4 by rw [pow_succ']]; simp only [mul_assoc]
        · refine ⟨1, Subtype.ext ?_⟩
          change (b ^ 2) ^ (1 : ℤ) = (s * b)⁻¹ * (b * s)
          have h1 : s * b = b ^ 3 * s := by rw [← hsb]; group
          rw [h1, zpow_one]
          have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_left (by rwa [← sq])
          have hsb2 : s⁻¹ * b ^ 6 * s = b ^ 2 := by
            have : s * b ^ 6 * s⁻¹ = b ^ 2 := by rw [hconj_pow, hsb, ← pow_mul, show 3 * 6 = 8 * 2 + 2 by decide, pow_add, pow_mul, hb8, one_pow, one_mul]
            rwa [hsi] at this ⊢
          have h6 : b ^ 6 = (b ^ 2)⁻¹ := (inv_eq_of_mul_eq_one_left (show b ^ 6 * b ^ 2 = 1 by rw [← pow_add]; exact hb8)).symm
          calc b ^ 2 = s⁻¹ * b ^ 6 * s := hsb2.symm
            _ = s⁻¹ * (b ^ 2)⁻¹ * s := by rw [h6]
            _ = (b ^ 3 * s)⁻¹ * (b * s) := by rw [mul_inv_rev, show b ^ 3 = b * b ^ 2 by rw [pow_succ'], mul_inv_rev]; group
        · rw [inv_mul_cancel]; exact K.one_mem
        · refine ⟨2, Subtype.ext ?_⟩
          change (b ^ 2) ^ (2 : ℤ) = (s * c)⁻¹ * (c * s)
          have h1 : c * s = b ^ 4 * s * c := by rw [← hcs]; group
          rw [h1, hb2_2z]
          have hsb4 : s⁻¹ * b ^ 4 * s = b ^ 4 := by
            have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_left (by rwa [← sq])
            have : s * b ^ 4 * s⁻¹ = b ^ 4 := by rw [hconj_pow, hsb, ← pow_mul, show 3 * 4 = 8 + 4 by decide, pow_add, hb8, one_mul]
            rwa [hsi] at this ⊢
          have hcb4 : c⁻¹ * b ^ 4 * c = b ^ 4 := by
            have : c * b ^ 4 * c⁻¹ = b ^ 4 := by rw [hconj_pow, hcb, ← pow_mul, show 5 * 4 = 8 * 2 + 4 by decide, pow_add, pow_mul, hb8, one_pow, one_mul]
            calc c⁻¹ * b ^ 4 * c = c⁻¹ * (c * b ^ 4 * c⁻¹) * c := by rw [this]
              _ = b ^ 4 := by group
          calc b ^ 4 = c⁻¹ * (s⁻¹ * b ^ 4 * s) * c := by rw [hsb4, hcb4]
            _ = (s * c)⁻¹ * (b ^ 4 * s * c) := by rw [mul_inv_rev s c]; simp only [mul_assoc]
        · refine ⟨2, Subtype.ext ?_⟩
          change (b ^ 2) ^ (2 : ℤ) = (c * b)⁻¹ * (b * c)
          have h1 : c * b = b ^ 5 * c := by rw [← hcb]; group
          rw [h1, hb2_2z]
          have h4i : (b ^ 4)⁻¹ = b ^ 4 := inv_eq_of_mul_eq_one_left (show b ^ 4 * b ^ 4 = 1 by rw [← pow_add]; exact hb8)
          have hcb4 : c⁻¹ * b ^ 4 * c = b ^ 4 := by
            have : c * b ^ 4 * c⁻¹ = b ^ 4 := by rw [hconj_pow, hcb, ← pow_mul, show 5 * 4 = 8 * 2 + 4 by decide, pow_add, pow_mul, hb8, one_pow, one_mul]
            calc c⁻¹ * b ^ 4 * c = c⁻¹ * (c * b ^ 4 * c⁻¹) * c := by rw [this]
              _ = b ^ 4 := by group
          calc b ^ 4 = c⁻¹ * (b ^ 4)⁻¹ * c := by rw [h4i, hcb4]
            _ = c⁻¹ * ((b ^ 4)⁻¹ * (b⁻¹ * b)) * c := by rw [inv_mul_cancel, mul_one]
            _ = (b ^ 5 * c)⁻¹ * (b * c) := by rw [mul_inv_rev (b ^ 5) c, show b ^ 5 = b * b ^ 4 by rw [pow_succ'], mul_inv_rev b (b ^ 4)]; simp only [mul_assoc]
        · refine ⟨2, Subtype.ext ?_⟩
          change (b ^ 2) ^ (2 : ℤ) = (c * s)⁻¹ * (s * c)
          have h1 : c * s = b ^ 4 * s * c := by rw [← hcs]; group
          rw [h1, hb2_2z]
          have h4i : (b ^ 4)⁻¹ = b ^ 4 := inv_eq_of_mul_eq_one_left (show b ^ 4 * b ^ 4 = 1 by rw [← pow_add]; exact hb8)
          have hsb4 : s⁻¹ * b ^ 4 * s = b ^ 4 := by
            have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_left (by rwa [← sq])
            have : s * b ^ 4 * s⁻¹ = b ^ 4 := by rw [hconj_pow, hsb, ← pow_mul, show 3 * 4 = 8 + 4 by decide, pow_add, hb8, one_mul]
            rwa [hsi] at this ⊢
          have hcb4 : c⁻¹ * b ^ 4 * c = b ^ 4 := by
            have : c * b ^ 4 * c⁻¹ = b ^ 4 := by rw [hconj_pow, hcb, ← pow_mul, show 5 * 4 = 8 * 2 + 4 by decide, pow_add, pow_mul, hb8, one_pow, one_mul]
            calc c⁻¹ * b ^ 4 * c = c⁻¹ * (c * b ^ 4 * c⁻¹) * c := by rw [this]
              _ = b ^ 4 := by group
          calc b ^ 4 = c⁻¹ * (s⁻¹ * (b ^ 4)⁻¹ * s) * c := by rw [h4i, hsb4, hcb4]
            _ = (b ^ 4 * s * c)⁻¹ * (s * c) := by rw [mul_inv_rev (b ^ 4 * s) c, mul_inv_rev (b ^ 4) s]; simp only [mul_assoc]
        · rw [inv_mul_cancel]; exact K.one_mem
      induction hgen_P2 x₁ using Subgroup.closure_induction with
      | mem u hu =>
        induction hgen_P2 x₂ using Subgroup.closure_induction with
        | mem v hv => exact hgen_comm u v hu hv
        | one => simp
        | mul v₁ v₂ _ _ ih1 ih2 => rw [QuotientGroup.mk_mul, ← mul_assoc, ih1, mul_assoc, ih2, ← mul_assoc]
        | inv v _ ih =>
          rw [QuotientGroup.mk_inv]
          calc (QuotientGroup.mk u : P2 ⧸ K) * (QuotientGroup.mk v)⁻¹
              = (QuotientGroup.mk v)⁻¹ * (QuotientGroup.mk v * QuotientGroup.mk u) * (QuotientGroup.mk v)⁻¹ := by group
            _ = (QuotientGroup.mk v)⁻¹ * (QuotientGroup.mk u * QuotientGroup.mk v) * (QuotientGroup.mk v)⁻¹ := by rw [ih]
            _ = (QuotientGroup.mk v)⁻¹ * QuotientGroup.mk u := by group
      | one => simp
      | mul u₁ u₂ _ _ ih1 ih2 => rw [QuotientGroup.mk_mul, mul_assoc, ih2, ← mul_assoc, ih1, mul_assoc]
      | inv u _ ih =>
        rw [QuotientGroup.mk_inv]
        calc (QuotientGroup.mk u : P2 ⧸ K)⁻¹ * QuotientGroup.mk x₂
            = (QuotientGroup.mk u)⁻¹ * (QuotientGroup.mk x₂ * QuotientGroup.mk u) * (QuotientGroup.mk u)⁻¹ := by group
          _ = (QuotientGroup.mk u)⁻¹ * (QuotientGroup.mk u * QuotientGroup.mk x₂) * (QuotientGroup.mk u)⁻¹ := by rw [← ih]
          _ = QuotientGroup.mk x₂ * (QuotientGroup.mk u)⁻¹ := by group⟩⟩
    have hPK_exp2 : ∀ q : P2 ⧸ K, q ^ 2 = 1 := by
      intro q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      induction hgen_P2 x using Subgroup.closure_induction with
      | mem a ha =>
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        rcases ha with rfl | rfl | rfl
        · exact Subgroup.mem_zpowers (bP ^ 2)
        · exact ⟨0, Subtype.ext (by change (b ^ 2) ^ (0 : ℤ) = s ^ 2; rw [zpow_zero, hs2])⟩
        · exact ⟨2, Subtype.ext (by
            change (b ^ 2) ^ (2 : ℤ) = c ^ 2
            rw [hc_sq, ← hb4, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, ← pow_mul])⟩
      | one => simp
      | mul a₁ a₂ _ _ ih1 ih2 =>
        rw [QuotientGroup.mk_mul, (Commute.mul_pow (hPK_ab.is_comm.comm _ _) 2), ih1, ih2, mul_one]
      | inv a _ iha => rw [QuotientGroup.mk_inv, inv_pow, iha, inv_one]
    have hP2_card : Nat.card P2 = 32 := hP0_card
    have hK_card_4 : Nat.card K = 4 := by
      have h1 : Nat.card K = orderOf (bP ^ 2) := Nat.card_zpowers (bP ^ 2)
      have h2 : orderOf (bP ^ 2) = orderOf (b ^ 2) := by
        rw [← Subgroup.orderOf_coe (bP ^ 2)]; rfl
      have hb_ord8 : orderOf b = 8 := by rw [orderOf_injective ι hι_inj]; exact hbM_ord8
      rw [h1, h2, orderOf_pow, hb_ord8]; decide
    have hfrat_le_K : frattini P2 ≤ K := by
      unfold frattini Order.radical
      have hle_iInf : ∀ M : Subgroup (P2 ⧸ K), IsCoatom M → frattini P2 ≤ M.comap (QuotientGroup.mk' K) := by
        intro M hM
        have hMc : IsCoatom (M.comap (QuotientGroup.mk' K)) := by
          refine ⟨fun ht => hM.1 (eq_top_iff.mpr fun q _ => by
            obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
            have hx : x ∈ M.comap (QuotientGroup.mk' K) := by rw [ht]; exact Subgroup.mem_top x
            exact hx),
            fun L hL => ?_⟩
          have hK_le_L : K ≤ L := le_trans (fun x hx => by
            change QuotientGroup.mk x ∈ M; rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact M.one_mem) (le_of_lt hL)
          have hM_lt : M < L.map (QuotientGroup.mk' K) := by
            refine lt_of_le_of_ne (fun q hq => by
              obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨x, (le_of_lt hL) hq, rfl⟩) (fun heq => hL.ne ?_)
            apply le_antisymm (le_of_lt hL); intro x hx
            change QuotientGroup.mk x ∈ M; rw [heq]; exact ⟨x, hx, rfl⟩
          have htop := hM.2 _ hM_lt
          rw [eq_top_iff]; intro x _
          have hmem : QuotientGroup.mk x ∈ L.map (QuotientGroup.mk' K) := htop.symm ▸ Subgroup.mem_top _
          rcases hmem with ⟨y, hy, hyx⟩
          have hdiff : y⁻¹ * x ∈ K := QuotientGroup.eq.mp hyx
          have : x = y * (y⁻¹ * x) := by group
          rw [this]; exact L.mul_mem hy (hK_le_L hdiff)
        exact iInf_le_of_le (M.comap (QuotientGroup.mk' K)) (iInf_le _ hMc)
      intro x hx
      rw [← QuotientGroup.eq_one_iff]
      by_contra hq_ne1
      have hcard_PK : Nat.card (P2 ⧸ K) = 8 := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
        rw [hP2_card, hK_card_4] at h1; omega
      letI : CommGroup (P2 ⧸ K) := { (inferInstance : Group (P2 ⧸ K)) with mul_comm := hPK_ab.is_comm.comm }
      letI : AddCommGroup (Additive (P2 ⧸ K)) := inferInstance
      letI : Module (ZMod 2) (Additive (P2 ⧸ K)) :=
        { smul := fun c v => c.val • v
          one_smul := fun v => by
            change (1 : ZMod 2).val • v = v; rw [ZMod.val_one]; exact one_nsmul v
          mul_smul := fun a b v => by
            change (a * b).val • v = a.val • (b.val • v)
            have ha : a = 0 ∨ a = 1 := by
              have hlt := ZMod.val_lt a; have : a.val = 0 ∨ a.val = 1 := by omega
              rcases this with h0 | h1
              · exact Or.inl (ZMod.val_injective 2 (by rw [ZMod.val_zero]; exact h0))
              · exact Or.inr (ZMod.val_injective 2 (by rw [ZMod.val_one]; exact h1))
            have hb : b = 0 ∨ b = 1 := by
              have hlt := ZMod.val_lt b; have : b.val = 0 ∨ b.val = 1 := by omega
              rcases this with h0 | h1
              · exact Or.inl (ZMod.val_injective 2 (by rw [ZMod.val_zero]; exact h0))
              · exact Or.inr (ZMod.val_injective 2 (by rw [ZMod.val_one]; exact h1))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [ZMod.val_zero, ZMod.val_one]
          smul_zero := fun a => nsmul_zero a.val
          smul_add := fun a u v => nsmul_add u v a.val
          add_smul := fun a b v => by
            change (a + b).val • v = a.val • v + b.val • v
            have h2v : (2 : ℕ) • v = 0 := hPK_exp2 (Additive.toMul v)
            rw [ZMod.val_add]
            have hmod := Nat.div_add_mod (a.val + b.val) 2
            have h1 : (a.val + b.val) • v = ((a.val + b.val) % 2) • v := by
              conv_lhs => rw [← hmod, add_smul, mul_comm 2, mul_smul, h2v, smul_zero, zero_add]
            rw [← h1, add_smul]
          zero_smul := fun v => by
            change (0 : ZMod 2).val • v = 0; rw [ZMod.val_zero]; exact zero_nsmul v }
      let v0 : Additive (P2 ⧸ K) := Additive.ofMul (QuotientGroup.mk x)
      have hv0_ne : v0 ≠ 0 := hq_ne1
      obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) {v0})
      let M : Subgroup (P2 ⧸ K) :=
        { carrier := {q | Additive.ofMul q ∈ W}
          one_mem' := W.zero_mem
          mul_mem' := fun {u v} hu hv => W.add_mem hu hv
          inv_mem' := fun {u} hu => W.neg_mem hu }
      have hM_coatom : IsCoatom M := by
        have hM_idx2 : M.index = 2 := by
          have hcard_span : Nat.card (Submodule.span (ZMod 2) {v0}) = 2 := by
            let e : ZMod 2 ≃ Submodule.span (ZMod 2) {v0} :=
              Equiv.ofBijective (fun c => ⟨c • v0, Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩)
                ⟨fun c₁ c₂ h => by
                  have h1 : (c₁ - c₂) • v0 = 0 := by rw [sub_smul, sub_eq_zero]; exact congr_arg Subtype.val h
                  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv0_ne),
                 fun ⟨u, hu⟩ => by rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩; exact ⟨c, rfl⟩⟩
            rw [← Nat.card_congr e, Nat.card_zmod]
          have hprod : Nat.card (Submodule.span (ZMod 2) {v0}) * Nat.card W = Nat.card (Additive (P2 ⧸ K)) := by
            rw [← Nat.card_prod, Nat.card_congr (Submodule.prodEquivOfIsCompl _ _ hW).toEquiv]
          have hM_card : Nat.card M = Nat.card W := Nat.card_congr (Equiv.refl _)
          have hcard_add : Nat.card (Additive (P2 ⧸ K)) = Nat.card (P2 ⧸ K) := Nat.card_congr Additive.toMul
          have hm := Subgroup.card_mul_index M
          rw [hM_card] at hm; rw [hcard_span, hcard_add] at hprod
          have hpos : 0 < Nat.card W := Nat.card_pos
          nlinarith
        have hP2K_2p : IsPGroup 2 (P2 ⧸ K) := IsPGroup.of_card (hcard_PK.trans (by decide : 8 = 2 ^ 3))
        exact hP2K_2p.isCoatom_iff_index_eq_prime.mpr hM_idx2
      have hxM : QuotientGroup.mk x ∈ M := hle_iInf M hM_coatom hx
      have hv0_in : v0 ∈ Submodule.span (ZMod 2) {v0} ⊓ W := ⟨Submodule.subset_span rfl, hxM⟩
      rw [hW.inf_eq_bot, Submodule.mem_bot] at hv0_in
      exact hv0_ne hv0_in
    -- Therefore |P2 / frattini P2| ≥ |P2 / K| = 8, contradicting 2 ^ (genRank 2 P2) = 4!
    have hcard_frat_ge8 : 8 ≤ Nat.card (P2 ⧸ frattini P2) := by
      have hle_card : Nat.card (frattini P2) ≤ Nat.card K := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hfrat_le_K)
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini P2)
      rw [hP2_card] at h1; rw [hK_card_4] at hle_card
      nlinarith
    have hcard_frat_4 : Nat.card (P2 ⧸ frattini P2) = 4 := by
      have h2p : IsPGroup 2 (P2 ⧸ frattini P2) := P2.isPGroup'.of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
      obtain ⟨r, hr⟩ := h2p.exists_card_eq
      have hr2 : r = 2 := by
        have : genRank 2 P2 = r := by
          unfold genRank; rw [hr, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
        omega
      rw [hr, hr2]; decide
    omega

end PSL3OvergroupExclusion

end Rukolaine.Proofs
