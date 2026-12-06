/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.Theorem11
public import Rukolaine.Proofs.TausskyMaxClass

/-!
# Section 4: Suzuki Groups `Sz(2^{2m+1})` (`m ≥ 1`) — Condition `(F)` and Overgroup Exclusion

This module proves (100% CFSG-free, directly from the concrete `4 × 4` matrix model
`SuzukiGroup m ≤ GL_4(𝔽_{2^{2m+1}})`):
1. Bruhat decomposition `Sz(q) = B ⊔ B T P` and exact cardinality `q^2 (q - 1) (q^2 + 1)`
   (`q = 2^{2m+1}`), with TI Sylow `2`-subgroup `P = {S(a, b)}` and Frobenius normalizer
   `B = P ⋊ H` (`H = {M(λ)}`).
2. `hasConditionF_Suzuki`: `HasConditionF (SuzukiGroup m)` for all `m ≥ 1` (including the
   elementary `4`-dimensional Schur/field-centralizer proof for primes `r ∣ q^2 + 1`).
3. `suzuki_out_odd`: for every almost-simple group `G` with socle `S ≃* SuzukiGroup m` (`m ≥ 1`),
   the outer index `[G : S]` is odd (dividing `2m + 1`).
4. `not_hasPropertyR_Suzuki_overgroup`: no almost-simple group `G` with socle
   `S ≃* SuzukiGroup m` (`m ≥ 1`) satisfies Property `(R)` (explicit nonreal nonlinear
   irreducible character of `P` via the trace character `(-1)^{Tr}` and mod-`2` cyclic-induction
   parity contradiction).
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical BigOperators Matrix

namespace Rukolaine.Proofs

section SuzukiMatrixAlgebra

private lemma isCyclic_of_injective_hom_sz {G1 G2 : Type*} [Group G1] [Group G2]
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

private def szSylowOfCardEqPPart {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (H : Subgroup G) (hHp : IsPGroup p H) (hHcard : Nat.card H = pPart p (Nat.card G)) :
    Sylow p G :=
  let P := hHp.exists_le_sylow.choose
  have hle : H ≤ (P : Subgroup G) := hHp.exists_le_sylow.choose_spec
  have heq : (P : Subgroup G) = H := (Subgroup.eq_of_le_of_card_ge hle (by
    have h1 := P.card_eq_multiplicity; change Nat.card P = pPart p (Nat.card G) at h1
    rw [h1, hHcard])).symm
  { toSubgroup := H
    isPGroup' := hHp
    is_maximal' := fun {Q} hQp hHQ => by
      rw [← heq] at hHQ ⊢; exact P.is_maximal' hQp hHQ }

private lemma sz_orderOf_conj {G : Type*} [Group G] (g x : G) :
    orderOf (g * x * g⁻¹) = orderOf x :=
  (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x)

private abbrev SzK (m : ℕ) : Type := GaloisField 2 (2 * m + 1)

private lemma szK_card (m : ℕ) : Nat.card (SzK m) = 2 ^ (2 * m + 1) :=
  GaloisField.card 2 (2 * m + 1) (by omega)

private lemma szK_two_eq_zero (m : ℕ) : (2 : SzK m) = 0 := by
  haveI : CharP (SzK m) 2 := inferInstance
  exact CharP.cast_eq_zero (SzK m) 2

private lemma szK_add_self (m : ℕ) (x : SzK m) : x + x = 0 := by
  linear_combination x * szK_two_eq_zero m

private lemma szK_neg_eq (m : ℕ) (x : SzK m) : -x = x := by
  linear_combination -(x * szK_two_eq_zero m)

private lemma szK_pow_card (m : ℕ) (x : SzK m) : x ^ (2 ^ (2 * m + 1)) = x := by
  let _ : Fintype (SzK m) := Fintype.ofFinite _
  have hc : Fintype.card (SzK m) = 2 ^ (2 * m + 1) := by
    rw [← Nat.card_eq_fintype_card]; exact szK_card m
  rw [← hc]; exact FiniteField.pow_card x

private lemma szTheta_zero (m : ℕ) : suzukiTheta m 0 = 0 := by
  unfold suzukiTheta; exact zero_pow (pow_ne_zero _ (by decide))

private lemma szTheta_one (m : ℕ) : suzukiTheta m 1 = 1 := by
  unfold suzukiTheta; exact one_pow _

private lemma szTheta_mul (m : ℕ) (x y : SzK m) :
    suzukiTheta m (x * y) = suzukiTheta m x * suzukiTheta m y := by
  unfold suzukiTheta; exact mul_pow x y _

private lemma szTheta_inv (m : ℕ) (x : SzK m) :
    suzukiTheta m x⁻¹ = (suzukiTheta m x)⁻¹ := by
  unfold suzukiTheta; exact inv_pow x _

private lemma szTheta_div (m : ℕ) (x y : SzK m) :
    suzukiTheta m (x / y) = suzukiTheta m x / suzukiTheta m y := by
  unfold suzukiTheta; exact div_pow x y _

private lemma szTheta_add (m : ℕ) (x y : SzK m) :
    suzukiTheta m (x + y) = suzukiTheta m x + suzukiTheta m y := by
  have h1 := map_add ((galoisFrobEquiv 2 (2 * m + 1)) ^ (m + 1)) x y
  simpa only [suzukiTheta, galoisFrobEquiv_pow_apply] using h1

private lemma szTheta_theta (m : ℕ) (x : SzK m) :
    suzukiTheta m (suzukiTheta m x) = x ^ 2 := by
  unfold suzukiTheta
  rw [← pow_mul, ← pow_add, show (m + 1) + (m + 1) = (2 * m + 1) + 1 by omega,
    pow_succ, pow_mul, szK_pow_card m x]

private lemma szTheta_injective (m : ℕ) : Function.Injective (suzukiTheta m) := by
  intro x y h
  have h2 : x ^ 2 = y ^ 2 := by rw [← szTheta_theta m x, ← szTheta_theta m y, h]
  have hsq : (x + y) ^ 2 = 0 := by
    have h2z := szK_two_eq_zero m
    linear_combination h2 + x * y * h2z + y ^ 2 * h2z
  have hxy : x + y = 0 := eq_zero_of_pow_eq_zero hsq
  linear_combination hxy - y * szK_two_eq_zero m

private lemma szTheta_bijective (m : ℕ) : Function.Bijective (suzukiTheta m) :=
  ⟨szTheta_injective m, Finite.injective_iff_surjective.mp (szTheta_injective m)⟩

private lemma szTheta_eq_zero_iff (m : ℕ) (x : SzK m) : suzukiTheta m x = 0 ↔ x = 0 :=
  ⟨fun h => szTheta_injective m (h.trans (szTheta_zero m).symm), fun h => h ▸ szTheta_zero m⟩

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma suzukiMatS_zero (m : ℕ) : suzukiMatS m 0 0 = 1 := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp [suzukiMatS, szTheta_zero]

private lemma suzukiMatS_mul (m : ℕ) (a b c d : SzK m) :
    suzukiMatS m a b * suzukiMatS m c d = suzukiMatS m (a + c) (b + d + c * suzukiTheta m a) := by
  have h2 := szK_two_eq_zero m
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [suzukiMatS, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, szTheta_add, szTheta_mul, szTheta_theta]
  all_goals try ring
  all_goals first
    | linear_combination (c * suzukiTheta m a) * h2
    | linear_combination -(a * c * suzukiTheta m a + a * c * suzukiTheta m c +
        c ^ 2 * suzukiTheta m a + a ^ 2 * suzukiTheta m c) * h2
    | linear_combination -(c * suzukiTheta m a) * h2

private lemma suzukiMatS_inv_mul (m : ℕ) (a b : SzK m) :
    suzukiMatS m a (b + a * suzukiTheta m a) * suzukiMatS m a b = 1 := by
  rw [suzukiMatS_mul]
  have h1 : a + a = 0 := szK_add_self m a
  have h2 : b + a * suzukiTheta m a + b + a * suzukiTheta m a = 0 := by
    linear_combination (b + a * suzukiTheta m a) * szK_two_eq_zero m
  rw [h1, h2, suzukiMatS_zero]

private lemma suzukiMatS_mul_inv (m : ℕ) (a b : SzK m) :
    suzukiMatS m a b * suzukiMatS m a (b + a * suzukiTheta m a) = 1 := by
  rw [suzukiMatS_mul]
  have h1 : a + a = 0 := szK_add_self m a
  have h2 : b + (b + a * suzukiTheta m a) + a * suzukiTheta m a = 0 := by
    linear_combination (b + a * suzukiTheta m a) * szK_two_eq_zero m
  rw [h1, h2, suzukiMatS_zero]

private def szS (m : ℕ) (a b : SzK m) : Matrix.GeneralLinearGroup (Fin 4) (SzK m) :=
  ⟨suzukiMatS m a b, suzukiMatS m a (b + a * suzukiTheta m a),
    suzukiMatS_mul_inv m a b, suzukiMatS_inv_mul m a b⟩

private lemma szS_mem (m : ℕ) (a b : SzK m) : szS m a b ∈ SuzukiGroup m :=
  Subgroup.subset_closure (Or.inl (Or.inl ⟨a, b, rfl⟩))

private lemma szS_mul (m : ℕ) (a b c d : SzK m) :
    szS m a b * szS m c d = szS m (a + c) (b + d + c * suzukiTheta m a) :=
  Units.ext (suzukiMatS_mul m a b c d)

private lemma szS_one (m : ℕ) : szS m 0 0 = 1 := Units.ext (suzukiMatS_zero m)

private lemma szS_inv (m : ℕ) (a b : SzK m) :
    (szS m a b)⁻¹ = szS m a (b + a * suzukiTheta m a) :=
  (eq_inv_of_mul_eq_one_left (Units.ext (suzukiMatS_inv_mul m a b))).symm

private lemma szS_inj (m : ℕ) {a b c d : SzK m} (h : szS m a b = szS m c d) :
    a = c ∧ b = d := by
  have hm := congr_arg Units.val h
  exact ⟨by simpa [szS, suzukiMatS] using congr_fun (congr_fun hm 1) 0,
    by simpa [szS, suzukiMatS] using congr_fun (congr_fun hm 2) 0⟩

private lemma suzukiMatM_one (m : ℕ) : suzukiMatM m 1 = 1 := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp [suzukiMatM, szTheta_one]

private lemma suzukiMatM_mul (m : ℕ) (x y : (SzK m)ˣ) :
    suzukiMatM m x * suzukiMatM m y = suzukiMatM m (x * y) := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp [suzukiMatM, Matrix.mul_apply, Fin.sum_univ_four, szTheta_mul, Units.val_mul, mul_inv]
  all_goals ring

private def szM (m : ℕ) (x : (SzK m)ˣ) : Matrix.GeneralLinearGroup (Fin 4) (SzK m) :=
  ⟨suzukiMatM m x, suzukiMatM m x⁻¹,
    by rw [suzukiMatM_mul, mul_inv_cancel, suzukiMatM_one],
    by rw [suzukiMatM_mul, inv_mul_cancel, suzukiMatM_one]⟩

private lemma szM_mem (m : ℕ) (x : (SzK m)ˣ) : szM m x ∈ SuzukiGroup m :=
  Subgroup.subset_closure (Or.inl (Or.inr ⟨x, rfl⟩))

private lemma szM_mul (m : ℕ) (x y : (SzK m)ˣ) : szM m x * szM m y = szM m (x * y) :=
  Units.ext (suzukiMatM_mul m x y)

private lemma szM_one (m : ℕ) : szM m 1 = 1 := Units.ext (suzukiMatM_one m)

private lemma szM_inv (m : ℕ) (x : (SzK m)ˣ) : (szM m x)⁻¹ = szM m x⁻¹ :=
  (eq_inv_of_mul_eq_one_left (by rw [szM_mul, inv_mul_cancel, szM_one])).symm

private lemma szM_inj (m : ℕ) : Function.Injective (szM m) := fun x y h => by
  have hm := congr_fun (congr_fun (congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 4) (SzK m) => u.1) h) 1) 1
  exact Units.ext (by simpa [szM, suzukiMatM] using hm)

private lemma suzukiMatT_sq (m : ℕ) : suzukiMatT m * suzukiMatT m = 1 := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp [suzukiMatT, Matrix.mul_apply, Fin.sum_univ_four]

private def szT (m : ℕ) : Matrix.GeneralLinearGroup (Fin 4) (SzK m) :=
  ⟨suzukiMatT m, suzukiMatT m, suzukiMatT_sq m, suzukiMatT_sq m⟩

private lemma szT_mem (m : ℕ) : szT m ∈ SuzukiGroup m :=
  Subgroup.subset_closure (Or.inr rfl)

private lemma szT_sq (m : ℕ) : szT m * szT m = 1 := Units.ext (suzukiMatT_sq m)

private lemma szT_inv (m : ℕ) : (szT m)⁻¹ = szT m :=
  (eq_inv_of_mul_eq_one_left (szT_sq m)).symm

private lemma szT_conj_M (m : ℕ) (x : (SzK m)ˣ) :
    szT m * szM m x * szT m = szM m x⁻¹ := by
  apply Units.ext
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp [szT, szM, suzukiMatT, suzukiMatM, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

private lemma szM_conj_S (m : ℕ) (x : (SzK m)ˣ) (a b : SzK m) :
    szM m x * szS m a b * (szM m x)⁻¹ =
      szS m ((suzukiTheta m (x : SzK m))⁻¹ * a) (((x : SzK m) ^ 2 * suzukiTheta m (x : SzK m))⁻¹ * b) := by
  rw [szM_inv]
  apply Units.ext
  have hx : (x : SzK m) ≠ 0 := x.ne_zero
  have hθx : suzukiTheta m (x : SzK m) ≠ 0 := by rwa [ne_eq, szTheta_eq_zero_iff]
  have hxinv : ((x⁻¹ : (SzK m)ˣ) : SzK m) = (x : SzK m)⁻¹ := Units.val_inv_eq_inv_val x
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [Units.val_mul, szM, szS, suzukiMatM, suzukiMatS, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
      show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
      show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, inv_inv, hxinv,
      szTheta_mul, szTheta_inv, szTheta_theta, pow_two]
  all_goals try field_simp [hx, hθx]
  all_goals try ring

private lemma sz_f_ne_zero (m : ℕ) (a b : SzK m) (hne : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 * suzukiTheta m a + a * b + suzukiTheta m b ≠ 0 := by
  intro hf
  by_cases ha : a = 0
  · subst ha
    simp [szTheta_zero] at hf
    rw [szTheta_eq_zero_iff] at hf
    exact hne.elim (fun h => h rfl) (fun h => h hf)
  · have hθa : suzukiTheta m a ≠ 0 := by rwa [ne_eq, szTheta_eq_zero_iff]
    set u : SzK m := b / (a * suzukiTheta m a)
    have hu : 1 + u + suzukiTheta m u = 0 := by
      have h1 : suzukiTheta m u = suzukiTheta m b / (suzukiTheta m a * a ^ 2) := by
        simp only [u, szTheta_div, szTheta_mul, szTheta_theta]
      rw [h1]; dsimp only [u]
      field_simp [ha, hθa]
      linear_combination hf
    have huθ : 1 + suzukiTheta m u + u ^ 2 = 0 := by
      have := congr_arg (suzukiTheta m) hu
      simpa [szTheta_add, szTheta_one, szTheta_zero, szTheta_theta] using this
    have husq : u ^ 2 = u := by
      linear_combination huθ - hu
    have hu01 : u = 0 ∨ u = 1 := by
      have hfac : u * (u + 1) = 0 := by linear_combination husq + u * szK_two_eq_zero m
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linear_combination h1 - szK_two_eq_zero m)
    rcases hu01 with h0 | h1
    · rw [h0] at hu; simp [szTheta_zero] at hu
    · rw [h1] at hu; simp [szTheta_one, szK_add_self] at hu

/-- Explicit Bruhat identity: for `(a, b) ≠ (0, 0)`,
`T * S(a, b) * T = S(a₁, b₁) * M(x) * T * S(a₂, b₂)`. -/
private lemma sz_bruhat_identity (m : ℕ) (a b : SzK m) (hne : a ≠ 0 ∨ b ≠ 0) :
    let f := a ^ 2 * suzukiTheta m a + a * b + suzukiTheta m b
    let g := a * suzukiTheta m a + b
    have hf : f ≠ 0 := sz_f_ne_zero m a b hne
    have hθf : suzukiTheta m f ≠ 0 := by rwa [ne_eq, szTheta_eq_zero_iff]
    let x : (SzK m)ˣ := Units.mk0 (suzukiTheta m f / f) (div_ne_zero hθf hf)
    let a₁ := b / f
    let b₁ := a / f
    let a₂ := g / f
    let b₂ := a / f + a₂ * suzukiTheta m a₂
    szT m * szS m a b * szT m = szS m a₁ b₁ * szM m x * szT m * szS m a₂ b₂ := by
  intro f g hf hθf x a₁ b₁ a₂ b₂
  have h2 := szK_two_eq_zero m
  have hxval : (x : SzK m) = suzukiTheta m f / f := rfl
  have hxinv : ((x⁻¹ : (SzK m)ˣ) : SzK m) = f / suzukiTheta m f := by
    rw [Units.val_inv_eq_inv_val, hxval, inv_div]
  have hθx : suzukiTheta m (x : SzK m) = f ^ 2 / suzukiTheta m f := by
    rw [hxval, szTheta_div, szTheta_theta]
  have hθxinv : suzukiTheta m ((x⁻¹ : (SzK m)ˣ) : SzK m) = suzukiTheta m f / f ^ 2 := by
    rw [hxinv, szTheta_div, szTheta_theta]
  have hf_def : f = a ^ 2 * suzukiTheta m a + a * b + suzukiTheta m b := rfl
  have hθf_def : suzukiTheta m f = a ^ 2 * (suzukiTheta m a) ^ 2 + suzukiTheta m a * suzukiTheta m b + b ^ 2 := by
    rw [hf_def, szTheta_add, szTheta_add, szTheta_mul, szTheta_mul, szTheta_theta, szTheta_theta]
    simp only [sq, szTheta_mul]; ring
  have hg_def : g = a * suzukiTheta m a + b := rfl
  have hθg_def : suzukiTheta m g = suzukiTheta m a * a ^ 2 + suzukiTheta m b := by
    rw [hg_def, szTheta_add, szTheta_mul, szTheta_theta]
  apply Units.ext
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [Units.val_mul, szT, szS, szM, suzukiMatT, suzukiMatS, suzukiMatM,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
      show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
      show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
      hxval, hxinv, hθx, hθxinv]
  all_goals try dsimp only [a₁, b₁, a₂, b₂]
  all_goals try simp only [szTheta_add, szTheta_mul, szTheta_div, szTheta_theta]
  all_goals try field_simp [hf, hθf]
  all_goals try simp only [hθf_def, hθg_def]
  all_goals try simp only [hf_def, hg_def]
  all_goals
    try ring
    try
      have hof_mod : ∀ (n : ℕ) [n.AtLeastTwo], (OfNat.ofNat n : SzK m) = if n % 2 = 0 then 0 else 1 := fun n _ => by
        have h1 : (OfNat.ofNat n : SzK m) = ((n % 2 : ℕ) : SzK m) := by
          have hcast : (OfNat.ofNat n : SzK m) = (n : SzK m) := (Nat.cast_ofNat (R := SzK m)).symm
          rw [hcast]
          conv_lhs => rw [← Nat.div_add_mod n 2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add]
        rw [h1]
        have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
        by_cases he : n % 2 = 0
        · rw [he, if_pos rfl, Nat.cast_zero]
        · have h1' : n % 2 = 1 := by omega
          rw [h1', if_neg (by omega), Nat.cast_one]
      rw [← sub_eq_zero]
      ring_nf
      simp only [hof_mod]
      norm_num
      try ring

/-- The Suzuki Sylow `2`-subgroup `P = {S(a, b)} ≤ SuzukiGroup m`. -/
private def szP (m : ℕ) : Subgroup (SuzukiGroup m) where
  carrier := {g | ∃ a b : SzK m, g.1 = szS m a b}
  one_mem' := ⟨0, 0, (szS_one m).symm⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨a, b, h1⟩ ⟨c, d, h2⟩
    refine ⟨a + c, b + d + c * suzukiTheta m a, ?_⟩
    change g₁.1 * g₂.1 = _; rw [h1, h2, szS_mul]
  inv_mem' := by
    rintro g ⟨a, b, h⟩
    refine ⟨a, b + a * suzukiTheta m a, ?_⟩
    change g.1⁻¹ = _; rw [h, szS_inv]

/-- The Suzuki cyclic torus `H = {M(λ)} ≤ SuzukiGroup m`. -/
private def szH (m : ℕ) : Subgroup (SuzukiGroup m) where
  carrier := {g | ∃ x : (SzK m)ˣ, g.1 = szM m x}
  one_mem' := ⟨1, (szM_one m).symm⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨x, h1⟩ ⟨y, h2⟩
    refine ⟨x * y, ?_⟩; change g₁.1 * g₂.1 = _; rw [h1, h2, szM_mul]
  inv_mem' := by
    rintro g ⟨x, h⟩
    refine ⟨x⁻¹, ?_⟩; change g.1⁻¹ = _; rw [h, szM_inv]

/-- The Borel subgroup `B = P ⋊ H = {S(a, b) * M(λ)} ≤ SuzukiGroup m`. -/
private def szB (m : ℕ) : Subgroup (SuzukiGroup m) where
  carrier := {g | ∃ (a b : SzK m) (x : (SzK m)ˣ), g.1 = szS m a b * szM m x}
  one_mem' := ⟨0, 0, 1, by rw [szS_one, szM_one, mul_one]; rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨a, b, x, h1⟩ ⟨c, d, y, h2⟩
    refine ⟨a + (suzukiTheta m (x : SzK m))⁻¹ * c,
      b + (((x : SzK m) ^ 2 * suzukiTheta m (x : SzK m))⁻¹ * d) +
        ((suzukiTheta m (x : SzK m))⁻¹ * c) * suzukiTheta m a,
      x * y, ?_⟩
    change g₁.1 * g₂.1 = _
    rw [h1, h2]
    have hconj := szM_conj_S m x c d
    have hswap : szM m x * szS m c d =
        szS m ((suzukiTheta m (x : SzK m))⁻¹ * c) (((x : SzK m) ^ 2 * suzukiTheta m (x : SzK m))⁻¹ * d) *
        szM m x := by
      calc szM m x * szS m c d = (szM m x * szS m c d * (szM m x)⁻¹) * szM m x := by group
        _ = _ := by rw [hconj]
    calc szS m a b * szM m x * (szS m c d * szM m y)
        = szS m a b * (szM m x * szS m c d) * szM m y := by group
      _ = szS m a b * (szS m ((suzukiTheta m (x : SzK m))⁻¹ * c) (((x : SzK m) ^ 2 * suzukiTheta m (x : SzK m))⁻¹ * d) * szM m x) * szM m y := by rw [hswap]
      _ = (szS m a b * szS m ((suzukiTheta m (x : SzK m))⁻¹ * c) (((x : SzK m) ^ 2 * suzukiTheta m (x : SzK m))⁻¹ * d)) * (szM m x * szM m y) := by group
      _ = _ := by rw [szS_mul, szM_mul]
  inv_mem' := by
    rintro g ⟨a, b, x, h⟩
    have hinv : g.1⁻¹ = (szM m x)⁻¹ * (szS m a b)⁻¹ := by rw [h, mul_inv_rev]
    rw [szM_inv, szS_inv] at hinv
    have hconj := szM_conj_S m x⁻¹ a (b + a * suzukiTheta m a)
    have hswap : szM m x⁻¹ * szS m a (b + a * suzukiTheta m a) =
        szS m ((suzukiTheta m ((x⁻¹ : (SzK m)ˣ) : SzK m))⁻¹ * a)
          (((((x⁻¹ : (SzK m)ˣ) : SzK m) ^ 2 * suzukiTheta m ((x⁻¹ : (SzK m)ˣ) : SzK m))⁻¹) * (b + a * suzukiTheta m a)) * szM m x⁻¹ := by
      calc szM m x⁻¹ * szS m a (b + a * suzukiTheta m a)
          = (szM m x⁻¹ * szS m a (b + a * suzukiTheta m a) * (szM m x⁻¹)⁻¹) * szM m x⁻¹ := by group
        _ = _ := by rw [hconj]
    exact ⟨_, _, x⁻¹, hinv.trans hswap⟩

private lemma sz_bruhat_mem (m : ℕ) (g : SuzukiGroup m) :
    g ∈ szB m ∨ ∃ (b : szB m) (c d : SzK m), g.1 = b.1.1 * szT m * szS m c d := by
  -- Show the union B ∪ B*T*P is a subgroup containing all generators S(a,b), M(λ), T!
  let U : Set (Matrix.GeneralLinearGroup (Fin 4) (SzK m)) :=
    {A | (∃ a b x, A = szS m a b * szM m x) ∨ (∃ a b x c d, A = szS m a b * szM m x * szT m * szS m c d)}
  have hU_mul_S : ∀ A ∈ U, ∀ c d : SzK m, A * szS m c d ∈ U := by
    intro A hA c d
    rcases hA with ⟨a, b, x, rfl⟩ | ⟨a, b, x, c0, d0, rfl⟩
    · left
      have h1 : (⟨szS m a b * szM m x, (SuzukiGroup m).mul_mem (szS_mem m a b) (szM_mem m x)⟩ : SuzukiGroup m) ∈ szB m :=
        ⟨a, b, x, rfl⟩
      have h2 : (⟨szS m c d * szM m 1, (SuzukiGroup m).mul_mem (szS_mem m c d) (szM_mem m 1)⟩ : SuzukiGroup m) ∈ szB m :=
        ⟨c, d, 1, rfl⟩
      rcases (szB m).mul_mem h1 h2 with ⟨a', b', x', heq⟩
      exact ⟨a', b', x', by simpa [szM_one] using heq⟩
    · right
      refine ⟨a, b, x, c0 + c, d0 + d + c * suzukiTheta m c0, ?_⟩
      rw [mul_assoc, szS_mul]
  have hU_mul_M : ∀ A ∈ U, ∀ y : (SzK m)ˣ, A * szM m y ∈ U := by
    intro A hA y
    rcases hA with ⟨a, b, x, rfl⟩ | ⟨a, b, x, c0, d0, rfl⟩
    · left; exact ⟨a, b, x * y, by rw [mul_assoc, szM_mul]⟩
    · right
      have hswapS : szS m c0 d0 * szM m y =
          szM m y * szS m ((suzukiTheta m ((y⁻¹ : (SzK m)ˣ) : SzK m))⁻¹ * c0)
            (((((y⁻¹ : (SzK m)ˣ) : SzK m) ^ 2 * suzukiTheta m ((y⁻¹ : (SzK m)ˣ) : SzK m))⁻¹) * d0) := by
        have hconj := szM_conj_S m y⁻¹ c0 d0
        rw [szM_inv, inv_inv] at hconj
        calc szS m c0 d0 * szM m y = szM m y * (szM m y⁻¹ * szS m c0 d0 * szM m y) := by rw [← mul_assoc, ← mul_assoc, szM_mul, mul_inv_cancel, szM_one, one_mul]
          _ = _ := by rw [hconj]
      have hswapT : szT m * szM m y = szM m y⁻¹ * szT m := by
        calc szT m * szM m y = (szT m * szM m y * szT m) * szT m := by rw [mul_assoc, szT_sq, mul_one]
          _ = szM m y⁻¹ * szT m := by rw [szT_conj_M]
      refine ⟨a, b, x * y⁻¹, (suzukiTheta m ((y⁻¹ : (SzK m)ˣ) : SzK m))⁻¹ * c0,
        ((((y⁻¹ : (SzK m)ˣ) : SzK m) ^ 2 * suzukiTheta m ((y⁻¹ : (SzK m)ˣ) : SzK m))⁻¹) * d0, ?_⟩
      calc szS m a b * szM m x * szT m * szS m c0 d0 * szM m y
          = szS m a b * szM m x * szT m * (szS m c0 d0 * szM m y) := by group
        _ = szS m a b * szM m x * (szT m * szM m y) *
            szS m ((suzukiTheta m ((y⁻¹ : (SzK m)ˣ) : SzK m))⁻¹ * c0)
              (((((y⁻¹ : (SzK m)ˣ) : SzK m) ^ 2 * suzukiTheta m ((y⁻¹ : (SzK m)ˣ) : SzK m))⁻¹) * d0) := by rw [hswapS]; group
        _ = szS m a b * (szM m x * szM m y⁻¹) * szT m *
            szS m ((suzukiTheta m ((y⁻¹ : (SzK m)ˣ) : SzK m))⁻¹ * c0)
              (((((y⁻¹ : (SzK m)ˣ) : SzK m) ^ 2 * suzukiTheta m ((y⁻¹ : (SzK m)ˣ) : SzK m))⁻¹) * d0) := by rw [hswapT]; group
        _ = _ := by rw [szM_mul]
  have hU_mul_T : ∀ A ∈ U, A * szT m ∈ U := by
    intro A hA
    rcases hA with ⟨a, b, x, rfl⟩ | ⟨a, b, x, c0, d0, rfl⟩
    · right; exact ⟨a, b, x, 0, 0, by rw [szS_one, mul_one]⟩
    · by_cases h0 : c0 = 0 ∧ d0 = 0
      · left; rcases h0 with ⟨rfl, rfl⟩
        exact ⟨a, b, x, by rw [szS_one, mul_one, mul_assoc, szT_sq, mul_one]⟩
      · right
        have hne : c0 ≠ 0 ∨ d0 ≠ 0 := by tauto
        have hbr := sz_bruhat_identity m c0 d0 hne
        have hB1 : (⟨szS m a b * szM m x, (SuzukiGroup m).mul_mem (szS_mem m a b) (szM_mem m x)⟩ : SuzukiGroup m) ∈ szB m :=
          ⟨a, b, x, rfl⟩
        let f := c0 ^ 2 * suzukiTheta m c0 + c0 * d0 + suzukiTheta m d0
        have hf : f ≠ 0 := sz_f_ne_zero m c0 d0 hne
        have hθf : suzukiTheta m f ≠ 0 := by rwa [ne_eq, szTheta_eq_zero_iff]
        let xu : (SzK m)ˣ := Units.mk0 (suzukiTheta m f / f) (div_ne_zero hθf hf)
        have hB2 : (⟨szS m (d0 / f) (c0 / f) * szM m xu,
            (SuzukiGroup m).mul_mem (szS_mem m _ _) (szM_mem m xu)⟩ : SuzukiGroup m) ∈ szB m :=
          ⟨d0 / f, c0 / f, xu, rfl⟩
        rcases (szB m).mul_mem hB1 hB2 with ⟨a', b', x', hBprod⟩
        let a2 := (c0 * suzukiTheta m c0 + d0) / f
        let b2 := c0 / f + a2 * suzukiTheta m a2
        refine ⟨a', b', x', a2, b2, ?_⟩
        calc szS m a b * szM m x * szT m * szS m c0 d0 * szT m
            = (szS m a b * szM m x) * (szT m * szS m c0 d0 * szT m) := by group
          _ = (szS m a b * szM m x) * (szS m (d0 / f) (c0 / f) * szM m xu * szT m * szS m a2 b2) := by
              rw [hbr]
          _ = ((szS m a b * szM m x) * (szS m (d0 / f) (c0 / f) * szM m xu)) * szT m * szS m a2 b2 := by group
          _ = _ := by rw [show (szS m a b * szM m x) * (szS m (d0 / f) (c0 / f) * szM m xu) =
              szS m a' b' * szM m x' from hBprod]
  have h1U : (1 : Matrix.GeneralLinearGroup (Fin 4) (SzK m)) ∈ U :=
    Or.inl ⟨0, 0, 1, by rw [szS_one, szM_one, mul_one]⟩
  -- Induct on SuzukiGroup m = Subgroup.closure genSet!
  have hmemU : ∀ A ∈ SuzukiGroup m, ∀ X ∈ U, X * A ∈ U := by
    intro A hA
    induction hA using Subgroup.closure_induction with
    | mem A hgen =>
      intro X hX
      rcases hgen with (⟨a, b, h⟩ | ⟨y, h⟩) | h
      · have hEq : A = szS m a b := Units.ext h
        rw [hEq]; exact hU_mul_S X hX a b
      · have hEq : A = szM m y := Units.ext h
        rw [hEq]; exact hU_mul_M X hX y
      · have hEq : A = szT m := Units.ext h
        rw [hEq]; exact hU_mul_T X hX
    | one => intro X hX; simpa using hX
    | mul A B _ _ ihA ihB => intro X hX; rw [← mul_assoc]; exact ihB _ (ihA X hX)
    | inv A hA ihA =>
      -- Every generator's inverse is also a generator, so closure_induction with inv_mem!
      -- Even simpler: since GL_4(K) is finite, A⁻¹ = A^(orderOf A - 1)!
      intro X hX
      let _ : Fintype (Matrix.GeneralLinearGroup (Fin 4) (SzK m)) := Fintype.ofFinite _
      have hpos : 0 < orderOf A := orderOf_pos A
      have hinv_pow : A⁻¹ = A ^ (orderOf A - 1) :=
        (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one])).symm
      rw [hinv_pow]
      have hpow : ∀ k : ℕ, ∀ Y ∈ U, Y * A ^ k ∈ U := fun k => by
        induction k with
        | zero => intro Y hY; simpa using hY
        | succ k ihk => intro Y hY; rw [pow_succ, ← mul_assoc]; exact ihA _ (ihk Y hY)
      exact hpow (orderOf A - 1) X hX
  have hgU : g.1 ∈ U := by simpa using hmemU g.1 g.2 1 h1U
  rcases hgU with ⟨a, b, x, h⟩ | ⟨a, b, x, c, d, h⟩
  · exact Or.inl ⟨a, b, x, h⟩
  · right
    refine ⟨⟨⟨szS m a b * szM m x, (SuzukiGroup m).mul_mem (szS_mem m a b) (szM_mem m x)⟩,
      ⟨a, b, x, rfl⟩⟩, c, d, h⟩

/-- Uniqueness of Bruhat representation in `B`: `(a, b, x) ↦ S(a, b) * M(x)` is injective,
and every element of `B` has `(0, 3)` entry `0`. -/
private lemma szB_entry03 (m : ℕ) (a b : SzK m) (x : (SzK m)ˣ) :
    (szS m a b * szM m x).1 0 3 = 0 := by
  simp [szS, szM, suzukiMatS, suzukiMatM, Matrix.mul_apply, Fin.sum_univ_four]

private lemma szB_inj (m : ℕ) {a₁ b₁ a₂ b₂ : SzK m} {x₁ x₂ : (SzK m)ˣ}
    (h : szS m a₁ b₁ * szM m x₁ = szS m a₂ b₂ * szM m x₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ x₁ = x₂ := by
  have hm := congr_arg Units.val h
  have h11 := congr_fun (congr_fun hm 1) 1
  have hx : x₁ = x₂ := Units.ext (by
    simpa [szS, szM, suzukiMatS, suzukiMatM, Matrix.mul_apply, Fin.sum_univ_four] using h11)
  subst hx
  have hS : szS m a₁ b₁ = szS m a₂ b₂ := mul_right_cancel h
  obtain ⟨ha, hb⟩ := szS_inj m hS
  exact ⟨ha, hb, rfl⟩

/-- Uniqueness of Bruhat representation in `B * T * P`:
`(0, 3)` entry of `S(a₁, b₁) * M(x) * T * S(a₂, b₂)` is `x * θ(x) ≠ 0`, and `(a₁, b₁, x, a₂, b₂)`
is uniquely determined! -/
private lemma szBTP_entry03 (m : ℕ) (a₁ b₁ a₂ b₂ : SzK m) (x : (SzK m)ˣ) :
    (szS m a₁ b₁ * szM m x * szT m * szS m a₂ b₂).1 0 3 = (x : SzK m) * suzukiTheta m (x : SzK m) := by
  simp [szS, szM, szT, suzukiMatS, suzukiMatM, suzukiMatT, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

private lemma szBTP_inj (m : ℕ) {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : SzK m} {x₁ x₂ : (SzK m)ˣ}
    (h : szS m a₁ b₁ * szM m x₁ * szT m * szS m c₁ d₁ =
         szS m a₂ b₂ * szM m x₂ * szT m * szS m c₂ d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ x₁ = x₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  have h03 := congr_fun (congr_fun (congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 4) (SzK m) => u.1) h) 0) 3
  rw [szBTP_entry03, szBTP_entry03] at h03
  have hfx : ∀ y : (SzK m)ˣ, suzukiTheta m ((y : SzK m) * suzukiTheta m (y : SzK m)) /
      ((y : SzK m) * suzukiTheta m (y : SzK m)) = (y : SzK m) := fun y => by
    have hy : (y : SzK m) ≠ 0 := y.ne_zero
    have hθy : suzukiTheta m (y : SzK m) ≠ 0 := by rwa [ne_eq, szTheta_eq_zero_iff]
    rw [szTheta_mul, szTheta_theta]; field_simp [hy, hθy]
  have hx : x₁ = x₂ := Units.ext (by rw [← hfx x₁, ← hfx x₂, h03])
  subst hx
  have hcol3 : ∀ (a b c d : SzK m),
      (szS m a b * szM m x₁ * szT m * szS m c d).1 1 3 = a * ((x₁ : SzK m) * suzukiTheta m (x₁ : SzK m)) ∧
      (szS m a b * szM m x₁ * szT m * szS m c d).1 2 3 = b * ((x₁ : SzK m) * suzukiTheta m (x₁ : SzK m)) := by
    intro a b c d
    constructor <;>
    · simp [szS, szM, szT, suzukiMatS, suzukiMatM, suzukiMatT, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  have hf_ne : (x₁ : SzK m) * suzukiTheta m (x₁ : SzK m) ≠ 0 :=
    mul_ne_zero x₁.ne_zero (by rw [ne_eq, szTheta_eq_zero_iff]; exact x₁.ne_zero)
  have h13 := congr_fun (congr_fun (congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 4) (SzK m) => u.1) h) 1) 3
  rw [(hcol3 a₁ b₁ c₁ d₁).1, (hcol3 a₂ b₂ c₂ d₂).1] at h13
  have ha : a₁ = a₂ := mul_right_cancel₀ hf_ne h13
  have h23 := congr_fun (congr_fun (congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 4) (SzK m) => u.1) h) 2) 3
  rw [(hcol3 a₁ b₁ c₁ d₁).2, (hcol3 a₂ b₂ c₂ d₂).2] at h23
  have hb : b₁ = b₂ := mul_right_cancel₀ hf_ne h23
  subst ha; subst hb
  have hS : szS m c₁ d₁ = szS m c₂ d₂ := mul_left_cancel h
  obtain ⟨hc, hd⟩ := szS_inj m hS
  exact ⟨rfl, rfl, rfl, hc, hd⟩

private lemma szP_card (m : ℕ) : Nat.card (szP m) = (2 ^ (2 * m + 1)) ^ 2 := by
  let e : (SzK m × SzK m) ≃ szP m :=
    Equiv.ofBijective (fun p => ⟨⟨szS m p.1 p.2, szS_mem m p.1 p.2⟩, ⟨p.1, p.2, rfl⟩⟩)
      ⟨fun p₁ p₂ h => by
        obtain ⟨ha, hb⟩ := szS_inj m (congr_arg (fun z : szP m => z.1.1) h)
        exact Prod.ext ha hb,
       fun ⟨g, a, b, h⟩ => ⟨(a, b), Subtype.ext (Subtype.ext h.symm)⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, szK_card m, sq]

private lemma szH_card (m : ℕ) : Nat.card (szH m) = 2 ^ (2 * m + 1) - 1 := by
  let e : (SzK m)ˣ ≃ szH m :=
    Equiv.ofBijective (fun x => ⟨⟨szM m x, szM_mem m x⟩, ⟨x, rfl⟩⟩)
      ⟨fun x y h => szM_inj m (congr_arg (fun z : szH m => z.1.1) h),
       fun ⟨g, x, h⟩ => ⟨x, Subtype.ext (Subtype.ext h.symm)⟩⟩
  let _ : Fintype (SzK m) := Fintype.ofFinite _
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, szK_card m]

private lemma szH_cyclic (m : ℕ) : IsCyclic (szH m) := by
  let e : (SzK m)ˣ ≃* szH m :=
    MulEquiv.ofBijective
      ({ toFun := fun x => ⟨⟨szM m x, szM_mem m x⟩, ⟨x, rfl⟩⟩
         map_one' := Subtype.ext (Subtype.ext (szM_one m))
         map_mul' := fun x y => Subtype.ext (Subtype.ext (szM_mul m x y).symm) } : (SzK m)ˣ →* szH m)
      ⟨fun x y h => szM_inj m (congr_arg (fun z : szH m => z.1.1) h),
       fun ⟨g, x, h⟩ => ⟨x, Subtype.ext (Subtype.ext h.symm)⟩⟩
  exact isCyclic_of_surjective e.toMonoidHom e.surjective

private lemma szB_card (m : ℕ) : Nat.card (szB m) = (2 ^ (2 * m + 1)) ^ 2 * (2 ^ (2 * m + 1) - 1) := by
  let e : ((SzK m × SzK m) × (SzK m)ˣ) ≃ szB m :=
    Equiv.ofBijective
      (fun p => ⟨⟨szS m p.1.1 p.1.2 * szM m p.2,
          (SuzukiGroup m).mul_mem (szS_mem m p.1.1 p.1.2) (szM_mem m p.2)⟩,
        ⟨p.1.1, p.1.2, p.2, rfl⟩⟩)
      ⟨fun p₁ p₂ h => by
        obtain ⟨ha, hb, hx⟩ := szB_inj m (congr_arg (fun z : szB m => z.1.1) h)
        exact Prod.ext (Prod.ext ha hb) hx,
       fun ⟨g, a, b, x, h⟩ => ⟨((a, b), x), Subtype.ext (Subtype.ext h.symm)⟩⟩
  let _ : Fintype (SzK m) := Fintype.ofFinite _
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod, szK_card m, sq,
    Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, szK_card m]

private lemma suzukiGroup_card (m : ℕ) :
    Nat.card (SuzukiGroup m) =
      (2 ^ (2 * m + 1)) ^ 2 * (2 ^ (2 * m + 1) - 1) * ((2 ^ (2 * m + 1)) ^ 2 + 1) := by
  let e : (szB m ⊕ (szB m × (SzK m × SzK m))) ≃ SuzukiGroup m :=
    Equiv.ofBijective
      (Sum.elim (fun b => b.1) (fun p =>
        ⟨p.1.1.1 * szT m * szS m p.2.1 p.2.2,
          (SuzukiGroup m).mul_mem ((SuzukiGroup m).mul_mem p.1.1.2 (szT_mem m)) (szS_mem m p.2.1 p.2.2)⟩))
      ⟨fun u v huv => by
        cases u with
        | inl b₁ =>
          cases v with
          | inl b₂ => exact congr_arg Sum.inl (Subtype.ext huv)
          | inr p₂ =>
            exfalso
            rcases b₁.2 with ⟨a₁, b₁', x₁, hb1⟩
            rcases p₂.1.2 with ⟨a₂, b₂', x₂, hb2⟩
            have h03 := congr_fun (congr_fun (congr_arg (fun z : SuzukiGroup m => z.1.1) huv) 0) 3
            dsimp only [Sum.elim_inl, Sum.elim_inr] at h03
            rw [hb1, hb2, szB_entry03, szBTP_entry03] at h03
            exact mul_ne_zero x₂.ne_zero (by rw [ne_eq, szTheta_eq_zero_iff]; exact x₂.ne_zero) h03.symm
        | inr p₁ =>
          cases v with
          | inl b₂ =>
            exfalso
            rcases p₁.1.2 with ⟨a₁, b₁', x₁, hb1⟩
            rcases b₂.2 with ⟨a₂, b₂', x₂, hb2⟩
            have h03 := congr_fun (congr_fun (congr_arg (fun z : SuzukiGroup m => z.1.1) huv) 0) 3
            dsimp only [Sum.elim_inl, Sum.elim_inr] at h03
            rw [hb1, hb2, szB_entry03, szBTP_entry03] at h03
            exact mul_ne_zero x₁.ne_zero (by rw [ne_eq, szTheta_eq_zero_iff]; exact x₁.ne_zero) h03
          | inr p₂ =>
            rcases p₁.1.2 with ⟨a₁, b₁', x₁, hb1⟩
            rcases p₂.1.2 with ⟨a₂, b₂', x₂, hb2⟩
            have hm : szS m a₁ b₁' * szM m x₁ * szT m * szS m p₁.2.1 p₁.2.2 =
                szS m a₂ b₂' * szM m x₂ * szT m * szS m p₂.2.1 p₂.2.2 := by
              have := congr_arg Subtype.val huv
              dsimp only [Sum.elim_inr] at this; rwa [hb1, hb2] at this
            obtain ⟨ha, hb, hx, hc, hd⟩ := szBTP_inj m hm
            have hp1 : p₁.1 = p₂.1 := Subtype.ext (Subtype.ext (by rw [hb1, hb2, ha, hb, hx]))
            have hp2 : p₁.2 = p₂.2 := Prod.ext hc hd
            exact congr_arg Sum.inr (Prod.ext hp1 hp2),
       fun g => by
        rcases sz_bruhat_mem m g with hb | ⟨b, c, d, h⟩
        · exact ⟨Sum.inl ⟨g, hb⟩, rfl⟩
        · exact ⟨Sum.inr (b, (c, d)), Subtype.ext h.symm⟩⟩
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_prod, Nat.card_prod, szB_card m, szK_card m]
  ring

private lemma szP_normal_in_B (m : ℕ) (b : szB m) (p : szP m) :
    b.1 * p.1 * b.1⁻¹ ∈ szP m := by
  rcases b.2 with ⟨a, b0, x, hb⟩
  rcases p.2 with ⟨c, d, hp⟩
  have h1 : b.1.1 * p.1.1 * b.1.1⁻¹ =
      szS m a b0 * (szM m x * szS m c d * (szM m x)⁻¹) * (szS m a b0)⁻¹ := by
    rw [hb, hp]; group
  rw [szM_conj_S, szS_inv, szS_mul, szS_mul] at h1
  exact ⟨_, _, h1⟩

/-- `szP m` is a TI subgroup of `SuzukiGroup m`: if `g ∉ szB m` then `g * P * g⁻¹ ∩ P = ⊥`. -/
private lemma szP_TI (m : ℕ) (g : SuzukiGroup m) (p₁ p₂ : szP m) (hp1 : p₁ ≠ 1)
    (hconj : g * p₁.1 * g⁻¹ = p₂.1) : g ∈ szB m := by
  rcases sz_bruhat_mem m g with hb | ⟨b, c, d, hg⟩
  · exact hb
  · exfalso
    -- Write g = b * T * s with s ∈ P. Then T * (s * p₁ * s⁻¹) * T = b⁻¹ * p₂ * b ∈ P!
    let s : szP m := ⟨⟨szS m c d, szS_mem m c d⟩, ⟨c, d, rfl⟩⟩
    let p₁' : szP m := s * p₁ * s⁻¹
    have hp1'_ne1 : p₁' ≠ 1 := fun h => hp1 (by
      calc p₁ = s⁻¹ * (s * p₁ * s⁻¹) * s := by group
        _ = 1 := by rw [show s * p₁ * s⁻¹ = p₁' from rfl, h]; group)
    let p₂' : szP m := ⟨b.1⁻¹ * p₂.1 * b.1, by
      have := szP_normal_in_B m b⁻¹ p₂; simpa using this⟩
    have hTconj : szT m * p₁'.1.1 * szT m = p₂'.1.1 := by
      have h1 : b.1.1 * szT m * p₁'.1.1 * (szT m * b.1.1⁻¹) = p₂.1.1 := by
        have h2 : g.1 * p₁.1.1 * g.1⁻¹ = p₂.1.1 := by
          have := congr_arg Subtype.val hconj; simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using this
        rw [hg] at h2
        calc b.1.1 * szT m * (szS m c d * p₁.1.1 * (szS m c d)⁻¹) * (szT m * b.1.1⁻¹)
            = (b.1.1 * szT m * szS m c d) * p₁.1.1 * (b.1.1 * szT m * szS m c d)⁻¹ := by
              rw [mul_inv_rev, mul_inv_rev, szT_inv]; group
          _ = p₂.1.1 := h2
      calc szT m * p₁'.1.1 * szT m
          = b.1.1⁻¹ * (b.1.1 * szT m * p₁'.1.1 * (szT m * b.1.1⁻¹)) * b.1.1 := by group
        _ = b.1.1⁻¹ * p₂.1.1 * b.1.1 := by rw [h1]
        _ = p₂'.1.1 := rfl
    rcases p₁'.2 with ⟨a₁, b₁, hp1'⟩
    rcases p₂'.2 with ⟨a₂, b₂, hp2'⟩
    rw [hp1', hp2'] at hTconj
    have hne : a₁ ≠ 0 ∨ b₁ ≠ 0 := by
      by_contra h0; push Not at h0
      exact hp1'_ne1 (Subtype.ext (Subtype.ext (by rw [hp1', h0.1, h0.2, szS_one]; rfl)))
    have h03 := congr_fun (congr_fun (congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 4) (SzK m) => u.1) hTconj) 0) 3
    have hL : (szT m * szS m a₁ b₁ * szT m).1 0 3 = a₁ ^ 2 * suzukiTheta m a₁ + a₁ * b₁ + suzukiTheta m b₁ := by
      simp [szT, szS, suzukiMatT, suzukiMatS, Matrix.mul_apply, Fin.sum_univ_four]
    have hR : (szS m a₂ b₂).1 0 3 = 0 := by simp [szS, suzukiMatS]
    rw [hL, hR] at h03
    exact sz_f_ne_zero m a₁ b₁ hne h03

private lemma szB_frobenius_centralizer (m : ℕ) (x : (SzK m)ˣ) (hx : x ≠ 1) (a b : SzK m)
    (hcomm : szM m x * szS m a b = szS m a b * szM m x) : a = 0 ∧ b = 0 := by
  have hconj : szM m x * szS m a b * (szM m x)⁻¹ = szS m a b := by
    rw [hcomm]; group
  rw [szM_conj_S] at hconj
  obtain ⟨ha, hb⟩ := szS_inj m hconj
  have hθne : suzukiTheta m (x : SzK m) ≠ 1 := fun h => hx (Units.ext (szTheta_injective m (h.trans (szTheta_one m).symm)))
  have hθne0 : suzukiTheta m (x : SzK m) ≠ 0 := by rw [ne_eq, szTheta_eq_zero_iff]; exact x.ne_zero
  have ha0 : a = 0 := by
    by_contra ha_ne
    have h1 : (suzukiTheta m (x : SzK m))⁻¹ = 1 := mul_right_cancel₀ ha_ne (by simpa using ha)
    exact hθne (inv_eq_one.mp h1)
  have hb0 : b = 0 := by
    by_contra hb_ne
    have h1 : ((x : SzK m) ^ 2 * suzukiTheta m (x : SzK m))⁻¹ = 1 := mul_right_cancel₀ hb_ne (by simpa using hb)
    have h2 : (x : SzK m) ^ 2 * suzukiTheta m (x : SzK m) = 1 := inv_eq_one.mp h1
    have h3 : suzukiTheta m ((x : SzK m) ^ 2 * suzukiTheta m (x : SzK m)) = 1 := by rw [h2, szTheta_one]
    rw [szTheta_mul, show suzukiTheta m ((x : SzK m) ^ 2) = (suzukiTheta m (x : SzK m)) ^ 2 by
      simp [sq, szTheta_mul], szTheta_theta] at h3
    have hsq : ((x : SzK m) * suzukiTheta m (x : SzK m)) ^ 2 = 1 := by linear_combination h3
    have hxθ : (x : SzK m) * suzukiTheta m (x : SzK m) = 1 := by
      have h0 : ((x : SzK m) * suzukiTheta m (x : SzK m) + 1) ^ 2 = 0 := by
        linear_combination hsq + ((x : SzK m) * suzukiTheta m (x : SzK m) + 1) * szK_two_eq_zero m
      linear_combination eq_zero_of_pow_eq_zero h0 - szK_two_eq_zero m
    have hxθ_ne : (x : SzK m) * suzukiTheta m (x : SzK m) ≠ 0 := by rw [hxθ]; exact one_ne_zero
    have hx1 : (x : SzK m) = 1 := mul_right_cancel₀ hxθ_ne (by
      calc (x : SzK m) * ((x : SzK m) * suzukiTheta m (x : SzK m)) = (x : SzK m) ^ 2 * suzukiTheta m (x : SzK m) := by ring
        _ = 1 := h2
        _ = 1 * ((x : SzK m) * suzukiTheta m (x : SzK m)) := by rw [hxθ, mul_one])
    exact hx (Units.ext hx1)
  exact ⟨ha0, hb0⟩

/-- In `SuzukiGroup m`, the centralizer of any `1 ≠ p ∈ szP m` lies inside `szP m`. -/
private lemma sz_centralizer_P_le (m : ℕ) (p : szP m) (hp : p ≠ 1) (g : SuzukiGroup m)
    (hcomm : g * p.1 = p.1 * g) : g ∈ szP m := by
  have hconj : g * p.1 * g⁻¹ = p.1 := by rw [hcomm]; group
  have hgB : g ∈ szB m := szP_TI m g p p hp hconj
  rcases hgB with ⟨a, b, x, hg⟩
  rcases p.2 with ⟨c, d, hp_eq⟩
  have hne : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h0; push Not at h0
    exact hp (Subtype.ext (Subtype.ext (by rw [hp_eq, h0.1, h0.2, szS_one]; rfl)))
  have h1 : szS m a b * szM m x * szS m c d = szS m c d * szS m a b * szM m x := by
    have h' : g.1 * p.1.1 = p.1.1 * g.1 := by
      have := congr_arg Subtype.val hcomm; simpa only [Subgroup.coe_mul] using this
    rw [hg, hp_eq] at h'; simpa [mul_assoc] using h'
  have hswap := szM_conj_S m x c d
  have hMcd : szM m x * szS m c d =
      szS m ((suzukiTheta m (x : SzK m))⁻¹ * c) (((x : SzK m) ^ 2 * suzukiTheta m (x : SzK m))⁻¹ * d) * szM m x := by
    calc szM m x * szS m c d = (szM m x * szS m c d * (szM m x)⁻¹) * szM m x := by group
      _ = _ := by rw [hswap]
  rw [mul_assoc, hMcd, ← mul_assoc, szS_mul, szS_mul] at h1
  have hS : szS m (a + (suzukiTheta m (x : SzK m))⁻¹ * c) _ = szS m (c + a) _ := mul_right_cancel h1
  obtain ⟨hc_eq, hd_eq⟩ := szS_inj m hS
  have hx1 : x = 1 := by
    by_contra hxne
    by_cases hc0 : c = 0
    · subst hc0
      simp only [mul_zero, zero_mul, add_zero, szTheta_zero] at hd_eq
      have hd_eq' : (((x : SzK m) ^ 2 * suzukiTheta m (x : SzK m))⁻¹ * d) = d := by linear_combination hd_eq
      have hd0 : d = 0 := (szB_frobenius_centralizer m x hxne 0 d (by
        have h1' : szM m x * szS m 0 d * (szM m x)⁻¹ = szS m 0 d := by
          rw [szM_conj_S, mul_zero, hd_eq']
        calc szM m x * szS m 0 d = (szM m x * szS m 0 d * (szM m x)⁻¹) * szM m x := by group
          _ = szS m 0 d * szM m x := by rw [h1'])).2
      exact hne.elim (fun h => h rfl) (fun h => h hd0)
    · have hc_eq' : (suzukiTheta m (x : SzK m))⁻¹ * c = c := by linear_combination hc_eq
      have hθ1 : suzukiTheta m (x : SzK m) = 1 :=
        inv_eq_one.mp (mul_right_cancel₀ hc0 (by simpa using hc_eq'))
      exact hxne (Units.ext (szTheta_injective m (hθ1.trans (szTheta_one m).symm)))
  subst hx1; exact ⟨a, b, by rw [hg, szM_one, mul_one]⟩

/-- In `SuzukiGroup m`, the centralizer of any `1 ≠ h ∈ szH m` equals `szH m`. -/
private lemma sz_centralizer_H_le (m : ℕ) (h : szH m) (hh : h ≠ 1) (g : SuzukiGroup m)
    (hcomm : g * h.1 = h.1 * g) : g ∈ szH m := by
  rcases h.2 with ⟨x, hx_eq⟩
  have hx : x ≠ 1 := fun h1 => hh (Subtype.ext (Subtype.ext (by rw [hx_eq, h1, szM_one]; rfl)))
  rcases sz_bruhat_mem m g with ⟨a, b, y, hg⟩ | ⟨b0, c, d, hg⟩
  · have hScomm : szM m x * szS m a b = szS m a b * szM m x := by
      have h1 : g.1 * h.1.1 = h.1.1 * g.1 := by
        have := congr_arg Subtype.val hcomm; simpa only [Subgroup.coe_mul] using this
      rw [hg, hx_eq] at h1
      have hxy : szM m y * szM m x = szM m x * szM m y := by rw [szM_mul, szM_mul, mul_comm y x]
      apply mul_right_cancel (b := szM m y)
      calc szM m x * szS m a b * szM m y = szM m x * (szS m a b * szM m y) := by group
        _ = (szS m a b * szM m y) * szM m x := h1.symm
        _ = szS m a b * (szM m y * szM m x) := by group
        _ = szS m a b * (szM m x * szM m y) := by rw [hxy]
        _ = szS m a b * szM m x * szM m y := by group
    obtain ⟨rfl, rfl⟩ := szB_frobenius_centralizer m x hx a b hScomm
    exact ⟨y, by rw [hg, szS_one, one_mul]⟩
  · exfalso
    rcases b0.2 with ⟨a, b, y, hb0⟩
    have h1 : g.1 * h.1.1 = h.1.1 * g.1 := by
      have := congr_arg Subtype.val hcomm; simpa only [Subgroup.coe_mul] using this
    rw [hg, hb0, hx_eq] at h1
    have hswapS : szS m c d * szM m x =
        szM m x * szS m ((suzukiTheta m ((x⁻¹ : (SzK m)ˣ) : SzK m))⁻¹ * c)
          (((((x⁻¹ : (SzK m)ˣ) : SzK m) ^ 2 * suzukiTheta m ((x⁻¹ : (SzK m)ˣ) : SzK m))⁻¹) * d) := by
      have hconj := szM_conj_S m x⁻¹ c d
      rw [szM_inv, inv_inv] at hconj
      calc szS m c d * szM m x = szM m x * (szM m x⁻¹ * szS m c d * szM m x) := by
            rw [← mul_assoc, ← mul_assoc, szM_mul, mul_inv_cancel, szM_one, one_mul]
        _ = _ := by rw [hconj]
    have hswapT : szT m * szM m x = szM m x⁻¹ * szT m := by
      calc szT m * szM m x = (szT m * szM m x * szT m) * szT m := by rw [mul_assoc, szT_sq, mul_one]
        _ = szM m x⁻¹ * szT m := by rw [szT_conj_M]
    have hswapL : szM m x * szS m a b =
        szS m ((suzukiTheta m (x : SzK m))⁻¹ * a) (((x : SzK m) ^ 2 * suzukiTheta m (x : SzK m))⁻¹ * b) * szM m x := by
      calc szM m x * szS m a b = (szM m x * szS m a b * (szM m x)⁻¹) * szM m x := by group
        _ = _ := by rw [szM_conj_S]
    let c' := (suzukiTheta m ((x⁻¹ : (SzK m)ˣ) : SzK m))⁻¹ * c
    let d' := ((((x⁻¹ : (SzK m)ˣ) : SzK m) ^ 2 * suzukiTheta m ((x⁻¹ : (SzK m)ˣ) : SzK m))⁻¹) * d
    let a' := (suzukiTheta m (x : SzK m))⁻¹ * a
    let b' := ((x : SzK m) ^ 2 * suzukiTheta m (x : SzK m))⁻¹ * b
    have hL : szS m a b * szM m y * szT m * szS m c d * szM m x =
        szS m a b * szM m (y * x⁻¹) * szT m * szS m c' d' := by
      calc szS m a b * szM m y * szT m * szS m c d * szM m x
          = szS m a b * szM m y * szT m * (szS m c d * szM m x) := by rw [mul_assoc]
        _ = szS m a b * szM m y * (szT m * szM m x) * szS m c' d' := by rw [hswapS]; simp only [mul_assoc, c', d']
        _ = szS m a b * (szM m y * szM m x⁻¹) * szT m * szS m c' d' := by rw [hswapT]; simp only [mul_assoc]
        _ = _ := by rw [szM_mul]
    have hR : szM m x * (szS m a b * szM m y * szT m * szS m c d) =
        szS m a' b' * szM m (x * y) * szT m * szS m c d := by
      calc szM m x * (szS m a b * szM m y * szT m * szS m c d)
          = (szM m x * szS m a b) * szM m y * szT m * szS m c d := by simp only [mul_assoc]
        _ = szS m a' b' * (szM m x * szM m y) * szT m * szS m c d := by rw [hswapL]; simp only [mul_assoc, a', b']
        _ = _ := by rw [szM_mul]
    rw [hL, hR] at h1
    obtain ⟨_, _, hyx, _, _⟩ := szBTP_inj m h1
    have hx2 : x ^ 2 = 1 := by
      have h2 : x * y = y * x⁻¹ := hyx.symm
      rw [mul_comm x y] at h2
      have h3 : x = x⁻¹ := mul_left_cancel h2
      rw [sq]
      calc x * x = x * x⁻¹ := by rw [← h3]
        _ = 1 := mul_inv_cancel x
    have hxval2 : ((x : SzK m) + 1) ^ 2 = 0 := by
      have : (x : SzK m) ^ 2 = 1 := congr_arg Units.val hx2
      linear_combination this + ((x : SzK m) + 1) * szK_two_eq_zero m
    exact hx (Units.ext (by
      have h0 : (x : SzK m) + 1 = 0 := eq_zero_of_pow_eq_zero hxval2
      change (x : SzK m) = 1
      linear_combination h0 - szK_two_eq_zero m))

end SuzukiMatrixAlgebra

section SuzukiConditionF

/-- For prime `r ∣ q^2 + 1` (`q = 2^{2m+1}`), every `y ∈ GL_4(𝔽_q)` of order `r` has
cyclic centralizer `C_{GL_4(𝔽_q)}(y)`. (Elementary Schur/finite-field proof: `r ∤ |GL_d(𝔽_q)|`
for `d ∈ {1, 2, 3}`, so `𝔽_q^4` is irreducible under `y`, and `E = C_{M_4(𝔽_q)}(y) = 𝔽_q[y]`
is a finite field of order `q^4`!) -/
private lemma gl4_centralizer_cyclic_of_dvd_qsq_add_one (m r : ℕ) (hr : r.Prime)
    (hr_dvd : r ∣ (2 ^ (2 * m + 1)) ^ 2 + 1)
    (y : Matrix.GeneralLinearGroup (Fin 4) (SzK m)) (hy_ord : orderOf y = r) :
    IsCyclic (Subgroup.centralizer ({y} : Set (Matrix.GeneralLinearGroup (Fin 4) (SzK m)))) := by
  set q := 2 ^ (2 * m + 1)
  have hq_pos : 0 < q := pow_pos (by decide) _
  have hr_odd : r ≠ 2 := by
    intro h2; subst h2
    have hq_even : 2 ∣ q := dvd_pow_self 2 (by omega)
    have hq2_even : 2 ∣ q ^ 2 := dvd_pow hq_even (by decide)
    rcases hq2_even with ⟨t, ht⟩; rw [ht] at hr_dvd; omega
  have hr_ndvd_qpow : ∀ k : ℕ, ¬ r ∣ q ^ k := fun k h => by
    have h1 := hr.dvd_of_dvd_pow h
    have h2 := hr.dvd_of_dvd_pow h1
    exact hr_odd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
  have hr_ndvd_sub : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ r ∣ q ^ k - 1 := by
    intro k hk1 hk3 hd
    have hge1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq_pos
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [pow_one] at hd
      have h2 : r ∣ q ^ 2 - 1 := by
        have : q ^ 2 - 1 = (q - 1) * (q + 1) := by
          zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
        rw [this]; exact dvd_mul_of_dvd_left hd _
      have hsum : (q ^ 2 - 1) + 2 = q ^ 2 + 1 := by
        have : 1 ≤ q ^ 2 := by nlinarith
        omega
      have hr2 : r ∣ 2 := (Nat.dvd_add_right h2).mp (hsum.symm ▸ hr_dvd)
      exact hr_odd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2)
    · have hsum : (q ^ 2 - 1) + 2 = q ^ 2 + 1 := by
        have : 1 ≤ q ^ 2 := by nlinarith
        omega
      have hr2 : r ∣ 2 := (Nat.dvd_add_right hd).mp (hsum.symm ▸ hr_dvd)
      exact hr_odd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2)
    · -- r ∣ q^3 - 1 and r ∣ q^2 + 1 ⇒ r ∣ q * (q^2 + 1) - (q^3 - 1) = q + 1 ⇒ r ∣ q^2 - 1 ⇒ r ∣ 2!
      have hq_add : r ∣ q + 1 := by
        have heq : (q ^ 3 - 1) + (q + 1) = q * (q ^ 2 + 1) := by
          have : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q hq_pos
          zify [this]; ring
        exact (Nat.dvd_add_right hd).mp (heq.symm ▸ dvd_mul_of_dvd_right hr_dvd q)
      have h2 : r ∣ q ^ 2 - 1 := by
        have : q ^ 2 - 1 = (q - 1) * (q + 1) := by
          zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
        rw [this]; exact dvd_mul_of_dvd_right hq_add _
      have hsum : (q ^ 2 - 1) + 2 = q ^ 2 + 1 := by
        have : 1 ≤ q ^ 2 := by nlinarith
        omega
      have hr2 : r ∣ 2 := (Nat.dvd_add_right h2).mp (hsum.symm ▸ hr_dvd)
      exact hr_odd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2)
  have hr_ndvd_GL : ∀ d : ℕ, 1 ≤ d → d ≤ 3 → ¬ r ∣ Nat.card (Matrix.GeneralLinearGroup (Fin d) (SzK m)) := by
    intro d hd1 hd3 hdvd
    let _ : Fintype (SzK m) := Fintype.ofFinite _
    rw [Matrix.card_GL_field, ← Nat.card_eq_fintype_card, szK_card m] at hdvd
    -- Extract a prime factor from the product ∏ i : Fin d, (q^d - q^i)!
    have hex : ∃ i ∈ (Finset.univ : Finset (Fin d)), r ∣ q ^ d - q ^ (i : ℕ) := by
      by_contra hall; push Not at hall
      have hprod : ∀ s : Finset (Fin d), (∀ i ∈ s, ¬ r ∣ q ^ d - q ^ (i : ℕ)) →
          ¬ r ∣ ∏ i ∈ s, (q ^ d - q ^ (i : ℕ)) := fun s => by
        induction s using Finset.induction_on with
        | empty => intro _ hdiv; simp at hdiv; exact hr.ne_one hdiv
        | @insert a s ha ih =>
          intro hnot hdiv
          rw [Finset.prod_insert ha] at hdiv
          rcases hr.dvd_mul.mp hdiv with h1 | h2
          · exact hnot a (Finset.mem_insert_self a s) h1
          · exact ih (fun i hi => hnot i (Finset.mem_insert_of_mem hi)) h2
      exact hprod Finset.univ hall hdvd
    rcases hex with ⟨i, _, hi⟩
    have hfact : q ^ d - q ^ (i : ℕ) = q ^ (i : ℕ) * (q ^ (d - (i : ℕ)) - 1) := by
      have hle : (i : ℕ) ≤ d := le_of_lt i.isLt
      have h1 : q ^ (i : ℕ) * q ^ (d - (i : ℕ)) = q ^ d := by rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [Nat.mul_sub_left_distrib, h1, mul_one]
    rw [hfact] at hi
    rcases hr.dvd_mul.mp hi with h1 | h2
    · exact hr_ndvd_qpow (i : ℕ) h1
    · exact hr_ndvd_sub (d - (i : ℕ)) (by omega) (by omega) h2
  -- Key claim: any y-invariant subspace W of Fin 4 → SzK m with 1 ≤ finrank W ≤ 3 is fixed pointwise by y!
  have hfix_sub : ∀ (W : Submodule (SzK m) (Fin 4 → SzK m)),
      (∀ w ∈ W, y.1.mulVec w ∈ W) →
      1 ≤ Module.finrank (SzK m) W → Module.finrank (SzK m) W ≤ 3 →
      ∀ w ∈ W, y.1.mulVec w = w := by
    intro W hW_inv hW1 hW3
    set d := Module.finrank (SzK m) W
    have hyinv_inv : ∀ w ∈ W, (y⁻¹).1.mulVec w ∈ W := by
      intro w hw
      have hpow : ∀ k : ℕ, (y ^ k).1.mulVec w ∈ W := fun k => by
        induction k with
        | zero => simpa using hw
        | succ k ih =>
          rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec]; exact hW_inv _ ih
      have hinv : y⁻¹ = y ^ (r - 1) :=
        (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hr.pos, ← hy_ord, pow_orderOf_eq_one])).symm
      rw [hinv]; exact hpow (r - 1)
    let fW : W ≃ₗ[SzK m] W :=
      { toFun := fun w => ⟨y.1.mulVec w.1, hW_inv w.1 w.2⟩
        invFun := fun w => ⟨(y⁻¹).1.mulVec w.1, hyinv_inv w.1 w.2⟩
        map_add' := fun u v => Subtype.ext (by
          change y.1.mulVec (u.1 + v.1) = y.1.mulVec u.1 + y.1.mulVec v.1; exact Matrix.mulVec_add _ _ _)
        map_smul' := fun c u => Subtype.ext (by
          change y.1.mulVec (c • u.1) = c • y.1.mulVec u.1; exact Matrix.mulVec_smul y.1 c u.1)
        left_inv := fun u => Subtype.ext (by
          change (y⁻¹).1.mulVec (y.1.mulVec u.1) = u.1
          rw [Matrix.mulVec_mulVec]; have : (y⁻¹).1 * y.1 = 1 := congr_arg Units.val (inv_mul_cancel y)
          rw [this, Matrix.one_mulVec])
        right_inv := fun u => Subtype.ext (by
          change y.1.mulVec ((y⁻¹).1.mulVec u.1) = u.1
          rw [Matrix.mulVec_mulVec]; have : y.1 * (y⁻¹).1 = 1 := congr_arg Units.val (mul_inv_cancel y)
          rw [this, Matrix.one_mulVec]) }
    let b := Module.finBasis (SzK m) W
    let Mf : Matrix (Fin d) (Fin d) (SzK m) := LinearMap.toMatrix b b fW.toLinearMap
    let Mfinv : Matrix (Fin d) (Fin d) (SzK m) := LinearMap.toMatrix b b fW.symm.toLinearMap
    let gW : Matrix.GeneralLinearGroup (Fin d) (SzK m) :=
      ⟨Mf, Mfinv,
        by rw [← LinearMap.toMatrix_comp, show fW.toLinearMap.comp fW.symm.toLinearMap = LinearMap.id from
            LinearMap.ext fun u => fW.apply_symm_apply u, LinearMap.toMatrix_id],
        by rw [← LinearMap.toMatrix_comp, show fW.symm.toLinearMap.comp fW.toLinearMap = LinearMap.id from
            LinearMap.ext fun u => fW.symm_apply_apply u, LinearMap.toMatrix_id]⟩
    have hgW_pow : gW ^ r = 1 := by
      have hfW_pow : ∀ k : ℕ, (gW ^ k).1 = LinearMap.toMatrix b b ((fW ^ k).toLinearMap) := fun k => by
        induction k with
        | zero => simp [LinearMap.toMatrix_id]
        | succ k ih =>
          rw [pow_succ, pow_succ, Units.val_mul, ih, ← LinearMap.toMatrix_comp]; rfl
      apply Units.ext; rw [hfW_pow r]
      have h1 : (fW ^ r).toLinearMap = LinearMap.id := LinearMap.ext fun u => by
        have hfpow : ∀ k : ℕ, ((fW ^ k) u).1 = (y ^ k).1.mulVec u.1 := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', LinearEquiv.mul_apply, pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec]
            change y.1.mulVec ((fW ^ k) u).1 = _; rw [ih]
        apply Subtype.ext; change ((fW ^ r) u).1 = u.1; rw [hfpow r, ← hy_ord, pow_orderOf_eq_one]; simp
      rw [h1, LinearMap.toMatrix_id]; rfl
    have hgW_ord_dvd_r : orderOf gW ∣ r := orderOf_dvd_of_pow_eq_one hgW_pow
    let _ : Fintype (Matrix.GeneralLinearGroup (Fin d) (SzK m)) := Fintype.ofFinite _
    have hgW_ord_dvd_card : orderOf gW ∣ Nat.card (Matrix.GeneralLinearGroup (Fin d) (SzK m)) := by
      rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    have hgW_1 : gW = 1 := by
      rcases (Nat.dvd_prime hr).mp hgW_ord_dvd_r with h1 | hr_eq
      · exact orderOf_eq_one_iff.mp h1
      · exfalso; exact hr_ndvd_GL d hW1 hW3 (hr_eq ▸ hgW_ord_dvd_card)
    intro w hw
    have hf_id : fW.toLinearMap = LinearMap.id := by
      have hmat : LinearMap.toMatrix b b fW.toLinearMap = LinearMap.toMatrix b b LinearMap.id := by
        rw [LinearMap.toMatrix_id]; exact congr_arg Units.val hgW_1
      exact (LinearMap.toMatrix b b).injective hmat
    exact congr_arg Subtype.val (LinearMap.congr_fun hf_id ⟨w, hw⟩)
  -- Hence Fin 4 → SzK m has NO proper nonzero y-invariant subspace!
  have hirred : ∀ (W : Submodule (SzK m) (Fin 4 → SzK m)),
      (∀ w ∈ W, y.1.mulVec w ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW_inv
    by_contra hneither; push Not at hneither
    have hW_pos : 1 ≤ Module.finrank (SzK m) W := by
      have hne0 : Module.finrank (SzK m) W ≠ 0 := fun h0 =>
        hneither.1 (Submodule.finrank_eq_zero.mp h0)
      omega
    have hW_lt4 : Module.finrank (SzK m) W < 4 := by
      have hle : Module.finrank (SzK m) W ≤ Module.finrank (SzK m) (Fin 4 → SzK m) := Submodule.finrank_le W
      rw [Module.finrank_fin_fun] at hle
      by_contra hge
      have heq : Module.finrank (SzK m) W = Module.finrank (SzK m) (Fin 4 → SzK m) := by
        rw [Module.finrank_fin_fun]; omega
      exact hneither.2 (Submodule.eq_top_of_finrank_eq heq)
    -- Therefore W ≤ W_fix := ker(y - 1), and W_comp := ker(∑_{k < r} y^k) is a y-invariant complement!
    let Wfix : Submodule (SzK m) (Fin 4 → SzK m) := LinearMap.ker (Matrix.mulVecLin (y.1 - 1))
    let Ssum : Matrix (Fin 4) (Fin 4) (SzK m) := ∑ k : Fin r, (y ^ (k : ℕ)).1
    let Wcomp : Submodule (SzK m) (Fin 4 → SzK m) := LinearMap.ker (Matrix.mulVecLin Ssum)
    have hW_le_fix : W ≤ Wfix := fun w hw => by
      change (y.1 - 1).mulVec w = 0
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix_sub W hW_inv hW_pos (by omega) w hw, sub_self]
    have hWfix_ne_bot : Wfix ≠ ⊥ := fun hb => hneither.1 (le_bot_iff.mp (hW_le_fix.trans (le_of_eq hb)))
    have hWfix_ne_top : Wfix ≠ ⊤ := fun ht => by
      have hy1 : y = 1 := Units.ext (by
        ext i j
        have hmem : Pi.single j (1 : SzK m) ∈ Wfix := ht.symm ▸ trivial
        change (y.1 - 1).mulVec (Pi.single j 1) = 0 at hmem
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmem
        simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using congr_fun hmem i)
      rw [hy1, orderOf_one] at hy_ord; exact hr.ne_one hy_ord.symm
    have hSsum_y : y.1 * Ssum = Ssum := by
      simp only [Ssum, Matrix.mul_sum]
      have hshift_inj : Function.Injective (fun k : Fin r => (⟨(k.val + 1) % r, Nat.mod_lt _ hr.pos⟩ : Fin r)) := by
        intro a b hab
        have hval : (a.val + 1) % r = (b.val + 1) % r := congr_arg Fin.val hab
        apply Fin.ext
        by_cases ha : a.val + 1 < r <;> by_cases hb : b.val + 1 < r
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
        · rw [Nat.mod_eq_of_lt ha, show b.val + 1 = r by omega, Nat.mod_self] at hval; omega
        · rw [show a.val + 1 = r by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at hval; omega
        · omega
      let σ : Fin r ≃ Fin r :=
        Equiv.ofBijective (fun k => ⟨(k.val + 1) % r, Nat.mod_lt _ hr.pos⟩)
          ⟨hshift_inj, Finite.injective_iff_surjective.mp hshift_inj⟩
      refine Fintype.sum_equiv σ _ _ (fun k => ?_)
      change y.1 * (y ^ k.val).1 = (y ^ ((k.val + 1) % r)).1
      rw [← Units.val_mul, ← pow_succ']
      by_cases hk : k.val + 1 < r
      · rw [Nat.mod_eq_of_lt hk]
      · rw [show k.val + 1 = r by omega, Nat.mod_self, pow_zero, ← hy_ord, pow_orderOf_eq_one]
    have hSsum_y_right : Ssum * y.1 = Ssum := by
      simp only [Ssum, Matrix.sum_mul]
      have hcomm : ∀ k : Fin r, (y ^ (k : ℕ)).1 * y.1 = y.1 * (y ^ (k : ℕ)).1 := fun k => by
        rw [← Units.val_mul, ← Units.val_mul, pow_mul_comm']
      simp_rw [hcomm, ← Matrix.mul_sum]; exact hSsum_y
    have hr_cast_one : (r : SzK m) = 1 := by
      rcases hr.odd_of_ne_two hr_odd with ⟨t, ht⟩
      rw [ht]; push_cast; linear_combination t * szK_two_eq_zero m
    have hdecomp : ∀ v : Fin 4 → SzK m, Ssum.mulVec v ∈ Wfix ∧ (v - Ssum.mulVec v) ∈ Wcomp := by
      intro v
      constructor
      · change (y.1 - 1).mulVec (Ssum.mulVec v) = 0
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, hSsum_y, sub_self]
      · change Ssum.mulVec (v - Ssum.mulVec v) = 0
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
        have hSsq : Ssum * Ssum = Ssum := by
          have h1 : ∀ k : Fin r, Ssum * (y ^ (k : ℕ)).1 = Ssum := fun k => by
            induction k.val with
            | zero => simp
            | succ j ih =>
              rw [pow_succ, Units.val_mul, ← Matrix.mul_assoc]
              have : Ssum * (y ^ j).1 = Ssum := by
                -- Simple induction on j : ℕ
                clear ih
                induction j with
                | zero => simp
                | succ j' ih' => rw [pow_succ, Units.val_mul, ← Matrix.mul_assoc, ih', hSsum_y_right]
              rw [this, hSsum_y_right]
          conv_lhs => rhs; unfold Ssum
          rw [Matrix.mul_sum]
          simp_rw [h1]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul (SzK m), hr_cast_one, one_smul]
        rw [hSsq, sub_self]
    have hWcomp_inv : ∀ w ∈ Wcomp, y.1.mulVec w ∈ Wcomp := fun w hw => by
      change Ssum.mulVec (y.1.mulVec w) = 0
      rw [Matrix.mulVec_mulVec, hSsum_y_right]; exact hw
    have hdisj : Wfix ⊓ Wcomp = ⊥ := by
      rw [eq_bot_iff]; intro v ⟨hv1, hv2⟩
      have hvy : y.1.mulVec v = v := by
        change (y.1 - 1).mulVec v = 0 at hv1
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv1; exact hv1
      have hpow : ∀ k : ℕ, (y ^ k).1.mulVec v = v := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, ih, hvy]
      have hSv : Ssum.mulVec v = v := by
        change (∑ k : Fin r, (y ^ (k : ℕ)).1).mulVec v = v
        rw [Matrix.sum_mulVec]
        simp_rw [hpow]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul (SzK m), hr_cast_one, one_smul]
      change Ssum.mulVec v = 0 at hv2
      rw [hSv] at hv2; exact hv2
    have hsup : Wfix ⊔ Wcomp = ⊤ := by
      rw [eq_top_iff]; intro v _
      have h1 := hdecomp v
      have : v = Ssum.mulVec v + (v - Ssum.mulVec v) := by abel
      rw [this]; exact Submodule.add_mem_sup h1.1 h1.2
    have hWcomp_ne_bot : Wcomp ≠ ⊥ := fun hb => hWfix_ne_top (by rw [hb, sup_bot_eq] at hsup; exact hsup)
    have hWcomp_ne_top : Wcomp ≠ ⊤ := fun ht => hWfix_ne_bot (by rw [ht, inf_top_eq] at hdisj; exact hdisj)
    have hWcomp_pos : 1 ≤ Module.finrank (SzK m) Wcomp := by
      have hne0 : Module.finrank (SzK m) Wcomp ≠ 0 := fun h0 => hWcomp_ne_bot (Submodule.finrank_eq_zero.mp h0)
      omega
    have hWcomp_le3 : Module.finrank (SzK m) Wcomp ≤ 3 := by
      have hle : Module.finrank (SzK m) Wcomp ≤ Module.finrank (SzK m) (Fin 4 → SzK m) := Submodule.finrank_le Wcomp
      rw [Module.finrank_fin_fun] at hle
      by_contra hge
      have heq : Module.finrank (SzK m) Wcomp = Module.finrank (SzK m) (Fin 4 → SzK m) := by
        rw [Module.finrank_fin_fun]; omega
      exact hWcomp_ne_top (Submodule.eq_top_of_finrank_eq heq)
    -- So y fixes BOTH Wfix and Wcomp pointwise, hence y = 1!
    have hfix_comp := hfix_sub Wcomp hWcomp_inv hWcomp_pos hWcomp_le3
    apply hWfix_ne_top; rw [eq_top_iff]; intro v _
    have h1 := hdecomp v
    have hvy : y.1.mulVec v = v := by
      have hsum : v = Ssum.mulVec v + (v - Ssum.mulVec v) := by abel
      conv_lhs => rw [hsum]
      rw [Matrix.mulVec_add, hfix_comp _ h1.2]
      have hf1 : y.1.mulVec (Ssum.mulVec v) = Ssum.mulVec v := by
        have := h1.1; change (y.1 - 1).mulVec (Ssum.mulVec v) = 0 at this
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this; exact this
      rw [hf1, ← hsum]
    change (y.1 - 1).mulVec v = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hvy, sub_self]
  -- Now let E := {M : Matrix (Fin 4) (Fin 4) (SzK m) | M * y.1 = y.1 * M} and Ssub := Algebra.adjoin K {y.1}!
  -- Every nonzero M ∈ E has ker(mulVecLin M) = ⊥, so evaluation at v₀ = e₀ is injective on E (dim E ≤ 4),
  -- while Ssub *ᵥ e₀ is a nonzero y-invariant subspace, so Ssub *ᵥ e₀ = ⊤ ⇒ dim Ssub ≥ 4 ⇒ Ssub = E!
  let Ssub : Subalgebra (SzK m) (Matrix (Fin 4) (Fin 4) (SzK m)) := Algebra.adjoin (SzK m) {y.1}
  let v0 : Fin 4 → SzK m := Pi.single 0 1
  have hv0_ne : v0 ≠ 0 := fun h => (one_ne_zero : (1 : SzK m) ≠ 0) (by simpa [v0] using congr_fun h 0)
  have hE_inj : ∀ M : Matrix (Fin 4) (Fin 4) (SzK m), M * y.1 = y.1 * M → M.mulVec v0 = 0 → M = 0 := by
    intro M hMy hMv0
    have hker_inv : ∀ w ∈ LinearMap.ker (Matrix.mulVecLin M), y.1.mulVec w ∈ LinearMap.ker (Matrix.mulVecLin M) := by
      intro w hw; change M.mulVec (y.1.mulVec w) = 0
      rw [Matrix.mulVec_mulVec, hMy, ← Matrix.mulVec_mulVec]; change M.mulVec w = 0 at hw; rw [hw, Matrix.mulVec_zero]
    rcases hirred (LinearMap.ker (Matrix.mulVecLin M)) hker_inv with hb | ht
    · exfalso; exact hv0_ne ((Submodule.mem_bot (SzK m)).mp (hb ▸ hMv0))
    · apply Matrix.ext_col; intro j
      have hmem : Pi.single j (1 : SzK m) ∈ LinearMap.ker (Matrix.mulVecLin M) := ht.symm ▸ trivial
      change M.mulVec (Pi.single j 1) = 0 at hmem
      ext i; have := congr_fun hmem i; simpa [Matrix.mulVec_single] using this
  have hSsub_comm : ∀ A ∈ Ssub, A * y.1 = y.1 * A := by
    intro A hA
    induction hA using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff] at hx; rw [hx]
    | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
    | add x z _ _ ihx ihz => rw [add_mul, mul_add, ihx, ihz]
    | mul x z _ _ ihx ihz => rw [mul_assoc, ihz, ← mul_assoc, ihx, mul_assoc]
  have hSsub_comm_all : ∀ A ∈ Ssub, ∀ B ∈ Ssub, A * B = B * A := by
    intro A hA
    induction hA using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx; subst hx
      intro B hB; exact (hSsub_comm B hB).symm
    | algebraMap c => intro B _; simp [Algebra.algebraMap_eq_smul_one]
    | add x z _ _ ihx ihz => intro B hB; rw [add_mul, mul_add, ihx B hB, ihz B hB]
    | mul x z _ _ ihx ihz => intro B hB; rw [mul_assoc, ihz B hB, ← mul_assoc, ihx B hB, mul_assoc]
  -- Ssub *ᵥ v0 is a nonzero y-invariant subspace, so Ssub *ᵥ v0 = ⊤!
  have hSsub_surj : ∀ w : Fin 4 → SzK m, ∃ A ∈ Ssub, A.mulVec v0 = w := by
    let W : Submodule (SzK m) (Fin 4 → SzK m) :=
      { carrier := {w | ∃ A ∈ Ssub, A.mulVec v0 = w}
        add_mem' := by rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩; exact ⟨A + B, Ssub.add_mem hA hB, Matrix.add_mulVec A B v0⟩
        zero_mem' := ⟨0, Ssub.zero_mem, Matrix.zero_mulVec v0⟩
        smul_mem' := by rintro c _ ⟨A, hA, rfl⟩; exact ⟨c • A, Ssub.smul_mem hA c, Matrix.smul_mulVec c A v0⟩ }
    have hW_inv : ∀ w ∈ W, y.1.mulVec w ∈ W := by
      rintro _ ⟨A, hA, rfl⟩
      exact ⟨y.1 * A, Ssub.mul_mem (Algebra.subset_adjoin rfl) hA, (Matrix.mulVec_mulVec v0 y.1 A).symm⟩
    have hW_ne_bot : W ≠ ⊥ := fun hb => hv0_ne ((Submodule.mem_bot (SzK m)).mp (hb ▸ ⟨1, Ssub.one_mem, Matrix.one_mulVec v0⟩))
    have hW_top : W = ⊤ := (hirred W hW_inv).resolve_left hW_ne_bot
    intro w; change w ∈ W; rw [hW_top]; trivial
  -- Therefore EVERY M commuting with y.1 lies in Ssub!
  have hE_le_Ssub : ∀ M : Matrix (Fin 4) (Fin 4) (SzK m), M * y.1 = y.1 * M → M ∈ Ssub := by
    intro M hMy
    obtain ⟨A, hA, hAv0⟩ := hSsub_surj (M.mulVec v0)
    have hdiff_comm : (M - A) * y.1 = y.1 * (M - A) := by
      rw [sub_mul, mul_sub, hMy, hSsub_comm A hA]
    have hdiff_v0 : (M - A).mulVec v0 = 0 := by rw [Matrix.sub_mulVec, hAv0, sub_self]
    have hMA : M = A := sub_eq_zero.mp (hE_inj (M - A) hdiff_comm hdiff_v0)
    rwa [hMA]
  -- And Ssub is a finite FIELD (commutative division ring)!
  letI : CommRing Ssub :=
    { (inferInstance : Ring Ssub) with
      mul_comm := fun A B => Subtype.ext (hSsub_comm_all A.1 A.2 B.1 B.2) }
  have hSsub_domain : ∀ A B : Ssub, A * B = 0 → A = 0 ∨ B = 0 := by
    intro A B hAB
    by_cases hA : A = 0
    · exact Or.inl hA
    · right
      have hAB0 : A.1.mulVec (B.1.mulVec v0) = 0 := by
        rw [Matrix.mulVec_mulVec]; have := congr_arg Subtype.val hAB; change A.1 * B.1 = 0 at this; rw [this, Matrix.zero_mulVec]
      have hker_inv : ∀ w ∈ LinearMap.ker (Matrix.mulVecLin A.1), y.1.mulVec w ∈ LinearMap.ker (Matrix.mulVecLin A.1) := by
        intro w hw; change A.1.mulVec (y.1.mulVec w) = 0
        rw [Matrix.mulVec_mulVec, hSsub_comm A.1 A.2, ← Matrix.mulVec_mulVec]; change A.1.mulVec w = 0 at hw; rw [hw, Matrix.mulVec_zero]
      have hA_ker_bot : LinearMap.ker (Matrix.mulVecLin A.1) = ⊥ := (hirred _ hker_inv).resolve_right (fun ht => hA (Subtype.ext (by
        apply Matrix.ext_col; intro j
        have hmem : Pi.single j (1 : SzK m) ∈ LinearMap.ker (Matrix.mulVecLin A.1) := ht.symm ▸ trivial
        change A.1.mulVec (Pi.single j 1) = 0 at hmem
        ext i; have := congr_fun hmem i; simpa [Matrix.mulVec_single] using this)))
      have hBv0 : B.1.mulVec v0 = 0 := (Submodule.mem_bot (SzK m)).mp (hA_ker_bot ▸ hAB0)
      exact Subtype.ext (hE_inj B.1 (hSsub_comm B.1 B.2) hBv0)
  haveI : Nontrivial Ssub := ⟨⟨1, 0, fun h => one_ne_zero (congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0)⟩⟩
  haveI : NoZeroDivisors Ssub := ⟨fun {a b} hab => hSsub_domain a b hab⟩
  haveI : IsDomain Ssub := NoZeroDivisors.to_isDomain Ssub
  letI : Field Ssub := Finite.isField_of_domain Ssub |>.toField
  -- Embed centralizer {y} injectively into Ssubˣ (which is cyclic)!
  let emb : Subgroup.centralizer ({y} : Set (Matrix.GeneralLinearGroup (Fin 4) (SzK m))) →* Ssubˣ :=
    { toFun := fun g =>
        have hg_comm : g.1.1 * y.1 = y.1 * g.1.1 :=
          (congr_arg Units.val (Subgroup.mem_centralizer_iff.mp g.2 y rfl)).symm
        have hginv_comm : (g.1⁻¹).1 * y.1 = y.1 * (g.1⁻¹).1 :=
          (congr_arg Units.val (Subgroup.mem_centralizer_iff.mp ((Subgroup.centralizer _).inv_mem g.2) y rfl)).symm
        ⟨⟨g.1.1, hE_le_Ssub g.1.1 hg_comm⟩, ⟨(g.1⁻¹).1, hE_le_Ssub (g.1⁻¹).1 hginv_comm⟩,
          Subtype.ext (congr_arg Units.val (mul_inv_cancel g.1)),
          Subtype.ext (congr_arg Units.val (inv_mul_cancel g.1))⟩
      map_one' := Units.ext (Subtype.ext rfl)
      map_mul' := fun a b => Units.ext (Subtype.ext rfl) }
  have hemb_inj : Function.Injective emb := fun a b h =>
    Subtype.ext (Units.ext (congr_arg (fun z : Ssubˣ => z.1.1) h))
  exact isCyclic_of_injective_hom_sz inferInstance emb hemb_inj

/-- **Proposition 4.2 (Suzuki case)**: `SuzukiGroup m` (`m ≥ 1`) satisfies Condition `(F)`. -/
theorem hasConditionF_Suzuki (m : ℕ) (_hm : 1 ≤ m) :
    HasConditionF (SuzukiGroup m) := by
  rw [hasConditionF_tfae_proved.1]
  intro p hp hdvd x hx_ne1 hx_cop Q
  haveI : Fact p.Prime := ⟨hp⟩
  -- Pick any prime r dividing orderOf x!
  have hord_ne1 : orderOf x ≠ 1 := fun h => hx_ne1 (orderOf_eq_one_iff.mp h)
  obtain ⟨r, hr, hr_dvd_x⟩ := Nat.exists_prime_and_dvd hord_ne1
  have hr_ne_p : r ≠ p := fun hEq => by
    subst hEq
    have h1 := Nat.dvd_gcd hr_dvd_x (dvd_refl r)
    rw [hx_cop] at h1; exact hr.ne_one (Nat.dvd_one.mp h1)
  let y : SuzukiGroup m := x ^ (orderOf x / r)
  have hy_ord : orderOf y = r := by
    rw [orderOf_pow, show Nat.gcd (orderOf x) (orderOf x / r) = orderOf x / r from
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hr_dvd_x)]
    exact Nat.div_div_self hr_dvd_x (orderOf_pos x).ne'
  have hy_ne1 : y ≠ 1 := fun h => hr.ne_one (by rw [h, orderOf_one] at hy_ord; exact hy_ord.symm)
  -- Centralizer of x is contained in centralizer of y!
  have hCx_le_Cy : Subgroup.centralizer ({x} : Set (SuzukiGroup m)) ≤
      Subgroup.centralizer ({y} : Set (SuzukiGroup m)) := fun g hg => by
    rw [Subgroup.mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
    have hgx : x * g = g * x := Subgroup.mem_centralizer_iff.mp hg x rfl
    exact Commute.pow_left hgx _
  -- Classify r dividing |SuzukiGroup m| = q^2 * (q - 1) * (q^2 + 1)!
  set q := 2 ^ (2 * m + 1)
  have hr_dvd_S : r ∣ q ^ 2 * (q - 1) * (q ^ 2 + 1) := by
    rw [← suzukiGroup_card m]
    let _ : Fintype (SuzukiGroup m) := Fintype.ofFinite _
    rw [← hy_ord, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
  rcases hr.dvd_mul.mp hr_dvd_S with h12 | h3
  · rcases hr.dvd_mul.mp h12 with h1 | h2
    · -- r ∣ q^2 ⇒ r = 2! So y has order 2, hence is conjugate into szP m, so C_S(y) is a 2-group!
      have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow h1))
      subst hr2
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hP_p2 : IsPGroup 2 (szP m) := IsPGroup.of_card (by rw [szP_card m, ← pow_mul])
      have hP_card_ppart : Nat.card (szP m) = pPart 2 (Nat.card (SuzukiGroup m)) := by
        rw [szP_card m, suzukiGroup_card m]; unfold pPart
        have hodd1 : Odd (q - 1) := by
          have : 2 ∣ q := dvd_pow_self 2 (by omega)
          have hq1 : 1 ≤ q := Nat.one_le_pow _ _ (by decide)
          rw [Nat.odd_iff]; omega
        have hodd2 : Odd (q ^ 2 + 1) := by
          have : 2 ∣ q ^ 2 := dvd_pow (dvd_pow_self 2 (by omega)) (by decide)
          rw [Nat.odd_iff]; omega
        have hnd1 : ¬ 2 ∣ q - 1 := fun ⟨t, ht⟩ => by rw [Nat.odd_iff] at hodd1; omega
        have hnd2 : ¬ 2 ∣ q ^ 2 + 1 := fun ⟨t, ht⟩ => by rw [Nat.odd_iff] at hodd2; omega
        have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ (by decide))
        have hqm1_ne : q - 1 ≠ 0 := by have : 2 ≤ q := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)); omega
        have hqp1_ne : q ^ 2 + 1 ≠ 0 := by omega
        rw [Nat.factorization_mul (mul_ne_zero hq2_ne hqm1_ne) hqp1_ne,
          Nat.factorization_mul hq2_ne hqm1_ne, Finsupp.add_apply, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnd1, Nat.factorization_eq_zero_of_not_dvd hnd2,
          add_zero, add_zero]
        dsimp only [q]; rw [← pow_mul, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      let P0 : Sylow 2 (SuzukiGroup m) := szSylowOfCardEqPPart (szP m) hP_p2 hP_card_ppart
      have hy_2 : IsPGroup 2 (Subgroup.zpowers y) := by
        rw [IsPGroup.iff_card]; exact ⟨1, by rw [Nat.card_zpowers, hy_ord, pow_one]⟩
      obtain ⟨P1, hP1⟩ := hy_2.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (SuzukiGroup m) P1 P0
      have hgy_mem : g * y * g⁻¹ ∈ szP m := by
        change g * y * g⁻¹ ∈ (P0 : Subgroup (SuzukiGroup m))
        rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
        change g⁻¹ * (g * y * g⁻¹) * g ∈ (P1 : Subgroup (SuzukiGroup m))
        rw [show g⁻¹ * (g * y * g⁻¹) * g = y by group]
        exact hP1 (Subgroup.mem_zpowers y)
      have hgy_ne1 : (⟨g * y * g⁻¹, hgy_mem⟩ : szP m) ≠ 1 := fun h => hy_ne1 (by
        have h' : g * y * g⁻¹ = 1 := congr_arg Subtype.val h
        calc y = g⁻¹ * (g * y * g⁻¹) * g := by group
          _ = 1 := by rw [h']; group)
      -- Every element of Q (a p-group, p ≠ 2) centralizes y, hence g*z*g⁻¹ centralizes g*y*g⁻¹, hence ∈ P (2-group) ⇒ Q = ⊥!
      have hQ_sub : Subsingleton Q := ⟨fun a b => by
        have htriv : ∀ u : Q, u = 1 := fun u => by
          have huy : y * u.1.1 = u.1.1 * y := Subgroup.mem_centralizer_iff.mp (hCx_le_Cy u.1.2) y rfl
          have hgu_comm : (g * u.1.1 * g⁻¹) * (g * y * g⁻¹) = (g * y * g⁻¹) * (g * u.1.1 * g⁻¹) := by
            calc (g * u.1.1 * g⁻¹) * (g * y * g⁻¹) = g * (u.1.1 * y) * g⁻¹ := by group
              _ = g * (y * u.1.1) * g⁻¹ := by rw [huy]
              _ = (g * y * g⁻¹) * (g * u.1.1 * g⁻¹) := by group
          have hgu_P : g * u.1.1 * g⁻¹ ∈ szP m := sz_centralizer_P_le m ⟨g * y * g⁻¹, hgy_mem⟩ hgy_ne1 _ hgu_comm
          obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow u
          obtain ⟨l, hl⟩ := hP_p2.exists_orderOf_eq_pow ⟨g * u.1.1 * g⁻¹, hgu_P⟩
          have hord_eq : p ^ k = 2 ^ l := by
            have h1' : orderOf u.1.1 = p ^ k := by rw [Subgroup.orderOf_coe u.1, Subgroup.orderOf_coe u, hk]
            have h2' : orderOf (g * u.1.1 * g⁻¹) = 2 ^ l := by rw [Subgroup.orderOf_coe (⟨g * u.1.1 * g⁻¹, hgu_P⟩ : szP m), hl]
            rw [← h1', ← h2', sz_orderOf_conj]
          have hk0 : k = 0 := by
            by_contra hk_ne
            have hp2 : p ∣ 2 ^ l := (dvd_pow_self p hk_ne).trans (hord_eq ▸ dvd_refl _)
            exact hr_ne_p ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2)).symm
          rw [hk0, pow_zero] at hk; exact orderOf_eq_one_iff.mp hk
        exact (htriv a).trans (htriv b).symm⟩
      exact inferInstance
    · -- r ∣ q - 1! Since gcd(q - 1, q^2 * (q^2 + 1)) = 1, szH m contains a Sylow r-subgroup of SuzukiGroup m!
      -- Hence y is conjugate into szH m, so C_S(y) ≃* szH m is cyclic!
      haveI : Fact r.Prime := ⟨hr⟩
      have hq_ge1 : 1 ≤ q := Nat.one_le_pow _ _ (by decide)
      have hq2_ge1 : 1 ≤ q ^ 2 := by nlinarith
      have hH_r_le : ∃ R : Sylow r (SuzukiGroup m), (R : Subgroup (SuzukiGroup m)) ≤ szH m := by
        obtain ⟨RH⟩ := (inferInstance : Nonempty (Sylow r (szH m)))
        have hRH_p : IsPGroup r ((RH : Subgroup (szH m)).map (szH m).subtype) :=
          RH.isPGroup'.of_surjective
            (RH.equivMapOfInjective (szH m).subtype Subtype.val_injective).toMonoidHom
            (RH.equivMapOfInjective (szH m).subtype Subtype.val_injective).surjective
        have hRH_card : Nat.card ((RH : Subgroup (szH m)).map (szH m).subtype) =
            pPart r (Nat.card (SuzukiGroup m)) := by
          rw [← Nat.card_congr (RH.equivMapOfInjective (szH m).subtype Subtype.val_injective).toEquiv]
          have h1' := RH.card_eq_multiplicity; change Nat.card RH = pPart r (Nat.card (szH m)) at h1'
          rw [h1', szH_card m, suzukiGroup_card m]; unfold pPart
          have hr_odd : r ≠ 2 := by
            intro h2'; subst h2'
            have : 2 ∣ q := dvd_pow_self 2 (by omega)
            omega
          have hnd_q2 : ¬ r ∣ q ^ 2 := fun h => hr_odd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
            (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow h)))
          have hnd_q2p1 : ¬ r ∣ q ^ 2 + 1 := fun h => by
            have hq2m1 : r ∣ q ^ 2 - 1 := by
              have : q ^ 2 - 1 = (q - 1) * (q + 1) := by zify [hq_ge1, hq2_ge1]; ring
              rw [this]; exact dvd_mul_of_dvd_left h2 _
            have hsum : (q ^ 2 - 1) + 2 = q ^ 2 + 1 := by omega
            have hr2 : r ∣ 2 := (Nat.dvd_add_right hq2m1).mp (hsum.symm ▸ h)
            exact hr_odd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2)
          have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ (by decide))
          have hqm1_ne : q - 1 ≠ 0 := by have : 2 ≤ q := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)); omega
          have hqp1_ne : q ^ 2 + 1 ≠ 0 := by omega
          rw [Nat.factorization_mul (mul_ne_zero hq2_ne hqm1_ne) hqp1_ne,
            Nat.factorization_mul hq2_ne hqm1_ne, Finsupp.add_apply, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnd_q2, Nat.factorization_eq_zero_of_not_dvd hnd_q2p1,
            zero_add, add_zero]
        exact ⟨szSylowOfCardEqPPart _ hRH_p hRH_card, fun z hz => by rcases hz with ⟨u, _, rfl⟩; exact u.2⟩
      obtain ⟨R0, hR0_le⟩ := hH_r_le
      have hy_r : IsPGroup r (Subgroup.zpowers y) := by
        rw [IsPGroup.iff_card]; exact ⟨1, by rw [Nat.card_zpowers, hy_ord, pow_one]⟩
      obtain ⟨R1, hR1⟩ := hy_r.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (SuzukiGroup m) R1 R0
      have hgy_mem : g * y * g⁻¹ ∈ szH m := hR0_le (by
        rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
        change g⁻¹ * (g * y * g⁻¹) * g ∈ (R1 : Subgroup (SuzukiGroup m))
        rw [show g⁻¹ * (g * y * g⁻¹) * g = y by group]
        exact hR1 (Subgroup.mem_zpowers y))
      have hgy_ne1 : (⟨g * y * g⁻¹, hgy_mem⟩ : szH m) ≠ 1 := fun h => hy_ne1 (by
        have h' : g * y * g⁻¹ = 1 := congr_arg Subtype.val h
        calc y = g⁻¹ * (g * y * g⁻¹) * g := by group
          _ = 1 := by rw [h']; group)
      let emb : Q →* szH m :=
        { toFun := fun u => ⟨g * u.1.1 * g⁻¹, sz_centralizer_H_le m ⟨g * y * g⁻¹, hgy_mem⟩ hgy_ne1 _ (by
            have huy : y * u.1.1 = u.1.1 * y := Subgroup.mem_centralizer_iff.mp (hCx_le_Cy u.1.2) y rfl
            calc (g * u.1.1 * g⁻¹) * (g * y * g⁻¹) = g * (u.1.1 * y) * g⁻¹ := by group
              _ = g * (y * u.1.1) * g⁻¹ := by rw [huy]
              _ = (g * y * g⁻¹) * (g * u.1.1 * g⁻¹) := by group)⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun a b => Subtype.ext (by
            change g * (a.1.1 * b.1.1) * g⁻¹ = (g * a.1.1 * g⁻¹) * (g * b.1.1 * g⁻¹); group) }
      have hemb_inj : Function.Injective emb := fun a b h => by
        have h1' : g * a.1.1 * g⁻¹ = g * b.1.1 * g⁻¹ := congr_arg (fun z : szH m => z.1) h
        exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel h1')))
      exact isCyclic_of_injective_hom_sz (szH_cyclic m) emb hemb_inj
  · -- r ∣ q^2 + 1! Embed Q into C_{GL_4(K)}(y.1), which is cyclic!
    have hy1_ord : orderOf y.1 = r := (Subgroup.orderOf_coe y).trans hy_ord
    haveI : IsCyclic (Subgroup.centralizer ({y.1} : Set (Matrix.GeneralLinearGroup (Fin 4) (SzK m)))) :=
      gl4_centralizer_cyclic_of_dvd_qsq_add_one m r hr h3 y.1 hy1_ord
    let emb : Q →* Subgroup.centralizer ({y.1} : Set (Matrix.GeneralLinearGroup (Fin 4) (SzK m))) :=
      { toFun := fun u => ⟨u.1.1.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
          rw [Set.mem_singleton_iff] at hw; subst hw
          exact congr_arg Subtype.val (Subgroup.mem_centralizer_iff.mp (hCx_le_Cy u.1.2) y rfl)⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
    have hemb_inj : Function.Injective emb := fun a b h =>
      Subtype.ext (Subtype.ext (Subtype.ext (congr_arg (fun z : Subgroup.centralizer ({y.1} : Set (Matrix.GeneralLinearGroup (Fin 4) (SzK m))) => z.1) h)))
    exact isCyclic_of_injective_hom_sz inferInstance emb hemb_inj

end SuzukiConditionF

section SuzukiOvergroupExclusion

set_option maxHeartbeats 800000 in
/-- For any almost-simple group `G` with socle `S ≃* SuzukiGroup m` (`m ≥ 1`),
the outer index `[G : S]` is odd (dividing `2m + 1`). -/
private lemma suzuki_outer_index_odd (m : ℕ) (hm : 1 ≤ m)
    (G : Type*) [Group G] [Finite G] (S : Subgroup G)
    (hAS : IsAlmostSimpleWithSocle G S) (eS : S ≃* SuzukiGroup m) :
    Odd S.index := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set q := 2 ^ (2 * m + 1)
  have hq_ge8 : 8 ≤ q := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  -- Pull back P, H, B, T into S ≤ G via eS.symm!
  let ι : SuzukiGroup m →* G := S.subtype.comp eS.symm.toMonoidHom
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp eS.symm.injective
  let PG : Subgroup G := (szP m).map ι
  let HG : Subgroup G := (szH m).map ι
  let BG : Subgroup G := (szB m).map ι
  let eP : szP m ≃* PG := (szP m).equivMapOfInjective ι hι_inj
  let eH : szH m ≃* HG := (szH m).equivMapOfInjective ι hι_inj
  -- Step 1: Every g ∈ G can be written as s * n with s ∈ S and n ∈ N_G(PG) ∩ N_G(HG)!
  -- First, by Frattini on Sylow 2-subgroup PG of S ◁ G: G = S * N_G(PG)!
  have hP_p2 : IsPGroup 2 (szP m) := IsPGroup.of_card (by rw [szP_card m, ← pow_mul])
  have hP_card_ppart : Nat.card (szP m) = pPart 2 (Nat.card (SuzukiGroup m)) := by
    rw [szP_card m, suzukiGroup_card m]; unfold pPart
    have hq_ge2 : 2 ≤ q := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have hnd1 : ¬ 2 ∣ q - 1 := fun ⟨t, ht⟩ => by have : 2 ∣ q := dvd_pow_self 2 (by omega); omega
    have hnd2 : ¬ 2 ∣ q ^ 2 + 1 := fun ⟨t, ht⟩ => by have : 2 ∣ q ^ 2 := dvd_pow (dvd_pow_self 2 (by omega)) (by decide); omega
    have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ (by decide))
    have hqm1_ne : q - 1 ≠ 0 := by omega
    have hqp1_ne : q ^ 2 + 1 ≠ 0 := by omega
    rw [Nat.factorization_mul (mul_ne_zero hq2_ne hqm1_ne) hqp1_ne,
      Nat.factorization_mul hq2_ne hqm1_ne, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd1, Nat.factorization_eq_zero_of_not_dvd hnd2,
      add_zero, add_zero]
    dsimp only [q]; rw [← pow_mul, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  let PS : Sylow 2 (SuzukiGroup m) := szSylowOfCardEqPPart (szP m) hP_p2 hP_card_ppart
  let NPH : Subgroup G := Subgroup.normalizer (PG : Set G) ⊓ Subgroup.normalizer (HG : Set G)
  have hG_eq_S_NPH : ∀ g : G, ∃ s ∈ S, ∃ n ∈ NPH, g = s * n := by
    intro g
    let φg : MulAut (SuzukiGroup m) :=
      { toFun := fun u => eS ⟨g * ι u * g⁻¹, hAS.1.conj_mem (ι u) (eS.symm u).2 g⟩
        invFun := fun u => eS ⟨g⁻¹ * ι u * g, by simpa [mul_assoc] using hAS.1.conj_mem' (ι u) (eS.symm u).2 g⟩
        left_inv := fun u => by
          apply eS.symm.injective; apply Subtype.ext
          simp only [ι, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
          group
        right_inv := fun u => by
          apply eS.symm.injective; apply Subtype.ext
          simp only [ι, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
          group
        map_mul' := fun u v => by
          apply eS.symm.injective; apply Subtype.ext
          simp only [ι, map_mul, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
            MulEquiv.symm_apply_apply, Subgroup.coe_mul]
          group }
    have hφP_p : IsPGroup 2 ((szP m).map φg.toMonoidHom) :=
      hP_p2.of_surjective ((szP m).equivMapOfInjective φg.toMonoidHom φg.injective).toMonoidHom
        ((szP m).equivMapOfInjective φg.toMonoidHom φg.injective).surjective
    obtain ⟨P1, hP1⟩ := hφP_p.exists_le_sylow
    obtain ⟨u1, hu1⟩ := MulAction.exists_smul_eq (SuzukiGroup m) PS P1
    have hP1_eq : (P1 : Subgroup (SuzukiGroup m)) = (szP m).map φg.toMonoidHom :=
      (Subgroup.eq_of_le_of_card_ge hP1 (by
        rw [← Nat.card_congr ((szP m).equivMapOfInjective φg.toMonoidHom φg.injective).toEquiv,
          P1.card_eq_multiplicity, hP_card_ppart]; rfl)).symm
    let n1 : G := (ι u1)⁻¹ * g
    have hn1_normP : n1 ∈ Subgroup.normalizer (PG : Set G) := by
      rw [Subgroup.mem_normalizer_iff]; intro z
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hmem1 : φg w ∈ (P1 : Subgroup (SuzukiGroup m)) := hP1_eq ▸ ⟨w, hw, rfl⟩
        have hmem2 : u1⁻¹ * φg w * u1 ∈ szP m := by
          rw [← hu1, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hmem1
          exact hmem1
        refine ⟨u1⁻¹ * φg w * u1, hmem2, ?_⟩
        have hφ_ι : ι (φg w) = g * ι w * g⁻¹ := by simp [ι, φg]
        rw [map_mul, map_mul, map_inv, hφ_ι]; dsimp only [n1]; group
      · intro hconj
        rcases hconj with ⟨w', hw', hw'_eq⟩
        have hmem1 : u1 * w' * u1⁻¹ ∈ (P1 : Subgroup (SuzukiGroup m)) := by
          rw [← hu1, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
          change u1⁻¹ * (u1 * w' * u1⁻¹) * u1 ∈ (PS : Subgroup (SuzukiGroup m))
          rw [show u1⁻¹ * (u1 * w' * u1⁻¹) * u1 = w' by group]; exact hw'
        rw [hP1_eq] at hmem1
        rcases hmem1 with ⟨w, hw, hw_eq⟩
        refine ⟨w, hw, ?_⟩
        have h2 : ι (φg w) = g * ι w * g⁻¹ := by simp [ι, φg]
        have h3 : g * ι w * g⁻¹ = ι u1 * ι w' * (ι u1)⁻¹ := by
          rw [← h2, show φg w = u1 * w' * u1⁻¹ from hw_eq, map_mul, map_mul, map_inv]
        have h4 : n1 * ι w * n1⁻¹ = ι w' := by
          dsimp only [n1]
          calc (ι u1)⁻¹ * g * ι w * ((ι u1)⁻¹ * g)⁻¹ = (ι u1)⁻¹ * (g * ι w * g⁻¹) * ι u1 := by group
            _ = (ι u1)⁻¹ * (ι u1 * ι w' * (ι u1)⁻¹) * ι u1 := by rw [h3]
            _ = ι w' := by group
        have h5 : n1 * z * n1⁻¹ = n1 * ι w * n1⁻¹ := hw'_eq.symm.trans h4.symm
        exact (mul_left_cancel (mul_right_cancel h5)).symm
    have hH_nt : Nontrivial (szH m) := Finite.one_lt_card_iff_nontrivial.mp (by rw [szH_card m]; omega)
    haveI : IsCyclic (szH m) := szH_cyclic m
    obtain ⟨h0, hh0_gen⟩ := IsCyclic.exists_generator (α := szH m)
    have hh0_ne1 : h0 ≠ 1 := fun h1 => by
      obtain ⟨u, hu⟩ := exists_ne (1 : szH m)
      rcases hh0_gen u with ⟨k, hk⟩
      rw [h1] at hk; simp at hk; exact hu hk.symm
    have hn1_h0_B : n1 * ι h0.1 * n1⁻¹ ∈ BG := by
      have hS_mem : n1 * ι h0.1 * n1⁻¹ ∈ S := hAS.1.conj_mem _ (eS.symm h0.1).2 n1
      let w : SuzukiGroup m := eS ⟨n1 * ι h0.1 * n1⁻¹, hS_mem⟩
      have hw_normP : ∀ p : szP m, w * p.1 * w⁻¹ ∈ szP m := fun p => by
        -- ι (w * p * w⁻¹) = n1 * ι (h0 * (n1⁻¹ * p * n1) * h0⁻¹) * n1⁻¹ ∈ PG!
        have hp_n1 : n1⁻¹ * ι p.1 * n1 ∈ PG := by
          have := (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer _).inv_mem hn1_normP) (ι p.1)).mp ⟨p.1, p.2, rfl⟩
          simpa [inv_inv] using this
        rcases hp_n1 with ⟨p', hp', hp'_eq⟩
        have hh0_B : h0.1 ∈ szB m := by rcases h0.2 with ⟨x, hx⟩; exact ⟨0, 0, x, by rw [szS_one, one_mul]; exact hx⟩
        have hconjP : h0.1 * p' * h0.1⁻¹ ∈ szP m := szP_normal_in_B m ⟨h0.1, hh0_B⟩ ⟨p', hp'⟩
        have hfinal : n1 * ι (h0.1 * p' * h0.1⁻¹) * n1⁻¹ ∈ PG :=
          (Subgroup.mem_normalizer_iff.mp hn1_normP _).mp ⟨_, hconjP, rfl⟩
        rcases hfinal with ⟨q0, hq0, hq0_eq⟩
        have hEq : w * p.1 * w⁻¹ = q0 := hι_inj (by
          rw [hq0_eq, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
          have hw_eq : ι w = n1 * ι h0.1 * n1⁻¹ := by simp [ι, w]
          rw [hw_eq]
          calc n1 * ι h0.1 * n1⁻¹ * ι p.1 * (n1 * ι h0.1 * n1⁻¹)⁻¹
              = n1 * ι h0.1 * (n1⁻¹ * ι p.1 * n1) * (ι h0.1)⁻¹ * n1⁻¹ := by group
            _ = n1 * ι h0.1 * ι p' * (ι h0.1)⁻¹ * n1⁻¹ := by rw [← hp'_eq]
            _ = n1 * (ι h0.1 * ι p' * (ι h0.1)⁻¹) * n1⁻¹ := by group)
        exact hEq ▸ hq0
      have hP_nt : Nontrivial (szP m) := Finite.one_lt_card_iff_nontrivial.mp (by
        rw [szP_card m]; change 1 < q ^ 2; nlinarith)
      obtain ⟨p0, hp0_ne1⟩ := exists_ne (1 : szP m)
      have hw_B : w ∈ szB m := szP_TI m w p0 ⟨w * p0.1 * w⁻¹, hw_normP p0⟩ hp0_ne1 rfl
      exact ⟨w, hw_B, by simp [ι, w]⟩
    rcases hn1_h0_B with ⟨w0, ⟨a0, b0, μ, hw0⟩, hw0_eq⟩
    have hμ_ne1 : μ ≠ 1 := by
      intro h1; subst h1
      -- If μ = 1, w0 ∈ P (2-group), contradicting odd order of h0 ∈ H!
      have hw0_P : w0 ∈ szP m := ⟨a0, b0, by rw [hw0, szM_one, mul_one]⟩
      have hord_w0 : orderOf w0 = orderOf h0.1 := by
        have h1' : orderOf (ι w0) = orderOf w0 := orderOf_injective ι hι_inj w0
        have h2' : orderOf (ι h0.1) = orderOf h0.1 := orderOf_injective ι hι_inj h0.1
        rw [← h1', hw0_eq, sz_orderOf_conj, h2']
      obtain ⟨k, hk⟩ := hP_p2.exists_orderOf_eq_pow ⟨w0, hw0_P⟩
      have hord2 : orderOf h0.1 = 2 ^ k := by rw [← hord_w0, Subgroup.orderOf_coe (⟨w0, hw0_P⟩ : szP m), hk]
      let _ : Fintype (szH m) := Fintype.ofFinite _
      have hdvdH : orderOf h0.1 ∣ q - 1 := by
        rw [← szH_card m, Nat.card_eq_fintype_card, Subgroup.orderOf_coe h0]; exact orderOf_dvd_card
      rw [hord2] at hdvdH
      have hk0 : k = 0 := by
        by_contra hk_ne
        have h2d : 2 ∣ q - 1 := (dvd_pow_self 2 hk_ne).trans hdvdH
        have h2q : 2 ∣ q := dvd_pow_self 2 (by omega)
        omega
      rw [hk0, pow_zero] at hord2
      exact hh0_ne1 (Subtype.ext (orderOf_eq_one_iff.mp hord2))
    -- Solve explicitly for c, d ∈ SzK m such that S(c, d)⁻¹ * (S(a0, b0) * M(μ)) * S(c, d) = M(μ)!
    have h1θ_ne : 1 + (suzukiTheta m (μ : SzK m))⁻¹ ≠ 0 := fun h => hμ_ne1 (Units.ext (szTheta_injective m (by
      have hinv1 : (suzukiTheta m (μ : SzK m))⁻¹ = 1 := by linear_combination h - szK_two_eq_zero m
      exact (inv_eq_one.mp hinv1).trans (szTheta_one m).symm)))
    have h1μ2θ_ne : 1 + ((μ : SzK m) ^ 2 * suzukiTheta m (μ : SzK m))⁻¹ ≠ 0 := fun h => by
      have hinv1 : ((μ : SzK m) ^ 2 * suzukiTheta m (μ : SzK m))⁻¹ = 1 := by linear_combination h - szK_two_eq_zero m
      have hcomm1 : szM m μ * szS m 0 1 = szS m 0 1 * szM m μ := by
        have h1' := szM_conj_S m μ 0 1; rw [mul_zero, hinv1, mul_one] at h1'
        calc szM m μ * szS m 0 1 = (szM m μ * szS m 0 1 * (szM m μ)⁻¹) * szM m μ := by group
          _ = szS m 0 1 * szM m μ := by rw [h1']
      exact one_ne_zero (szB_frobenius_centralizer m μ hμ_ne1 0 1 hcomm1).2
    let c : SzK m := a0 / (1 + (suzukiTheta m (μ : SzK m))⁻¹)
    let α : SzK m := ((μ : SzK m) ^ 2 * suzukiTheta m (μ : SzK m))⁻¹
    let β : SzK m := (suzukiTheta m (μ : SzK m))⁻¹
    let d : SzK m := (b0 + (α + β) * (c * suzukiTheta m c)) / (1 + α)
    have hconj_H : szS m c d * szM m μ * (szS m c d)⁻¹ = szS m a0 b0 * szM m μ := by
      have h1' : szM m μ * (szS m c d)⁻¹ * (szM m μ)⁻¹ =
          szS m (β * c) (α * (d + c * suzukiTheta m c)) := by
        rw [szS_inv, szM_conj_S]
      have h2' : szS m c d * szM m μ * (szS m c d)⁻¹ =
          (szS m c d * szS m (β * c) (α * (d + c * suzukiTheta m c))) * szM m μ := by
        calc szS m c d * szM m μ * (szS m c d)⁻¹
            = szS m c d * (szM m μ * (szS m c d)⁻¹ * (szM m μ)⁻¹) * szM m μ := by group
          _ = _ := by rw [h1']
      rw [h2', szS_mul]; congr 1
      have ha_eq : c + β * c = a0 := by
        dsimp only [c, β]; field_simp [h1θ_ne]
      have hb_eq : d + α * (d + c * suzukiTheta m c) + (β * c) * suzukiTheta m c = b0 := by
        have hd_mul : d * (1 + α) = b0 + (α + β) * (c * suzukiTheta m c) :=
          div_mul_cancel₀ _ h1μ2θ_ne
        linear_combination hd_mul + ((α + β) * (c * suzukiTheta m c)) * szK_two_eq_zero m
      rw [ha_eq, hb_eq]
    let p_c : SuzukiGroup m := ⟨szS m c d, szS_mem m c d⟩
    let n : G := (ι p_c)⁻¹ * n1
    have hn_normP : n ∈ Subgroup.normalizer (PG : Set G) :=
      (Subgroup.normalizer (PG : Set G)).mul_mem
        ((Subgroup.normalizer (PG : Set G)).inv_mem
          (Subgroup.le_normalizer ⟨p_c, ⟨c, d, rfl⟩, rfl⟩))
        hn1_normP
    have hn_h0 : n * ι h0.1 * n⁻¹ = ι ⟨szM m μ, szM_mem m μ⟩ := by
      dsimp only [n]
      have h1' : n1 * ι h0.1 * n1⁻¹ = ι p_c * ι ⟨szM m μ, szM_mem m μ⟩ * (ι p_c)⁻¹ := by
        rw [← hw0_eq, ← map_mul, ← map_inv, ← map_mul]
        congr 1; apply Subtype.ext; rw [hw0]; exact hconj_H.symm
      calc (ι p_c)⁻¹ * n1 * ι h0.1 * ((ι p_c)⁻¹ * n1)⁻¹
          = (ι p_c)⁻¹ * (n1 * ι h0.1 * n1⁻¹) * ι p_c := by group
        _ = (ι p_c)⁻¹ * (ι p_c * ι ⟨szM m μ, szM_mem m μ⟩ * (ι p_c)⁻¹) * ι p_c := by rw [h1']
        _ = ι ⟨szM m μ, szM_mem m μ⟩ := by group
    have hn_normH : n ∈ Subgroup.normalizer (HG : Set G) := by
      have hle : HG.map (MulAut.conj n).toMonoidHom ≤ HG := by
        rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
        rcases hh0_gen ⟨h, hh⟩ with ⟨k, hk⟩
        have hk' : h = h0.1 ^ k := by
          have := congr_arg Subtype.val hk; simpa using this.symm
        change n * ι h * n⁻¹ ∈ HG
        rw [hk', map_zpow, ← conj_zpow, hn_h0, ← map_zpow]
        exact ⟨⟨szM m μ, szM_mem m μ⟩ ^ k, (szH m).zpow_mem ⟨μ, rfl⟩ k, rfl⟩
      have heq : HG.map (MulAut.conj n).toMonoidHom = HG :=
        Subgroup.eq_of_le_of_card_ge hle (by
          rw [Nat.card_congr (HG.equivMapOfInjective (MulAut.conj n).toMonoidHom (MulAut.conj n).injective).symm.toEquiv])
      rw [Subgroup.mem_normalizer_iff]; intro z
      constructor
      · intro hz; exact heq ▸ ⟨z, hz, rfl⟩
      · intro hnz
        have hmem : n * z * n⁻¹ ∈ HG.map (MulAut.conj n).toMonoidHom := heq.symm ▸ hnz
        rcases hmem with ⟨z', hz', hz'_eq⟩
        change n * z' * n⁻¹ = n * z * n⁻¹ at hz'_eq
        exact (mul_left_cancel (mul_right_cancel hz'_eq)) ▸ hz'
    refine ⟨ι u1 * ι p_c, S.mul_mem (eS.symm u1).2 (eS.symm p_c).2, n, ⟨hn_normP, hn_normH⟩, ?_⟩
    dsimp only [n, n1]; group
  -- Step 2: NPH ⊓ S = HG!
  have hNPH_inter_S : NPH ⊓ S = HG := by
    apply le_antisymm
    · intro x ⟨⟨hxP, hxH⟩, hxS⟩
      let u : SuzukiGroup m := eS ⟨x, hxS⟩
      have hu_eq : ι u = x := by simp [ι, u]
      have hu_B : u ∈ szB m := by
        have hP_nt : Nontrivial (szP m) := Finite.one_lt_card_iff_nontrivial.mp (by rw [szP_card m]; change 1 < q ^ 2; nlinarith)
        obtain ⟨p0, hp0_ne1⟩ := exists_ne (1 : szP m)
        have hmem := (Subgroup.mem_normalizer_iff.mp hxP (ι p0.1)).mp ⟨p0.1, p0.2, rfl⟩
        rcases hmem with ⟨p1, hp1, hp1_eq⟩
        have hconj : u * p0.1 * u⁻¹ = p1 := hι_inj (by rw [map_mul, map_mul, map_inv, hu_eq, hp1_eq])
        exact szP_TI m u p0 ⟨p1, hp1⟩ hp0_ne1 hconj
      rcases hu_B with ⟨a, b, lam, huB⟩
      have hH_nt : Nontrivial (SzK m)ˣ := Finite.one_lt_card_iff_nontrivial.mp (by
        let _ : Fintype (SzK m) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, szK_card m]; omega)
      obtain ⟨μ, hμ_ne1⟩ := exists_ne (1 : (SzK m)ˣ)
      have hmemH := (Subgroup.mem_normalizer_iff.mp hxH (ι ⟨szM m μ, szM_mem m μ⟩)).mp
        ⟨⟨szM m μ, szM_mem m μ⟩, ⟨μ, rfl⟩, rfl⟩
      rcases hmemH with ⟨h1, ⟨ν, hh1⟩, hh1_eq⟩
      have hconjM : szS m a b * szM m lam * szM m μ * (szS m a b * szM m lam)⁻¹ = szM m ν := by
        have h1' : u * ⟨szM m μ, szM_mem m μ⟩ * u⁻¹ = h1 := hι_inj (by rw [map_mul, map_mul, map_inv, hu_eq, hh1_eq])
        have h2' := congr_arg Subtype.val h1'
        simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h2'
        rwa [huB, hh1] at h2'
      have hS_conj : szS m a b * szM m μ = szM m ν * szS m a b := by
        have hlm : szM m lam * szM m μ * (szM m lam)⁻¹ = szM m μ := by
          rw [szM_inv, szM_mul, szM_mul, mul_comm lam μ, mul_assoc, mul_inv_cancel, mul_one]
        calc szS m a b * szM m μ = (szS m a b * (szM m lam * szM m μ * (szM m lam)⁻¹) * (szS m a b)⁻¹) * szS m a b := by
              rw [hlm]; group
          _ = (szS m a b * szM m lam * szM m μ * (szS m a b * szM m lam)⁻¹) * szS m a b := by group
          _ = szM m ν * szS m a b := by rw [hconjM]
      have hμν : μ = ν := by
        have hswap := szM_conj_S m ν a b
        have hR : szM m ν * szS m a b =
            szS m ((suzukiTheta m (ν : SzK m))⁻¹ * a) (((ν : SzK m) ^ 2 * suzukiTheta m (ν : SzK m))⁻¹ * b) * szM m ν := by
          calc szM m ν * szS m a b = (szM m ν * szS m a b * (szM m ν)⁻¹) * szM m ν := by group
            _ = _ := by rw [hswap]
        rw [hR] at hS_conj
        exact (szB_inj m hS_conj).2.2
      subst hμν
      obtain ⟨rfl, rfl⟩ := szB_frobenius_centralizer m μ hμ_ne1 a b hS_conj.symm
      exact ⟨u, ⟨lam, by rw [huB, szS_one, one_mul]⟩, hu_eq⟩
    · rintro _ ⟨h, ⟨lam, hh⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, (eS.symm h).2⟩
      · change ι h ∈ Subgroup.normalizer (PG : Set G)
        rw [Subgroup.mem_normalizer_iff]; intro z
        constructor
        · rintro ⟨p, hp, rfl⟩
          have hhB : h ∈ szB m := ⟨0, 0, lam, by rw [szS_one, one_mul]; exact hh⟩
          exact ⟨h * p * h⁻¹, szP_normal_in_B m ⟨h, hhB⟩ ⟨p, hp⟩, by simp [map_mul, map_inv]⟩
        · rintro ⟨p', hp', hp'_eq⟩
          have hhB : h ∈ szB m := ⟨0, 0, lam, by rw [szS_one, one_mul]; exact hh⟩
          have hmem : h⁻¹ * p' * h ∈ szP m := by
            have := szP_normal_in_B m ⟨h, hhB⟩⁻¹ ⟨p', hp'⟩; simpa using this
          refine ⟨h⁻¹ * p' * h, hmem, ?_⟩
          rw [map_mul, map_mul, map_inv, hp'_eq]; group
      · exact Subgroup.le_normalizer ⟨h, ⟨lam, hh⟩, rfl⟩
  have hHG_le_NPH : HG ≤ NPH := fun x hx => (hNPH_inter_S.symm ▸ hx).1
  -- Step 3: Action of NPH on P / Z(P) ≅ SzK m gives an injective map NPH₁ ↪ (SzK m ≃+* SzK m)!
  -- First note Z(P) = {S(0, b)} is characteristic in P, hence normalized by NPH!
  let ZP : Subgroup (SuzukiGroup m) := {
    carrier := {g | ∃ b : SzK m, g.1 = szS m 0 b}
    one_mem' := ⟨0, (szS_one m).symm⟩
    mul_mem' := by
      rintro g₁ g₂ ⟨b₁, h1⟩ ⟨b₂, h2⟩
      refine ⟨b₁ + b₂, ?_⟩; change g₁.1 * g₂.1 = _; rw [h1, h2, szS_mul, zero_add, szTheta_zero, mul_zero, add_zero]
    inv_mem' := by
      rintro g ⟨b, h⟩
      refine ⟨b, ?_⟩; change g.1⁻¹ = _; rw [h, szS_inv, zero_mul, add_zero] }
  have hZP_eq_center : ∀ p : szP m, p ∈ Subgroup.center (szP m) ↔ p.1 ∈ ZP := fun p => by
    rcases p.2 with ⟨a, b, hp⟩
    constructor
    · intro hcent
      have ha0 : a = 0 := by
        by_contra hane
        -- Choose c ∈ SzK m with c ∉ {0, a}, i.e., a * θ(c) ≠ c * θ(a)!
        have hex_c : ∃ c : SzK m, c * suzukiTheta m a ≠ a * suzukiTheta m c := by
          -- Take c such that c / a ∉ {0, 1} (exists since |SzK m| = q ≥ 8)!
          have hcard3 : 2 < Nat.card (SzK m) := by rw [szK_card m]; omega
          have hex_u : ∃ u : SzK m, u ≠ 0 ∧ u ≠ 1 := by
            by_contra hall; push Not at hall
            have hle : Nat.card (SzK m) ≤ 2 := by
              let f : SzK m → Bool := fun u => decide (u = 0)
              have hinj : Function.Injective f := fun u v huv => by
                by_cases hu : u = 0 <;> by_cases hv : v = 0
                · rw [hu, hv]
                · simp [f, hu, hv] at huv
                · simp [f, hu, hv] at huv
                · rw [hall u hu, hall v hv]
              exact (Nat.card_le_card_of_injective f hinj).trans (by simp)
            omega
          rcases hex_u with ⟨u, hu0, hu1⟩
          refine ⟨u * a, fun heq => ?_⟩
          rw [szTheta_mul] at heq
          have hθa : suzukiTheta m a ≠ 0 := by rwa [ne_eq, szTheta_eq_zero_iff]
          have hθu : suzukiTheta m u = u := by
            apply mul_right_cancel₀ (mul_ne_zero hane hθa)
            linear_combination -heq
          have hu2 : u ^ 2 = u := by rw [← szTheta_theta m u, hθu, hθu]
          have hfac : u * (u + 1) = 0 := by linear_combination hu2 + u * szK_two_eq_zero m
          rcases mul_eq_zero.mp hfac with h0 | h1
          · exact hu0 h0
          · exact hu1 (by linear_combination h1 - szK_two_eq_zero m)
        rcases hex_c with ⟨c, hc⟩
        let q0 : szP m := ⟨⟨szS m c 0, szS_mem m c 0⟩, ⟨c, 0, rfl⟩⟩
        have hcomm := congr_arg (fun w : szP m => w.1.1) (Subgroup.mem_center_iff.mp hcent q0)
        change szS m c 0 * p.1.1 = p.1.1 * szS m c 0 at hcomm
        rw [hp, szS_mul, szS_mul] at hcomm
        have hb_eq := (szS_inj m hcomm).2
        apply hc; linear_combination -hb_eq
      subst ha0; exact ⟨b, hp⟩
    · rintro ⟨b', hb'⟩
      rw [Subgroup.mem_center_iff]; intro q0
      rcases q0.2 with ⟨c, d, hq0⟩
      apply Subtype.ext; apply Subtype.ext
      change q0.1.1 * p.1.1 = p.1.1 * q0.1.1
      rw [hq0, hb', szS_mul, szS_mul, add_zero, zero_add, szTheta_zero, mul_zero, zero_mul, add_zero, add_zero, add_comm d b']
  -- Extract the coordinate α_n : SzK m → SzK m of n ∈ NPH acting on P / Z(P)!
  have hNPH_coord : ∀ n : NPH, ∀ a b : SzK m,
      ∃ a' b' : SzK m, n.1 * ι ⟨szS m a b, szS_mem m a b⟩ * n.1⁻¹ = ι ⟨szS m a' b', szS_mem m a' b'⟩ := by
    intro n a b
    have hmem := (Subgroup.mem_normalizer_iff.mp n.2.1 (ι ⟨szS m a b, szS_mem m a b⟩)).mp
      ⟨⟨szS m a b, szS_mem m a b⟩, ⟨a, b, rfl⟩, rfl⟩
    rcases hmem with ⟨p', ⟨a', b', hp'⟩, hp'_eq⟩
    exact ⟨a', b', hp'_eq.symm.trans (congr_arg ι (Subtype.ext hp'))⟩
  let αN : NPH → SzK m → SzK m := fun n a => (hNPH_coord n a 0).choose
  have hαN_spec : ∀ (n : NPH) (a b : SzK m),
      ∃ b' : SzK m, n.1 * ι ⟨szS m a b, szS_mem m a b⟩ * n.1⁻¹ = ι ⟨szS m (αN n a) b', szS_mem m (αN n a) b'⟩ := by
    intro n a b
    -- S(a, b) = S(a, 0) * S(0, b), and S(0, b) ∈ Z(P) conjugates into Z(P)!
    have h0 := (hNPH_coord n a 0).choose_spec
    rcases h0 with ⟨b0', hb0'⟩
    have hZ : ∃ bz : SzK m, n.1 * ι ⟨szS m 0 b, szS_mem m 0 b⟩ * n.1⁻¹ = ι ⟨szS m 0 bz, szS_mem m 0 bz⟩ := by
      rcases hNPH_coord n 0 b with ⟨az, bz, hzb⟩
      -- Since S(0, b) ∈ Z(PG) and n normalizes PG, its conjugate is in Z(PG), so az = 0!
      have hcent : (⟨⟨szS m az bz, szS_mem m az bz⟩, ⟨az, bz, rfl⟩⟩ : szP m) ∈ Subgroup.center (szP m) := by
        rw [Subgroup.mem_center_iff]; intro q0
        have hq0_pre := (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer _).inv_mem n.2.1) (ι q0.1)).mp ⟨q0.1, q0.2, rfl⟩
        rcases hq0_pre with ⟨q1, hq1, hq1_eq⟩
        have hcomm1 : q1 * ⟨szS m 0 b, szS_mem m 0 b⟩ = ⟨szS m 0 b, szS_mem m 0 b⟩ * q1 :=
          congr_arg Subtype.val (Subgroup.mem_center_iff.mp ((hZP_eq_center ⟨⟨szS m 0 b, szS_mem m 0 b⟩, ⟨0, b, rfl⟩⟩).mpr ⟨b, rfl⟩) ⟨q1, hq1⟩)
        apply Subtype.ext; apply hι_inj
        change ι (q0.1 * ⟨szS m az bz, szS_mem m az bz⟩) = ι (⟨szS m az bz, szS_mem m az bz⟩ * q0.1)
        rw [map_mul, map_mul, ← hzb]
        have hq0_eq : ι q0.1 = n.1 * ι q1 * n.1⁻¹ := by rw [inv_inv] at hq1_eq; rw [hq1_eq]; group
        rw [hq0_eq]
        calc (n.1 * ι q1 * n.1⁻¹) * (n.1 * ι ⟨szS m 0 b, szS_mem m 0 b⟩ * n.1⁻¹)
            = n.1 * ι (q1 * ⟨szS m 0 b, szS_mem m 0 b⟩) * n.1⁻¹ := by rw [map_mul]; group
          _ = n.1 * ι (⟨szS m 0 b, szS_mem m 0 b⟩ * q1) * n.1⁻¹ := by rw [hcomm1]
          _ = (n.1 * ι ⟨szS m 0 b, szS_mem m 0 b⟩ * n.1⁻¹) * (n.1 * ι q1 * n.1⁻¹) := by rw [map_mul]; group
      rcases (hZP_eq_center _).mp hcent with ⟨bz', hbz'⟩
      have haz : az = 0 := (szS_inj m hbz').1
      subst haz; exact ⟨bz, hzb⟩
    rcases hZ with ⟨bz, hzb⟩
    refine ⟨b0' + bz, ?_⟩
    have hsplit : (⟨szS m a b, szS_mem m a b⟩ : SuzukiGroup m) =
        ⟨szS m a 0, szS_mem m a 0⟩ * ⟨szS m 0 b, szS_mem m 0 b⟩ := Subtype.ext (by
      change szS m a b = szS m a 0 * szS m 0 b; rw [szS_mul, add_zero, zero_add, zero_mul, add_zero])
    rw [hsplit, map_mul]
    calc n.1 * (ι ⟨szS m a 0, szS_mem m a 0⟩ * ι ⟨szS m 0 b, szS_mem m 0 b⟩) * n.1⁻¹
        = (n.1 * ι ⟨szS m a 0, szS_mem m a 0⟩ * n.1⁻¹) * (n.1 * ι ⟨szS m 0 b, szS_mem m 0 b⟩ * n.1⁻¹) := by group
      _ = ι ⟨szS m (αN n a) b0', szS_mem m _ _⟩ * ι ⟨szS m 0 bz, szS_mem m _ _⟩ := by rw [hb0', hzb]
      _ = ι ⟨szS m (αN n a) (b0' + bz), szS_mem m _ _⟩ := by
          rw [← map_mul]; congr 1; apply Subtype.ext
          change szS m (αN n a) b0' * szS m 0 bz = szS m (αN n a) (b0' + bz)
          rw [szS_mul, add_zero, zero_mul, add_zero]
  have hαN_add : ∀ (n : NPH) (a c : SzK m), αN n (a + c) = αN n a + αN n c := by
    intro n a c
    obtain ⟨b1, h1⟩ := hαN_spec n a 0
    obtain ⟨b2, h2⟩ := hαN_spec n c 0
    obtain ⟨b3, h3⟩ := hαN_spec n (a + c) (c * suzukiTheta m a)
    have hmul : (⟨szS m a 0, szS_mem m a 0⟩ : SuzukiGroup m) * ⟨szS m c 0, szS_mem m c 0⟩ =
        ⟨szS m (a + c) (c * suzukiTheta m a), szS_mem m _ _⟩ := Subtype.ext (by
      change szS m a 0 * szS m c 0 = szS m (a + c) (c * suzukiTheta m a); rw [szS_mul, zero_add, zero_add])
    have heq : ι ⟨szS m (αN n (a + c)) b3, szS_mem m _ _⟩ =
        ι ⟨szS m (αN n a + αN n c) (b1 + b2 + αN n c * suzukiTheta m (αN n a)), szS_mem m _ _⟩ := by
      rw [← h3, ← hmul, map_mul]
      calc n.1 * (ι ⟨szS m a 0, szS_mem m a 0⟩ * ι ⟨szS m c 0, szS_mem m c 0⟩) * n.1⁻¹
          = (n.1 * ι ⟨szS m a 0, szS_mem m a 0⟩ * n.1⁻¹) * (n.1 * ι ⟨szS m c 0, szS_mem m c 0⟩ * n.1⁻¹) := by group
        _ = ι ⟨szS m (αN n a) b1, szS_mem m _ _⟩ * ι ⟨szS m (αN n c) b2, szS_mem m _ _⟩ := by rw [h1, h2]
        _ = _ := by rw [← map_mul]; congr 1; exact Subtype.ext (szS_mul m _ _ _ _)
    exact (szS_inj m (congr_arg Subtype.val (hι_inj heq))).1
  have hαN_mul : ∀ (n₁ n₂ : NPH) (a : SzK m), αN (n₁ * n₂) a = αN n₁ (αN n₂ a) := by
    intro n₁ n₂ a
    obtain ⟨b2, h2⟩ := hαN_spec n₂ a 0
    obtain ⟨b1, h1⟩ := hαN_spec n₁ (αN n₂ a) b2
    obtain ⟨b12, h12⟩ := hαN_spec (n₁ * n₂) a 0
    have heq : ι ⟨szS m (αN (n₁ * n₂) a) b12, szS_mem m _ _⟩ =
        ι ⟨szS m (αN n₁ (αN n₂ a)) b1, szS_mem m _ _⟩ := by
      rw [← h12, ← h1, ← h2]; change (n₁.1 * n₂.1) * _ * (n₁.1 * n₂.1)⁻¹ = _; group
    exact (szS_inj m (congr_arg Subtype.val (hι_inj heq))).1
  have hαN_one : ∀ a : SzK m, αN 1 a = a := by
    intro a
    obtain ⟨b1, h1⟩ := hαN_spec 1 a 0
    have heq : ι ⟨szS m a 0, szS_mem m a 0⟩ = ι ⟨szS m (αN 1 a) b1, szS_mem m _ _⟩ := by
      rw [← h1]; simp
    exact (szS_inj m (congr_arg Subtype.val (hι_inj heq))).1.symm
  have hαN_M : ∀ (x : (SzK m)ˣ) (a : SzK m),
      αN ⟨ι ⟨szM m x, szM_mem m x⟩, hHG_le_NPH ⟨⟨szM m x, szM_mem m x⟩, ⟨x, rfl⟩, rfl⟩⟩ a =
        (suzukiTheta m (x : SzK m))⁻¹ * a := by
    intro x a
    let nx : NPH := ⟨ι ⟨szM m x, szM_mem m x⟩, hHG_le_NPH ⟨⟨szM m x, szM_mem m x⟩, ⟨x, rfl⟩, rfl⟩⟩
    obtain ⟨b1, h1⟩ := hαN_spec nx a 0
    have hconj : nx.1 * ι ⟨szS m a 0, szS_mem m a 0⟩ * nx.1⁻¹ =
        ι ⟨szS m ((suzukiTheta m (x : SzK m))⁻¹ * a) 0, szS_mem m _ _⟩ := by
      dsimp only [nx]; rw [← map_mul, ← map_inv, ← map_mul]; congr 1; apply Subtype.ext
      change szM m x * szS m a 0 * (szM m x)⁻¹ = _; rw [szM_conj_S, mul_zero]
    exact (szS_inj m (congr_arg Subtype.val (hι_inj (h1.symm.trans hconj)))).1
  -- Define NPH₁ := {n ∈ NPH | αN n 1 = 1}!
  let NPH₁ : Subgroup NPH :=
    { carrier := {n | αN n 1 = 1}
      one_mem' := hαN_one 1
      mul_mem' := fun {a b} ha hb => by change αN (a * b) 1 = 1; rw [hαN_mul, hb, ha]
      inv_mem' := fun {a} ha => by
        change αN a⁻¹ 1 = 1
        have h1 := hαN_mul a⁻¹ a 1
        rw [inv_mul_cancel, hαN_one, ha] at h1; exact h1.symm }
  -- Show NPH₁ embeds into (SzK m ≃+* SzK m)!
  have hαN_ring : ∀ n : NPH₁, ∀ c a : SzK m, αN n.1 (c * a) = αN n.1 c * αN n.1 a := by
    intro n c a
    by_cases hc : c = 0
    · subst hc
      have h0 : αN n.1 0 = 0 := by
        have := hαN_add n.1 0 0; rw [add_zero] at this
        linear_combination -this
      rw [zero_mul, h0, zero_mul]
    · obtain ⟨x0, hx0⟩ := (szTheta_bijective m).2 c⁻¹
      have hx0_ne : x0 ≠ 0 := fun h => inv_ne_zero hc (by rw [← hx0, h, szTheta_zero])
      let xu : (SzK m)ˣ := Units.mk0 x0 hx0_ne
      have hθxu : (suzukiTheta m (xu : SzK m))⁻¹ = c := by change (suzukiTheta m x0)⁻¹ = c; rw [hx0, inv_inv]
      let nx : NPH := ⟨ι ⟨szM m xu, szM_mem m xu⟩, hHG_le_NPH ⟨⟨szM m xu, szM_mem m xu⟩, ⟨xu, rfl⟩, rfl⟩⟩
      have hconj_H := (Subgroup.mem_normalizer_iff.mp n.1.2.2 nx.1).mp ⟨⟨szM m xu, szM_mem m xu⟩, ⟨xu, rfl⟩, rfl⟩
      rcases hconj_H with ⟨hy, ⟨yu, hhy⟩, hhy_eq⟩
      let ny : NPH := ⟨ι ⟨szM m yu, szM_mem m yu⟩, hHG_le_NPH ⟨⟨szM m yu, szM_mem m yu⟩, ⟨yu, rfl⟩, rfl⟩⟩
      have hny_eq : n.1 * nx * n.1⁻¹ = ny := Subtype.ext (hhy_eq.symm.trans (congr_arg ι (Subtype.ext hhy)))
      have hmul_eq : ∀ z : SzK m, αN n.1 (c * z) = (suzukiTheta m (yu : SzK m))⁻¹ * αN n.1 z := fun z => by
        have h2 := hαN_mul n.1 nx z
        have h3 := hαN_mul (n.1 * nx * n.1⁻¹) n.1 z
        rw [mul_assoc, inv_mul_cancel, mul_one] at h3
        rw [hny_eq, hαN_M] at h3
        rw [h2, hαN_M, hθxu] at h3
        exact h3
      have hy_val : (suzukiTheta m (yu : SzK m))⁻¹ = αN n.1 c := by
        have h1 := hmul_eq 1
        rw [mul_one, n.2, mul_one] at h1; exact h1.symm
      rw [hmul_eq a, hy_val]
  let ρ : NPH₁ →* (SzK m ≃+* SzK m) :=
    { toFun := fun n =>
        RingEquiv.ofBijective
          ({ toFun := αN n.1
             map_one' := n.2
             map_mul' := hαN_ring n
             map_zero' := by
               have := hαN_add n.1 0 0; rw [add_zero] at this
               linear_combination -this
             map_add' := hαN_add n.1 } : SzK m →+* SzK m)
          ⟨fun a b hab => by
            have h1 := hαN_mul n.1⁻¹ n.1 a; have h2 := hαN_mul n.1⁻¹ n.1 b
            rw [inv_mul_cancel, hαN_one] at h1 h2
            change αN n.1 a = αN n.1 b at hab
            rw [h1, h2]; exact congr_arg (αN n.1⁻¹) hab,
           fun a => ⟨αN n.1⁻¹ a, by have h1 := hαN_mul n.1 n.1⁻¹ a; rw [mul_inv_cancel, hαN_one] at h1; exact h1.symm⟩⟩
      map_one' := RingEquiv.ext fun x => hαN_one x
      map_mul' := fun a b => RingEquiv.ext fun x => hαN_mul a.1 b.1 x }
  -- Step 4: ρ is INJECTIVE!
  have hρ_inj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]; intro n hn
    have hα_id : ∀ a : SzK m, αN n.1 a = a := fun a => congr_fun (congr_arg DFunLike.coe hn) a
    -- (a) n centralizes HG (since HG acts faithfully on P / Z(P))!
    have hn_cent_H : ∀ x : (SzK m)ˣ, n.1.1 * ι ⟨szM m x, szM_mem m x⟩ * n.1.1⁻¹ = ι ⟨szM m x, szM_mem m x⟩ := by
      intro x
      have hconj := (Subgroup.mem_normalizer_iff.mp n.1.2.2 (ι ⟨szM m x, szM_mem m x⟩)).mp
        ⟨⟨szM m x, szM_mem m x⟩, ⟨x, rfl⟩, rfl⟩
      rcases hconj with ⟨hy, ⟨y, hhy⟩, hhy_eq⟩
      let nx : NPH := ⟨ι ⟨szM m x, szM_mem m x⟩, hHG_le_NPH ⟨⟨szM m x, szM_mem m x⟩, ⟨x, rfl⟩, rfl⟩⟩
      let ny : NPH := ⟨ι ⟨szM m y, szM_mem m y⟩, hHG_le_NPH ⟨⟨szM m y, szM_mem m y⟩, ⟨y, rfl⟩, rfl⟩⟩
      have hny_eq : n.1 * nx * n.1⁻¹ = ny := Subtype.ext (hhy_eq.symm.trans (congr_arg ι (Subtype.ext hhy)))
      have h1 := hαN_mul (n.1 * nx * n.1⁻¹) n.1 1
      have hL : (n.1 * nx * n.1⁻¹) * n.1 = n.1 * nx := by group
      rw [hL, hαN_mul, hα_id, hαN_M] at h1
      rw [hny_eq, hα_id, hαN_M] at h1
      simp only [mul_one] at h1
      have hxy : x = y := Units.ext (szTheta_injective m (inv_injective h1))
      rw [← hhy_eq]; congr 1; exact Subtype.ext (hhy.trans (by rw [hxy]))
    -- (b) n centralizes Z(P) = [P, P], and then centralizes ALL of P (via ψ(u) = u * θ(u) * ψ(1) ⇒ ψ = 0)!
    have hn_cent_Z : ∀ b : SzK m, n.1.1 * ι ⟨szS m 0 b, szS_mem m 0 b⟩ * n.1.1⁻¹ = ι ⟨szS m 0 b, szS_mem m 0 b⟩ := by
      -- First check n fixes S(0, c * θ(a) + a * θ(c)) = [S(a, 0), S(c, 0)]!
      have hcomm_fix : ∀ a c : SzK m,
          n.1.1 * ι ⟨szS m 0 (a * suzukiTheta m c + c * suzukiTheta m a), szS_mem m _ _⟩ * n.1.1⁻¹ =
            ι ⟨szS m 0 (a * suzukiTheta m c + c * suzukiTheta m a), szS_mem m _ _⟩ := by
        intro a c
        obtain ⟨b1, h1⟩ := hαN_spec n.1 a 0
        obtain ⟨b2, h2⟩ := hαN_spec n.1 c 0
        rw [hα_id] at h1 h2
        have hbr : ∀ d1 d2 : SzK m,
            szS m a d1 * szS m c d2 * (szS m a d1)⁻¹ * (szS m c d2)⁻¹ =
              szS m 0 (a * suzukiTheta m c + c * suzukiTheta m a) := fun d1 d2 => by
          rw [szS_inv, szS_inv, szS_mul, szS_mul, szS_mul]
          congr 1
          · linear_combination (a + c) * szK_two_eq_zero m
          · simp only [szTheta_add]
            linear_combination (d1 + d2 + a * suzukiTheta m a + c * suzukiTheta m c +
              c * suzukiTheta m a) * szK_two_eq_zero m
        have hS1 : (⟨szS m 0 (a * suzukiTheta m c + c * suzukiTheta m a), szS_mem m _ _⟩ : SuzukiGroup m) =
            ⟨szS m a 0, szS_mem m a 0⟩ * ⟨szS m c 0, szS_mem m c 0⟩ *
            (⟨szS m a 0, szS_mem m a 0⟩)⁻¹ * (⟨szS m c 0, szS_mem m c 0⟩)⁻¹ := Subtype.ext (hbr 0 0).symm
        have hS1_ι : ι ⟨szS m 0 (a * suzukiTheta m c + c * suzukiTheta m a), szS_mem m _ _⟩ =
            ι ⟨szS m a 0, szS_mem m a 0⟩ * ι ⟨szS m c 0, szS_mem m c 0⟩ *
            (ι ⟨szS m a 0, szS_mem m a 0⟩)⁻¹ * (ι ⟨szS m c 0, szS_mem m c 0⟩)⁻¹ := by
          rw [hS1, map_mul, map_mul, map_mul, map_inv, map_inv]
        rw [hS1_ι]
        calc n.1.1 * (ι ⟨szS m a 0, szS_mem m a 0⟩ * ι ⟨szS m c 0, szS_mem m c 0⟩ *
              (ι ⟨szS m a 0, szS_mem m a 0⟩)⁻¹ * (ι ⟨szS m c 0, szS_mem m c 0⟩)⁻¹) * n.1.1⁻¹
            = (n.1.1 * ι ⟨szS m a 0, szS_mem m a 0⟩ * n.1.1⁻¹) *
              (n.1.1 * ι ⟨szS m c 0, szS_mem m c 0⟩ * n.1.1⁻¹) *
              (n.1.1 * ι ⟨szS m a 0, szS_mem m a 0⟩ * n.1.1⁻¹)⁻¹ *
              (n.1.1 * ι ⟨szS m c 0, szS_mem m c 0⟩ * n.1.1⁻¹)⁻¹ := by group
          _ = ι ⟨szS m a b1, szS_mem m _ _⟩ * ι ⟨szS m c b2, szS_mem m _ _⟩ *
              (ι ⟨szS m a b1, szS_mem m _ _⟩)⁻¹ * (ι ⟨szS m c b2, szS_mem m _ _⟩)⁻¹ := by rw [h1, h2]
          _ = ι ⟨szS m 0 (a * suzukiTheta m c + c * suzukiTheta m a), szS_mem m _ _⟩ := by
              rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
              congr 1; exact Subtype.ext (hbr b1 b2)
          _ = ι ⟨szS m a 0, szS_mem m a 0⟩ * ι ⟨szS m c 0, szS_mem m c 0⟩ *
              (ι ⟨szS m a 0, szS_mem m a 0⟩)⁻¹ * (ι ⟨szS m c 0, szS_mem m c 0⟩)⁻¹ := hS1_ι
      -- Pick any c ∉ {0, 1}: then z0 := c + θ(c) ≠ 0 is fixed, and conjugating by H scales z0 by all of (SzK m)ˣ!
      have hex_c : ∃ c : SzK m, c ≠ 0 ∧ c ≠ 1 := by
        by_contra hall; push Not at hall
        have hle : Nat.card (SzK m) ≤ 2 := by
          let f : SzK m → Bool := fun u => decide (u = 0)
          have hinj : Function.Injective f := fun u v huv => by
            by_cases hu : u = 0 <;> by_cases hv : v = 0
            · rw [hu, hv]
            · simp [f, hu, hv] at huv
            · simp [f, hu, hv] at huv
            · rw [hall u hu, hall v hv]
          exact (Nat.card_le_card_of_injective f hinj).trans (by simp)
        rw [szK_card m] at hle; omega
      rcases hex_c with ⟨c0, hc0_0, hc0_1⟩
      have hz0_ne : c0 + suzukiTheta m c0 ≠ 0 := fun h0 => by
        have hθ : suzukiTheta m c0 = c0 := by linear_combination h0 - c0 * szK_two_eq_zero m
        have hsq : c0 ^ 2 = c0 := by rw [← szTheta_theta m c0, hθ, hθ]
        have hfac : c0 * (c0 + 1) = 0 := by linear_combination hsq + c0 * szK_two_eq_zero m
        rcases mul_eq_zero.mp hfac with h | h
        · exact hc0_0 h
        · exact hc0_1 (by linear_combination h - szK_two_eq_zero m)
      have hz0_fix : n.1.1 * ι ⟨szS m 0 (c0 + suzukiTheta m c0), szS_mem m _ _⟩ * n.1.1⁻¹ =
          ι ⟨szS m 0 (c0 + suzukiTheta m c0), szS_mem m _ _⟩ := by
        simpa [szTheta_one, one_mul, mul_one, add_comm] using hcomm_fix 1 c0
      intro b
      by_cases hb0 : b = 0
      · subst hb0; rw [show (⟨szS m 0 0, szS_mem m 0 0⟩ : SuzukiGroup m) = 1 from Subtype.ext (szS_one m), map_one]; group
      · -- Solve (x^2 * θ x)⁻¹ * z0 = b, i.e., x^2 * θ x = z0 / b!
        -- Wait: for u := z0 / b ≠ 0, what x satisfies x^2 * θ x = u?
        -- Let v := θ u / u (so v * θ v = u), and let x := θ v / v? No, check:
        -- Wait: (x^2 * θ x) = x * (x * θ x)! Apply θ: θ(x^2 * θ x) = θ(x)^2 * x^2 = (x * θ x)^2!
        -- So we want (x * θ x)^2 = θ u, i.e., x * θ x = θ⁻¹(θ u) = ... wait: in char 2, y^2 = θ u ⇔ y = θ⁻¹(u)?
        -- Check y = (θ (θ u))? No, (u ^ (2^m)) ^ 2 = u ^ (2^(m+1)) = θ u!!
        -- Set y := u ^ (2 ^ m) ≠ 0: then y ^ 2 = θ u, and set x := θ y / y: then x * θ x = y,
        -- and θ(x^2 * θ x) = (x * θ x)^2 = y^2 = θ u ⇒ x^2 * θ x = u!!
        let u : SzK m := (c0 + suzukiTheta m c0) / b
        have hu_ne : u ≠ 0 := div_ne_zero hz0_ne hb0
        let y : SzK m := u ^ (2 ^ m)
        have hy_ne : y ≠ 0 := pow_ne_zero _ hu_ne
        have hy_sq : y ^ 2 = suzukiTheta m u := by
          dsimp only [y, suzukiTheta]; rw [← pow_mul, ← pow_succ]
        have hθy_ne : suzukiTheta m y ≠ 0 := by rwa [ne_eq, szTheta_eq_zero_iff]
        let xu : (SzK m)ˣ := Units.mk0 (suzukiTheta m y / y) (div_ne_zero hθy_ne hy_ne)
        have hxu_eq : (xu : SzK m) ^ 2 * suzukiTheta m (xu : SzK m) = u := by
          apply szTheta_injective m
          have hxθ : (xu : SzK m) * suzukiTheta m (xu : SzK m) = y := by
            change (suzukiTheta m y / y) * suzukiTheta m (suzukiTheta m y / y) = y
            rw [szTheta_div, szTheta_theta]; field_simp [hy_ne, hθy_ne]
          rw [szTheta_mul, show suzukiTheta m ((xu : SzK m) ^ 2) = (suzukiTheta m (xu : SzK m)) ^ 2 by simp [sq, szTheta_mul],
            szTheta_theta, show (suzukiTheta m (xu : SzK m)) ^ 2 * (xu : SzK m) ^ 2 = ((xu : SzK m) * suzukiTheta m (xu : SzK m)) ^ 2 by ring,
            hxθ, hy_sq]
        have hSb : (⟨szS m 0 b, szS_mem m 0 b⟩ : SuzukiGroup m) =
            ⟨szM m xu, szM_mem m xu⟩ * ⟨szS m 0 (c0 + suzukiTheta m c0), szS_mem m _ _⟩ * (⟨szM m xu, szM_mem m xu⟩)⁻¹ := by
          apply Subtype.ext; change szS m 0 b = szM m xu * szS m 0 (c0 + suzukiTheta m c0) * (szM m xu)⁻¹
          rw [szM_conj_S, mul_zero, hxu_eq]; dsimp only [u]; congr 1; field_simp [hz0_ne, hb0]
        rw [hSb, map_mul, map_mul, map_inv]
        calc n.1.1 * (ι ⟨szM m xu, szM_mem m xu⟩ * ι ⟨szS m 0 (c0 + suzukiTheta m c0), szS_mem m _ _⟩ *
              (ι ⟨szM m xu, szM_mem m xu⟩)⁻¹) * n.1.1⁻¹
            = (n.1.1 * ι ⟨szM m xu, szM_mem m xu⟩ * n.1.1⁻¹) *
              (n.1.1 * ι ⟨szS m 0 (c0 + suzukiTheta m c0), szS_mem m _ _⟩ * n.1.1⁻¹) *
              (n.1.1 * ι ⟨szM m xu, szM_mem m xu⟩ * n.1.1⁻¹)⁻¹ := by group
          _ = ι ⟨szM m xu, szM_mem m xu⟩ * ι ⟨szS m 0 (c0 + suzukiTheta m c0), szS_mem m _ _⟩ *
              (ι ⟨szM m xu, szM_mem m xu⟩)⁻¹ := by rw [hn_cent_H xu, hz0_fix]
    have hn_cent_P : ∀ a b : SzK m, n.1.1 * ι ⟨szS m a b, szS_mem m a b⟩ * n.1.1⁻¹ = ι ⟨szS m a b, szS_mem m a b⟩ := by
      let ψ : SzK m → SzK m := fun a => (hαN_spec n.1 a 0).choose
      have hψ_spec : ∀ a : SzK m, n.1.1 * ι ⟨szS m a 0, szS_mem m a 0⟩ * n.1.1⁻¹ =
          ι ⟨szS m a (ψ a), szS_mem m a (ψ a)⟩ := fun a => by
        have h : n.1.1 * ι ⟨szS m a 0, szS_mem m a 0⟩ * n.1.1⁻¹ =
            ι ⟨szS m (αN n.1 a) (ψ a), szS_mem m (αN n.1 a) (ψ a)⟩ := (hαN_spec n.1 a 0).choose_spec
        rwa [hα_id a] at h
      have hψ_add : ∀ a c : SzK m, ψ (a + c) = ψ a + ψ c := fun a c => by
        have hsplit : (⟨szS m (a + c) 0, szS_mem m _ _⟩ : SuzukiGroup m) =
            ⟨szS m a 0, szS_mem m a 0⟩ * ⟨szS m c 0, szS_mem m c 0⟩ *
            ⟨szS m 0 (c * suzukiTheta m a), szS_mem m _ _⟩ := Subtype.ext (by
          change szS m (a + c) 0 = szS m a 0 * szS m c 0 * szS m 0 (c * suzukiTheta m a)
          rw [szS_mul, szS_mul, add_zero, zero_add, zero_add, zero_mul, add_zero, szK_add_self])
        let Sa : SuzukiGroup m := ⟨szS m a (ψ a), szS_mem m a (ψ a)⟩
        let Sc : SuzukiGroup m := ⟨szS m c (ψ c), szS_mem m c (ψ c)⟩
        let S0 : SuzukiGroup m := ⟨szS m 0 (c * suzukiTheta m a), szS_mem m 0 (c * suzukiTheta m a)⟩
        have hL_eq : n.1.1 * ι ⟨szS m (a + c) 0, szS_mem m _ _⟩ * n.1.1⁻¹ =
            ι Sa * ι Sc * ι S0 := by
          rw [hsplit, map_mul, map_mul]
          have h1 := hψ_spec a; have h2 := hψ_spec c; have h3 := hn_cent_Z (c * suzukiTheta m a)
          calc n.1.1 * (ι ⟨szS m a 0, szS_mem m a 0⟩ * ι ⟨szS m c 0, szS_mem m c 0⟩ *
                ι S0) * n.1.1⁻¹
              = (n.1.1 * ι ⟨szS m a 0, szS_mem m a 0⟩ * n.1.1⁻¹) *
                (n.1.1 * ι ⟨szS m c 0, szS_mem m c 0⟩ * n.1.1⁻¹) *
                (n.1.1 * ι S0 * n.1.1⁻¹) := by group
            _ = ι Sa * ι Sc * ι S0 := by rw [h1, h2, h3]
        have hR_eq : ι Sa * ι Sc * ι S0 =
            ι ⟨szS m (a + c) (ψ a + ψ c), szS_mem m (a + c) (ψ a + ψ c)⟩ := by
          have hmul : Sa * Sc * S0 = ⟨szS m (a + c) (ψ a + ψ c), szS_mem m (a + c) (ψ a + ψ c)⟩ := by
            apply Subtype.ext
            change szS m a (ψ a) * szS m c (ψ c) * szS m 0 (c * suzukiTheta m a) = szS m (a + c) (ψ a + ψ c)
            rw [szS_mul, szS_mul, add_zero, zero_mul, add_zero]
            congr 1; linear_combination (c * suzukiTheta m a) * szK_two_eq_zero m
          rw [← map_mul, ← map_mul, hmul]
        exact (szS_inj m (congr_arg Subtype.val (hι_inj ((hψ_spec (a + c)).symm.trans (hL_eq.trans hR_eq))))).2
      have hψ_scale : ∀ u : SzK m, ψ u = u * suzukiTheta m u * ψ 1 := fun u => by
        by_cases hu : u = 0
        · subst hu; have := hψ_add 0 0; rw [add_zero] at this
          linear_combination -this
        · obtain ⟨x0, hx0⟩ := (szTheta_bijective m).2 u⁻¹
          have hx0_ne : x0 ≠ 0 := fun h => inv_ne_zero hu (by rw [← hx0, h, szTheta_zero])
          let xu : (SzK m)ˣ := Units.mk0 x0 hx0_ne
          have hθxu : (suzukiTheta m (xu : SzK m))⁻¹ = u := by change (suzukiTheta m x0)⁻¹ = u; rw [hx0, inv_inv]
          have hxu2 : ((xu : SzK m) ^ 2 * suzukiTheta m (xu : SzK m))⁻¹ = u * suzukiTheta m u := by
            have hx2 : ((xu : SzK m) ^ 2)⁻¹ = suzukiTheta m u := by
              rw [← hθxu, szTheta_inv, szTheta_theta]
            rw [mul_inv, hx2, hθxu, mul_comm]
          have hSu : (⟨szS m u 0, szS_mem m u 0⟩ : SuzukiGroup m) =
              ⟨szM m xu, szM_mem m xu⟩ * ⟨szS m 1 0, szS_mem m 1 0⟩ * (⟨szM m xu, szM_mem m xu⟩)⁻¹ := by
            apply Subtype.ext; change szS m u 0 = szM m xu * szS m 1 0 * (szM m xu)⁻¹
            rw [szM_conj_S, hθxu, mul_one, mul_zero]
          have heq : ι ⟨szS m u (ψ u), szS_mem m _ _⟩ =
              ι ⟨szS m u (u * suzukiTheta m u * ψ 1), szS_mem m _ _⟩ := by
            rw [← hψ_spec u, hSu, map_mul, map_mul, map_inv]
            calc n.1.1 * (ι ⟨szM m xu, szM_mem m xu⟩ * ι ⟨szS m 1 0, szS_mem m 1 0⟩ *
                  (ι ⟨szM m xu, szM_mem m xu⟩)⁻¹) * n.1.1⁻¹
                = (n.1.1 * ι ⟨szM m xu, szM_mem m xu⟩ * n.1.1⁻¹) *
                  (n.1.1 * ι ⟨szS m 1 0, szS_mem m 1 0⟩ * n.1.1⁻¹) *
                  (n.1.1 * ι ⟨szM m xu, szM_mem m xu⟩ * n.1.1⁻¹)⁻¹ := by group
              _ = ι ⟨szM m xu, szM_mem m xu⟩ * ι ⟨szS m 1 (ψ 1), szS_mem m _ _⟩ *
                  (ι ⟨szM m xu, szM_mem m xu⟩)⁻¹ := by rw [hn_cent_H xu, hψ_spec 1]
              _ = _ := by
                  rw [← map_inv, ← map_mul, ← map_mul]; congr 1; apply Subtype.ext
                  change szM m xu * szS m 1 (ψ 1) * (szM m xu)⁻¹ = _
                  rw [szM_conj_S, hθxu, mul_one, hxu2]
          exact (szS_inj m (congr_arg Subtype.val (hι_inj heq))).2
      have hψ1_zero : ψ 1 = 0 := by
        have hex_v : ∃ v : SzK m, v ≠ 0 ∧ v ≠ 1 := by
          by_contra hall; push Not at hall
          have hle : Nat.card (SzK m) ≤ 2 := by
            let f : SzK m → Bool := fun u => decide (u = 0)
            have hinj : Function.Injective f := fun u v huv => by
              by_cases hu : u = 0 <;> by_cases hv : v = 0
              · rw [hu, hv]
              · simp [f, hu, hv] at huv
              · simp [f, hu, hv] at huv
              · rw [hall u hu, hall v hv]
            exact (Nat.card_le_card_of_injective f hinj).trans (by simp)
          rw [szK_card m] at hle; omega
        rcases hex_v with ⟨v, hv0, hv1⟩
        have h1 := hψ_add 1 v
        rw [hψ_scale (1 + v), hψ_scale 1, hψ_scale v, szTheta_add, szTheta_one] at h1
        have h2 : (v + suzukiTheta m v) * ψ 1 = 0 := by
          linear_combination h1
        have hne : v + suzukiTheta m v ≠ 0 := fun h0 => by
          have hθ : suzukiTheta m v = v := by linear_combination h0 - v * szK_two_eq_zero m
          have hsq : v ^ 2 = v := by rw [← szTheta_theta m v, hθ, hθ]
          have hfac : v * (v + 1) = 0 := by linear_combination hsq + v * szK_two_eq_zero m
          rcases mul_eq_zero.mp hfac with h | h
          · exact hv0 h
          · exact hv1 (by linear_combination h - szK_two_eq_zero m)
        exact (mul_eq_zero.mp h2).resolve_left hne
      intro a b
      have hψa : ψ a = 0 := by rw [hψ_scale a, hψ1_zero, mul_zero]
      have hsplit : (⟨szS m a b, szS_mem m a b⟩ : SuzukiGroup m) =
          ⟨szS m a 0, szS_mem m a 0⟩ * ⟨szS m 0 b, szS_mem m 0 b⟩ := Subtype.ext (by
        change szS m a b = szS m a 0 * szS m 0 b; rw [szS_mul, add_zero, zero_add, zero_mul, add_zero])
      rw [hsplit, map_mul]
      calc n.1.1 * (ι ⟨szS m a 0, szS_mem m a 0⟩ * ι ⟨szS m 0 b, szS_mem m 0 b⟩) * n.1.1⁻¹
          = (n.1.1 * ι ⟨szS m a 0, szS_mem m a 0⟩ * n.1.1⁻¹) *
            (n.1.1 * ι ⟨szS m 0 b, szS_mem m 0 b⟩ * n.1.1⁻¹) := by group
        _ = ι ⟨szS m a 0, szS_mem m a 0⟩ * ι ⟨szS m 0 b, szS_mem m 0 b⟩ := by rw [hψ_spec a, hψa, hn_cent_Z b]
    -- (c) n fixes T via N_S(H) = H ∪ H*T and Bruhat identity T*S(1,0)*T = S(0,1)*T*S(1,0)!
    have hn_cent_T : n.1.1 * ι ⟨szT m, szT_mem m⟩ * n.1.1⁻¹ = ι ⟨szT m, szT_mem m⟩ := by
      have hS_mem : n.1.1 * ι ⟨szT m, szT_mem m⟩ * n.1.1⁻¹ ∈ S :=
        hAS.1.conj_mem _ (eS.symm ⟨szT m, szT_mem m⟩).2 n.1.1
      let w : SuzukiGroup m := eS ⟨n.1.1 * ι ⟨szT m, szT_mem m⟩ * n.1.1⁻¹, hS_mem⟩
      have hw_eq : ι w = n.1.1 * ι ⟨szT m, szT_mem m⟩ * n.1.1⁻¹ := by simp [ι, w]
      -- w inverts every M(x) (since T inverts M(x) and n centralizes H)!
      have hw_invM : ∀ x : (SzK m)ˣ, w.1 * szM m x * w.1⁻¹ = szM m x⁻¹ := fun x => by
        have h1 : w * ⟨szM m x, szM_mem m x⟩ * w⁻¹ = ⟨szM m x⁻¹, szM_mem m x⁻¹⟩ := hι_inj (by
          rw [map_mul, map_mul, map_inv, hw_eq]
          have hT := congr_arg ι (show (⟨szT m, szT_mem m⟩ : SuzukiGroup m) * ⟨szM m x, szM_mem m x⟩ *
            (⟨szT m, szT_mem m⟩)⁻¹ = ⟨szM m x⁻¹, szM_mem m x⁻¹⟩ from
              Subtype.ext (by change szT m * szM m x * (szT m)⁻¹ = _; rw [szT_inv, szT_conj_M]))
          calc (n.1.1 * ι ⟨szT m, szT_mem m⟩ * n.1.1⁻¹) * ι ⟨szM m x, szM_mem m x⟩ *
                (n.1.1 * ι ⟨szT m, szT_mem m⟩ * n.1.1⁻¹)⁻¹
              = n.1.1 * ι ⟨szT m, szT_mem m⟩ * (n.1.1⁻¹ * ι ⟨szM m x, szM_mem m x⟩ * n.1.1) *
                (ι ⟨szT m, szT_mem m⟩)⁻¹ * n.1.1⁻¹ := by group
            _ = n.1.1 * (ι ⟨szT m, szT_mem m⟩ * ι ⟨szM m x, szM_mem m x⟩ * (ι ⟨szT m, szT_mem m⟩)⁻¹) * n.1.1⁻¹ := by
                have hinvH : n.1.1⁻¹ * ι ⟨szM m x, szM_mem m x⟩ * n.1.1 = ι ⟨szM m x, szM_mem m x⟩ := by
                  calc n.1.1⁻¹ * ι ⟨szM m x, szM_mem m x⟩ * n.1.1
                      = n.1.1⁻¹ * (n.1.1 * ι ⟨szM m x, szM_mem m x⟩ * n.1.1⁻¹) * n.1.1 := by rw [hn_cent_H x]
                    _ = ι ⟨szM m x, szM_mem m x⟩ := by group
                rw [hinvH]; group
            _ = n.1.1 * ι ⟨szM m x⁻¹, szM_mem m x⁻¹⟩ * n.1.1⁻¹ := by rw [← map_inv, ← map_mul, ← map_mul, hT]
            _ = ι ⟨szM m x⁻¹, szM_mem m x⁻¹⟩ := hn_cent_H x⁻¹)
        exact congr_arg Subtype.val h1
      -- Pick μ ≠ 1 in (SzK m)ˣ: w cannot be in B (since B/P ≅ H is abelian and μ ≠ μ⁻¹), so w ∈ B*T*P!
      have hH_nt : Nontrivial (SzK m)ˣ := Finite.one_lt_card_iff_nontrivial.mp (by
        let _ : Fintype (SzK m) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, szK_card m]; omega)
      obtain ⟨lam, hlam_ne1⟩ := exists_ne (1 : (SzK m)ˣ)
      have hlam_ne_inv : lam ≠ lam⁻¹ := fun h => by
        have hsq : (lam : SzK m) ^ 2 = 1 := by
          have : lam * lam = 1 := by conv_rhs => rw [← mul_inv_cancel lam, ← h]
          simpa [sq] using congr_arg Units.val this
        have h0 : ((lam : SzK m) + 1) ^ 2 = 0 := by linear_combination hsq + ((lam : SzK m) + 1) * szK_two_eq_zero m
        exact hlam_ne1 (Units.ext (by rw [Units.val_one]; linear_combination eq_zero_of_pow_eq_zero h0 - szK_two_eq_zero m))
      -- Show w = M(μ) * T for some μ!
      have hw_MT : ∃ μ : (SzK m)ˣ, w.1 = szM m μ * szT m := by
        rcases sz_bruhat_mem m w with ⟨a, b, x, hwB⟩ | ⟨b0, c, d, hwBTP⟩
        · exfalso
          have h1 := hw_invM lam; rw [hwB] at h1
          have h2 : szS m a b * szM m x * szM m lam = szM m lam⁻¹ * (szS m a b * szM m x) := by
            calc szS m a b * szM m x * szM m lam = (szS m a b * szM m x * szM m lam * (szS m a b * szM m x)⁻¹) * (szS m a b * szM m x) := by group
              _ = szM m lam⁻¹ * (szS m a b * szM m x) := by rw [h1]
          have hswap : szM m lam⁻¹ * szS m a b = (szM m lam⁻¹ * szS m a b * (szM m lam⁻¹)⁻¹) * szM m lam⁻¹ := by group
          rw [szM_conj_S] at hswap
          rw [mul_assoc, szM_mul, ← mul_assoc, hswap, mul_assoc, szM_mul] at h2
          have hx := (szB_inj m h2).2.2
          rw [mul_comm lam⁻¹ x] at hx
          exact hlam_ne_inv (mul_left_cancel hx)
        · rcases b0.2 with ⟨a, b, μ, hb0⟩
          rw [hb0] at hwBTP
          have h1 := hw_invM lam; rw [hwBTP] at h1
          have h2 : szS m a b * szM m μ * szT m * szS m c d * szM m lam =
              szM m lam⁻¹ * (szS m a b * szM m μ * szT m * szS m c d) := by
            calc _ = (szS m a b * szM m μ * szT m * szS m c d * szM m lam *
                  (szS m a b * szM m μ * szT m * szS m c d)⁻¹) * (szS m a b * szM m μ * szT m * szS m c d) := by group
              _ = _ := by rw [h1]
          have hswapS : szS m c d * szM m lam =
              szM m lam * szS m ((suzukiTheta m ((lam⁻¹ : (SzK m)ˣ) : SzK m))⁻¹ * c)
                (((((lam⁻¹ : (SzK m)ˣ) : SzK m) ^ 2 * suzukiTheta m ((lam⁻¹ : (SzK m)ˣ) : SzK m))⁻¹) * d) := by
            have hconj := szM_conj_S m lam⁻¹ c d; rw [szM_inv, inv_inv] at hconj
            calc szS m c d * szM m lam = szM m lam * (szM m lam⁻¹ * szS m c d * szM m lam) := by
                  rw [← mul_assoc, ← mul_assoc, szM_mul, mul_inv_cancel, szM_one, one_mul]
              _ = _ := by rw [hconj]
          have hswapT : szT m * szM m lam = szM m lam⁻¹ * szT m := by
            calc szT m * szM m lam = (szT m * szM m lam * szT m) * szT m := by rw [mul_assoc, szT_sq, mul_one]
              _ = szM m lam⁻¹ * szT m := by rw [szT_conj_M]
          have hswapL : szM m lam⁻¹ * szS m a b =
              szS m ((suzukiTheta m ((lam⁻¹ : (SzK m)ˣ) : SzK m))⁻¹ * a)
                (((((lam⁻¹ : (SzK m)ˣ) : SzK m) ^ 2 * suzukiTheta m ((lam⁻¹ : (SzK m)ˣ) : SzK m))⁻¹) * b) *
                szM m lam⁻¹ := by
            calc szM m lam⁻¹ * szS m a b = (szM m lam⁻¹ * szS m a b * (szM m lam⁻¹)⁻¹) * szM m lam⁻¹ := by group
              _ = _ := by rw [szM_conj_S]
          let c' := (suzukiTheta m ((lam⁻¹ : (SzK m)ˣ) : SzK m))⁻¹ * c
          let d' := (((((lam⁻¹ : (SzK m)ˣ) : SzK m) ^ 2 * suzukiTheta m ((lam⁻¹ : (SzK m)ˣ) : SzK m))⁻¹) * d)
          let a' := (suzukiTheta m ((lam⁻¹ : (SzK m)ˣ) : SzK m))⁻¹ * a
          let b' := (((((lam⁻¹ : (SzK m)ˣ) : SzK m) ^ 2 * suzukiTheta m ((lam⁻¹ : (SzK m)ˣ) : SzK m))⁻¹) * b)
          have hL : szS m a b * szM m μ * szT m * szS m c d * szM m lam =
              szS m a b * szM m (μ * lam⁻¹) * szT m * szS m c' d' := by
            calc szS m a b * szM m μ * szT m * szS m c d * szM m lam
                = szS m a b * szM m μ * szT m * (szS m c d * szM m lam) := by simp only [mul_assoc]
              _ = szS m a b * szM m μ * (szT m * szM m lam) * szS m c' d' := by
                  rw [hswapS]; dsimp only [c', d']; simp only [mul_assoc]
              _ = szS m a b * (szM m μ * szM m lam⁻¹) * szT m * szS m c' d' := by rw [hswapT]; simp only [mul_assoc]
              _ = _ := by rw [szM_mul]
          have hR : szM m lam⁻¹ * (szS m a b * szM m μ * szT m * szS m c d) =
              szS m a' b' * szM m (lam⁻¹ * μ) * szT m * szS m c d := by
            calc szM m lam⁻¹ * (szS m a b * szM m μ * szT m * szS m c d)
                = (szM m lam⁻¹ * szS m a b) * szM m μ * szT m * szS m c d := by simp only [mul_assoc]
              _ = szS m a' b' * (szM m lam⁻¹ * szM m μ) * szT m * szS m c d := by
                  rw [hswapL]; dsimp only [a', b']; simp only [mul_assoc]
              _ = _ := by rw [szM_mul]
          rw [hL, hR] at h2
          obtain ⟨ha, hb, _, hc, hd⟩ := szBTP_inj m h2
          have hlam_inv_ne1 : lam⁻¹ ≠ 1 := fun h => hlam_ne1 (inv_eq_one.mp h)
          have hab0 : a = 0 ∧ b = 0 := szB_frobenius_centralizer m lam⁻¹ hlam_inv_ne1 a b (by
            have h1' : szM m lam⁻¹ * szS m a b * (szM m lam⁻¹)⁻¹ = szS m a b := by
              rw [szM_conj_S]; exact congr_arg₂ (szS m) ha.symm hb.symm
            calc szM m lam⁻¹ * szS m a b = (szM m lam⁻¹ * szS m a b * (szM m lam⁻¹)⁻¹) * szM m lam⁻¹ := by group
              _ = szS m a b * szM m lam⁻¹ := by rw [h1'])
          have hcd0 : c = 0 ∧ d = 0 := szB_frobenius_centralizer m lam⁻¹ hlam_inv_ne1 c d (by
            have h1' : szM m lam⁻¹ * szS m c d * (szM m lam⁻¹)⁻¹ = szS m c d := by
              rw [szM_conj_S]; exact congr_arg₂ (szS m) hc hd
            calc szM m lam⁻¹ * szS m c d = (szM m lam⁻¹ * szS m c d * (szM m lam⁻¹)⁻¹) * szM m lam⁻¹ := by group
              _ = szS m c d * szM m lam⁻¹ := by rw [h1'])
          exact ⟨μ, by rw [hwBTP, hab0.1, hab0.2, hcd0.1, hcd0.2, szS_one, one_mul, mul_one]⟩
      rcases hw_MT with ⟨μ, hw_MTeq⟩
      -- Conjugate Bruhat identity T * S(1, 0) * T = S(0, 1) * T * S(1, 0) by n ⇒ μ^2 = μ ⇒ μ = 1!
      have hbr10 : szT m * szS m 1 0 * szT m = szS m 0 1 * szT m * szS m 1 0 := by
        have h := sz_bruhat_identity m 1 0 (Or.inl one_ne_zero)
        simpa [szTheta_one, szTheta_zero, szM_one, szK_add_self] using h
      have hbr_w : w.1 * szS m 1 0 * w.1 = szS m 0 1 * w.1 * szS m 1 0 := by
        have h1 : w * ⟨szS m 1 0, szS_mem m 1 0⟩ * w =
            ⟨szS m 0 1, szS_mem m 0 1⟩ * w * ⟨szS m 1 0, szS_mem m 1 0⟩ := hι_inj (by
          rw [map_mul, map_mul, map_mul, map_mul, hw_eq]
          have hS10 := hn_cent_P 1 0; have hS01 := hn_cent_P 0 1
          have hbr_ι := congr_arg ι (Subtype.ext hbr10 :
            (⟨szT m, szT_mem m⟩ : SuzukiGroup m) * ⟨szS m 1 0, szS_mem m 1 0⟩ * ⟨szT m, szT_mem m⟩ =
            ⟨szS m 0 1, szS_mem m 0 1⟩ * ⟨szT m, szT_mem m⟩ * ⟨szS m 1 0, szS_mem m 1 0⟩)
          calc (n.1.1 * ι ⟨szT m, szT_mem m⟩ * n.1.1⁻¹) * ι ⟨szS m 1 0, szS_mem m 1 0⟩ *
                (n.1.1 * ι ⟨szT m, szT_mem m⟩ * n.1.1⁻¹)
              = (n.1.1 * ι ⟨szT m, szT_mem m⟩ * n.1.1⁻¹) *
                (n.1.1 * ι ⟨szS m 1 0, szS_mem m 1 0⟩ * n.1.1⁻¹) *
                (n.1.1 * ι ⟨szT m, szT_mem m⟩ * n.1.1⁻¹) := by rw [hS10]
            _ = n.1.1 * ι (⟨szT m, szT_mem m⟩ * ⟨szS m 1 0, szS_mem m 1 0⟩ * ⟨szT m, szT_mem m⟩) * n.1.1⁻¹ := by
                rw [map_mul, map_mul]; group
            _ = n.1.1 * ι (⟨szS m 0 1, szS_mem m 0 1⟩ * ⟨szT m, szT_mem m⟩ * ⟨szS m 1 0, szS_mem m 1 0⟩) * n.1.1⁻¹ := by
                rw [hbr_ι]
            _ = (n.1.1 * ι ⟨szS m 0 1, szS_mem m 0 1⟩ * n.1.1⁻¹) *
                (n.1.1 * ι ⟨szT m, szT_mem m⟩ * n.1.1⁻¹) *
                (n.1.1 * ι ⟨szS m 1 0, szS_mem m 1 0⟩ * n.1.1⁻¹) := by rw [map_mul, map_mul]; group
            _ = ι ⟨szS m 0 1, szS_mem m 0 1⟩ * (n.1.1 * ι ⟨szT m, szT_mem m⟩ * n.1.1⁻¹) *
                ι ⟨szS m 1 0, szS_mem m 1 0⟩ := by rw [hS01, hS10])
        exact congr_arg Subtype.val h1
      rw [hw_MTeq] at hbr_w
      have hLHS : szM m μ * szT m * szS m 1 0 * (szM m μ * szT m) =
          szS m 0 (((μ : SzK m) ^ 2 * suzukiTheta m (μ : SzK m))⁻¹ * 1) *
            szM m (μ * μ) * szT m * szS m ((suzukiTheta m (μ : SzK m))⁻¹ * 1) 0 := by
        have h1 : szM m μ * szS m 0 1 = szS m 0 (((μ : SzK m) ^ 2 * suzukiTheta m (μ : SzK m))⁻¹ * 1) * szM m μ := by
          have := szM_conj_S m μ 0 1; rw [mul_zero] at this
          calc szM m μ * szS m 0 1 = (szM m μ * szS m 0 1 * (szM m μ)⁻¹) * szM m μ := by group
            _ = _ := by rw [this]
        have h2 : szS m 1 0 * szM m μ⁻¹ = szM m μ⁻¹ * szS m ((suzukiTheta m (μ : SzK m))⁻¹ * 1) 0 := by
          have := szM_conj_S m μ 1 0; rw [mul_zero, szM_inv] at this
          calc szS m 1 0 * szM m μ⁻¹ = szM m μ⁻¹ * (szM m μ * szS m 1 0 * szM m μ⁻¹) := by
                rw [← mul_assoc, ← mul_assoc, szM_mul, inv_mul_cancel, szM_one, one_mul]
            _ = _ := by rw [this]
        have h3 : szT m * szM m μ⁻¹ = szM m μ * szT m := by
          calc szT m * szM m μ⁻¹ = (szT m * szM m μ⁻¹ * szT m) * szT m := by rw [mul_assoc, szT_sq, mul_one]
            _ = szM m μ * szT m := by rw [szT_conj_M, inv_inv]
        calc szM m μ * szT m * szS m 1 0 * (szM m μ * szT m)
            = szM m μ * (szT m * szS m 1 0 * (szT m * szT m)) * szM m μ * szT m := by
              rw [szT_sq, mul_one]; group
          _ = szM m μ * (szT m * szS m 1 0 * szT m) * (szT m * szM m μ * szT m) := by group
          _ = szM m μ * (szS m 0 1 * szT m * szS m 1 0) * szM m μ⁻¹ := by rw [hbr10, szT_conj_M]
          _ = (szM m μ * szS m 0 1) * szT m * (szS m 1 0 * szM m μ⁻¹) := by group
          _ = (szS m 0 (((μ : SzK m) ^ 2 * suzukiTheta m (μ : SzK m))⁻¹ * 1) * szM m μ) * szT m *
                (szM m μ⁻¹ * szS m ((suzukiTheta m (μ : SzK m))⁻¹ * 1) 0) := by rw [h1, h2]
          _ = szS m 0 (((μ : SzK m) ^ 2 * suzukiTheta m (μ : SzK m))⁻¹ * 1) * szM m μ * (szT m * szM m μ⁻¹) *
                szS m ((suzukiTheta m (μ : SzK m))⁻¹ * 1) 0 := by group
          _ = szS m 0 (((μ : SzK m) ^ 2 * suzukiTheta m (μ : SzK m))⁻¹ * 1) * (szM m μ * szM m μ) * szT m *
                szS m ((suzukiTheta m (μ : SzK m))⁻¹ * 1) 0 := by rw [h3]; group
          _ = _ := by rw [szM_mul]
      rw [hLHS] at hbr_w
      have hRHS : szS m 0 1 * (szM m μ * szT m) * szS m 1 0 = szS m 0 1 * szM m μ * szT m * szS m 1 0 := by group
      rw [hRHS] at hbr_w
      have hμμ : μ * μ = μ := (szBTP_inj m hbr_w).2.2.1
      have hμ1 : μ = 1 := mul_left_cancel (hμμ.trans (mul_one μ).symm)
      rw [← hw_eq]; congr 1; apply Subtype.ext; rw [hw_MTeq, hμ1, szM_one, one_mul]
    -- (d) n centralizes all generators of SuzukiGroup m, hence n ∈ C_G(S) = ⊥, hence n = 1!
    have hn_cent_S : n.1.1 ∈ Subgroup.centralizer (S : Set G) := by
      rw [Subgroup.mem_centralizer_iff]; intro s hs
      have hgen : ∀ (A : _) (hA : A ∈ SuzukiGroup m), n.1.1 * ι ⟨A, hA⟩ * n.1.1⁻¹ = ι ⟨A, hA⟩ := by
        intro A hA
        induction hA using Subgroup.closure_induction with
        | mem A hgen =>
          rcases hgen with (⟨a, b, h⟩ | ⟨x, h⟩) | h
          · have hEq : (⟨A, Subgroup.subset_closure (Or.inl (Or.inl ⟨a, b, h⟩))⟩ : SuzukiGroup m) =
                ⟨szS m a b, szS_mem m a b⟩ := Subtype.ext (Units.ext h)
            rw [hEq]; exact hn_cent_P a b
          · have hEq : (⟨A, Subgroup.subset_closure (Or.inl (Or.inr ⟨x, h⟩))⟩ : SuzukiGroup m) =
                ⟨szM m x, szM_mem m x⟩ := Subtype.ext (Units.ext h)
            rw [hEq]; exact hn_cent_H x
          · have hEq : (⟨A, Subgroup.subset_closure (Or.inr h)⟩ : SuzukiGroup m) =
                ⟨szT m, szT_mem m⟩ := Subtype.ext (Units.ext h)
            rw [hEq]; exact hn_cent_T
        | one => change n.1.1 * ι 1 * n.1.1⁻¹ = ι 1; simp
        | mul A B hA hB ihA ihB =>
          have hmul : (⟨A * B, (SuzukiGroup m).mul_mem hA hB⟩ : SuzukiGroup m) = ⟨A, hA⟩ * ⟨B, hB⟩ := rfl
          rw [hmul, map_mul]
          calc n.1.1 * (ι ⟨A, hA⟩ * ι ⟨B, hB⟩) * n.1.1⁻¹
              = (n.1.1 * ι ⟨A, hA⟩ * n.1.1⁻¹) * (n.1.1 * ι ⟨B, hB⟩ * n.1.1⁻¹) := by group
            _ = ι ⟨A, hA⟩ * ι ⟨B, hB⟩ := by rw [ihA, ihB]
        | inv A hA ihA =>
          have hinv : (⟨A⁻¹, (SuzukiGroup m).inv_mem hA⟩ : SuzukiGroup m) = (⟨A, hA⟩ : SuzukiGroup m)⁻¹ := rfl
          rw [hinv, map_inv]
          calc n.1.1 * (ι ⟨A, hA⟩)⁻¹ * n.1.1⁻¹ = (n.1.1 * ι ⟨A, hA⟩ * n.1.1⁻¹)⁻¹ := by group
            _ = (ι ⟨A, hA⟩)⁻¹ := by rw [ihA]
      have hEq : n.1.1 * s * n.1.1⁻¹ = s := by
        have hs' : ι (eS ⟨s, hs⟩) = s := by simp [ι]
        have := hgen (eS ⟨s, hs⟩).1 (eS ⟨s, hs⟩).2
        simpa [hs'] using this
      calc s * n.1.1 = (n.1.1 * s * n.1.1⁻¹) * n.1.1 := by rw [hEq]
        _ = n.1.1 * s := by group
    rw [hAS.2.2.2, Subgroup.mem_bot] at hn_cent_S
    exact Subtype.ext (Subtype.ext hn_cent_S)
  -- Step 5: Every σ ∈ (SzK m ≃+* SzK m) is a power of galoisFrobEquiv 2 (2*m+1), so |SzK m ≃+* SzK m| ∣ 2*m+1 (odd)!
  have hAut_odd : Odd (Nat.card (SzK m ≃+* SzK m)) := by
    let φ := galoisFrobEquiv 2 (2 * m + 1)
    have hφ_pow : φ ^ (2 * m + 1) = 1 := galoisFrobEquiv_pow_eq_one 2 (2 * m + 1) (by omega)
    have hsurj : ∀ σ : SzK m ≃+* SzK m, ∃ k : Fin (2 * m + 1), σ = φ ^ (k : ℕ) := by
      intro σ
      obtain ⟨ω, hω_gen⟩ := IsCyclic.exists_generator (α := (SzK m)ˣ)
      -- Use P(X) = ∏ k : Fin (2*m+1), (X - C (ω ^ (2^k))) ∈ Polynomial (SzK m)!
      let P : Polynomial (SzK m) := ∏ k : Fin (2 * m + 1), (Polynomial.X - Polynomial.C ((ω : SzK m) ^ (2 ^ k.val)))
      have hP_frob : P.map φ.toRingHom = P := by
        simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        have hshift_inj : Function.Injective (fun k : Fin (2 * m + 1) =>
            (⟨(k.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1))) := fun a b hab => Fin.ext (by
          have hv : (a.val + 1) % (2 * m + 1) = (b.val + 1) % (2 * m + 1) := congr_arg Fin.val hab
          by_cases ha : a.val + 1 < 2 * m + 1 <;> by_cases hb : b.val + 1 < 2 * m + 1
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
          · rw [Nat.mod_eq_of_lt ha, show b.val + 1 = 2 * m + 1 by omega, Nat.mod_self] at hv; omega
          · rw [show a.val + 1 = 2 * m + 1 by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
          · omega)
        let shift : Fin (2 * m + 1) ≃ Fin (2 * m + 1) :=
          Equiv.ofBijective _ ⟨hshift_inj, Finite.injective_iff_surjective.mp hshift_inj⟩
        refine Fintype.prod_equiv shift _ _ (fun k => ?_)
        congr 2
        change ((ω : SzK m) ^ (2 ^ k.val)) ^ 2 = (ω : SzK m) ^ (2 ^ ((k.val + 1) % (2 * m + 1)))
        rw [← pow_mul, ← pow_succ]
        by_cases hk : k.val + 1 < 2 * m + 1
        · rw [Nat.mod_eq_of_lt hk]
        · rw [show k.val + 1 = 2 * m + 1 by omega, Nat.mod_self, pow_zero, pow_one, szK_pow_card]
      have hP_coeff_01 : ∀ n : ℕ, P.coeff n = 0 ∨ P.coeff n = 1 := fun n => by
        have h1 : (P.coeff n) ^ 2 = P.coeff n := by
          have := congr_arg (fun Q : Polynomial (SzK m) => Q.coeff n) hP_frob
          rw [Polynomial.coeff_map] at this; exact this
        have hfac : P.coeff n * (P.coeff n + 1) = 0 := by linear_combination h1 + P.coeff n * szK_two_eq_zero m
        rcases mul_eq_zero.mp hfac with h0 | h1'
        · exact Or.inl h0
        · exact Or.inr (by linear_combination h1' - szK_two_eq_zero m)
      have hP_σ : P.map σ.toRingHom = P := by
        ext n; rw [Polynomial.coeff_map]
        rcases hP_coeff_01 n with h0 | h1
        · rw [h0, map_zero]
        · rw [h1, map_one]
      have hP_root_ω : P.eval (ω : SzK m) = 0 := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * m + 1))) (by simp)
      have hP_root_σω : P.eval (σ (ω : SzK m)) = 0 := by
        have h2 : (P.map σ.toRingHom).eval (σ (ω : SzK m)) = σ (P.eval (ω : SzK m)) := by
          rw [Polynomial.eval_map]
          change Polynomial.eval₂ (σ.toRingHom.comp (RingHom.id (SzK m))) (σ.toRingHom (ω : SzK m)) P =
            σ.toRingHom (Polynomial.eval₂ (RingHom.id (SzK m)) (ω : SzK m) P)
          exact (Polynomial.hom_eval₂ P (RingHom.id (SzK m)) σ.toRingHom (ω : SzK m)).symm
        rw [hP_σ, hP_root_ω, map_zero] at h2; exact h2
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Finset.prod_eq_zero_iff] at hP_root_σω
      rcases hP_root_σω with ⟨k, _, hk⟩
      have hσω : σ (ω : SzK m) = (ω : SzK m) ^ (2 ^ k.val) := sub_eq_zero.mp hk
      refine ⟨k, RingEquiv.ext fun x => ?_⟩
      rw [galoisFrobEquiv_pow_apply]
      by_cases hx : x = 0
      · subst hx; simp [zero_pow (pow_ne_zero _ (two_ne_zero : (2 : ℕ) ≠ 0))]
      · rcases hω_gen (Units.mk0 x hx) with ⟨t, ht⟩
        have hxt : x = (ω : SzK m) ^ t := by
          have := congr_arg Units.val ht; simpa using this.symm
        rw [hxt, map_zpow₀, hσω, ← zpow_natCast, ← zpow_mul, mul_comm ((2 ^ k.val : ℕ) : ℤ) t, zpow_mul, zpow_natCast]
    let ψ : Multiplicative (ZMod (2 * m + 1)) →* (SzK m ≃+* SzK m) :=
      { toFun := fun k => φ ^ (Multiplicative.toAdd k).val
        map_one' := by simp
        map_mul' := fun a b => by
          haveI : NeZero (2 * m + 1) := ⟨by omega⟩
          simp only [toAdd_mul, ZMod.val_add]
          rw [← pow_add]
          have hmod := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) (2 * m + 1)
          conv_rhs => rw [← hmod, pow_add, pow_mul, hφ_pow, one_pow, one_mul] }
    have hψ_surj : Function.Surjective ψ := fun σ => by
      obtain ⟨k, rfl⟩ := hsurj σ
      haveI : NeZero (2 * m + 1) := ⟨by omega⟩
      refine ⟨Multiplicative.ofAdd (k.val : ZMod (2 * m + 1)), ?_⟩
      change φ ^ ((k.val : ZMod (2 * m + 1)).val) = φ ^ k.val
      rw [ZMod.val_natCast_of_lt k.isLt]
    have hdvd : Nat.card (SzK m ≃+* SzK m) ∣ 2 * m + 1 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
        Nat.card_eq_fintype_card, Fintype.card_of_bijective Multiplicative.toAdd.bijective,
        ZMod.card] at h1
      exact ⟨Nat.card ψ.ker, h1⟩
    exact Odd.of_dvd_nat (⟨m, rfl⟩ : Odd (2 * m + 1)) hdvd
  -- Step 6: Surject NPH₁ onto G ⧸ S, so S.index ∣ Nat.card NPH₁ ∣ Nat.card (SzK m ≃+* SzK m) (odd)!
  haveI : S.Normal := hAS.1
  let π : NPH₁ →* G ⧸ S := (QuotientGroup.mk' S).comp (NPH.subtype.comp NPH₁.subtype)
  have hπ_surj : Function.Surjective π := by
    intro q0
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q0
    obtain ⟨s, hs, n, hn, rfl⟩ := hG_eq_S_NPH g
    -- Adjust n by an element of HG so that αN = 1 on 1!
    have hα1_ne : αN ⟨n, hn⟩ 1 ≠ 0 := by
      intro h0
      have h1 := hαN_mul ⟨n, hn⟩⁻¹ ⟨n, hn⟩ 1
      rw [inv_mul_cancel, hαN_one, h0] at h1
      have h0' : αN ⟨n, hn⟩⁻¹ 0 = 0 := by
        have := hαN_add ⟨n, hn⟩⁻¹ 0 0; rw [add_zero] at this
        linear_combination -this
      rw [h0'] at h1; exact one_ne_zero h1
    obtain ⟨x0, hx0⟩ := (szTheta_bijective m).2 (αN ⟨n, hn⟩ 1)
    have hx0_ne : x0 ≠ 0 := fun h => hα1_ne (by rw [← hx0, h, szTheta_zero])
    let xu : (SzK m)ˣ := Units.mk0 x0 hx0_ne
    let nx : NPH := ⟨ι ⟨szM m xu, szM_mem m xu⟩, hHG_le_NPH ⟨⟨szM m xu, szM_mem m xu⟩, ⟨xu, rfl⟩, rfl⟩⟩
    have hn1_mem : nx * ⟨n, hn⟩ ∈ NPH₁ := by
      change αN (nx * ⟨n, hn⟩) 1 = 1
      rw [hαN_mul, hαN_M]
      change (suzukiTheta m x0)⁻¹ * αN ⟨n, hn⟩ 1 = 1
      rw [hx0, inv_mul_cancel₀ hα1_ne]
    refine ⟨⟨nx * ⟨n, hn⟩, hn1_mem⟩, ?_⟩
    change (QuotientGroup.mk (nx.1 * n) : G ⧸ S) = QuotientGroup.mk (s * n)
    rw [QuotientGroup.eq]
    have : (nx.1 * n)⁻¹ * (s * n) = n⁻¹ * (nx.1⁻¹ * s) * n := by group
    rw [this]
    have hnxS : nx.1 ∈ S := (eS.symm ⟨szM m xu, szM_mem m xu⟩).2
    simpa [mul_assoc] using hAS.1.conj_mem' _ (S.mul_mem (S.inv_mem hnxS) hs) n
  have hdvd1 : S.index ∣ Nat.card NPH₁ := by
    rw [Subgroup.index_eq_card]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv] at h1
    exact ⟨Nat.card π.ker, h1⟩
  have hdvd2 : Nat.card NPH₁ ∣ Nat.card (SzK m ≃+* SzK m) := by
    have eImg : NPH₁ ≃* ρ.range := MulEquiv.ofBijective ρ.rangeRestrict
      ⟨fun a b h => hρ_inj (congr_arg Subtype.val h), ρ.rangeRestrict_surjective⟩
    rw [Nat.card_congr eImg.toEquiv]
    exact Subgroup.card_subgroup_dvd_card ρ.range
  exact hAut_odd.of_dvd_nat (hdvd1.trans hdvd2)

/-- Additive trace `Tr(x) = ∑_{i < 2m+1} x^{2^i}` on `𝔽_{2^{2m+1}}`, taking values in `{0, 1}`. -/
private def szTr (m : ℕ) (x : SzK m) : SzK m :=
  ∑ i : Fin (2 * m + 1), x ^ (2 ^ i.val)

private lemma szTr_add (m : ℕ) (x y : SzK m) : szTr m (x + y) = szTr m x + szTr m y := by
  simp only [szTr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := map_add ((galoisFrobEquiv 2 (2 * m + 1)) ^ i.val) x y
  simpa only [galoisFrobEquiv_pow_apply] using h1

private lemma szTr_sq (m : ℕ) (x : SzK m) : (szTr m x) ^ 2 = szTr m x := by
  haveI : CharP (SzK m) 2 := inferInstance
  have hpow : (szTr m x) ^ 2 = ∑ i : Fin (2 * m + 1), (x ^ (2 ^ i.val)) ^ 2 := by
    simp only [szTr]
    -- Use frobenius (SzK m) 2 = (· ^ 2) which is a RingHom!
    exact map_sum (frobenius (SzK m) 2) _ _
  rw [hpow]
  have hshift_inj : Function.Injective (fun k : Fin (2 * m + 1) => (⟨(k.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1))) := by
    intro a b hab
    have hv : (a.val + 1) % (2 * m + 1) = (b.val + 1) % (2 * m + 1) := congr_arg Fin.val hab
    apply Fin.ext
    by_cases ha : a.val + 1 < 2 * m + 1 <;> by_cases hb : b.val + 1 < 2 * m + 1
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
    · rw [Nat.mod_eq_of_lt ha, show b.val + 1 = 2 * m + 1 by omega, Nat.mod_self] at hv; omega
    · rw [show a.val + 1 = 2 * m + 1 by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
    · omega
  let shift : Fin (2 * m + 1) ≃ Fin (2 * m + 1) :=
    Equiv.ofBijective (fun k => ⟨(k.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩)
      ⟨hshift_inj, Finite.injective_iff_surjective.mp hshift_inj⟩
  refine Fintype.sum_equiv shift _ _ (fun k => ?_)
  change (x ^ (2 ^ k.val)) ^ 2 = x ^ (2 ^ ((k.val + 1) % (2 * m + 1)))
  rw [← pow_mul, ← pow_succ]
  by_cases hk : k.val + 1 < 2 * m + 1
  · rw [Nat.mod_eq_of_lt hk]
  · rw [show k.val + 1 = 2 * m + 1 by omega, Nat.mod_self, pow_zero, pow_one, szK_pow_card]

private lemma szTr_zero_or_one (m : ℕ) (x : SzK m) : szTr m x = 0 ∨ szTr m x = 1 := by
  have hfac : szTr m x * (szTr m x + 1) = 0 := by
    linear_combination szTr_sq m x + szTr m x * szK_two_eq_zero m
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linear_combination h1 - szK_two_eq_zero m)

private lemma szTr_one (m : ℕ) : szTr m 1 = 1 := by
  simp only [szTr, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; linear_combination m * szK_two_eq_zero m

private lemma szTr_theta (m : ℕ) (x : SzK m) : szTr m (suzukiTheta m x) = szTr m x := by
  have hstep : ∀ k : ℕ, szTr m (x ^ (2 ^ k)) = szTr m x := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul]
      have hsq : ∀ y : SzK m, szTr m (y ^ 2) = szTr m y := fun y => by
        haveI : CharP (SzK m) 2 := inferInstance
        have h1 : szTr m (y ^ 2) = (szTr m y) ^ 2 := by
          simp only [szTr]
          change ∑ i : Fin (2 * m + 1), (y ^ 2) ^ (2 ^ i.val) = frobenius (SzK m) 2 (∑ i : Fin (2 * m + 1), y ^ (2 ^ i.val))
          rw [map_sum (frobenius (SzK m) 2)]
          refine Finset.sum_congr rfl fun i _ => ?_
          change (y ^ 2) ^ (2 ^ i.val) = (y ^ (2 ^ i.val)) ^ 2
          rw [← pow_mul, ← pow_mul, mul_comm 2 (2 ^ i.val)]
        rw [h1, szTr_sq]
      rw [hsq, ih]
  exact hstep (m + 1)

private def szTrSign (m : ℕ) (x : SzK m) : ℂ :=
  if szTr m x = 0 then 1 else -1

private lemma szTrSign_add (m : ℕ) (x y : SzK m) :
    szTrSign m (x + y) = szTrSign m x * szTrSign m y := by
  simp only [szTrSign, szTr_add]
  rcases szTr_zero_or_one m x with hx | hx <;> rcases szTr_zero_or_one m y with hy | hy <;>
    simp [hx, hy, szK_add_self]

private lemma szTrSign_one (m : ℕ) : szTrSign m 1 = -1 := by
  simp [szTrSign, szTr_one]

private lemma szTrSign_theta (m : ℕ) (x : SzK m) : szTrSign m (suzukiTheta m x) = szTrSign m x := by
  simp [szTrSign, szTr_theta]

private lemma szTrSign_sq (m : ℕ) (x : SzK m) : szTrSign m x * szTrSign m x = 1 := by
  simp only [szTrSign]; split_ifs <;> norm_num

private lemma szTrSign_conj (m : ℕ) (x : SzK m) : starRingEnd ℂ (szTrSign m x) = szTrSign m x := by
  simp only [szTrSign]; split_ifs <;> simp

/-- Every actual character decomposes as a positive-integer linear combination of distinct irreducible characters. -/
private lemma isActualChar_eq_sum_irred {H : Type*} [Group H] [Finite H]
    {χ : H → ℂ} (hχ : IsActualChar H χ) :
    ∃ (S : Finset (H → ℂ)) (c : (H → ℂ) → ℕ),
      (∀ ψ ∈ S, IsIrredChar H ψ ∧ 0 < c ψ) ∧
      χ = ∑ ψ ∈ S, (c ψ : ℂ) • ψ := by
  have hmem : χ ∈ AddSubgroup.closure {ψ | IsIrredChar H ψ} := by
    rw [← charRing_eq_closure_isIrredChar]; exact AddSubgroup.subset_closure hχ
  have hZ : ∀ f ∈ AddSubgroup.closure {ψ | IsIrredChar H ψ},
      ∃ (S : Finset (H → ℂ)) (cZ : (H → ℂ) → ℤ),
        (∀ ψ ∈ S, IsIrredChar H ψ) ∧ f = ∑ ψ ∈ S, (cZ ψ : ℂ) • ψ := fun f hf => by
    induction hf using AddSubgroup.closure_induction with
    | mem ψ hψ => exact ⟨{ψ}, fun _ => 1, fun φ hφ => (Finset.mem_singleton.mp hφ) ▸ hψ, by simp⟩
    | zero => exact ⟨∅, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
    | add f₁ f₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨S₁, c₁, hS₁, hf₁⟩; rcases ih₂ with ⟨S₂, c₂, hS₂, hf₂⟩
      let c : (H → ℂ) → ℤ := fun ψ => (if ψ ∈ S₁ then c₁ ψ else 0) + (if ψ ∈ S₂ then c₂ ψ else 0)
      refine ⟨S₁ ∪ S₂, c, fun ψ hψ => (Finset.mem_union.mp hψ).elim (hS₁ ψ) (hS₂ ψ), ?_⟩
      rw [hf₁, hf₂]
      have h1 : ∑ ψ ∈ S₁ ∪ S₂, ((if ψ ∈ S₁ then c₁ ψ else 0 : ℤ) : ℂ) • ψ = ∑ ψ ∈ S₁, (c₁ ψ : ℂ) • ψ := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · exact Finset.sum_congr rfl fun ψ hψ => by rw [if_pos hψ]
        · intro ψ _ hnot; rw [if_neg hnot]; simp
      have h2 : ∑ ψ ∈ S₁ ∪ S₂, ((if ψ ∈ S₂ then c₂ ψ else 0 : ℤ) : ℂ) • ψ = ∑ ψ ∈ S₂, (c₂ ψ : ℂ) • ψ := by
        rw [← Finset.sum_subset Finset.subset_union_right]
        · exact Finset.sum_congr rfl fun ψ hψ => by rw [if_pos hψ]
        · intro ψ _ hnot; rw [if_neg hnot]; simp
      rw [← h1, ← h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ψ _ => by dsimp only [c]; push_cast; rw [add_smul]
    | neg f _ ih =>
      rcases ih with ⟨S₁, c₁, hS₁, hf₁⟩
      refine ⟨S₁, fun ψ => -c₁ ψ, hS₁, ?_⟩
      rw [hf₁, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ψ _ => by push_cast; rw [neg_smul]
  rcases hZ χ hmem with ⟨S, cZ, hS, hχ_eq⟩
  have hcZ_nonneg : ∀ ψ ∈ S, 0 ≤ cZ ψ := fun ψ hψ => by
    have hinner : charInner χ ψ = (cZ ψ : ℂ) := by
      rw [hχ_eq]
      have hlin : charInner (∑ φ ∈ S, (cZ φ : ℂ) • φ) ψ = ∑ φ ∈ S, (cZ φ : ℂ) * charInner φ ψ := by
        unfold charInner; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun x _ => by ring
      rw [hlin, Finset.sum_eq_single ψ]
      · rw [charInner_isIrredChar (hS ψ hψ) (hS ψ hψ), if_pos rfl, mul_one]
      · intro φ hφ hne; rw [charInner_isIrredChar (hS φ hφ) (hS ψ hψ), if_neg hne, mul_zero]
      · intro h; exact absurd hψ h
    obtain ⟨k, hk⟩ := exists_nat_charInner_of_isActualChar hχ (hS ψ hψ)
    have hEq : (cZ ψ : ℂ) = ((k : ℤ) : ℂ) := by rw [← hinner, hk]; push_cast; rfl
    have hEqZ : cZ ψ = (k : ℤ) := by exact_mod_cast hEq
    omega
  let S' : Finset (H → ℂ) := S.filter (fun ψ => 0 < (cZ ψ).toNat)
  refine ⟨S', fun ψ => (cZ ψ).toNat, fun ψ hψ => by
    rcases Finset.mem_filter.mp hψ with ⟨h1, h2⟩; exact ⟨hS ψ h1, h2⟩, ?_⟩
  rw [hχ_eq, ← Finset.sum_subset (Finset.filter_subset (fun ψ => 0 < (cZ ψ).toNat) S)]
  · refine Finset.sum_congr rfl fun ψ hψ => ?_
    have hnn := hcZ_nonneg ψ (Finset.mem_filter.mp hψ).1
    have : ((cZ ψ).toNat : ℂ) = (cZ ψ : ℂ) := by
      have h1 : ((cZ ψ).toNat : ℤ) = cZ ψ := Int.toNat_of_nonneg hnn
      exact_mod_cast h1
    rw [this]
  · intro ψ hψ hnot
    have hnn := hcZ_nonneg ψ hψ
    have h0 : (cZ ψ).toNat = 0 := by
      have := (Finset.mem_filter.not.mp hnot); push Not at this; have := this hψ; omega
    have hz : cZ ψ = 0 := by omega
    rw [hz]; simp

set_option maxHeartbeats 600000 in
/-- Helper building one explicit nonreal irreducible character `ψ_ε` of `szP m` for `ε² = -1`. -/
private lemma exists_suzuki_nonreal_irred_aux (m : ℕ) (hm : 1 ≤ m) (ε : ℂ) (hε2 : ε ^ 2 = -1) :
    ∃ ψ : szP m → ℂ, IsIrredChar (szP m) ψ ∧
      ∀ a b : SzK m,
        ψ ⟨⟨szS m a b, szS_mem m a b⟩, ⟨a, b, rfl⟩⟩ =
          if a = 0 then (2 ^ m : ℂ) * szTrSign m b
          else if a = 1 then (2 ^ m : ℂ) * ε * szTrSign m b
          else 0 := by
  set q := 2 ^ (2 * m + 1)
  have hε_ne : ε ≠ 0 := fun h => by rw [h, zero_pow two_ne_zero] at hε2; norm_num at hε2
  have hε_norm : starRingEnd ℂ ε * ε = 1 := by
    have h1 : ε = Complex.I ∨ ε = -Complex.I := by
      have hfac : (ε - Complex.I) * (ε + Complex.I) = 0 := by
        linear_combination hε2 - Complex.I_sq
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rcases h1 with rfl | rfl <;> simp [Complex.conj_I]
  -- Define the abelian subgroup A = {S(a, b) | a = 0 ∨ a = 1} ≤ szP m!
  let A : Subgroup (szP m) :=
    { carrier := {p | ∃ a b : SzK m, (a = 0 ∨ a = 1) ∧ p.1.1 = szS m a b}
      one_mem' := ⟨0, 0, Or.inl rfl, (szS_one m).symm⟩
      mul_mem' := by
        rintro p₁ p₂ ⟨a₁, b₁, ha1, h1⟩ ⟨a₂, b₂, ha2, h2⟩
        refine ⟨a₁ + a₂, b₁ + b₂ + a₂ * suzukiTheta m a₁, ?_, ?_⟩
        · rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
          · exact Or.inl (add_zero 0)
          · exact Or.inr (zero_add 1)
          · exact Or.inr (add_zero 1)
          · exact Or.inl (szK_add_self m 1)
        · change p₁.1.1 * p₂.1.1 = _; rw [h1, h2, szS_mul]
      inv_mem' := by
        rintro p ⟨a, b, ha, h⟩
        refine ⟨a, b + a * suzukiTheta m a, ha, ?_⟩
        change p.1.1⁻¹ = _; rw [h, szS_inv] }
  have hA_card : Nat.card A = 2 * q := by
    let e : (Bool × SzK m) ≃ A :=
      Equiv.ofBijective
        (fun x => ⟨⟨⟨szS m (if x.1 then 1 else 0) x.2, szS_mem m _ _⟩, ⟨_, _, rfl⟩⟩,
          ⟨if x.1 then 1 else 0, x.2, by cases x.1 <;> simp, rfl⟩⟩)
        ⟨fun x y h => by
          obtain ⟨ha, hb⟩ := szS_inj m (congr_arg (fun z : A => z.1.1.1) h)
          have h1 : x.1 = y.1 := by
            rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
            cases x1 <;> cases y1 <;> simp at ha ⊢
          exact Prod.ext h1 hb,
         fun ⟨p, a, b, ha, hp⟩ => by
          rcases ha with rfl | rfl
          · exact ⟨(false, b), Subtype.ext (Subtype.ext (Subtype.ext hp.symm))⟩
          · exact ⟨(true, b), Subtype.ext (Subtype.ext (Subtype.ext hp.symm))⟩⟩
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool, szK_card m]
  have hA_ab : IsMulCommutative A := ⟨⟨fun x y => by
    rcases x.2 with ⟨a₁, b₁, ha1, h1⟩
    rcases y.2 with ⟨a₂, b₂, ha2, h2⟩
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change x.1.1.1 * y.1.1.1 = y.1.1.1 * x.1.1.1
    rw [h1, h2, szS_mul, szS_mul, add_comm a₁ a₂]
    congr 1
    rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;>
      simp [szTheta_zero, szTheta_one, add_comm]⟩⟩
  -- Define the linear character μ : LinearChar A sending S(0, b) ↦ szTrSign b, S(1, b) ↦ ε * szTrSign b!
  let μfun : A → ℂ := fun p =>
    let a := p.2.choose
    let b := p.2.choose_spec.choose
    (if a = 0 then 1 else ε) * szTrSign m b
  have hμfun_val : ∀ (p : A) (a b : SzK m), (a = 0 ∨ a = 1) → p.1.1.1 = szS m a b →
      μfun p = (if a = 0 then 1 else ε) * szTrSign m b := by
    intro p a b _ hp
    dsimp only [μfun]
    have hspec := p.2.choose_spec.choose_spec.2
    obtain ⟨ha, hb⟩ := szS_inj m (hspec.symm.trans hp)
    rw [hb, ha]
  have hμfun_ne : ∀ p : A, μfun p ≠ 0 := fun p => by
    rcases p.2 with ⟨a, b, ha, hp⟩
    rw [hμfun_val p a b ha hp]
    refine mul_ne_zero (by split_ifs <;> [exact one_ne_zero; exact hε_ne])
      (by simp only [szTrSign]; split_ifs <;> norm_num)
  let μ : LinearChar A :=
    { toFun := fun p => Units.mk0 (μfun p) (hμfun_ne p)
      map_one' := Units.ext (by
        change μfun 1 = 1
        rw [hμfun_val 1 0 0 (Or.inl rfl) (szS_one m).symm]
        simp [szTrSign, szTr])
      map_mul' := fun x y => Units.ext (by
        rcases x.2 with ⟨a₁, b₁, ha1, h1⟩
        rcases y.2 with ⟨a₂, b₂, ha2, h2⟩
        have hxy : (x * y).1.1.1 = szS m (a₁ + a₂) (b₁ + b₂ + a₂ * suzukiTheta m a₁) := by
          change x.1.1.1 * y.1.1.1 = _; rw [h1, h2, szS_mul]
        have ha12 : a₁ + a₂ = 0 ∨ a₁ + a₂ = 1 := by
          rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
          · exact Or.inl (add_zero 0)
          · exact Or.inr (zero_add 1)
          · exact Or.inr (add_zero 1)
          · exact Or.inl (szK_add_self m 1)
        change μfun (x * y) = μfun x * μfun y
        rw [hμfun_val (x * y) _ _ ha12 hxy, hμfun_val x a₁ b₁ ha1 h1, hμfun_val y a₂ b₂ ha2 h2]
        rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
        · simp [szTheta_zero, szTrSign_add]
        · simp [szTheta_zero, szTrSign_add]; ring
        · simp [szTheta_one, szTrSign_add]; ring
        · simp [szK_add_self, szTheta_one, szTrSign_add, szTrSign_one]
          linear_combination -(szTrSign m b₁ * szTrSign m b₂) * hε2) }
  -- Compute Φ := indChar A μ.toFunC on szP m explicitly!
  let Φ : szP m → ℂ := indChar A μ.toFunC
  have hΦ_val : ∀ a b : SzK m,
      Φ ⟨⟨szS m a b, szS_mem m a b⟩, ⟨a, b, rfl⟩⟩ =
        if a = 0 then (2 ^ (2 * m) : ℂ) * szTrSign m b
        else if a = 1 then (2 ^ (2 * m) : ℂ) * ε * szTrSign m b
        else 0 := by
    intro a b
    let x : szP m := ⟨⟨szS m a b, szS_mem m a b⟩, ⟨a, b, rfl⟩⟩
    let _ : Fintype (szP m) := Fintype.ofFinite _
    let _ : Fintype A := Fintype.ofFinite _
    have hcardA : (Nat.card A : ℂ) = 2 * (2 ^ (2 * m + 1) : ℂ) := by
      rw [hA_card]; dsimp only [q]; push_cast; rfl
    have hcardP : (Nat.card (szP m) : ℂ) = (2 ^ (2 * m + 1) : ℂ) ^ 2 := by
      rw [szP_card m]; push_cast; rfl
    have hratio : (Nat.card (szP m) : ℂ) / (Nat.card A : ℂ) = (2 ^ (2 * m) : ℂ) := by
      rw [hcardP, hcardA, show (2 : ℂ) ^ (2 * m + 1) = 2 * 2 ^ (2 * m) by rw [pow_succ, mul_comm]]
      field_simp
    change (Nat.card A : ℂ)⁻¹ * ∑ g : szP m, (if h : g⁻¹ * x * g ∈ A then μ.toFunC ⟨g⁻¹ * x * g, h⟩ else 0) = _
    have hconj_val : ∀ g : szP m, ∀ c d : SzK m, g.1.1 = szS m c d →
        (g⁻¹ * x * g).1.1 = szS m a (b + a * suzukiTheta m c + c * suzukiTheta m a) := fun g c d hg => by
      change g.1.1⁻¹ * x.1.1 * g.1.1 = _
      rw [hg, szS_inv, szS_mul, szS_mul]
      congr 1
      · linear_combination c * szK_two_eq_zero m
      · rw [szTheta_add]
        linear_combination (d + c * suzukiTheta m c) * szK_two_eq_zero m
    by_cases ha0 : a = 0
    · subst ha0
      simp only [↓reduceIte]
      have hterm : ∀ g : szP m, (if h : g⁻¹ * x * g ∈ A then μ.toFunC ⟨g⁻¹ * x * g, h⟩ else 0) = szTrSign m b := fun g => by
        rcases g.2 with ⟨c, d, hg⟩
        have hc := hconj_val g c d hg
        simp only [zero_mul, szTheta_zero, mul_zero, add_zero] at hc
        have hmem : g⁻¹ * x * g ∈ A := ⟨0, b, Or.inl rfl, hc⟩
        rw [dif_pos hmem]
        change μfun ⟨g⁻¹ * x * g, hmem⟩ = _
        rw [hμfun_val _ 0 b (Or.inl rfl) hc]; simp
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      rw [← mul_assoc, ← div_eq_inv_mul, hratio]
    · by_cases ha1 : a = 1
      · subst ha1
        simp only [ha0, ↓reduceIte]
        have hterm : ∀ g : szP m, (if h : g⁻¹ * x * g ∈ A then μ.toFunC ⟨g⁻¹ * x * g, h⟩ else 0) =
            ε * szTrSign m b := fun g => by
          rcases g.2 with ⟨c, d, hg⟩
          have hc := hconj_val g c d hg
          simp only [one_mul, szTheta_one, mul_one] at hc
          have hmem : g⁻¹ * x * g ∈ A := ⟨1, b + suzukiTheta m c + c, Or.inr rfl, hc⟩
          rw [dif_pos hmem]
          change μfun ⟨g⁻¹ * x * g, hmem⟩ = _
          rw [hμfun_val _ 1 (b + suzukiTheta m c + c) (Or.inr rfl) hc, if_neg one_ne_zero,
            szTrSign_add, szTrSign_add, szTrSign_theta, mul_assoc, szTrSign_sq, mul_one]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
        rw [← mul_assoc, ← div_eq_inv_mul, hratio, mul_assoc]
      · simp only [ha0, ha1, ↓reduceIte]
        have hterm : ∀ g : szP m, (if h : g⁻¹ * x * g ∈ A then μ.toFunC ⟨g⁻¹ * x * g, h⟩ else 0) = 0 := fun g => by
          rcases g.2 with ⟨c, d, hg⟩
          have hc := hconj_val g c d hg
          have hnot : g⁻¹ * x * g ∉ A := by
            rintro ⟨a', b', ha', h'⟩
            have haeq := (szS_inj m (hc.symm.trans h')).1
            rcases ha' with rfl | rfl
            · exact ha0 haeq
            · exact ha1 haeq
          rw [dif_neg hnot]
        simp_rw [hterm, Finset.sum_const_zero, mul_zero]
  -- Compute ⟨Φ, Φ⟩_P = 2^(2*m)!
  have hΦ_inner : charInner Φ Φ = (2 ^ (2 * m) : ℂ) := by
    let _ : Fintype (szP m) := Fintype.ofFinite _
    let _ : Fintype (SzK m) := Fintype.ofFinite _
    let he : (SzK m × SzK m) ≃ szP m :=
      Equiv.ofBijective (fun p => ⟨⟨szS m p.1 p.2, szS_mem m p.1 p.2⟩, ⟨p.1, p.2, rfl⟩⟩)
        ⟨fun p₁ p₂ h => by obtain ⟨ha, hb⟩ := szS_inj m (congr_arg (fun z : szP m => z.1.1) h); exact Prod.ext ha hb,
         fun ⟨g, a, b, h⟩ => ⟨(a, b), Subtype.ext (Subtype.ext h.symm)⟩⟩
    unfold charInner
    have hsum_eq : ∑ g : szP m, Φ g * Φ g⁻¹ =
        ∑ p : SzK m × SzK m, Φ (he p) * Φ (he p)⁻¹ :=
      (Fintype.sum_equiv he (fun p => Φ (he p) * Φ (he p)⁻¹) (fun g => Φ g * Φ g⁻¹) (fun _ => rfl)).symm
    rw [hsum_eq, Fintype.sum_prod_type]
    have hhe_apply : ∀ a b : SzK m, he (a, b) = ⟨⟨szS m a b, szS_mem m a b⟩, ⟨a, b, rfl⟩⟩ := fun _ _ => rfl
    have hhe_inv : ∀ a b : SzK m, (he (a, b))⁻¹ = he (a, b + a * suzukiTheta m a) := fun a b =>
      Subtype.ext (Subtype.ext (by change (szS m a b)⁻¹ = szS m a (b + a * suzukiTheta m a); exact szS_inv m a b))
    have hinner_a : ∀ a : SzK m,
        ∑ b : SzK m, Φ (he (a, b)) * Φ (he (a, b))⁻¹ =
          if a = 0 ∨ a = 1 then (q : ℂ) * ((2 ^ (2 * m) : ℂ) ^ 2) else 0 := fun a => by
      by_cases ha0 : a = 0
      · subst ha0; simp only [true_or, ↓reduceIte]
        have ht : ∀ b : SzK m, Φ (he (0, b)) * Φ (he (0, b))⁻¹ = (2 ^ (2 * m) : ℂ) ^ 2 := fun b => by
          rw [hhe_inv, szTheta_zero, mul_zero, add_zero, hhe_apply, hΦ_val 0 b, if_pos rfl]
          calc (2 ^ (2 * m) : ℂ) * szTrSign m b * ((2 ^ (2 * m) : ℂ) * szTrSign m b)
              = (2 ^ (2 * m) : ℂ) ^ 2 * (szTrSign m b * szTrSign m b) := by ring
            _ = (2 ^ (2 * m) : ℂ) ^ 2 := by rw [szTrSign_sq, mul_one]
        simp_rw [ht, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, szK_card m, nsmul_eq_mul]; rfl
      · by_cases ha1 : a = 1
        · subst ha1; simp only [or_true, ↓reduceIte]
          have ht : ∀ b : SzK m, Φ (he (1, b)) * Φ (he (1, b))⁻¹ = (2 ^ (2 * m) : ℂ) ^ 2 := fun b => by
            rw [hhe_inv, szTheta_one, mul_one, hhe_apply, hhe_apply, hΦ_val 1 b, hΦ_val 1 (b + 1)]
            simp only [one_ne_zero, ↓reduceIte, szTrSign_add, szTrSign_one]
            calc (2 ^ (2 * m) : ℂ) * ε * szTrSign m b * ((2 ^ (2 * m) : ℂ) * ε * (szTrSign m b * -1))
                = (2 ^ (2 * m) : ℂ) ^ 2 * (-(ε ^ 2)) * (szTrSign m b * szTrSign m b) := by ring
              _ = (2 ^ (2 * m) : ℂ) ^ 2 := by rw [hε2, neg_neg, mul_one, szTrSign_sq, mul_one]
          simp_rw [ht, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, szK_card m, nsmul_eq_mul]; rfl
        · simp only [ha0, ha1, or_self, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [hhe_apply, hΦ_val a b, if_neg ha0, if_neg ha1, zero_mul]
    simp_rw [hinner_a]
    have hsum2 : ∑ a : SzK m, (if a = 0 ∨ a = 1 then (q : ℂ) * (2 ^ (2 * m) : ℂ) ^ 2 else 0) =
        2 * ((q : ℂ) * (2 ^ (2 * m) : ℂ) ^ 2) := by
      rw [← Finset.sum_filter, show (Finset.univ.filter (fun a : SzK m => a = 0 ∨ a = 1)) = {0, 1} by
        ext a; simp, Finset.sum_pair (zero_ne_one : (0 : SzK m) ≠ 1)]
      ring
    rw [hsum2, szP_card m]
    have hq_eq : (q : ℂ) = 2 * (2 ^ (2 * m) : ℂ) := by
      dsimp only [q]; push_cast; rw [pow_succ, mul_comm]
    push_cast; rw [show ((2 : ℂ) ^ (2 * m + 1)) = 2 * 2 ^ (2 * m) by rw [pow_succ, mul_comm], hq_eq]
    field_simp
  -- Decompose Φ (actual character!) into irreducibles: Φ = ∑ c_i ψ_i with c_i ∈ ℕ_{>0}!
  have hΦ_actual : IsActualChar (szP m) Φ := by
    rcases linearChar_isActualChar μ with ⟨n, ρ, hρ⟩
    dsimp only [Φ]; rw [hρ]; exact indChar_isActualChar A ρ
  -- Extract an irreducible constituent ψ of Φ with c_ψ = ψ(1)!
  obtain ⟨S, c, hS, hΦ_sum⟩ := isActualChar_eq_sum_irred hΦ_actual
  have hS_ne : S.Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
    rw [hE, Finset.sum_empty] at hΦ_sum
    have h1 := congr_fun hΦ_sum 1
    have h1_eq : (1 : szP m) = ⟨⟨szS m 0 0, szS_mem m 0 0⟩, ⟨0, 0, rfl⟩⟩ := Subtype.ext (Subtype.ext (szS_one m).symm)
    rw [h1_eq, hΦ_val 0 0] at h1
    simp [szTrSign, szTr] at h1
  -- For every ψ ∈ S: charInner Φ ψ = c ψ, and c ψ ≤ ψ 1 (by Frobenius reciprocity with A)!
  have hinner_S : ∀ ψ ∈ S, charInner Φ ψ = (c ψ : ℂ) := fun ψ hψ => by
    rw [hΦ_sum]
    have hlin : charInner (∑ χ ∈ S, (c χ : ℂ) • χ) ψ = ∑ χ ∈ S, (c χ : ℂ) * charInner χ ψ := by
      unfold charInner; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hlin, Finset.sum_eq_single ψ]
    · rw [charInner_isIrredChar (hS ψ hψ).1 (hS ψ hψ).1, if_pos rfl, mul_one]
    · intro χ hχ hne
      rw [charInner_isIrredChar (hS χ hχ).1 (hS ψ hψ).1, if_neg hne, mul_zero]
    · intro h; exact absurd hψ h
  have hΦ_inner_sum : charInner Φ Φ = ∑ ψ ∈ S, ((c ψ : ℂ) ^ 2) := by
    conv_lhs => rhs; rw [hΦ_sum]
    have hlin : charInner Φ (∑ ψ ∈ S, (c ψ : ℂ) • ψ) = ∑ ψ ∈ S, (c ψ : ℂ) * charInner Φ ψ := by
      unfold charInner; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hlin]; refine Finset.sum_congr rfl fun ψ hψ => by rw [hinner_S ψ hψ, sq]
  -- Also for each ψ ∈ S, ψ 1 is a positive natural number d_ψ with c ψ ≤ d_ψ!
  have hdeg_ge : ∀ ψ ∈ S, ∃ d : ℕ, ψ 1 = (d : ℂ) ∧ c ψ ≤ d ∧
      (c ψ = d → ∀ x : A, ψ x.1 = (d : ℂ) * μ.toFunC x) := by
    intro ψ hψ
    let _ : Fintype (LinearChar A) := Fintype.ofFinite _
    obtain ⟨d, hd_pos, hd_eq⟩ := exists_pos_nat_isIrredChar_one (hS ψ hψ).1
    -- Restrict ψ to abelian subgroup A: resChar A ψ = ∑_{ν : LinearChar A} m_ν • ν with ∑ m_ν = d and m_μ = c ψ!
    have hres_act : IsActualChar A (resChar A ψ) := by
      rcases (hS ψ hψ).1 with ⟨n, ρV, _, hρV⟩
      exact ⟨n, ρV.comp A.subtype, funext fun x => congr_fun hρV x.1⟩
    -- Decompose resChar A ψ into linear characters of A!
    have hres_decomp : ∃ m_fn : LinearChar A → ℕ,
        resChar A ψ = ∑ ν : LinearChar A, (m_fn ν : ℂ) • ν.toFunC := by
      obtain ⟨SA, cA, hSA, hres_eq⟩ := isActualChar_eq_sum_irred hres_act
      let m_fn : LinearChar A → ℕ := fun ν => if ν.toFunC ∈ SA then cA ν.toFunC else 0
      refine ⟨m_fn, ?_⟩
      rw [hres_eq]
      let fLC : LinearChar A → (A → ℂ) := fun ν => ν.toFunC
      have hfLC_inj : Function.Injective fLC := fun a b hab =>
        MonoidHom.ext fun x => Units.ext (congr_fun hab x)
      have hsub : SA ⊆ Finset.univ.image fLC := fun χ hχ => by
        obtain ⟨ν, rfl⟩ := isIrredChar_eq_linearChar_of_comm (hSA χ hχ).1
        exact Finset.mem_image.mpr ⟨ν, Finset.mem_univ ν, rfl⟩
      calc ∑ χ ∈ SA, (cA χ : ℂ) • χ
          = ∑ χ ∈ SA, ((if χ ∈ SA then cA χ else 0 : ℕ) : ℂ) • χ :=
            Finset.sum_congr rfl fun χ hχ => by rw [if_pos hχ]
        _ = ∑ χ ∈ Finset.univ.image fLC, ((if χ ∈ SA then cA χ else 0 : ℕ) : ℂ) • χ :=
            Finset.sum_subset hsub fun χ _ hnot => by rw [if_neg hnot]; simp
        _ = ∑ ν : LinearChar A, (m_fn ν : ℂ) • ν.toFunC := by
            rw [Finset.sum_image (fun a _ b _ h => hfLC_inj h)]
    rcases hres_decomp with ⟨m_fn, hm_eq⟩
    have hsum_d : ∑ ν : LinearChar A, m_fn ν = d := by
      have h1 : resChar A ψ 1 = (d : ℂ) := hd_eq
      rw [hm_eq] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LinearChar.toFunC, map_one, Units.val_one, mul_one] at h1
      exact_mod_cast h1
    have hm_μ : m_fn μ = c ψ := by
      have hψ_ring : ψ ∈ charRing (szP m) := by
        rcases (hS ψ hψ).1 with ⟨n, ρV, _, hρV⟩; exact AddSubgroup.subset_closure ⟨n, ρV, hρV⟩
      have hfrob : charInner (indChar A μ.toFunC) ψ = charInner μ.toFunC (resChar A ψ) :=
        charInner_indChar_left A μ.toFunC (charRing_conj hψ_ring)
      rw [hinner_S ψ hψ] at hfrob
      rw [hm_eq] at hfrob
      have hlin : charInner μ.toFunC (∑ ν : LinearChar A, (m_fn ν : ℂ) • ν.toFunC) = (m_fn μ : ℂ) := by
        have hlin2 : charInner μ.toFunC (∑ ν : LinearChar A, (m_fn ν : ℂ) • ν.toFunC) =
            ∑ ν : LinearChar A, (m_fn ν : ℂ) * charInner μ.toFunC ν.toFunC := by
          unfold charInner; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun x _ => by ring
        rw [hlin2, Finset.sum_eq_single μ]
        · rw [charInner_isIrredChar (linearChar_isIrredChar μ) (linearChar_isIrredChar μ), if_pos rfl, mul_one]
        · intro ν _ hne
          have hneC : μ.toFunC ≠ ν.toFunC := fun h => hne (MonoidHom.ext fun x => Units.ext (congr_fun h x)).symm
          rw [charInner_isIrredChar (linearChar_isIrredChar μ) (linearChar_isIrredChar ν), if_neg hneC, mul_zero]
        · intro h; exact absurd (Finset.mem_univ μ) h
      rw [hlin] at hfrob
      exact_mod_cast hfrob.symm
    refine ⟨d, hd_eq, by rw [← hm_μ, ← hsum_d]; exact Finset.single_le_sum (f := m_fn) (fun _ _ => Nat.zero_le _) (Finset.mem_univ μ), ?_⟩
    intro hcd x
    have hzero : ∀ ν : LinearChar A, ν ≠ μ → m_fn ν = 0 := fun ν hne => by
      have hle := Finset.add_le_sum (f := m_fn) (fun _ _ => Nat.zero_le _) (Finset.mem_univ μ) (Finset.mem_univ ν) hne.symm
      rw [hm_μ, hcd, hsum_d] at hle; omega
    have hx := congr_fun hm_eq x
    simp only [resChar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx
    rw [hx, Finset.sum_eq_single μ]
    · rw [hm_μ, hcd]
    · intro ν _ hne; rw [hzero ν hne]; simp
    · intro h; exact absurd (Finset.mem_univ μ) h
  -- Pick any ψ ∈ S! From ∑ c_χ * (d_χ - c_χ) = Φ 1 - ⟨Φ, Φ⟩ = 0, every χ ∈ S has c_χ = d_χ!
  obtain ⟨ψ, hψS⟩ := hS_ne
  have hall_eq : ∀ χ ∈ S, ∀ d : ℕ, χ 1 = (d : ℂ) → c χ = d := by
    have h1 : (∑ χ ∈ S, (c χ : ℂ) * χ 1) = (2 ^ (2 * m) : ℂ) := by
      have hΦ1 : Φ 1 = (2 ^ (2 * m) : ℂ) := by
        have h1_eq : (1 : szP m) = ⟨⟨szS m 0 0, szS_mem m 0 0⟩, ⟨0, 0, rfl⟩⟩ := Subtype.ext (Subtype.ext (szS_one m).symm)
        rw [h1_eq, hΦ_val 0 0, if_pos rfl]; simp [szTrSign, szTr]
      rw [hΦ_sum] at hΦ1
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hΦ1
    have h2 : (∑ χ ∈ S, (c χ : ℂ) ^ 2) = (2 ^ (2 * m) : ℂ) := hΦ_inner_sum.symm.trans hΦ_inner
    -- Cast to ℕ using Classical.choose from hdeg_ge!
    let d_fn : (szP m → ℂ) → ℕ := fun χ => if h : χ ∈ S then (hdeg_ge χ h).choose else 0
    have hd_eq : ∀ χ ∈ S, χ 1 = (d_fn χ : ℂ) ∧ c χ ≤ d_fn χ := fun χ hχ => by
      dsimp only [d_fn]; rw [dif_pos hχ]; exact ⟨(hdeg_ge χ hχ).choose_spec.1, (hdeg_ge χ hχ).choose_spec.2.1⟩
    have hsum_nat : ∑ χ ∈ S, c χ * d_fn χ = ∑ χ ∈ S, c χ * c χ := by
      have hC : (∑ χ ∈ S, ((c χ * d_fn χ : ℕ) : ℂ)) = ∑ χ ∈ S, ((c χ * c χ : ℕ) : ℂ) := by
        calc ∑ χ ∈ S, ((c χ * d_fn χ : ℕ) : ℂ)
            = ∑ χ ∈ S, (c χ : ℂ) * χ 1 := Finset.sum_congr rfl fun χ hχ => by rw [(hd_eq χ hχ).1]; push_cast; rfl
          _ = (2 ^ (2 * m) : ℂ) := h1
          _ = ∑ χ ∈ S, (c χ : ℂ) ^ 2 := h2.symm
          _ = ∑ χ ∈ S, ((c χ * c χ : ℕ) : ℂ) := Finset.sum_congr rfl fun χ _ => by push_cast; ring
      exact_mod_cast hC
    intro χ hχ d hd
    have hge_all : ∀ χ' ∈ S, c χ' * c χ' ≤ c χ' * d_fn χ' := fun χ' hχ' => Nat.mul_le_mul_left _ (hd_eq χ' hχ').2
    have heq_mul : c χ * d_fn χ = c χ * c χ := by
      by_contra hne
      have hlt : c χ * c χ < c χ * d_fn χ := lt_of_le_of_ne (hge_all χ hχ) (Ne.symm hne)
      have hsum_lt := Finset.sum_lt_sum hge_all ⟨χ, hχ, hlt⟩
      omega
    have hc_pos : 0 < c χ := (hS χ hχ).2
    have hd_eq_c : d_fn χ = c χ := Nat.eq_of_mul_eq_mul_left hc_pos heq_mul
    have hd_eq' : d = d_fn χ := by
      have : (d : ℂ) = (d_fn χ : ℂ) := hd.symm.trans (hd_eq χ hχ).1
      exact_mod_cast this
    omega
  obtain ⟨d, hd_eq, _, hd_res⟩ := hdeg_ge ψ hψS
  have hcd : c ψ = d := hall_eq ψ hψS d hd_eq
  have hψ_on_A : ∀ x : A, ψ x.1 = (d : ℂ) * μ.toFunC x := hd_res hcd
  -- Show ψ vanishes off A (using Z(P) acting as scalar μ(S(0, z)) = szTrSign z)!
  have hψ_off_A : ∀ a b : SzK m, a ≠ 0 → a ≠ 1 → ψ ⟨⟨szS m a b, szS_mem m a b⟩, ⟨a, b, rfl⟩⟩ = 0 := by
    intro a b ha0 ha1
    have hθa_ne0 : suzukiTheta m a ≠ 0 := by rwa [ne_eq, szTheta_eq_zero_iff]
    have hθa_ne1 : suzukiTheta m a ≠ 1 := fun h => ha1 (szTheta_injective m (h.trans (szTheta_one m).symm))
    have hcoef_ne : (suzukiTheta m a) ^ 2 + suzukiTheta m a ≠ 0 := fun h0 => by
      have hfac : suzukiTheta m a * (suzukiTheta m a + 1) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with h | h
      · exact hθa_ne0 h
      · exact hθa_ne1 (by linear_combination h - szK_two_eq_zero m)
    let u : SzK m := ((suzukiTheta m a) ^ 2 + suzukiTheta m a)⁻¹
    let c : SzK m := u ^ (2 ^ (2 * m))
    have hc_sq : c ^ 2 = u := by
      dsimp only [c]; rw [← pow_mul, ← pow_succ]; exact szK_pow_card m u
    have htr_comm : szTr m (a * suzukiTheta m c + c * suzukiTheta m a) = 1 := by
      have h1 : szTr m (a * suzukiTheta m c) = szTr m (c ^ 2 * suzukiTheta m a) := by
        rw [← szTr_theta m (a * suzukiTheta m c), szTheta_mul, szTheta_theta, mul_comm]
      have h2 : szTr m (c * suzukiTheta m a) = szTr m (c ^ 2 * (suzukiTheta m a) ^ 2) := by
        have hsq : ∀ y : SzK m, szTr m (y ^ 2) = szTr m y := fun y => by
          have h' : szTr m (y ^ 2) = (szTr m y) ^ 2 := by
            change (∑ i : Fin (2 * m + 1), (y ^ 2) ^ (2 ^ i.val)) =
              frobenius (SzK m) 2 (∑ i : Fin (2 * m + 1), y ^ (2 ^ i.val))
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            change (y ^ 2) ^ (2 ^ i.val) = (y ^ (2 ^ i.val)) ^ 2; rw [← pow_mul, ← pow_mul, mul_comm 2 (2 ^ i.val)]
          rw [h', szTr_sq]
        rw [← hsq (c * suzukiTheta m a), mul_pow]
      rw [szTr_add, h1, h2, ← szTr_add, ← mul_add, hc_sq, add_comm (suzukiTheta m a),
        inv_mul_cancel₀ hcoef_ne, szTr_one]
    rcases (hS ψ hψS).1 with ⟨n, ρV, hρ_irr, hρ_eq⟩
    let z_elt : szP m := ⟨⟨szS m 0 (a * suzukiTheta m c + c * suzukiTheta m a), szS_mem m _ _⟩, ⟨0, _, rfl⟩⟩
    have hz_memA : z_elt ∈ A := ⟨0, _, Or.inl rfl, rfl⟩
    have hz_sq : z_elt ^ 2 = 1 := by
      rw [sq]; apply Subtype.ext; apply Subtype.ext; change szS m 0 _ * szS m 0 _ = 1
      rw [szS_mul, zero_add, szTheta_zero, mul_zero, add_zero, szK_add_self, szS_one]
    have hψ_z : ψ z_elt = -(d : ℂ) := by
      rw [hψ_on_A ⟨z_elt, hz_memA⟩]
      change (d : ℂ) * μfun ⟨z_elt, hz_memA⟩ = _
      rw [hμfun_val _ 0 _ (Or.inl rfl) rfl, if_pos rfl, one_mul]
      simp only [szTrSign, htr_comm, one_ne_zero, ↓reduceIte]; ring
    have hρ_z_neg : ρV z_elt = -1 := by
      let T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := ρV z_elt
      have hT2 : T * T = 1 := by
        change ρV z_elt * ρV z_elt = 1; rw [← map_mul, ← sq, hz_sq, map_one]
      let Wpos : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (T - 1)
      let Wneg : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (T + 1)
      have hcomp : IsCompl Wpos Wneg := by
        constructor
        · rw [disjoint_iff, eq_bot_iff]; intro v ⟨h1, h2⟩
          have hv1 : T v = v := sub_eq_zero.mp h1
          have hv2 : T v = -v := eq_neg_of_add_eq_zero_left h2
          have : (2 : ℂ) • v = 0 := by rw [two_smul]; linear_combination (hv1.symm.trans hv2)
          exact (smul_eq_zero.mp this).resolve_left two_ne_zero
        · rw [codisjoint_iff, eq_top_iff]; intro v _
          have h1 : (2 : ℂ)⁻¹ • (v + T v) ∈ Wpos := by
            change (T - 1) ((2 : ℂ)⁻¹ • (v + T v)) = 0
            simp only [LinearMap.sub_apply, Module.End.one_apply, map_smul, map_add]
            have hTT : T (T v) = v := congr_arg (fun f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) => f v) hT2
            rw [hTT]; module
          have h2 : (2 : ℂ)⁻¹ • (v - T v) ∈ Wneg := by
            change (T + 1) ((2 : ℂ)⁻¹ • (v - T v)) = 0
            simp only [LinearMap.add_apply, Module.End.one_apply, map_smul, map_sub]
            have hTT : T (T v) = v := congr_arg (fun f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) => f v) hT2
            rw [hTT]; module
          have hv : v = (2 : ℂ)⁻¹ • (v + T v) + (2 : ℂ)⁻¹ • (v - T v) := by module
          rw [hv]; exact Submodule.add_mem_sup h1 h2
      have htr_T : LinearMap.trace ℂ (Fin n → ℂ) T = (Module.finrank ℂ Wpos : ℂ) - (Module.finrank ℂ Wneg : ℂ) := by
        let b1 := Module.finBasis ℂ Wpos
        let b2 := Module.finBasis ℂ Wneg
        let b := (b1.prod b2).map (Submodule.prodEquivOfIsCompl Wpos Wneg hcomp)
        rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
        simp only [Matrix.diag, Fintype.sum_sum_type]
        have hL : ∀ i, LinearMap.toMatrix b b T (Sum.inl i) (Sum.inl i) = 1 := fun i => by
          have hbi : b (Sum.inl i) = (b1 i).1 := by
            dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
            simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]; exact add_zero (b1 i).1
          have hTb : T (b (Sum.inl i)) = b (Sum.inl i) := by rw [hbi]; exact sub_eq_zero.mp (b1 i).2
          rw [LinearMap.toMatrix_apply, hTb, b.repr_self, Finsupp.single_eq_same]
        have hR : ∀ j, LinearMap.toMatrix b b T (Sum.inr j) (Sum.inr j) = -1 := fun j => by
          have hbj : b (Sum.inr j) = (b2 j).1 := by
            dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
            simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]; exact zero_add (b2 j).1
          have hTb : T (b (Sum.inr j)) = -(b (Sum.inr j)) := by rw [hbj]; exact eq_neg_of_add_eq_zero_left (b2 j).2
          rw [LinearMap.toMatrix_apply, hTb, map_neg, b.repr_self, Finsupp.neg_apply, Finsupp.single_eq_same]
        simp_rw [hL, hR]
        simp [sub_eq_add_neg]
      have htr_eq : ∀ g : szP m, ψ g = LinearMap.trace ℂ (Fin n → ℂ) (ρV g) := fun g => congr_fun hρ_eq g
      have hdim_eq : Module.finrank ℂ (Fin n → ℂ) = d := by
        have h2 : (Module.finrank ℂ (Fin n → ℂ) : ℂ) = (d : ℂ) := by
          have htr1 : ψ 1 = (Module.finrank ℂ (Fin n → ℂ) : ℂ) := by
            rw [htr_eq 1, map_one, LinearMap.trace_one]
          exact htr1.symm.trans hd_eq
        exact_mod_cast h2
      have hsum_dim : Module.finrank ℂ Wpos + Module.finrank ℂ Wneg = d := by
        have h1 := Submodule.finrank_add_eq_of_isCompl hcomp
        omega
      have hWpos0 : Module.finrank ℂ Wpos = 0 := by
        have h1 : (Module.finrank ℂ Wpos : ℂ) - (Module.finrank ℂ Wneg : ℂ) = -(d : ℂ) := by
          rw [← htr_T, ← htr_eq z_elt, hψ_z]
        have h2 : (2 * Module.finrank ℂ Wpos : ℂ) = 0 := by
          have h3 : (Module.finrank ℂ Wpos : ℂ) + (Module.finrank ℂ Wneg : ℂ) = (d : ℂ) := by exact_mod_cast hsum_dim
          linear_combination h1 + h3
        have h3 : 2 * Module.finrank ℂ Wpos = 0 := by exact_mod_cast h2
        omega
      have hWneg_top : Wneg = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      apply LinearMap.ext; intro v
      have hv : v ∈ Wneg := hWneg_top.symm ▸ trivial
      exact eq_neg_of_add_eq_zero_left hv
    let x : szP m := ⟨⟨szS m a b, szS_mem m a b⟩, ⟨a, b, rfl⟩⟩
    let g : szP m := ⟨⟨szS m c 0, szS_mem m c 0⟩, ⟨c, 0, rfl⟩⟩
    have hconj_x : g⁻¹ * x * g = x * z_elt := by
      apply Subtype.ext; apply Subtype.ext; change (szS m c 0)⁻¹ * szS m a b * szS m c 0 = szS m a b * szS m 0 _
      rw [szS_inv, szS_mul, szS_mul, szS_mul, add_zero, zero_mul, add_zero]
      congr 1
      · linear_combination c * szK_two_eq_zero m
      · rw [szTheta_add]
        linear_combination c * suzukiTheta m c * szK_two_eq_zero m
    have hψ_conj : ψ (g⁻¹ * x * g) = ψ x := by
      have h1 := charRing_conj (AddSubgroup.subset_closure ⟨n, ρV, hρ_eq⟩) x g⁻¹
      simpa [mul_assoc] using h1
    have hψ_xz : ψ (x * z_elt) = -(ψ x) := by
      have htr_eq : ∀ y : szP m, ψ y = LinearMap.trace ℂ (Fin n → ℂ) (ρV y) := fun y => congr_fun hρ_eq y
      have hneg : ρV x * (-1 : Module.End ℂ (Fin n → ℂ)) = -(ρV x) := by ext v; simp
      rw [htr_eq (x * z_elt), map_mul, hρ_z_neg, hneg, map_neg, ← htr_eq x]
    rw [hconj_x, hψ_xz] at hψ_conj
    have h2ψ : (2 : ℂ) * ψ x = 0 := by linear_combination -hψ_conj
    exact (mul_eq_zero.mp h2ψ).resolve_left two_ne_zero
  -- Compute d = 2^m from 1 = ⟨ψ, ψ⟩_P = (2*q / q^2) * d^2!
  have hd_val : d = 2 ^ m := by
    have h1 : charInner ψ ψ = 1 := by
      rw [charInner_isIrredChar (hS ψ hψS).1 (hS ψ hψS).1, if_pos rfl]
    let _ : Fintype (szP m) := Fintype.ofFinite _
    let _ : Fintype (SzK m) := Fintype.ofFinite _
    let he : (SzK m × SzK m) ≃ szP m :=
      Equiv.ofBijective (fun p => ⟨⟨szS m p.1 p.2, szS_mem m p.1 p.2⟩, ⟨p.1, p.2, rfl⟩⟩)
        ⟨fun p₁ p₂ h => by obtain ⟨ha, hb⟩ := szS_inj m (congr_arg (fun z : szP m => z.1.1) h); exact Prod.ext ha hb,
         fun ⟨g, a, b, h⟩ => ⟨(a, b), Subtype.ext (Subtype.ext h.symm)⟩⟩
    have hhe_apply : ∀ a b : SzK m, he (a, b) = ⟨⟨szS m a b, szS_mem m a b⟩, ⟨a, b, rfl⟩⟩ := fun _ _ => rfl
    have hhe_inv : ∀ a b : SzK m, (he (a, b))⁻¹ = he (a, b + a * suzukiTheta m a) := fun a b =>
      Subtype.ext (Subtype.ext (by change (szS m a b)⁻¹ = szS m a (b + a * suzukiTheta m a); exact szS_inv m a b))
    unfold charInner at h1
    have hsum_eq : ∑ g : szP m, ψ g * ψ g⁻¹ = ∑ p : SzK m × SzK m, ψ (he p) * ψ (he p)⁻¹ :=
      (Fintype.sum_equiv he (fun p => ψ (he p) * ψ (he p)⁻¹) (fun g => ψ g * ψ g⁻¹) (fun _ => rfl)).symm
    rw [hsum_eq, Fintype.sum_prod_type] at h1
    have hrow : ∀ a : SzK m,
        ∑ b : SzK m, ψ (he (a, b)) * ψ (he (a, b))⁻¹ =
          if a = 0 ∨ a = 1 then (q : ℂ) * (d : ℂ) ^ 2 else 0 := fun a => by
      by_cases ha0 : a = 0
      · subst ha0; simp only [true_or, ↓reduceIte]
        have ht : ∀ b : SzK m, ψ (he (0, b)) * ψ (he (0, b))⁻¹ = (d : ℂ) ^ 2 := fun b => by
          have hmem : he (0, b) ∈ A := ⟨0, b, Or.inl rfl, rfl⟩
          rw [hhe_inv, szTheta_zero, mul_zero, add_zero, hψ_on_A ⟨he (0, b), hmem⟩]
          change ((d : ℂ) * μfun ⟨he (0, b), hmem⟩) * ((d : ℂ) * μfun ⟨he (0, b), hmem⟩) = _
          rw [hμfun_val _ 0 b (Or.inl rfl) rfl, if_pos rfl, one_mul]
          calc (d : ℂ) * szTrSign m b * ((d : ℂ) * szTrSign m b) = (d : ℂ) ^ 2 * (szTrSign m b * szTrSign m b) := by ring
            _ = (d : ℂ) ^ 2 := by rw [szTrSign_sq, mul_one]
        simp_rw [ht, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, szK_card m, nsmul_eq_mul]; rfl
      · by_cases ha1 : a = 1
        · subst ha1; simp only [or_true, ↓reduceIte]
          have ht : ∀ b : SzK m, ψ (he (1, b)) * ψ (he (1, b))⁻¹ = (d : ℂ) ^ 2 := fun b => by
            have hmem : he (1, b) ∈ A := ⟨1, b, Or.inr rfl, rfl⟩
            have hmem1 : he (1, b + 1) ∈ A := ⟨1, b + 1, Or.inr rfl, rfl⟩
            rw [hhe_inv, szTheta_one, mul_one, hψ_on_A ⟨he (1, b), hmem⟩, hψ_on_A ⟨he (1, b + 1), hmem1⟩]
            change ((d : ℂ) * μfun ⟨he (1, b), hmem⟩) * ((d : ℂ) * μfun ⟨he (1, b + 1), hmem1⟩) = _
            rw [hμfun_val _ 1 b (Or.inr rfl) rfl, hμfun_val _ 1 (b + 1) (Or.inr rfl) rfl,
              if_neg one_ne_zero, szTrSign_add, szTrSign_one]
            calc (d : ℂ) * (ε * szTrSign m b) * ((d : ℂ) * (ε * (szTrSign m b * -1)))
                = (d : ℂ) ^ 2 * (-(ε ^ 2)) * (szTrSign m b * szTrSign m b) := by ring
              _ = (d : ℂ) ^ 2 := by rw [hε2, neg_neg, mul_one, szTrSign_sq, mul_one]
          simp_rw [ht, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, szK_card m, nsmul_eq_mul]; rfl
        · simp only [ha0, ha1, or_self, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [hhe_apply, hψ_off_A a b ha0 ha1, zero_mul]
    simp_rw [hrow] at h1
    have hsum2 : ∑ a : SzK m, (if a = 0 ∨ a = 1 then (q : ℂ) * (d : ℂ) ^ 2 else 0) =
        2 * ((q : ℂ) * (d : ℂ) ^ 2) := by
      rw [← Finset.sum_filter, show (Finset.univ.filter (fun a : SzK m => a = 0 ∨ a = 1)) = {0, 1} by
        ext a; simp, Finset.sum_pair (zero_ne_one : (0 : SzK m) ≠ 1)]
      ring
    rw [hsum2, szP_card m] at h1
    have hdsq : (d : ℂ) ^ 2 = (2 ^ (2 * m) : ℂ) := by
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
      have hq_eq : (q : ℂ) = 2 * (2 ^ (2 * m) : ℂ) := by
        dsimp only [q]; push_cast; rw [pow_succ, mul_comm]
      rw [show ((2 ^ (2 * m + 1)) ^ 2 : ℕ) = q ^ 2 from rfl] at h1
      push_cast at h1
      have h2 : (d : ℂ) ^ 2 * 2 = (q : ℂ) := by
        field_simp [hq_ne] at h1; linear_combination h1
      rw [hq_eq] at h2; linear_combination (2 : ℂ)⁻¹ * h2
    have hdsq_nat : d ^ 2 = (2 ^ m) ^ 2 := by
      have : ((d ^ 2 : ℕ) : ℂ) = (((2 ^ m) ^ 2 : ℕ) : ℂ) := by
        push_cast; rw [hdsq, ← pow_mul, mul_comm]
      exact_mod_cast this
    exact (Nat.pow_left_injective two_ne_zero) hdsq_nat
  refine ⟨ψ, (hS ψ hψS).1, fun a b => ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; simp only [↓reduceIte]
    have hmem : (⟨⟨szS m 0 b, szS_mem m 0 b⟩, ⟨0, b, rfl⟩⟩ : szP m) ∈ A := ⟨0, b, Or.inl rfl, rfl⟩
    rw [hψ_on_A ⟨_, hmem⟩, hd_val]
    push_cast
    change (2 ^ m : ℂ) * μfun ⟨_, hmem⟩ = _
    rw [hμfun_val _ 0 b (Or.inl rfl) rfl, if_pos rfl, one_mul]
  · by_cases ha1 : a = 1
    · subst ha1; simp only [ha0, ↓reduceIte]
      have hmem : (⟨⟨szS m 1 b, szS_mem m 1 b⟩, ⟨1, b, rfl⟩⟩ : szP m) ∈ A := ⟨1, b, Or.inr rfl, rfl⟩
      rw [hψ_on_A ⟨_, hmem⟩, hd_val]
      push_cast
      change (2 ^ m : ℂ) * μfun ⟨_, hmem⟩ = _
      rw [hμfun_val _ 1 b (Or.inr rfl) rfl, if_neg one_ne_zero, mul_assoc]
    · simp only [ha0, ha1, ↓reduceIte]; exact hψ_off_A a b ha0 ha1

/-- Explicit nonreal irreducible characters `ψ_pos, ψ_neg` of `szP m` (`m ≥ 1`), with
`ψ_pos (S(0, b)) = 2^m * (-1)^{Tr(b)}`, `ψ_pos (S(1, b)) = 2^m * i * (-1)^{Tr(b)}`,
`ψ_pos (S(a, b)) = 0` for `a ∉ {0, 1}`, and `ψ_neg = conj ∘ ψ_pos`. -/
private lemma exists_suzuki_nonreal_irred (m : ℕ) (hm : 1 ≤ m) :
    ∃ (ψ_pos ψ_neg : szP m → ℂ),
      IsIrredChar (szP m) ψ_pos ∧ IsIrredChar (szP m) ψ_neg ∧
      (∀ a b : SzK m,
        ψ_pos ⟨⟨szS m a b, szS_mem m a b⟩, ⟨a, b, rfl⟩⟩ =
          if a = 0 then (2 ^ m : ℂ) * szTrSign m b
          else if a = 1 then (2 ^ m : ℂ) * Complex.I * szTrSign m b
          else 0) ∧
      (∀ x : szP m, ψ_neg x = starRingEnd ℂ (ψ_pos x)) := by
  obtain ⟨ψ_pos, hpos_irr, hpos_val⟩ := exists_suzuki_nonreal_irred_aux m hm Complex.I Complex.I_sq
  obtain ⟨ψ_neg, hneg_irr, hneg_val⟩ := exists_suzuki_nonreal_irred_aux m hm (-Complex.I) (by rw [neg_sq, Complex.I_sq])
  refine ⟨ψ_pos, ψ_neg, hpos_irr, hneg_irr, hpos_val, fun x => ?_⟩
  rcases x.2 with ⟨a, b, hx⟩
  have hx' : x = ⟨⟨szS m a b, szS_mem m a b⟩, ⟨a, b, rfl⟩⟩ := Subtype.ext (Subtype.ext hx)
  rw [hx', hpos_val a b, hneg_val a b]
  split_ifs <;> simp [Complex.conj_I, szTrSign_conj, map_pow, map_ofNat]

/-- Pulling back an irreducible character along a group isomorphism preserves irreducibility. -/
private lemma isIrredChar_comp_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {χ : G₂ → ℂ} (hχ : IsIrredChar G₂ χ) :
    IsIrredChar G₁ (fun x => χ (e x)) := by
  rcases hχ with ⟨n, ρV, hρ_irr, hρ_eq⟩
  refine ⟨n, ρV.comp e.toMonoidHom, ?_, funext fun x => congr_fun hρ_eq (e x)⟩
  let j : Subrepresentation (ρV.comp e.toMonoidHom) ≃o Subrepresentation ρV :=
    { toFun := fun W => ⟨W.toSubmodule, fun g v hv => by
        have := W.apply_mem_toSubmodule (e.symm g) hv
        simpa [MonoidHom.comp_apply] using this⟩
      invFun := fun W => ⟨W.toSubmodule, fun g v hv => W.apply_mem_toSubmodule (e g) hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact j.isSimpleOrder_iff.mpr hρ_irr

set_option maxHeartbeats 600000 in
/-- Internal Suzuki exclusion given any normal `S ≃* SuzukiGroup m` of odd index. -/
private theorem not_hasPropertyR_Suzuki_of_odd_index (m : ℕ) (hm : 1 ≤ m)
    (G : Type*) [Group G] [Finite G] (S : Subgroup G)
    (hS_norm : S.Normal) (hodd_idx : Odd S.index) (eS : S ≃* SuzukiGroup m) :
    ¬ HasPropertyR G := by
  intro hR
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set q := 2 ^ (2 * m + 1)
  let ι : SuzukiGroup m →* G := S.subtype.comp eS.symm.toMonoidHom
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp eS.symm.injective
  let PG : Subgroup G := (szP m).map ι
  let eP : szP m ≃* PG := (szP m).equivMapOfInjective ι hι_inj
  -- PG is a Sylow 2-subgroup of G (since |S.index| is odd)!
  have hPG_p2 : IsPGroup 2 PG :=
    (IsPGroup.of_card (by rw [szP_card m, ← pow_mul])).of_surjective eP.toMonoidHom eP.surjective
  have hPG_card : Nat.card PG = pPart 2 (Nat.card G) := by
    rw [← Nat.card_congr eP.toEquiv, szP_card m]
    have hcardG : Nat.card G = Nat.card (SuzukiGroup m) * S.index := by
      have h1 := Subgroup.card_mul_index S
      rw [Nat.card_congr eS.toEquiv] at h1; exact h1.symm
    rw [hcardG, suzukiGroup_card m]; unfold pPart
    have hq_ge2 : 2 ≤ q := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have hnd1 : ¬ 2 ∣ q - 1 := fun ⟨t, ht⟩ => by have : 2 ∣ q := dvd_pow_self 2 (by omega); omega
    have hnd2 : ¬ 2 ∣ q ^ 2 + 1 := fun ⟨t, ht⟩ => by have : 2 ∣ q ^ 2 := dvd_pow (dvd_pow_self 2 (by omega)) (by decide); omega
    have hnd3 : ¬ 2 ∣ S.index := fun ⟨t, ht⟩ => by rw [Nat.odd_iff] at hodd_idx; omega
    have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ (by decide))
    have hqm1_ne : q - 1 ≠ 0 := by
      have : 2 ≤ q := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)); omega
    have hqp1_ne : q ^ 2 + 1 ≠ 0 := by omega
    have hidx_ne : S.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero hq2_ne hqm1_ne) hqp1_ne) hidx_ne,
      Nat.factorization_mul (mul_ne_zero hq2_ne hqm1_ne) hqp1_ne,
      Nat.factorization_mul hq2_ne hqm1_ne, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd1, Nat.factorization_eq_zero_of_not_dvd hnd2,
      Nat.factorization_eq_zero_of_not_dvd hnd3, add_zero, add_zero, add_zero]
    dsimp only [q]; rw [← pow_mul, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  let P2 : Sylow 2 G := szSylowOfCardEqPPart PG hPG_p2 hPG_card
  have hP2_eq : (P2 : Subgroup G) = PG := rfl
  -- Step 1: N_G(P2) controls fusion in P2 (since PG is TI in G)!
  have hfusion : ∀ (x y : P2) (g : G), g * x.1 * g⁻¹ = y.1 →
      ∃ n : Subgroup.normalizer ((P2 : Subgroup G) : Set G), n.1 * x.1 * n.1⁻¹ = y.1 := by
    intro x y g hg
    by_cases hx1 : x = 1
    · subst hx1
      have hy1 : y = 1 := Subtype.ext (by simpa using hg.symm)
      subst hy1; exact ⟨1, by simp⟩
    · -- Since P2 ≤ S ◁ G, g • P2 ≤ S is a Sylow 2-subgroup of S, so ∃ s ∈ S with s⁻¹ * g ∈ N_G(P2)!
      have hP2_le_S : PG ≤ S := fun z hz => by rcases hz with ⟨u, _, rfl⟩; exact (eS.symm u).2
      have hconj_le_S : PG.map (MulAut.conj g).toMonoidHom ≤ S := by
        rintro _ ⟨z, hz, rfl⟩; exact hS_norm.conj_mem z (hP2_le_S hz) g
      let P1_S : Subgroup S := (PG.map (MulAut.conj g).toMonoidHom).subgroupOf S
      let P0_S : Subgroup S := PG.subgroupOf S
      have hP1_p2 : IsPGroup 2 P1_S := hPG_p2.of_surjective
        ({ toFun := fun z => ⟨⟨g * z.1 * g⁻¹, hS_norm.conj_mem z.1 (hP2_le_S z.2) g⟩, ⟨z.1, z.2, rfl⟩⟩
           map_one' := Subtype.ext (Subtype.ext (by simp))
           map_mul' := fun a b => Subtype.ext (Subtype.ext (by
             change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group)) } : PG →* P1_S)
        (by rintro ⟨⟨val, hval⟩, ⟨z, hz, hz_eq⟩⟩; exact ⟨⟨z, hz⟩, Subtype.ext (Subtype.ext hz_eq)⟩)
      have hP0_p2 : IsPGroup 2 P0_S := hPG_p2.of_surjective
        ({ toFun := fun z => ⟨⟨z.1, hP2_le_S z.2⟩, z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl } : PG →* P0_S)
        (by rintro ⟨⟨z, _⟩, hz⟩; exact ⟨⟨z, hz⟩, rfl⟩)
      have hP0_card_S : Nat.card P0_S = pPart 2 (Nat.card S) := by
        have e0 : P0_S ≃ szP m := (Equiv.mk (fun z => (⟨z.1.1, z.2⟩ : PG))
          (fun z => ⟨⟨z.1, hP2_le_S z.2⟩, z.2⟩) (fun _ => rfl) (fun _ => rfl)).trans eP.symm.toEquiv
        rw [Nat.card_congr e0, szP_card m, Nat.card_congr eS.toEquiv, suzukiGroup_card m]; unfold pPart
        have hq_ge2 : 2 ≤ q := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        have hnd1 : ¬ 2 ∣ q - 1 := fun ⟨t, ht⟩ => by have : 2 ∣ q := dvd_pow_self 2 (by omega); omega
        have hnd2 : ¬ 2 ∣ q ^ 2 + 1 := fun ⟨t, ht⟩ => by have : 2 ∣ q ^ 2 := dvd_pow (dvd_pow_self 2 (by omega)) (by decide); omega
        have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ (by decide))
        have hqm1_ne : q - 1 ≠ 0 := by
          have : 2 ≤ q := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)); omega
        have hqp1_ne : q ^ 2 + 1 ≠ 0 := by omega
        rw [Nat.factorization_mul (mul_ne_zero hq2_ne hqm1_ne) hqp1_ne,
          Nat.factorization_mul hq2_ne hqm1_ne, Finsupp.add_apply, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnd1, Nat.factorization_eq_zero_of_not_dvd hnd2,
          add_zero, add_zero]
        dsimp only [q]; rw [← pow_mul, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      have hP1_card_S : Nat.card P1_S = pPart 2 (Nat.card S) := by
        rw [← hP0_card_S]
        exact Nat.card_congr (Equiv.mk
          (fun z => ⟨⟨g⁻¹ * z.1.1 * g, by
            rcases z.2 with ⟨w, hw, hw_eq⟩
            have h1 : g * w * g⁻¹ = z.1.1 := hw_eq
            have : g⁻¹ * z.1.1 * g = w := by rw [← h1]; group
            rw [this]; exact hP2_le_S hw⟩, by
            rcases z.2 with ⟨w, hw, hw_eq⟩
            have h1 : g * w * g⁻¹ = z.1.1 := hw_eq
            have : g⁻¹ * z.1.1 * g = w := by rw [← h1]; group
            show g⁻¹ * z.1.1 * g ∈ PG; rw [this]; exact hw⟩)
          (fun z => ⟨⟨g * z.1.1 * g⁻¹, hS_norm.conj_mem z.1.1 z.1.2 g⟩, ⟨z.1.1, z.2, rfl⟩⟩)
          (fun z => Subtype.ext (Subtype.ext (by change g * (g⁻¹ * z.1.1 * g) * g⁻¹ = z.1.1; group)))
          (fun z => Subtype.ext (Subtype.ext (by change g⁻¹ * (g * z.1.1 * g⁻¹) * g = z.1.1; group))))
      let S0 : Sylow 2 S := szSylowOfCardEqPPart P0_S hP0_p2 hP0_card_S
      let S1 : Sylow 2 S := szSylowOfCardEqPPart P1_S hP1_p2 hP1_card_S
      obtain ⟨s, hs⟩ := MulAction.exists_smul_eq S S0 S1
      -- Now s⁻¹ * g normalizes PG! Write g = s * n0 with n0 = s⁻¹ * g ∈ N_G(PG)!
      let n0 : G := s.1⁻¹ * g
      have hn0_norm : n0 ∈ Subgroup.normalizer (PG : Set G) := by
        rw [Subgroup.mem_normalizer_iff]; intro z
        constructor
        · intro hz
          have h1 : (⟨g * z * g⁻¹, hS_norm.conj_mem z (hP2_le_S hz) g⟩ : S) ∈ (S1 : Subgroup S) := ⟨z, hz, rfl⟩
          rw [← hs, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h1
          have h2 : s.1⁻¹ * (g * z * g⁻¹) * s.1 ∈ PG := h1
          simpa [n0, mul_assoc] using h2
        · intro hz
          have h1 : (⟨n0 * z * n0⁻¹, hP2_le_S hz⟩ : S) ∈ (S0 : Subgroup S) := hz
          have h2 : (s * ⟨n0 * z * n0⁻¹, hP2_le_S hz⟩ * s⁻¹ : S) ∈ (S1 : Subgroup S) := by
            rw [← hs, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
            change s⁻¹ * (s * ⟨n0 * z * n0⁻¹, hP2_le_S hz⟩ * s⁻¹) * s ∈ (S0 : Subgroup S)
            rw [show s⁻¹ * (s * ⟨n0 * z * n0⁻¹, hP2_le_S hz⟩ * s⁻¹) * s = ⟨n0 * z * n0⁻¹, hP2_le_S hz⟩ by group]
            exact h1
          rcases h2 with ⟨w, hw, hw_eq⟩
          have hw_eq' : g * w * g⁻¹ = g * z * g⁻¹ := by
            have h3 : g * w * g⁻¹ = s.1 * (n0 * z * n0⁻¹) * s.1⁻¹ := hw_eq
            rw [h3]; dsimp only [n0]; group
          exact (mul_left_cancel (mul_right_cancel hw_eq')) ▸ hw
      -- Since n0 * x * n0⁻¹ ∈ PG and s * (n0 * x * n0⁻¹) * s⁻¹ = g * x * g⁻¹ = y ∈ PG,
      -- TI of szP m in SuzukiGroup m forces s ∈ BG = N_S(PG) ≤ N_G(PG), so g = s * n0 ∈ N_G(PG)!
      have hx_n0 : n0 * x.1 * n0⁻¹ ∈ PG := (Subgroup.mem_normalizer_iff.mp hn0_norm x.1).mp x.2
      let p1 : szP m := eP.symm ⟨n0 * x.1 * n0⁻¹, hx_n0⟩
      let p2 : szP m := eP.symm y
      have hp1_ne1 : p1 ≠ 1 := fun h => hx1 (by
        have h1 : n0 * x.1 * n0⁻¹ = 1 := congr_arg Subtype.val (eP.symm.injective (h.trans (map_one eP.symm).symm))
        apply Subtype.ext
        calc x.1 = n0⁻¹ * (n0 * x.1 * n0⁻¹) * n0 := by group
          _ = 1 := by rw [h1]; group)
      have hs_conj : eS s * p1.1 * (eS s)⁻¹ = p2.1 := hι_inj (by
        rw [map_mul, map_mul, map_inv]
        have hs_ι : ι (eS s) = s.1 := by simp [ι]
        have hp1_ι : ι p1.1 = n0 * x.1 * n0⁻¹ := congr_arg Subtype.val (eP.apply_symm_apply ⟨n0 * x.1 * n0⁻¹, hx_n0⟩)
        have hp2_ι : ι p2.1 = y.1 := congr_arg Subtype.val (eP.apply_symm_apply y)
        rw [hs_ι, hp1_ι, hp2_ι, ← hg]; dsimp only [n0]; group)
      have hs_B : eS s ∈ szB m := szP_TI m (eS s) p1 p2 hp1_ne1 hs_conj
      have hs_norm : s.1 ∈ Subgroup.normalizer (PG : Set G) := by
        rw [Subgroup.mem_normalizer_iff]; intro z
        have hs_ι : ι (eS s) = s.1 := by simp [ι]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨eS s * w * (eS s)⁻¹, szP_normal_in_B m ⟨eS s, hs_B⟩ ⟨w, hw⟩, by
            rw [map_mul, map_mul, map_inv, hs_ι]⟩
        · rintro ⟨w', hw', hw'_eq⟩
          have hmem : (eS s)⁻¹ * w' * eS s ∈ szP m := by
            have := szP_normal_in_B m ⟨eS s, hs_B⟩⁻¹ ⟨w', hw'⟩; simpa using this
          refine ⟨(eS s)⁻¹ * w' * eS s, hmem, ?_⟩
          rw [map_mul, map_mul, map_inv, hs_ι, hw'_eq]; group
      have hg_norm : g ∈ Subgroup.normalizer (PG : Set G) := by
        have hEq : g = s.1 * n0 := by dsimp only [n0]; group
        rw [hEq]; exact (Subgroup.normalizer (PG : Set G)).mul_mem hs_norm hn0_norm
      exact ⟨⟨g, hg_norm⟩, hg⟩
  -- Step 2: [N_G(P2) : P2] is ODD!
  have hW2_odd : Odd ((P2 : Subgroup G).subgroupOf (Subgroup.normalizer ((P2 : Subgroup G) : Set G))).index := by
    let N := Subgroup.normalizer ((P2 : Subgroup G) : Set G)
    let PN : Subgroup N := (P2 : Subgroup G).subgroupOf N
    have hcard_PN : Nat.card PN = Nat.card P2 :=
      Nat.card_congr (Equiv.mk (fun z => ⟨z.1.1, z.2⟩) (fun z => ⟨⟨z.1, Subgroup.le_normalizer z.2⟩, z.2⟩)
        (fun _ => rfl) (fun _ => rfl))
    have hmul := Subgroup.card_mul_index PN
    rw [hcard_PN] at hmul
    have hdvd : PN.index ∣ (P2 : Subgroup G).index := by
      have h1 := Subgroup.card_mul_index (P2 : Subgroup G)
      have h2 : Nat.card N ∣ Nat.card G := Subgroup.card_subgroup_dvd_card N
      rw [← hmul, ← h1] at h2
      exact (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp h2
    have hP2_idx_odd : Odd (P2 : Subgroup G).index := by
      rw [Nat.odd_iff]; by_contra hev
      have h2d : 2 ∣ (P2 : Subgroup G).index := by omega
      have hcard_G := Subgroup.card_mul_index (P2 : Subgroup G)
      have hv1 : ((P2 : Subgroup G).index).factorization 2 ≥ 1 :=
        (Nat.prime_two.dvd_iff_one_le_factorization Subgroup.index_ne_zero_of_finite).mp h2d
      have hfact := congr_arg (fun k => k.factorization 2) hcard_G
      rw [Nat.factorization_mul Nat.card_pos.ne' Subgroup.index_ne_zero_of_finite, Finsupp.add_apply] at hfact
      have hP2f : (Nat.card (P2 : Subgroup G)).factorization 2 = (Nat.card G).factorization 2 := by
        rw [hP2_eq, hPG_card]; unfold pPart; rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      omega
    exact hP2_idx_odd.of_dvd_nat hdvd
  -- Step 3: Transport ψ_pos, ψ_neg to P2, form the N_G(P2)-orbit sum Θ, and derive 1 ≡ 0 (mod 2)!
  obtain ⟨ψ_pos, ψ_neg, hpos_irr, hneg_irr, hpos_val, hneg_conj⟩ := exists_suzuki_nonreal_irred m hm
  let ψ1 : P2 → ℂ := fun x => ψ_pos (eP.symm x)
  let ψ2 : P2 → ℂ := fun x => ψ_neg (eP.symm x)
  have htr0 : szTr m 0 = 0 := Finset.sum_eq_zero fun i _ => zero_pow (pow_ne_zero _ two_ne_zero)
  have hψ1_irr : IsIrredChar P2 ψ1 := isIrredChar_comp_mulEquiv eP.symm hpos_irr
  have hψ2_irr : IsIrredChar P2 ψ2 := isIrredChar_comp_mulEquiv eP.symm hneg_irr
  have hψ2_conj : ∀ x : P2, ψ2 x = starRingEnd ℂ (ψ1 x) := fun x => hneg_conj (eP.symm x)
  have hψ1_ne_ψ2 : ψ1 ≠ ψ2 := fun h => by
    let x10 : P2 := eP ⟨⟨szS m 1 0, szS_mem m 1 0⟩, ⟨1, 0, rfl⟩⟩
    have h1 := congr_fun h x10
    dsimp only [ψ1, ψ2, x10] at h1
    rw [eP.symm_apply_apply, hneg_conj, hpos_val 1 0, if_neg one_ne_zero, if_pos rfl] at h1
    simp only [szTrSign, htr0, ↓reduceIte, mul_one, map_mul, map_pow, map_ofNat, Complex.conj_I] at h1
    have h2 : (2 : ℂ) ^ m * Complex.I * 2 = 0 := by linear_combination h1
    have hne : (2 : ℂ) ^ m * Complex.I * 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero m two_ne_zero) Complex.I_ne_zero) two_ne_zero
    exact hne h2
  -- Define N_G(P2)-action on functions P2 → ℂ: (n • θ) x := θ (conjInSubgroup P2 n⁻¹ x)
  let N := Subgroup.normalizer ((P2 : Subgroup G) : Set G)
  let actN : N → (P2 → ℂ) → (P2 → ℂ) := fun n θ x => θ (conjInSubgroup (P2 : Subgroup G) n⁻¹ x)
  have hactN_irred : ∀ n : N, ∀ θ : P2 → ℂ, IsIrredChar P2 θ → IsIrredChar P2 (actN n θ) := fun n _ hθ =>
    isIrredChar_comp_mulEquiv (normalizerConjAction (P2 : Subgroup G) n⁻¹) hθ
  have hactN_mul : ∀ (n₁ n₂ : N) (θ : P2 → ℂ), actN (n₁ * n₂) θ = actN n₁ (actN n₂ θ) := fun n₁ n₂ θ => by
    ext x; dsimp only [actN]; congr 1; apply Subtype.ext
    simp only [conjInSubgroup, Subgroup.coe_inv, Subgroup.coe_mul]; group
  have hactN_one : ∀ θ : P2 → ℂ, actN 1 θ = θ := fun θ => by
    ext x; dsimp only [actN]; congr 1; apply Subtype.ext
    simp only [conjInSubgroup, inv_one, OneMemClass.coe_one, one_mul, mul_one]
  have hactN_conj : ∀ (n : N) (θ : P2 → ℂ) (x : P2),
      actN n (fun y => starRingEnd ℂ (θ y)) x = starRingEnd ℂ (actN n θ x) := fun _ _ _ => rfl
  have hactN_P_triv : ∀ (p : P2) (θ : P2 → ℂ), θ ∈ charRing P2 →
      actN ⟨p.1, Subgroup.le_normalizer p.2⟩ θ = θ := fun p θ hθ => by
    ext x; dsimp only [actN]
    have hconj : conjInSubgroup (P2 : Subgroup G) (⟨p.1, Subgroup.le_normalizer p.2⟩ : N)⁻¹ x = p⁻¹ * x * p⁻¹⁻¹ :=
      Subtype.ext (by simp [conjInSubgroup])
    rw [hconj]; exact charRing_conj hθ x p⁻¹
  -- Show ψ2 is NOT in the N-orbit of ψ1 (since [N : P2] is odd)!
  have hψ2_not_orb : ∀ n : N, actN n ψ1 ≠ ψ2 := by
    intro n hn
    have hn_ψ2 : actN n ψ2 = ψ1 := by
      ext x; rw [show ψ2 = fun y => starRingEnd ℂ (ψ1 y) from funext hψ2_conj, hactN_conj, hn, hψ2_conj,
        starRingEnd_self_apply]
    have hn2_fix : actN (n ^ 2) ψ1 = ψ1 := by rw [sq, hactN_mul, hn, hn_ψ2]
    let PN : Subgroup N := (P2 : Subgroup G).subgroupOf N
    haveI : PN.Normal := ⟨fun y hy g => (Subgroup.mem_normalizer_iff.mp g.2 y.1).mp hy⟩
    let qn : N ⧸ PN := QuotientGroup.mk n
    have hqn_odd : Odd (orderOf qn) := by
      let _ : Fintype (N ⧸ PN) := Fintype.ofFinite _
      have hdvd : orderOf qn ∣ PN.index := by rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
      exact hW2_odd.of_dvd_nat hdvd
    rcases hqn_odd with ⟨t, ht⟩
    have hn_pow_in_P : n ^ (2 * t + 1) ∈ PN := by
      have h1 : qn ^ (2 * t + 1) = 1 := by rw [← ht]; exact pow_orderOf_eq_one qn
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1; exact h1
    have hfix_odd : actN (n ^ (2 * t + 1)) ψ1 = ψ1 :=
      hactN_P_triv ⟨(n ^ (2 * t + 1)).1, hn_pow_in_P⟩ ψ1
        (AddSubgroup.subset_closure (by rcases hψ1_irr with ⟨k, ρV, _, h⟩; exact ⟨k, ρV, h⟩))
    have hfix_even : ∀ k : ℕ, actN (n ^ (2 * k)) ψ1 = ψ1 := fun k => by
      induction k with
      | zero => simpa using hactN_one ψ1
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, hactN_mul, hn2_fix, ih]
    have hfix_even2 : actN (n ^ (2 * t)) ψ2 = ψ2 := by
      ext x
      have h1 : actN (n ^ (2 * t)) (fun y => starRingEnd ℂ (ψ1 y)) x = starRingEnd ℂ (actN (n ^ (2 * t)) ψ1 x) := rfl
      rw [hfix_even t] at h1
      simpa only [show ψ2 = fun y => starRingEnd ℂ (ψ1 y) from funext hψ2_conj] using h1
    rw [pow_add, pow_one, hactN_mul, hn, hfix_even2] at hfix_odd
    exact hψ1_ne_ψ2 hfix_odd.symm
  -- Form the N-orbit sum Θ := ∑ θ ∈ orb, θ ∈ charRing P2!
  let _ : Fintype N := Fintype.ofFinite N
  let orb : Finset (P2 → ℂ) := Finset.univ.image (fun n : N => actN n ψ1)
  let Θ : P2 → ℂ := ∑ θ ∈ orb, θ
  have hΘ_in : Θ ∈ charRing P2 := by
    refine AddSubgroup.sum_mem (charRing P2) fun θ hθ => ?_
    rcases Finset.mem_image.mp hθ with ⟨n, _, rfl⟩
    rcases hactN_irred n ψ1 hψ1_irr with ⟨k, ρV, _, h⟩
    exact AddSubgroup.subset_closure ⟨k, ρV, h⟩
  have hΘ_inv : ∀ (n : N) (x : P2), Θ (conjInSubgroup (P2 : Subgroup G) n x) = Θ x := by
    intro n x
    dsimp only [Θ]
    simp only [Finset.sum_apply]
    have hperm : orb.image (actN n⁻¹) = orb := by
      ext θ; simp only [Finset.mem_image, orb]
      constructor
      · rintro ⟨_, ⟨n', _, rfl⟩, rfl⟩
        exact ⟨n⁻¹ * n', Finset.mem_univ _, hactN_mul n⁻¹ n' ψ1⟩
      · rintro ⟨n', _, rfl⟩
        exact ⟨actN (n * n') ψ1, ⟨n * n', Finset.mem_univ _, rfl⟩, by
          rw [← hactN_mul n⁻¹ (n * n') ψ1, inv_mul_cancel_left]⟩
    have hinj : Set.InjOn (actN n⁻¹) (orb : Set (P2 → ℂ)) := fun θ₁ _ θ₂ _ heq => by
      have := congr_arg (actN n) heq
      rwa [← hactN_mul n n⁻¹ θ₁, ← hactN_mul n n⁻¹ θ₂, mul_inv_cancel, hactN_one, hactN_one] at this
    conv_rhs => rw [← hperm, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun θ _ => by
      change θ (conjInSubgroup (P2 : Subgroup G) n x) = θ (conjInSubgroup (P2 : Subgroup G) (n⁻¹)⁻¹ x)
      rw [inv_inv]
  have hΘ_fus : Θ ∈ fusionLattice P2 := fusion_of_normalizer_invariant P2 hfusion hΘ_in hΘ_inv
  -- Apply thm_1_1_local_proved at p = 2!
  have h2_dvd_G : 2 ∣ Nat.card G := by
    have h1 := Subgroup.card_subgroup_dvd_card PG
    rw [← Nat.card_congr eP.toEquiv, szP_card m, ← pow_mul] at h1
    exact (dvd_pow_self 2 (by omega)).trans h1
  have hP2_nc : ¬ IsCyclic P2 := fun hcyc => by
    have hab := hcyc.isMulCommutative
    -- S(1, 0) and S(c, 0) don't commute in szP m!
    have hex_c : ∃ c : SzK m, c ≠ 0 ∧ c ≠ 1 := by
      by_contra hall; push Not at hall
      have hle : Nat.card (SzK m) ≤ 2 := by
        let f : SzK m → Bool := fun u => decide (u = 0)
        have hinj : Function.Injective f := fun u v huv => by
          by_cases hu : u = 0 <;> by_cases hv : v = 0
          · rw [hu, hv]
          · simp [f, hu, hv] at huv
          · simp [f, hu, hv] at huv
          · rw [hall u hu, hall v hv]
        exact (Nat.card_le_card_of_injective f hinj).trans (by simp)
      have hq8 : 8 ≤ 2 ^ (2 * m + 1) := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [szK_card m] at hle; omega
    obtain ⟨c0, hc0_0, hc0_1⟩ := hex_c
    let u1 : szP m := ⟨⟨szS m 1 0, szS_mem m 1 0⟩, ⟨1, 0, rfl⟩⟩
    let u2 : szP m := ⟨⟨szS m c0 0, szS_mem m c0 0⟩, ⟨c0, 0, rfl⟩⟩
    have hcomm : u1 * u2 = u2 * u1 := eP.injective (by rw [map_mul, map_mul]; exact hab.is_comm.comm (eP u1) (eP u2))
    have h1 : szS m 1 0 * szS m c0 0 = szS m c0 0 * szS m 1 0 := congr_arg (fun z : szP m => z.1.1) hcomm
    rw [szS_mul, szS_mul, szTheta_one, mul_one, one_mul, zero_add, zero_add, zero_add] at h1
    have hθ : c0 = suzukiTheta m c0 := (szS_inj m h1).2
    have hsq : c0 ^ 2 = c0 := by rw [← szTheta_theta m c0, ← hθ, ← hθ]
    have hfac : c0 * (c0 + 1) = 0 := by linear_combination hsq + c0 * szK_two_eq_zero m
    rcases mul_eq_zero.mp hfac with h | h
    · exact hc0_0 h
    · exact hc0_1 (by linear_combination h - szK_two_eq_zero m)
  have hFus2 : HasFusionCondition P2 := (thm_1_1_local_proved.2.1.mp hR 2 h2_dvd_G P2 hP2_nc).2
  obtain ⟨k, α, hα_cyc, β, hβ_in, hΘ_eq⟩ := hFus2 Θ hΘ_fus
  -- Evaluate charInner (·) ψ1 - charInner (·) ψ2 on both sides!
  -- LHS: charInner Θ ψ1 - charInner Θ ψ2 = 1 - 0 = 1!
  have hLHS : charInner Θ ψ1 - charInner Θ ψ2 = 1 := by
    have hlin : ∀ φ : P2 → ℂ, charInner Θ φ = ∑ θ ∈ orb, charInner θ φ := fun φ => by
      unfold charInner Θ; simp only [Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have h1 : charInner Θ ψ1 = 1 := by
      rw [hlin, Finset.sum_eq_single ψ1]
      · rw [charInner_isIrredChar hψ1_irr hψ1_irr, if_pos rfl]
      · intro θ hθ hne
        rcases Finset.mem_image.mp hθ with ⟨n, _, rfl⟩
        rw [charInner_isIrredChar (hactN_irred n ψ1 hψ1_irr) hψ1_irr, if_neg hne]
      · intro h; exact absurd (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hactN_one ψ1⟩) h
    have h2 : charInner Θ ψ2 = 0 := by
      rw [hlin]; refine Finset.sum_eq_zero fun θ hθ => ?_
      rcases Finset.mem_image.mp hθ with ⟨n, _, rfl⟩
      rw [charInner_isIrredChar (hactN_irred n ψ1 hψ1_irr) hψ2_irr, if_neg (hψ2_not_orb n)]
    rw [h1, h2, sub_zero]
  -- Helper: charInner (trivChar P2) ψ1 = 0 = charInner (trivChar P2) ψ2!
  have h1_szP : (1 : szP m) = ⟨⟨szS m 0 0, szS_mem m 0 0⟩, ⟨0, 0, rfl⟩⟩ := Subtype.ext (Subtype.ext (szS_one m).symm)
  have heP_one : eP.symm (1 : P2) = 1 := map_one eP.symm
  have htriv_ne1 : trivChar P2 ≠ ψ1 := fun h => by
    have h1 := congr_fun h 1
    dsimp only [trivChar, ψ1] at h1
    rw [heP_one, h1_szP, hpos_val 0 0, if_pos rfl] at h1
    simp only [Pi.one_apply, szTrSign, htr0, ↓reduceIte, mul_one] at h1
    have h2m : (2 : ℕ) ^ m = 1 := by exact_mod_cast h1.symm
    have hge2 : 2 ≤ 2 ^ m := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm)
    omega
  have htriv_ne2 : trivChar P2 ≠ ψ2 := fun h => by
    have h1 := congr_fun h 1; rw [hψ2_conj] at h1
    have h2 := congr_arg (starRingEnd ℂ) h1; simp only [trivChar, Pi.one_apply, map_one, starRingEnd_self_apply] at h2
    dsimp only [ψ1] at h2
    rw [heP_one, h1_szP, hpos_val 0 0, if_pos rfl] at h2
    simp only [szTrSign, htr0, ↓reduceIte, mul_one] at h2
    have h2m : (2 : ℕ) ^ m = 1 := by exact_mod_cast h2.symm
    have hge2 : 2 ≤ 2 ^ m := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm)
    omega
  have htriv_diff : charInner (trivChar P2) ψ1 - charInner (trivChar P2) ψ2 = 0 := by
    have htriv_irr : IsIrredChar P2 (trivChar P2) := by
      have : trivChar P2 = (1 : LinearChar P2).toFunC := rfl
      rw [this]; exact linearChar_isIrredChar 1
    rw [charInner_isIrredChar htriv_irr hψ1_irr, if_neg htriv_ne1,
      charInner_isIrredChar htriv_irr hψ2_irr, if_neg htriv_ne2, sub_zero]
  -- For EVERY γ ∈ charRing P2, charInner γ ψ1 and charInner γ ψ2 are integers!
  have hcharRing_int : ∀ γ ∈ charRing P2, ∀ φ : P2 → ℂ, IsIrredChar P2 φ → ∃ t : ℤ, charInner γ φ = (t : ℂ) := by
    intro γ hγ φ hφ
    rw [charRing_eq_closure_isIrredChar] at hγ
    induction hγ using AddSubgroup.closure_induction with
    | mem χ hχ =>
      by_cases h : χ = φ
      · subst h; exact ⟨1, by rw [charInner_isIrredChar hχ hφ, if_pos rfl]; simp⟩
      · exact ⟨0, by rw [charInner_isIrredChar hχ hφ, if_neg h]; simp⟩
    | zero => exact ⟨0, by simp [charInner]⟩
    | add f₁ f₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨t₁, h1⟩; rcases ih₂ with ⟨t₂, h2⟩
      refine ⟨t₁ + t₂, ?_⟩
      have hadd : charInner (f₁ + f₂) φ = charInner f₁ φ + charInner f₂ φ := by
        unfold charInner; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      rw [hadd, h1, h2]; push_cast; rfl
    | neg f _ ih =>
      rcases ih with ⟨t, h⟩
      refine ⟨-t, ?_⟩
      have hneg : charInner (-f) φ = -charInner f φ := by
        unfold charInner; simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
      rw [hneg, h]; push_cast; rfl
  -- For EVERY α ∈ cyclicIndSubgroup P2, charInner α ψ1 - charInner α ψ2 ∈ 2ℤ!
  have hψ1_ring : ψ1 ∈ charRing P2 := by
    rcases hψ1_irr with ⟨n, ρV, _, hρV⟩; exact AddSubgroup.subset_closure ⟨n, ρV, hρV⟩
  have hψ2_ring : ψ2 ∈ charRing P2 := by
    rcases hψ2_irr with ⟨n, ρV, _, hρV⟩; exact AddSubgroup.subset_closure ⟨n, ρV, hρV⟩
  have hcyc_even : ∀ γ ∈ cyclicIndSubgroup P2, ∃ t : ℤ, charInner γ ψ1 - charInner γ ψ2 = (2 * t : ℂ) := by
    intro γ hγ
    induction hγ using AddSubgroup.closure_induction with
    | mem f hf =>
      rcases hf with ⟨C, hC_cyc, ν, rfl⟩
      let _ : Fintype C := Fintype.ofFinite C
      rw [charInner_indChar_left C ν.toFunC (charRing_conj hψ1_ring),
        charInner_indChar_left C ν.toFunC (charRing_conj hψ2_ring)]
      -- Compute charInner ν.toFunC (resChar C ψ1) - charInner ν.toFunC (resChar C ψ2)
      --   = |C|⁻¹ * ∑ x : C, ν.toFunC x * (ψ1 x⁻¹ - ψ2 x⁻¹)!
      have hsub : charInner ν.toFunC (resChar C ψ1) - charInner ν.toFunC (resChar C ψ2) =
          (Nat.card C : ℂ)⁻¹ * ∑ x : C, ν.toFunC x * (ψ1 x⁻¹.1 - ψ2 x⁻¹.1) := by
        unfold charInner resChar; rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsub]
      -- Pick a generator y of cyclic C ≤ P2! Note every element of P2 has y^4 = 1!
      obtain ⟨y, hy_gen⟩ := hC_cyc.exists_generator
      rcases (eP.symm y.1).2 with ⟨a, b, hy_eq⟩
      have hψ_diff_val : ∀ (a' b' : SzK m),
          ψ1 (eP ⟨⟨szS m a' b', szS_mem m a' b'⟩, ⟨a', b', rfl⟩⟩) -
          ψ2 (eP ⟨⟨szS m a' b', szS_mem m a' b'⟩, ⟨a', b', rfl⟩⟩) =
            if a' = 1 then (2 : ℂ) * (2 ^ m : ℂ) * Complex.I * szTrSign m b' else 0 := fun a' b' => by
        dsimp only [ψ1, ψ2]; rw [eP.symm_apply_apply, hneg_conj, hpos_val a' b']
        by_cases h0 : a' = 0
        · subst h0; simp [szTrSign_conj, map_ofNat]
        · by_cases h1 : a' = 1
          · subst h1; simp [Complex.conj_I, szTrSign_conj, map_pow, map_ofNat]; ring
          · simp [h0, h1]
      have hy_pow_map : ∀ n : ℕ, eP.symm (y ^ n).1 = (eP.symm y.1) ^ n := fun n => by
        rw [Subgroup.coe_pow]; exact map_pow eP.symm y.1 n
      -- Case split on whether a = 1!
      by_cases ha1 : a = 1
      · subst ha1
        -- y = eP (S(1, b)) has order 4: y^2 = S(0, 1) ≠ 1, y^3 = S(1, b+1), y^4 = 1!
        have hy_pow2 : (eP.symm (y ^ 2).1).1.1 = szS m 0 1 := by
          rw [hy_pow_map 2, sq]
          change (eP.symm y.1).1.1 * (eP.symm y.1).1.1 = _
          rw [hy_eq, szS_mul, szK_add_self, szTheta_one, mul_one]
          congr 1; linear_combination b * szK_two_eq_zero m
        have hy_pow3 : (eP.symm (y ^ 3).1).1.1 = szS m 1 (b + 1) := by
          rw [hy_pow_map 3, pow_succ, ← hy_pow_map 2]
          change (eP.symm (y ^ 2).1).1.1 * (eP.symm y.1).1.1 = _
          rw [hy_pow2, hy_eq, szS_mul, zero_add, szTheta_zero, mul_zero, add_zero, add_comm 1 b]
        have hy_pow4 : y ^ 4 = 1 := by
          apply Subtype.ext; apply eP.symm.injective; apply Subtype.ext; apply Subtype.ext
          rw [hy_pow_map 4, OneMemClass.coe_one, heP_one]
          have h42 : (eP.symm y.1) ^ 4 = (eP.symm y.1) ^ 2 * (eP.symm y.1) ^ 2 := by
            rw [← pow_add]
          rw [h42, ← hy_pow_map 2]
          change (eP.symm (y ^ 2).1).1.1 * (eP.symm (y ^ 2).1).1.1 = 1
          rw [hy_pow2, szS_mul, zero_add, szTheta_zero, mul_zero, add_zero, szK_add_self, szS_one]
        have hy_ord4 : orderOf y = 4 := by
          have hdvd := orderOf_dvd_of_pow_eq_one hy_pow4
          have hy2_ne1 : y ^ 2 ≠ 1 := fun h => by
            have h1 := hy_pow2
            rw [h, OneMemClass.coe_one, heP_one] at h1
            have := (szS_inj m (h1.symm.trans (szS_one m).symm)).2
            exact one_ne_zero this
          have hord_ne1 : orderOf y ≠ 1 := fun h => hy2_ne1 (by rw [orderOf_eq_one_iff.mp h, one_pow])
          have hord_ne2 : orderOf y ≠ 2 := fun h => hy2_ne1 (by have := pow_orderOf_eq_one y; rwa [h] at this)
          rcases (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf y ∣ 2 ^ 2 from hdvd) with ⟨k, hk2, hk⟩
          have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl | rfl <;> simp_all
        have hC_card4 : Nat.card C = 4 := by
          rw [← hy_ord4, orderOf_eq_card_of_forall_mem_zpowers hy_gen]
        let e4 : Fin 4 ≃ C :=
          Equiv.ofBijective (fun k => y ^ k.val)
            ⟨fun i j hij => Fin.ext (by
              have hmod : i.val % 4 = j.val % 4 := by
                have h1 : i.val ≡ j.val [MOD orderOf y] := pow_eq_pow_iff_modEq.mp hij
                rw [hy_ord4] at h1
                exact h1
              rwa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod),
             fun x => by
              rcases hy_gen x with ⟨k, rfl⟩
              refine ⟨⟨(k % 4).toNat, by omega⟩, ?_⟩
              have h4 : y ^ ((k % 4).toNat : ℤ) = y ^ k := by
                rw [Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]
                have hdiv := Int.emod_add_mul_ediv k 4
                have hy4z : y ^ (4 : ℤ) = 1 := by exact_mod_cast hy_pow4
                conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hy4z, one_zpow, mul_one]
              rw [zpow_natCast] at h4; exact h4⟩
        rw [hC_card4, ← Fintype.sum_equiv e4 _ _ (fun _ => rfl), Fin.sum_univ_four]
        have hinv0 : (y ^ 0)⁻¹ = y ^ 0 := by simp
        have hinv1 : (y ^ 1)⁻¹ = y ^ 3 := inv_eq_of_mul_eq_one_left (by rw [← pow_add]; exact hy_pow4)
        have hinv2 : (y ^ 2)⁻¹ = y ^ 2 := inv_eq_of_mul_eq_one_left (by rw [← pow_add]; exact hy_pow4)
        have hinv3 : (y ^ 3)⁻¹ = y ^ 1 := inv_eq_of_mul_eq_one_left (by rw [← pow_add]; exact hy_pow4)
        have he4_0 : e4 0 = y ^ 0 := rfl
        have he4_1 : e4 1 = y ^ 1 := rfl
        have he4_2 : e4 2 = y ^ 2 := rfl
        have he4_3 : e4 3 = y ^ 3 := rfl
        rw [he4_0, he4_1, he4_2, he4_3, hinv0, hinv1, hinv2, hinv3]
        -- Terms k = 0 (y^0 = 1) and k = 2 (y^2 = S(0, 1)) have ψ1 - ψ2 = 0!
        have ht0 : ψ1 (y ^ 0).1 - ψ2 (y ^ 0).1 = 0 := by
          have h1 : (y ^ 0).1 = eP ⟨⟨szS m 0 0, szS_mem m 0 0⟩, ⟨0, 0, rfl⟩⟩ := by
            rw [pow_zero, OneMemClass.coe_one, ← h1_szP, map_one]; rfl
          rw [h1, hψ_diff_val 0 0, if_neg zero_ne_one]
        have ht2 : ψ1 (y ^ 2).1 - ψ2 (y ^ 2).1 = 0 := by
          have h1 : (y ^ 2).1 = eP ⟨⟨szS m 0 1, szS_mem m 0 1⟩, ⟨0, 1, rfl⟩⟩ :=
            eP.symm.injective (by rw [eP.symm_apply_apply]; exact Subtype.ext (Subtype.ext hy_pow2))
          rw [h1, hψ_diff_val 0 1, if_neg zero_ne_one]
        have ht1 : ψ1 (y ^ 1).1 - ψ2 (y ^ 1).1 = (2 : ℂ) * (2 ^ m : ℂ) * Complex.I * szTrSign m b := by
          have h1 : (y ^ 1).1 = eP ⟨⟨szS m 1 b, szS_mem m 1 b⟩, ⟨1, b, rfl⟩⟩ :=
            eP.symm.injective (by rw [pow_one, eP.symm_apply_apply]; exact Subtype.ext (Subtype.ext hy_eq))
          rw [h1, hψ_diff_val 1 b, if_pos rfl]
        have ht3 : ψ1 (y ^ 3).1 - ψ2 (y ^ 3).1 = -(2 : ℂ) * (2 ^ m : ℂ) * Complex.I * szTrSign m b := by
          have h1 : (y ^ 3).1 = eP ⟨⟨szS m 1 (b + 1), szS_mem m 1 (b + 1)⟩, ⟨1, b + 1, rfl⟩⟩ :=
            eP.symm.injective (by rw [eP.symm_apply_apply]; exact Subtype.ext (Subtype.ext hy_pow3))
          rw [h1, hψ_diff_val 1 (b + 1), if_pos rfl, szTrSign_add, szTrSign_one]; ring
        rw [ht0, ht1, ht2, ht3]
        simp only [mul_zero, zero_add, add_zero]
        -- Now ν(y)^4 = 1, so ν(y) ∈ {1, -1, I, -I}!
        set ζ : ℂ := ν.toFunC y
        have hζ4 : ζ ^ 4 = 1 := by
          have : (ν y) ^ 4 = 1 := by rw [← map_pow, hy_pow4, map_one]
          simpa [ζ, LinearChar.toFunC] using congr_arg Units.val this
        have hν1 : ν.toFunC (y ^ 1) = ζ := by rw [pow_one]
        have hν3 : ν.toFunC (y ^ 3) = ζ ^ 3 := by
          change ((ν (y ^ 3) : ℂˣ) : ℂ) = _; rw [map_pow, Units.val_pow_eq_pow_val]; rfl
        rw [hν1, hν3]
        have hζ_cases : ζ = 1 ∨ ζ = -1 ∨ ζ = Complex.I ∨ ζ = -Complex.I := by
          have hfac : (ζ - 1) * (ζ + 1) * (ζ - Complex.I) * (ζ + Complex.I) = 0 := by
            linear_combination hζ4 + (1 - ζ ^ 2) * Complex.I_sq
          rcases mul_eq_zero.mp hfac with h123 | h4
          · rcases mul_eq_zero.mp h123 with h12 | h3
            · rcases mul_eq_zero.mp h12 with h1 | h2
              · exact Or.inl (sub_eq_zero.mp h1)
              · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
            · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
          · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4)))
        have h2m_even : ∃ r : ℤ, (2 ^ m : ℂ) = (2 * r : ℂ) :=
          ⟨(2 ^ (m - 1) : ℤ), by
            have : (2 : ℂ) ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
            push_cast; exact this⟩
        rcases h2m_even with ⟨r, hr⟩
        have hb_pm : szTrSign m b = 1 ∨ szTrSign m b = -1 := by
          simp only [szTrSign]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hζ_cases with hζ | hζ | hζ | hζ
        · rw [hζ]; refine ⟨0, ?_⟩; simp
        · rw [hζ]; refine ⟨0, ?_⟩; simp; ring
        · rw [hζ]; rcases hb_pm with hb1 | hbm1
          · refine ⟨r, ?_⟩
            rw [hb1, hr]
            have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
            rw [hI3]; push_cast; ring_nf; rw [Complex.I_sq]; ring
          · refine ⟨-r, ?_⟩
            rw [hbm1, hr]
            have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
            rw [hI3]; push_cast; ring_nf; rw [Complex.I_sq]; ring
        · rw [hζ]; rcases hb_pm with hb1 | hbm1
          · refine ⟨-r, ?_⟩
            rw [hb1, hr]
            have hI3 : (-Complex.I) ^ 3 = Complex.I := by rw [pow_succ, neg_sq, Complex.I_sq]; ring
            rw [hI3]; push_cast; ring_nf; rw [Complex.I_sq]; ring
          · refine ⟨r, ?_⟩
            rw [hbm1, hr]
            have hI3 : (-Complex.I) ^ 3 = Complex.I := by rw [pow_succ, neg_sq, Complex.I_sq]; ring
            rw [hI3]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      · -- a ≠ 1: EVERY power y^k has first coordinate 0 or a (NEVER 1!), so ψ1 - ψ2 = 0 identically on C!
        refine ⟨0, ?_⟩
        suffices hzero : ∀ x : C, ψ1 x.1 - ψ2 x.1 = 0 by
          simp_rw [hzero _, mul_zero, Finset.sum_const_zero, mul_zero]; simp
        intro x
        rcases hy_gen x with ⟨k, rfl⟩
        -- Compute first coordinate of (eP.symm (y^k).1): it is 0 if 2 ∣ k, or a if ¬ 2 ∣ k!
        have hcoord : ∀ n : ℕ, ∃ b' : SzK m,
            (eP.symm (y ^ n).1).1.1 = szS m (if Even n then 0 else a) b' := fun n => by
          induction n with
          | zero => exact ⟨0, by rw [hy_pow_map 0, pow_zero]; exact (szS_one m).symm⟩
          | succ n ih =>
            rcases ih with ⟨b', hb'⟩
            rw [hy_pow_map (n + 1), pow_succ, ← hy_pow_map n]
            change ∃ b'', (eP.symm (y ^ n).1).1.1 * (eP.symm y.1).1.1 = _
            rw [hb', hy_eq, szS_mul]
            by_cases he : Even n
            · have hne : ¬ Even (n + 1) := by rcases he with ⟨t, rfl⟩; intro ⟨s, hs⟩; omega
              rw [if_pos he, if_neg hne, zero_add]; exact ⟨_, rfl⟩
            · have he1 : Even (n + 1) := by
                rw [Nat.not_even_iff_odd] at he; rcases he with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩
              rw [if_neg he, if_pos he1, szK_add_self]; exact ⟨_, rfl⟩
        have hy4 : y ^ 4 = 1 := by
          apply Subtype.ext; apply eP.symm.injective; apply Subtype.ext; apply Subtype.ext
          rw [hy_pow_map 4, OneMemClass.coe_one, heP_one]
          have h2 : (eP.symm y.1).1.1 * (eP.symm y.1).1.1 = szS m 0 (a * suzukiTheta m a) := by
            rw [hy_eq, szS_mul, szK_add_self]; congr 1; linear_combination b * szK_two_eq_zero m
          change ((eP.symm y.1).1.1) ^ 4 = 1
          have h4_eq : ((eP.symm y.1).1.1) ^ 4 =
              ((eP.symm y.1).1.1 * (eP.symm y.1).1.1) * ((eP.symm y.1).1.1 * (eP.symm y.1).1.1) := by
            rw [pow_succ, pow_succ, pow_succ, pow_one]; simp only [mul_assoc]
          rw [h4_eq, h2, szS_mul, zero_add, szTheta_zero, mul_zero, add_zero, szK_add_self, szS_one]
        have hmod : y ^ k = y ^ ((k % 4).toNat) := by
          have h4 : y ^ ((k % 4).toNat : ℤ) = y ^ k := by
            rw [Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]
            have hdiv := Int.emod_add_mul_ediv k 4
            have hy4z : y ^ (4 : ℤ) = 1 := by exact_mod_cast hy4
            conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hy4z, one_zpow, mul_one]
          rw [zpow_natCast] at h4; exact h4.symm
        change ψ1 (y ^ k).1 - ψ2 (y ^ k).1 = 0
        rw [hmod]
        rcases hcoord (k % 4).toNat with ⟨b', hb'⟩
        have hx_eq : (y ^ (k % 4).toNat).1 = eP ⟨⟨szS m (if Even (k % 4).toNat then 0 else a) b', szS_mem m _ _⟩, ⟨_, _, rfl⟩⟩ :=
          eP.symm.injective (by rw [eP.symm_apply_apply]; exact Subtype.ext (Subtype.ext hb'))
        rw [hx_eq, hψ_diff_val]
        by_cases he : Even (k % 4).toNat <;> simp [he, ha1]
    | zero => exact ⟨0, by simp [charInner]⟩
    | add f₁ f₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨t₁, h1⟩; rcases ih₂ with ⟨t₂, h2⟩
      refine ⟨t₁ + t₂, ?_⟩
      have hadd : ∀ φ, charInner (f₁ + f₂) φ = charInner f₁ φ + charInner f₂ φ := fun φ => by
        unfold charInner; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      rw [hadd ψ1, hadd ψ2]; push_cast; linear_combination h1 + h2
    | neg f _ ih =>
      rcases ih with ⟨t, h⟩
      refine ⟨-t, ?_⟩
      have hneg : ∀ φ, charInner (-f) φ = -charInner f φ := fun φ => by
        unfold charInner; simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
      rw [hneg ψ1, hneg ψ2]; push_cast; linear_combination -h
  -- Combine: 1 = charInner Θ ψ1 - charInner Θ ψ2 = 0 + 2*t_α + 2*(t_β1 - t_β2), contradiction!
  obtain ⟨t_α, ht_α⟩ := hcyc_even α hα_cyc
  obtain ⟨t_β1, ht_β1⟩ := hcharRing_int β hβ_in ψ1 hψ1_irr
  obtain ⟨t_β2, ht_β2⟩ := hcharRing_int β hβ_in ψ2 hψ2_irr
  have hRHS : charInner (G := P2) Θ ψ1 - charInner (G := P2) Θ ψ2 = (2 * (t_α + t_β1 - t_β2) : ℤ) := by
    have hlin : ∀ φ : P2 → ℂ, charInner (G := P2) Θ φ =
        (k : ℂ) * charInner (G := P2) (trivChar P2) φ +
        charInner (G := P2) α φ + 2 * charInner (G := P2) β φ := fun φ => by
      rw [hΘ_eq]
      unfold charInner
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
      push_cast; ring
    have htriv_diff' : charInner (G := P2) (trivChar P2) ψ1 - charInner (G := P2) (trivChar P2) ψ2 = 0 := htriv_diff
    rw [hlin ψ1, hlin ψ2, ht_β1, ht_β2]
    push_cast
    linear_combination (k : ℂ) * htriv_diff' + ht_α
  have h1_eq : (1 : ℤ) = 2 * (t_α + t_β1 - t_β2) := by
    have : (1 : ℂ) = ((2 * (t_α + t_β1 - t_β2) : ℤ) : ℂ) := hLHS.symm.trans hRHS
    exact_mod_cast this
  omega

/-- **Proposition 4.3(4) & Remark 1.4(3) (Suzuki overgroups)**: no almost-simple group `G` with
socle `S ≃* SuzukiGroup m` (`m ≥ 1`) satisfies Property `(R)`. -/
theorem not_hasPropertyR_Suzuki_overgroup (m : ℕ) (hm : 1 ≤ m)
    (G : Type*) [Group G] [Finite G] (S : Subgroup G)
    (hAS : IsAlmostSimpleWithSocle G S) (eS : S ≃* SuzukiGroup m) :
    ¬ HasPropertyR G :=
  not_hasPropertyR_Suzuki_of_odd_index m hm G S hAS.1 (suzuki_outer_index_odd m hm G S hAS eS) eS

/-- **Remark 1.4(3) (Suzuki simple group)**: `SuzukiGroup m` (`m ≥ 1`) does not satisfy `(R)`. -/
theorem not_hasPropertyR_Suzuki (m : ℕ) (hm : 1 ≤ m) :
    ¬ HasPropertyR (SuzukiGroup m) :=
  not_hasPropertyR_Suzuki_of_odd_index m hm (SuzukiGroup m) ⊤ inferInstance
    (by rw [Subgroup.index_top]; exact odd_one) Subgroup.topEquiv

end SuzukiOvergroupExclusion

end Rukolaine.Proofs

