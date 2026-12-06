/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Rukolaine.Proofs.PSL2Classification

/-!
# Defining Sylow-`p`, Sylow-`2`, and `h = 1` Classification for `PSL_2(q)` and `PGL_2(q)`

This module proves (100% CFSG-free):
- `dihedral_iso_of_gens` and `semidihedral_iso_of_gens`: reusable generator recognizers for `D_{2m}` and `SD_{2^n}`.
- `pgl2_sylow2_in_table` and `psl2_sylow2_in_table`: Sylow-`2` of `PGL_2(q)` and `PSL_2(q)` (`q` odd) is dihedral or `C_2^2`.
- `hasPropertyR_PGL2_field`: `HasPropertyR (PGL(2, GaloisField p f))` for every prime power `p^f ≥ 4`.
- `hasPropertyR_PSL2_field_iff`: `HasPropertyR (PSL(2, GaloisField p f)) ↔ p = 2 ∨ (p ≠ 2 ∧ f ≤ 2)`.
- `example_PGL2_27_vs_PSL2_27_proved`: `HasPropertyR (PGL(2, GaloisField 3 3)) ∧ ¬ HasPropertyR (PSL(2, GaloisField 3 3))`.
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical

namespace Rukolaine.Proofs

private lemma fin2_cases_s (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]

/-! ## Section 1: Reusable Generator Recognizers for `DihedralGroup` and `SemidihedralGroup` -/

/-- If a finite group `P` of order `2 * m` (`m ≥ 2`) has elements `a, b` with `orderOf a = m`,
`b ^ 2 = 1`, `b ∉ ⟨a⟩`, and `b * a * b⁻¹ = a⁻¹`, then `P ≃* DihedralGroup m`. -/
lemma dihedral_iso_of_gens {P : Type*} [Group P] [Finite P] {m : ℕ} (hm : 2 ≤ m)
    (a b : P) (ha_ord : orderOf a = m) (hb2 : b ^ 2 = 1) (hb_not : b ∉ Subgroup.zpowers a)
    (hba : b * a * b⁻¹ = a⁻¹) (hcard : Nat.card P = 2 * m) :
    Nonempty (P ≃* DihedralGroup m) := by
  haveI : NeZero m := ⟨by omega⟩
  have ham : a ^ m = 1 := ha_ord ▸ pow_orderOf_eq_one a
  have hpow_mod : ∀ k : ℕ, a ^ k = a ^ (k % m) := fun k => by
    have hmod := Nat.div_add_mod k m
    conv_lhs => rw [← hmod, pow_add, pow_mul, ham, one_pow, one_mul]
  have hpow_zmod : ∀ (k : ZMod m), a ^ (k.val) = a ^ (k.val : ℤ) := fun _ => (zpow_natCast a _).symm
  have hba_mul : b * a = a⁻¹ * b := by
    calc b * a = (b * a * b⁻¹) * b := by group
      _ = a⁻¹ * b := by rw [hba]
  have hba_pow : ∀ k : ℕ, b * a ^ k = a ^ (m - k % m) * b := fun k => by
    have hinv_k : ∀ n : ℕ, b * a ^ n = (a⁻¹) ^ n * b := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        calc b * a ^ (n + 1) = (b * a) * a ^ n := by rw [pow_succ', mul_assoc]
          _ = a⁻¹ * (b * a ^ n) := by rw [hba_mul, mul_assoc]
          _ = a⁻¹ * ((a⁻¹) ^ n * b) := by rw [ih]
          _ = (a⁻¹) ^ (n + 1) * b := by rw [pow_succ', mul_assoc]
    rw [hinv_k k]; congr 1
    have hk_lt : k % m < m := Nat.mod_lt k (by omega)
    have h1 : (a⁻¹) ^ k * a ^ k = 1 := by rw [inv_pow, inv_mul_cancel]
    have h2 : a ^ (m - k % m) * a ^ k = 1 := by
      rw [hpow_mod k, ← pow_add, show m - k % m + k % m = m by omega, ham]
    exact mul_right_cancel (h1.trans h2.symm)
  have hneg_val : ∀ i : ZMod m, a ^ (-i).val = a ^ (m - i.val % m) := fun i => by
    rw [Nat.mod_eq_of_lt i.val_lt]
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := (ZMod.val_eq_zero i).mp hi
      rw [hi0, neg_zero, ZMod.val_zero, Nat.sub_zero, pow_zero, ham]
    · have hlt : i.val < m := i.val_lt
      have hsum : (-i).val + i.val = m := by
        have h0 : ((-i + i : ZMod m)).val = 0 := by rw [neg_add_cancel, ZMod.val_zero]
        rw [ZMod.val_add] at h0
        have hlt2 : (-i).val + i.val < 2 * m := by have := (-i).val_lt; omega
        have hdvd := Nat.dvd_of_mod_eq_zero h0
        rcases hdvd with ⟨c, hc⟩
        have hc1 : c = 1 := by
          have hpos : 0 < (-i).val + i.val := by omega
          by_contra hne
          have : c = 0 ∨ 2 ≤ c := by omega
          rcases this with rfl | h2
          · omega
          · have := Nat.mul_le_mul_left m h2; omega
        rw [hc1, mul_one] at hc; exact hc
      rw [show (-i).val = m - i.val by omega]
  let φ : DihedralGroup m →* P :=
    { toFun := fun x => match x with
        | DihedralGroup.r i => a ^ i.val
        | DihedralGroup.sr i => b * a ^ i.val
      map_one' := by change a ^ (0 : ZMod m).val = 1; simp
      map_mul' := fun x y => by
        cases x with
        | r i =>
          cases y with
          | r j =>
            change a ^ (i + j).val = a ^ i.val * a ^ j.val
            rw [ZMod.val_add, ← hpow_mod, pow_add]
          | sr j =>
            change b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
            have hbi : a ^ i.val * b = b * a ^ (-i).val := by
              rw [hneg_val i]
              have h4 : b * (a ^ (m - i.val % m) * b) = a ^ i.val := by
                rw [← hba_pow i.val, ← mul_assoc, ← sq, hb2, one_mul]
              calc a ^ i.val * b = (b * (a ^ (m - i.val % m) * b)) * b := by rw [h4]
                _ = b * a ^ (m - i.val % m) * (b * b) := by group
                _ = b * a ^ (m - i.val % m) := by rw [← sq, hb2, mul_one]
            rw [← mul_assoc, hbi, mul_assoc, ← pow_add, show j - i = -i + j by abel, ZMod.val_add, ← hpow_mod]
        | sr i =>
          cases y with
          | r j =>
            change b * a ^ (i + j).val = b * a ^ i.val * a ^ j.val
            rw [mul_assoc, ← pow_add, ZMod.val_add, ← hpow_mod]
          | sr j =>
            change a ^ (j - i).val = b * a ^ i.val * (b * a ^ j.val)
            rw [mul_assoc, ← mul_assoc (a ^ i.val) b, show a ^ i.val * b = b * a ^ (-i).val by
              rw [hneg_val i]
              have h4 : b * (a ^ (m - i.val % m) * b) = a ^ i.val := by
                rw [← hba_pow i.val, ← mul_assoc, ← sq, hb2, one_mul]
              calc a ^ i.val * b = (b * (a ^ (m - i.val % m) * b)) * b := by rw [h4]
                _ = b * a ^ (m - i.val % m) * (b * b) := by group
                _ = b * a ^ (m - i.val % m) := by rw [← sq, hb2, mul_one]]
            rw [← mul_assoc, ← mul_assoc b b, ← sq, hb2, one_mul, ← pow_add,
              show j - i = -i + j by abel, ZMod.val_add, ← hpow_mod] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]; intro x hx
    cases x with
    | r i =>
      change a ^ i.val = 1 at hx
      have h1 := orderOf_dvd_of_pow_eq_one hx
      have hdvd : m ∣ i.val := by rwa [ha_ord] at h1
      have h0 : i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd i.val_lt
      have hi0 : i = 0 := (ZMod.val_eq_zero i).mp h0
      rw [hi0]; rfl
    | sr i =>
      change b * a ^ i.val = 1 at hx
      exfalso; apply hb_not
      refine ⟨-(i.val : ℤ), ?_⟩
      change a ^ (-(i.val : ℤ)) = b
      rw [zpow_neg, zpow_natCast]
      exact (eq_inv_of_mul_eq_one_left hx).symm
  have hD_card : Nat.card (DihedralGroup m) = 2 * m := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  exact ⟨(MulEquiv.ofBijective φ (bijective_of_injective_of_card_eq hφ_inj (hD_card.trans hcard.symm))).symm⟩

/-- If a finite group `P` of order `2^n` (`n ≥ 4`) has elements `a, b` with `orderOf a = 2^(n-1)`,
`b ^ 2 = 1`, `b ∉ ⟨a⟩`, and `b * a * b⁻¹ = a ^ (2^(n-2) - 1)`, then `P ≃* SemidihedralGroup n hn`. -/
lemma semidihedral_iso_of_gens {P : Type*} [Group P] [Finite P] {n : ℕ} (hn : 4 ≤ n)
    (a b : P) (ha_ord : orderOf a = 2 ^ (n - 1)) (hb2 : b ^ 2 = 1) (hb_not : b ∉ Subgroup.zpowers a)
    (hba : b * a * b⁻¹ = a ^ (2 ^ (n - 2) - 1)) (hcard : Nat.card P = 2 ^ n) :
    Nonempty (P ≃* SemidihedralGroup n hn) := by
  let m := 2 ^ (n - 1)
  have hm_ge8 : 8 ≤ m := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  haveI : NeZero m := ⟨by omega⟩
  have ham : a ^ m = 1 := by dsimp only [m]; rw [← ha_ord]; exact pow_orderOf_eq_one a
  have hpow_mod : ∀ k : ℕ, a ^ k = a ^ (k % m) := fun k => by
    have hmod := Nat.div_add_mod k m
    conv_lhs => rw [← hmod, pow_add, pow_mul, ham, one_pow, one_mul]
  let c : ℕ := 2 ^ (n - 2) - 1
  have hc_sq : c * c % m = 1 := by
    have h2 : 2 ^ (n - 2) * 2 = m := by dsimp only [m]; rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    have hge2 : 2 ≤ 2 ^ (n - 2) := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2_ge4 : 4 ≤ 2 ^ (n - 2) := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    have hfac : c * c = (2 ^ (n - 3) - 1) * m + 1 := by
      have h3 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by rw [← pow_succ', show n - 3 + 1 = n - 2 by omega]
      have h3_ge2 : 2 ≤ 2 ^ (n - 3) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      dsimp only [c]
      zify [show 1 ≤ 2 ^ (n - 2) by omega, show 1 ≤ 2 ^ (n - 3) by omega]
      have hm_z : (m : ℤ) = 2 ^ (n - 2) * 2 := by exact_mod_cast h2.symm
      have h3_z : (2 ^ (n - 2) : ℤ) = 2 * 2 ^ (n - 3) := by exact_mod_cast h3
      rw [hm_z, h3_z]; ring
    rw [hfac, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hba_mul : b * a = a ^ c * b := by
    calc b * a = (b * a * b⁻¹) * b := by group
      _ = a ^ c * b := by rw [hba]
  have hba_pow : ∀ k : ℕ, b * a ^ k = a ^ (c * k) * b := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      calc b * a ^ (k + 1) = (b * a) * a ^ k := by rw [pow_succ', mul_assoc]
        _ = a ^ c * (b * a ^ k) := by rw [hba_mul, mul_assoc]
        _ = a ^ c * (a ^ (c * k) * b) := by rw [ih]
        _ = a ^ (c * (k + 1)) * b := by rw [← mul_assoc, ← pow_add]; congr 2; ring
  have hval_c : ∀ i : ZMod m, (sdFactor n * i).val = (c * i.val) % m := fun i => by
    have hc_cast : (c : ZMod m) = sdFactor n := by
      dsimp only [c, sdFactor]
      rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
    rw [← hc_cast, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  let φ : SemidihedralGroup n hn →* P :=
    { toFun := fun x => a ^ (Multiplicative.toAdd x.left).val * b ^ (Multiplicative.toAdd x.right).val
      map_one' := by simp [SemidihedralGroup, SemidirectProduct.one_left, SemidirectProduct.one_right]
      map_mul' := fun x y => by
        simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul]
        set ix := Multiplicative.toAdd x.left; set iy := Multiplicative.toAdd y.left
        set rx := Multiplicative.toAdd x.right; set ry := Multiplicative.toAdd y.right
        have hrx_cases : rx.val = 0 ∨ rx.val = 1 := by have := rx.val_lt; omega
        have hry_cases : ry.val = 0 ∨ ry.val = 1 := by have := ry.val_lt; omega
        have hact0 : rx.val = 0 → Multiplicative.toAdd ((sdAction n hn x.right) y.left) = iy := fun h0 => by
          change Multiplicative.toAdd (((sdAuto n hn) ^ rx.val) y.left) = iy
          rw [h0, pow_zero]; rfl
        have hact1 : rx.val = 1 → Multiplicative.toAdd ((sdAction n hn x.right) y.left) = sdFactor n * iy := fun h1 => by
          change Multiplicative.toAdd (((sdAuto n hn) ^ rx.val) y.left) = sdFactor n * iy
          rw [h1, pow_one]; simp [sdAuto, iy]
        rcases hrx_cases with h0 | h1 <;> rcases hry_cases with k0 | k1
        · rw [hact0 h0, ZMod.val_add ix iy, ZMod.val_add rx ry, h0, k0]
          simp only [add_zero, Nat.zero_mod, pow_zero, mul_one]; rw [← hpow_mod, pow_add]
        · rw [hact0 h0, ZMod.val_add ix iy, ZMod.val_add rx ry, h0, k1]
          simp only [zero_add, Nat.mod_eq_of_lt (by decide : 1 < 2), pow_zero, pow_one, mul_one]
          rw [← mul_assoc, ← hpow_mod, pow_add]
        · rw [hact1 h1, ZMod.val_add ix, ZMod.val_add rx ry, h1, k0]
          simp only [add_zero, Nat.mod_eq_of_lt (by decide : 1 < 2), pow_zero, pow_one, mul_one]
          rw [hval_c iy, Nat.add_mod_mod, ← hpow_mod, pow_add, mul_assoc, ← hba_pow iy.val, ← mul_assoc]
        · rw [hact1 h1, ZMod.val_add ix, ZMod.val_add rx ry, h1, k1]
          simp only [show (1 + 1) % 2 = 0 by decide, pow_zero, pow_one, mul_one]
          rw [hval_c iy, Nat.add_mod_mod, ← hpow_mod, pow_add]
          calc a ^ ix.val * a ^ (c * iy.val)
              = a ^ ix.val * (a ^ (c * iy.val) * (b * b)) := by rw [← sq, hb2, mul_one]
            _ = (a ^ ix.val * b) * (a ^ iy.val * b) := by rw [← mul_assoc (a ^ (c * iy.val)) b, ← hba_pow iy.val]; group }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]; intro x hx
    change a ^ (Multiplicative.toAdd x.left).val * b ^ (Multiplicative.toAdd x.right).val = 1 at hx
    have hrc : (Multiplicative.toAdd x.right).val = 0 ∨ (Multiplicative.toAdd x.right).val = 1 := by
      have := (Multiplicative.toAdd x.right).val_lt; omega
    rcases hrc with h0 | h1
    · rw [h0, pow_zero, mul_one] at hx
      have h1' := orderOf_dvd_of_pow_eq_one hx
      have hdvd : m ∣ (Multiplicative.toAdd x.left).val := by rwa [ha_ord] at h1'
      have hl0 : (Multiplicative.toAdd x.left).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd x.left).val_lt
      apply SemidirectProduct.ext
      · exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hl0)
      · exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h0)
    · rw [h1, pow_one] at hx
      exfalso; apply hb_not
      refine ⟨-((Multiplicative.toAdd x.left).val : ℤ), ?_⟩
      change a ^ (-((Multiplicative.toAdd x.left).val : ℤ)) = b
      rw [zpow_neg, zpow_natCast]
      exact (eq_inv_of_mul_eq_one_right hx).symm
  have hSD_card : Nat.card (SemidihedralGroup n hn) = 2 ^ n := by
    let e : SemidihedralGroup n hn ≃ ZMod m × ZMod 2 :=
      { toFun := fun x => (Multiplicative.toAdd x.left, Multiplicative.toAdd x.right)
        invFun := fun p => ⟨Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2⟩
        left_inv := fun _ => SemidirectProduct.ext rfl rfl
        right_inv := fun _ => Prod.ext rfl rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    dsimp only [m]; rw [← pow_succ, show n - 1 + 1 = n by omega]
  exact ⟨(MulEquiv.ofBijective φ (bijective_of_injective_of_card_eq hφ_inj (hSD_card.trans hcard.symm))).symm⟩

/-! ## Section 2: Sylow-`2` of `PGL_2(K)` and `PSL_2(K)` for Odd Finite Fields `K` -/

private def dihedral2EquivKlein4 : DihedralGroup 2 ≃* Multiplicative (Fin 2 → ZMod 2) where
  toFun
    | DihedralGroup.r i => Multiplicative.ofAdd ![i, 0]
    | DihedralGroup.sr i => Multiplicative.ofAdd ![i, 1]
  invFun v := if Multiplicative.toAdd v 1 = 0 then DihedralGroup.r (Multiplicative.toAdd v 0)
              else DihedralGroup.sr (Multiplicative.toAdd v 0)
  left_inv x := by
    cases x with
    | r i => fin_cases i <;> simp
    | sr i => fin_cases i <;> simp
  right_inv v := by
    apply Multiplicative.toAdd.injective; ext j
    have hv0 : Multiplicative.toAdd v 0 = 0 ∨ Multiplicative.toAdd v 0 = 1 := by
      have : (Multiplicative.toAdd v 0).val < 2 := (Multiplicative.toAdd v 0).val_lt
      rcases (show (Multiplicative.toAdd v 0).val = 0 ∨ (Multiplicative.toAdd v 0).val = 1 by omega) with h | h
      · left; exact ZMod.val_injective 2 (h.trans ZMod.val_zero.symm)
      · right; exact ZMod.val_injective 2 (h.trans (ZMod.val_one 2).symm)
    have hv1 : Multiplicative.toAdd v 1 = 0 ∨ Multiplicative.toAdd v 1 = 1 := by
      have : (Multiplicative.toAdd v 1).val < 2 := (Multiplicative.toAdd v 1).val_lt
      rcases (show (Multiplicative.toAdd v 1).val = 0 ∨ (Multiplicative.toAdd v 1).val = 1 by omega) with h | h
      · left; exact ZMod.val_injective 2 (h.trans ZMod.val_zero.symm)
      · right; exact ZMod.val_injective 2 (h.trans (ZMod.val_one 2).symm)
    rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, h0, h1, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide] <;> rfl
  map_mul' x y := by
    cases x with
    | r i =>
      cases y with
      | r j =>
        fin_cases i <;> fin_cases j <;>
          (apply Multiplicative.toAdd.injective; ext k; fin_cases k <;>
            simp [DihedralGroup.r_mul_r] <;> decide)
      | sr j =>
        fin_cases i <;> fin_cases j <;>
          (apply Multiplicative.toAdd.injective; ext k; fin_cases k <;>
            simp [DihedralGroup.r_mul_sr] <;> decide)
    | sr i =>
      cases y with
      | r j =>
        fin_cases i <;> fin_cases j <;>
          (apply Multiplicative.toAdd.injective; ext k; fin_cases k <;>
            simp [DihedralGroup.sr_mul_r] <;> decide)
      | sr j =>
        fin_cases i <;> fin_cases j <;>
          (apply Multiplicative.toAdd.injective; ext k; fin_cases k <;>
            simp [DihedralGroup.sr_mul_sr] <;> decide)

set_option maxHeartbeats 800000 in
/-- For any finite field `K` of odd order `q`, every Sylow-`2` subgroup of `PGL(2, K)` is dihedral
of order `2^a ≥ 8`, and every Sylow-`2` subgroup of `PSL(2, K)` is either `C_2^2` (`a = 3`) or
dihedral of order `2^(a-1) ≥ 8` (`a ≥ 4`); in particular both lie in `InSolvableSylowTable 2`. -/
lemma pgl2_and_psl2_sylow2_in_table (K : Type*) [Field K] [Finite K] (hchar2 : (2 : K) ≠ 0) :
    (∀ P : Sylow 2 (PGL(2, K)), InSolvableSylowTable 2 P) ∧
    (∀ P : Sylow 2 (PSL(2, K)), InSolvableSylowTable 2 P) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype K := Fintype.ofFinite K
  let q := Nat.card K
  have hq_ge3 : 3 ≤ q := by
    have hge2 : 2 ≤ q := by rw [show q = Fintype.card K from Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    by_contra hlt; have hq2 : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card]; omega
    have h20 : (2 : K) = 0 := by
      have hall : ∀ x : K, x = 0 ∨ x = 1 := fun x => by
        by_contra h; push Not at h
        have h3 : ({0, 1, x} : Finset K).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Ne.symm h.2]
          · simp [zero_ne_one, Ne.symm h.1]
        have := Finset.card_le_univ ({0, 1, x} : Finset K); rw [h3, hq2] at this; omega
      rcases hall 2 with h0 | h1
      · exact h0
      · exfalso; exact one_ne_zero (by linear_combination h1)
    exact hchar2 h20
  have hq_odd : q % 2 = 1 := by
    by_contra hne
    have h2_dvd : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨p, hp⟩ := CharP.exists K
    have hp_prime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right fun h0 => by
      subst h0; have := CharP.charP_to_charZero K; exact not_finite K
    obtain ⟨f, _, hcard⟩ := FiniteField.card K p
    have h2_dvd' : 2 ∣ Fintype.card K := by rwa [← Nat.card_eq_fintype_card]
    have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (by rw [← hcard]; exact h2_dvd')
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h2p).symm
    subst hp2; exact hchar2 (CharP.cast_eq_zero K 2)
  -- pPart 2 |PGL(2, K)| = pPart 2 (q^2 - 1) = 2^a with a ≥ 3!
  have h8_dvd : 8 ∣ q ^ 2 - 1 := by
    obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
    rw [hk, show (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) by zify [show 1 ≤ (2 * k + 1) ^ 2 by nlinarith]; ring]
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (2 * r + 1), by ring⟩
    · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
  let a := (q ^ 2 - 1).factorization 2
  have hq2m1_ne0 : q ^ 2 - 1 ≠ 0 := by
    have h9 : 9 ≤ q ^ 2 := by nlinarith
    omega
  have ha_ge3 : 3 ≤ a := by
    have h1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq2m1_ne0).mp (show 2 ^ 3 ∣ q ^ 2 - 1 from h8_dvd)
    exact h1
  have hPGL_ppart : pPart 2 (Nat.card (PGL(2, K))) = 2 ^ a := by
    rw [card_PGL2_field K]; unfold pPart
    rw [Nat.factorization_mul (by omega) hq2m1_ne0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ q), zero_add]
  have hPSL_ppart : pPart 2 (Nat.card (PSL(2, K))) = 2 ^ (a - 1) := by
    have h2 := (card_PSL2_field_odd K hchar2).1
    have hne : Nat.card (PSL(2, K)) ≠ 0 := Nat.card_pos.ne'
    have h1 : (2 * Nat.card (PSL(2, K))).factorization 2 = (q * (q ^ 2 - 1)).factorization 2 := by rw [h2]
    rw [Nat.factorization_mul (by decide) hne, Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_mul (by omega) hq2m1_ne0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ q), zero_add] at h1
    unfold pPart; congr 1; omega
  -- Helper: C_2^2 ALWAYS lies in InSolvableSylowTable 2 P!
  have hc2sq_in_table : ∀ (P : Sylow 2 (PSL(2, K))),
      Nonempty (P ≃* Multiplicative (Fin 2 → ZMod 2)) → InSolvableSylowTable 2 P := by
    intro P hIso
    refine Or.inr (Or.inl ⟨hIso, fun μ _ k => ?_⟩)
    have hk1 : k = 1 := by
      have h1 : k.val = 1 := by
        have hlt := k.val.val_lt; have hne := k.ne_zero
        have hv1 : k.val.val = 1 := by
          have : k.val.val ≠ 0 := fun h0 => hne ((ZMod.val_eq_zero _).mp h0)
          omega
        exact ZMod.val_injective 2 (hv1.trans (ZMod.val_one 2).symm)
      exact Units.ext h1
    refine ⟨1, funext fun x => ?_⟩
    rw [hk1]; simp [ZMod.val_one]
  -- Helper: given R, S ∈ PGL(2, K) with orderOf R = 2^(a-1), S^2 = 1, S ∉ ⟨R⟩, S R S⁻¹ = R⁻¹,
  -- AND R^2, R_alt ∈ toPGL.range generating a subgroup of order 2^(a-1) in PSL(2, K), finish BOTH!
  have hfinish_PGL : ∀ (R S : PGL(2, K)), orderOf R = 2 ^ (a - 1) → S ^ 2 = 1 →
      S ∉ Subgroup.zpowers R → S * R * S⁻¹ = R⁻¹ →
      ∀ P : Sylow 2 (PGL(2, K)), InSolvableSylowTable 2 P := fun R S hR_ord hS2 hS_not hSR P => by
    let D : Subgroup (PGL(2, K)) := Subgroup.closure {R, S}
    have hD_card : Nat.card D = 2 ^ a := by
      -- Elements are {R^i * S^j | i < 2^(a-1), j < 2}!
      let m := 2 ^ (a - 1)
      have hRm : R ^ m = 1 := by dsimp only [m]; rw [← hR_ord]; exact pow_orderOf_eq_one R
      have hpow_mod : ∀ k : ℕ, R ^ k = R ^ (k % m) := fun k => by
        have hmod := Nat.div_add_mod k m
        conv_lhs => rw [← hmod, pow_add, pow_mul, hRm, one_pow, one_mul]
      have hSR_mul : S * R = R⁻¹ * S := by
        calc S * R = (S * R * S⁻¹) * S := by group
          _ = R⁻¹ * S := by rw [hSR]
      have hSR_pow : ∀ k : ℕ, S * R ^ k = R ^ (m - k % m) * S := fun k => by
        have h1 : ∀ n : ℕ, S * R ^ n = (R⁻¹) ^ n * S := fun n => by
          induction n with | zero => simp | succ n ih => calc S * R ^ (n + 1) = (S * R) * R ^ n := by rw [pow_succ', mul_assoc]
            _ = R⁻¹ * (S * R ^ n) := by rw [hSR_mul, mul_assoc]
            _ = (R⁻¹) ^ (n + 1) * S := by rw [ih, pow_succ', mul_assoc]
        rw [h1 k]; congr 1
        have hlt : k % m < m := Nat.mod_lt k (by positivity)
        have ha1 : (R⁻¹) ^ k * R ^ k = 1 := by rw [inv_pow, inv_mul_cancel]
        have ha2 : R ^ (m - k % m) * R ^ k = 1 := by rw [hpow_mod k, ← pow_add, show m - k % m + k % m = m by omega, hRm]
        exact mul_right_cancel (ha1.trans ha2.symm)
      let f : Fin m × Fin 2 → D := fun p =>
        ⟨R ^ p.1.val * S ^ p.2.val, D.mul_mem (D.pow_mem (Subgroup.subset_closure (by simp)) _)
          (D.pow_mem (Subgroup.subset_closure (by simp)) _)⟩
      have hf_inj : Function.Injective f := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h => by
        have h1 : R ^ i₁.val * S ^ j₁.val = R ^ i₂.val * S ^ j₂.val := congr_arg Subtype.val h
        fin_cases j₁ <;> fin_cases j₂
        · simp only [Fin.val_zero, pow_zero, mul_one] at h1
          have hmod := pow_eq_pow_iff_modEq.mp h1
          rw [hR_ord, Nat.ModEq, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hmod
          exact Prod.ext (Fin.ext hmod) rfl
        · exfalso; apply hS_not; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one] at h1
          refine ⟨(i₁.val : ℤ) - i₂.val, ?_⟩
          change R ^ ((i₁.val : ℤ) - i₂.val) = S
          rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_natCast, zpow_natCast]; exact (eq_inv_mul_of_mul_eq h1.symm).symm
        · exfalso; apply hS_not; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one] at h1
          refine ⟨(i₂.val : ℤ) - i₁.val, ?_⟩
          change R ^ ((i₂.val : ℤ) - i₁.val) = S
          rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_natCast, zpow_natCast]; exact (eq_inv_mul_of_mul_eq h1).symm
        · simp only [Fin.val_one, pow_one] at h1
          have hmod := pow_eq_pow_iff_modEq.mp (mul_right_cancel h1)
          rw [hR_ord, Nat.ModEq, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hmod
          exact Prod.ext (Fin.ext hmod) rfl
      have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ => by
        let T : Set (PGL(2, K)) := Set.range (fun p : Fin m × Fin 2 => R ^ p.1.val * S ^ p.2.val)
        have hmulT : ∀ u ∈ T, ∀ v ∈ T, u * v ∈ T := by
          rintro _ ⟨⟨i₁, j₁⟩, rfl⟩ _ ⟨⟨i₂, j₂⟩, rfl⟩
          fin_cases j₁ <;> fin_cases j₂
          · refine ⟨(⟨(i₁.val + i₂.val) % m, Nat.mod_lt _ (by positivity)⟩, 0), ?_⟩
            simp [← pow_add, hpow_mod]
          · refine ⟨(⟨(i₁.val + i₂.val) % m, Nat.mod_lt _ (by positivity)⟩, 1), ?_⟩
            simp [← mul_assoc, ← pow_add, hpow_mod]
          · refine ⟨(⟨(i₁.val + (m - i₂.val % m)) % m, Nat.mod_lt _ (by positivity)⟩, 1), ?_⟩
            simp only [Fin.val_one, Fin.val_zero, pow_one, pow_zero, mul_one]
            symm; calc R ^ i₁.val * S * R ^ i₂.val = R ^ i₁.val * (S * R ^ i₂.val) := by group
              _ = R ^ i₁.val * (R ^ (m - i₂.val % m) * S) := by rw [hSR_pow]
              _ = R ^ (i₁.val + (m - i₂.val % m)) * S := by rw [← mul_assoc, ← pow_add]
              _ = R ^ ((i₁.val + (m - i₂.val % m)) % m) * S := by rw [← hpow_mod]
          · refine ⟨(⟨(i₁.val + (m - i₂.val % m)) % m, Nat.mod_lt _ (by positivity)⟩, 0), ?_⟩
            simp only [Fin.val_one, Fin.val_zero, pow_one, pow_zero, mul_one]
            symm; calc R ^ i₁.val * S * (R ^ i₂.val * S) = R ^ i₁.val * (S * R ^ i₂.val) * S := by group
              _ = R ^ i₁.val * (R ^ (m - i₂.val % m) * S) * S := by rw [hSR_pow]
              _ = R ^ (i₁.val + (m - i₂.val % m)) * (S * S) := by rw [← mul_assoc (R ^ i₁.val), ← pow_add, mul_assoc]
              _ = R ^ ((i₁.val + (m - i₂.val % m)) % m) := by rw [← sq, hS2, mul_one, ← hpow_mod]
        have hsubT : D ≤ { carrier := T, one_mem' := ⟨(⟨0, by positivity⟩, 0), by simp⟩,
                           mul_mem' := fun ha hb => hmulT _ ha _ hb,
                           inv_mem' := fun {y} hy => by
                             have hpow : ∀ n : ℕ, y ^ n ∈ T := fun n => by
                               induction n with
                               | zero => exact ⟨(⟨0, by positivity⟩, 0), by simp⟩
                               | succ n ih => rw [pow_succ']; exact hmulT _ hy _ ih
                             have hinv : y⁻¹ = y ^ (orderOf y - 1) := (eq_inv_of_mul_eq_one_right (by
                               rw [← pow_succ', show orderOf y - 1 + 1 = orderOf y by have := orderOf_pos y; omega, pow_orderOf_eq_one])).symm
                             rw [hinv]; exact hpow _ } := by
          rw [Subgroup.closure_le]; rintro y (rfl | rfl)
          · exact ⟨(⟨1, by dsimp only [m]; have : 4 ≤ 2 ^ (a - 1) := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)); omega⟩, 0), by simp⟩
          · exact ⟨(⟨0, by positivity⟩, 1), by simp⟩
        obtain ⟨p, hp⟩ := hsubT hx; exact ⟨p, Subtype.ext hp⟩
      rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_prod,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, mul_comm]
      dsimp only [m]; rw [← pow_succ', show a - 1 + 1 = a by omega]
    have hD_iso : Nonempty (D ≃* DihedralGroup (2 ^ (a - 1))) :=
      dihedral_iso_of_gens (le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)) |>.trans' (by decide))
        ⟨R, Subgroup.subset_closure (by simp)⟩ ⟨S, Subgroup.subset_closure (by simp)⟩
        ((Subgroup.orderOf_coe _).symm.trans hR_ord) (Subtype.ext hS2)
        (fun ⟨k, hk⟩ => hS_not ⟨k, congr_arg Subtype.val hk⟩) (Subtype.ext hSR)
        (hD_card.trans (by rw [← pow_succ', show a - 1 + 1 = a by omega]))
    let P0 : Sylow 2 (PGL(2, K)) := sylowOfCardEqPPart D (IsPGroup.of_card (n := a) hD_card) (hD_card.trans hPGL_ppart.symm)
    apply inSolvableSylowTable_of_sylow (P₁ := P0)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨a, ha_ge3, hD_iso⟩⟩)))
  -- Helper for PSL(2, K): given R', S' ∈ PSL(2, K) with orderOf R' = 2^(a-2), S'^2 = 1, S' ∉ ⟨R'⟩, S' R' S'⁻¹ = R'⁻¹!
  have hfinish_PSL : ∀ (R' S' : PSL(2, K)), orderOf R' = 2 ^ (a - 2) → S' ^ 2 = 1 →
      S' ∉ Subgroup.zpowers R' → S' * R' * S'⁻¹ = R'⁻¹ →
      ∀ P : Sylow 2 (PSL(2, K)), InSolvableSylowTable 2 P := fun R' S' hR_ord hS2 hS_not hSR P => by
    let D : Subgroup (PSL(2, K)) := Subgroup.closure {R', S'}
    let m := 2 ^ (a - 2)
    have hm_ge2 : 2 ≤ m := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have hRm : R' ^ m = 1 := by rw [show m = orderOf R' from hR_ord.symm]; exact pow_orderOf_eq_one R'
    have hpow_mod : ∀ k : ℕ, R' ^ k = R' ^ (k % m) := fun k => by
      have hmod := Nat.div_add_mod k m
      conv_lhs => rw [← hmod, pow_add, pow_mul, hRm, one_pow, one_mul]
    have hSR_mul : S' * R' = R'⁻¹ * S' := by
      calc S' * R' = (S' * R' * S'⁻¹) * S' := by group
        _ = R'⁻¹ * S' := by rw [hSR]
    have hSR_pow : ∀ k : ℕ, S' * R' ^ k = R' ^ (m - k % m) * S' := fun k => by
      have h1 : ∀ n : ℕ, S' * R' ^ n = (R'⁻¹) ^ n * S' := fun n => by
        induction n with | zero => simp | succ n ih => calc S' * R' ^ (n + 1) = (S' * R') * R' ^ n := by rw [pow_succ', mul_assoc]
          _ = R'⁻¹ * (S' * R' ^ n) := by rw [hSR_mul, mul_assoc]
          _ = (R'⁻¹) ^ (n + 1) * S' := by rw [ih, pow_succ', mul_assoc]
      rw [h1 k]; congr 1
      have hlt : k % m < m := Nat.mod_lt k (by omega)
      have ha1 : (R'⁻¹) ^ k * R' ^ k = 1 := by rw [inv_pow, inv_mul_cancel]
      have ha2 : R' ^ (m - k % m) * R' ^ k = 1 := by rw [hpow_mod k, ← pow_add, show m - k % m + k % m = m by omega, hRm]
      exact mul_right_cancel (ha1.trans ha2.symm)
    have hD_card : Nat.card D = 2 ^ (a - 1) := by
      let f : Fin m × Fin 2 → D := fun p =>
        ⟨R' ^ p.1.val * S' ^ p.2.val, D.mul_mem (D.pow_mem (Subgroup.subset_closure (by simp)) _)
          (D.pow_mem (Subgroup.subset_closure (by simp)) _)⟩
      have hf_inj : Function.Injective f := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h => by
        have h1 : R' ^ i₁.val * S' ^ j₁.val = R' ^ i₂.val * S' ^ j₂.val := congr_arg Subtype.val h
        fin_cases j₁ <;> fin_cases j₂
        · simp only [Fin.val_zero, pow_zero, mul_one] at h1
          have hmod := pow_eq_pow_iff_modEq.mp h1
          rw [hR_ord, Nat.ModEq, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hmod
          exact Prod.ext (Fin.ext hmod) rfl
        · exfalso; apply hS_not; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one] at h1
          refine ⟨(i₁.val : ℤ) - i₂.val, ?_⟩
          change R' ^ ((i₁.val : ℤ) - i₂.val) = S'
          rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_natCast, zpow_natCast]; exact (eq_inv_mul_of_mul_eq h1.symm).symm
        · exfalso; apply hS_not; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one] at h1
          refine ⟨(i₂.val : ℤ) - i₁.val, ?_⟩
          change R' ^ ((i₂.val : ℤ) - i₁.val) = S'
          rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_natCast, zpow_natCast]; exact (eq_inv_mul_of_mul_eq h1).symm
        · simp only [Fin.val_one, pow_one] at h1
          have hmod := pow_eq_pow_iff_modEq.mp (mul_right_cancel h1)
          rw [hR_ord, Nat.ModEq, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hmod
          exact Prod.ext (Fin.ext hmod) rfl
      have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ => by
        let T : Set (PSL(2, K)) := Set.range (fun p : Fin m × Fin 2 => R' ^ p.1.val * S' ^ p.2.val)
        have hmulT : ∀ u ∈ T, ∀ v ∈ T, u * v ∈ T := by
          rintro _ ⟨⟨i₁, j₁⟩, rfl⟩ _ ⟨⟨i₂, j₂⟩, rfl⟩
          fin_cases j₁ <;> fin_cases j₂
          · refine ⟨(⟨(i₁.val + i₂.val) % m, Nat.mod_lt _ (by omega)⟩, 0), ?_⟩; simp [← pow_add, hpow_mod]
          · refine ⟨(⟨(i₁.val + i₂.val) % m, Nat.mod_lt _ (by omega)⟩, 1), ?_⟩; simp [← mul_assoc, ← pow_add, hpow_mod]
          · refine ⟨(⟨(i₁.val + (m - i₂.val % m)) % m, Nat.mod_lt _ (by omega)⟩, 1), ?_⟩
            simp only [Fin.val_one, Fin.val_zero, pow_one, pow_zero, mul_one]
            symm; calc R' ^ i₁.val * S' * R' ^ i₂.val = R' ^ i₁.val * (S' * R' ^ i₂.val) := by group
              _ = R' ^ i₁.val * (R' ^ (m - i₂.val % m) * S') := by rw [hSR_pow]
              _ = R' ^ (i₁.val + (m - i₂.val % m)) * S' := by rw [← mul_assoc, ← pow_add]
              _ = R' ^ ((i₁.val + (m - i₂.val % m)) % m) * S' := by rw [← hpow_mod]
          · refine ⟨(⟨(i₁.val + (m - i₂.val % m)) % m, Nat.mod_lt _ (by omega)⟩, 0), ?_⟩
            simp only [Fin.val_one, Fin.val_zero, pow_one, pow_zero, mul_one]
            symm; calc R' ^ i₁.val * S' * (R' ^ i₂.val * S') = R' ^ i₁.val * (S' * R' ^ i₂.val) * S' := by group
              _ = R' ^ i₁.val * (R' ^ (m - i₂.val % m) * S') * S' := by rw [hSR_pow]
              _ = R' ^ (i₁.val + (m - i₂.val % m)) * (S' * S') := by rw [← mul_assoc (R' ^ i₁.val), ← pow_add, mul_assoc]
              _ = R' ^ ((i₁.val + (m - i₂.val % m)) % m) := by rw [← sq, hS2, mul_one, ← hpow_mod]
        have hsubT : D ≤ { carrier := T, one_mem' := ⟨(⟨0, by omega⟩, 0), by simp⟩,
                           mul_mem' := fun ha hb => hmulT _ ha _ hb,
                           inv_mem' := fun {y} hy => by
                             have hpow : ∀ n : ℕ, y ^ n ∈ T := fun n => by
                               induction n with
                               | zero => exact ⟨(⟨0, by omega⟩, 0), by simp⟩
                               | succ n ih => rw [pow_succ']; exact hmulT _ hy _ ih
                             have hinv : y⁻¹ = y ^ (orderOf y - 1) := (eq_inv_of_mul_eq_one_right (by
                               rw [← pow_succ', show orderOf y - 1 + 1 = orderOf y by have := orderOf_pos y; omega, pow_orderOf_eq_one])).symm
                             rw [hinv]; exact hpow _ } := by
          rw [Subgroup.closure_le]; rintro y (rfl | rfl)
          · exact ⟨(⟨1, by omega⟩, 0), by simp⟩
          · exact ⟨(⟨0, by omega⟩, 1), by simp⟩
        obtain ⟨p, hp⟩ := hsubT hx; exact ⟨p, Subtype.ext hp⟩
      rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_prod,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, mul_comm]
      dsimp only [m]; rw [← pow_succ', show a - 2 + 1 = a - 1 by omega]
    let P0 : Sylow 2 (PSL(2, K)) := sylowOfCardEqPPart D (IsPGroup.of_card (n := a - 1) hD_card) (hD_card.trans hPSL_ppart.symm)
    apply inSolvableSylowTable_of_sylow (P₁ := P0)
    by_cases ha3 : a = 3
    · -- |P0| = 4: DihedralGroup 2 ≃* C_2^2!
      have hD_iso : Nonempty (D ≃* DihedralGroup 2) :=
        dihedral_iso_of_gens (by decide) ⟨R', Subgroup.subset_closure (by simp)⟩ ⟨S', Subgroup.subset_closure (by simp)⟩
          ((Subgroup.orderOf_coe _).symm.trans (by rw [hR_ord, ha3]; decide)) (Subtype.ext hS2)
          (fun ⟨k, hk⟩ => hS_not ⟨k, congr_arg Subtype.val hk⟩) (Subtype.ext hSR)
          (by rw [hD_card, ha3]; decide)
      obtain ⟨eD2⟩ := hD_iso
      exact hc2sq_in_table P0 ⟨eD2.trans dihedral2EquivKlein4⟩
    · have ha4 : 4 ≤ a := by omega
      have hD_iso : Nonempty (D ≃* DihedralGroup (2 ^ (a - 1 - 1))) :=
        dihedral_iso_of_gens (le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)))
          ⟨R', Subgroup.subset_closure (by simp)⟩ ⟨S', Subgroup.subset_closure (by simp)⟩
          ((Subgroup.orderOf_coe _).symm.trans (by rw [hR_ord]; rfl)) (Subtype.ext hS2)
          (fun ⟨k, hk⟩ => hS_not ⟨k, congr_arg Subtype.val hk⟩) (Subtype.ext hSR)
          (hD_card.trans (by rw [← pow_succ', show a - 1 - 1 + 1 = a - 1 by omega]))
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨a - 1, by omega, hD_iso⟩⟩)))
  -- Split by q mod 4:
  rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with hq1 | hq3
  · -- Case 1: q ≡ 1 (mod 4) => pPart 2 (q - 1) = 2^(a-1) ≥ 4!
    have hq1_2 : (q - 1).factorization 2 = a - 1 := by
      have hqp1_v2 : (q + 1).factorization 2 = 1 := by
        have h2d : 2 ∣ q + 1 := by omega
        have h4nd : ¬ 4 ∣ q + 1 := by omega
        have hge1 := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2d
        have hlt2 : (q + 1).factorization 2 < 2 := by
          by_contra hge2; push Not at hge2
          exact h4nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hge2)
        omega
      have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
      have ha_eq : a = (q - 1).factorization 2 + (q + 1).factorization 2 := by
        dsimp only [a]; rw [hfac, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
      omega
    obtain ⟨g, hg⟩ := (inferInstance : IsCyclic Kˣ).exists_generator
    have hg_ord : orderOf g = q - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]
    have hdvd_u : 2 ^ (a - 1) ∣ q - 1 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr (le_of_eq hq1_2.symm)
    let b : Kˣ := g ^ ((q - 1) / 2 ^ (a - 1))
    have hb_ord : orderOf b = 2 ^ (a - 1) := by
      rw [orderOf_pow, hg_ord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd_u), Nat.div_div_self hdvd_u (by omega)]
    let mkDiagGL (u : Kˣ) : Matrix.GeneralLinearGroup (Fin 2) K :=
      ⟨Matrix.of ![![(u : K), 0], ![0, 1]], Matrix.of ![![(u⁻¹ : K), 0], ![0, 1]],
        by ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ u.ne_zero],
        by ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ u.ne_zero]⟩
    let S_gl : Matrix.GeneralLinearGroup (Fin 2) K :=
      ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]],
        by ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    let R : PGL(2, K) := QuotientGroup.mk (mkDiagGL b)
    let S : PGL(2, K) := QuotientGroup.mk S_gl
    have hmkD_pow : ∀ k : ℕ, (mkDiagGL b) ^ k = mkDiagGL (b ^ k) := fun k => by
      induction k with
      | zero => apply Units.ext; ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [mkDiagGL]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]; apply Units.ext; ext i j
        rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
          simp [mkDiagGL, Matrix.mul_apply, Fin.sum_univ_two]
    have hR_ord : orderOf R = 2 ^ (a - 1) := by
      have hiff : ∀ k : ℕ, R ^ k = 1 ↔ b ^ k = 1 := fun k => by
        change (QuotientGroup.mk (mkDiagGL b) : PGL(2, K)) ^ k = 1 ↔ _
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hmkD_pow k]
        constructor
        · intro hcent; obtain ⟨c, hc⟩ := gl2_center_eq_scalar _ hcent
          have h00 : (b ^ k : K) = (c : K) := by
            simpa [mkDiagGL, Matrix.scalar_apply] using congr_fun (congr_fun (congr_arg (fun M : Matrix.GeneralLinearGroup (Fin 2) K => (M : Matrix (Fin 2) (Fin 2) K)) hc) 0) 0
          have h11 : (1 : K) = (c : K) := by
            simpa [mkDiagGL, Matrix.scalar_apply] using congr_fun (congr_fun (congr_arg (fun M : Matrix.GeneralLinearGroup (Fin 2) K => (M : Matrix (Fin 2) (Fin 2) K)) hc) 1) 1
          exact Units.ext (h00.trans h11.symm)
        · intro h1; rw [h1]
          have : mkDiagGL 1 = 1 := Units.ext (by ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [mkDiagGL])
          rw [this]; exact Subgroup.one_mem _
      apply Nat.dvd_antisymm
      · exact orderOf_dvd_of_pow_eq_one ((hiff _).mpr (hb_ord ▸ pow_orderOf_eq_one b))
      · rw [← hb_ord]; exact orderOf_dvd_of_pow_eq_one ((hiff _).mp (pow_orderOf_eq_one R))
    have hS2 : S ^ 2 = 1 := by
      rw [sq]
      change QuotientGroup.mk (S_gl * S_gl) = (1 : PGL(2, K))
      have : S_gl * S_gl = 1 := Units.ext (by ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
        simp [S_gl, Matrix.mul_apply, Fin.sum_univ_two])
      rw [this]; rfl
    have hS_not : S ∉ Subgroup.zpowers R := by
      rintro ⟨k, hk⟩
      have hmod : k ≡ (k.natMod (2 ^ (a - 1)) : ℤ) [ZMOD (2 ^ (a - 1) : ℕ)] := by
        rw [Int.ModEq, Int.natMod]; push_cast
        have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 1) := by positivity
        rw [Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne'), Int.emod_emod]
      have hk' : R ^ k = R ^ (k.natMod (2 ^ (a - 1))) :=
        (zpow_eq_zpow_iff_modEq.mpr (hR_ord.symm ▸ hmod)).trans (zpow_natCast _ _)
      change R ^ k = S at hk; rw [hk'] at hk
      change QuotientGroup.mk ((mkDiagGL b) ^ _) = QuotientGroup.mk S_gl at hk
      rw [hmkD_pow, QuotientGroup.eq] at hk
      obtain ⟨c, hc⟩ := gl2_center_eq_scalar _ hk
      have h00 := congr_fun (congr_fun (congr_arg (fun M : Matrix.GeneralLinearGroup (Fin 2) K => (M : Matrix (Fin 2) (Fin 2) K)) hc) 0) 0
      simp [mkDiagGL, S_gl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply] at h00
      exact c.ne_zero h00.symm
    have hSR : S * R * S⁻¹ = R⁻¹ := by
      change QuotientGroup.mk (S_gl * mkDiagGL b * S_gl⁻¹) = QuotientGroup.mk (mkDiagGL b)⁻¹
      rw [QuotientGroup.eq]
      have h1 : (S_gl * mkDiagGL b * S_gl⁻¹)⁻¹ * (mkDiagGL b)⁻¹ = Units.map (Matrix.scalar (Fin 2)).toMonoidHom b⁻¹ := Units.ext (by
        have hSinv : S_gl⁻¹ = S_gl := (eq_inv_of_mul_eq_one_left (Units.ext (by
          ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [S_gl, Matrix.mul_apply, Fin.sum_univ_two]))).symm
        ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
          simp [hSinv, mkDiagGL, S_gl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, inv_mul_cancel₀ b.ne_zero])
      rw [h1, Subgroup.mem_center_iff]; intro B; apply Units.ext
      ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, mul_comm]
    -- PSL(2, K) generators R' = mk (diag(b, b⁻¹)) (order 2^(a-2)) and S' = mk [[0, 1], [-1, 0]]!
    let mkDiagSL (u : Kˣ) : SL(2, K) :=
      ⟨Matrix.of ![![(u : K), 0], ![0, (u⁻¹ : K)]], by rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ u.ne_zero]⟩
    let S_sl : SL(2, K) := ⟨Matrix.of ![![0, 1], ![-1, 0]], by rw [Matrix.det_fin_two]; simp⟩
    let R' : PSL(2, K) := QuotientGroup.mk (mkDiagSL b)
    let S' : PSL(2, K) := QuotientGroup.mk S_sl
    have hmkS_pow : ∀ k : ℕ, (mkDiagSL b) ^ k = mkDiagSL (b ^ k) := fun k => by
      induction k with
      | zero =>
        apply Subtype.ext; rw [pow_zero, Matrix.SpecialLinearGroup.coe_one]; ext i j
        rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [mkDiagSL]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]; apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul]; ext i j
        rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
          simp [mkDiagSL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    have hRinv_val : ∀ u : Kˣ, (mkDiagSL u)⁻¹ = mkDiagSL u⁻¹ := fun u => by
      rw [inv_eq_iff_mul_eq_one]; apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]; ext i j
      rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
        simp [mkDiagSL, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ u.ne_zero, inv_mul_cancel₀ u.ne_zero]
    have hR'_ord : orderOf R' = 2 ^ (a - 2) := by
      have hiff : ∀ k : ℕ, R' ^ k = 1 ↔ b ^ (2 * k) = 1 := fun k => by
        change (QuotientGroup.mk (mkDiagSL b) : PSL(2, K)) ^ k = 1 ↔ _
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hmkS_pow k]
        constructor
        · intro hcent
          have h1 := congr_arg Subtype.val (Subgroup.mem_center_iff.mp hcent ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩)
          change Matrix.of ![![1, 1], ![0, 1]] * (mkDiagSL (b ^ k)).1 = (mkDiagSL (b ^ k)).1 * Matrix.of ![![1, 1], ![0, 1]] at h1
          have h01 := congr_fun (congr_fun h1 0) 1
          simp [mkDiagSL, Matrix.mul_apply, Fin.sum_univ_two] at h01
          apply Units.ext; change (b : K) ^ (2 * k) = 1
          rw [mul_comm, pow_mul, sq]
          calc (b : K) ^ k * (b : K) ^ k = (b : K) ^ k * ((b : K) ^ k)⁻¹ := by rw [h01]
            _ = 1 := mul_inv_cancel₀ (pow_ne_zero k b.ne_zero)
        · intro h2k
          have hsq : ((b : K) ^ k) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, ← Units.val_pow_eq_pow_val, h2k]; rfl
          have heq_inv : ((b : K) ^ k)⁻¹ = (b : K) ^ k := by
            apply mul_left_cancel₀ (pow_ne_zero k b.ne_zero)
            rw [mul_inv_cancel₀ (pow_ne_zero k b.ne_zero), ← sq, hsq]
          rw [Subgroup.mem_center_iff]; intro B; apply Subtype.ext
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]; ext i j
          rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
            simp [mkDiagSL, Matrix.mul_apply, Fin.sum_univ_two, heq_inv, mul_comm]
      apply Nat.dvd_antisymm
      · refine orderOf_dvd_of_pow_eq_one ((hiff _).mpr ?_)
        rw [show 2 * 2 ^ (a - 2) = 2 ^ (a - 1) by rw [← pow_succ', show a - 2 + 1 = a - 1 by omega], ← hb_ord, pow_orderOf_eq_one]
      · have hd := orderOf_dvd_of_pow_eq_one ((hiff _).mp (pow_orderOf_eq_one R'))
        rw [hb_ord, show 2 ^ (a - 1) = 2 * 2 ^ (a - 2) by rw [← pow_succ', show a - 2 + 1 = a - 1 by omega]] at hd
        exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hd
    have hS'2 : S' ^ 2 = 1 := by
      change (QuotientGroup.mk S_sl : PSL(2, K)) ^ 2 = 1
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      have h1 : S_sl ^ 2 = -1 := Subtype.ext (by
        rw [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
        ext i j
        rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
          simp [S_sl, Matrix.mul_apply, Fin.sum_univ_two])
      rw [h1, Subgroup.mem_center_iff]; intro B; simp
    have hS'_not : S' ∉ Subgroup.zpowers R' := by
      rintro ⟨k, hk⟩
      have hmod : k ≡ (k.natMod (2 ^ (a - 2)) : ℤ) [ZMOD (2 ^ (a - 2) : ℕ)] := by
        rw [Int.ModEq, Int.natMod]; push_cast
        have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 2) := by positivity
        rw [Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne'), Int.emod_emod]
      have hk' : R' ^ k = R' ^ (k.natMod (2 ^ (a - 2))) :=
        (zpow_eq_zpow_iff_modEq.mpr (hR'_ord.symm ▸ hmod)).trans (zpow_natCast _ _)
      change R' ^ k = S' at hk; rw [hk'] at hk
      change QuotientGroup.mk ((mkDiagSL b) ^ _) = QuotientGroup.mk S_sl at hk
      rw [hmkS_pow, QuotientGroup.eq, hRinv_val] at hk
      have h1 := congr_arg Subtype.val (Subgroup.mem_center_iff.mp hk ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩)
      change Matrix.of ![![1, 1], ![0, 1]] * ((mkDiagSL (b ^ k.natMod (2 ^ (a - 2)))⁻¹).1 * S_sl.1) =
        ((mkDiagSL (b ^ k.natMod (2 ^ (a - 2)))⁻¹).1 * S_sl.1) * Matrix.of ![![1, 1], ![0, 1]] at h1
      have h00 := congr_fun (congr_fun h1 0) 0
      simp [mkDiagSL, S_sl, Matrix.mul_apply, Fin.sum_univ_two] at h00
    have hS'R' : S' * R' * S'⁻¹ = R'⁻¹ := by
      change QuotientGroup.mk (S_sl * mkDiagSL b * S_sl⁻¹) = QuotientGroup.mk (mkDiagSL b)⁻¹
      have hSinv : S_sl⁻¹ = -S_sl := by
        rw [inv_eq_iff_mul_eq_one]; apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
        ext i j
        rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
          simp [S_sl, Matrix.mul_apply, Fin.sum_univ_two]
      have h1 : S_sl * mkDiagSL b * S_sl⁻¹ = (mkDiagSL b)⁻¹ := by
        rw [hSinv, hRinv_val b]; apply Subtype.ext
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg]
        ext i j
        rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
          simp [mkDiagSL, S_sl, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h1]
    exact ⟨hfinish_PGL R S hR_ord hS2 hS_not hSR, hfinish_PSL R' S' hR'_ord hS'2 hS'_not hS'R'⟩
  · -- Case 2: q ≡ 3 (mod 4) => -1 is NOT a square in K, so L = {[[x, -y], [y, x]]} ≃ 𝔽_{q^2} is a field!
    have hneg1_nsq : ∀ x : K, x ^ 2 ≠ -1 := fun x hx => by
      have hx0 : x ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide)] at hx; exact one_ne_zero (neg_eq_zero.mp hx.symm)
      let xu : Kˣ := Units.mk0 x hx0
      have h4 : orderOf xu = 4 := by
        have h2 : xu ^ 2 = -1 := Units.ext hx
        have h4' : xu ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, h2]; simp
        have hne1 : xu ≠ 1 := fun h1 => by
          rw [h1, one_pow] at h2
          have h2' : (1 : K) = -1 := by simpa using congr_arg Units.val h2
          exact hchar2 (by linear_combination h2')
        have hne2 : xu ^ 2 ≠ 1 := fun h1 => by
          have h2' : (-1 : K) = 1 := by simpa using congr_arg Units.val (h2.symm.trans h1)
          exact hchar2 (by linear_combination -h2')
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf xu ∣ 2 ^ 2 from orderOf_dvd_of_pow_eq_one h4') with ⟨j, hj2, hj⟩
        have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hj012 with rfl | rfl | rfl
        · exact absurd (orderOf_eq_one_iff.mp hj) hne1
        · exact absurd (by have := pow_orderOf_eq_one xu; rwa [hj] at this) hne2
        · exact hj
      have hdvd : 4 ∣ q - 1 := by
        rw [← h4, show q - 1 = Fintype.card Kˣ by rw [Fintype.card_units, ← Nat.card_eq_fintype_card]]
        exact orderOf_dvd_card
      omega
    have hqp1_2 : (q + 1).factorization 2 = a - 1 := by
      have hqm1_v2 : (q - 1).factorization 2 = 1 := by
        have h2d : 2 ∣ q - 1 := by omega
        have h4nd : ¬ 4 ∣ q - 1 := by omega
        have hge1 := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2d
        have hlt2 : (q - 1).factorization 2 < 2 := by
          by_contra hge2; push Not at hge2
          exact h4nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hge2)
        omega
      have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
      have ha_eq : a = (q - 1).factorization 2 + (q + 1).factorization 2 := by
        dsimp only [a]; rw [hfac, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
      omega
    -- Build the quadratic field L = {[[x, -y], [y, x]] | x, y ∈ K} ≤ Mat_2(K)!
    let mkL (x y : K) : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![x, -y], ![y, x]]
    have hmkL_det : ∀ x y : K, (mkL x y).det = x ^ 2 + y ^ 2 := fun x y => by
      rw [Matrix.det_fin_two]; simp [mkL]; ring
    have hmkL_det_ne0 : ∀ x y : K, (x ≠ 0 ∨ y ≠ 0) → (mkL x y).det ≠ 0 := fun x y hxy h0 => by
      rw [hmkL_det] at h0
      by_cases hy : y = 0
      · subst hy; rw [zero_pow (by decide), add_zero] at h0
        rcases hxy with hx | hy'; exact hx (eq_zero_of_pow_eq_zero h0); exact hy' rfl
      · apply hneg1_nsq (x / y)
        rw [div_pow]; field_simp [hy]; linear_combination h0
    let L : Subring (Matrix (Fin 2) (Fin 2) K) :=
      { carrier := {M | ∃ x y : K, M = mkL x y}
        zero_mem' := ⟨0, 0, by ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [mkL]⟩
        one_mem' := ⟨1, 0, by ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [mkL]⟩
        add_mem' := by
          rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
          exact ⟨x₁ + x₂, y₁ + y₂, by ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [mkL]; ring⟩
        neg_mem' := by
          rintro _ ⟨x, y, rfl⟩
          exact ⟨-x, -y, by ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [mkL]⟩
        mul_mem' := by
          rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
          exact ⟨x₁ * x₂ - y₁ * y₂, x₁ * y₂ + y₁ * x₂, by
            ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
              simp [mkL, Matrix.mul_apply, Fin.sum_univ_two] <;> ring⟩ }
    have hL_comm : ∀ u v : L, u * v = v * u := by
      rintro ⟨_, x₁, y₁, rfl⟩ ⟨_, x₂, y₂, rfl⟩; apply Subtype.ext
      ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
        simp [mkL, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hL_nt : Nontrivial L := ⟨⟨1, 0, fun h => by have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0; simp at this⟩⟩
    letI : CommRing L := { (inferInstance : Ring L) with mul_comm := hL_comm }
    haveI : IsDomain L :=
      { mul_left_cancel_of_ne_zero := fun {u} hu v w hvw => by
          rcases u with ⟨_, x, y, rfl⟩
          have hxy : x ≠ 0 ∨ y ≠ 0 := by
            by_contra hall; push Not at hall; apply hu; apply Subtype.ext
            ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [mkL, hall.1, hall.2]
          obtain ⟨u', hu'⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (hmkL_det_ne0 x y hxy))
          have hdiff : mkL x y * (v.1 - w.1) = 0 := by rw [Matrix.mul_sub]; exact sub_eq_zero.mpr (congr_arg Subtype.val hvw)
          have h0 := congr_arg (u'.inv * ·) hdiff
          rw [← Matrix.mul_assoc, ← hu', u'.inv_val, Matrix.one_mul, Matrix.mul_zero] at h0
          exact Subtype.ext (sub_eq_zero.mp h0)
        mul_right_cancel_of_ne_zero := fun {u} hu v w hvw => by
          dsimp only at hvw; rw [mul_comm v u, mul_comm w u] at hvw
          rcases u with ⟨_, x, y, rfl⟩
          have hxy : x ≠ 0 ∨ y ≠ 0 := by
            by_contra hall; push Not at hall; apply hu; apply Subtype.ext
            ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [mkL, hall.1, hall.2]
          obtain ⟨u', hu'⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (hmkL_det_ne0 x y hxy))
          have hdiff : mkL x y * (v.1 - w.1) = 0 := by rw [Matrix.mul_sub]; exact sub_eq_zero.mpr (congr_arg Subtype.val hvw)
          have h0 := congr_arg (u'.inv * ·) hdiff
          rw [← Matrix.mul_assoc, ← hu', u'.inv_val, Matrix.one_mul, Matrix.mul_zero] at h0
          exact Subtype.ext (sub_eq_zero.mp h0) }
    letI : Field L := Finite.isField_of_domain L |>.toField
    have hL_card : Nat.card L = q ^ 2 := by
      let eL : K × K ≃ L :=
        { toFun := fun p => ⟨mkL p.1 p.2, ⟨p.1, p.2, rfl⟩⟩
          invFun := fun u => (u.1 0 0, u.1 1 0)
          left_inv := fun p => by ext <;> simp [mkL]
          right_inv := fun ⟨_, x, y, rfl⟩ => Subtype.ext (by ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [mkL]) }
      rw [← Nat.card_congr eL, Nat.card_prod, sq]
    -- Embed Lˣ into GL(2, K) and project to PGL(2, K): image T is cyclic of order q + 1!
    let toGL_L : Lˣ →* Matrix.GeneralLinearGroup (Fin 2) K :=
      { toFun := fun u => ⟨u.1.1, u⁻¹.1.1, congr_arg Subtype.val u.val_inv, congr_arg Subtype.val u.inv_val⟩
        map_one' := Units.ext rfl, map_mul' := fun _ _ => Units.ext rfl }
    let toPGL_L : Lˣ →* PGL(2, K) := Matrix.ProjGenLinGroup.mk.comp toGL_L
    have hker_L : Nat.card toPGL_L.ker = q - 1 := by
      let mkLu (c : Kˣ) : Lˣ :=
        ⟨⟨mkL c 0, ⟨c, 0, rfl⟩⟩, ⟨mkL c⁻¹ 0, ⟨c⁻¹, 0, rfl⟩⟩,
          Subtype.ext (by ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
            simp [mkL, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ c.ne_zero]),
          Subtype.ext (by ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
            simp [mkL, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ c.ne_zero])⟩
      let embK : Kˣ →* toPGL_L.ker :=
        { toFun := fun c => ⟨mkLu c,
            (QuotientGroup.eq_one_iff (N := Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K)) (toGL_L (mkLu c))).mpr
              (Subgroup.mem_center_iff.mpr fun B => Units.ext (by
                ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
                  simp [toGL_L, mkLu, mkL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]))⟩
          map_one' := Subtype.ext (Units.ext (Subtype.ext (by
            change mkL (1 : Kˣ) 0 = 1
            ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [mkL])))
          map_mul' := fun c₁ c₂ => Subtype.ext (Units.ext (Subtype.ext (by
            change mkL (c₁ * c₂ : Kˣ) 0 = mkL c₁ 0 * mkL c₂ 0
            ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
              simp [mkL, Matrix.mul_apply, Fin.sum_univ_two]))) }
      have hemb_inj : Function.Injective embK := fun c₁ c₂ h => Units.ext (by
        have := congr_fun (congr_fun (congr_arg (fun z : toPGL_L.ker => (z.1 : L).1) h) 0) 0; simpa [embK, mkLu, mkL] using this)
      have hemb_surj : Function.Surjective embK := fun ⟨u, hu⟩ => by
        obtain ⟨c, hc⟩ := gl2_center_eq_scalar (toGL_L u) ((QuotientGroup.eq_one_iff _).mp hu)
        refine ⟨c, Subtype.ext (Units.ext (Subtype.ext ?_))⟩
        have hM : u.1.1 = Matrix.scalar (Fin 2) (c : K) := congr_arg Units.val hc
        change mkL c 0 = u.1.1; rw [hM]; ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
          simp [mkL, Matrix.scalar_apply]
      rw [← Nat.card_congr (MulEquiv.ofBijective embK ⟨hemb_inj, hemb_surj⟩).toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_units, ← Nat.card_eq_fintype_card]
    have hT_card : Nat.card toPGL_L.range = q + 1 := by
      let _ : Fintype L := Fintype.ofFinite L
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup toPGL_L.ker
      have hLu : Nat.card Lˣ = q ^ 2 - 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hL_card]
      have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange toPGL_L).toEquiv, hker_L, hLu, hfac] at h1
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) h1.symm
    haveI : IsCyclic Lˣ := inferInstance
    have hT_cyc : IsCyclic toPGL_L.range :=
      isCyclic_of_surjective toPGL_L.rangeRestrict toPGL_L.rangeRestrict_surjective
    obtain ⟨gT, hgT⟩ := hT_cyc.exists_generator
    have hgT_ord : orderOf gT = q + 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hgT, hT_card]
    have hdvd_qp1 : 2 ^ (a - 1) ∣ q + 1 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr (le_of_eq hqp1_2.symm)
    let rT : toPGL_L.range := gT ^ ((q + 1) / 2 ^ (a - 1))
    let R : PGL(2, K) := rT.1
    have hR_ord : orderOf R = 2 ^ (a - 1) := by
      rw [Subgroup.orderOf_coe rT, orderOf_pow, hgT_ord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd_qp1),
        Nat.div_div_self hdvd_qp1 (by omega)]
    let S_gl : Matrix.GeneralLinearGroup (Fin 2) K :=
      ⟨Matrix.of ![![1, 0], ![0, -1]], Matrix.of ![![1, 0], ![0, -1]],
        by ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    let S : PGL(2, K) := Matrix.ProjGenLinGroup.mk S_gl
    have hSinv : S_gl⁻¹ = S_gl := by
      rw [inv_eq_iff_mul_eq_one]; apply Units.ext; ext i j
      rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [S_gl, Matrix.mul_apply, Fin.sum_univ_two]
    have hS2 : S ^ 2 = 1 := by
      rw [sq]; change Matrix.ProjGenLinGroup.mk (S_gl * S_gl) = 1
      have : S_gl * S_gl = 1 := by rw [← mul_inv_cancel S_gl, hSinv]
      rw [this]; rfl
    have hS_not_T : S ∉ toPGL_L.range := by
      rintro ⟨u, hu⟩
      have hdiff : toGL_L u * S_gl⁻¹ ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K) := by
        rw [← QuotientGroup.eq_one_iff]; change toPGL_L u * S⁻¹ = 1; rw [hu, mul_inv_cancel]
      obtain ⟨c, hc⟩ := gl2_center_eq_scalar _ hdiff
      rcases u.1.2 with ⟨x, y, hxy⟩
      have hM : mkL x y * S_gl.1 = Matrix.scalar (Fin 2) (c : K) := by
        have := congr_arg (fun M : Matrix.GeneralLinearGroup (Fin 2) K => (M : Matrix (Fin 2) (Fin 2) K)) hc
        simpa [toGL_L, hSinv, hxy] using this
      have h00 := congr_fun (congr_fun hM 0) 0; have h11 := congr_fun (congr_fun hM 1) 1
      simp [mkL, S_gl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply] at h00 h11
      have h2c : (2 : K) * (c : K) = 0 := by linear_combination -(h00 + h11)
      exact c.ne_zero ((mul_eq_zero.mp h2c).resolve_left hchar2)
    have hS_not : S ∉ Subgroup.zpowers R := fun h => hS_not_T ((Subgroup.zpowers_le.mpr rT.2) h)
    have hS_inverts_T : ∀ w ∈ toPGL_L.range, S * w * S⁻¹ = w⁻¹ := by
      rintro _ ⟨u, rfl⟩
      rcases u.1.2 with ⟨x, y, hxy⟩
      change (QuotientGroup.mk (S_gl * toGL_L u * S_gl⁻¹) : Matrix.GeneralLinearGroup (Fin 2) K ⧸ Subgroup.center _) =
        QuotientGroup.mk (toGL_L u)⁻¹
      rw [QuotientGroup.eq]
      have hprod : (S_gl * toGL_L u * S_gl⁻¹) * toGL_L u =
          Units.map (Matrix.scalar (Fin 2)).toMonoidHom (Matrix.GeneralLinearGroup.det (toGL_L u)) := Units.ext (by
        have hdet : (toGL_L u).1.det = x ^ 2 + y ^ 2 := by change u.1.1.det = _; rw [hxy, hmkL_det]
        ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
          simp [hSinv, toGL_L, hxy, mkL, S_gl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, hdet] <;> ring)
      have hinv_eq : (S_gl * toGL_L u * S_gl⁻¹)⁻¹ * (toGL_L u)⁻¹ =
          (Units.map (Matrix.scalar (Fin 2)).toMonoidHom (Matrix.GeneralLinearGroup.det (toGL_L u)))⁻¹ := by
        rw [← mul_inv_rev, ← hprod]
        have hcomm : toGL_L u * (S_gl * toGL_L u * S_gl⁻¹) = (S_gl * toGL_L u * S_gl⁻¹) * toGL_L u := by
          apply Units.ext; ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
            simp [hSinv, toGL_L, hxy, mkL, S_gl, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
        rw [hcomm]
      rw [hinv_eq, ← map_inv, Subgroup.mem_center_iff]; intro B; apply Units.ext
      ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, mul_comm]
    have hSR : S * R * S⁻¹ = R⁻¹ := hS_inverts_T R rT.2
    -- For PSL(2, K): embed toPGL.range of index 2 in PGL(2, K)!
    -- Both R and S lie OUTSIDE toPGL.range (since S_gl has det = -1, non-square, and R has order 2^(a-1) > pPart 2 |PSL|?
    -- Actually even cleaner: if R ∈ toPGL.range then R has order 2^(a-1) dividing pPart 2 |PSL| = 2^(a-1), which is IMPOSSIBLE?
    -- Wait: 2^(a-1) DOES divide 2^(a-1)! So let's check det(R) directly: R has order 2^(a-1) = pPart 2 (q+1),
    -- so its preimage u ∈ Lˣ has order divisible by 2^a (since |Lˣ| = (q-1)(q+1) has 2-part 2^a and |Kˣ| has 2-part 2),
    -- hence det(u) = u^(q+1) is a non-square in Kˣ! Therefore R ∉ toPGL.range AND S ∉ toPGL.range,
    -- so R^2 ∈ toPGL.range (order 2^(a-2)) and R * S ∈ toPGL.range (order 2)!
    let φ := Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)
    have hφ_inj : Function.Injective φ := (card_PSL2_field_odd K hchar2).2
    have hφ_idx2 : φ.range.index = 2 := by
      have h1 := Subgroup.card_mul_index φ.range
      rw [← Nat.card_congr (MulEquiv.ofBijective φ.rangeRestrict ⟨fun x y h => hφ_inj (congr_arg Subtype.val h), φ.rangeRestrict_surjective⟩).toEquiv,
        card_PGL2_field K, ← (card_PSL2_field_odd K hchar2).1] at h1
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (by linarith)
    have hφ_norm : φ.range.Normal := Subgroup.normal_of_index_eq_two hφ_idx2
    have hsq_in : ∀ g : PGL(2, K), g ^ 2 ∈ φ.range := fun g => by
      have h1 : (QuotientGroup.mk g : PGL(2, K) ⧸ φ.range) ^ 2 = 1 := by
        let _ : Fintype (PGL(2, K) ⧸ φ.range) := Fintype.ofFinite _
        have hc : Fintype.card (PGL(2, K) ⧸ φ.range) = 2 := by rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hφ_idx2]
        have hpow : (QuotientGroup.mk g : PGL(2, K) ⧸ φ.range) ^ Fintype.card (PGL(2, K) ⧸ φ.range) = 1 := pow_card_eq_one
        rwa [hc] at hpow
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1; exact h1
    have hS_not_PSL : S ∉ φ.range := by
      rintro ⟨x, hx⟩; induction x using QuotientGroup.induction_on with
      | H A =>
        have hdiff : Matrix.SpecialLinearGroup.toGL A * S_gl⁻¹ ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K) := by
          rw [← QuotientGroup.eq_one_iff]; change φ (QuotientGroup.mk A) * S⁻¹ = 1; rw [hx, mul_inv_cancel]
        obtain ⟨c, hc⟩ := gl2_center_eq_scalar _ hdiff
        have hdet := congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 2) K => u.1.det) hc
        have hA_det : (Matrix.SpecialLinearGroup.toGL A).1.det = 1 := A.2
        have hsc_det : (Units.map (Matrix.scalar (Fin 2)).toMonoidHom c).1.det = (c : K) ^ 2 := by
          change (Matrix.scalar (Fin 2) (c : K)).det = _; rw [Matrix.det_fin_two]; simp [Matrix.scalar_apply, sq]
        rw [Units.val_mul, hSinv, Matrix.det_mul, hA_det, one_mul, hsc_det] at hdet
        have hdetS : S_gl.1.det = -1 := by rw [Matrix.det_fin_two]; simp [S_gl]
        rw [hdetS] at hdet; exact hneg1_nsq (c : K) hdet.symm
    have hR_not_PSL : R ∉ φ.range := by
      -- If R ∈ φ.range, then T ∩ φ.range contains R of order 2^(a-1), wait: T ≃ C_{q+1}, so if R ∈ φ.range,
      -- then its lift u ∈ Lˣ has det(u) ∈ (Kˣ)^2; yet det(u) = N_{L/K}(u) = u^(q+1) has order dividing (q-1)/2 (odd!),
      -- so u^((q+1)*(q-1)/2) = 1, meaning u ∈ (Lˣ)^2! Then R = toPGL_L(u) = (toPGL_L v)^2 ∈ T^2, impossible since
      -- orderOf R = 2^(a-1) = pPart 2 |T|!
      rintro ⟨x, hx⟩; induction x using QuotientGroup.induction_on with
      | H A =>
        obtain ⟨u, hu⟩ := rT.2
        have hdiff : Matrix.SpecialLinearGroup.toGL A * (toGL_L u)⁻¹ ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K) := by
          rw [← QuotientGroup.eq_one_iff]; change φ (QuotientGroup.mk A) * (toPGL_L u)⁻¹ = 1; rw [hx, hu, mul_inv_cancel]
        obtain ⟨c, hc⟩ := gl2_center_eq_scalar _ hdiff
        have hdet := congr_arg (fun z : Matrix.GeneralLinearGroup (Fin 2) K => z.1.det) hc
        have hu_det : (toGL_L u).1.det = ((c⁻¹ : Kˣ) : K) ^ 2 := by
          have hA_det : (Matrix.SpecialLinearGroup.toGL A).1.det = 1 := A.2
          have hsc_det : (Units.map (Matrix.scalar (Fin 2)).toMonoidHom c).1.det = (c : K) ^ 2 := by
            change (Matrix.scalar (Fin 2) (c : K)).det = _; rw [Matrix.det_fin_two]; simp [Matrix.scalar_apply, sq]
          rw [Units.val_mul, Matrix.det_mul, hA_det, one_mul, hsc_det] at hdet
          have hinv_det : (toGL_L u)⁻¹.1.det * (toGL_L u).1.det = 1 := by
            rw [← Matrix.det_mul]; have : (toGL_L u)⁻¹.1 * (toGL_L u).1 = 1 := congr_arg Units.val (inv_mul_cancel _); rw [this, Matrix.det_one]
          rw [hdet] at hinv_det
          apply mul_left_cancel₀ (pow_ne_zero 2 c.ne_zero)
          rw [hinv_det, ← mul_pow, Units.val_inv_eq_inv_val, mul_inv_cancel₀ c.ne_zero, one_pow]
        -- In Lˣ, u^(q+1) = scalar(det(u))!
        have hu_qp1 : toGL_L (u ^ (q + 1)) = Units.map (Matrix.scalar (Fin 2)).toMonoidHom (Matrix.GeneralLinearGroup.det (toGL_L u)) := by
          -- Over L (field of size q^2), the Frobenius w ↦ w^q on mkL x y sends (x, y) ↦ (x, -y) = S_gl * mkL x y * S_gl⁻¹!
          rcases u.1.2 with ⟨x, y, hxy⟩
          have hconj_u : (S_gl * toGL_L u * S_gl⁻¹) * toGL_L u =
              Units.map (Matrix.scalar (Fin 2)).toMonoidHom (Matrix.GeneralLinearGroup.det (toGL_L u)) := Units.ext (by
            have hdet' : (toGL_L u).1.det = x ^ 2 + y ^ 2 := by change u.1.1.det = _; rw [hxy, hmkL_det]
            ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
              simp [hSinv, toGL_L, hxy, mkL, S_gl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, hdet'] <;> ring)
          have hfrob_u : (toGL_L (u ^ q)).1 = (S_gl * toGL_L u * S_gl⁻¹).1 := by
            have hxp : x ^ q = x := by rw [show q = Fintype.card K from Nat.card_eq_fintype_card]; exact FiniteField.pow_card x
            have hyp : y ^ q = y := by rw [show q = Fintype.card K from Nat.card_eq_fintype_card]; exact FiniteField.pow_card y
            -- u = x • 1 + y • J where J = mkL 0 1 has J^2 = -1; in char p, (x + y J)^q = x^q + y^q J^q = x - y J (since q ≡ 3 mod 4)!
            let J : L := ⟨mkL 0 1, ⟨0, 1, rfl⟩⟩
            have hJ2 : J ^ 2 = -1 := Subtype.ext (by rw [sq]; ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
              simp [J, mkL, Matrix.mul_apply, Fin.sum_univ_two])
            have hJq : J ^ q = -J := by
              obtain ⟨k, hk⟩ : ∃ k, q = 4 * k + 3 := ⟨q / 4, by omega⟩
              rw [hk, pow_add, pow_mul, show J ^ 4 = 1 by rw [show 4 = 2 * 2 by decide, pow_mul, hJ2]; simp, one_pow, one_mul,
                show J ^ 3 = J ^ 2 * J by ring, hJ2, neg_one_mul]
            let xL : L := ⟨mkL x 0, ⟨x, 0, rfl⟩⟩
            let yL : L := ⟨mkL y 0, ⟨y, 0, rfl⟩⟩
            have hu_eq : (u : L) = xL + yL * J := Subtype.ext (by
              change u.1.1 = mkL x 0 + mkL y 0 * mkL 0 1; rw [hxy]
              ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
                simp [mkL, Matrix.mul_apply, Fin.sum_univ_two])
            -- (xL + yL * J)^q = xL^q + yL^q * J^q because q is a power of char(L) = char(K)!
            obtain ⟨p, hp⟩ := CharP.exists K
            have hp_prime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right fun h0 => by
              subst h0; have := CharP.charP_to_charZero K; exact not_finite K
            obtain ⟨f, _, hfcard⟩ := FiniteField.card K p
            have hnatL : ∀ n : ℕ, (n : L) = ⟨mkL (n : K) 0, ⟨n, 0, rfl⟩⟩ := fun n => by
              induction n with
              | zero => apply Subtype.ext; ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [mkL]
              | succ n ih =>
                rw [Nat.cast_succ, Nat.cast_succ, ih]; apply Subtype.ext; ext i j
                rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [mkL]
            haveI : CharP L p := ⟨fun n => by
              rw [← CharP.cast_eq_zero_iff K p n, hnatL n]; constructor
              · intro h0; have := congr_fun (congr_fun (congr_arg Subtype.val h0) 0) 0; simpa [mkL] using this
              · intro h0; apply Subtype.ext; ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
                  simp [mkL, h0]⟩
            haveI : Fact p.Prime := ⟨hp_prime⟩
            have hq_pf : q = p ^ (f : ℕ) := by dsimp only [q]; rw [Nat.card_eq_fintype_card]; exact hfcard
            have hpow_add : (xL + yL * J) ^ q = xL ^ q + (yL * J) ^ q := by
              rw [hq_pf, add_pow_char_pow]
            have hxLq : xL ^ q = xL := by
              have h1 : ∀ n : ℕ, (xL ^ n).1 = mkL (x ^ n) 0 := fun n => by
                induction n with
                | zero => ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [mkL]
                | succ n ih => rw [pow_succ, pow_succ]; change (xL ^ n).1 * xL.1 = _; rw [ih]
                               ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
                                 simp [xL, mkL, Matrix.mul_apply, Fin.sum_univ_two]
              apply Subtype.ext; rw [h1 q, hxp]
            have hyLq : yL ^ q = yL := by
              have h1 : ∀ n : ℕ, (yL ^ n).1 = mkL (y ^ n) 0 := fun n => by
                induction n with
                | zero => ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;> simp [mkL]
                | succ n ih => rw [pow_succ, pow_succ]; change (yL ^ n).1 * yL.1 = _; rw [ih]
                               ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
                                 simp [yL, mkL, Matrix.mul_apply, Fin.sum_univ_two]
              apply Subtype.ext; rw [h1 q, hyp]
            change ((u : L) ^ q).1 = _
            rw [hu_eq, hpow_add, mul_pow, hxLq, hyLq, hJq]
            ext i j; rcases fin2_cases_s i with rfl | rfl <;> rcases fin2_cases_s j with rfl | rfl <;>
              simp [hSinv, toGL_L, hxy, xL, yL, J, mkL, S_gl, Matrix.mul_apply, Fin.sum_univ_two]
          rw [pow_succ, map_mul]; apply Units.ext; change (toGL_L (u ^ q)).1 * (toGL_L u).1 = _
          rw [hfrob_u]; exact congr_arg Units.val hconj_u
        -- Since det(u) = (c⁻¹)^2, det(u)^((q-1)/2) = (c⁻¹)^(q-1) = 1, so u^((q^2-1)/2) = 1 => u ∈ (Lˣ)^2!
        have hu_half : u ^ ((q ^ 2 - 1) / 2) = 1 := by
          have hmul_half : (q + 1) * ((q - 1) / 2) = (q ^ 2 - 1) / 2 := by
            have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
            have h2d : 2 ∣ q - 1 := by omega
            rcases h2d with ⟨t, ht⟩; rw [hfac, ht, Nat.mul_div_cancel_left t (by decide), show (q + 1) * (2 * t) = 2 * ((q + 1) * t) by ring,
              Nat.mul_div_cancel_left _ (by decide)]
          rw [← hmul_half, pow_mul]
          have hgl1 : toGL_L ((u ^ (q + 1)) ^ ((q - 1) / 2)) = 1 := by
            rw [map_pow, hu_qp1, ← map_pow]
            have hdet_half : (Matrix.GeneralLinearGroup.det (toGL_L u)) ^ ((q - 1) / 2) = 1 := by
              apply Units.ext; change (toGL_L u).1.det ^ ((q - 1) / 2) = 1
              rw [hu_det, ← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega]
              have h1 : (c⁻¹) ^ (q - 1) = 1 := by
                rw [show q - 1 = Fintype.card Kˣ by rw [Fintype.card_units, ← Nat.card_eq_fintype_card]]; exact pow_card_eq_one
              exact congr_arg Units.val h1
            rw [hdet_half, map_one]
          exact Units.ext (Subtype.ext (congr_arg Units.val hgl1))
        -- Every element u ∈ Lˣ with u^((q^2-1)/2) = 1 is a square in Lˣ (cyclic of even order q^2 - 1)!
        obtain ⟨gL, hgL⟩ := (inferInstance : IsCyclic Lˣ).exists_generator
        let _ : Fintype L := Fintype.ofFinite L
        have hgL_ord : orderOf gL = q ^ 2 - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hgL, Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hL_card]
        obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hgL u)
        have hdvd : ((q ^ 2 - 1 : ℕ) : ℤ) ∣ t * ((q ^ 2 - 1) / 2 : ℕ) := by
          conv_lhs => rw [← hgL_ord]
          apply orderOf_dvd_iff_zpow_eq_one.mpr
          rw [zpow_mul, ht, zpow_natCast]; exact hu_half
        have h2t : (2 : ℤ) ∣ t := by
          have h2eq : ((q ^ 2 - 1 : ℕ) : ℤ) = ((q ^ 2 - 1) / 2 : ℕ) * 2 := by
            have h2d : 2 ∣ q ^ 2 - 1 := dvd_trans (by decide : 2 ∣ 8) h8_dvd
            have h := (Nat.mul_div_cancel' h2d).symm
            rw [mul_comm] at h
            exact_mod_cast h
          rw [h2eq] at hdvd
          have hpos : (0 : ℤ) < ((q ^ 2 - 1) / 2 : ℕ) := by
            have : 0 < (q ^ 2 - 1) / 2 := by omega
            exact_mod_cast this
          exact (mul_dvd_mul_iff_right hpos.ne').mp (by rw [mul_comm] at hdvd; exact hdvd)
        rcases h2t with ⟨s, rfl⟩
        have hR_sq : ∃ w : toPGL_L.range, w ^ 2 = rT := ⟨⟨toPGL_L (gL ^ s), ⟨gL ^ s, rfl⟩⟩, Subtype.ext (by
          change toPGL_L (gL ^ s) ^ 2 = R
          rw [← map_pow, ← zpow_natCast, ← zpow_mul, show s * (2 : ℕ) = 2 * s by ring, ht, hu])⟩
        obtain ⟨w, hw⟩ := hR_sq
        -- Yet rT = gT^((q+1)/2^(a-1)) has order 2^(a-1) = pPart 2 |T|, so w would have order 2^a ∣ q+1, contradiction!
        have hw_ord : orderOf w = 2 ^ a := by
          have hw2 : w ^ 2 = rT := hw
          have hrT_ord : orderOf rT = 2 ^ (a - 1) := by rw [← Subgroup.orderOf_coe rT]; exact hR_ord
          have h1 : orderOf (w ^ 2) = orderOf w / Nat.gcd (orderOf w) 2 := orderOf_pow (n := 2) w
          rw [hw2, hrT_ord] at h1
          have h2dvd_w : 2 ∣ orderOf w := by
            by_contra hnd; have hgcd : Nat.gcd (orderOf w) 2 = 1 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnd).symm
            rw [hgcd, Nat.div_one] at h1; exact hnd (h1 ▸ dvd_pow_self 2 (by omega))
          rw [Nat.gcd_eq_right h2dvd_w] at h1
          have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', show a - 1 + 1 = a by omega]
          omega
        have hdvd_T : 2 ^ a ∣ q + 1 := by
          let _ : Fintype toPGL_L.range := Fintype.ofFinite _
          rw [← hw_ord, ← hT_card, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hdvd_T
        omega
    -- Since both R, S ∉ φ.range (index 2), R^2 ∈ φ.range AND R * S ∈ φ.range!
    have hRS_in : R * S ∈ φ.range := by
      let _ : Fintype (PGL(2, K) ⧸ φ.range) := Fintype.ofFinite _
      have hc : Nat.card (PGL(2, K) ⧸ φ.range) = 2 := by rw [← Subgroup.index_eq_card, hφ_idx2]
      have hneR : (QuotientGroup.mk R : PGL(2, K) ⧸ φ.range) ≠ 1 := fun h => hR_not_PSL ((QuotientGroup.eq_one_iff R).mp h)
      have hneS : (QuotientGroup.mk S : PGL(2, K) ⧸ φ.range) ≠ 1 := fun h => hS_not_PSL ((QuotientGroup.eq_one_iff S).mp h)
      have heq : (QuotientGroup.mk R : PGL(2, K) ⧸ φ.range) = QuotientGroup.mk S := by
        by_contra hne
        let emb : Fin 3 → PGL(2, K) ⧸ φ.range := ![1, QuotientGroup.mk R, QuotientGroup.mk S]
        have hinj : Function.Injective emb := by
          intro i j hij; have hf3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
          rcases hf3 i with rfl | rfl | rfl <;> rcases hf3 j with rfl | rfl | rfl
          · rfl
          · exact absurd hij.symm hneR
          · exact absurd hij.symm hneS
          · exact absurd hij hneR
          · rfl
          · exact absurd hij hne
          · exact absurd hij hneS
          · exact absurd hij.symm hne
          · rfl
        have hle := Nat.card_le_card_of_injective emb hinj; rw [Nat.card_fin, hc] at hle; omega
      have h1 : (QuotientGroup.mk (R * S) : PGL(2, K) ⧸ φ.range) = 1 := by
        rw [QuotientGroup.mk_mul, heq, ← sq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hsq_in S
      exact (QuotientGroup.eq_one_iff (R * S)).mp h1
    obtain ⟨R', hR'⟩ := hsq_in R
    obtain ⟨S', hS'⟩ := hRS_in
    have hR'_ord : orderOf R' = 2 ^ (a - 2) := by
      have h1 := orderOf_injective φ hφ_inj R'
      change orderOf (φ R') = orderOf R' at h1
      rw [← h1, hR', orderOf_pow, hR_ord, show 2 ^ (a - 1) = 2 * 2 ^ (a - 2) by rw [← pow_succ', show a - 2 + 1 = a - 1 by omega],
        Nat.gcd_eq_right (dvd_mul_right 2 _), Nat.mul_div_cancel_left _ (by decide)]
    have hS'2 : S' ^ 2 = 1 := hφ_inj (by
      rw [map_pow, map_one, hS', sq]
      calc R * S * (R * S) = R * (S * R * S⁻¹) * (S * S) := by group
        _ = R * R⁻¹ * 1 := by rw [hSR, ← sq, hS2]
        _ = 1 := by group)
    have hS'_not : S' ∉ Subgroup.zpowers R' := fun ⟨k, hk⟩ => hS_not (by
      have h1 : (R ^ 2) ^ k = R * S := by have := congr_arg φ hk; simpa [map_zpow, hR', hS'] using this
      refine ⟨2 * k - 1, ?_⟩
      change R ^ (2 * k - 1) = S
      rw [show 2 * k - 1 = -1 + 2 * k by ring, zpow_add, zpow_neg_one, zpow_mul, zpow_ofNat, h1]; group)
    have hS'R' : S' * R' * S'⁻¹ = R'⁻¹ := hφ_inj (by
      rw [map_mul, map_mul, map_inv, map_inv, hS', hR']
      calc R * S * R ^ 2 * (R * S)⁻¹ = R * (S * R * S⁻¹) ^ 2 * R⁻¹ := by rw [conj_pow]; group
        _ = R * (R⁻¹) ^ 2 * R⁻¹ := by rw [hSR]
        _ = (R ^ 2)⁻¹ := by rw [inv_pow, sq]; group)
    exact ⟨hfinish_PGL R S hR_ord hS2 hS_not hSR, hfinish_PSL R' S' hR'_ord hS'2 hS'_not hS'R'⟩

end Rukolaine.Proofs
