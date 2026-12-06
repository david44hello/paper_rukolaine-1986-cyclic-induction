/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Defs.SolvableDefs
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.Theorem11
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.CentralizerInertia
public import Rukolaine.Proofs.TausskyMaxClass
public import Rukolaine.Proofs.TausskyTheorem
public import Rukolaine.Proofs.HeisenbergLocal
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow

/-!
# Normal Sylow `p`-Subgroups (Proposition 3.1) and Core / Fitting Subgroup Foundations

This module proves **Proposition 3.1** (`prop_3_1_normal_sylow_proved`, CFSG-free, zero external
hypotheses): if a finite group `G` satisfies `(R)` and has a normal Sylow `p`-subgroup `P ◁ G`,
then `(P, N_G(P))` belongs to Table 2 (`InSolvableSylowTable p P`).

It also provides reusable foundations on `corePSubgroup` (`O_p`), `corePPrimeSubgroup` (`O_{p'}`),
`fittingSubgroup` (`F(G)`), and `solvableRadical` (`Sol(G)`) for `CoprimeReduction.lean` and
`SolvableNonnormal.lean`.
-/

@[expose] public section

noncomputable section

open scoped Classical BigOperators commutatorElement

namespace Rukolaine.Proofs

/-! ## Section 1: Class-2 Odd `p`-Groups of Abelianization `C_p^2` -/

section Class2OddPGroup

private lemma commutator_mul_left_of_central {Q : Type*} [Group Q]
    (hC : commutator Q ≤ Subgroup.center Q) (x y z : Q) :
    ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  have hcz : ∀ u v : Q, ⁅u, v⁆ ∈ Subgroup.center Q := fun u v =>
    hC (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v))
  have hcomm_yz := Subgroup.mem_center_iff.mp (hcz y z)
  calc ⁅x * y, z⁆
      = x * (y * z * y⁻¹ * z⁻¹) * z * x⁻¹ * z⁻¹ := by simp [commutatorElement_def, mul_assoc]
    _ = x * ⁅y, z⁆ * z * x⁻¹ * z⁻¹ := rfl
    _ = ⁅y, z⁆ * x * z * x⁻¹ * z⁻¹ := by rw [← hcomm_yz x]
    _ = ⁅y, z⁆ * (x * z * x⁻¹ * z⁻¹) := by simp [mul_assoc]
    _ = ⁅y, z⁆ * ⁅x, z⁆ := rfl
    _ = ⁅x, z⁆ * ⁅y, z⁆ := (hcomm_yz ⁅x, z⁆).symm

private lemma commutator_mul_right_of_central {Q : Type*} [Group Q]
    (hC : commutator Q ≤ Subgroup.center Q) (x y z : Q) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  have hcz : ∀ u v : Q, ⁅u, v⁆ ∈ Subgroup.center Q := fun u v =>
    hC (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v))
  have hcomm_xz := Subgroup.mem_center_iff.mp (hcz x z)
  calc ⁅x, y * z⁆
      = x * y * (z * x⁻¹ * z⁻¹) * y⁻¹ := by simp [commutatorElement_def, mul_assoc]
    _ = x * y * x⁻¹ * (x * z * x⁻¹ * z⁻¹) * y⁻¹ := by simp [mul_assoc]
    _ = x * y * x⁻¹ * ⁅x, z⁆ * y⁻¹ := rfl
    _ = x * y * x⁻¹ * (y⁻¹ * ⁅x, z⁆) := by rw [mul_assoc (x * y * x⁻¹), ← hcomm_xz y⁻¹]
    _ = (x * y * x⁻¹ * y⁻¹) * ⁅x, z⁆ := by simp [mul_assoc]
    _ = ⁅x, y⁆ * ⁅x, z⁆ := rfl

private lemma commutator_pow_left_of_central {Q : Type*} [Group Q]
    (hC : commutator Q ≤ Subgroup.center Q) (x y : Q) (k : ℕ) :
    ⁅x ^ k, y⁆ = ⁅x, y⁆ ^ k := by
  induction k with
  | zero => simp [commutatorElement_def]
  | succ k ih =>
    rw [pow_succ, commutator_mul_left_of_central hC, ih, pow_succ]

private lemma commutator_pow_right_of_central {Q : Type*} [Group Q]
    (hC : commutator Q ≤ Subgroup.center Q) (x y : Q) (k : ℕ) :
    ⁅x, y ^ k⁆ = ⁅x, y⁆ ^ k := by
  induction k with
  | zero => simp [commutatorElement_def]
  | succ k ih =>
    rw [pow_succ, commutator_mul_right_of_central hC, ih, pow_succ]

private lemma commutator_inv_left_of_central {Q : Type*} [Group Q]
    (hC : commutator Q ≤ Subgroup.center Q) (x y : Q) :
    ⁅x⁻¹, y⁆ = ⁅x, y⁆⁻¹ := by
  have h1 : ⁅x⁻¹ * x, y⁆ = ⁅x⁻¹, y⁆ * ⁅x, y⁆ := commutator_mul_left_of_central hC x⁻¹ x y
  rw [inv_mul_cancel, commutatorElement_one_left] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

private lemma commutator_inv_right_of_central {Q : Type*} [Group Q]
    (hC : commutator Q ≤ Subgroup.center Q) (x y : Q) :
    ⁅x, y⁻¹⁆ = ⁅x, y⁆⁻¹ := by
  have h1 : ⁅x, y⁻¹ * y⁆ = ⁅x, y⁻¹⁆ * ⁅x, y⁆ := commutator_mul_right_of_central hC x y⁻¹ y
  rw [inv_mul_cancel, commutatorElement_one_right] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

private lemma commutator_zpow_left_of_central {Q : Type*} [Group Q]
    (hC : commutator Q ≤ Subgroup.center Q) (x y : Q) (k : ℤ) :
    ⁅x ^ k, y⁆ = ⁅x, y⁆ ^ k := by
  cases k with
  | ofNat n => simpa using commutator_pow_left_of_central hC x y n
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [commutator_inv_left_of_central hC, commutator_pow_left_of_central hC]

private lemma commutator_zpow_right_of_central {Q : Type*} [Group Q]
    (hC : commutator Q ≤ Subgroup.center Q) (x y : Q) (k : ℤ) :
    ⁅x, y ^ k⁆ = ⁅x, y⁆ ^ k := by
  cases k with
  | ofNat n => simpa using commutator_pow_right_of_central hC x y n
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [commutator_inv_right_of_central hC, commutator_pow_right_of_central hC]

private lemma commutator_swap_eq_inv {Q : Type*} [Group Q] (x y : Q) :
    ⁅y, x⁆ = ⁅x, y⁆⁻¹ := by
  simp [commutatorElement_def, mul_assoc]

private lemma mul_pow_of_commutator_central {Q : Type*} [Group Q]
    (hC : commutator Q ≤ Subgroup.center Q) (x y : Q) (k : ℕ) :
    (x * y) ^ k = x ^ k * y ^ k * ⁅y, x⁆ ^ (k * (k - 1) / 2) := by
  have hcz : ⁅y, x⁆ ∈ Subgroup.center Q :=
    hC (Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x))
  have hyx_comm : ∀ g : Q, g * ⁅y, x⁆ = ⁅y, x⁆ * g := Subgroup.mem_center_iff.mp hcz
  have hmove : ∀ m : ℕ, y ^ m * x = x * y ^ m * ⁅y, x⁆ ^ m := fun m => by
    have h1 : ⁅y ^ m, x⁆ = y ^ m * x * (y ^ m)⁻¹ * x⁻¹ := rfl
    rw [commutator_pow_left_of_central hC] at h1
    have h2 : ⁅y, x⁆ ^ m * (x * y ^ m) = y ^ m * x := by
      rw [h1]; group
    have hcomm_pow : ∀ g : Q, g * ⁅y, x⁆ ^ m = ⁅y, x⁆ ^ m * g :=
      Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hcz m)
    rw [← h2, ← hcomm_pow]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    have hcomm_pow : ∀ g : Q, g * ⁅y, x⁆ ^ (k * (k - 1) / 2) = ⁅y, x⁆ ^ (k * (k - 1) / 2) * g :=
      Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hcz _)
    have htri : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
      cases k with
      | zero => simp
      | succ n =>
        have h1 : (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by ring
        rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by decide)]; ring
    calc x ^ k * y ^ k * ⁅y, x⁆ ^ (k * (k - 1) / 2) * (x * y)
        = x ^ k * (y ^ k * x) * y * ⁅y, x⁆ ^ (k * (k - 1) / 2) := by
          rw [mul_assoc (x ^ k * y ^ k), ← hcomm_pow (x * y)]; group
      _ = x ^ k * (x * y ^ k * ⁅y, x⁆ ^ k) * y * ⁅y, x⁆ ^ (k * (k - 1) / 2) := by rw [hmove k]
      _ = x ^ (k + 1) * y ^ (k + 1) * (⁅y, x⁆ ^ k * ⁅y, x⁆ ^ (k * (k - 1) / 2)) := by
          have hc1 := Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hcz k) y
          rw [pow_succ, pow_succ]
          calc x ^ k * (x * y ^ k * ⁅y, x⁆ ^ k) * y * ⁅y, x⁆ ^ (k * (k - 1) / 2)
              = x ^ k * x * y ^ k * (⁅y, x⁆ ^ k * y) * ⁅y, x⁆ ^ (k * (k - 1) / 2) := by group
            _ = x ^ k * x * y ^ k * (y * ⁅y, x⁆ ^ k) * ⁅y, x⁆ ^ (k * (k - 1) / 2) := by rw [← hc1]
            _ = x ^ k * x * (y ^ k * y) * (⁅y, x⁆ ^ k * ⁅y, x⁆ ^ (k * (k - 1) / 2)) := by group
      _ = x ^ (k + 1) * y ^ (k + 1) * ⁅y, x⁆ ^ ((k + 1) * k / 2) := by
          rw [← pow_add, htri]

/-- Structure of a nonabelian class-2 `p`-group `Q` (`p` odd prime) with `Q / Q' ≃* C_p^2`:
`|Q'| = p`, `|Q| = p^3`, every commutator has order dividing `p`, and `(x * y)^p = x^p * y^p`. -/
private lemma class2_odd_structure {Q : Type*} [Group Q] [Finite Q]
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hQp : IsPGroup p Q) (hna : ¬ IsMulCommutative Q)
    (hC : commutator Q ≤ Subgroup.center Q)
    (eAb : Abelianization Q ≃* Multiplicative (Fin 2 → ZMod p)) :
    ∃ a b : Q,
      eAb (Abelianization.of a) = Multiplicative.ofAdd ![1, 0] ∧
      eAb (Abelianization.of b) = Multiplicative.ofAdd ![0, 1] ∧
      ⁅a, b⁆ ≠ 1 ∧
      orderOf ⁅a, b⁆ = p ∧
      commutator Q = Subgroup.zpowers ⁅a, b⁆ ∧
      Nat.card (commutator Q) = p ∧
      Nat.card Q = p ^ 3 ∧
      (∀ x y : Q, (x * y) ^ p = x ^ p * y ^ p) := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (eAb.symm (Multiplicative.ofAdd ![1, 0]))
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (eAb.symm (Multiplicative.ofAdd ![0, 1]))
  have ha_ab : eAb (Abelianization.of a) = Multiplicative.ofAdd ![1, 0] := by
    have : Abelianization.of a = eAb.symm (Multiplicative.ofAdd ![1, 0]) := ha
    rw [this, eAb.apply_symm_apply]
  have hb_ab : eAb (Abelianization.of b) = Multiplicative.ofAdd ![0, 1] := by
    have : Abelianization.of b = eAb.symm (Multiplicative.ofAdd ![0, 1]) := hb
    rw [this, eAb.apply_symm_apply]
  -- Every element of `Q` lies in `Subgroup.closure {a, b}` (by `eq_top_of_sup_commutator_eq_top`)!
  have hgen : Subgroup.closure ({a, b} : Set Q) = ⊤ := by
    apply eq_top_of_sup_commutator_eq_top hp hQp
    rw [eq_top_iff]
    intro x _
    -- Write `eAb (of x) = ![c0, c1]`, so `x * (a^c0.val * b^c1.val)⁻¹ ∈ commutator Q`!
    set v : Fin 2 → ZMod p := Multiplicative.toAdd (eAb (Abelianization.of x))
    let w : Q := a ^ (v 0).val * b ^ (v 1).val
    have hw_mem : w ∈ Subgroup.closure ({a, b} : Set Q) :=
      mul_mem (pow_mem (Subgroup.subset_closure (Set.mem_insert a _)) _)
        (pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton b))) _)
    have hw_ab : Abelianization.of x = Abelianization.of w := by
      apply eAb.injective
      apply Multiplicative.toAdd.injective
      dsimp only [w]
      rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, ha_ab, hb_ab]
      ext i; fin_cases i <;> simp [v]
    have hdiff : x * w⁻¹ ∈ commutator Q := by
      have h1 : Abelianization.of (x * w⁻¹) = 1 := by rw [map_mul, map_inv, hw_ab, mul_inv_cancel]
      exact (QuotientGroup.eq_one_iff (x * w⁻¹)).mp h1
    have hx : x = (x * w⁻¹) * w := by group
    rw [hx]
    exact mul_mem (Subgroup.mem_sup_right hdiff) (Subgroup.mem_sup_left hw_mem)
  -- `commutator Q = Subgroup.zpowers ⁅a, b⁆`!
  have hcomm_eq : commutator Q = Subgroup.zpowers ⁅a, b⁆ := by
    apply le_antisymm
    · rw [commutator, Subgroup.commutator_le]
      intro x _ y _
      -- Induct on `x ∈ closure {a, b}` and `y ∈ closure {a, b}` using bi-multiplicativity of `⁅·, ·⁆`!
      have hx_mem : x ∈ Subgroup.closure ({a, b} : Set Q) := hgen ▸ Subgroup.mem_top x
      have hy_mem : y ∈ Subgroup.closure ({a, b} : Set Q) := hgen ▸ Subgroup.mem_top y
      have hgen_comm : ∀ u ∈ ({a, b} : Set Q), ∀ v ∈ ({a, b} : Set Q),
          ⁅u, v⁆ ∈ Subgroup.zpowers ⁅a, b⁆ := by
        intro u hu v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
        · simp
        · exact Subgroup.mem_zpowers ⁅a, b⁆
        · rw [show ⁅b, a⁆ = ⁅a, b⁆⁻¹ from commutator_swap_eq_inv a b]
          exact inv_mem (Subgroup.mem_zpowers ⁅a, b⁆)
        · simp
      have hright : ∀ u ∈ ({a, b} : Set Q), ⁅u, y⁆ ∈ Subgroup.zpowers ⁅a, b⁆ := by
        intro u hu
        refine Subgroup.closure_induction (p := fun y _ => ⁅u, y⁆ ∈ Subgroup.zpowers ⁅a, b⁆) ?_ ?_ ?_ ?_ hy_mem
        · intro v hv; exact hgen_comm u hu v hv
        · simp
        · intro v₁ v₂ _ _ ih1 ih2; rw [commutator_mul_right_of_central hC]; exact mul_mem ih1 ih2
        · intro v _ ih; rw [commutator_inv_right_of_central hC]; exact inv_mem ih
      refine Subgroup.closure_induction (p := fun x _ => ⁅x, y⁆ ∈ Subgroup.zpowers ⁅a, b⁆) ?_ ?_ ?_ ?_ hx_mem
      · intro u hu; exact hright u hu
      · simp
      · intro u₁ u₂ _ _ ih1 ih2; rw [commutator_mul_left_of_central hC]; exact mul_mem ih1 ih2
      · intro u _ ih; rw [commutator_inv_left_of_central hC]; exact inv_mem ih
    · rw [Subgroup.zpowers_le]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  -- `⁅a, b⁆ ≠ 1` (since `Q` is nonabelian).
  have hab_ne1 : ⁅a, b⁆ ≠ 1 := by
    intro h1
    apply hna
    have hbot : commutator Q = ⊥ := by rw [hcomm_eq, h1]; simp
    exact ⟨⟨fun x y => by
      have hm : ⁅x, y⁆ ∈ commutator Q :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      rw [hbot, Subgroup.mem_bot] at hm
      exact commutatorElement_eq_one_iff_mul_comm.mp hm⟩⟩
  -- `a^p ∈ commutator Q ≤ center Q`, so `⁅a, b⁆^p = ⁅a^p, b⁆ = 1`!
  have hap_comm : a ^ p ∈ commutator Q := by
    have h1 : Abelianization.of (a ^ p) = 1 := by
      apply eAb.injective
      rw [map_pow, map_one, map_pow, ha_ab]
      apply Multiplicative.toAdd.injective
      ext i; simp
    exact (QuotientGroup.eq_one_iff (a ^ p)).mp h1
  have hab_pow : ⁅a, b⁆ ^ p = 1 := by
    rw [← commutator_pow_left_of_central hC]
    exact commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp (hC hap_comm) b).symm)
  have hab_ord : orderOf ⁅a, b⁆ = p := by
    have hdvd := orderOf_dvd_of_pow_eq_one hab_pow
    exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h => hab_ne1 (orderOf_eq_one_iff.mp h))
  have hcard_comm : Nat.card (commutator Q) = p := by
    rw [hcomm_eq, Nat.card_zpowers, hab_ord]
  have hcard_ab : Nat.card (Abelianization Q) = p ^ 2 := by
    rw [Nat.card_congr eAb.toEquiv, Nat.card_eq_fintype_card]
    simp [ZMod.card]
  have hcard_Q : Nat.card Q = p ^ 3 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator Q)
    change Nat.card Q = Nat.card (Abelianization Q) * Nat.card (commutator Q) at h1
    rw [h1, hcard_ab, hcard_comm]; ring
  have hpow_mul : ∀ x y : Q, (x * y) ^ p = x ^ p * y ^ p := fun x y => by
    rw [mul_pow_of_commutator_central hC]
    have hmem : ⁅y, x⁆ ∈ Subgroup.zpowers ⁅a, b⁆ :=
      hcomm_eq ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x)
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
    have hyx_pow : ⁅y, x⁆ ^ p = 1 := by
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hab_pow, one_zpow]
    have hdvd_p : p ∣ p * (p - 1) / 2 := by
      have hodd : ∃ m : ℕ, p = 2 * m + 1 := by
        rcases Nat.even_or_odd p with ⟨m, hm⟩ | ⟨m, hm⟩
        · exfalso; have h2dvd : 2 ∣ p := ⟨m, by omega⟩
          exact hp2 ((hp.eq_one_or_self_of_dvd 2 h2dvd).resolve_left (by decide)).symm
        · exact ⟨m, hm⟩
      rcases hodd with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have : p * (p - 1) / 2 = p * m := by
        have h1 : p * (p - 1) = 2 * (p * m) := by rw [hm]; simp; ring
        rw [h1, Nat.mul_div_cancel_left _ (by decide)]
      exact this
    rcases hdvd_p with ⟨r, hr⟩
    rw [hr, pow_mul, hyx_pow, one_pow, mul_one]
  exact ⟨a, b, ha_ab, hb_ab, hab_ne1, hab_ord, hcomm_eq, hcard_comm, hcard_Q, hpow_mul⟩

/-- Explicit isomorphism `Q ≃* Heis3 p` for a nonabelian class-2 `p`-group (`p` odd prime) of
abelianization `C_p^2` and exponent `p`. -/
private lemma heis3_iso_of_class2_exp_p {Q : Type*} [Group Q] [Finite Q]
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hQp : IsPGroup p Q) (hna : ¬ IsMulCommutative Q)
    (hC : commutator Q ≤ Subgroup.center Q)
    (eAb : Abelianization Q ≃* Multiplicative (Fin 2 → ZMod p))
    (hexp : ∀ x : Q, x ^ p = 1) :
    Nonempty (Q ≃* Heis3 p) := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, b, ha_ab, hb_ab, hab_ne1, hab_ord, hcomm_eq, hcard_comm, hcard_Q, _⟩ :=
    class2_odd_structure p hp2 hQp hna hC eAb
  let c : Q := ⁅a, b⁆
  have hc_cent : c ∈ Subgroup.center Q :=
    hC (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
  have hc_pow : c ^ p = 1 := by rw [← hab_ord, pow_orderOf_eq_one]
  have hpow_zmod : ∀ (x : Q) (r s : ZMod p), x ^ p = 1 → x ^ (r + s).val = x ^ r.val * x ^ s.val := by
    intro x r s hxp
    rw [ZMod.val_add, ← pow_add]
    have hmod := Nat.div_add_mod (r.val + s.val) p
    conv_rhs => rw [← hmod, pow_add, pow_mul, hxp, one_pow, one_mul]
  -- Move `b^m * a^n = a^n * b^m * c^(-m * n)`!
  have hba : ∀ (m n : ZMod p), b ^ m.val * a ^ n.val = a ^ n.val * b ^ m.val * c ^ (-(m * n)).val := by
    intro m n
    have h1 : ⁅b ^ m.val, a ^ n.val⁆ = b ^ m.val * a ^ n.val * (b ^ m.val)⁻¹ * (a ^ n.val)⁻¹ := rfl
    rw [commutator_pow_left_of_central hC, commutator_pow_right_of_central hC,
      commutator_swap_eq_inv, ← pow_mul] at h1
    have h2 : c⁻¹ ^ (n.val * m.val) = c ^ (-(m * n)).val := by
      have hmul : c ^ (m.val * n.val) * c ^ (-(m * n)).val = 1 := by
        have hadd : ((m.val * n.val : ℕ) : ZMod p) + (-(m * n)) = 0 := by
          push_cast; simp
        rw [← pow_add]
        have hdvd : p ∣ m.val * n.val + (-(m * n)).val := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast; simp
        rcases hdvd with ⟨q, hq⟩
        rw [hq, pow_mul, hc_pow, one_pow]
      rw [mul_comm n.val m.val, inv_pow]
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    have hcent : c⁻¹ ^ (n.val * m.val) ∈ Subgroup.center Q :=
      Subgroup.pow_mem _ (Subgroup.inv_mem _ hc_cent) _
    have h3 : c⁻¹ ^ (n.val * m.val) * (a ^ n.val * b ^ m.val) = b ^ m.val * a ^ n.val := by
      rw [h1]; group
    rw [← h3, ← Subgroup.mem_center_iff.mp hcent (a ^ n.val * b ^ m.val), h2]
  -- Define `f : Heis3 p →* Q`, `⟨v, z⟩ ↦ a^(v 0).val * b^(v 1).val * c^(z - 2⁻¹ * v 0 * v 1).val`!
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.two_le
    omega
  have h2_inv_add : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 := by
    have h : (2 : ZMod p) * ((2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹) = (2 : ZMod p) * 1 := by
      rw [mul_add, mul_inv_cancel₀ h2_ne, mul_one]; ring
    exact mul_left_cancel₀ h2_ne h
  let f : Heis3 p →* Q :=
    { toFun := fun x => a ^ (x.v 0).val * b ^ (x.v 1).val * c ^ (x.z - (2 : ZMod p)⁻¹ * x.v 0 * x.v 1).val
      map_one' := by
        change a ^ (0 : ZMod p).val * b ^ (0 : ZMod p).val * c ^ ((0 : ZMod p) - (2 : ZMod p)⁻¹ * 0 * 0).val = 1
        simp
      map_mul' := fun x y => by
        change a ^ (x.v 0 + y.v 0).val * b ^ (x.v 1 + y.v 1).val *
            c ^ (x.z + y.z + (2 : ZMod p)⁻¹ * sympForm x.v y.v -
              (2 : ZMod p)⁻¹ * (x.v 0 + y.v 0) * (x.v 1 + y.v 1)).val =
          (a ^ (x.v 0).val * b ^ (x.v 1).val * c ^ (x.z - (2 : ZMod p)⁻¹ * x.v 0 * x.v 1).val) *
          (a ^ (y.v 0).val * b ^ (y.v 1).val * c ^ (y.z - (2 : ZMod p)⁻¹ * y.v 0 * y.v 1).val)
        have hcent1 := Subgroup.mem_center_iff.mp
          (Subgroup.pow_mem _ hc_cent (x.z - (2 : ZMod p)⁻¹ * x.v 0 * x.v 1).val)
        have hcent2 := Subgroup.mem_center_iff.mp
          (Subgroup.pow_mem _ hc_cent (-(x.v 1 * y.v 0)).val)
        have hexp_eq :
            x.z + y.z + (2 : ZMod p)⁻¹ * sympForm x.v y.v -
              (2 : ZMod p)⁻¹ * (x.v 0 + y.v 0) * (x.v 1 + y.v 1) =
            (x.z - (2 : ZMod p)⁻¹ * x.v 0 * x.v 1) +
            (y.z - (2 : ZMod p)⁻¹ * y.v 0 * y.v 1) +
            -(x.v 1 * y.v 0) := by
          simp only [sympForm]
          linear_combination -(x.v 1 * y.v 0) * h2_inv_add
        rw [hpow_zmod a _ _ (hexp a), hpow_zmod b _ _ (hexp b), hexp_eq,
          hpow_zmod c _ _ hc_pow, hpow_zmod c _ _ hc_pow]
        calc a ^ (x.v 0).val * a ^ (y.v 0).val * (b ^ (x.v 1).val * b ^ (y.v 1).val) *
              (c ^ (x.z - (2 : ZMod p)⁻¹ * x.v 0 * x.v 1).val *
                c ^ (y.z - (2 : ZMod p)⁻¹ * y.v 0 * y.v 1).val * c ^ (-(x.v 1 * y.v 0)).val)
            = a ^ (x.v 0).val * (a ^ (y.v 0).val * b ^ (x.v 1).val * c ^ (-(x.v 1 * y.v 0)).val) *
              b ^ (y.v 1).val * (c ^ (x.z - (2 : ZMod p)⁻¹ * x.v 0 * x.v 1).val *
                c ^ (y.z - (2 : ZMod p)⁻¹ * y.v 0 * y.v 1).val) := by
                have hcA := hcent2 (b ^ (y.v 1).val)
                have hcB := hcent2 (c ^ (x.z - (2 : ZMod p)⁻¹ * x.v 0 * x.v 1).val *
                  c ^ (y.z - (2 : ZMod p)⁻¹ * y.v 0 * y.v 1).val)
                calc a ^ (x.v 0).val * a ^ (y.v 0).val * (b ^ (x.v 1).val * b ^ (y.v 1).val) *
                      (c ^ (x.z - (2 : ZMod p)⁻¹ * x.v 0 * x.v 1).val *
                        c ^ (y.z - (2 : ZMod p)⁻¹ * y.v 0 * y.v 1).val * c ^ (-(x.v 1 * y.v 0)).val)
                    = a ^ (x.v 0).val * a ^ (y.v 0).val * b ^ (x.v 1).val * b ^ (y.v 1).val *
                      (c ^ (-(x.v 1 * y.v 0)).val * (c ^ (x.z - (2 : ZMod p)⁻¹ * x.v 0 * x.v 1).val *
                        c ^ (y.z - (2 : ZMod p)⁻¹ * y.v 0 * y.v 1).val)) := by rw [← hcB]; group
                  _ = a ^ (x.v 0).val * a ^ (y.v 0).val * b ^ (x.v 1).val *
                      (b ^ (y.v 1).val * c ^ (-(x.v 1 * y.v 0)).val) *
                      (c ^ (x.z - (2 : ZMod p)⁻¹ * x.v 0 * x.v 1).val *
                        c ^ (y.z - (2 : ZMod p)⁻¹ * y.v 0 * y.v 1).val) := by group
                  _ = a ^ (x.v 0).val * a ^ (y.v 0).val * b ^ (x.v 1).val *
                      (c ^ (-(x.v 1 * y.v 0)).val * b ^ (y.v 1).val) *
                      (c ^ (x.z - (2 : ZMod p)⁻¹ * x.v 0 * x.v 1).val *
                        c ^ (y.z - (2 : ZMod p)⁻¹ * y.v 0 * y.v 1).val) := by rw [hcA]
                  _ = _ := by group
          _ = a ^ (x.v 0).val * (b ^ (x.v 1).val * a ^ (y.v 0).val) * b ^ (y.v 1).val *
              (c ^ (x.z - (2 : ZMod p)⁻¹ * x.v 0 * x.v 1).val *
                c ^ (y.z - (2 : ZMod p)⁻¹ * y.v 0 * y.v 1).val) := by rw [← hba (x.v 1) (y.v 0)]
          _ = a ^ (x.v 0).val * b ^ (x.v 1).val *
              ((a ^ (y.v 0).val * b ^ (y.v 1).val) * c ^ (x.z - (2 : ZMod p)⁻¹ * x.v 0 * x.v 1).val) *
              c ^ (y.z - (2 : ZMod p)⁻¹ * y.v 0 * y.v 1).val := by group
          _ = a ^ (x.v 0).val * b ^ (x.v 1).val *
              (c ^ (x.z - (2 : ZMod p)⁻¹ * x.v 0 * x.v 1).val * (a ^ (y.v 0).val * b ^ (y.v 1).val)) *
              c ^ (y.z - (2 : ZMod p)⁻¹ * y.v 0 * y.v 1).val := by rw [hcent1]
          _ = _ := by group }
  -- `f` is injective (hence bijective by `Nat.card (Heis3 p) = p^3 = Nat.card Q`)!
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro x hx
    -- First project to `Abelianization Q`: `x.v = 0`!
    have hv : x.v = 0 := by
      have h1 : eAb (Abelianization.of (f x)) = 1 := by rw [hx, map_one, map_one]
      have hc_ab : Abelianization.of c = 1 :=
        (QuotientGroup.eq_one_iff c).mpr
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
      simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_pow, hc_ab, one_pow, mul_one,
        ha_ab, hb_ab] at h1
      have h2 := congr_arg Multiplicative.toAdd h1
      ext i
      have h2i := congr_fun h2 i
      fin_cases i <;> simpa using h2i
    have hz : x.z = 0 := by
      simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, hv, Pi.zero_apply, ZMod.val_zero, pow_zero,
        one_mul, mul_zero, sub_zero] at hx
      have hdvd : orderOf c ∣ x.z.val := orderOf_dvd_of_pow_eq_one hx
      rw [hab_ord] at hdvd
      have hlt : x.z.val < p := ZMod.val_lt x.z
      have hval0 : x.z.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact (ZMod.val_eq_zero x.z).mp hval0
    exact Heis3.ext hv hz
  have hf_bij : Function.Bijective f :=
    bijective_of_injective_of_card_eq hf_inj (by rw [heis3_card p, hcard_Q])
  exact ⟨(MulEquiv.ofBijective f hf_bij).symm⟩

/-- Maschke-averaging exclusion of exponent `p^2` in class-2 odd `p`-groups:
if a finite `p'`-group `H` acts on a nonabelian class-2 `p`-group `Q` (`p` odd) with
`Abelianization Q ≃* C_p^2` and `ActionPuncturedLineStable p (actionOnAbelianization φ)`,
then `Q` has exponent `p`! -/
private lemma class2_exp_p_of_puncturedLineStable {Q H : Type*} [Group Q] [Finite Q] [Group H] [Finite H]
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hQp : IsPGroup p Q) (hna : ¬ IsMulCommutative Q)
    (hC : commutator Q ≤ Subgroup.center Q)
    (eAb : Abelianization Q ≃* Multiplicative (Fin 2 → ZMod p))
    (hH_cop : ¬ p ∣ Nat.card H)
    (φ : H →* MulAut Q)
    (hLine : ActionPuncturedLineStable p (actionOnAbelianization φ)) :
    ∀ x : Q, x ^ p = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, b, ha_ab, hb_ab, hab_ne1, hab_ord, hcomm_eq, hcard_comm, hcard_Q, hpow_mul⟩ :=
    class2_odd_structure p hp2 hQp hna hC eAb
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨x0, hx0⟩
  -- `p`-th power map `qPow : Q →* commutator Q` factors through `q : (Fin 2 → ZMod p) →+ ZMod p`!
  have hpow_comm : ∀ x : Q, x ^ p ∈ commutator Q := fun x => by
    have h1 : Abelianization.of (x ^ p) = 1 := by
      apply eAb.injective; rw [map_pow, map_one, map_pow]
      apply Multiplicative.toAdd.injective; ext i; simp
    exact (QuotientGroup.eq_one_iff (x ^ p)).mp h1
  let c : Q := ⁅a, b⁆
  have hc_pow : c ^ p = 1 := by rw [← hab_ord, pow_orderOf_eq_one]
  -- Bijection `ec : ZMod p ≃ commutator Q`, `r ↦ ⟨c ^ r.val, _⟩`.
  let ec : ZMod p ≃ commutator Q :=
    Equiv.ofBijective (fun r : ZMod p => ⟨c ^ r.val, hcomm_eq ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers c) _⟩)
      (bijective_of_injective_of_card_eq (fun r₁ r₂ h => by
        have h1 : c ^ r₁.val = c ^ r₂.val := congr_arg Subtype.val h
        have hmod : r₁.val ≡ r₂.val [MOD orderOf c] := pow_eq_pow_iff_modEq.mp h1
        rw [hab_ord] at hmod
        exact ZMod.val_injective p (by
          rwa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt r₁), Nat.mod_eq_of_lt (ZMod.val_lt r₂)] at hmod))
        (by rw [Nat.card_zmod, hcard_comm]))
  have hec_add : ∀ r₁ r₂ : ZMod p, (ec (r₁ + r₂) : Q) = (ec r₁ : Q) * (ec r₂ : Q) := fun r₁ r₂ => by
    change c ^ (r₁ + r₂).val = c ^ r₁.val * c ^ r₂.val
    rw [ZMod.val_add, ← pow_add]
    have hmod := Nat.div_add_mod (r₁.val + r₂.val) p
    conv_rhs => rw [← hmod, pow_add, pow_mul, hc_pow, one_pow, one_mul]
  have hec_symm_mul : ∀ y₁ y₂ : commutator Q, ec.symm (y₁ * y₂) = ec.symm y₁ + ec.symm y₂ := fun y₁ y₂ =>
    ec.symm_apply_eq.mpr (Subtype.ext (by
      change (y₁ * y₂ : Q) = (ec (ec.symm y₁ + ec.symm y₂) : Q)
      rw [hec_add, ec.apply_symm_apply, ec.apply_symm_apply]))
  -- Define `qPow : Q →* Multiplicative (ZMod p)` via `x ↦ ofAdd (ec.symm ⟨x^p, hpow_comm x⟩)`.
  let qPow : Q →* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd (ec.symm ⟨x ^ p, hpow_comm x⟩)
      map_one' := by
        have h1 : ec.symm (1 : commutator Q) = 0 := ec.symm_apply_eq.mpr (Subtype.ext (by simp [ec]))
        have hone : (⟨(1 : Q) ^ p, hpow_comm 1⟩ : commutator Q) = 1 := Subtype.ext (one_pow p)
        change Multiplicative.ofAdd (ec.symm ⟨(1 : Q) ^ p, hpow_comm 1⟩) = 1
        rw [hone, h1]; rfl
      map_mul' := fun x y => by
        have hm : (⟨(x * y) ^ p, hpow_comm (x * y)⟩ : commutator Q) =
            ⟨x ^ p, hpow_comm x⟩ * ⟨y ^ p, hpow_comm y⟩ := Subtype.ext (hpow_mul x y)
        change Multiplicative.ofAdd (ec.symm ⟨(x * y) ^ p, _⟩) =
          Multiplicative.ofAdd (ec.symm ⟨x ^ p, _⟩ + ec.symm ⟨y ^ p, _⟩)
        rw [hm, hec_symm_mul] }
  -- Factor `qPow` through `eAb : Abelianization Q ≃* Multiplicative (Fin 2 → ZMod p)` to get `qLin : (Fin 2 → ZMod p) →+ ZMod p`!
  let qAb : Multiplicative (Fin 2 → ZMod p) →* Multiplicative (ZMod p) :=
    (Abelianization.lift qPow).comp eAb.symm.toMonoidHom
  let qLin : (Fin 2 → ZMod p) →+ ZMod p :=
    { toFun := fun v => Multiplicative.toAdd (qAb (Multiplicative.ofAdd v))
      map_zero' := by simp [qAb]
      map_add' := fun v w => by
        change Multiplicative.toAdd (qAb (Multiplicative.ofAdd v * Multiplicative.ofAdd w)) = _
        rw [map_mul]; rfl }
  have hqLin_of : ∀ x : Q, c ^ (qLin (Multiplicative.toAdd (eAb (Abelianization.of x)))).val = x ^ p := fun x => by
    have h1 : qAb (eAb (Abelianization.of x)) = qPow x := by
      simp [qAb]
    have h2 : qLin (Multiplicative.toAdd (eAb (Abelianization.of x))) = ec.symm ⟨x ^ p, hpow_comm x⟩ := by
      change Multiplicative.toAdd (qAb (eAb (Abelianization.of x))) = _
      rw [h1]; rfl
    rw [h2]
    exact congr_arg Subtype.val (ec.apply_symm_apply ⟨x ^ p, hpow_comm x⟩)
  -- `qLin ≠ 0` (since `x0 ^ p ≠ 1`), so `qLin` is a nonzero linear functional `v ↦ α₀ * v 0 + α₁ * v 1`!
  set α0 : ZMod p := qLin ![1, 0]
  set α1 : ZMod p := qLin ![0, 1]
  have hqLin_formula : ∀ v : Fin 2 → ZMod p, qLin v = α0 * v 0 + α1 * v 1 := fun v => by
    have hv : v = (v 0).val • (![1, 0] : Fin 2 → ZMod p) + (v 1).val • (![0, 1] : Fin 2 → ZMod p) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, mul_comm (v 0), mul_comm (v 1)]
  have hα_ne : α0 ≠ 0 ∨ α1 ≠ 0 := by
    by_contra h0; push Not at h0
    have hq0 := hqLin_of x0
    rw [hqLin_formula, h0.1, h0.2] at hq0
    simp at hq0
    exact hx0 hq0.symm
  -- Pick nonzero `e1 ∈ ker(qLin)` and `e2` with `qLin e2 ≠ 0`!
  let e1 : Fin 2 → ZMod p := ![-α1, α0]
  have he1_ne : e1 ≠ 0 := by
    intro h0; rcases hα_ne with ha0 | ha1
    · exact ha0 (congr_fun h0 1)
    · exact ha1 (neg_eq_zero.mp (congr_fun h0 0))
  have he1_ker : qLin e1 = 0 := by rw [hqLin_formula]; simp [e1]; ring
  have hex_e2 : ∃ e2 : Fin 2 → ZMod p, e1 0 * e2 1 - e1 1 * e2 0 ≠ 0 := by
    rcases hα_ne with ha0 | ha1
    · exact ⟨![1, 0], by simp [e1, ha0]⟩
    · exact ⟨![0, 1], by simp [e1, ha1]⟩
  rcases hex_e2 with ⟨e2, hdet_ne⟩
  have he2_q : qLin e2 ≠ 0 := by
    rw [hqLin_formula]
    intro h0
    apply hdet_ne
    simp only [e1, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -h0
  -- For EVERY `T : MulAut Q`, define its linear action `Tbar : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p)`!
  -- Show `Tbar e1 = e1`!
  have hT_fix : ∀ T : MulAut Q,
      Multiplicative.toAdd (eAb (Abelianization.map T.toMonoidHom (eAb.symm (Multiplicative.ofAdd e1)))) = e1 := by
    intro T
    let Tbar : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
      { toFun := fun v => Multiplicative.toAdd (eAb (Abelianization.map T.toMonoidHom (eAb.symm (Multiplicative.ofAdd v))))
        map_zero' := by simp
        map_add' := fun v w => by
          change Multiplicative.toAdd (eAb (Abelianization.map T.toMonoidHom (eAb.symm (Multiplicative.ofAdd v * Multiplicative.ofAdd w)))) = _
          rw [map_mul, map_mul, map_mul]; rfl }
    have hTbar_of : ∀ x : Q, Tbar (Multiplicative.toAdd (eAb (Abelianization.of x))) =
        Multiplicative.toAdd (eAb (Abelianization.of (T x))) := fun x => by
      simp [Tbar]
    -- `T` acts on `commutator Q = ⟨c⟩` by a scalar `dT : ZMod p`, and `qLin (Tbar v) = dT * qLin v`!
    have hTc_mem : T c ∈ commutator Q :=
      (Subgroup.characteristic_iff_le_comap.mp (inferInstance : (commutator Q).Characteristic) T)
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
    set dT : ZMod p := ec.symm ⟨T c, hTc_mem⟩
    have hTc_eq : T c = c ^ dT.val :=
      (congr_arg Subtype.val (ec.apply_symm_apply ⟨T c, hTc_mem⟩)).symm
    have hT_pow_c : ∀ r : ZMod p, T (c ^ r.val) = c ^ (dT * r).val := fun r => by
      rw [map_pow, hTc_eq, ← pow_mul, ZMod.val_mul]
      have hmod := Nat.div_add_mod (dT.val * r.val) p
      conv_lhs => rw [← hmod, pow_add, pow_mul, hc_pow, one_pow, one_mul]
    have hq_equiv : ∀ v : Fin 2 → ZMod p, qLin (Tbar v) = dT * qLin v := fun v => by
      obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (eAb.symm (Multiplicative.ofAdd v))
      have hxv : Multiplicative.toAdd (eAb (Abelianization.of x)) = v := by
        have : Abelianization.of x = eAb.symm (Multiplicative.ofAdd v) := hx
        rw [this, eAb.apply_symm_apply]; rfl
      have h1 : c ^ (qLin (Tbar v)).val = T (x ^ p) := by
        rw [← hxv, hTbar_of x, hqLin_of (T x), map_pow]
      have h2 : T (x ^ p) = c ^ (dT * qLin v).val := by
        rw [← hqLin_of x, hxv, hT_pow_c]
      have h3 := h1.trans h2
      have hmod : (qLin (Tbar v)).val ≡ (dT * qLin v).val [MOD orderOf c] := pow_eq_pow_iff_modEq.mp h3
      rw [hab_ord] at hmod
      exact ZMod.val_injective p (by
        rwa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod)
    -- Express `Tbar e1 = λ₁ • e1` (since `qLin (Tbar e1) = dT * qLin e1 = 0`!) and `Tbar e2 = μ • e1 + λ₂ • e2`.
    have hT_smul : ∀ (r : ZMod p) (v : Fin 2 → ZMod p), Tbar (fun i => r * v i) = fun i => r * Tbar v i := fun r v => by
      have h1 : (fun i => r * v i) = r.val • v := by ext i; simp
      rw [h1, map_nsmul]; ext i; simp
    have hlin_basis : ∀ w : Fin 2 → ZMod p, ∃ r₁ r₂ : ZMod p, w = fun i => r₁ * e1 i + r₂ * e2 i := fun w => by
      let D : ZMod p := e1 0 * e2 1 - e1 1 * e2 0
      have hD : D ≠ 0 := hdet_ne
      refine ⟨(w 0 * e2 1 - w 1 * e2 0) * D⁻¹, (e1 0 * w 1 - e1 1 * w 0) * D⁻¹, ?_⟩
      ext i; fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one]; field_simp [hD]; simp only [D]; ring)
    obtain ⟨l1, μ1, hTe1⟩ := hlin_basis (Tbar e1)
    obtain ⟨μ2, l2, hTe2⟩ := hlin_basis (Tbar e2)
    have hμ1 : μ1 = 0 := by
      have h0 : qLin (Tbar e1) = 0 := by rw [hq_equiv, he1_ker, mul_zero]
      have hval : qLin (Tbar e1) = l1 * qLin e1 + μ1 * qLin e2 := by
        rw [hTe1]; simp only [hqLin_formula]; ring
      rw [he1_ker, mul_zero, zero_add] at hval
      exact (mul_eq_zero.mp (hval.symm.trans h0)).resolve_right he2_q
    have hTe1' : Tbar e1 = fun i => l1 * e1 i := by rw [hTe1, hμ1]; ext i; simp
    -- Compute `dT = l1 * l2` via the commutator `⁅u1, u2⁆` of lifts `u1, u2 ∈ Q` of `e1, e2`!
    obtain ⟨u1, hu1⟩ := QuotientGroup.mk_surjective (eAb.symm (Multiplicative.ofAdd e1))
    obtain ⟨u2, hu2⟩ := QuotientGroup.mk_surjective (eAb.symm (Multiplicative.ofAdd e2))
    have hu1_v : Multiplicative.toAdd (eAb (Abelianization.of u1)) = e1 := by
      have : Abelianization.of u1 = eAb.symm (Multiplicative.ofAdd e1) := hu1
      rw [this, eAb.apply_symm_apply]; rfl
    have hu2_v : Multiplicative.toAdd (eAb (Abelianization.of u2)) = e2 := by
      have : Abelianization.of u2 = eAb.symm (Multiplicative.ofAdd e2) := hu2
      rw [this, eAb.apply_symm_apply]; rfl
    -- Commutator formula in terms of `v`: `⁅x, y⁆ = c ^ (x_v 0 * y_v 1 - x_v 1 * y_v 0).val`!
    have hcomm_formula : ∀ x y : Q,
        ⁅x, y⁆ = c ^ (Multiplicative.toAdd (eAb (Abelianization.of x)) 0 *
            Multiplicative.toAdd (eAb (Abelianization.of y)) 1 -
          Multiplicative.toAdd (eAb (Abelianization.of x)) 1 *
            Multiplicative.toAdd (eAb (Abelianization.of y)) 0).val := by
      intro x y
      set vx := Multiplicative.toAdd (eAb (Abelianization.of x))
      set vy := Multiplicative.toAdd (eAb (Abelianization.of y))
      have hdecomp : ∀ z : Q, ∃ z' ∈ commutator Q,
          z = a ^ (Multiplicative.toAdd (eAb (Abelianization.of z)) 0).val *
              b ^ (Multiplicative.toAdd (eAb (Abelianization.of z)) 1).val * z' := fun z => by
        set vz := Multiplicative.toAdd (eAb (Abelianization.of z))
        let w : Q := a ^ (vz 0).val * b ^ (vz 1).val
        have hw : Abelianization.of w = Abelianization.of z := by
          apply eAb.injective; apply Multiplicative.toAdd.injective
          dsimp only [w]
          rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, ha_ab, hb_ab]
          ext i; fin_cases i <;> simp [vz]
        have hwz : w⁻¹ * z ∈ commutator Q := by
          have h1 : Abelianization.of (w⁻¹ * z) = 1 := by
            rw [map_mul, map_inv, hw, inv_mul_cancel]
          exact (QuotientGroup.eq_one_iff (w⁻¹ * z)).mp h1
        refine ⟨w⁻¹ * z, hwz, by dsimp only [w]; group⟩
      obtain ⟨zx, hzx, hx_eq⟩ := hdecomp x
      obtain ⟨zy, hzy, hy_eq⟩ := hdecomp y
      have hczx : ∀ g : Q, ⁅zx, g⁆ = 1 := fun g =>
        commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp (hC hzx) g).symm)
      have hczy : ∀ g : Q, ⁅g, zy⁆ = 1 := fun g =>
        commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hC hzy) g)
      rw [hx_eq, hy_eq, commutator_mul_left_of_central hC, hczx, mul_one,
        commutator_mul_right_of_central hC, hczy, mul_one,
        commutator_mul_left_of_central hC, commutator_mul_right_of_central hC,
        commutator_mul_right_of_central hC,
        commutator_pow_left_of_central hC, commutator_pow_right_of_central hC,
        commutator_pow_left_of_central hC, commutator_pow_right_of_central hC,
        commutator_pow_left_of_central hC, commutator_pow_right_of_central hC,
        commutator_pow_left_of_central hC, commutator_pow_right_of_central hC,
        commutatorElement_self, commutatorElement_self, one_pow, one_pow, one_pow, one_pow,
        one_mul, mul_one, show ⁅b, a⁆ = c⁻¹ from commutator_swap_eq_inv a b]
      change (c ^ (vy 1).val) ^ (vx 0).val * (c⁻¹ ^ (vy 0).val) ^ (vx 1).val =
        c ^ (vx 0 * vy 1 - vx 1 * vy 0).val
      rw [← pow_mul, ← pow_mul, mul_comm (vy 1).val, mul_comm (vy 0).val, inv_pow]
      rw [mul_inv_eq_iff_eq_mul, ← pow_add]
      have hmod : (vx 0).val * (vy 1).val ≡ (vx 0 * vy 1 - vx 1 * vy 0).val + (vx 1).val * (vy 0).val [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast; simp
      have hmod' : (vx 0).val * (vy 1).val ≡ (vx 0 * vy 1 - vx 1 * vy 0).val + (vx 1).val * (vy 0).val [MOD orderOf c] :=
        hab_ord.symm ▸ hmod
      exact pow_eq_pow_iff_modEq.mpr hmod'
    have hcomm_u : ⁅u1, u2⁆ = c ^ (e1 0 * e2 1 - e1 1 * e2 0).val := by
      rw [hcomm_formula u1 u2, hu1_v, hu2_v]
    have hcomm_Tu : ⁅T u1, T u2⁆ = c ^ (l1 * l2 * (e1 0 * e2 1 - e1 1 * e2 0)).val := by
      rw [hcomm_formula (T u1) (T u2), ← hTbar_of u1, ← hTbar_of u2, hu1_v, hu2_v, hTe1', hTe2]
      congr 2; ring
    have hTu_eq : T ⁅u1, u2⁆ = ⁅T u1, T u2⁆ := by simp [commutatorElement_def, map_mul, map_inv]
    rw [hcomm_u, hT_pow_c] at hTu_eq
    have hmod := pow_eq_pow_iff_modEq.mp (hTu_eq.trans hcomm_Tu)
    rw [hab_ord] at hmod
    have hd_mul : dT * (e1 0 * e2 1 - e1 1 * e2 0) = l1 * l2 * (e1 0 * e2 1 - e1 1 * e2 0) :=
      ZMod.val_injective p (by rwa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod)
    have hdT_eq : dT = l1 * l2 := mul_right_cancel₀ hdet_ne hd_mul
    -- Compare `qLin (Tbar e2) = dT * qLin e2` with `qLin (μ2 • e1 + l2 • e2) = l2 * qLin e2`!
    have hq_e2 : qLin (Tbar e2) = l2 * qLin e2 := by
      rw [hTe2]; simp only [hqLin_formula]; rw [hqLin_formula] at he1_ker; linear_combination μ2 * he1_ker
    have hl_eq : dT * qLin e2 = l2 * qLin e2 := (hq_equiv e2).symm.trans hq_e2
    have hdT_eq_l2 : dT = l2 := mul_right_cancel₀ he2_q hl_eq
    have hl2_ne : l2 ≠ 0 := by
      intro h0
      have hTd : T c = 1 := by rw [hTc_eq, hdT_eq_l2, h0, ZMod.val_zero, pow_zero]
      exact hab_ne1 (T.injective (hTd.trans (map_one T).symm))
    have hl1_eq_1 : l1 = 1 := by
      have : l1 * l2 = 1 * l2 := by rw [one_mul, ← hdT_eq, hdT_eq_l2]
      exact mul_right_cancel₀ hl2_ne this
    change Tbar e1 = e1
    rw [hTe1', hl1_eq_1]; ext i; simp
  -- Maschke averaging over the finite `p'`-group `H`: construct a nonzero `H`-invariant functional `ℓ`!
  let actH : H → (Fin 2 → ZMod p) → (Fin 2 → ZMod p) := fun h v =>
    Multiplicative.toAdd (eAb (actionOnAbelianization φ h (eAb.symm (Multiplicative.ofAdd v))))
  have hactH_add : ∀ h v w, actH h (v + w) = actH h v + actH h w := fun h v w => by
    change Multiplicative.toAdd (eAb (actionOnAbelianization φ h (eAb.symm (Multiplicative.ofAdd v * Multiplicative.ofAdd w)))) = _
    rw [map_mul, map_mul, map_mul]; rfl
  have hactH_mul : ∀ h₁ h₂ v, actH (h₁ * h₂) v = actH h₁ (actH h₂ v) := fun h₁ h₂ v => by
    change Multiplicative.toAdd (eAb (actionOnAbelianization φ (h₁ * h₂) (eAb.symm (Multiplicative.ofAdd v)))) = _
    rw [map_mul, MulAut.mul_apply]
    simp [actH]
  have hactH_fix : ∀ h : H, actH h e1 = e1 := fun h => hT_fix (φ h)
  -- Pick `ℓ0 : (Fin 2 → ZMod p) →+ ZMod p` with `ℓ0 e1 ≠ 0`.
  have hex_l0 : ∃ l0 : (Fin 2 → ZMod p) →+ ZMod p, l0 e1 ≠ 0 := by
    by_cases h0 : e1 0 ≠ 0
    · exact ⟨{ toFun := fun v => v 0, map_zero' := rfl, map_add' := fun _ _ => rfl }, h0⟩
    · push Not at h0
      have h1 : e1 1 ≠ 0 := fun h1 => he1_ne (by ext i; fin_cases i <;> assumption)
      exact ⟨{ toFun := fun v => v 1, map_zero' := rfl, map_add' := fun _ _ => rfl }, h1⟩
  rcases hex_l0 with ⟨l0, hl0_ne⟩
  let _ : Fintype H := Fintype.ofFinite H
  let ell : (Fin 2 → ZMod p) →+ ZMod p :=
    { toFun := fun v => ∑ h : H, l0 (actH h v)
      map_zero' := by
        have h0 : ∀ h : H, actH h 0 = 0 := fun h => by simp [actH]
        simp [h0]
      map_add' := fun v w => by
        simp only [hactH_add, map_add, Finset.sum_add_distrib] }
  have hell_ne : ell e1 ≠ 0 := by
    change (∑ h : H, l0 (actH h e1)) ≠ 0
    simp_rw [hactH_fix, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card]
    have hcard_ne : (Nat.card H : ZMod p) ≠ 0 := fun h0 =>
      hH_cop ((ZMod.natCast_eq_zero_iff (Nat.card H) p).mp h0)
    exact mul_ne_zero hcard_ne hl0_ne
  have hell_inv : ∀ (g : H) (v : Fin 2 → ZMod p), ell (actH g v) = ell v := fun g v => by
    change ∑ h : H, l0 (actH h (actH g v)) = ∑ h : H, l0 (actH h v)
    simp_rw [← hactH_mul]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)
  -- Convert `ell` to a nontrivial `H`-invariant `μ : LinearChar (Abelianization Q)`!
  have hζ := heisZeta_prim p
  let ζu : ℂˣ := Units.mk0 (heisZeta p) (hζ.ne_zero hp.ne_zero)
  have hζu_pow : ζu ^ p = 1 := Units.ext (by simpa [ζu] using hζ.pow_eq_one)
  let μ : LinearChar (Abelianization Q) :=
    { toFun := fun q => ζu ^ (ell (Multiplicative.toAdd (eAb q))).val
      map_one' := by simp
      map_mul' := fun q₁ q₂ => by
        have h1 : Multiplicative.toAdd (eAb (q₁ * q₂)) =
            Multiplicative.toAdd (eAb q₁) + Multiplicative.toAdd (eAb q₂) := by
          rw [map_mul]; rfl
        rw [h1, map_add, ZMod.val_add, ← pow_add]
        have hmod := Nat.div_add_mod
          ((ell (Multiplicative.toAdd (eAb q₁))).val + (ell (Multiplicative.toAdd (eAb q₂))).val) p
        conv_rhs => rw [← hmod, pow_add, pow_mul, hζu_pow, one_pow, one_mul] }
  have hμ_ne : μ ≠ 1 := by
    intro h1
    have hval := congr_arg (fun f : LinearChar (Abelianization Q) =>
      (f (eAb.symm (Multiplicative.ofAdd e1)) : ℂ)) h1
    simp only [μ, ζu, MonoidHom.coe_mk, OneHom.coe_mk, eAb.apply_symm_apply, toAdd_ofAdd,
      Units.val_pow_eq_pow_val, Units.val_mk0, MonoidHom.one_apply, Units.val_one] at hval
    have hdvd : p ∣ (ell e1).val := hζ.dvd_of_pow_eq_one _ hval
    exact hell_ne ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)))
  have hμ_inv : ∀ (g : H) (q : Abelianization Q), μ (actionOnAbelianization φ g q) = μ q := fun g q => by
    change ζu ^ (ell (Multiplicative.toAdd (eAb (actionOnAbelianization φ g q)))).val =
      ζu ^ (ell (Multiplicative.toAdd (eAb q))).val
    have hact : Multiplicative.toAdd (eAb (actionOnAbelianization φ g q)) =
        actH g (Multiplicative.toAdd (eAb q)) := by
      simp [actH]
    rw [hact, hell_inv]
  -- Apply `hLine` with `k = -1` (distinct from `1` since `p ≠ 2`) to get a contradiction!
  obtain ⟨g, hg⟩ := hLine μ hμ_ne (-1 : (ZMod p)ˣ)
  have hval := congr_fun hg (eAb.symm (Multiplicative.ofAdd e1))
  rw [hμ_inv g] at hval
  have hpowC : (μ (eAb.symm (Multiplicative.ofAdd e1)) : ℂ) =
      (μ (eAb.symm (Multiplicative.ofAdd e1)) : ℂ) ^ ((-1 : (ZMod p)ˣ).val.val) := by
    simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val hval
  simp only [μ, ζu, MonoidHom.coe_mk, OneHom.coe_mk, eAb.apply_symm_apply, toAdd_ofAdd,
    Units.val_pow_eq_pow_val, Units.val_mk0, ← pow_mul] at hpowC
  have hpow_eq : heisZeta p ^ (ell e1).val = heisZeta p ^ (-ell e1).val := by
    rw [hpowC]
    have h1 : (-ell e1).val = ((ell e1).val * ((-1 : (ZMod p)ˣ).val.val)) % p := by
      have hcast : (((ell e1).val * ((-1 : (ZMod p)ˣ).val.val) : ℕ) : ZMod p) = -ell e1 := by
        push_cast; simp
      rw [← hcast, ZMod.val_natCast]
    rw [h1]
    have hmod := Nat.div_add_mod ((ell e1).val * ((-1 : (ZMod p)ˣ).val.val)) p
    conv_lhs => rw [← hmod, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have heq_z : ell e1 = -ell e1 :=
    ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hpow_eq)
  have h2ell : (2 : ZMod p) * ell e1 = 0 := by linear_combination heq_z
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.two_le
    omega
  exact hell_ne ((mul_eq_zero.mp h2ell).resolve_left h2_ne)

end Class2OddPGroup

/-! ## Section 2: Proposition 3.1 (Normal Sylow `p`-Subgroup) -/

section NormalSylowProp31

/-- Helper: transport `ActionPuncturedLineStable` across an equivariant isomorphism of actions. -/
private lemma actionPuncturedLineStable_of_equiv {p : ℕ} {A₁ A₂ H₁ H₂ : Type*}
    [Group A₁] [Group A₂] [Group H₁] [Group H₂]
    {φ₁ : H₁ →* MulAut A₁} {φ₂ : H₂ →* MulAut A₂}
    (eA : A₁ ≃* A₂) (hSurj : ∀ h₁ : H₁, ∃ h₂ : H₂, ∀ a : A₁, eA (φ₁ h₁ a) = φ₂ h₂ (eA a))
    (h1 : ActionPuncturedLineStable p φ₁) : ActionPuncturedLineStable p φ₂ := by
  intro μ₂ hμ₂ k
  let μ₁ : LinearChar A₁ := μ₂.comp eA.toMonoidHom
  have hμ₁ : μ₁ ≠ 1 := by
    intro h; apply hμ₂; apply MonoidHom.ext; intro y
    obtain ⟨x, rfl⟩ := eA.surjective y
    exact congr_arg (fun f : LinearChar A₁ => f x) h
  obtain ⟨h₁, hh₁⟩ := h1 μ₁ hμ₁ k
  obtain ⟨h₂, hh₂⟩ := hSurj h₁
  refine ⟨h₂, funext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := eA.surjective y
  rw [← hh₂ x]
  exact congr_fun hh₁ x

/-- **Proposition 3.1** (Normal Sylow `p`-subgroup, CFSG-free):
if `G` satisfies `(R)` and `P ∈ Syl_p(G)` is normal in `G`, then `(P, N_G(P))` belongs to
Table 2 (`InSolvableSylowTable p P`). -/
theorem prop_3_1_normal_sylow_proved {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (hR : HasPropertyR G) (P : Sylow p G) (hNorm : (P : Subgroup G).Normal) :
    InSolvableSylowTable p P := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hCyc : IsCyclic P
  · exact Or.inl hCyc
  have hdvdP : p ∣ Nat.card P := by
    rcases P.isPGroup'.card_eq_or_dvd with h1 | hdvd
    · exfalso; apply hCyc
      have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp h1).1
      infer_instance
    · exact hdvd
  have hdvdG : p ∣ Nat.card G := hdvdP.trans (Subgroup.card_subgroup_dvd_card (P : Subgroup G))
  have hloc : HasLocalPropertyR G p := (lem_2_1_basics_proved.2.2.mp hR) p hp hdvdG
  have hF : HasLocalConditionF G p := (lem_2_2_brauer_proved p hp hdvdG P).2.1 hloc
  -- Case 1: `P` is abelian -> apply Lemma 2.6(2)!
  by_cases hAb : IsMulCommutative P
  · have h26 := ((lem_2_6_abelian_proved p hp P).2.2 hAb hF).mp hloc
    rcases h26 with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
  -- Case 2: `P` is nonabelian -> `P' ≠ ⊥`, pass to `G / P'` and apply Lemma 2.4(1) + Lemma 2.6(2)!
  have hP'_ne : commutator P ≠ ⊥ := by
    intro hbot; apply hAb
    exact ⟨⟨fun x y => commutatorElement_eq_one_iff_mul_comm.mp (by
      have hm : ⁅x, y⁆ ∈ commutator P :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      rwa [hbot, Subgroup.mem_bot] at hm)⟩⟩
  let P'_G : Subgroup G := (commutator P).map (P : Subgroup G).subtype
  have hP'_G_norm : P'_G.Normal :=
    normal_map_subtype_of_characteristic (P : Subgroup G) (commutator P) inferInstance
  have hP'_G_ne : P'_G ≠ ⊥ := by
    intro hbot; apply hP'_ne
    rw [eq_bot_iff]; intro x hx
    have hmem : x.1 ∈ P'_G := ⟨x, hx, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact Subtype.ext hmem
  have hP'_G_p : IsPGroup p P'_G := by
    have hle : P'_G ≤ (P : Subgroup G) := by rintro _ ⟨x, _, rfl⟩; exact x.2
    exact P.isPGroup'.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  -- Quotient `Gbar = G ⧸ P'_G`, with abelian Sylow `Pbar ≃* Abelianization P`!
  let Gbar := G ⧸ P'_G
  have hR_bar : HasPropertyR Gbar := hasPropertyR_quotient_proved P'_G hR
  let π := QuotientGroup.mk' P'_G
  let Pbar : Sylow p Gbar := P.mapSurjective (QuotientGroup.mk'_surjective P'_G)
  -- Isomorphism `ePbar : Abelianization P ≃* Pbar`.
  let fAb : P →* Pbar :=
    { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
  have hfAb_surj : Function.Surjective fAb := by
    rintro ⟨y, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hfAb_ker : fAb.ker = commutator P := by
    ext x
    rw [MonoidHom.mem_ker]
    change (⟨π x.1, ⟨x.1, x.2, rfl⟩⟩ : Pbar) = 1 ↔ x ∈ commutator P
    rw [Subtype.ext_iff]
    change (QuotientGroup.mk x.1 : Gbar) = 1 ↔ x ∈ commutator P
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have : y = x := Subtype.ext hyx
      rwa [← this]
    · intro hx; exact ⟨x, hx, rfl⟩
  let ePbar : Abelianization P ≃* Pbar :=
    (QuotientGroup.quotientMulEquivOfEq hfAb_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective fAb hfAb_surj)
  have hPbar_ab : IsMulCommutative Pbar :=
    ⟨⟨fun x y => by
      obtain ⟨a, rfl⟩ := ePbar.surjective x
      obtain ⟨b, rfl⟩ := ePbar.surjective y
      rw [← map_mul, ← map_mul, mul_comm a b]⟩⟩
  have hPbar_nc : ¬ IsCyclic Pbar := by
    intro hcyc_bar
    have hcyc_ab : IsCyclic (Abelianization P) := ePbar.isCyclic.mpr hcyc_bar
    obtain ⟨q, hq⟩ := hcyc_ab
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have htop : Subgroup.zpowers g ⊔ commutator P = ⊤ := by
      rw [eq_top_iff]; intro x _
      obtain ⟨k, hk⟩ := hq (Abelianization.of x)
      have hdiff : x * (g ^ k)⁻¹ ∈ commutator P := by
        have hk' : Abelianization.of g ^ k = Abelianization.of x := hk
        have h1 : Abelianization.of (x * (g ^ k)⁻¹) = 1 := by
          rw [map_mul, map_inv, map_zpow, hk', mul_inv_cancel]
        exact (QuotientGroup.eq_one_iff _).mp h1
      have hx : x = (x * (g ^ k)⁻¹) * (g ^ k) := by group
      rw [hx]; exact mul_mem (Subgroup.mem_sup_right hdiff) (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers g k))
    have hzp : Subgroup.zpowers g = ⊤ := eq_top_of_sup_commutator_eq_top hp P.isPGroup' htop
    exact hCyc ⟨g, fun x => by
      have : x ∈ Subgroup.zpowers g := hzp ▸ Subgroup.mem_top x
      exact Subgroup.mem_zpowers_iff.mp this⟩
  -- Apply Lemma 2.6(2) to `(Gbar, Pbar)` to get `Pbar ≃* C_p^d` (`d ≥ 2`), hence `exp(Pbar) = p`!
  have hdvd_bar : p ∣ Nat.card Gbar := by
    have hdvdPbar : p ∣ Nat.card Pbar := by
      rcases Pbar.isPGroup'.card_eq_or_dvd with h1 | hdvd
      · exfalso; apply hPbar_nc
        have : Subsingleton Pbar := (Nat.card_eq_one_iff_unique.mp h1).1
        infer_instance
      · exact hdvd
    exact hdvdPbar.trans (Subgroup.card_subgroup_dvd_card (Pbar : Subgroup Gbar))
  have hloc_bar : HasLocalPropertyR Gbar p := (lem_2_1_basics_proved.2.2.mp hR_bar) p hp hdvd_bar
  have hF_bar : HasLocalConditionF Gbar p := (lem_2_2_brauer_proved p hp hdvd_bar Pbar).2.1 hloc_bar
  have h26_bar := ((lem_2_6_abelian_proved p hp Pbar).2.2 hPbar_ab hF_bar).mp hloc_bar
  -- Also apply Lemma 2.4(1) (`lem_2_4_normal_pgroup_cor_proved`) to `P'_G ◁ G`:
  -- `|P / P'| ≤ exp(P / P')^2`!
  have h24 := lem_2_4_normal_pgroup_cor_proved p hp hloc P'_G hP'_G_ne hP'_G_p P
  have hP'_sub : P'_G.subgroupOf (P : Subgroup G) = commutator P := by
    ext x
    change x.1 ∈ P'_G ↔ x ∈ commutator P
    constructor
    · rintro ⟨y, hy, hyx⟩; have : y = x := Subtype.ext hyx; rwa [← this]
    · intro hx; exact ⟨x, hx, rfl⟩
  have hAb_ineq : Nat.card Pbar ≤ (Monoid.exponent Pbar) ^ 2 := by
    have eQ : (P ⧸ P'_G.subgroupOf (P : Subgroup G)) ≃* Pbar :=
      (QuotientGroup.quotientMulEquivOfEq hP'_sub).trans ePbar
    rw [← Nat.card_congr eQ.toEquiv, ← Monoid.exponent_eq_of_mulEquiv eQ]
    exact h24
  -- From `h26_bar` and `hAb_ineq`, rule out `f ≥ 3`: we MUST have `Pbar ≃* C_p^2` and `ActionPuncturedLineStable`!
  have hPbar_plane : Nonempty (Pbar ≃* Multiplicative (Fin 2 → ZMod p)) ∧
      ActionPuncturedLineStable p (normalizerConjAction (Pbar : Subgroup Gbar)) := by
    rcases h26_bar with h1 | h2 | ⟨f, hf3, ⟨ef⟩, _⟩
    · exact absurd h1 hPbar_nc
    · exact h2
    · exfalso
      have hcard_f : Nat.card Pbar = p ^ f := by
        rw [Nat.card_congr ef.toEquiv, Nat.card_eq_fintype_card]; simp [ZMod.card]
      have hexp_f : Monoid.exponent Pbar ≤ p := by
        rw [Monoid.exponent_eq_of_mulEquiv ef]
        exact Nat.le_of_dvd hp.pos (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x => by
          apply Multiplicative.toAdd.injective; ext i; simp)
      have hle : p ^ f ≤ p ^ 2 := hcard_f ▸ hAb_ineq.trans (Nat.pow_le_pow_left hexp_f 2)
      have : p ^ 3 ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf3
      have hlt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by decide)
      omega
  rcases hPbar_plane with ⟨⟨ePlane⟩, hLine_bar⟩
  let eAb : Abelianization P ≃* Multiplicative (Fin 2 → ZMod p) := ePbar.trans ePlane
  -- Case 2a: `p = 2` -> Taussky's theorem!
  by_cases hp2 : p = 2
  · subst hp2
    have hcardAb4 : Nat.card (Abelianization P) = 4 := by
      rw [Nat.card_congr eAb.toEquiv, Nat.card_eq_fintype_card]; simp [ZMod.card]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, taussky_theorem P.isPGroup' hAb hcardAb4⟩)))
  -- Case 2b: `p` odd -> form `γ₃ = ⁅commutator P, ⊤⁆`, show `Q = P / γ₃` has exponent `p`, hence `γ₃ = ⊥` and `P ≃* Heis3 p`!
  let γ₃ : Subgroup P := ⁅commutator P, (⊤ : Subgroup P)⁆
  have hγ₃_char : γ₃.Characteristic := by
    rw [Subgroup.characteristic_iff_map_le]
    intro φ
    change (⁅commutator P, (⊤ : Subgroup P)⁆).map φ.toMonoidHom ≤ ⁅commutator P, (⊤ : Subgroup P)⁆
    rw [Subgroup.map_commutator]
    refine Subgroup.commutator_mono ?_ le_top
    exact (Subgroup.characteristic_iff_map_le.mp (inferInstance : (commutator P).Characteristic)) φ
  have hγ₃_norm : γ₃.Normal := normal_of_characteristic hγ₃_char
  let γ₃_G : Subgroup G := γ₃.map (P : Subgroup G).subtype
  have hγ₃_G_norm : γ₃_G.Normal := normal_map_subtype_of_characteristic (P : Subgroup G) γ₃ hγ₃_char
  have hγ₃_G_p : IsPGroup p γ₃_G := by
    have hle : γ₃_G ≤ (P : Subgroup G) := by rintro _ ⟨x, _, rfl⟩; exact x.2
    exact P.isPGroup'.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  -- Quotient `Q := P ⧸ γ₃`.
  let Q := P ⧸ γ₃
  have hQp : IsPGroup p Q := P.isPGroup'.to_quotient γ₃
  have hγ₃_le_comm : γ₃ ≤ commutator P := Subgroup.commutator_le_left (commutator P) ⊤
  -- `Abelianization Q ≃* Abelianization P ≃* Multiplicative (Fin 2 → ZMod p)`.
  let fQAb : Q →* Abelianization P :=
    QuotientGroup.lift γ₃ Abelianization.of (fun x hx => (QuotientGroup.eq_one_iff x).mpr (hγ₃_le_comm hx))
  have hfQAb_surj : Function.Surjective fQAb := fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨QuotientGroup.mk x, rfl⟩
  have hfQAb_ker : fQAb.ker = commutator Q := by
    ext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change (QuotientGroup.mk x : Abelianization P) = 1 ↔ QuotientGroup.mk x ∈ commutator (P ⧸ γ₃)
    rw [QuotientGroup.eq_one_iff]
    constructor
    · intro hx
      have h1 : (commutator P).map (QuotientGroup.mk' γ₃) ≤ commutator (P ⧸ γ₃) := by
        rw [Subgroup.map_le_iff_le_comap, commutator, Subgroup.commutator_le]
        intro u _ v _
        change (QuotientGroup.mk' γ₃) ⁅u, v⁆ ∈ commutator (P ⧸ γ₃)
        rw [show (QuotientGroup.mk' γ₃) ⁅u, v⁆ = ⁅(QuotientGroup.mk' γ₃) u, (QuotientGroup.mk' γ₃) v⁆ by
          simp [commutatorElement_def, map_mul, map_inv]]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      exact h1 ⟨x, hx, rfl⟩
    · intro hq
      have h2 : commutator (P ⧸ γ₃) ≤ (commutator P).map (QuotientGroup.mk' γ₃) := by
        rw [commutator, Subgroup.commutator_le]
        intro u _ v _
        obtain ⟨u', rfl⟩ := QuotientGroup.mk_surjective u
        obtain ⟨v', rfl⟩ := QuotientGroup.mk_surjective v
        exact ⟨⁅u', v'⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
          by simp [commutatorElement_def, map_mul, map_inv]⟩
      rcases h2 hq with ⟨y, hy, hyx⟩
      have hdiff : y⁻¹ * x ∈ γ₃ := QuotientGroup.eq.mp hyx
      have hx : x = y * (y⁻¹ * x) := by group
      rw [hx]; exact mul_mem hy (hγ₃_le_comm hdiff)
  let eQAb : Abelianization Q ≃* Multiplicative (Fin 2 → ZMod p) :=
    ((QuotientGroup.quotientMulEquivOfEq hfQAb_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective fQAb hfQAb_surj)).trans eAb
  -- `Q` is nonabelian: since `P` is a nilpotent `p`-group with `P' ≠ ⊥`, `γ₃ = ⁅P', P⁆ < P'`!
  have hQ_na : ¬ IsMulCommutative Q := by
    intro hQab
    have hP'_le_γ₃ : commutator P ≤ γ₃ := by
      intro x hx
      have h1 : QuotientGroup.mk x ∈ commutator Q := by
        have hmap : (commutator P).map (QuotientGroup.mk' γ₃) ≤ commutator Q := by
          rw [Subgroup.map_le_iff_le_comap, commutator, Subgroup.commutator_le]
          intro u _ v _
          change (QuotientGroup.mk' γ₃) ⁅u, v⁆ ∈ commutator Q
          rw [show (QuotientGroup.mk' γ₃) ⁅u, v⁆ = ⁅(QuotientGroup.mk' γ₃) u, (QuotientGroup.mk' γ₃) v⁆ by
            simp [commutatorElement_def, map_mul, map_inv]]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
        exact hmap ⟨x, hx, rfl⟩
      have hbot : commutator Q = ⊥ := by
        rw [eq_bot_iff, commutator, Subgroup.commutator_le]
        intro u _ v _
        rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
        exact hQab.is_comm.comm u v
      rw [hbot, Subgroup.mem_bot] at h1
      exact (QuotientGroup.eq_one_iff x).mp h1
    -- `commutator P = ⁅commutator P, ⊤⁆` contradicts nilpotency of finite `p`-group `P`!
    have hNilp : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hlcs : ∀ k : ℕ, 1 ≤ k → commutator P ≤ (⊤ : Subgroup P).lowerCentralSeries k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          change commutator P ≤ ⁅⊤, ⊤⁆
          exact le_rfl
        | succ m =>
          have hm : commutator P ≤ (⊤ : Subgroup P).lowerCentralSeries (m + 1) := ih (by omega)
          change commutator P ≤ ⁅(⊤ : Subgroup P).lowerCentralSeries (m + 1), ⊤⁆
          exact hP'_le_γ₃.trans (Subgroup.commutator_mono hm le_rfl)
    obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries (S := (⊤ : Subgroup P))).mp
      (Group.nilpotent_of_mulEquiv Subgroup.topEquiv.symm)
    have hle : commutator P ≤ ⊥ := by
      have h1 := hlcs (n + 1) (by omega)
      have h2 : (⊤ : Subgroup P).lowerCentralSeries (n + 1) = ⊥ := by
        change ⁅(⊤ : Subgroup P).lowerCentralSeries n, ⊤⁆ = ⊥; rw [hn]; simp
      rwa [h2] at h1
    exact hP'_ne (le_bot_iff.mp hle)
  -- `commutator Q ≤ center Q` (class 2)!
  have hQ_class2 : commutator Q ≤ Subgroup.center Q := by
    rw [commutator, Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_center_iff]
    intro z
    obtain ⟨x', rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y', rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨z', rfl⟩ := QuotientGroup.mk_surjective z
    symm
    rw [← commutatorElement_eq_one_iff_mul_comm]
    change (QuotientGroup.mk ⁅⁅x', y'⁆, z'⁆ : Q) = 1
    rw [QuotientGroup.eq_one_iff]
    exact Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top x') (Subgroup.mem_top y'))
      (Subgroup.mem_top z')
  -- `G` has a `p'`-complement `H` to normal `P ◁ G` via Schur-Zassenhaus (`Subgroup.exists_right_complement'_of_coprime`)!
  have hcop : Nat.Coprime (Nat.card (P : Subgroup G)) (P : Subgroup G).index := by
    have hndvd : ¬ p ∣ (P : Subgroup G).index := P.not_dvd_index
    obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
    rw [hk]
    exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
  obtain ⟨H, hH_comp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hH_card : Nat.card H = (P : Subgroup G).index := by
    have h1 := Subgroup.card_mul_index (P : Subgroup G)
    have h2 : Nat.card (P : Subgroup G) * Nat.card H = Nat.card G := by
      have hbij := (Subgroup.isComplement_iff_bijective (P : Subgroup G) H).mp (Subgroup.isComplement'_def.mp hH_comp)
      rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ hbij)]
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h2.trans h1.symm)
  have hH_cop : ¬ p ∣ Nat.card H := hH_card ▸ P.not_dvd_index
  -- Conjugation action `φQ : H →* MulAut Q` induced from conjugation on `P ◁ G`!
  let conjP : G →* MulAut P :=
    { toFun := fun g =>
        { toFun := fun x => ⟨g * x.1 * g⁻¹, hNorm.conj_mem x.1 x.2 g⟩
          invFun := fun x => ⟨g⁻¹ * x.1 * g, by have := hNorm.conj_mem' x.1 x.2 g; simpa [mul_assoc] using this⟩
          left_inv := fun x => by apply Subtype.ext; group
          right_inv := fun x => by apply Subtype.ext; group
          map_mul' := fun x y => by
            apply Subtype.ext
            change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group }
      map_one' := by ext x; simp
      map_mul' := fun g₁ g₂ => by ext x; simp [mul_assoc] }
  let φQ : H →* MulAut Q :=
    { toFun := fun h =>
        QuotientGroup.congr γ₃ γ₃ (conjP h.1) (by
          have h1 := (Subgroup.characteristic_iff_map_eq.mp hγ₃_char) (conjP h.1)
          exact h1)
      map_one' := MulEquiv.ext fun q => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        change QuotientGroup.mk (conjP 1 x) = QuotientGroup.mk x; simp
      map_mul' := fun h₁ h₂ => MulEquiv.ext fun q => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        change QuotientGroup.mk (conjP (h₁.1 * h₂.1) x) = QuotientGroup.mk (conjP h₁.1 (conjP h₂.1 x))
        rw [map_mul]; rfl }
  -- Transport `ActionPuncturedLineStable` from `normalizerConjAction Pbar` to `actionOnAbelianization φQ`!
  have hLine_Q : ActionPuncturedLineStable p (actionOnAbelianization φQ) := by
    let eQAb_P : Abelianization Q ≃* Abelianization P :=
      (QuotientGroup.quotientMulEquivOfEq hfQAb_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective fQAb hfQAb_surj)
    let ePQ : Pbar ≃* Abelianization Q := ePbar.symm.trans eQAb_P.symm
    refine actionPuncturedLineStable_of_equiv ePQ ?_ hLine_bar
    intro n
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective n.1
    -- Decompose `g = a * h` with `a ∈ P`, `h ∈ H` using `hH_comp`!
    obtain ⟨⟨a, h⟩, hah⟩ := ((Subgroup.isComplement_iff_bijective (P : Subgroup G) H).mp (Subgroup.isComplement'_def.mp hH_comp)).2 g
    refine ⟨h, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hfAb_surj y
    -- Show `ePQ (normalizerConjAction Pbar n (fAb x)) = actionOnAbelianization φQ h (ePQ (fAb x))`!
    have hconj_bar : normalizerConjAction (Pbar : Subgroup Gbar) n (fAb x) = fAb (conjP g x) := by
      apply Subtype.ext
      change n.1 * π x.1 * n.1⁻¹ = π (g * x.1 * g⁻¹)
      rw [← hg]; simp [π, map_mul, map_inv]
    rw [hconj_bar]
    have hePQ_fAb : ∀ u : P, ePQ (fAb u) = Abelianization.of (QuotientGroup.mk u) := fun u => by
      have h1 : ePbar (Abelianization.of u) = fAb u := rfl
      have h2 : eQAb_P (Abelianization.of (QuotientGroup.mk u)) = Abelianization.of u := rfl
      change eQAb_P.symm (ePbar.symm (fAb u)) = Abelianization.of (QuotientGroup.mk u)
      rw [← h1, ePbar.symm_apply_apply]
      exact eQAb_P.symm_apply_eq.mpr h2.symm
    rw [hePQ_fAb, hePQ_fAb]
    change Abelianization.of (QuotientGroup.mk (conjP g x)) =
      Abelianization.of (QuotientGroup.mk (conjP h.1 x))
    -- Since `g = a * h` with `a ∈ P`, `conjP g x = a * conjP h x * a⁻¹` has the SAME image in `Abelianization Q`!
    have hgh : conjP g x = a * conjP h.1 x * a⁻¹ := by
      apply Subtype.ext
      change g * x.1 * g⁻¹ = a.1 * (h.1 * x.1 * h.1⁻¹) * a.1⁻¹
      rw [← hah]; change (a.1 * h.1) * x.1 * (a.1 * h.1)⁻¹ = _; group
    rw [hgh]
    have hmk : (QuotientGroup.mk (a * conjP h.1 x * a⁻¹) : Q) =
        (QuotientGroup.mk a : Q) * QuotientGroup.mk (conjP h.1 x) * (QuotientGroup.mk a)⁻¹ := rfl
    rw [hmk, map_mul, map_mul, map_inv, mul_comm (Abelianization.of (QuotientGroup.mk a)), mul_assoc,
      mul_inv_cancel, mul_one]
  -- Apply Maschke-averaging lemma: `Q` has exponent `p`, hence `Q ≃* Heis3 p` and `|Q| = p^3`!
  have hQ_exp : ∀ x : Q, x ^ p = 1 :=
    class2_exp_p_of_puncturedLineStable p hp2 hQp hQ_na hQ_class2 eQAb hH_cop φQ hLine_Q
  obtain ⟨eHeisQ⟩ := heis3_iso_of_class2_exp_p p hp2 hQp hQ_na hQ_class2 eQAb hQ_exp
  -- Prove `γ₃ = ⊥` via Lemma 2.4(1) (`lem_2_4_normal_pgroup_cor_proved`)!
  have hγ₃_bot : γ₃ = ⊥ := by
    by_contra hne
    have hγ₃_G_ne : γ₃_G ≠ ⊥ := by
      intro hbot; apply hne; rw [eq_bot_iff]; intro x hx
      have hmem : x.1 ∈ γ₃_G := ⟨x, hx, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem; exact Subtype.ext hmem
    have h24_γ := lem_2_4_normal_pgroup_cor_proved p hp hloc γ₃_G hγ₃_G_ne hγ₃_G_p P
    have hγ₃_sub : γ₃_G.subgroupOf (P : Subgroup G) = γ₃ := by
      ext x; change x.1 ∈ γ₃_G ↔ x ∈ γ₃
      constructor
      · rintro ⟨y, hy, hyx⟩; have : y = x := Subtype.ext hyx; rwa [← this]
      · intro hx; exact ⟨x, hx, rfl⟩
    have hQ_ineq : Nat.card Q ≤ (Monoid.exponent Q) ^ 2 := by
      have eQ : (P ⧸ γ₃_G.subgroupOf (P : Subgroup G)) ≃* Q :=
        QuotientGroup.quotientMulEquivOfEq hγ₃_sub
      rw [← Nat.card_congr eQ.toEquiv, ← Monoid.exponent_eq_of_mulEquiv eQ]
      exact h24_γ
    have hcardQ : Nat.card Q = p ^ 3 := by rw [Nat.card_congr eHeisQ.toEquiv, heis3_card p]
    have hexpQ : Monoid.exponent Q ≤ p :=
      Nat.le_of_dvd hp.pos (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hQ_exp)
    have hle : p ^ 3 ≤ p ^ 2 := hcardQ ▸ hQ_ineq.trans (Nat.pow_le_pow_left hexpQ 2)
    have hlt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by decide)
    omega
  -- Therefore `P ≃* Q ≃* Heis3 p`, and `lem_2_7_part2_proved` gives the exact Table 2 conditions!
  let ePQ_bot : P ≃* Q :=
    (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hγ₃_bot.symm)
  let eHeisP : P ≃* Heis3 p := ePQ_bot.trans eHeisQ
  have hCtrl : ∀ (x y : P) (g : G), g * x.1 * g⁻¹ = y.1 →
      ∃ n : Subgroup.normalizer ((P : Subgroup G) : Set G), n.1 * x.1 * n.1⁻¹ = y.1 := fun x y g hgy =>
    ⟨⟨g, Subgroup.mem_normalizer_iff.mpr (fun z => ⟨fun hz => hNorm.conj_mem z hz g, fun hz => by
      have h1 := hNorm.conj_mem' (g * z * g⁻¹) hz g
      simpa [mul_assoc] using h1⟩)⟩, hgy⟩
  have h27 := ((lem_2_7_part2_proved G p hp hp2 P ⟨eHeisP⟩ hF).2 hCtrl).mp hloc
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hp2, ⟨eHeisP⟩, h27.1, h27.2⟩)))

end NormalSylowProp31

/-! ## Section 3: Reusable Core, Fitting, and Solvable Radical Foundations -/

section CoreFittingFoundations

private lemma normal_sup_of_normal {G : Type*} [Group G] (M N : Subgroup G)
    [M.Normal] [N.Normal] : (M ⊔ N).Normal where
  conj_mem x hx g := by
    have hle : M ⊔ N ≤ (M ⊔ N).comap (MulAut.conj g).toMonoidHom :=
      sup_le
        (fun a ha => Subgroup.mem_sup_left (Subgroup.Normal.conj_mem inferInstance a ha g))
        (fun b hb => Subgroup.mem_sup_right (Subgroup.Normal.conj_mem inferInstance b hb g))
    exact hle hx

private lemma card_sup_dvd_mul_of_normal {G : Type*} [Group G] [Finite G] (M N : Subgroup G)
    [M.Normal] : Nat.card (M ⊔ N : Subgroup G) ∣ Nat.card M * Nat.card N := by
  have h1 := M.relIndex_mul_card N
  have h2 := M.relIndex_mul_card (M ⊔ N)
  rw [inf_eq_left.mpr (le_sup_left : M ≤ M ⊔ N)] at h2
  change M.relIndex (M ⊔ N) * Nat.card M = Nat.card (M ⊔ N : Subgroup G) at h2
  rw [Subgroup.relIndex_sup_left] at h2
  refine ⟨Nat.card (M ⊓ N : Subgroup G), ?_⟩
  calc Nat.card M * Nat.card N
      = Nat.card M * (M.relIndex N * Nat.card (M ⊓ N : Subgroup G)) := by rw [h1]
    _ = (M.relIndex N * Nat.card M) * Nat.card (M ⊓ N : Subgroup G) := by ring
    _ = Nat.card (M ⊔ N : Subgroup G) * Nat.card (M ⊓ N : Subgroup G) := by rw [h2]

lemma isPGroup_corePSubgroup {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    IsPGroup p (corePSubgroup G p) := by
  let S : Set (Subgroup G) := {N | N.Normal ∧ IsPGroup p N}
  -- Every finite join of normal `p`-subgroups is a normal `p`-subgroup; `Subgroup G` is finite!
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let F : Finset (Subgroup G) := Finset.univ.filter (fun N => N ∈ S)
  let supSub : Finset (Subgroup G) → Subgroup G := fun T => T.sup id
  have hsSup : corePSubgroup G p = supSub F := by
    apply le_antisymm
    · refine sSup_le fun N hN => Finset.le_sup (f := (id : Subgroup G → Subgroup G)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)
    · refine Finset.sup_le fun N hN => le_sSup (Finset.mem_filter.mp hN).2
  rw [hsSup]
  have hfold : ∀ (T : Finset (Subgroup G)), (∀ N ∈ T, N.Normal ∧ IsPGroup p N) →
      (supSub T).Normal ∧ IsPGroup p (supSub T) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      have heq : supSub ∅ = ⊥ := Finset.sup_empty
      exact heq.symm ▸ ⟨inferInstance, IsPGroup.of_bot⟩
    | insert N T hNT ih =>
      have heq : supSub (insert N T) = N ⊔ supSub T := Finset.sup_insert
      have hN := hT N (Finset.mem_insert_self N T)
      have hT' := ih (fun M hM => hT M (Finset.mem_insert_of_mem hM))
      have : N.Normal := hN.1
      have : (supSub T).Normal := hT'.1
      exact heq.symm ▸ ⟨normal_sup_of_normal N (supSub T), hN.2.to_sup_of_normal_left hT'.2⟩
  exact (hfold F fun N hN => (Finset.mem_filter.mp hN).2).2

lemma le_corePSubgroup {G : Type*} [Group G] {p : ℕ} {N : Subgroup G}
    (hNorm : N.Normal) (hp : IsPGroup p N) : N ≤ corePSubgroup G p :=
  le_sSup ⟨hNorm, hp⟩

lemma coprime_card_corePPrimeSubgroup {G : Type*} [Group G] [Finite G] (p : ℕ) :
    Nat.Coprime (Nat.card (corePPrimeSubgroup G p)) p := by
  let S : Set (Subgroup G) := {N | N.Normal ∧ Nat.Coprime (Nat.card N) p}
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let F : Finset (Subgroup G) := Finset.univ.filter (fun N => N ∈ S)
  let supSub : Finset (Subgroup G) → Subgroup G := fun T => T.sup id
  have hsSup : corePPrimeSubgroup G p = supSub F := by
    apply le_antisymm
    · refine sSup_le fun N hN => Finset.le_sup (f := (id : Subgroup G → Subgroup G)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)
    · refine Finset.sup_le fun N hN => le_sSup (Finset.mem_filter.mp hN).2
  rw [hsSup]
  have hfold : ∀ (T : Finset (Subgroup G)), (∀ N ∈ T, N.Normal ∧ Nat.Coprime (Nat.card N) p) →
      (supSub T).Normal ∧ Nat.Coprime (Nat.card (supSub T)) p := by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      dsimp only [supSub]; rw [Finset.sup_empty]
      exact ⟨inferInstance, by rw [Subgroup.card_bot]; exact Nat.coprime_one_left p⟩
    | insert N T hNT ih =>
      dsimp only [supSub] at ih ⊢
      rw [Finset.sup_insert]
      have hN := hT N (Finset.mem_insert_self N T)
      have hT' := ih (fun M hM => hT M (Finset.mem_insert_of_mem hM))
      have : N.Normal := hN.1
      have : (supSub T).Normal := hT'.1
      refine ⟨normal_sup_of_normal N (supSub T), ?_⟩
      exact (hN.2.mul_left hT'.2).coprime_dvd_left (card_sup_dvd_mul_of_normal N (supSub T))
  exact (hfold F fun N hN => (Finset.mem_filter.mp hN).2).2

lemma le_corePPrimeSubgroup {G : Type*} [Group G] [Finite G] {p : ℕ} {N : Subgroup G}
    (hNorm : N.Normal) (hcop : Nat.Coprime (Nat.card N) p) : N ≤ corePPrimeSubgroup G p :=
  le_sSup ⟨hNorm, hcop⟩

/-- `O_p(G / O_p(G)) = ⊥`. -/
lemma corePSubgroup_quotient_eq_bot {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    corePSubgroup (G ⧸ corePSubgroup G p) p = ⊥ := by
  let N := corePSubgroup G p
  let K := corePSubgroup (G ⧸ N) p
  let Kpre : Subgroup G := K.comap (QuotientGroup.mk' N)
  have hKpre_norm : Kpre.Normal := Subgroup.Normal.comap (corePSubgroup_normal (G ⧸ N) p) (QuotientGroup.mk' N)
  have hKpre_p : IsPGroup p Kpre := by
    -- `Nat.card Kpre = Nat.card K * Nat.card N`, both `p`-powers!
    have hN_le : N ≤ Kpre := fun x hx => by
      change (QuotientGroup.mk x : G ⧸ N) ∈ K
      rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact K.one_mem
    let f : Kpre →* K :=
      { toFun := fun x => ⟨(QuotientGroup.mk' N) x.1, x.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1) }
    have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hf_ker : Nat.card f.ker = Nat.card N := by
      let e : f.ker ≃ N :=
        { toFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp (congr_arg Subtype.val x.2)⟩
          invFun := fun y => ⟨⟨y.1, hN_le y.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff y.1).mpr y.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr e
    have hcard : Nat.card Kpre = Nat.card K * Nat.card N := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
      have eQ := QuotientGroup.quotientKerEquivOfSurjective f hf_surj
      rw [h1, Nat.card_congr eQ.toEquiv, hf_ker]
    obtain ⟨a, ha⟩ := (isPGroup_corePSubgroup (G := G ⧸ N) p).exists_card_eq
    obtain ⟨b, hb⟩ := (isPGroup_corePSubgroup (G := G) p).exists_card_eq
    exact IsPGroup.of_card (by rw [hcard, ha, hb, ← pow_add])
  have hle : Kpre ≤ N := le_corePSubgroup hKpre_norm hKpre_p
  rw [eq_bot_iff]; intro y hy
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  exact (QuotientGroup.eq_one_iff x).mpr (hle hy)

/-- `O_{p'}(G / O_{p'}(G)) = ⊥`. -/
lemma corePPrimeSubgroup_quotient_eq_bot {G : Type*} [Group G] [Finite G] (p : ℕ) :
    corePPrimeSubgroup (G ⧸ corePPrimeSubgroup G p) p = ⊥ := by
  let N := corePPrimeSubgroup G p
  let K := corePPrimeSubgroup (G ⧸ N) p
  let Kpre : Subgroup G := K.comap (QuotientGroup.mk' N)
  have hKpre_norm : Kpre.Normal := Subgroup.Normal.comap (corePPrimeSubgroup_normal (G ⧸ N) p) (QuotientGroup.mk' N)
  have hKpre_cop : Nat.Coprime (Nat.card Kpre) p := by
    have hN_le : N ≤ Kpre := fun x hx => by
      change (QuotientGroup.mk x : G ⧸ N) ∈ K
      rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact K.one_mem
    let f : Kpre →* K :=
      { toFun := fun x => ⟨(QuotientGroup.mk' N) x.1, x.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1) }
    have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hf_ker : Nat.card f.ker = Nat.card N := by
      let e : f.ker ≃ N :=
        { toFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp (congr_arg Subtype.val x.2)⟩
          invFun := fun y => ⟨⟨y.1, hN_le y.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff y.1).mpr y.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr e
    have hcard : Nat.card Kpre = Nat.card K * Nat.card N := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
      have eQ := QuotientGroup.quotientKerEquivOfSurjective f hf_surj
      rw [h1, Nat.card_congr eQ.toEquiv, hf_ker]
    rw [hcard]
    exact (coprime_card_corePPrimeSubgroup (G := G ⧸ N) p).mul_left (coprime_card_corePPrimeSubgroup (G := G) p)
  have hle : Kpre ≤ N := le_corePPrimeSubgroup hKpre_norm hKpre_cop
  rw [eq_bot_iff]; intro y hy
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  exact (QuotientGroup.eq_one_iff x).mpr (hle hy)

/-- Fitting's theorem: `fittingSubgroup G` is nilpotent! -/
lemma isNilpotent_fittingSubgroup {G : Type*} [Group G] [Finite G] :
    Group.IsNilpotent (fittingSubgroup G) := by
  let S : Set (Subgroup G) := {N | N.Normal ∧ Group.IsNilpotent N}
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let F : Finset (Subgroup G) := Finset.univ.filter (fun N => N ∈ S)
  let supSub : Finset (Subgroup G) → Subgroup G := fun T => T.sup id
  have hsSup : fittingSubgroup G = supSub F := by
    apply le_antisymm
    · refine sSup_le fun N hN => Finset.le_sup (f := (id : Subgroup G → Subgroup G)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)
    · refine Finset.sup_le fun N hN => le_sSup (Finset.mem_filter.mp hN).2
  rw [hsSup]
  -- Fitting's theorem for two normal nilpotent subgroups `M, N ◁ G`: `M ⊔ N` is nilpotent!
  -- Proof via Sylow characterization (`Group.isNilpotent_of_finite_tfae`):
  -- For every prime `p`, the unique Sylow `p`-subgroups `M_p ◁ G` and `N_p ◁ G` are normal, so
  -- `M_p ⊔ N_p` is a normal `p`-subgroup of `M ⊔ N` of full `p`-part, hence is the unique normal Sylow `p`-subgroup!
  have hsup_nilp : ∀ (M N : Subgroup G), M.Normal → Group.IsNilpotent M →
      N.Normal → Group.IsNilpotent N → Group.IsNilpotent (M ⊔ N : Subgroup G) := by
    intro M N hMnorm hMnilp hNnorm hNnilp
    have : M.Normal := hMnorm
    have : N.Normal := hNnorm
    have : Group.IsNilpotent M := hMnilp
    have : Group.IsNilpotent N := hNnilp
    rw [Group.isNilpotent_of_finite_tfae.out 1 4 rfl rfl]
    intro p hpFact P
    have hp : p.Prime := Fact.out
    -- Let `M_p`, `N_p` be the unique normal Sylow `p`-subgroups of `M` and `N`!
    obtain ⟨PM⟩ := (inferInstance : Nonempty (Sylow p M))
    obtain ⟨PN⟩ := (inferInstance : Nonempty (Sylow p N))
    have hPM_norm_M : (PM : Subgroup M).Normal := inferInstance
    have hPN_norm_N : (PN : Subgroup N).Normal := inferInstance
    have hPM_char : (PM : Subgroup M).Characteristic := PM.characteristic_of_normal hPM_norm_M
    have hPN_char : (PN : Subgroup N).Characteristic := PN.characteristic_of_normal hPN_norm_N
    let PM_G : Subgroup G := (PM : Subgroup M).map M.subtype
    let PN_G : Subgroup G := (PN : Subgroup N).map N.subtype
    have hPM_G_norm : PM_G.Normal := normal_map_subtype_of_characteristic M (PM : Subgroup M) hPM_char
    have hPN_G_norm : PN_G.Normal := normal_map_subtype_of_characteristic N (PN : Subgroup N) hPN_char
    have hPM_p : IsPGroup p PM_G := PM.isPGroup'.map M.subtype
    have hPN_p : IsPGroup p PN_G := PN.isPGroup'.map N.subtype
    let Q_G : Subgroup G := PM_G ⊔ PN_G
    have hQ_G_norm : Q_G.Normal := normal_sup_of_normal PM_G PN_G
    have hQ_p : IsPGroup p Q_G := hPM_p.to_sup_of_normal_left hPN_p
    have hQ_le : Q_G ≤ M ⊔ N := sup_le
      ((Subgroup.map_subtype_le _).trans le_sup_left)
      ((Subgroup.map_subtype_le _).trans le_sup_right)
    let Q : Subgroup (M ⊔ N : Subgroup G) := Q_G.subgroupOf (M ⊔ N)
    have hQ_norm : Q.Normal := Subgroup.normal_subgroupOf
    have hQ_p' : IsPGroup p Q := by
      let eQ : Q ≃* Q.map (M ⊔ N).subtype := Q.equivMapOfInjective (M ⊔ N).subtype Subtype.val_injective
      have hmap_le : Q.map (M ⊔ N).subtype ≤ Q_G := by rintro _ ⟨x, hx, rfl⟩; exact hx
      exact hQ_p.of_injective ((Subgroup.inclusion hmap_le).comp eQ.toMonoidHom)
        ((Subgroup.inclusion_injective hmap_le).comp eQ.injective)
    -- Show `p ∤ Q.index` (so `Q` is a Sylow `p`-subgroup, hence `P = Q` is normal)!
    have hQ_idx : ¬ p ∣ Q.index := by
      -- `|(M ⊔ N) / Q| = |((M ⊔ N) / Q_G)|` divides `|M / PM_G| * |N / PN_G|`, both coprime to `p`!
      have hcard_Q : Nat.card Q = Nat.card Q_G := by
        let e : Q ≃ Q_G :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, hQ_le y.2⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Nat.card_congr e
      -- Map `M × N → (M ⊔ N) ⧸ Q` has kernel containing `PM × PN`, so `Q.index ∣ PM.index * PN.index`!
      let qM : M →* ((M ⊔ N : Subgroup G) ⧸ Q) :=
        (QuotientGroup.mk' Q).comp (Subgroup.inclusion le_sup_left)
      let qN : N →* ((M ⊔ N : Subgroup G) ⧸ Q) :=
        (QuotientGroup.mk' Q).comp (Subgroup.inclusion le_sup_right)
      have hPM_le_ker : (PM : Subgroup M) ≤ qM.ker := fun x hx => by
        change (QuotientGroup.mk ⟨x.1, Subgroup.mem_sup_left x.2⟩ : (M ⊔ N : Subgroup G) ⧸ Q) = 1
        rw [QuotientGroup.eq_one_iff]
        exact Subgroup.mem_sup_left ⟨x, hx, rfl⟩
      have hPN_le_ker : (PN : Subgroup N) ≤ qN.ker := fun x hx => by
        change (QuotientGroup.mk ⟨x.1, Subgroup.mem_sup_right x.2⟩ : (M ⊔ N : Subgroup G) ⧸ Q) = 1
        rw [QuotientGroup.eq_one_iff]
        exact Subgroup.mem_sup_right ⟨x, hx, rfl⟩
      have hcard_rM : Nat.card qM.range ∣ (PM : Subgroup M).index := by
        have h1 : Nat.card qM.range = qM.ker.index := by
          rw [Subgroup.index_eq_card]
          exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange qM).toEquiv).symm
        rw [h1]; exact Subgroup.index_dvd_of_le hPM_le_ker
      have hcard_rN : Nat.card qN.range ∣ (PN : Subgroup N).index := by
        have h1 : Nat.card qN.range = qN.ker.index := by
          rw [Subgroup.index_eq_card]
          exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange qN).toEquiv).symm
        rw [h1]; exact Subgroup.index_dvd_of_le hPN_le_ker
      have hsup_range : qM.range ⊔ qN.range = ⊤ := by
        have hle : M ⊔ N ≤ ((qM.range ⊔ qN.range).comap (QuotientGroup.mk' Q)).map (M ⊔ N).subtype :=
          sup_le
            (fun a ha => ⟨⟨a, Subgroup.mem_sup_left ha⟩, Subgroup.mem_sup_left ⟨⟨a, ha⟩, rfl⟩, rfl⟩)
            (fun b hb => ⟨⟨b, Subgroup.mem_sup_right hb⟩, Subgroup.mem_sup_right ⟨⟨b, hb⟩, rfl⟩, rfl⟩)
        rw [eq_top_iff]; intro y _
        obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective y
        rcases hle hx with ⟨⟨x', hx'⟩, hm, hxx'⟩
        have hsub : (⟨x', hx'⟩ : (M ⊔ N : Subgroup G)) = ⟨x, hx⟩ := Subtype.ext hxx'
        exact hsub ▸ hm
      have hqM_norm : qM.range.Normal := by
        constructor; intro z hz g
        rcases hz with ⟨a, rfl⟩
        obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective g
        refine ⟨⟨x * a.1 * x⁻¹, hMnorm.conj_mem a.1 a.2 x⟩, ?_⟩
        change (QuotientGroup.mk' Q) ⟨x * a.1 * x⁻¹, _⟩ =
          (QuotientGroup.mk' Q) ⟨x, hx⟩ * (QuotientGroup.mk' Q) ⟨a.1, _⟩ * ((QuotientGroup.mk' Q) ⟨x, hx⟩)⁻¹
        rw [← map_inv, ← map_mul, ← map_mul]; rfl
      have hcard_top : Nat.card ((M ⊔ N : Subgroup G) ⧸ Q) ∣ Nat.card qM.range * Nat.card qN.range := by
        have h1 := card_sup_dvd_mul_of_normal qM.range qN.range
        rwa [hsup_range, Nat.card_congr Subgroup.topEquiv.toEquiv] at h1
      rw [Subgroup.index_eq_card]
      intro hdvd
      have hdvd2 := hdvd.trans (hcard_top.trans (Nat.mul_dvd_mul hcard_rM hcard_rN))
      rcases hp.dvd_mul.mp hdvd2 with h1 | h2
      · exact PM.not_dvd_index h1
      · exact PN.not_dvd_index h2
    -- Since `Q ◁ (M ⊔ N)` is a `p`-subgroup with `p ∤ Q.index`, `Q = P`!
    obtain ⟨S, hQS⟩ := hQ_p'.exists_le_sylow
    have hQ_eq_S : Q = (S : Subgroup (M ⊔ N : Subgroup G)) := by
      apply Subgroup.eq_of_le_of_card_ge (H := Q) (K := (S : Subgroup (M ⊔ N : Subgroup G))) hQS
      have h1 := Subgroup.card_mul_index Q
      have h2 := Subgroup.card_mul_index (S : Subgroup (M ⊔ N : Subgroup G))
      have hcop_S : Nat.Coprime (Nat.card (S : Subgroup (M ⊔ N : Subgroup G))) Q.index := by
        obtain ⟨k, hk⟩ := S.isPGroup'.exists_card_eq
        rw [hk]; exact (hp.coprime_iff_not_dvd.mpr hQ_idx).pow_left k
      have hdvd_S : Nat.card (S : Subgroup (M ⊔ N : Subgroup G)) ∣ Nat.card Q :=
        hcop_S.dvd_of_dvd_mul_right (by rw [h1, ← h2]; exact dvd_mul_right _ _)
      exact Nat.le_of_dvd Nat.card_pos hdvd_S
    have hS_norm : (S : Subgroup (M ⊔ N : Subgroup G)).Normal := hQ_eq_S ▸ hQ_norm
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (↥(M ⊔ N : Subgroup G)) S P
    have hP_eq_S : g • S = S :=
      Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.mem_normalizer_iff.mpr fun x =>
        ⟨fun hx => hS_norm.conj_mem x hx g, fun hx => by
          have := hS_norm.conj_mem' (g * x * g⁻¹) hx g; simpa [mul_assoc] using this⟩)
    rw [hP_eq_S]; exact hS_norm
  have hfold : ∀ (T : Finset (Subgroup G)), (∀ N ∈ T, N.Normal ∧ Group.IsNilpotent N) →
      (supSub T).Normal ∧ Group.IsNilpotent (supSub T) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      have heq : supSub ∅ = ⊥ := Finset.sup_empty
      exact heq.symm ▸ ⟨inferInstance, inferInstance⟩
    | insert N T hNT ih =>
      have heq : supSub (insert N T) = N ⊔ supSub T := Finset.sup_insert
      have hN := hT N (Finset.mem_insert_self N T)
      have hT' := ih (fun M hM => hT M (Finset.mem_insert_of_mem hM))
      have : N.Normal := hN.1
      have : (supSub T).Normal := hT'.1
      exact heq.symm ▸ ⟨normal_sup_of_normal N (supSub T),
        hsup_nilp N (supSub T) hN.1 hN.2 hT'.1 hT'.2⟩
  exact (hfold F fun N hN => (Finset.mem_filter.mp hN).2).2

lemma le_fittingSubgroup {G : Type*} [Group G] {N : Subgroup G}
    (hNorm : N.Normal) (hNilp : Group.IsNilpotent N) : N ≤ fittingSubgroup G :=
  le_sSup ⟨hNorm, hNilp⟩

/-- For any finite solvable group `G`, `C_G(F(G)) ≤ F(G)` (Fitting's lemma)! -/
lemma centralizer_fittingSubgroup_le_of_isSolvable {G : Type*} [Group G] [Finite G]
    (hSolv : Group.IsSolvable G) :
    Subgroup.centralizer (fittingSubgroup G : Set G) ≤ fittingSubgroup G := by
  let F := fittingSubgroup G
  let C := Subgroup.centralizer (F : Set G)
  have hF_norm : F.Normal := fittingSubgroup_normal G
  have hC_norm : C.Normal := ⟨fun c hc g => by
    rw [Subgroup.mem_centralizer_iff] at hc ⊢
    intro x hx
    have h1 := hc (g⁻¹ * x * g) (by have := hF_norm.conj_mem' x hx g; simpa [mul_assoc] using this)
    calc x * (g * c * g⁻¹) = g * ((g⁻¹ * x * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * x * g)) * g⁻¹ := by rw [h1]
      _ = g * c * g⁻¹ * x := by group⟩
  have hF_nilp : Group.IsNilpotent F := isNilpotent_fittingSubgroup
  by_contra hnot
  -- Form the nontrivial normal subgroup `Cbar := C.map (mk' F) ◁ G ⧸ F`!
  let π := QuotientGroup.mk' F
  let Cbar : Subgroup (G ⧸ F) := C.map π
  have hCbar_norm : Cbar.Normal := Subgroup.Normal.map hC_norm π (QuotientGroup.mk'_surjective F)
  have hCbar_ne : Cbar ≠ ⊥ := by
    intro hbot; apply hnot
    intro x hx
    have h1 : π x ∈ Cbar := ⟨x, hx, rfl⟩
    rw [hbot, Subgroup.mem_bot] at h1
    exact (QuotientGroup.eq_one_iff x).mp h1
  -- Since `Cbar` is finite solvable and nontrivial, take its last nontrivial derived subgroup `Abar ◁ G ⧸ F` (abelian, nontrivial)!
  have hG_solv : Group.IsSolvable G := hSolv
  have hCbar_solv : Group.IsSolvable Cbar := inferInstance
  have hex_ab : ∃ Abar : Subgroup (G ⧸ F), Abar.Normal ∧ Abar ≤ Cbar ∧ Abar ≠ ⊥ ∧ IsMulCommutative Abar := by
    -- Find largest `k` with `derivedSeries Cbar k ≠ ⊥`!
    obtain ⟨n, hn⟩ := hCbar_solv.solvable
    have hne0 : derivedSeries Cbar 0 ≠ ⊥ := by
      rw [derivedSeries_zero]; intro htop; apply hCbar_ne
      rw [eq_bot_iff]; intro x hx
      have : (⟨x, hx⟩ : Cbar) ∈ (⊤ : Subgroup Cbar) := Subgroup.mem_top _
      rw [htop, Subgroup.mem_bot] at this
      exact congr_arg Subtype.val this
    have hex_k : ∃ k : ℕ, derivedSeries Cbar k ≠ ⊥ ∧ derivedSeries Cbar (k + 1) = ⊥ := by
      by_contra hall; push Not at hall
      have hne_all : ∀ m : ℕ, derivedSeries Cbar m ≠ ⊥ := fun m => by
        induction m with
        | zero => exact hne0
        | succ m ih => exact hall m ih
      exact hne_all n hn
    rcases hex_k with ⟨k, hk_ne, hk1_bot⟩
    let D : Subgroup Cbar := derivedSeries Cbar k
    have hD_char : D.Characteristic := by
      dsimp only [D]
      clear hk_ne hk1_bot hn hne0
      induction k with
      | zero => rw [derivedSeries_zero]; infer_instance
      | succ k ih =>
        change (⁅derivedSeries Cbar k, derivedSeries Cbar k⁆).Characteristic
        rw [Subgroup.characteristic_iff_map_le]; intro φ
        rw [Subgroup.map_commutator]
        exact Subgroup.commutator_mono ((Subgroup.characteristic_iff_map_le.mp ih) φ)
          ((Subgroup.characteristic_iff_map_le.mp ih) φ)
    let Abar : Subgroup (G ⧸ F) := D.map Cbar.subtype
    have hAbar_norm : Abar.Normal := normal_map_subtype_of_characteristic Cbar D hD_char
    have hAbar_le : Abar ≤ Cbar := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hAbar_ne : Abar ≠ ⊥ := by
      intro hbot; apply hk_ne; rw [eq_bot_iff]; intro x hx
      have hmem : x.1 ∈ Abar := ⟨x, hx, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem; exact Subtype.ext hmem
    have hAbar_ab : IsMulCommutative Abar := by
      refine ⟨⟨fun a b => ?_⟩⟩
      rcases a.2 with ⟨x, hx, hxa⟩
      rcases b.2 with ⟨y, hy, hyb⟩
      apply Subtype.ext
      change (a : G ⧸ F) * (b : G ⧸ F) = (b : G ⧸ F) * (a : G ⧸ F)
      rw [← hxa, ← hyb]
      have hcomm : ⁅x, y⁆ ∈ derivedSeries Cbar (k + 1) :=
        Subgroup.commutator_mem_commutator hx hy
      rw [hk1_bot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hcomm
      exact congr_arg Subtype.val hcomm
    exact ⟨Abar, hAbar_norm, hAbar_le, hAbar_ne, hAbar_ab⟩
  rcases hex_ab with ⟨Abar, hAbar_norm, hAbar_le, hAbar_ne, hAbar_ab⟩
  -- Pull back `Abar` to `A := Abar.comap π ◁ G`: `A ≤ F ⊔ C`, `F < A`, and `A` is nilpotent (`⁅A, A⁆ ≤ F ∩ C = Z(F)` is central in `A`!)!
  let A : Subgroup G := Abar.comap π
  have hA_norm : A.Normal := Subgroup.Normal.comap hAbar_norm π
  let B : Subgroup G := A ⊓ C
  have hB_norm : B.Normal := Subgroup.normal_inf_normal A C
  have hB_comm_le : ∀ x y : B, ⁅x, y⁆ ∈ Subgroup.center B := fun x y => by
    have hxy_F : ((⁅x, y⁆ : B) : G) ∈ F := by
      have h1 : π (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) = 1 := by
        have hxA : π x.1 ∈ Abar := x.2.1
        have hyA : π y.1 ∈ Abar := y.2.1
        have hcomm : (⟨π x.1, hxA⟩ : Abar) * ⟨π y.1, hyA⟩ = ⟨π y.1, hyA⟩ * ⟨π x.1, hxA⟩ :=
          hAbar_ab.is_comm.comm _ _
        have h2 : π x.1 * π y.1 = π y.1 * π x.1 := congr_arg Subtype.val hcomm
        simp only [map_mul, map_inv, h2]; group
      exact (QuotientGroup.eq_one_iff _).mp h1
    rw [Subgroup.mem_center_iff]
    intro z
    apply Subtype.ext
    exact (Subgroup.mem_centralizer_iff.mp z.2.2 ((⁅x, y⁆ : B) : G) hxy_F).symm
  have hB_nilp : Group.IsNilpotent B := by
    have htop : Group.IsNilpotent (⊤ : Subgroup B) := by
      rw [Subgroup.isNilpotent_iff_lowerCentralSeries]
      refine ⟨2, ?_⟩
      rw [eq_bot_iff]
      change ⁅⁅(⊤ : Subgroup B), (⊤ : Subgroup B)⁆, (⊤ : Subgroup B)⁆ ≤ ⊥
      rw [Subgroup.commutator_le]
      intro u hu v _
      have hu_cent : u ∈ Subgroup.center B := by
        have hle : ⁅(⊤ : Subgroup B), (⊤ : Subgroup B)⁆ ≤ Subgroup.center B := by
          rw [Subgroup.commutator_le]; intro x _ y _; exact hB_comm_le x y
        exact hle hu
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp hu_cent v).symm
    exact Group.nilpotent_of_mulEquiv Subgroup.topEquiv
  have hB_le_F : B ≤ F := le_fittingSubgroup hB_norm hB_nilp
  -- Contradiction: `Abar ≠ ⊥`, pick `y ∈ Abar \ {1}`; since `Abar ≤ Cbar`, `y = π c` with `c ∈ C`, hence `c ∈ A ⊓ C = B ≤ F`, so `y = 1`!
  have hbot : Abar = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    rcases hAbar_le hy with ⟨c, hcC, rfl⟩
    have hcB : c ∈ B := ⟨hy, hcC⟩
    exact (QuotientGroup.eq_one_iff c).mpr (hB_le_F hcB)
  exact hAbar_ne hbot

/-- In a finite solvable group `G`, if `O_{p'}(G) = 1`, then `F(G) = O_p(G)` (and `F(G) ≠ ⊥` if `G ≠ 1`)! -/
lemma fittingSubgroup_eq_corePSubgroup_of_corePPrime_bot {G : Type*} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (hbot : corePPrimeSubgroup G p = ⊥) :
    fittingSubgroup G = corePSubgroup G p := by
  have hF_norm : (fittingSubgroup G).Normal := fittingSubgroup_normal G
  have hF_nilp : Group.IsNilpotent (fittingSubgroup G) := isNilpotent_fittingSubgroup
  apply le_antisymm
  · -- Every Sylow `q`-subgroup of `F(G)` for `q ≠ p` is normal in `G` and `p'`, hence `= ⊥`!
    have hF_p : IsPGroup p (fittingSubgroup G) := by
      have hp : p.Prime := Fact.out
      rw [isPGroup_iff_primeFactors_card_subset hp.ne_zero]
      intro q hq
      obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
      have hqp : q = p := by
        by_contra hqp
        have : Fact q.Prime := ⟨hq_prime⟩
        obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q (fittingSubgroup G)))
        have hQ_norm_F : (Q : Subgroup (fittingSubgroup G)).Normal := inferInstance
        have hQ_char : (Q : Subgroup (fittingSubgroup G)).Characteristic := Q.characteristic_of_normal hQ_norm_F
        let Q_G : Subgroup G := (Q : Subgroup (fittingSubgroup G)).map (fittingSubgroup G).subtype
        have hQ_G_norm : Q_G.Normal := normal_map_subtype_of_characteristic _ _ hQ_char
        have hQ_cop : Nat.Coprime (Nat.card Q_G) p := by
          obtain ⟨k, hk⟩ := (Q.isPGroup'.map (fittingSubgroup G).subtype).exists_card_eq
          rw [hk]
          exact (hq_prime.coprime_iff_not_dvd.mpr (fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hd))).pow_left k
        have hQ_le_bot : Q_G ≤ ⊥ := hbot ▸ le_corePPrimeSubgroup hQ_G_norm hQ_cop
        have hQ_card1 : Nat.card Q = 1 := by
          have h1 : Nat.card Q_G = 1 := by
            rw [le_bot_iff.mp hQ_le_bot, Subgroup.card_bot]
          rwa [Nat.card_congr ((Q : Subgroup (fittingSubgroup G)).equivMapOfInjective (fittingSubgroup G).subtype Subtype.val_injective).toEquiv]
        have hq_not_dvd : ¬ q ∣ Nat.card (fittingSubgroup G) := by
          rw [← Subgroup.card_mul_index (Q : Subgroup (fittingSubgroup G)), hQ_card1, one_mul]
          exact Q.not_dvd_index
        exact hq_not_dvd hq_dvd
      rw [hqp]
      exact Nat.mem_primeFactors.mpr ⟨hp, dvd_refl p, hp.ne_zero⟩
    exact le_corePSubgroup hF_norm hF_p
  · exact le_fittingSubgroup (corePSubgroup_normal G p) (isPGroup_corePSubgroup p).isNilpotent

end CoreFittingFoundations

end Rukolaine.Proofs
