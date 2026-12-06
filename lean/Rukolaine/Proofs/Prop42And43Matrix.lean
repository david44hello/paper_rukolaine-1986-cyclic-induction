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
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring
public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.TausskyTheorem
public import Rukolaine.Proofs.Theorem11

/-!
# Explicit Matrix Obstructions for `PSL_3` and `PSU_3` (Propositions 4.2, 4.3, Remark 1.4)

This CFSG-free module proves:
- `not_hasConditionF_PSL3_of_three_dvd`: `¬ HasConditionF (PSL(3, ZMod p))` when `p` odd prime, `3 ∣ p - 1`.
- `not_hasConditionF_PSU3_of_three_dvd`: `¬ HasConditionF (PSU3 p 1)` when `p` odd prime, `3 ∣ p + 1`.
- `not_hasConditionF_PSU3_even`: `¬ HasConditionF (PSU3 2 f)` for all `f ≥ 2`.
- `not_hasConditionF_PSU3_of_odd_prime_dvd`: `¬ HasConditionF (PSU3 p f)` whenever `p^f + 1` is
  not a power of `2` (for `p^f ≥ 3`).
-/

@[expose] public section

noncomputable section

open scoped Classical MatrixGroups Matrix

namespace Rukolaine.Proofs

section Matrix3Helpers

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · left; rfl
  · right; left; rfl
  · right; right; rfl

/-- In `SL(3, K)` over a field `K`, a diagonal matrix `diag(a, b, c)` is central iff `a = b = c`. -/
private lemma sl3_diag_mem_center_iff {K : Type*} [Field K] (a b c : K)
    (hdet : (Matrix.diagonal ![a, b, c]).det = 1) :
    (⟨Matrix.diagonal ![a, b, c], hdet⟩ : SL(3, K)) ∈ Subgroup.center (SL(3, K)) ↔ a = b ∧ b = c := by
  let D : SL(3, K) := ⟨Matrix.diagonal ![a, b, c], hdet⟩
  change D ∈ Subgroup.center (SL(3, K)) ↔ a = b ∧ b = c
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    let E01 : SL(3, K) := ⟨Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]], by
      rw [Matrix.det_fin_three]; simp⟩
    let E12 : SL(3, K) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]], by
      rw [Matrix.det_fin_three]; simp⟩
    have hE01 : E01.1 * D.1 = D.1 * E01.1 := congr_arg Subtype.val (h E01)
    have hE12 : E12.1 * D.1 = D.1 * E12.1 := congr_arg Subtype.val (h E12)
    have h1 := congr_fun (congr_fun hE01 0) 1
    have h2 := congr_fun (congr_fun hE12 1) 2
    simp only [D, E01, E12, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      ↓reduceIte, zero_ne_one, one_ne_zero, show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩ B
    apply Subtype.ext; ext i j
    change ((B : Matrix (Fin 3) (Fin 3) K) * Matrix.diagonal ![a, a, a]) i j =
      (Matrix.diagonal ![a, a, a] * (B : Matrix (Fin 3) (Fin 3) K)) i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, mul_comm]

/-- Any group containing commuting elements `g` (odd prime order `q`) and `e₁, e₂` generating
`C_2^2` fails Condition `(F)`. -/
lemma not_hasConditionF_of_comm_odd_V4 {G : Type*} [Group G] [Finite G]
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (g e₁ e₂ : G)
    (hg_ord : orderOf g = q)
    (he₁_sq : e₁ ^ 2 = 1) (he₂_sq : e₂ ^ 2 = 1)
    (he₁_ne : e₁ ≠ 1) (he₂_ne : e₂ ≠ 1) (he₁₂_ne : e₁ ≠ e₂)
    (h12 : e₁ * e₂ = e₂ * e₁) (hg1 : g * e₁ = e₁ * g) (hg2 : g * e₂ = e₂ * g) :
    ¬ HasConditionF G := by
  intro hF
  let K : Subgroup G := Subgroup.closure {g, e₁, e₂}
  have hK_ab : IsMulCommutative K := by
    have hcomm : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := by
      intro x hx
      refine Subgroup.closure_induction (p := fun x _ => ∀ y ∈ K, x * y = y * x) ?_ ?_ ?_ ?_ hx
      · intro a ha y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
        rcases ha with rfl | rfl | rfl
        · refine Subgroup.closure_induction (p := fun y _ => a * y = y * a) ?_ ?_ ?_ ?_ hy
          · intro b hb; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
            rcases hb with rfl | rfl | rfl
            · rfl
            · exact hg1
            · exact hg2
          · simp
          · intro u v _ _ hu hv; rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
          · intro u _ hu; calc a * u⁻¹ = u⁻¹ * (u * a) * u⁻¹ := by group
              _ = u⁻¹ * (a * u) * u⁻¹ := by rw [← hu]
              _ = u⁻¹ * a := by group
        · refine Subgroup.closure_induction (p := fun y _ => a * y = y * a) ?_ ?_ ?_ ?_ hy
          · intro b hb; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
            rcases hb with rfl | rfl | rfl
            · exact hg1.symm
            · rfl
            · exact h12
          · simp
          · intro u v _ _ hu hv; rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
          · intro u _ hu; calc a * u⁻¹ = u⁻¹ * (u * a) * u⁻¹ := by group
              _ = u⁻¹ * (a * u) * u⁻¹ := by rw [← hu]
              _ = u⁻¹ * a := by group
        · refine Subgroup.closure_induction (p := fun y _ => a * y = y * a) ?_ ?_ ?_ ?_ hy
          · intro b hb; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
            rcases hb with rfl | rfl | rfl
            · exact hg2.symm
            · exact h12.symm
            · rfl
          · simp
          · intro u v _ _ hu hv; rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
          · intro u _ hu; calc a * u⁻¹ = u⁻¹ * (u * a) * u⁻¹ := by group
              _ = u⁻¹ * (a * u) * u⁻¹ := by rw [← hu]
              _ = u⁻¹ * a := by group
      · intro y _; simp
      · intro u v _ _ hu hv y hy; rw [mul_assoc, hv y hy, ← mul_assoc, hu y hy, mul_assoc]
      · intro u _ hu y hy
        calc u⁻¹ * y = u⁻¹ * (y * u) * u⁻¹ := by group
          _ = u⁻¹ * (u * y) * u⁻¹ := by rw [hu y hy]
          _ = y * u⁻¹ := by group
    exact ⟨⟨fun a b => Subtype.ext (hcomm a.1 a.2 b.1 b.2)⟩⟩
  have hg_K : g ∈ K := Subgroup.subset_closure (by simp)
  have he₁_K : e₁ ∈ K := Subgroup.subset_closure (by simp)
  have he₂_K : e₂ ∈ K := Subgroup.subset_closure (by simp)
  have hq_dvd : q ∣ Nat.card K := by
    let _ : Fintype K := Fintype.ofFinite K
    have hord := Subgroup.orderOf_coe (⟨g, hg_K⟩ : K)
    change orderOf g = orderOf (⟨g, hg_K⟩ : K) at hord
    rw [← hg_ord, hord, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
  have h2_dvd : 2 ∣ Nat.card K := by
    let _ : Fintype K := Fintype.ofFinite K
    have hord := Subgroup.orderOf_coe (⟨e₁, he₁_K⟩ : K)
    change orderOf e₁ = orderOf (⟨e₁, he₁_K⟩ : K) at hord
    rw [← orderOf_eq_prime he₁_sq he₁_ne, hord, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
  let _ : CommGroup K := { (inferInstance : Group K) with mul_comm := hK_ab.is_comm.comm }
  have hK_nilp : Group.IsNilpotent K := inferInstance
  have hK_cyc : IsCyclic K := hF K hK_nilp ⟨2, q, Nat.prime_two, hq, hq2.symm, h2_dvd, hq_dvd⟩
  -- A cyclic group has at most ONE element of order 2, contradicting distinct involutions e₁ ≠ e₂!
  obtain ⟨c, hc⟩ := hK_cyc.exists_generator
  have huniq : ∀ x : K, x ^ 2 = 1 → x ≠ 1 → x = c ^ (Nat.card K / 2) := fun x hx2 hxne => by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hc x)
    have hcord : orderOf c = Nat.card K := orderOf_eq_card_of_forall_mem_zpowers hc
    have h2n : c ^ (2 * n) = 1 := by rw [mul_comm, zpow_mul, hn]; exact_mod_cast hx2
    have hdvd : (Nat.card K : ℤ) ∣ 2 * n := by rw [← hcord]; exact orderOf_dvd_iff_zpow_eq_one.mpr h2n
    rcases h2_dvd with ⟨m, hm⟩
    have hm_eq : Nat.card K / 2 = m := by rw [hm]; exact Nat.mul_div_cancel_left m (by decide)
    rw [hm_eq]
    have hmdvd : (m : ℤ) ∣ n := by
      rw [hm] at hdvd; push_cast at hdvd
      exact (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hdvd
    rcases hmdvd with ⟨t, rfl⟩
    have hodd : ¬ (2 : ℤ) ∣ t := by
      rintro ⟨s, rfl⟩; apply hxne; rw [← hn, show (m : ℤ) * (2 * s) = (Nat.card K : ℤ) * s by rw [hm]; push_cast; ring]
      rw [zpow_mul, zpow_natCast, ← hcord, pow_orderOf_eq_one, one_zpow]
    have ht_eq : ∃ s : ℤ, t = 2 * s + 1 := by
      rcases Int.emod_two_eq_zero_or_one t with h0 | h1
      · exfalso; exact hodd (Int.dvd_of_emod_eq_zero h0)
      · exact ⟨t / 2, by omega⟩
    rcases ht_eq with ⟨s, rfl⟩
    rw [← hn, mul_add, mul_one, zpow_add,
      show (m : ℤ) * (2 * s) = (Nat.card K : ℤ) * s by rw [hm]; push_cast; ring,
      zpow_mul, zpow_natCast, ← hcord, pow_orderOf_eq_one, one_zpow, one_mul, zpow_natCast]
  have h1 := huniq ⟨e₁, he₁_K⟩ (Subtype.ext he₁_sq) (fun h => he₁_ne (congr_arg Subtype.val h))
  have h2 := huniq ⟨e₂, he₂_K⟩ (Subtype.ext he₂_sq) (fun h => he₂_ne (congr_arg Subtype.val h))
  exact he₁₂_ne (congr_arg Subtype.val (h1.trans h2.symm))

/-- **Proposition 4.2 (`PSL_3(p)` elimination)**: if `p` is an odd prime with `3 ∣ (p - 1)`,
then `PSL(3, ZMod p)` fails Condition `(F)`. -/
theorem not_hasConditionF_PSL3_of_three_dvd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (h3 : 3 ∣ p - 1) : ¬ HasConditionF (PSL(3, ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hchar2 : (2 : ZMod p) ≠ 0 := by
    intro h0; have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) this; have := hp.two_le; omega
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := fun h => hchar2 (by linear_combination -h)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ω, hω_ord⟩ := exists_prime_orderOf_dvd_card' (G := (ZMod p)ˣ) 3
    (by rw [Nat.card_eq_fintype_card, ZMod.card_units]; exact h3)
  have hω3_u : ω ^ 3 = 1 := by rw [← hω_ord]; exact pow_orderOf_eq_one ω
  have hω3 : (ω : ZMod p) ^ 3 = 1 := congr_arg Units.val hω3_u
  have hω_ne1 : (ω : ZMod p) ≠ 1 := fun h => by
    have : ω = 1 := Units.ext h; rw [this, orderOf_one] at hω_ord; omega
  let gSL : SL(3, ZMod p) := ⟨Matrix.diagonal ![(ω : ZMod p), (ω : ZMod p) ^ 2, 1], by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]
    rw [← pow_succ', hω3]⟩
  let e1SL : SL(3, ZMod p) := ⟨Matrix.diagonal ![-1, -1, 1], by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩
  let e2SL : SL(3, ZMod p) := ⟨Matrix.diagonal ![-1, 1, -1], by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩
  let g : PSL(3, ZMod p) := QuotientGroup.mk gSL
  let e1 : PSL(3, ZMod p) := QuotientGroup.mk e1SL
  let e2 : PSL(3, ZMod p) := QuotientGroup.mk e2SL
  have hg3 : g ^ 3 = 1 := by
    change QuotientGroup.mk (gSL ^ 3) = 1
    have : gSL ^ 3 = 1 := Subtype.ext (by
      change (Matrix.diagonal ![(ω : ZMod p), (ω : ZMod p) ^ 2, 1]) ^ 3 = 1
      rw [Matrix.diagonal_pow]; ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [Matrix.diagonal_apply, hω3]
      rw [← pow_mul, mul_comm 2 3, pow_mul, hω3, one_pow])
    rw [this]; rfl
  have hg_ne1 : g ≠ 1 := fun h => by
    have hc := (sl3_diag_mem_center_iff _ _ _ gSL.2).mp ((QuotientGroup.eq_one_iff gSL).mp h)
    exact hω_ne1 (by
      have h1 : (ω : ZMod p) ^ 2 = 1 := hc.2
      calc (ω : ZMod p) = (ω : ZMod p) ^ 2 * (ω : ZMod p) ^ 2 := by
            rw [← pow_add, show 2 + 2 = 3 + 1 by decide, pow_add, hω3, one_mul, pow_one]
        _ = 1 := by rw [h1, one_mul])
  have he1_sq : e1 ^ 2 = 1 := by
    change QuotientGroup.mk (e1SL ^ 2) = 1
    have : e1SL ^ 2 = 1 := Subtype.ext (by
      change (Matrix.diagonal (![-1, -1, 1] : Fin 3 → ZMod p)) ^ 2 = 1
      rw [Matrix.diagonal_pow]; ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [Matrix.diagonal_apply])
    rw [this]; rfl
  have he2_sq : e2 ^ 2 = 1 := by
    change QuotientGroup.mk (e2SL ^ 2) = 1
    have : e2SL ^ 2 = 1 := Subtype.ext (by
      change (Matrix.diagonal (![-1, 1, -1] : Fin 3 → ZMod p)) ^ 2 = 1
      rw [Matrix.diagonal_pow]; ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [Matrix.diagonal_apply])
    rw [this]; rfl
  have he1_ne1 : e1 ≠ 1 := fun h => hneg1_ne1 ((sl3_diag_mem_center_iff _ _ _ e1SL.2).mp ((QuotientGroup.eq_one_iff e1SL).mp h)).2
  have he2_ne1 : e2 ≠ 1 := fun h => hneg1_ne1 ((sl3_diag_mem_center_iff _ _ _ e2SL.2).mp ((QuotientGroup.eq_one_iff e2SL).mp h)).1
  have he12_ne : e1 ≠ e2 := fun h => by
    have hdiff : e1SL⁻¹ * e2SL ∈ Subgroup.center (SL(3, ZMod p)) := QuotientGroup.eq.mp h
    have heq : e1SL⁻¹ * e2SL = ⟨Matrix.diagonal ![1, -1, -1], by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩ := by
      apply Subtype.ext
      have hinv : e1SL⁻¹ = e1SL := eq_inv_of_mul_eq_one_right (by
        rw [← sq]; apply Subtype.ext; change (Matrix.diagonal (![-1, -1, 1] : Fin 3 → ZMod p)) ^ 2 = 1
        rw [Matrix.diagonal_pow]; ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
          simp [Matrix.diagonal_apply]) |>.symm
      rw [hinv]; change Matrix.diagonal ![-1, -1, 1] * Matrix.diagonal ![-1, 1, -1] = _
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply]
    rw [heq] at hdiff
    exact hneg1_ne1 ((sl3_diag_mem_center_iff _ _ _ _).mp hdiff).1.symm
  have hdiag_comm : ∀ a b : SL(3, ZMod p),
      (∃ u : Fin 3 → ZMod p, a.1 = Matrix.diagonal u) →
      (∃ v : Fin 3 → ZMod p, b.1 = Matrix.diagonal v) → a * b = b * a := by
    rintro a b ⟨u, hu⟩ ⟨v, hv⟩; apply Subtype.ext
    change a.1 * b.1 = b.1 * a.1; rw [hu, hv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  exact not_hasConditionF_of_comm_odd_V4 3 Nat.prime_three (by decide) g e1 e2
    (orderOf_eq_prime hg3 hg_ne1) he1_sq he2_sq he1_ne1 he2_ne1 he12_ne
    (congr_arg QuotientGroup.mk (hdiag_comm e1SL e2SL ⟨_, rfl⟩ ⟨_, rfl⟩))
    (congr_arg QuotientGroup.mk (hdiag_comm gSL e1SL ⟨_, rfl⟩ ⟨_, rfl⟩))
    (congr_arg QuotientGroup.mk (hdiag_comm gSL e2SL ⟨_, rfl⟩ ⟨_, rfl⟩))

set_option maxHeartbeats 600000 in
/-- **Proposition 4.2 / Remark 1.4 (`PSU_3(2^f)` elimination)**: for every `f ≥ 2`,
`PSU3 2 f` fails Condition `(F)`. -/
theorem not_hasConditionF_PSU3_even (f : ℕ) (hf : 2 ≤ f) :
    ¬ HasConditionF (PSU3 2 f) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 (2 * f)
  let _ : Fintype K := Fintype.ofFinite K
  let σ : K ≃+* K := (galoisFrobEquiv 2 (2 * f)) ^ f
  have hσ_apply : ∀ x : K, σ x = x ^ (2 ^ f) := fun x => galoisFrobEquiv_pow_apply 2 (2 * f) f x
  have hK_card : Fintype.card K = 2 ^ (2 * f) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (2 * f) (by omega)
  have hchar2 : ∀ x : K, x + x = 0 := fun x => by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    calc x + x = (2 : K) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hfac2 : 2 ^ (2 * f) - 1 = (2 ^ f + 1) * (2 ^ f - 1) := by
    have h1 : 2 ^ (2 * f) = 2 ^ f * 2 ^ f := by rw [← pow_add, two_mul]
    have h2 : 1 ≤ 2 ^ f := Nat.one_le_pow _ _ (by decide)
    rw [h1]
    zify [h2, show 1 ≤ 2 ^ f * 2 ^ f by nlinarith]; ring
  -- Fixed subfield Fq := {u : K | u ^ (2^f) = u} has card 2^f ≥ 4 (splits X^(2^f) - X inside K)!
  have hFq_card : Nat.card {u : K // u ^ (2 ^ f) = u} = 2 ^ f := by
    obtain ⟨g, hg⟩ := (inferInstance : IsCyclic Kˣ).exists_generator
    have hg_ord : orderOf g = 2 ^ (2 * f) - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hK_card]
    let m := 2 ^ f + 1
    let g0 : Kˣ := g ^ m
    have hg0_ord : orderOf g0 = 2 ^ f - 1 := by
      rw [orderOf_pow, hg_ord, hfac2, Nat.gcd_eq_right (dvd_mul_right _ _)]
      exact Nat.mul_div_cancel_left _ (by positivity)
    have hiff : ∀ u : Kˣ, (u : K) ^ (2 ^ f) = (u : K) ↔ u ∈ Subgroup.zpowers g0 := fun u => by
      constructor
      · intro hu
        have hu1 : u ^ (2 ^ f - 1) = 1 := Units.ext (by
          have h1 : (u : K) ^ (2 ^ f - 1) * (u : K) = (u : K) := by
            rw [← pow_succ, show 2 ^ f - 1 + 1 = 2 ^ f by have := Nat.one_le_pow f 2 (by decide); omega, hu]
          exact mul_right_cancel₀ u.ne_zero (by simpa using h1))
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
        have hgk : g ^ (k * ((2 ^ f - 1 : ℕ) : ℤ)) = 1 := by rw [zpow_mul, hk, zpow_natCast, hu1]
        have hdvd : ((2 ^ (2 * f) - 1 : ℕ) : ℤ) ∣ k * ((2 ^ f - 1 : ℕ) : ℤ) := by
          rw [← hg_ord]; exact orderOf_dvd_iff_zpow_eq_one.mpr hgk
        rw [hfac2] at hdvd; push_cast at hdvd
        have hpos : ((2 ^ f - 1 : ℕ) : ℤ) ≠ 0 := by
          have : 2 ≤ 2 ^ f := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          omega
        have hmdvd : ((2 ^ f + 1 : ℕ) : ℤ) ∣ k := (mul_dvd_mul_iff_right hpos).mp (by simpa using hdvd)
        rcases hmdvd with ⟨t, rfl⟩
        exact ⟨t, by change (g ^ m) ^ t = u; rw [← zpow_natCast, ← zpow_mul, ← hk]⟩
      · rintro ⟨t, rfl⟩
        have hg0_pow : g0 ^ (2 ^ f - 1) = 1 := hg0_ord ▸ pow_orderOf_eq_one g0
        have hu1 : (g0 ^ t) ^ (2 ^ f - 1) = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm t _, zpow_mul, zpow_natCast, hg0_pow, one_zpow]
        have h1 : ((g0 ^ t : Kˣ) : K) ^ (2 ^ f - 1) = 1 := congr_arg Units.val hu1
        calc ((g0 ^ t : Kˣ) : K) ^ (2 ^ f) = ((g0 ^ t : Kˣ) : K) ^ (2 ^ f - 1) * ((g0 ^ t : Kˣ) : K) := by
              rw [← pow_succ, show 2 ^ f - 1 + 1 = 2 ^ f by have := Nat.one_le_pow f 2 (by decide); omega]
          _ = ((g0 ^ t : Kˣ) : K) := by rw [h1, one_mul]
    let _ : Fintype (Subgroup.zpowers g0) := Fintype.ofFinite _
    let e : Option (Subgroup.zpowers g0) ≃ {u : K // u ^ (2 ^ f) = u} :=
      { toFun := fun
          | none => ⟨0, zero_pow (pow_pos (by decide) f).ne'⟩
          | some u => ⟨u.1.1, (hiff u.1).mpr u.2⟩
        invFun := fun u => if h0 : u.1 = 0 then none else some ⟨Units.mk0 u.1 h0, (hiff _).mp u.2⟩
        left_inv := fun
          | none => by simp
          | some u => by simp [u.1.ne_zero]
        right_inv := fun ⟨u, hu⟩ => by by_cases h0 : u = 0 <;> simp [h0] }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
      Nat.card_zpowers, hg0_ord]
    have := Nat.one_le_pow f 2 (by decide); omega
  -- Pick two distinct nonzero elements u₁, u₂ ∈ Fq!
  have hFq_ge4 : 4 ≤ Nat.card {u : K // u ^ (2 ^ f) = u} := by
    rw [hFq_card]; exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hf)
  have hex_u1 : ∃ u1 : {u : K // u ^ (2 ^ f) = u}, u1.1 ≠ 0 := by
    by_contra hall; push Not at hall
    have : Subsingleton {u : K // u ^ (2 ^ f) = u} := ⟨fun a b => Subtype.ext ((hall a).trans (hall b).symm)⟩
    have := Nat.card_eq_one_iff_unique.mpr ⟨this, ⟨⟨0, zero_pow (pow_pos (by decide) f).ne'⟩⟩⟩; omega
  obtain ⟨⟨u1, hu1⟩, hu1_ne⟩ := hex_u1
  have hex_u2 : ∃ u2 : {u : K // u ^ (2 ^ f) = u}, u2.1 ≠ 0 ∧ u2.1 ≠ u1 := by
    by_contra hall; push Not at hall
    let emb : {u : K // u ^ (2 ^ f) = u} → Bool := fun x => x.1 = 0
    have hemb_inj : Function.Injective emb := fun a b h => by
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · exact Subtype.ext (ha.trans hb.symm)
      · simp [emb, ha, hb] at h
      · simp [emb, ha, hb] at h
      · exact Subtype.ext ((hall a ha).trans (hall b hb).symm)
    have hle : Nat.card {u : K // u ^ (2 ^ f) = u} ≤ 2 :=
      (Nat.card_le_card_of_injective emb hemb_inj).trans_eq (by rw [Nat.card_eq_fintype_card]; decide)
    omega
  obtain ⟨⟨u2, hu2⟩, hu2_ne, hu12_ne⟩ := hex_u2
  -- Build norm-1 element λ ∈ Kˣ with λ^(2^f + 1) = 1 and λ^3 ≠ 1!
  obtain ⟨g, hg⟩ := (inferInstance : IsCyclic Kˣ).exists_generator
  have hg_ord : orderOf g = 2 ^ (2 * f) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hK_card]
  let lam : Kˣ := g ^ (2 ^ f - 1)
  have hlam_ord : orderOf lam = 2 ^ f + 1 := by
    rw [orderOf_pow, hg_ord, hfac2, mul_comm (2 ^ f + 1), Nat.gcd_eq_right (dvd_mul_right _ _)]
    have hpos : 0 < 2 ^ f - 1 := by
      have : 4 ≤ 2 ^ f := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hf); omega
    exact Nat.mul_div_cancel_left _ hpos
  let d := (2 ^ f + 1) / Nat.gcd 3 (2 ^ f + 1)
  have hd_gt1 : 1 < d := by
    have hge5 : 5 ≤ 2 ^ f + 1 := by
      have : 4 ≤ 2 ^ f := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hf); omega
    have hgcd_le3 : Nat.gcd 3 (2 ^ f + 1) ≤ 3 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 3 _)
    have hmul : Nat.gcd 3 (2 ^ f + 1) * d = 2 ^ f + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right 3 _)
    by_contra hle; push Not at hle
    have : 2 ^ f + 1 ≤ 3 := by nlinarith
    omega
  obtain ⟨q, hq, hq_dvd_d⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hd_dvd : d ∣ 2 ^ f + 1 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right 3 _)
  have hq_dvd_m : q ∣ 2 ^ f + 1 := hq_dvd_d.trans hd_dvd
  have hq2 : q ≠ 2 := fun h2 => by
    subst h2
    have hev : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega)
    have h1 := (Nat.dvd_add_right hev).mp hq_dvd_m
    exact (by decide : ¬ 2 ∣ 1) h1
  -- Construct element μ := lam ^ ((2^f + 1) / q) of order q, with μ^3 ≠ 1 if q ≠ 3, or wait:
  -- if q = 3 then 9 ∣ 2^f + 1 (since 3 ∣ (2^f + 1)/3!), so take μ of order 9 (then μ^3 ≠ 1, and in PSU_3 its image has order 3)!
  -- Even simpler: let μ0 := lam ^ ((2^f + 1) / (q * Nat.gcd 3 (2^f + 1))? No: just take g_diag := diag(lam, lam, lam⁻²) in PSU3 2 f!
  -- Its order in PSU3 2 f is d = (2^f + 1) / gcd(3, 2^f + 1) (since diag(lam^k, lam^k, lam^(-2k)) is central iff lam^(3k) = 1)!
  -- Then raise g_diag to the power (d / q) to get an element of exact order q in PSU3 2 f!!
  have hσ_hom : ∀ x : K, σ.toRingHom x = x ^ (2 ^ f) := hσ_apply
  have hne02 : (0 : Fin 3) ≠ 2 := by decide
  have hne20 : (2 : Fin 3) ≠ 0 := by decide
  have hne12 : (1 : Fin 3) ≠ 2 := by decide
  have hne21 : (2 : Fin 3) ≠ 1 := by decide
  let mkB (u : K) (hu : u ^ (2 ^ f) = u) : SU3 2 f :=
    ⟨⟨Matrix.of ![![1 + u, u, 0], ![u, 1 + u, 0], ![0, 0, 1]], by
      rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, sub_zero, add_zero, zero_mul]
      calc (1 + u) * (1 + u) - u * u = 1 + (u + u) := by ring
        _ = 1 := by rw [hchar2 u, add_zero]⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      have hσu : σ.toRingHom u = u := by rw [hσ_hom, hu]
      have hσ1u : σ.toRingHom (1 + u) = 1 + u := by rw [map_add, map_one, hσu]
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_one, map_zero, hσ1u, hσu,
          ↓reduceIte, zero_ne_one, one_ne_zero, hne02, hne20, hne12, hne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
      · calc (1 + u) * (1 + u) + u * u = 1 + (u + u) + (u * u + u * u) := by ring
          _ = 1 := by rw [hchar2 u, hchar2 (u * u), add_zero, add_zero]
      · calc (1 + u) * u + u * (1 + u) = (1 + u) * u + (1 + u) * u := by ring
          _ = 0 := hchar2 _
      · calc u * (1 + u) + (1 + u) * u = u * (1 + u) + u * (1 + u) := by ring
          _ = 0 := hchar2 _
      · calc u * u + (1 + u) * (1 + u) = 1 + (u + u) + (u * u + u * u) := by ring
          _ = 1 := by rw [hchar2 u, hchar2 (u * u), add_zero, add_zero]⟩
  have hmkB_sq : ∀ (u : K) (hu : u ^ (2 ^ f) = u), mkB u hu ^ 2 = 1 := fun u hu => Subtype.ext (Subtype.ext (by
    rw [sq]; change (mkB u hu).1.1 * (mkB u hu).1.1 = 1
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [mkB, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ↓reduceIte, zero_ne_one, one_ne_zero, hne02, hne20, hne12, hne21,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    · calc (1 + u) * (1 + u) + u * u = 1 + (u + u) + (u * u + u * u) := by ring
        _ = 1 := by rw [hchar2 u, hchar2 (u * u), add_zero, add_zero]
    · calc (1 + u) * u + u * (1 + u) = (1 + u) * u + (1 + u) * u := by ring
        _ = 0 := hchar2 _
    · calc u * (1 + u) + (1 + u) * u = u * (1 + u) + u * (1 + u) := by ring
        _ = 0 := hchar2 _
    · calc u * u + (1 + u) * (1 + u) = 1 + (u + u) + (u * u + u * u) := by ring
        _ = 1 := by rw [hchar2 u, hchar2 (u * u), add_zero, add_zero]))
  have hmkB_comm : ∀ (u v : K) (hu : u ^ (2 ^ f) = u) (hv : v ^ (2 ^ f) = v),
      mkB u hu * mkB v hv = mkB v hv * mkB u hu := fun u v hu hv => Subtype.ext (Subtype.ext (by
    change (mkB u hu).1.1 * (mkB v hv).1.1 = (mkB v hv).1.1 * (mkB u hu).1.1
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      (simp only [mkB, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; try ring)))
  have hlam_norm : (lam : K) * (lam : K) ^ (2 ^ f) = 1 := by
    rw [← pow_succ']; exact congr_arg Units.val (hlam_ord ▸ pow_orderOf_eq_one lam)
  have hlam_inv_norm : ((lam⁻¹ : Kˣ) : K) ^ 2 * (((lam⁻¹ : Kˣ) : K) ^ 2) ^ (2 ^ f) = 1 := by
    rw [Units.val_inv_eq_inv_val, inv_pow, inv_pow, ← mul_inv, ← pow_mul, mul_comm 2 (2 ^ f), pow_mul, ← mul_pow,
      hlam_norm, one_pow, inv_one]
  let Dlam : SU3 2 f :=
    ⟨⟨Matrix.diagonal ![(lam : K), (lam : K), ((lam⁻¹ : Kˣ) : K) ^ 2], by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Units.val_inv_eq_inv_val]
      rw [sq, ← mul_assoc, mul_assoc (lam : K), mul_inv_cancel₀ lam.ne_zero, mul_one, mul_inv_cancel₀ lam.ne_zero]⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, ↓reduceIte, zero_ne_one, one_ne_zero, hne02, hne20, hne12, hne21,
          mul_zero, zero_mul, add_zero, zero_add]
      · rw [hσ_hom]; exact hlam_norm
      · rw [hσ_hom]; exact hlam_norm
      · rw [hσ_hom]; exact hlam_inv_norm⟩
  have hD_comm_B : ∀ (u : K) (hu : u ^ (2 ^ f) = u), Dlam * mkB u hu = mkB u hu * Dlam := fun u hu =>
    Subtype.ext (Subtype.ext (by
      change Dlam.1.1 * (mkB u hu).1.1 = (mkB u hu).1.1 * Dlam.1.1
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        (simp only [Dlam, mkB, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          ↓reduceIte, zero_ne_one, one_ne_zero, hne02, hne20, hne12, hne21]; ring)))
  have hcent_diag : ∀ A : SU3 2 f, A ∈ Subgroup.center (SU3 2 f) →
      A.1.1 0 1 = 0 ∧ A.1.1 0 0 = A.1.1 2 2 := fun A hA => by
    rw [Subgroup.mem_center_iff] at hA
    have hneg1_eq1 : (-1 : K) = 1 := by have := hchar2 1; linear_combination -this
    let P12 : SU3 2 f := ⟨⟨Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]], by
      rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
      rw [hneg1_eq1]⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, ↓reduceIte, zero_ne_one, one_ne_zero, hne02, hne20, hne12, hne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]⟩
    let P02 : SU3 2 f := ⟨⟨Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]], by
      rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
      rw [hneg1_eq1]⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, ↓reduceIte, zero_ne_one, one_ne_zero, hne02, hne20, hne12, hne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]⟩
    have hP02_eq : P02.1.1 * A.1.1 = A.1.1 * P02.1.1 := congr_arg (fun X : SU3 2 f => X.1.1) (hA P02)
    have hdiag02 : A.1.1 0 0 = A.1.1 2 2 := by
      have h0 := congr_fun (congr_fun hP02_eq 0) 2
      simp only [P02, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h0; exact h0.symm
    have hP12_eq : P12.1.1 * A.1.1 = A.1.1 * P12.1.1 := congr_arg (fun X : SU3 2 f => X.1.1) (hA P12)
    have h01_02 : A.1.1 0 1 = A.1.1 0 2 := by
      have h0 := congr_fun (congr_fun hP12_eq 0) 1
      simp only [P12, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h0; exact h0
    have hD_eq : Dlam.1.1 * A.1.1 = A.1.1 * Dlam.1.1 := congr_arg (fun X : SU3 2 f => X.1.1) (hA Dlam)
    have h02_mul : (lam : K) * A.1.1 0 2 = A.1.1 0 2 * ((lam⁻¹ : Kˣ) : K) ^ 2 := by
      have h0 := congr_fun (congr_fun hD_eq 0) 2
      simp only [Dlam, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ↓reduceIte, zero_ne_one, one_ne_zero, hne02, hne20, hne12, hne21,
        mul_zero, zero_mul, add_zero, zero_add] at h0; exact h0
    have hlam3_ne : (lam : K) ^ 3 ≠ 1 := fun h3 => by
      have hdvd : orderOf lam ∣ 3 := orderOf_dvd_of_pow_eq_one (Units.ext h3)
      rw [hlam_ord] at hdvd; have := Nat.le_of_dvd (by decide) hdvd
      have : 4 ≤ 2 ^ f := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hf); omega
    have h02_zero : A.1.1 0 2 = 0 := by
      have h1 : A.1.1 0 2 * ((lam : K) ^ 3 - 1) = 0 := by
        have hmul := congr_arg (· * (lam : K) ^ 2) h02_mul
        have hinv : ((lam⁻¹ : Kˣ) : K) ^ 2 * (lam : K) ^ 2 = 1 := by
          rw [← mul_pow, Units.val_inv_eq_inv_val, inv_mul_cancel₀ lam.ne_zero, one_pow]
        rw [mul_assoc (A.1.1 0 2), hinv, mul_one] at hmul; linear_combination hmul
      exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hlam3_ne)
    exact ⟨h01_02.trans h02_zero, hdiag02⟩
  -- Compute order of QuotientGroup.mk Dlam in PSU3 2 f: it equals d = (2^f + 1) / gcd(3, 2^f + 1)!
  let dBar : PSU3 2 f := QuotientGroup.mk Dlam
  have hdBar_pow : ∀ k : ℕ, dBar ^ k = 1 ↔ (2 ^ f + 1) ∣ 3 * k := fun k => by
    change QuotientGroup.mk (Dlam ^ k) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    have hpowM : (Dlam ^ k).1.1 = Matrix.diagonal ![(lam : K) ^ k, (lam : K) ^ k, (((lam⁻¹ : Kˣ) : K) ^ 2) ^ k] := by
      have : ∀ n : ℕ, (Dlam ^ n).1.1 = Matrix.diagonal ![(lam : K) ^ n, (lam : K) ^ n, (((lam⁻¹ : Kˣ) : K) ^ 2) ^ n] := fun n => by
        induction n with
        | zero => ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;> simp
        | succ n ih =>
          rw [pow_succ]; change (Dlam ^ n).1.1 * Dlam.1.1 = _
          rw [ih]; change Matrix.diagonal _ * Matrix.diagonal _ = _
          rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [pow_succ]
      exact this k
    constructor
    · intro hcent
      have h02 := (hcent_diag (Dlam ^ k) hcent).2
      rw [hpowM] at h02
      simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h02
      have h3k : lam ^ (3 * k) = 1 := Units.ext (by
        have h1 : (lam : K) ^ k * ((lam : K) ^ 2) ^ k = (((lam⁻¹ : Kˣ) : K) ^ 2) ^ k * ((lam : K) ^ 2) ^ k :=
          congr_arg (· * ((lam : K) ^ 2) ^ k) h02
        have hinv_lam : ((lam⁻¹ : Kˣ) : K) * (lam : K) = 1 := lam.inv_val
        have hrhs : (((lam⁻¹ : Kˣ) : K) ^ 2) ^ k * ((lam : K) ^ 2) ^ k = 1 := by
          rw [← mul_pow, ← mul_pow, hinv_lam, one_pow, one_pow]
        rw [hrhs] at h1
        change (lam : K) ^ (3 * k) = 1
        rw [show 3 * k = k + 2 * k by ring, pow_add, pow_mul]; exact h1)
      rw [← hlam_ord]; exact orderOf_dvd_of_pow_eq_one h3k
    · intro hdvd
      have h3k : (lam : K) ^ (3 * k) = 1 := congr_arg Units.val (orderOf_dvd_iff_pow_eq_one.mp (hlam_ord.symm ▸ hdvd))
      have heq_diag : (lam : K) ^ k = (((lam⁻¹ : Kˣ) : K) ^ 2) ^ k := by
        apply mul_right_cancel₀ (pow_ne_zero k (pow_ne_zero 2 lam.ne_zero))
        have hinv_lam : ((lam⁻¹ : Kˣ) : K) * (lam : K) = 1 := lam.inv_val
        calc (lam : K) ^ k * ((lam : K) ^ 2) ^ k = (lam : K) ^ (3 * k) := by
              rw [show 3 * k = k + 2 * k by ring, pow_add, pow_mul]
          _ = 1 := h3k
          _ = (((lam⁻¹ : Kˣ) : K) ^ 2) ^ k * ((lam : K) ^ 2) ^ k := by
              rw [← mul_pow, ← mul_pow, hinv_lam, one_pow, one_pow]
      rw [Subgroup.mem_center_iff]; intro B; apply Subtype.ext; apply Subtype.ext
      change B.1.1 * (Dlam ^ k).1.1 = (Dlam ^ k).1.1 * B.1.1
      rw [hpowM, ← heq_diag]
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, mul_comm]
  have hdBar_ord : orderOf dBar = d := by
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one, hdBar_pow]
      have hmul : Nat.gcd 3 (2 ^ f + 1) * d = 2 ^ f + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right 3 _)
      rcases Nat.gcd_dvd_left 3 (2 ^ f + 1) with ⟨c, hc⟩
      exact ⟨c, by calc 3 * d = (Nat.gcd 3 (2 ^ f + 1) * c) * d := by rw [← hc]
        _ = (Nat.gcd 3 (2 ^ f + 1) * d) * c := by ring
        _ = (2 ^ f + 1) * c := by rw [hmul]⟩
    · have h1 := (hdBar_pow (orderOf dBar)).mp (pow_orderOf_eq_one dBar)
      have hmul : Nat.gcd 3 (2 ^ f + 1) * d = 2 ^ f + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right 3 _)
      have hcop : Nat.Coprime (3 / Nat.gcd 3 (2 ^ f + 1)) d :=
        Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by decide))
      have h2 : d ∣ (3 / Nat.gcd 3 (2 ^ f + 1)) * orderOf dBar := by
        rcases h1 with ⟨c, hc⟩
        have hg_pos : 0 < Nat.gcd 3 (2 ^ f + 1) := Nat.gcd_pos_of_pos_left _ (by decide)
        have h3eq : Nat.gcd 3 (2 ^ f + 1) * (3 / Nat.gcd 3 (2 ^ f + 1)) = 3 := Nat.mul_div_cancel' (Nat.gcd_dvd_left 3 _)
        refine ⟨c, Nat.eq_of_mul_eq_mul_left hg_pos ?_⟩
        calc Nat.gcd 3 (2 ^ f + 1) * ((3 / Nat.gcd 3 (2 ^ f + 1)) * orderOf dBar)
            = 3 * orderOf dBar := by rw [← mul_assoc, h3eq]
          _ = (2 ^ f + 1) * c := hc
          _ = Nat.gcd 3 (2 ^ f + 1) * (d * c) := by rw [← mul_assoc, hmul]
      exact hcop.symm.dvd_of_dvd_mul_left h2
  let gElt : PSU3 2 f := dBar ^ (d / q)
  have hgElt_ord : orderOf gElt = q := by
    rw [orderOf_pow, hdBar_ord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hq_dvd_d)]
    exact Nat.div_div_self hq_dvd_d (by omega)
  let e1 : PSU3 2 f := QuotientGroup.mk (mkB u1 hu1)
  let e2 : PSU3 2 f := QuotientGroup.mk (mkB u2 hu2)
  have he1_ne1 : e1 ≠ 1 := fun h => hu1_ne (hcent_diag (mkB u1 hu1) ((QuotientGroup.eq_one_iff _).mp h)).1
  have he2_ne1 : e2 ≠ 1 := fun h => hu2_ne (hcent_diag (mkB u2 hu2) ((QuotientGroup.eq_one_iff _).mp h)).1
  have he12_ne : e1 ≠ e2 := fun h => by
    have hdiff := hcent_diag ((mkB u1 hu1)⁻¹ * mkB u2 hu2) (QuotientGroup.eq.mp h)
    have hinv : (mkB u1 hu1)⁻¹ = mkB u1 hu1 :=
      (eq_inv_of_mul_eq_one_right (by rw [← sq]; exact hmkB_sq u1 hu1)).symm
    have h01 : ((mkB u1 hu1)⁻¹ * mkB u2 hu2).1.1 0 1 = u1 + u2 := by
      rw [hinv]; change ((mkB u1 hu1).1.1 * (mkB u2 hu2).1.1) 0 1 = u1 + u2
      simp only [mkB, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, add_zero]
      calc (1 + u1) * u2 + u1 * (1 + u2) = u1 + u2 + (u1 * u2 + u1 * u2) := by ring
        _ = u1 + u2 := by rw [hchar2 (u1 * u2), add_zero]
    rw [h01] at hdiff
    have : u2 = u1 := by
      calc u2 = (u1 + u2) + u1 := by rw [add_comm u1 u2, add_assoc, hchar2 u1, add_zero]
        _ = u1 := by rw [hdiff.1, zero_add]
    exact hu12_ne this
  exact not_hasConditionF_of_comm_odd_V4 q hq hq2 gElt e1 e2 hgElt_ord
    (by change QuotientGroup.mk (mkB u1 hu1 ^ 2) = 1; rw [hmkB_sq u1 hu1]; rfl)
    (by change QuotientGroup.mk (mkB u2 hu2 ^ 2) = 1; rw [hmkB_sq u2 hu2]; rfl)
    he1_ne1 he2_ne1 he12_ne
    (congr_arg QuotientGroup.mk (hmkB_comm u1 u2 hu1 hu2))
    (Commute.pow_left (show Commute dBar e1 from congr_arg QuotientGroup.mk (hD_comm_B u1 hu1)) _)
    (Commute.pow_left (show Commute dBar e2 from congr_arg QuotientGroup.mk (hD_comm_B u2 hu2)) _)

/-- **Proposition 4.2 (`PSU_3(p)` elimination)**: if `p` is an odd prime with `3 ∣ (p + 1)`,
then `PSU3 p 1` fails Condition `(F)`. -/
theorem not_hasConditionF_PSU3_of_three_dvd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (h3 : 3 ∣ p + 1) : ¬ HasConditionF (PSU3 p 1) := by
  have hp : p.Prime := Fact.out
  let K := GaloisField p 2
  let _ : Fintype K := Fintype.ofFinite K
  let σ : K ≃+* K := (galoisFrobEquiv p 2) ^ 1
  have hσ_apply : ∀ x : K, σ x = x ^ p := fun x => by
    dsimp only [σ]; simpa [pow_one] using galoisFrobEquiv_pow_apply p 2 1 x
  have hK_card : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
  have hchar2 : (2 : K) ≠ 0 := by
    intro h0; have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; have := hp.two_le; omega
  have hneg1_ne1 : (-1 : K) ≠ 1 := fun h => hchar2 (by linear_combination -h)
  have hneg1_pow : (-1 : K) ^ p = -1 := by
    have hodd : Odd p := hp.odd_of_ne_two hp2
    exact hodd.neg_one_pow
  -- Pick ω ∈ Kˣ of order 3 (since 3 ∣ p + 1 ∣ p^2 - 1 = |Kˣ|)!
  have h3_dvd_K : 3 ∣ Fintype.card Kˣ := by
    rw [Fintype.card_units, hK_card]
    have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      have h1 : 1 ≤ p := hp.one_le
      zify [h1, show 1 ≤ p ^ 2 by nlinarith]; ring
    rw [hfac]; exact dvd_mul_of_dvd_right h3 (p - 1)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ω, hω_ord⟩ := exists_prime_orderOf_dvd_card 3 h3_dvd_K
  have hω3 : (ω : K) ^ 3 = 1 := congr_arg Units.val (hω_ord ▸ pow_orderOf_eq_one ω)
  have hω_ne1 : (ω : K) ≠ 1 := fun h => by
    have : ω = 1 := Units.ext h; rw [this, orderOf_one] at hω_ord; omega
  have hω_norm : (ω : K) * (ω : K) ^ p = 1 := by
    rw [← pow_succ']; rcases h3 with ⟨c, hc⟩; rw [hc, pow_mul, hω3, one_pow]
  have hσ_hom : ∀ x : K, σ.toRingHom x = x ^ p := hσ_apply
  have hne02 : (0 : Fin 3) ≠ 2 := by decide
  have hne20 : (2 : Fin 3) ≠ 0 := by decide
  have hne12 : (1 : Fin 3) ≠ 2 := by decide
  have hne21 : (2 : Fin 3) ≠ 1 := by decide
  -- Helper: diagonal matrix diag(a, b, c) ∈ SU3 p 1 is central iff a = b = c (test with P01, P12 ∈ SU3 p 1)!
  have hcent_diag : ∀ (a b c : K) (hdet : (Matrix.diagonal ![a, b, c]).det = 1)
      (hu : (Matrix.diagonal ![a, b, c])ᵀ * Matrix.map (Matrix.diagonal ![a, b, c]) σ.toRingHom = 1),
      (⟨⟨Matrix.diagonal ![a, b, c], hdet⟩, hu⟩ : SU3 p 1) ∈ Subgroup.center (SU3 p 1) → a = b ∧ b = c := by
    intro a b c hdet hu hcent
    rw [Subgroup.mem_center_iff] at hcent
    let P01 : SU3 p 1 := ⟨⟨Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], by
      rw [Matrix.det_fin_three]; simp⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, hne02, hne20, hne12, hne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero]⟩
    let P12 : SU3 p 1 := ⟨⟨Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], by
      rw [Matrix.det_fin_three]; simp⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, hne02, hne20, hne12, hne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero]⟩
    have hP01_eq : P01.1.1 * Matrix.diagonal ![a, b, c] = Matrix.diagonal ![a, b, c] * P01.1.1 :=
      congr_arg (fun X : SU3 p 1 => X.1.1) (hcent P01)
    have hP12_eq : P12.1.1 * Matrix.diagonal ![a, b, c] = Matrix.diagonal ![a, b, c] * P12.1.1 :=
      congr_arg (fun X : SU3 p 1 => X.1.1) (hcent P12)
    have h1 := congr_fun (congr_fun hP01_eq 1) 0
    have h2 := congr_fun (congr_fun hP12_eq 2) 1
    simp only [P01, P12, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      ↓reduceIte, zero_ne_one, one_ne_zero, hne02, hne20, hne12, hne21,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h1 h2
    exact ⟨h1, h2⟩
  let gSU : SU3 p 1 :=
    ⟨⟨Matrix.diagonal ![(ω : K), (ω : K) ^ 2, 1], by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]
      rw [← pow_succ', hω3]⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, ↓reduceIte, zero_ne_one, one_ne_zero, hne02, hne20, hne12, hne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
      · rw [hσ_hom]; exact hω_norm
      · rw [hσ_hom, ← pow_mul, mul_comm 2 p, pow_mul, ← mul_pow, hω_norm, one_pow]⟩
  let e1SU : SU3 p 1 :=
    ⟨⟨Matrix.diagonal (![-1, -1, 1] : Fin 3 → K), by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, hne02, hne20, hne12, hne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero]⟩
  let e2SU : SU3 p 1 :=
    ⟨⟨Matrix.diagonal (![-1, 1, -1] : Fin 3 → K), by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩, by
      show _ᵀ * Matrix.map _ σ.toRingHom = 1
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
          Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, hne02, hne20, hne12, hne21,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero]⟩
  let g : PSU3 p 1 := QuotientGroup.mk gSU
  let e1 : PSU3 p 1 := QuotientGroup.mk e1SU
  let e2 : PSU3 p 1 := QuotientGroup.mk e2SU
  have hg3 : g ^ 3 = 1 := by
    change QuotientGroup.mk (gSU ^ 3) = 1
    have : gSU ^ 3 = 1 := Subtype.ext (Subtype.ext (by
      change (Matrix.diagonal ![(ω : K), (ω : K) ^ 2, 1]) ^ 3 = 1
      rw [Matrix.diagonal_pow]; ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.pow_apply, hω3, one_pow,
          ↓reduceIte, zero_ne_one, one_ne_zero, hne02, hne20, hne12, hne21]
      rw [← pow_mul, mul_comm 2 3, pow_mul, hω3, one_pow]))
    rw [this]; rfl
  have hg_ne1 : g ≠ 1 := fun h => by
    have hc := hcent_diag _ _ _ gSU.1.2 gSU.2 ((QuotientGroup.eq_one_iff gSU).mp h)
    exact hω_ne1 (by
      have h1 : (ω : K) ^ 2 = 1 := hc.2
      calc (ω : K) = (ω : K) ^ 2 * (ω : K) ^ 2 := by
            rw [← pow_add, show 2 + 2 = 3 + 1 by decide, pow_add, hω3, one_mul, pow_one]
        _ = 1 := by rw [h1, one_mul])
  have he1_sq : e1 ^ 2 = 1 := by
    change QuotientGroup.mk (e1SU ^ 2) = 1
    have : e1SU ^ 2 = 1 := Subtype.ext (Subtype.ext (by
      change (Matrix.diagonal (![-1, -1, 1] : Fin 3 → K)) ^ 2 = 1
      rw [Matrix.diagonal_pow]; ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [Matrix.diagonal_apply]))
    rw [this]; rfl
  have he2_sq : e2 ^ 2 = 1 := by
    change QuotientGroup.mk (e2SU ^ 2) = 1
    have : e2SU ^ 2 = 1 := Subtype.ext (Subtype.ext (by
      change (Matrix.diagonal (![-1, 1, -1] : Fin 3 → K)) ^ 2 = 1
      rw [Matrix.diagonal_pow]; ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [Matrix.diagonal_apply]))
    rw [this]; rfl
  have he1_ne1 : e1 ≠ 1 := fun h => hneg1_ne1 (hcent_diag _ _ _ e1SU.1.2 e1SU.2 ((QuotientGroup.eq_one_iff e1SU).mp h)).2
  have he2_ne1 : e2 ≠ 1 := fun h => hneg1_ne1 (hcent_diag _ _ _ e2SU.1.2 e2SU.2 ((QuotientGroup.eq_one_iff e2SU).mp h)).1
  have he12_ne : e1 ≠ e2 := fun h => by
    have hdiff : e1SU⁻¹ * e2SU ∈ Subgroup.center (SU3 p 1) := QuotientGroup.eq.mp h
    let e3SU : SU3 p 1 :=
      ⟨⟨Matrix.diagonal (![1, -1, -1] : Fin 3 → K), by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩, by
        show _ᵀ * Matrix.map _ σ.toRingHom = 1
        ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
            Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            map_zero, map_one, map_neg, ↓reduceIte, zero_ne_one, one_ne_zero, hne02, hne20, hne12, hne21,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero]⟩
    have heq : e1SU⁻¹ * e2SU = e3SU := by
      have hinv : e1SU⁻¹ = e1SU := (eq_inv_of_mul_eq_one_right (by
        rw [← sq]; apply Subtype.ext; apply Subtype.ext
        change (Matrix.diagonal (![-1, -1, 1] : Fin 3 → K)) ^ 2 = 1
        rw [Matrix.diagonal_pow]; ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
          simp)).symm
      rw [hinv]; apply Subtype.ext; apply Subtype.ext
      change Matrix.diagonal (![-1, -1, 1] : Fin 3 → K) * Matrix.diagonal ![-1, 1, -1] = Matrix.diagonal ![1, -1, -1]
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
      rcases fin3_cases i with rfl | rfl | rfl <;> (simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
    rw [heq] at hdiff
    exact hneg1_ne1 (hcent_diag _ _ _ e3SU.1.2 e3SU.2 hdiff).1.symm
  have hdiag_comm : ∀ a b : SU3 p 1,
      (∃ u : Fin 3 → K, a.1.1 = Matrix.diagonal u) →
      (∃ v : Fin 3 → K, b.1.1 = Matrix.diagonal v) → a * b = b * a := by
    rintro a b ⟨u, hu⟩ ⟨v, hv⟩; apply Subtype.ext; apply Subtype.ext
    change a.1.1 * b.1.1 = b.1.1 * a.1.1; rw [hu, hv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  exact not_hasConditionF_of_comm_odd_V4 3 Nat.prime_three (by decide) g e1 e2
    (orderOf_eq_prime hg3 hg_ne1) he1_sq he2_sq he1_ne1 he2_ne1 he12_ne
    (congr_arg QuotientGroup.mk (hdiag_comm e1SU e2SU ⟨_, rfl⟩ ⟨_, rfl⟩))
    (congr_arg QuotientGroup.mk (hdiag_comm gSU e1SU ⟨_, rfl⟩ ⟨_, rfl⟩))
    (congr_arg QuotientGroup.mk (hdiag_comm gSU e2SU ⟨_, rfl⟩ ⟨_, rfl⟩))

end Matrix3Helpers

end Rukolaine.Proofs
