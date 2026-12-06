/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Defs.SolvableDefs
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.CoprimeReduction
public import Rukolaine.Proofs.HeisenbergLocal
public import Rukolaine.Proofs.NormalSylow
public import Rukolaine.Proofs.PGroupDichotomy
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.SolvableBaseGroups
public import Rukolaine.Proofs.SolvableProp34
public import Rukolaine.Proofs.SolvableProp35
public import Rukolaine.Proofs.SolvableProp35Helpers

/-!
# Section 3 Completion: Proposition 3.3 and Theorem 1.2 (CFSG-free)

This module completes the classification of all finite solvable Rukolaine groups:
- `prop_3_3_p_ge_5_proved`: for every solvable Rukolaine group `G` and prime `p ≥ 5`
  dividing `|G|`, the Sylow `p`-subgroup of `G / O_{p'}(G)` is normal (proved by joint
  strong induction on `|G|` across all primes, using Propositions 3.1, 3.4, and 3.5).
- `thm_1_2_solvable_proved`: complete proof of Theorem 1.2, both part (a) (Table 2
  Sylow–normalizer criterion) and part (b) (exact five-base recursive semidirect
  construction `SolvableRukolaineGen`).
-/

@[expose] public section

noncomputable section

open scoped Classical MatrixGroups Pointwise

namespace Rukolaine.Proofs

private def abelianizationEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Abelianization A ≃* Abelianization B :=
  { toFun := Abelianization.map e.toMonoidHom
    invFun := Abelianization.map e.symm.toMonoidHom
    left_inv := fun x => by
      induction x using QuotientGroup.induction_on with
      | H a => change Abelianization.of (e.symm (e a)) = Abelianization.of a; rw [e.symm_apply_apply]
    right_inv := fun y => by
      induction y using QuotientGroup.induction_on with
      | H b => change Abelianization.of (e (e.symm b)) = Abelianization.of b; rw [e.apply_symm_apply]
    map_mul' := map_mul _ }

/-! ## Section 1: Elementary Structural Helpers -/

section SolvableMainHelpers

private lemma isCyclic_of_le_main {G : Type*} [Group G] {A B : Subgroup G}
    (hAB : A ≤ B) (hB : IsCyclic B) : IsCyclic A := by
  let f : A →* B :=
    { toFun := fun a => ⟨a.1, hAB a.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  have hf_inj : Function.Injective f := fun a b h => Subtype.ext (congr_arg (Subtype.val : B → G) h)
  let e : A ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
  exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective

private lemma normal_map_mk'_main {G : Type*} [Group G] (N K : Subgroup G) [N.Normal] [K.Normal] :
    (K.map (QuotientGroup.mk' N)).Normal := by
  constructor; intro x hx g
  rcases hx with ⟨k, hk, rfl⟩
  induction g using QuotientGroup.induction_on with
  | H y => exact ⟨y * k * y⁻¹, Subgroup.Normal.conj_mem inferInstance k hk y, rfl⟩

private lemma sylow_normal_of_isNilpotent_main {K : Type*} [Group K] [Finite K]
    (hNilp : Group.IsNilpotent K) {p : ℕ} [Fact p.Prime] (P : Sylow p K) :
    (P : Subgroup K).Normal := by
  have hnc : NormalizerCondition K := Group.normalizerCondition_of_isNilpotent
  rw [← Subgroup.normalizer_eq_top_iff]
  by_contra hne
  obtain ⟨g, hg_nn, hg_n⟩ := IsConcreteLE.exists_of_lt (hnc (Subgroup.normalizer (P : Set K)) (lt_top_iff_ne_top.mpr hne))
  let N := Subgroup.normalizer (P : Set K)
  have hP_le_N : (P : Subgroup K) ≤ N := Subgroup.le_normalizer
  have hgP_le_N : ((g • P : Sylow p K) : Subgroup K) ≤ N := fun x hx => by
    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hx
    rcases hx with ⟨a, ha, rfl⟩
    exact (Subgroup.mem_normalizer_iff.mp hg_nn a).mp (hP_le_N ha)
  have hP_norm_N : ((P : Subgroup K).subgroupOf N).Normal := by
    constructor; intro x hx y
    exact (Subgroup.mem_normalizer_iff.mp y.2 x.1).mp hx
  let embPN : ((P : Subgroup K).subgroupOf N) →* P :=
    { toFun := fun x => ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hPN_p : IsPGroup p ((P : Subgroup K).subgroupOf N) :=
    P.isPGroup'.of_injective embPN (fun a b h => Subtype.ext (Subtype.ext (congr_arg (Subtype.val : P → K) h)))
  have hPN_card : Nat.card ((P : Subgroup K).subgroupOf N) = Nat.card P :=
    Nat.card_congr
      ({ toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, hP_le_N x.2⟩, x.2⟩,
         left_inv := fun _ => rfl, right_inv := fun _ => rfl } : ((P : Subgroup K).subgroupOf N) ≃ P)
  let embgPN : (((g • P : Sylow p K) : Subgroup K).subgroupOf N) →* (g • P : Sylow p K) :=
    { toFun := fun x => ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hgPN_p : IsPGroup p (((g • P : Sylow p K) : Subgroup K).subgroupOf N) :=
    (g • P).isPGroup'.of_injective embgPN
      (fun a b h => Subtype.ext (Subtype.ext (congr_arg (Subtype.val : (g • P : Sylow p K) → K) h)))
  have hgPN_card : Nat.card (((g • P : Sylow p K) : Subgroup K).subgroupOf N) = Nat.card P := by
    refine (Nat.card_congr
      ({ toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, hgP_le_N x.2⟩, x.2⟩,
         left_inv := fun _ => rfl, right_inv := fun _ => rfl } :
        (((g • P : Sylow p K) : Subgroup K).subgroupOf N) ≃ (g • P : Sylow p K))).trans ?_
    exact Nat.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨g⁻¹ * x * g, by
          rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hx
          rcases hx with ⟨a, ha, hax⟩
          exact (show g⁻¹ * x * g = a by rw [← hax]; simp [MulAut.conj_apply, mul_assoc]) ▸ ha⟩
        invFun := fun a => ⟨g * a.1 * g⁻¹, by
          rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨a.1, a.2, rfl⟩⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext (by group)
        right_inv := fun _ => Subtype.ext (by group) }
  obtain ⟨S, hS⟩ := hgPN_p.exists_le_sylow
  have hPN_le_S : (P : Subgroup K).subgroupOf N ≤ (S : Subgroup N) := hPN_p.le_sylow_of_normal S
  have hS_eq_PN : Nat.card S = Nat.card P := by
    have h1 := S.card_eq_multiplicity; change Nat.card S = pPart p (Nat.card N) at h1
    have h2 := P.card_eq_multiplicity; change Nat.card P = pPart p (Nat.card K) at h2
    have hdvd1 : Nat.card P ∣ Nat.card S := by rw [← hPN_card]; exact Subgroup.card_dvd_of_le hPN_le_S
    have hdvd2 : Nat.card S ∣ Nat.card P := by
      rw [h1, h2]; exact Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
        (Subgroup.card_subgroup_dvd_card N) p)
    exact Nat.dvd_antisymm hdvd2 hdvd1
  have hEq1 := Subgroup.eq_of_le_of_card_ge hPN_le_S (by rw [hPN_card, hS_eq_PN])
  have hEq2 := Subgroup.eq_of_le_of_card_ge hS (by rw [hgPN_card, hS_eq_PN])
  have hEq3 : (g • P : Sylow p K) = P := by
    apply Sylow.ext; ext x; constructor
    · intro hx; exact (show (⟨x, hgP_le_N hx⟩ : N) ∈ (P : Subgroup K).subgroupOf N by rw [hEq1, ← hEq2]; exact hx)
    · intro hx; exact (show (⟨x, hP_le_N hx⟩ : N) ∈ ((g • P : Sylow p K) : Subgroup K).subgroupOf N by rw [hEq2, ← hEq1]; exact hx)
  apply hg_n; change g ∈ Subgroup.normalizer ((P : Subgroup K) : Set K)
  rw [Subgroup.mem_normalizer_iff]; intro x
  have h := SetLike.ext_iff.mp (congr_arg (fun Q : Sylow p K => (Q : Subgroup K)) hEq3) (g * x * g⁻¹)
  change g * x * g⁻¹ ∈ ((g • P : Sylow p K) : Subgroup K) ↔ g * x * g⁻¹ ∈ (P : Subgroup K) at h
  rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h
  constructor
  · intro hx; exact h.mp ⟨x, hx, rfl⟩
  · intro hx; rcases h.mpr hx with ⟨a, ha, hax⟩
    have : a = x := by
      change g * a * g⁻¹ = g * x * g⁻¹ at hax
      calc a = g⁻¹ * (g * a * g⁻¹) * g := by group
        _ = g⁻¹ * (g * x * g⁻¹) * g := by rw [hax]
        _ = x := by group
    exact this ▸ ha

private lemma commute_of_nilpotent_prime_main {K : Type*} [Group K] [Finite K]
    (hNilp : Group.IsNilpotent K) {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hqp : q ≠ p)
    (P : Sylow p K) (a : P) (y : K) (hy_ord : orderOf y = q) :
    a.1 * y = y * a.1 := by
  have hP_norm : (P : Subgroup K).Normal := sylow_normal_of_isNilpotent_main hNilp P
  have hyp : IsPGroup q (Subgroup.zpowers y) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy_ord, pow_one])
  obtain ⟨Q, hQ_le⟩ := hyp.exists_le_sylow
  have hQ_norm : (Q : Subgroup K).Normal := sylow_normal_of_isNilpotent_main hNilp Q
  have hPQ_bot : (P : Subgroup K) ⊓ (Q : Subgroup K) = ⊥ := by
    rw [eq_bot_iff]; intro z ⟨hzP, hzQ⟩
    obtain ⟨k1, hk1⟩ := P.isPGroup'.exists_orderOf_eq_pow ⟨z, hzP⟩
    obtain ⟨k2, hk2⟩ := Q.isPGroup'.exists_orderOf_eq_pow ⟨z, hzQ⟩
    have ho1 : orderOf z = p ^ k1 := (orderOf_injective (P : Subgroup K).subtype Subtype.val_injective ⟨z, hzP⟩).trans hk1
    have ho2 : orderOf z = q ^ k2 := (orderOf_injective (Q : Subgroup K).subtype Subtype.val_injective ⟨z, hzQ⟩).trans hk2
    have hcop_pq : Nat.Coprime (p ^ k1) (q ^ k2) :=
      ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr (Ne.symm hqp)).pow k1 k2
    have h1 : orderOf z = 1 := by rw [← ho1, ← ho2] at hcop_pq; exact Nat.gcd_self (orderOf z) ▸ hcop_pq
    exact orderOf_eq_one_iff.mp h1
  have hcomm_mem : a.1 * y * a.1⁻¹ * y⁻¹ ∈ (P : Subgroup K) ⊓ (Q : Subgroup K) := by
    refine ⟨?_, ?_⟩
    · have h1 : y * a.1⁻¹ * y⁻¹ ∈ (P : Subgroup K) := hP_norm.conj_mem a.1⁻¹ (inv_mem a.2) y
      have h2 := (P : Subgroup K).mul_mem a.2 h1
      change a.1 * y * a.1⁻¹ * y⁻¹ ∈ (P : Subgroup K); simpa [mul_assoc] using h2
    · have h1 : a.1 * y * a.1⁻¹ ∈ (Q : Subgroup K) := hQ_norm.conj_mem y (hQ_le (Subgroup.mem_zpowers y)) a.1
      exact (Q : Subgroup K).mul_mem h1 (inv_mem (hQ_le (Subgroup.mem_zpowers y)))
  rw [hPQ_bot, Subgroup.mem_bot] at hcomm_mem
  calc a.1 * y = (a.1 * y * a.1⁻¹ * y⁻¹) * (y * a.1) := by group
    _ = y * a.1 := by rw [hcomm_mem, one_mul]

private lemma isSolvable_of_short_exact {G N Q : Type*} [Group G] [Group N] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) (e : f.ker ≃* N)
    (hN : Group.IsSolvable N) (hQ : Group.IsSolvable Q) : Group.IsSolvable G := by
  have hker : Group.IsSolvable f.ker := Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  exact solvable_of_ker_le_range (f.ker.subtype) f (fun x hx => ⟨⟨x, hx⟩, rfl⟩)

private lemma isSolvable_semidirect {P H : Type*} [Group P] [Group H]
    (φ : H →* MulAut P) (hP : Group.IsSolvable P) (hH : Group.IsSolvable H) :
    Group.IsSolvable (P ⋊[φ] H) := by
  refine solvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom ?_
  intro x hx
  have hxr : x.right = 1 := hx
  exact ⟨x.left, SemidirectProduct.ext rfl hxr.symm⟩

private lemma isSolvable_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h₂ : Group.IsSolvable G₂) : Group.IsSolvable G₁ :=
  Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

private lemma isSolvable_of_card_six {Q : Type*} [Group Q] [Finite Q] (hQ : Nat.card Q = 6) :
    Group.IsSolvable Q := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 Q))
  have hP3_card : Nat.card P3 = 3 := by
    have h1 := P3.card_eq_multiplicity
    change Nat.card P3 = pPart 3 (Nat.card Q) at h1
    rw [h1, hQ]; unfold pPart
    rw [show (6 : ℕ) = 3 * 2 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]; norm_num
  have hP3_idx : (P3 : Subgroup Q).index = 2 := by
    have hm := Subgroup.card_mul_index (P3 : Subgroup Q)
    rw [hP3_card, hQ] at hm; omega
  have hP3_norm : (P3 : Subgroup Q).Normal := Subgroup.normal_of_index_eq_two hP3_idx
  haveI : Group.IsNilpotent P3 := P3.isPGroup'.isNilpotent
  have hP3_solv : Group.IsSolvable P3 := inferInstance
  have hQ2_card : Nat.card (Q ⧸ (P3 : Subgroup Q)) = 2 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (P3 : Subgroup Q)
    rw [hQ, hP3_card] at h1; omega
  have hQ2_cyc : IsCyclic (Q ⧸ (P3 : Subgroup Q)) := isCyclic_of_prime_card hQ2_card
  have hQ2_ab : IsMulCommutative (Q ⧸ (P3 : Subgroup Q)) := inferInstance
  have hQ2_solv : Group.IsSolvable (Q ⧸ (P3 : Subgroup Q)) := by
    let : CommGroup (Q ⧸ (P3 : Subgroup Q)) :=
      { (inferInstance : Group (Q ⧸ (P3 : Subgroup Q))) with mul_comm := hQ2_ab.is_comm.comm }
    exact inferInstance
  exact solvable_of_ker_le_range (P3 : Subgroup Q).subtype (QuotientGroup.mk' (P3 : Subgroup Q))
    (fun x hx => ⟨⟨x, (QuotientGroup.eq_one_iff x).mp hx⟩, rfl⟩)

private lemma isSolvable_S4 : Group.IsSolvable (Equiv.Perm (Fin 4)) := by
  let v1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let v2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let v3 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  let V4 : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {σ : Equiv.Perm (Fin 4) | σ = 1 ∨ σ = v1 ∨ σ = v2 ∨ σ = v3}
      one_mem' := Or.inl rfl
      mul_mem' := by rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
      inv_mem' := by rintro a (rfl | rfl | rfl | rfl) <;> decide }
  have hV4_norm : V4.Normal := by
    constructor; intro x hx g
    rcases hx with rfl | rfl | rfl | rfl
    · left; simp
    · change g * v1 * g⁻¹ = 1 ∨ g * v1 * g⁻¹ = v1 ∨ g * v1 * g⁻¹ = v2 ∨ g * v1 * g⁻¹ = v3
      revert g; decide
    · change g * v2 * g⁻¹ = 1 ∨ g * v2 * g⁻¹ = v1 ∨ g * v2 * g⁻¹ = v2 ∨ g * v2 * g⁻¹ = v3
      revert g; decide
    · change g * v3 * g⁻¹ = 1 ∨ g * v3 * g⁻¹ = v1 ∨ g * v3 * g⁻¹ = v2 ∨ g * v3 * g⁻¹ = v3
      revert g; decide
  have hV4_ab : IsMulCommutative V4 := ⟨⟨fun a b => Subtype.ext (by
    rcases a.2 with ha | ha | ha | ha <;> rcases b.2 with hb | hb | hb | hb <;>
      simp [ha, hb] <;> decide)⟩⟩
  have hV4_solv : Group.IsSolvable V4 := by
    let : CommGroup V4 := { (inferInstance : Group V4) with mul_comm := hV4_ab.is_comm.comm }
    exact inferInstance
  have hV4_card : Nat.card V4 = 4 := by
    let f : Fin 4 → V4 := ![⟨1, Or.inl rfl⟩, ⟨v1, Or.inr (Or.inl rfl)⟩, ⟨v2, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨v3, Or.inr (Or.inr (Or.inr rfl))⟩]
    have hf_inj : Function.Injective f := fun i j hij => by
      have h1 := congr_arg Subtype.val hij
      fin_cases i <;> fin_cases j <;> first | rfl | (revert h1; decide)
    have hf_surj : Function.Surjective f := by
      rintro ⟨x, rfl | rfl | rfl | rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_fin]
  have hQ_card : Nat.card (Equiv.Perm (Fin 4) ⧸ V4) = 6 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup V4
    rw [card_S4, hV4_card] at h1; omega
  have hQ_solv : Group.IsSolvable (Equiv.Perm (Fin 4) ⧸ V4) := isSolvable_of_card_six hQ_card
  exact solvable_of_ker_le_range V4.subtype (QuotientGroup.mk' V4)
    (fun x hx => ⟨⟨x, (QuotientGroup.eq_one_iff x).mp hx⟩, rfl⟩)

private lemma isSolvable_of_Q8_S3_pres {G : Type*} [Group G] [Finite G] (hcard : Nat.card G = 48)
    (i j k x t : G) (hi2_ne : i ^ 2 ≠ 1) (hi4 : i ^ 4 = 1) (hj2 : j ^ 2 = i ^ 2)
    (hij : i * j = k) (hji : j * i = i ^ 2 * k)
    (hx3 : x ^ 3 = 1) (hxi : x * i * x⁻¹ = j) (hxj : x * j * x⁻¹ = k)
    (htx : t * x * t⁻¹ = x⁻¹) (hti : t * i * t⁻¹ = i⁻¹) (ht2 : t ^ 2 = 1 ∨ t ^ 2 = i ^ 2) :
    Group.IsSolvable G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hji_eq : j * i = i ^ 3 * j := by
    calc j * i = i ^ 2 * (i * j) := by rw [hji, hij]
      _ = (i ^ 2 * i) * j := by group
      _ = i ^ 3 * j := by rw [← pow_succ]
  have hi_ord : orderOf i = 4 := by
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf i ∣ 2 ^ 2 from orderOf_dvd_of_pow_eq_one hi4) with ⟨a, ha2, ha⟩
    have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha012 with rfl | rfl | rfl
    · exfalso; exact hi2_ne (by rw [orderOf_eq_one_iff.mp ha, one_pow])
    · exfalso; exact hi2_ne (by have := pow_orderOf_eq_one i; rwa [ha] at this)
    · exact ha
  have hj_not : j ∉ Subgroup.zpowers i := by
    rintro ⟨n, hn⟩
    have hcomm : j * i = i * j := by
      have : i ^ n = j := hn
      rw [← this, ← zpow_add_one, ← zpow_one_add, add_comm]
    rw [hij, hji] at hcomm
    have h1 : i ^ 2 = 1 := mul_right_cancel (by rw [one_mul]; exact hcomm)
    exact hi2_ne h1
  let Q : Subgroup G := Subgroup.closure {i, j}
  have hQ_card : Nat.card Q = 8 := by
    have hpow : ∀ n : ℕ, i ^ n = i ^ (n % 4) := fun n => by
      have hmod := Nat.div_add_mod n 4; conv_lhs => rw [← hmod, pow_add, pow_mul, hi4, one_pow, one_mul]
    have hj_pow : ∀ n : ℕ, j * i ^ n = i ^ (3 * n) * j := fun n => by
      induction n with | zero => simp | succ n ih =>
        calc j * i ^ (n + 1) = (j * i) * i ^ n := by rw [pow_succ', mul_assoc]
          _ = i ^ 3 * (j * i ^ n) := by rw [hji_eq, mul_assoc]
          _ = i ^ (3 * (n + 1)) * j := by rw [ih, ← mul_assoc, ← pow_add]; congr 2; ring
    let f : Fin 4 × Fin 2 → Q := fun p =>
      ⟨i ^ p.1.val * j ^ p.2.val, Q.mul_mem (Q.pow_mem (Subgroup.subset_closure (by simp)) _)
        (Q.pow_mem (Subgroup.subset_closure (by simp)) _)⟩
    have hf_inj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
      have h1 : i ^ a₁.val * j ^ b₁.val = i ^ a₂.val * j ^ b₂.val := congr_arg Subtype.val h
      fin_cases b₁ <;> fin_cases b₂
      · simp only [Fin.val_zero, pow_zero, mul_one] at h1
        have hmod := pow_eq_pow_iff_modEq.mp h1
        rw [hi_ord, Nat.ModEq, Nat.mod_eq_of_lt a₁.isLt, Nat.mod_eq_of_lt a₂.isLt] at hmod
        exact Prod.ext (Fin.ext hmod) rfl
      · exfalso; apply hj_not; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one] at h1
        refine ⟨(a₁.val : ℤ) - a₂.val, ?_⟩
        change i ^ ((a₁.val : ℤ) - a₂.val) = j
        calc i ^ ((a₁.val : ℤ) - a₂.val) = (i ^ a₂.val)⁻¹ * i ^ a₁.val := by
              rw [zpow_sub, zpow_natCast, zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
          _ = j := (eq_inv_mul_of_mul_eq h1.symm).symm
      · exfalso; apply hj_not; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one] at h1
        refine ⟨(a₂.val : ℤ) - a₁.val, ?_⟩
        change i ^ ((a₂.val : ℤ) - a₁.val) = j
        calc i ^ ((a₂.val : ℤ) - a₁.val) = (i ^ a₁.val)⁻¹ * i ^ a₂.val := by
              rw [zpow_sub, zpow_natCast, zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
          _ = j := (eq_inv_mul_of_mul_eq h1).symm
      · simp only [Fin.val_one, pow_one] at h1
        have hmod := pow_eq_pow_iff_modEq.mp (mul_right_cancel h1)
        rw [hi_ord, Nat.ModEq, Nat.mod_eq_of_lt a₁.isLt, Nat.mod_eq_of_lt a₂.isLt] at hmod
        exact Prod.ext (Fin.ext hmod) rfl
    have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ => by
      let T : Set G := Set.range (fun p : Fin 4 × Fin 2 => i ^ p.1.val * j ^ p.2.val)
      have hmulT : ∀ u ∈ T, ∀ v ∈ T, u * v ∈ T := by
        rintro _ ⟨⟨a₁, b₁⟩, rfl⟩ _ ⟨⟨a₂, b₂⟩, rfl⟩
        fin_cases b₁ <;> fin_cases b₂
        · refine ⟨(⟨(a₁.val + a₂.val) % 4, Nat.mod_lt _ (by decide)⟩, 0), ?_⟩; simp [← pow_add, hpow]
        · refine ⟨(⟨(a₁.val + a₂.val) % 4, Nat.mod_lt _ (by decide)⟩, 1), ?_⟩; simp [← mul_assoc, ← pow_add, hpow]
        · refine ⟨(⟨(a₁.val + 3 * a₂.val) % 4, Nat.mod_lt _ (by decide)⟩, 1), ?_⟩
          simp only [Fin.val_one, Fin.val_zero, pow_one, pow_zero, mul_one]; symm
          calc i ^ a₁.val * j * i ^ a₂.val = i ^ a₁.val * (j * i ^ a₂.val) := by group
            _ = i ^ (a₁.val + 3 * a₂.val) * j := by rw [hj_pow, ← mul_assoc, ← pow_add]
            _ = i ^ ((a₁.val + 3 * a₂.val) % 4) * j := by rw [← hpow]
        · refine ⟨(⟨(a₁.val + 3 * a₂.val + 2) % 4, Nat.mod_lt _ (by decide)⟩, 0), ?_⟩
          simp only [Fin.val_one, Fin.val_zero, pow_one, pow_zero, mul_one]; symm
          calc i ^ a₁.val * j * (i ^ a₂.val * j) = i ^ a₁.val * (j * i ^ a₂.val) * j := by group
            _ = (i ^ a₁.val * i ^ (3 * a₂.val)) * (j * j) := by rw [hj_pow]; group
            _ = i ^ (a₁.val + 3 * a₂.val) * j ^ 2 := by rw [← pow_add, ← sq]
            _ = i ^ (a₁.val + 3 * a₂.val + 2) := by rw [hj2, ← pow_add]
            _ = i ^ ((a₁.val + 3 * a₂.val + 2) % 4) := hpow _
      have hsubT : Q ≤ { carrier := T, one_mem' := ⟨(0, 0), by simp⟩, mul_mem' := fun ha hb => hmulT _ ha _ hb,
                         inv_mem' := fun {z} hz => by
                           have hp : ∀ n : ℕ, z ^ n ∈ T := fun n => by
                             induction n with | zero => exact ⟨(0, 0), by simp⟩ | succ n ih => rw [pow_succ']; exact hmulT _ hz _ ih
                           have hinv : z⁻¹ = z ^ (orderOf z - 1) := (eq_inv_of_mul_eq_one_right (by
                             rw [← pow_succ', show orderOf z - 1 + 1 = orderOf z by have := orderOf_pos z; omega, pow_orderOf_eq_one])).symm
                           rw [hinv]; exact hp _ } := by
        rw [Subgroup.closure_le]; rintro w (rfl | rfl)
        · exact ⟨(1, 0), by simp⟩
        · exact ⟨(0, 1), by simp⟩
      obtain ⟨p, hp⟩ := hsubT hy; exact ⟨p, Subtype.ext hp⟩
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hQ_norm_by : ∀ g : G, g * i * g⁻¹ ∈ Q → g * j * g⁻¹ ∈ Q → g ∈ Subgroup.normalizer (Q : Set G) := fun g hgi hgj => by
    have hconj_le : Q.map (MulAut.conj g).toMonoidHom ≤ Q := by
      rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro w (rfl | rfl) <;> assumption
    have hEq := Subgroup.eq_of_le_of_card_ge hconj_le (by
      rw [Nat.card_congr (Q.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm.toEquiv])
    rw [Subgroup.mem_normalizer_iff]; intro z
    constructor
    · intro hz; exact hEq ▸ ⟨z, hz, rfl⟩
    · intro hz; rw [← hEq] at hz; rcases hz with ⟨w, hw, hwg⟩
      have : z = w := by change g * w * g⁻¹ = g * z * g⁻¹ at hwg; exact (mul_left_cancel (mul_right_cancel hwg)).symm
      exact this ▸ hw
  have hxk : x * k * x⁻¹ = i := by
    have h1 : x ^ 3 * i * (x ^ 3)⁻¹ = i := by rw [hx3]; simp
    have h2 : x ^ 3 * i * (x ^ 3)⁻¹ = x * (x * (x * i * x⁻¹) * x⁻¹) * x⁻¹ := by rw [pow_succ, pow_succ, pow_one]; group
    rw [h2, hxi, hxj] at h1; exact h1
  have htj : t * j * t⁻¹ ∈ Q := by
    have h1 : t * j * t⁻¹ = t * (x * i * x⁻¹) * t⁻¹ := by rw [hxi]
    have h2 : t * (x * i * x⁻¹) * t⁻¹ = (t * x * t⁻¹) * (t * i * t⁻¹) * (t * x * t⁻¹)⁻¹ := by group
    rw [h1, h2, htx, hti]
    have hinv_k : x⁻¹ * i⁻¹ * x = k⁻¹ := by
      calc x⁻¹ * i⁻¹ * x = x⁻¹ * (x * k * x⁻¹)⁻¹ * x := by rw [hxk]
        _ = k⁻¹ := by group
    rw [inv_inv, hinv_k, ← hij]; exact Q.inv_mem (Q.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
  have hx_norm : x ∈ Subgroup.normalizer (Q : Set G) :=
    hQ_norm_by x (hxi ▸ Subgroup.subset_closure (by simp))
      (hxj ▸ hij ▸ Q.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
  have ht_norm : t ∈ Subgroup.normalizer (Q : Set G) :=
    hQ_norm_by t (hti ▸ Q.inv_mem (Subgroup.subset_closure (by simp))) htj
  have hQ_le_norm : Q ≤ Subgroup.normalizer (Q : Set G) := Subgroup.le_normalizer
  have hx_ne1 : x ≠ 1 := fun h1 => by rw [h1, one_mul, inv_one, mul_one] at hxi; exact hj_not ⟨1, by simpa using hxi⟩
  have hx_ord : orderOf x = 3 := orderOf_eq_prime hx3 hx_ne1
  have h3_dvd_N : 3 ∣ Nat.card (Subgroup.normalizer (Q : Set G)) := by
    let _ : Fintype (Subgroup.normalizer (Q : Set G)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← hx_ord, Subgroup.orderOf_coe (⟨x, hx_norm⟩ : Subgroup.normalizer (Q : Set G))]
    exact orderOf_dvd_card
  have h8_dvd_N : 8 ∣ Nat.card (Subgroup.normalizer (Q : Set G)) := by
    have h1 := Subgroup.card_subgroup_dvd_card (Q.subgroupOf (Subgroup.normalizer (Q : Set G)))
    have h2 : Nat.card (Q.subgroupOf (Subgroup.normalizer (Q : Set G))) = 8 := by
      rw [← hQ_card]
      exact Nat.card_congr (Equiv.mk (fun a => ⟨a.1.1, a.2⟩) (fun a => ⟨⟨a.1, hQ_le_norm a.2⟩, a.2⟩) (fun _ => rfl) (fun _ => rfl))
    rwa [h2] at h1
  have h24_dvd_N : 24 ∣ Nat.card (Subgroup.normalizer (Q : Set G)) :=
    (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd h8_dvd_N h3_dvd_N
  have hN_ne24 : Nat.card (Subgroup.normalizer (Q : Set G)) ≠ 24 := fun h24 => by
    let N := Subgroup.normalizer (Q : Set G)
    let QN : Subgroup N := Q.subgroupOf N
    haveI : QN.Normal := ⟨fun y hy g => (Subgroup.mem_normalizer_iff.mp g.2 y.1).mp hy⟩
    have hQN_card : Nat.card QN = 8 := by
      rw [← hQ_card]
      exact Nat.card_congr (Equiv.mk (fun a => ⟨a.1.1, a.2⟩) (fun a => ⟨⟨a.1, hQ_le_norm a.2⟩, a.2⟩) (fun _ => rfl) (fun _ => rfl))
    have hNQ_card : Nat.card (N ⧸ QN) = 3 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup QN
      rw [h24, hQN_card] at h1; omega
    let tq : N ⧸ QN := QuotientGroup.mk ⟨t, ht_norm⟩
    let xq : N ⧸ QN := QuotientGroup.mk ⟨x, hx_norm⟩
    have ht3 : tq ^ 3 = 1 := by
      let _ : Fintype (N ⧸ QN) := Fintype.ofFinite _
      rw [show (3 : ℕ) = Fintype.card (N ⧸ QN) by rw [← Nat.card_eq_fintype_card, hNQ_card]]; exact pow_card_eq_one
    have ht2_Q : tq ^ 2 = 1 := by
      change (QuotientGroup.mk (⟨t, ht_norm⟩ : N) : N ⧸ QN) ^ 2 = 1
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; change t ^ 2 ∈ Q
      rcases ht2 with h | h <;> rw [h]
      · exact Q.one_mem
      · exact Q.pow_mem (Subgroup.subset_closure (by simp)) 2
    have ht_Q : t ∈ Q := by
      have h1 : tq = 1 := by
        calc tq = tq ^ 3 * (tq ^ 2)⁻¹ := by group
          _ = 1 := by rw [ht3, ht2_Q]; simp
      exact (QuotientGroup.eq_one_iff (⟨t, ht_norm⟩ : N)).mp h1
    have hx_Q : x ∈ Q := by
      have htx_q : tq * xq * tq⁻¹ = xq⁻¹ := by
        change (QuotientGroup.mk (⟨t, ht_norm⟩ : N) : N ⧸ QN) * QuotientGroup.mk ⟨x, hx_norm⟩ *
            (QuotientGroup.mk ⟨t, ht_norm⟩)⁻¹ = (QuotientGroup.mk ⟨x, hx_norm⟩)⁻¹
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
        congr 1; exact Subtype.ext htx
      have ht1 : tq = 1 := (QuotientGroup.eq_one_iff (⟨t, ht_norm⟩ : N)).mpr ht_Q
      rw [ht1, one_mul, inv_one, mul_one] at htx_q
      have hx2 : xq ^ 2 = 1 := by
        rw [sq]; calc xq * xq = xq * xq⁻¹ := by rw [← htx_q]
          _ = 1 := mul_inv_cancel _
      have hx3_q : xq ^ 3 = 1 := by
        change (QuotientGroup.mk (⟨x, hx_norm⟩ : N) : N ⧸ QN) ^ 3 = 1
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; change x ^ 3 ∈ Q; rw [hx3]; exact Q.one_mem
      have h1 : xq = 1 := by
        calc xq = xq ^ 3 * (xq ^ 2)⁻¹ := by group
          _ = 1 := by rw [hx3_q, hx2]; simp
      exact (QuotientGroup.eq_one_iff (⟨x, hx_norm⟩ : N)).mp h1
    have hdvd : 3 ∣ 8 := by
      let _ : Fintype Q := Fintype.ofFinite Q
      rw [← hx_ord, Subgroup.orderOf_coe (⟨x, hx_Q⟩ : Q), ← hQ_card, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    exact (by decide : ¬ 3 ∣ 8) hdvd
  have hN_card : Nat.card (Subgroup.normalizer (Q : Set G)) = 48 := by
    have hdvd := Subgroup.card_subgroup_dvd_card (Subgroup.normalizer (Q : Set G))
    rw [hcard] at hdvd; rcases h24_dvd_N with ⟨m, hm⟩
    have hm12 : m = 1 ∨ m = 2 := by
      have hpos : 0 < Nat.card (Subgroup.normalizer (Q : Set G)) := Nat.card_pos
      have hle := Nat.le_of_dvd (by decide) hdvd; omega
    rcases hm12 with rfl | rfl
    · exact absurd (by simpa using hm) hN_ne24
    · simpa using hm
  haveI hQ_norm : Q.Normal := by
    have htop : Subgroup.normalizer (Q : Set G) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (hN_card.trans hcard.symm)
    constructor; intro y hy g
    exact (Subgroup.mem_normalizer_iff.mp (htop.symm ▸ Subgroup.mem_top g) y).mp hy
  haveI : Group.IsNilpotent Q := (IsPGroup.of_card (p := 2) (n := 3) (hQ_card.trans (by decide))).isNilpotent
  have hQ_solv : Group.IsSolvable Q := inferInstance
  have hGQ_card : Nat.card (G ⧸ Q) = 6 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup Q; rw [hcard, hQ_card] at h1; omega
  have hGQ_solv : Group.IsSolvable (G ⧸ Q) := isSolvable_of_card_six hGQ_card
  exact Group.isSolvable_of_ker_le_range Q.subtype (QuotientGroup.mk' Q) (fun y hy => ⟨⟨y, (QuotientGroup.eq_one_iff y).mp hy⟩, rfl⟩)

private lemma isSolvable_GL2_3 : Group.IsSolvable (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
  obtain ⟨i, j, k, x, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := exists_Q8_S3_presentation_GL2_3
  exact isSolvable_of_Q8_S3_pres card_GL2_3 i j k x t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (Or.inl h11)

private lemma isSolvable_TwoMinusPGL2_3 : Group.IsSolvable (TwoMinusPGL2 3) := by
  obtain ⟨i, j, k, x, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := exists_Q8_S3_presentation_TwoMinusPGL2_3
  exact isSolvable_of_Q8_S3_pres card_TwoMinusPGL2_3 i j k x t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (Or.inr h11)

private lemma isComplement'_iff_disj_mul {G : Type*} [Group G] (H K : Subgroup G) :
    H.IsComplement' K ↔ Disjoint H K ∧ (H : Set G) * (K : Set G) = Set.univ := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
  constructor
  · intro hbij
    refine ⟨?_, ?_⟩
    · rw [Subgroup.disjoint_def]; intro x hxH hxK
      have h1 : (fun p : H × K => p.1.1 * p.2.1) (⟨x, hxH⟩, ⟨x⁻¹, K.inv_mem hxK⟩) =
          (fun p : H × K => p.1.1 * p.2.1) (1, 1) := by simp
      have h2 := hbij.1 h1
      exact congr_arg (fun p : H × K => p.1.1) h2
    · ext g; simp only [Set.mem_univ, iff_true]
      obtain ⟨⟨a, b⟩, hab⟩ := hbij.2 g
      exact Set.mem_mul.mpr ⟨a.1, a.2, b.1, b.2, hab⟩
  · rintro ⟨hdisj, hmul⟩
    refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => ?_, fun g => ?_⟩
    · have h' : a₁.1 * b₁.1 = a₂.1 * b₂.1 := h
      have h1 : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by
        calc a₂.1⁻¹ * a₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) * b₁.1⁻¹ := by group
          _ = a₂.1⁻¹ * (a₂.1 * b₂.1) * b₁.1⁻¹ := by rw [h']
          _ = b₂.1 * b₁.1⁻¹ := by group
      have hmem : a₂.1⁻¹ * a₁.1 = 1 :=
        Subgroup.disjoint_def.mp hdisj (H.mul_mem (H.inv_mem a₂.2) a₁.2) (h1 ▸ K.mul_mem b₂.2 (K.inv_mem b₁.2))
      have ha : a₁ = a₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
      subst ha; exact Prod.ext rfl (Subtype.ext (mul_left_cancel h'))
    · have hg : g ∈ (H : Set G) * (K : Set G) := by rw [hmul]; trivial
      rcases Set.mem_mul.mp hg with ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

private lemma isSolvable_AGL2_3 : Group.IsSolvable AGL2_3 :=
  isSolvable_semidirect (gl2VecAction 3) inferInstance isSolvable_GL2_3

/-- Transfer `InSolvableSylowTable` across a group isomorphism `e : G₁ ≃* G₂`. -/
private lemma inSolvableSylowTable_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Finite G₁]
    [Group G₂] [Finite G₂] {p : ℕ} [Fact p.Prime] (e : G₁ ≃* G₂)
    (P₁ : Sylow p G₁) (P₂ : Sylow p G₂) (h₂ : InSolvableSylowTable p P₂) :
    InSolvableSylowTable p P₁ := by
  let P₁' : Sylow p G₂ :=
    sylowOfCardEqPPart ((P₁ : Subgroup G₁).map e.toMonoidHom)
      (P₁.isPGroup'.of_surjective (P₁.equivMapOfInjective e.toMonoidHom e.injective).toMonoidHom
        (P₁.equivMapOfInjective e.toMonoidHom e.injective).surjective)
      (by
        rw [Nat.card_congr (P₁.equivMapOfInjective e.toMonoidHom e.injective).symm.toEquiv]
        have h1 := P₁.card_eq_multiplicity
        change Nat.card P₁ = pPart p (Nat.card G₁) at h1
        rw [h1, Nat.card_congr e.toEquiv])
  have hP₁' : InSolvableSylowTable p P₁' := inSolvableSylowTable_of_sylow h₂
  have hcoe : (P₁' : Subgroup G₂) = (P₁ : Subgroup G₁).map e.toMonoidHom := rfl
  let eP : P₁ ≃* P₁' := (P₁.equivMapOfInjective e.toMonoidHom e.injective).trans
    (MulEquiv.subgroupCongr hcoe.symm)
  refine (inTableForAction_iff_of_equiv eP ?_ ?_).mpr hP₁'
  · intro n₁
    refine ⟨⟨e n₁.1, (Subgroup.mem_normalizer_iff).mpr fun y => ?_⟩, fun x => Subtype.ext (by
      change e (n₁.1 * x.1 * n₁.1⁻¹) = e n₁.1 * e x.1 * (e n₁.1)⁻¹
      simp [map_mul, map_inv])⟩
    rw [hcoe, Subgroup.mem_map, Subgroup.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨n₁.1 * a * n₁.1⁻¹, (Subgroup.mem_normalizer_iff.mp n₁.2 a).mp ha, ?_⟩
      simp [map_mul, map_inv]
    · rintro ⟨b, hb, hbe⟩
      have h1 : e.symm (e n₁.1 * y * (e n₁.1)⁻¹) = b := by rw [← hbe]; exact e.symm_apply_apply b
      have h2 : n₁.1 * e.symm y * n₁.1⁻¹ = b := by
        simpa [map_mul, map_inv, e.symm_apply_apply] using h1
      have hy : e.symm y ∈ (P₁ : Subgroup G₁) :=
        (Subgroup.mem_normalizer_iff.mp n₁.2 (e.symm y)).mpr (h2 ▸ hb)
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  · intro n₂
    refine ⟨⟨e.symm n₂.1, (Subgroup.mem_normalizer_iff).mpr fun a => ?_⟩, fun x => Subtype.ext (by
      change e (e.symm n₂.1 * x.1 * (e.symm n₂.1)⁻¹) = n₂.1 * e x.1 * n₂.1⁻¹
      simp [map_mul, map_inv, e.apply_symm_apply])⟩
    have hn₂ := Subgroup.mem_normalizer_iff.mp n₂.2 (e a)
    change e a ∈ (P₁ : Subgroup G₁).map e.toMonoidHom ↔ n₂.1 * e a * n₂.1⁻¹ ∈ (P₁ : Subgroup G₁).map e.toMonoidHom at hn₂
    rw [Subgroup.mem_map, Subgroup.mem_map] at hn₂
    constructor
    · intro ha
      obtain ⟨b, hb, hbe⟩ := hn₂.mp ⟨a, ha, rfl⟩
      have h1 : e.symm n₂.1 * a * (e.symm n₂.1)⁻¹ = b := by
        apply e.injective; simpa [map_mul, map_inv, e.apply_symm_apply] using hbe.symm
      exact h1 ▸ hb
    · intro ha
      obtain ⟨b, hb, hbe⟩ := hn₂.mpr ⟨e.symm n₂.1 * a * (e.symm n₂.1)⁻¹, ha, by
        simp [map_mul, map_inv, e.apply_symm_apply]⟩
      exact (e.injective hbe) ▸ hb

/-- **Schur–Zassenhaus complement conjugacy for a normal `p`-subgroup**:
if `N ◁ G` is a normal `p`-subgroup Hall subgroup (`Nat.Coprime (Nat.card N) N.index`),
then any two complements `K₀, K₁` to `N` in `G` are conjugate by an element of `N`. -/
private lemma exists_conj_complement_of_pgroup_coprime {p : ℕ} [Fact p.Prime] :
    ∀ n : ℕ, ∀ {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      IsPGroup p N → Nat.card N = n → Nat.Coprime (Nat.card N) N.index →
      ∀ (K₀ K₁ : Subgroup G), N.IsComplement' K₀ → N.IsComplement' K₁ →
        ∃ u : N, K₀.map (MulAut.conj u.1).toMonoidHom = K₁ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ N hNnorm hNp hNcard hcop K₀ K₁ h0 h1
    by_cases hNbot : N = ⊥
    · refine ⟨1, ?_⟩
      have hK0 : K₀ = ⊤ := by
        have h := h0.sup_eq_top; rwa [hNbot, bot_sup_eq] at h
      have hK1 : K₁ = ⊤ := by
        have h := h1.sup_eq_top; rwa [hNbot, bot_sup_eq] at h
      rw [hK0, hK1]; ext x; simp
    · -- N ≠ ⊥ is a nontrivial p-group, so Z := Z(N) mapped into G is a nontrivial abelian normal subgroup of G!
      have hN_nt : Nontrivial N := by
        by_contra hnt; apply hNbot
        rw [eq_bot_iff]; intro x hx
        have hss : Subsingleton N := not_nontrivial_iff_subsingleton.mp hnt
        exact congr_arg Subtype.val (hss.elim ⟨x, hx⟩ 1)
      have hZ_nt : Nontrivial (Subgroup.center N) := hNp.center_nontrivial
      let ZG : Subgroup G := (Subgroup.center N).map N.subtype
      have hZG_le : ZG ≤ N := fun x hx => by rcases hx with ⟨z, _, rfl⟩; exact z.2
      have hZG_norm : ZG.Normal := by
        constructor; intro x hx g; rcases hx with ⟨z, hz, rfl⟩
        refine ⟨⟨g * z.1 * g⁻¹, hNnorm.conj_mem z.1 z.2 g⟩, ?_, rfl⟩
        change (⟨g * z.1 * g⁻¹, hNnorm.conj_mem z.1 z.2 g⟩ : N) ∈ Subgroup.center N
        rw [Subgroup.mem_center_iff]; intro y
        apply Subtype.ext
        have hy' : g⁻¹ * y.1 * g ∈ N := by simpa [mul_assoc] using hNnorm.conj_mem' y.1 y.2 g
        have hcomm := congr_arg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨g⁻¹ * y.1 * g, hy'⟩)
        change (g⁻¹ * y.1 * g) * z.1 = z.1 * (g⁻¹ * y.1 * g) at hcomm
        calc y.1 * (g * z.1 * g⁻¹) = g * ((g⁻¹ * y.1 * g) * z.1) * g⁻¹ := by group
          _ = g * (z.1 * (g⁻¹ * y.1 * g)) * g⁻¹ := by rw [hcomm]
          _ = (g * z.1 * g⁻¹) * y.1 := by group
      have hZG_ab : IsMulCommutative ZG := ⟨⟨fun a b => by
        apply Subtype.ext
        change a.1 * b.1 = b.1 * a.1
        rcases a.2 with ⟨za, hza, ha⟩; rcases b.2 with ⟨zb, hzb, hb⟩
        rw [← ha, ← hb]
        exact congr_arg Subtype.val (Subgroup.mem_center_iff.mp hzb za)⟩⟩
      have hZG_card_gt1 : 1 < Nat.card ZG := by
        have eZ : Subgroup.center N ≃* ZG := (Subgroup.center N).equivMapOfInjective N.subtype Subtype.val_injective
        rw [← Nat.card_congr eZ.toEquiv]
        exact Finite.one_lt_card_iff_nontrivial.mpr hZ_nt
      -- Pass to Gbar = G ⧸ ZG!
      let π := QuotientGroup.mk' ZG
      let Nbar : Subgroup (G ⧸ ZG) := N.map π
      have hNbar_norm : Nbar.Normal := normal_map_mk'_main ZG N
      have hNbar_p : IsPGroup p Nbar := by
        let φ : N →* Nbar :=
          { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
        exact hNp.of_surjective φ (by rintro ⟨q, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
      have hNbar_card_lt : Nat.card Nbar < n := by
        let φ : N →* Nbar :=
          { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
        have hφ_surj : Function.Surjective φ := by rintro ⟨q, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
        have hφ_ker_card : Nat.card φ.ker = Nat.card ZG := by
          refine Nat.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨x.1, (QuotientGroup.eq_one_iff x.1).mp (congr_arg Subtype.val hx)⟩
              invFun := fun ⟨x, hx⟩ => ⟨⟨x, hZG_le hx⟩, Subtype.ext ((QuotientGroup.eq_one_iff x).mpr hx)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv,
          hφ_ker_card, hNcard] at hm
        have hpos : 0 < Nat.card Nbar := Nat.card_pos
        nlinarith
      have hNbar_idx_eq : Nbar.index = N.index := by
        have hG_card := Subgroup.card_eq_card_quotient_mul_card_subgroup ZG
        have hN_card_eq : Nat.card N = Nat.card Nbar * Nat.card ZG := by
          let φ : N →* Nbar :=
            { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
              map_one' := Subtype.ext (map_one π)
              map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
          have hφ_surj : Function.Surjective φ := by rintro ⟨q, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
          have hφ_ker_card : Nat.card φ.ker = Nat.card ZG := by
            refine Nat.card_congr
              { toFun := fun ⟨x, hx⟩ => ⟨x.1, (QuotientGroup.eq_one_iff x.1).mp (congr_arg Subtype.val hx)⟩
                invFun := fun ⟨x, hx⟩ => ⟨⟨x, hZG_le hx⟩, Subtype.ext ((QuotientGroup.eq_one_iff x).mpr hx)⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
          rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv,
            hφ_ker_card] at hm
          exact hm
        have h1 := Subgroup.card_mul_index Nbar
        have h2 := Subgroup.card_mul_index N
        have hZpos : 0 < Nat.card ZG := Nat.card_pos
        have hNbpos : 0 < Nat.card Nbar := Nat.card_pos
        nlinarith
      have hNbar_cop : Nat.Coprime (Nat.card Nbar) Nbar.index := by
        rw [hNbar_idx_eq]
        exact hcop.coprime_dvd_left (by
          obtain ⟨k, hk⟩ := (show Nat.card Nbar ∣ Nat.card N from by
            let φ : N →* Nbar :=
              { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
                map_one' := Subtype.ext (map_one π)
                map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
            have hφ_surj : Function.Surjective φ := by rintro ⟨q, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
            have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
            rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv] at hm
            exact ⟨Nat.card φ.ker, hm⟩)
          exact ⟨k, hk⟩)
      have hcomp_bar : ∀ K : Subgroup G, N.IsComplement' K → Nbar.IsComplement' (K.map π) := fun K hK => by
        rw [isComplement'_iff_disj_mul]
        constructor
        · rw [Subgroup.disjoint_def]; intro q hqN hqK
          rcases hqN with ⟨a, ha, rfl⟩; rcases hqK with ⟨k, hk, hka⟩
          have hdiff : k⁻¹ * a ∈ ZG := QuotientGroup.eq.mp hka
          have hkN : k ∈ N := by
            have : k = a * (k⁻¹ * a)⁻¹ := by group
            rw [this]; exact N.mul_mem ha (inv_mem (hZG_le hdiff))
          have hk1 : k = 1 := Subgroup.disjoint_def.mp hK.disjoint hkN hk
          rw [← hka, hk1, map_one]
        · ext q; simp only [Set.mem_univ, iff_true]
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
          have hg := ((isComplement'_iff_disj_mul _ _).mp hK).2
          have : g ∈ (N : Set G) * (K : Set G) := by rw [hg]; trivial
          rcases Set.mem_mul.mp this with ⟨a, ha, k, hk, rfl⟩
          exact Set.mem_mul.mpr ⟨π a, ⟨a, ha, rfl⟩, π k, ⟨k, hk, rfl⟩, (map_mul π a k).symm⟩
      obtain ⟨⟨u_bar, hu_bar⟩, hconj_bar⟩ := ih (Nat.card Nbar) hNbar_card_lt Nbar hNbar_p rfl hNbar_cop
        (K₀.map π) (K₁.map π) (hcomp_bar K₀ h0) (hcomp_bar K₁ h1)
      rcases hu_bar with ⟨u₁, hu₁, hu_eq⟩
      let K₀' : Subgroup G := K₀.map (MulAut.conj u₁).toMonoidHom
      have hK0'_comp : N.IsComplement' K₀' := by
        rw [isComplement'_iff_disj_mul]
        constructor
        · rw [Subgroup.disjoint_def]; intro x hxN hxK
          rcases hxK with ⟨k, hk, rfl⟩
          have hkN : k ∈ N := by simpa [mul_assoc] using hNnorm.conj_mem' (u₁ * k * u₁⁻¹) hxN u₁
          have hk1 : k = 1 := Subgroup.disjoint_def.mp h0.disjoint hkN hk
          simp [hk1]
        · ext g; simp only [Set.mem_univ, iff_true]
          have hg := ((isComplement'_iff_disj_mul _ _).mp h0).2
          have : u₁⁻¹ * g * u₁ ∈ (N : Set G) * (K₀ : Set G) := by rw [hg]; trivial
          rcases Set.mem_mul.mp this with ⟨a, ha, k, hk, hgk⟩
          refine Set.mem_mul.mpr ⟨u₁ * a * u₁⁻¹, hNnorm.conj_mem a ha u₁, u₁ * k * u₁⁻¹, ⟨k, hk, rfl⟩, ?_⟩
          calc (u₁ * a * u₁⁻¹) * (u₁ * k * u₁⁻¹) = u₁ * (a * k) * u₁⁻¹ := by group
            _ = u₁ * (u₁⁻¹ * g * u₁) * u₁⁻¹ := by rw [hgk]
            _ = g := by group
      -- Both K₀' and K₁ lie in M := ZG ⊔ K₁ and are complements to ZG in M!
      let M : Subgroup G := ZG ⊔ K₁
      have hK0'_le_M : K₀' ≤ M := by
        intro x hx
        have hx_bar : π x ∈ (K₀.map π).map (MulAut.conj u_bar).toMonoidHom := by
          rcases hx with ⟨k, hk, rfl⟩
          refine ⟨π k, ⟨k, hk, rfl⟩, ?_⟩
          rw [← hu_eq]; simp [MulAut.conj_apply, map_mul, map_inv]
        rw [hconj_bar] at hx_bar
        rcases hx_bar with ⟨k₁, hk₁, hkx⟩
        have hdiff : k₁⁻¹ * x ∈ ZG := QuotientGroup.eq.mp hkx
        have hx_eq : x = k₁ * (k₁⁻¹ * x) := by group
        rw [hx_eq]
        exact M.mul_mem (Subgroup.mem_sup_right hk₁) (Subgroup.mem_sup_left hdiff)
      let Z_M : Subgroup M := ZG.subgroupOf M
      let K0_M : Subgroup M := K₀'.subgroupOf M
      let K1_M : Subgroup M := K₁.subgroupOf M
      have hZM_norm : Z_M.Normal := Subgroup.normal_subgroupOf
      have hZM_ab : IsMulCommutative Z_M := ⟨⟨fun a b => Subtype.ext (Subtype.ext
        (congr_arg (fun z : ZG => z.1) (hZG_ab.is_comm.comm ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩)))⟩⟩
      have hZM_comp : ∀ K : Subgroup G, K ≤ M → N.IsComplement' K → Z_M.IsComplement' (K.subgroupOf M) :=
        fun K hKM hK => by
        rw [isComplement'_iff_disj_mul]
        constructor
        · rw [Subgroup.disjoint_def]; intro m hmZ hmK
          exact Subtype.ext (Subgroup.disjoint_def.mp hK.disjoint (hZG_le hmZ) hmK)
        · ext m; simp only [Set.mem_univ, iff_true]
          have hg := ((isComplement'_iff_disj_mul _ _).mp hK).2
          have : m.1 ∈ (N : Set G) * (K : Set G) := by rw [hg]; trivial
          rcases Set.mem_mul.mp this with ⟨a, ha, k, hk, hmk⟩
          have haM : a ∈ M := by
            have : a = m.1 * k⁻¹ := by rw [← hmk]; group
            rw [this]; exact M.mul_mem m.2 (inv_mem (hKM hk))
          -- Since a ∈ M = ZG ⊔ K₁ and a ∈ N, show a ∈ ZG!
          have haZG : a ∈ ZG := by
            have hM_mul : ∀ y ∈ M, ∃ z ∈ ZG, ∃ k₁ ∈ K₁, y = z * k₁ := fun y hy => by
              have hy' : y ∈ (ZG : Set G) * (K₁ : Set G) := by
                rw [← Subgroup.normal_mul ZG K₁]; exact hy
              rcases Set.mem_mul.mp hy' with ⟨z, hz, k₁, hk₁, rfl⟩
              exact ⟨z, hz, k₁, hk₁, rfl⟩
            obtain ⟨z, hz, k₁, hk₁, haz⟩ := hM_mul a haM
            have hk₁N : k₁ ∈ N := by
              have : k₁ = z⁻¹ * a := by rw [haz]; group
              rw [this]; exact N.mul_mem (inv_mem (hZG_le hz)) ha
            have hk₁1 : k₁ = 1 := Subgroup.disjoint_def.mp h1.disjoint hk₁N hk₁
            rw [haz, hk₁1, mul_one]; exact hz
          exact Set.mem_mul.mpr ⟨⟨a, haM⟩, haZG, ⟨k, hKM hk⟩, hk, Subtype.ext hmk⟩
      have hZM_cop : Nat.Coprime (Nat.card Z_M) Z_M.index := by
        have hZ_dvd : Nat.card Z_M ∣ Nat.card N := by
          have e1 : Z_M ≃ ZG :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun z => ⟨⟨z.1, Subgroup.mem_sup_left z.2⟩, z.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [Nat.card_congr e1]
          let ZN : Subgroup N := Subgroup.center N
          have e2 : ZG ≃ ZN := (ZN.equivMapOfInjective N.subtype Subtype.val_injective).symm.toEquiv
          rw [Nat.card_congr e2]
          exact Subgroup.card_subgroup_dvd_card ZN
        have hidx_eq : Z_M.index = N.index := by
          have hcomp1 := hZM_comp K₁ le_sup_right h1
          have hbij1 := (Subgroup.isComplement_iff_bijective Z_M K1_M).mp (Subgroup.isComplement'_def.mp hcomp1)
          have hK1_card : Nat.card K1_M = Z_M.index := by
            have ha := Subgroup.card_mul_index Z_M
            have hb : Nat.card Z_M * Nat.card K1_M = Nat.card M := by
              rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ hbij1)]
            exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hb.trans ha.symm)
          have hbijG := (Subgroup.isComplement_iff_bijective N K₁).mp (Subgroup.isComplement'_def.mp h1)
          have hK1G_card : Nat.card K₁ = N.index := by
            have ha := Subgroup.card_mul_index N
            have hb : Nat.card N * Nat.card K₁ = Nat.card G := by
              rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ hbijG)]
            exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hb.trans ha.symm)
          have eK1 : K1_M ≃ K₁ :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun k => ⟨⟨k.1, Subgroup.mem_sup_right k.2⟩, k.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← hK1_card, Nat.card_congr eK1, hK1G_card]
        rw [hidx_eq]; exact hcop.coprime_dvd_left hZ_dvd
      obtain ⟨z, hz_conj⟩ := exists_conj_complement_of_abelian_coprime Z_M hZM_cop K0_M K1_M
        (hZM_comp K₀' hK0'_le_M hK0'_comp) (hZM_comp K₁ le_sup_right h1)
      refine ⟨⟨z.1.1 * u₁, N.mul_mem (hZG_le z.2) hu₁⟩, ?_⟩
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hk0 : (⟨u₁ * k * u₁⁻¹, hK0'_le_M ⟨k, hk, rfl⟩⟩ : M) ∈ K0_M := ⟨k, hk, rfl⟩
        have hmem : (⟨(z.1.1 * u₁) * k * (z.1.1 * u₁)⁻¹, by
          have : (z.1.1 * u₁) * k * (z.1.1 * u₁)⁻¹ = z.1.1 * (u₁ * k * u₁⁻¹) * z.1.1⁻¹ := by group
          rw [this]; exact M.mul_mem (M.mul_mem z.1.2 (hK0'_le_M ⟨k, hk, rfl⟩)) (inv_mem z.1.2)⟩ : M) ∈ K1_M := by
          rw [← hz_conj]
          refine ⟨⟨u₁ * k * u₁⁻¹, hK0'_le_M ⟨k, hk, rfl⟩⟩, hk0, Subtype.ext (by
            change z.1.1 * (u₁ * k * u₁⁻¹) * z.1.1⁻¹ = (z.1.1 * u₁) * k * (z.1.1 * u₁)⁻¹; group)⟩
        exact hmem
      · intro hx
        have hmem : (⟨x, Subgroup.mem_sup_right hx⟩ : M) ∈ K0_M.map (MulAut.conj z.1).toMonoidHom := by
          rw [hz_conj]; exact hx
        rcases hmem with ⟨m, hm, hmx⟩
        rcases hm with ⟨k, hk, hkm⟩
        refine ⟨k, hk, ?_⟩
        have h1 := congr_arg Subtype.val hmx
        change z.1.1 * m.1 * z.1.1⁻¹ = x at h1
        have hm_eq : u₁ * k * u₁⁻¹ = m.1 := hkm
        rw [← hm_eq] at h1
        calc (z.1.1 * u₁) * k * (z.1.1 * u₁)⁻¹ = z.1.1 * (u₁ * k * u₁⁻¹) * z.1.1⁻¹ := by group
          _ = x := h1

/-- In `G = P ⋊[φ] H` with `P` a `p`-group, every `p'`-subgroup `K ≤ G` is conjugate by
an element of `P` into `SemidirectProduct.inr.range`. -/
private lemma exists_conj_subgroup_le_inr_of_coprime {P H : Type*} [Group P] [Finite P] [Group H] [Finite H]
    {p : ℕ} [Fact p.Prime] {φ : H →* MulAut P} (hPp : IsPGroup p P)
    (K : Subgroup (P ⋊[φ] H)) (hKcop : Nat.Coprime (Nat.card K) p) :
    ∃ u : P, K.map (MulAut.conj (SemidirectProduct.inl u)).toMonoidHom ≤ SemidirectProduct.inr.range := by
  let Pin : Subgroup (P ⋊[φ] H) := SemidirectProduct.inl.range
  let M : Subgroup (P ⋊[φ] H) := Pin ⊔ K
  let Pin_M : Subgroup M := Pin.subgroupOf M
  let K_M : Subgroup M := K.subgroupOf M
  let H_M : Subgroup M := (SemidirectProduct.inr.range ⊓ M).subgroupOf M
  have hPin_norm : Pin.Normal := by
    constructor; intro y hy g; rcases hy with ⟨a, rfl⟩
    refine ⟨g.left * φ g.right a * g.left⁻¹, ?_⟩
    ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.inv_right, mul_assoc]
  have hPinM_norm : Pin_M.Normal := Subgroup.normal_subgroupOf
  have hPinM_p : IsPGroup p Pin_M := by
    let e : P ≃* Pin_M :=
      { toFun := fun a => ⟨⟨SemidirectProduct.inl a, Subgroup.mem_sup_left ⟨a, rfl⟩⟩, ⟨a, rfl⟩⟩
        invFun := fun y => y.1.1.left
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨g, _⟩, ⟨a, ha⟩⟩ => Subtype.ext (Subtype.ext (by
          change SemidirectProduct.inl g.left = g
          have ha' : SemidirectProduct.inl a = g := ha
          rw [← ha']; rfl))
        map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul SemidirectProduct.inl a b)) }
    exact hPp.of_surjective e.toMonoidHom e.surjective
  have hcomp_K : Pin_M.IsComplement' K_M := by
    rw [isComplement'_iff_disj_mul]
    constructor
    · rw [Subgroup.disjoint_def]; intro m hmP hmK
      obtain ⟨k, hk⟩ := hPinM_p.exists_orderOf_eq_pow ⟨m, hmP⟩
      have ho : orderOf m.1 = p ^ k :=
        (orderOf_injective M.subtype Subtype.val_injective m).trans
          ((orderOf_injective Pin_M.subtype Subtype.val_injective ⟨m, hmP⟩).trans hk)
      let _ : Fintype K := Fintype.ofFinite K
      have hm_ord_dvd : orderOf m.1 ∣ Nat.card K := by
        change orderOf (K.subtype ⟨m.1, hmK⟩) ∣ Nat.card K
        rw [orderOf_injective K.subtype Subtype.val_injective ⟨m.1, hmK⟩, Nat.card_eq_fintype_card]
        exact orderOf_dvd_card
      have hcop_m : Nat.Coprime (p ^ k) p := by rw [← ho]; exact hKcop.coprime_dvd_left hm_ord_dvd
      have hk0 : k = 0 := by
        by_contra hne
        exact (Fact.out : p.Prime).not_dvd_one (hcop_m ▸ Nat.dvd_gcd (dvd_pow_self p hne) (dvd_refl p))
      rw [hk0, pow_zero] at ho
      exact Subtype.ext (orderOf_eq_one_iff.mp ho)
    · ext m; simp only [Set.mem_univ, iff_true]
      have hm2 : m.1 ∈ ((Pin ⊔ K : Subgroup (P ⋊[φ] H)) : Set (P ⋊[φ] H)) := m.2
      rw [Subgroup.normal_mul Pin K] at hm2
      rcases Set.mem_mul.mp hm2 with ⟨a, ha, c, hc, hac⟩
      exact Set.mem_mul.mpr ⟨⟨a, Subgroup.mem_sup_left ha⟩, ha,
        ⟨c, Subgroup.mem_sup_right hc⟩, hc, Subtype.ext hac⟩
  have hcomp_H : Pin_M.IsComplement' H_M := by
    rw [isComplement'_iff_disj_mul]
    constructor
    · rw [Subgroup.disjoint_def]; intro m hmP hmH
      rcases hmP with ⟨a, ha⟩; rcases hmH.1 with ⟨h, hh⟩
      apply Subtype.ext; ext
      · have := congr_arg SemidirectProduct.left (ha.trans hh.symm)
        have hm_l : m.1.left = a := (congr_arg SemidirectProduct.left ha).symm
        simpa [hm_l] using this
      · have := congr_arg SemidirectProduct.right (ha.trans hh.symm)
        have hm_r : m.1.right = h := (congr_arg SemidirectProduct.right hh).symm
        simpa [hm_r] using this.symm
    · ext m; simp only [Set.mem_univ, iff_true]
      let a : P ⋊[φ] H := SemidirectProduct.inl m.1.left
      let b : P ⋊[φ] H := SemidirectProduct.inr m.1.right
      have hab : a * b = m.1 := by ext <;> simp [a, b]
      have haM : a ∈ M := Subgroup.mem_sup_left ⟨m.1.left, rfl⟩
      have hbM : b ∈ M := by
        have : b = a⁻¹ * m.1 := by rw [← hab]; group
        rw [this]; exact M.mul_mem (inv_mem haM) m.2
      exact Set.mem_mul.mpr ⟨⟨a, haM⟩, ⟨m.1.left, rfl⟩, ⟨b, hbM⟩, ⟨⟨m.1.right, rfl⟩, hbM⟩, Subtype.ext hab⟩
  have hcop_M : Nat.Coprime (Nat.card Pin_M) Pin_M.index := by
    have hbij := (Subgroup.isComplement_iff_bijective Pin_M K_M).mp (Subgroup.isComplement'_def.mp hcomp_K)
    have hidx : Pin_M.index = Nat.card K_M := by
      have ha := Subgroup.card_mul_index Pin_M
      have hb : Nat.card Pin_M * Nat.card K_M = Nat.card M := by
        rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ hbij)]
      exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos (hb.trans ha.symm)).symm
    have hKM_card : Nat.card K_M = Nat.card K :=
      Nat.card_congr (Equiv.mk (fun c => ⟨c.1.1, c.2⟩) (fun c => ⟨⟨c.1, Subgroup.mem_sup_right c.2⟩, c.2⟩) (fun _ => rfl) (fun _ => rfl))
    rw [hidx, hKM_card]
    obtain ⟨k, hk⟩ := hPinM_p.exists_card_eq
    rw [hk]; exact hKcop.symm.pow_left k
  obtain ⟨⟨u, hu⟩, hconj⟩ := exists_conj_complement_of_pgroup_coprime (Nat.card Pin_M) Pin_M hPinM_p rfl
    hcop_M K_M H_M hcomp_K hcomp_H
  rcases hu with ⟨uP, huP⟩
  refine ⟨uP, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  have himg : (⟨u.1 * k * u.1⁻¹, M.mul_mem (M.mul_mem u.2 (Subgroup.mem_sup_right hk)) (inv_mem u.2)⟩ : M) ∈ H_M := by
    rw [← hconj]; exact ⟨⟨k, Subgroup.mem_sup_right hk⟩, hk, rfl⟩
  rw [huP]; exact himg.1

/-- In `G = P ⋊[φ] H` with `P` a `p`-group and `p ∤ |H|`, every `p'`-element `x ∈ G` is
conjugate by an element of `P` to `(1, h)` for some `h ∈ H`. -/
private lemma exists_conj_inr_of_coprime {P H : Type*} [Group P] [Finite P] [Group H] [Finite H]
    {p : ℕ} [Fact p.Prime] {φ : H →* MulAut P} (hPp : IsPGroup p P) (_ : ¬ p ∣ Nat.card H)
    (x : P ⋊[φ] H) (hxcop : Nat.Coprime (orderOf x) p) :
    ∃ (u : P) (h : H),
      SemidirectProduct.inl u * x * (SemidirectProduct.inl u)⁻¹ = SemidirectProduct.inr h := by
  have hKcop : Nat.Coprime (Nat.card (Subgroup.zpowers x)) p := by rw [Nat.card_zpowers]; exact hxcop
  obtain ⟨u, hu⟩ := exists_conj_subgroup_le_inr_of_coprime hPp (Subgroup.zpowers x) hKcop
  rcases hu ⟨x, Subgroup.mem_zpowers x, rfl⟩ with ⟨h, hh⟩
  exact ⟨u, h, hh.symm⟩

/-! ## Section 2: `C_q^3` Exclusion over `𝔽_p^d` (when `q ∣ p - 1`) and Rank-`2` Bounds -/

/-- When `q ∣ (p - 1)`, `ZMod p` contains a primitive `q`-th root of unity `ω`, so any
action of `E ≃* C_q^3` on `W = Fin d → ZMod p` (`d ≥ 1`) has a nonzero simultaneous
eigenvector, hence a subgroup `K ≤ E` of order `≥ q^2` fixing a nonzero vector of `W`! -/
private lemma elemAb_cube_has_noncyclic_point_stabilizer
    {V H : Type*} [Group V] [Finite V] [Group H] [Finite H]
    {p q d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hq_dvd : q ∣ (p - 1)) (hd : 1 ≤ d)
    (hVab : IsMulCommutative V) (hVexp : ∀ v : V, v ^ p = 1) (hVcard : Nat.card V = p ^ d)
    (act : H →* MulAut V)
    (F : Subgroup H) (eF : F ≃* Multiplicative (Fin 3 → ZMod q)) :
    ∃ v : V, v ≠ 1 ∧
      ∃ S : Subgroup F, q ^ 2 ≤ Nat.card S ∧ ∀ s : S, act s.1.1 v = v := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  obtain ⟨eV⟩ := elemAb_iso_fin_35 p d hVab hVexp hVcard
  -- Build a primitive q-th root of unity ω ∈ (ZMod p)ˣ (since q ∣ p - 1 = |(ZMod p)ˣ|)!
  have hcard_units : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨ω, hω_ord⟩ := exists_prime_orderOf_dvd_card' q (hcard_units.symm ▸ hq_dvd)
  have hω_pow : (ω : ZMod p) ^ q = 1 := by
    have : ω ^ q = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hω_ord)
    exact congr_arg Units.val this
  have hω_ne1 : (ω : ZMod p) ≠ 1 := fun h => by
    have h1 : ω = 1 := Units.ext h
    rw [h1, orderOf_one] at hω_ord; exact hq.ne_one hω_ord.symm
  -- Geometric sum over ZMod q: ∑ j : ZMod q, (ω^k)^j = if k = 0 then q else 0!
  have hgeom : ∀ k : ZMod q, ∑ j : Fin q, ((ω : ZMod p) ^ k.val) ^ j.val =
      if k = 0 then (q : ZMod p) else 0 := fun k => by
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg hk]
      have hne1 : (ω : ZMod p) ^ k.val ≠ 1 := fun h1 => by
        have hu : ω ^ k.val = 1 := Units.ext (by simpa using h1)
        have hdvd : q ∣ k.val := by have := orderOf_dvd_of_pow_eq_one hu; rwa [hω_ord] at this
        have hk0 : k.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd k.val_lt
        exact hk ((ZMod.val_eq_zero k).mp hk0)
      have hmul : ((ω : ZMod p) ^ k.val - 1) * ∑ j : Fin q, ((ω : ZMod p) ^ k.val) ^ j.val = 0 := by
        have hsum : ∀ n : ℕ, ((ω : ZMod p) ^ k.val - 1) * ∑ j ∈ Finset.range n, ((ω : ZMod p) ^ k.val) ^ j =
            ((ω : ZMod p) ^ k.val) ^ n - 1 := fun n => by
          induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
        have hsum_q := hsum q
        rw [← Fin.sum_univ_eq_sum_range (fun j => ((ω : ZMod p) ^ k.val) ^ j) q] at hsum_q
        rw [hsum_q, ← pow_mul, mul_comm, pow_mul, hω_pow, one_pow, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)
  have hq_ne0_p : (q : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    have hlt : q < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := hp.two_le; omega) hq_dvd) (by have := hp.two_le; omega)
    exact absurd (Nat.le_of_dvd hq.pos hdvd) (by omega)
  -- Define 𝔽_p-linear action of F on W = Fin d → ZMod p!
  let toLin (g : F) : (Fin d → ZMod p) →ₗ[ZMod p] (Fin d → ZMod p) :=
    { toFun := fun x => Multiplicative.toAdd (eV (act g.1 (eV.symm (Multiplicative.ofAdd x))))
      map_add' := fun x y => by simp [ofAdd_add]
      map_smul' := fun c x => by
        change Multiplicative.toAdd (eV (act g.1 (eV.symm (Multiplicative.ofAdd (c • x))))) =
          c • Multiplicative.toAdd (eV (act g.1 (eV.symm (Multiplicative.ofAdd x))))
        have hsmul : ∀ (n : ℕ) (y : Fin d → ZMod p),
            Multiplicative.toAdd (eV (act g.1 (eV.symm (Multiplicative.ofAdd (n • y))))) =
            n • Multiplicative.toAdd (eV (act g.1 (eV.symm (Multiplicative.ofAdd y)))) := fun n y => by
          induction n with
          | zero => simp
          | succ n ih => rw [succ_nsmul, ofAdd_add, map_mul, map_mul, map_mul, toAdd_mul, ih, succ_nsmul]
        have hc : c • x = c.val • x := by ext i; simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
        have hc2 : c • Multiplicative.toAdd (eV (act g.1 (eV.symm (Multiplicative.ofAdd x)))) =
            c.val • Multiplicative.toAdd (eV (act g.1 (eV.symm (Multiplicative.ofAdd x)))) := by
          ext i; simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
        rw [hc, hc2]; exact hsmul c.val x }
  have htoLin_mul : ∀ g₁ g₂ : F, ∀ x, toLin (g₁ * g₂) x = toLin g₁ (toLin g₂ x) := fun g₁ g₂ x => by
    change Multiplicative.toAdd (eV (act (g₁.1 * g₂.1) (eV.symm (Multiplicative.ofAdd x)))) = _
    simp only [toLin, LinearMap.coe_mk, AddHom.coe_mk, ofAdd_toAdd, eV.symm_apply_apply, map_mul, MulAut.mul_apply]
  have htoLin_one : ∀ x, toLin 1 x = x := fun x => by simp [toLin]
  have hF_exp : ∀ g : F, g ^ q = 1 := fun g => by
    apply eF.injective; rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]
    ext i; simp [nsmul_eq_mul]
  have hF_comm : ∀ g₁ g₂ : F, g₁ * g₂ = g₂ * g₁ := fun g₁ g₂ => by
    apply eF.injective; rw [map_mul, map_mul]
    apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_mul, add_comm]
  -- Lagrange projector for any g ∈ F and k : ZMod q: P(g, k)(x) = ∑ j : Fin q, (ω^(-k))^j • toLin (g^j) x
  let proj (g : F) (k : ZMod q) (x : Fin d → ZMod p) : Fin d → ZMod p :=
    ∑ j : Fin q, ((ω : ZMod p) ^ (-k).val) ^ j.val • toLin (g ^ j.val) x
  have hproj_sum : ∀ (g : F) (x : Fin d → ZMod p), ∑ k : ZMod q, proj g k x = (q : ZMod p) • x := fun g x => by
    simp only [proj]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin q, ∑ k : ZMod q, ((ω : ZMod p) ^ (-k).val) ^ j.val • toLin (g ^ j.val) x =
        if j.val = 0 then (q : ZMod p) • x else 0 := fun j => by
      rw [← Finset.sum_smul]
      have hreidx : ∑ k : ZMod q, ((ω : ZMod p) ^ (-k).val) ^ j.val =
          ∑ k : ZMod q, ((ω : ZMod p) ^ j.val) ^ k.val := by
        refine Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ (fun k => ?_)
        change ((ω : ZMod p) ^ (-k).val) ^ j.val = ((ω : ZMod p) ^ j.val) ^ (-k).val
        rw [← pow_mul, mul_comm, pow_mul]
      rw [hreidx]
      have hsum_k : ∑ k : ZMod q, ((ω : ZMod p) ^ j.val) ^ k.val =
          ∑ k : Fin q, ((ω : ZMod p) ^ ((j.val : ZMod q)).val) ^ k.val := by
        have hjval : ((j.val : ZMod q)).val = j.val := ZMod.val_natCast_of_lt j.isLt
        rw [hjval]
        exact Fintype.sum_equiv (Equiv.mk (fun k : ZMod q => (⟨k.val, ZMod.val_lt k⟩ : Fin q))
          (fun i : Fin q => (i.val : ZMod q)) (fun k => ZMod.natCast_zmod_val k)
          (fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt))) _ _ (fun _ => rfl)
      rw [hsum_k, hgeom (j.val : ZMod q)]
      by_cases hj : j.val = 0
      · have h0 : (j.val : ZMod q) = 0 := by rw [hj, Nat.cast_zero]
        rw [if_pos h0, if_pos hj, hj, pow_zero, htoLin_one]
      · have hne : (j.val : ZMod q) ≠ 0 := fun h => hj (by
          have := congr_arg ZMod.val h
          rw [ZMod.val_natCast_of_lt j.isLt, ZMod.val_zero] at this; exact this)
        rw [if_neg hne, if_neg hj, zero_smul]
    simp_rw [hterm]
    rw [Finset.sum_eq_single ⟨0, hq.pos⟩]
    · simp
    · intro j _ hj; rw [if_neg (fun h => hj (Fin.ext h))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hproj_eig : ∀ (g : F) (k : ZMod q) (x : Fin d → ZMod p),
      toLin g (proj g k x) = (ω : ZMod p) ^ k.val • proj g k x := fun g k x => by
    simp only [proj, map_sum, map_smul, Finset.smul_sum]
    have hshift : ∀ j : Fin q, toLin g (toLin (g ^ j.val) x) = toLin (g ^ ((j.val + 1) % q)) x := fun j => by
      rw [← htoLin_mul, ← pow_succ']
      have hmod := Nat.div_add_mod (j.val + 1) q
      conv_lhs => rw [← hmod, pow_add, pow_mul, hF_exp g, one_pow, one_mul]
    simp_rw [hshift]
    let σ : Fin q ≃ Fin q :=
      { toFun := fun j => ⟨(j.val + 1) % q, Nat.mod_lt _ hq.pos⟩
        invFun := fun j => ⟨(j.val + (q - 1)) % q, Nat.mod_lt _ hq.pos⟩
        left_inv := fun j => Fin.ext (by
          change ((j.val + 1) % q + (q - 1)) % q = j.val
          rw [Nat.mod_add_mod, show j.val + 1 + (q - 1) = j.val + q by have := hq.pos; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
        right_inv := fun j => Fin.ext (by
          change ((j.val + (q - 1)) % q + 1) % q = j.val
          rw [Nat.mod_add_mod, show j.val + (q - 1) + 1 = j.val + q by have := hq.pos; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]) }
    refine Fintype.sum_equiv σ _ _ (fun j => ?_)
    rw [smul_smul]; congr 1
    -- Show (ω ^ (-k).val) ^ j.val = ω ^ k.val * (ω ^ (-k).val) ^ ((j.val + 1) % q)!
    have hmul_pow : ∀ a b : ℕ, a ≡ b [MOD q] → (ω : ZMod p) ^ a = (ω : ZMod p) ^ b := fun a b hab => by
      have hu : ω ^ a = ω ^ b := pow_eq_pow_iff_modEq.mpr (by rw [hω_ord]; exact hab)
      exact congr_arg Units.val hu
    rw [← pow_mul, ← pow_mul, ← pow_add]
    apply hmul_pow
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hmod_cast : (((j.val + 1) % q : ℕ) : ZMod q) = (j.val : ZMod q) + 1 := by
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    change _ = k + (-k) * (((j.val + 1) % q : ℕ) : ZMod q)
    rw [hmod_cast]; ring
  have hproj_comm : ∀ (g₁ g₂ : F) (k : ZMod q) (c : ZMod p) (x : Fin d → ZMod p),
      toLin g₁ x = c • x → toLin g₁ (proj g₂ k x) = c • proj g₂ k x := fun g₁ g₂ k c x hx => by
    simp only [proj, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← htoLin_mul, hF_comm g₁ (g₂ ^ j.val), htoLin_mul, hx, map_smul, smul_comm]
  -- Pick 3 generators of F ≃* C_q^3 and successively project a nonzero vector v₀ ∈ W!
  let g0 : F := eF.symm (Multiplicative.ofAdd ![1, 0, 0])
  let g1 : F := eF.symm (Multiplicative.ofAdd ![0, 1, 0])
  let g2 : F := eF.symm (Multiplicative.ofAdd ![0, 0, 1])
  let x0 : Fin d → ZMod p := Pi.single ⟨0, hd⟩ 1
  have hx0_ne : x0 ≠ 0 := fun h => by
    have := congr_fun h ⟨0, hd⟩; simp [x0] at this
  have hex_eig : ∀ (g : F) (x : Fin d → ZMod p), x ≠ 0 → ∃ k : ZMod q, proj g k x ≠ 0 := fun g x hx => by
    by_contra hall; push Not at hall
    have hsum := hproj_sum g x
    simp_rw [hall, Finset.sum_const_zero] at hsum
    exact hx ((smul_eq_zero.mp hsum.symm).resolve_left hq_ne0_p)
  obtain ⟨k0, hx1_ne⟩ := hex_eig g0 x0 hx0_ne
  let x1 := proj g0 k0 x0
  have hx1_e0 : toLin g0 x1 = (ω : ZMod p) ^ k0.val • x1 := hproj_eig g0 k0 x0
  obtain ⟨k1, hx2_ne⟩ := hex_eig g1 x1 hx1_ne
  let x2 := proj g1 k1 x1
  have hx2_e0 : toLin g0 x2 = (ω : ZMod p) ^ k0.val • x2 := hproj_comm g0 g1 k1 _ x1 hx1_e0
  have hx2_e1 : toLin g1 x2 = (ω : ZMod p) ^ k1.val • x2 := hproj_eig g1 k1 x1
  obtain ⟨k2, hx3_ne⟩ := hex_eig g2 x2 hx2_ne
  let x3 := proj g2 k2 x2
  have hx3_e0 : toLin g0 x3 = (ω : ZMod p) ^ k0.val • x3 := hproj_comm g0 g2 k2 _ x2 hx2_e0
  have hx3_e1 : toLin g1 x3 = (ω : ZMod p) ^ k1.val • x3 := hproj_comm g1 g2 k2 _ x2 hx2_e1
  have hx3_e2 : toLin g2 x3 = (ω : ZMod p) ^ k2.val • x3 := hproj_eig g2 k2 x2
  -- Define homomorphism ψ : F →* ZMod q (multiplicative) capturing the eigenvalue of every g ∈ F on x3!
  let ψ : F →* Multiplicative (ZMod q) :=
    { toFun := fun g =>
        let c := Multiplicative.toAdd (eF g)
        Multiplicative.ofAdd (c 0 * k0 + c 1 * k1 + c 2 * k2)
      map_one' := by simp
      map_mul' := fun a b => by
        apply Multiplicative.toAdd.injective
        simp only [map_mul, toAdd_mul, toAdd_ofAdd, Pi.add_apply]
        ring }
  -- Check that every g ∈ ψ.ker fixes x3!
  have hact_x3 : ∀ g : F, toLin g x3 = (ω : ZMod p) ^ (Multiplicative.toAdd (ψ g)).val • x3 := fun g => by
    let c := Multiplicative.toAdd (eF g)
    have hg_eq : g = g0 ^ (c 0).val * g1 ^ (c 1).val * g2 ^ (c 2).val := by
      apply eF.injective; simp only [map_mul, map_pow, g0, g1, g2, MulEquiv.apply_symm_apply]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd]
      ext i; fin_cases i <;> simp [c, nsmul_eq_mul, ZMod.natCast_zmod_val]
    have hpow_eig : ∀ (h : F) (k : ZMod q) (m : ℕ), toLin h x3 = (ω : ZMod p) ^ k.val • x3 →
        toLin (h ^ m) x3 = ((ω : ZMod p) ^ k.val) ^ m • x3 := fun h k m hh => by
      induction m with
      | zero => simp [htoLin_one]
      | succ m ih => rw [pow_succ', htoLin_mul, ih, map_smul, hh, smul_smul, ← pow_succ]
    conv_lhs => rw [hg_eq]
    rw [htoLin_mul, htoLin_mul,
      hpow_eig g2 k2 (c 2).val hx3_e2, map_smul, hpow_eig g1 k1 (c 1).val hx3_e1,
      map_smul, map_smul, hpow_eig g0 k0 (c 0).val hx3_e0, smul_smul, smul_smul]
    congr 1
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    have hmod : (k0.val * (c 0).val + k1.val * (c 1).val + k2.val * (c 2).val) ≡
        (Multiplicative.toAdd (ψ g)).val [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      push_cast; simp only [ZMod.natCast_zmod_val]; ring
    have heq : ω ^ (k0.val * (c 0).val + k1.val * (c 1).val + k2.val * (c 2).val) =
        ω ^ (Multiplicative.toAdd (ψ g)).val :=
      pow_eq_pow_iff_modEq.mpr (by rw [hω_ord]; exact hmod)
    have hval : ((ω : ZMod p) ^ (k0.val * (c 0).val + k1.val * (c 1).val + k2.val * (c 2).val)) =
        (ω : ZMod p) ^ (Multiplicative.toAdd (ψ g)).val := by
      simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val heq
    convert hval using 2; ring
  let v : V := eV.symm (Multiplicative.ofAdd x3)
  have hv_ne1 : v ≠ 1 := fun h => hx3_ne (by
    have := congr_arg (fun y => Multiplicative.toAdd (eV y)) h
    simpa [v] using this)
  have hker_card : q ^ 2 ≤ Nat.card ψ.ker := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
    have hF_card : Nat.card F = q ^ 3 := by
      rw [Nat.card_congr eF.toEquiv, Nat.card_eq_fintype_card]; simp [ZMod.card]
    have hQ_le : Nat.card (F ⧸ ψ.ker) ≤ q := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv]
      exact (Subgroup.card_le_card_group ψ.range).trans (by
        rw [Nat.card_eq_fintype_card]; simp [ZMod.card])
    rw [hF_card] at h1
    have hpos : 0 < Nat.card ψ.ker := Nat.card_pos
    have hq_pos : 0 < q := hq.pos
    have hq3 : q ^ 3 = q * q ^ 2 := by ring
    nlinarith
  refine ⟨v, hv_ne1, ψ.ker, hker_card, fun s => ?_⟩
  have h1 := hact_x3 s.1
  have hs0 : ψ s.1 = 1 := s.2
  rw [hs0, toAdd_one, ZMod.val_zero, pow_zero, one_smul] at h1
  apply eV.injective; apply Multiplicative.toAdd.injective
  simpa [toLin, v] using h1

/-- Every noncyclic subgroup `K` of a `q`-group `Q` lying in Table 2 with NO `C_q^3` subgroup
has `|K / Φ(K)| = q^2` (generator rank 2). -/
private lemma card_quot_frattini_eq_sq_of_table {G : Type*} [Group G] [Finite G]
    {q : ℕ} [Fact q.Prime] (Q : Sylow q G) (hTab : InSolvableSylowTable q Q)
    (hNoCube : ∀ F : Subgroup Q, ¬ Nonempty (F ≃* Multiplicative (Fin 3 → ZMod q)))
    (K : Subgroup Q) (hKnc : ¬ IsCyclic K) :
    Nat.card (K ⧸ frattini K) = q ^ 2 := by
  have hq : q.Prime := Fact.out
  have hKp : IsPGroup q K := Q.isPGroup'.of_injective K.subtype Subtype.val_injective
  have hK_frat_p : IsPGroup q (K ⧸ frattini K) := hKp.to_quotient (frattini K)
  obtain ⟨r, hr⟩ := hK_frat_p.exists_card_eq
  -- r ≥ 2 since K is noncyclic (if r ≤ 1, K / Φ(K) is cyclic, hence K is cyclic by Burnside basis!)
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    have hcyc_q : IsCyclic (K ⧸ frattini K) := by
      have hr01 : r = 0 ∨ r = 1 := by omega
      rcases hr01 with rfl | rfl
      · rw [pow_zero] at hr
        have : Subsingleton (K ⧸ frattini K) := (Nat.card_eq_one_iff_unique.mp hr).1
        exact inferInstance
      · rw [pow_one] at hr; exact isCyclic_of_prime_card hr
    obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := K ⧸ frattini K)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g0
    have hsup : Subgroup.zpowers g ⊔ frattini K = ⊤ := by
      rw [eq_top_iff]; intro x _
      obtain ⟨k, hk⟩ := hg0 (QuotientGroup.mk x)
      have hdiff : (g ^ k)⁻¹ * x ∈ frattini K := by
        rw [← QuotientGroup.eq_one_iff]
        change (QuotientGroup.mk' (frattini K)) ((g ^ k)⁻¹ * x) = 1
        rw [map_mul, map_inv, map_zpow]
        have hk' : (QuotientGroup.mk' (frattini K) g) ^ k = QuotientGroup.mk' (frattini K) x := hk
        rw [hk', inv_mul_cancel]
      have hx : x = g ^ k * ((g ^ k)⁻¹ * x) := by group
      rw [hx]; exact mul_mem (Subgroup.mem_sup_left ⟨k, rfl⟩) (Subgroup.mem_sup_right hdiff)
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr (le_of_eq (frattini_nongenerating hsup).symm)
    exact hKnc ⟨g, fun x => by rw [← Subgroup.mem_zpowers_iff, htop]; trivial⟩
  -- Show r ≤ 2 in each of the 5 Table-2 cases!
  suffices hr_le2 : r ≤ 2 by rw [hr, le_antisymm hr_le2 hr_ge2]
  rcases hTab with hQcyc | ⟨⟨e2⟩, _⟩ | ⟨f, hf3, ⟨ef⟩, _⟩ | ⟨hq2, hMax⟩ | ⟨_, hq_odd, ⟨eH⟩, _, _⟩
  · -- Case 1: Q cyclic -> K cyclic, contradiction!
    exact absurd (isCyclic_of_le_main (show K ≤ ⊤ from le_top)
      (isCyclic_of_surjective (Subgroup.topEquiv (G := Q)).symm.toMonoidHom
        (Subgroup.topEquiv (G := Q)).symm.surjective)) hKnc
  · -- Case 2: Q ≃* C_q^2 -> |K / Φ(K)| ≤ |K| ≤ |Q| = q^2!
    have hle : q ^ r ≤ q ^ 2 := by
      rw [← hr]
      have h1 : Nat.card (K ⧸ frattini K) ≤ Nat.card K := by
        have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini K)
        have hpos : 0 < Nat.card (frattini K) := Nat.card_pos
        nlinarith
      have h2 : Nat.card K ≤ Nat.card Q := Subgroup.card_le_card_group K
      have hQ2 : Nat.card Q = q ^ 2 := by
        rw [Nat.card_congr e2.toEquiv, Nat.card_eq_fintype_card]; simp [ZMod.card]
      omega
    exact (Nat.pow_le_pow_iff_right hq.one_lt).mp hle
  · -- Case 3: Q ≃* C_q^f (f ≥ 3) -> contains C_q^3, contradicting hNoCube!
    exfalso
    let emb : Multiplicative (Fin 3 → ZMod q) →* Multiplicative (Fin f → ZMod q) :=
      { toFun := fun x => Multiplicative.ofAdd fun i : Fin f =>
          if h : i.val < 3 then Multiplicative.toAdd x ⟨i.val, h⟩ else 0
        map_one' := by
          apply Multiplicative.toAdd.injective; ext i
          change (if h : i.val < 3 then Multiplicative.toAdd (1 : Multiplicative (Fin 3 → ZMod q)) ⟨i.val, h⟩ else 0) = _
          split_ifs <;> simp [toAdd_one]
        map_mul' := fun a b => by
          apply Multiplicative.toAdd.injective; ext i
          simp only [toAdd_mul, toAdd_ofAdd, Pi.add_apply]
          split_ifs <;> simp }
    have hemb_inj : Function.Injective emb := fun a b hab => by
      apply Multiplicative.toAdd.injective; ext j
      have h := congr_fun (congr_arg Multiplicative.toAdd hab) ⟨j.val, lt_of_lt_of_le j.isLt hf3⟩
      simpa [emb, j.isLt] using h
    let embQ : Multiplicative (Fin 3 → ZMod q) →* Q := ef.symm.toMonoidHom.comp emb
    have hembQ_inj : Function.Injective embQ := ef.symm.injective.comp hemb_inj
    let eImg : Multiplicative (Fin 3 → ZMod q) ≃* embQ.range :=
      MulEquiv.ofBijective embQ.rangeRestrict ⟨fun a b h => hembQ_inj (congr_arg Subtype.val h), embQ.rangeRestrict_surjective⟩
    exact hNoCube embQ.range ⟨eImg.symm⟩
  · -- Case 4: q = 2 and Q ∈ {D, Q, SD}: Q has a cyclic subgroup C of index 2!
    -- Hence K ∩ C is cyclic and [K : K ∩ C] ≤ 2, so K / Φ(K) is generated by ≤ 2 elements -> |K / Φ(K)| ≤ 2^2!
    subst hq2
    have hex_cyc_idx2 : ∃ C : Subgroup Q, IsCyclic C ∧ C.index ≤ 2 := by
      rcases hMax with ⟨n, hn, ⟨eD⟩⟩ | ⟨n, hn, ⟨eQ⟩⟩ | ⟨n, hn, ⟨eSD⟩⟩
      · let C0 : Subgroup (DihedralGroup (2 ^ (n - 1))) := Subgroup.zpowers (DihedralGroup.r 1)
        refine ⟨C0.comap eD.toMonoidHom, ?_, ?_⟩
        · have eC : C0.comap eD.toMonoidHom ≃* C0 :=
            { toFun := fun x => ⟨eD x.1, x.2⟩
              invFun := fun y => ⟨eD.symm y.1, by simp [y.2]⟩
              left_inv := fun x => Subtype.ext (eD.symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext (eD.apply_symm_apply y.1)
              map_mul' := fun a b => Subtype.ext (map_mul eD a.1 b.1) }
          exact isCyclic_of_surjective eC.symm.toMonoidHom eC.symm.surjective
        · have hC0_card : Nat.card C0 = 2 ^ (n - 1) := by
            rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
          have hQ_card : Nat.card Q = 2 * 2 ^ (n - 1) := by
            rw [Nat.card_congr eD.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]
          have hC_card : Nat.card (C0.comap eD.toMonoidHom) = 2 ^ (n - 1) := by
            have eC : C0.comap eD.toMonoidHom ≃ C0 :=
              { toFun := fun x => ⟨eD x.1, x.2⟩
                invFun := fun y => ⟨eD.symm y.1, by simp [y.2]⟩
                left_inv := fun x => Subtype.ext (eD.symm_apply_apply x.1)
                right_inv := fun y => Subtype.ext (eD.apply_symm_apply y.1) }
            rw [Nat.card_congr eC, hC0_card]
          have hm := Subgroup.card_mul_index (C0.comap eD.toMonoidHom)
          rw [hC_card, hQ_card] at hm
          have hpos : 0 < 2 ^ (n - 1) := pow_pos (by decide) _
          have : (C0.comap eD.toMonoidHom).index = 2 := by nlinarith
          omega
      · let C0 : Subgroup (QuaternionGroup (2 ^ (n - 2))) := Subgroup.zpowers (QuaternionGroup.a 1)
        refine ⟨C0.comap eQ.toMonoidHom, ?_, ?_⟩
        · have eC : C0.comap eQ.toMonoidHom ≃* C0 :=
            { toFun := fun x => ⟨eQ x.1, x.2⟩
              invFun := fun y => ⟨eQ.symm y.1, by simp [y.2]⟩
              left_inv := fun x => Subtype.ext (eQ.symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext (eQ.apply_symm_apply y.1)
              map_mul' := fun a b => Subtype.ext (map_mul eQ a.1 b.1) }
          exact isCyclic_of_surjective eC.symm.toMonoidHom eC.symm.surjective
        · have hC0_card : Nat.card C0 = 2 * 2 ^ (n - 2) := by
            rw [Nat.card_zpowers, QuaternionGroup.orderOf_a_one]
          have hQ_card : Nat.card Q = 4 * 2 ^ (n - 2) := by
            rw [Nat.card_congr eQ.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
          have hC_card : Nat.card (C0.comap eQ.toMonoidHom) = 2 * 2 ^ (n - 2) := by
            have eC : C0.comap eQ.toMonoidHom ≃ C0 :=
              { toFun := fun x => ⟨eQ x.1, x.2⟩
                invFun := fun y => ⟨eQ.symm y.1, by simp [y.2]⟩
                left_inv := fun x => Subtype.ext (eQ.symm_apply_apply x.1)
                right_inv := fun y => Subtype.ext (eQ.apply_symm_apply y.1) }
            rw [Nat.card_congr eC, hC0_card]
          have hm := Subgroup.card_mul_index (C0.comap eQ.toMonoidHom)
          rw [hC_card, hQ_card] at hm
          have hpos : 0 < 2 ^ (n - 2) := pow_pos (by decide) _
          have : (C0.comap eQ.toMonoidHom).index = 2 := by nlinarith
          omega
      · let C0 : Subgroup (SemidihedralGroup n hn) := SemidirectProduct.inl.range
        refine ⟨C0.comap eSD.toMonoidHom, ?_, ?_⟩
        · have eInl : Multiplicative (ZMod (2 ^ (n - 1))) ≃* C0 :=
            MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
              ⟨fun a b h => SemidirectProduct.inl_injective (congr_arg Subtype.val h),
                SemidirectProduct.inl.rangeRestrict_surjective⟩
          have eC : C0.comap eSD.toMonoidHom ≃* C0 :=
            { toFun := fun x => ⟨eSD x.1, x.2⟩
              invFun := fun y => ⟨eSD.symm y.1, by simp [y.2]⟩
              left_inv := fun x => Subtype.ext (eSD.symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext (eSD.apply_symm_apply y.1)
              map_mul' := fun a b => Subtype.ext (map_mul eSD a.1 b.1) }
          haveI : IsCyclic C0 := isCyclic_of_surjective eInl.toMonoidHom eInl.surjective
          exact isCyclic_of_surjective eC.symm.toMonoidHom eC.symm.surjective
        · have hC0_card : Nat.card C0 = 2 ^ (n - 1) := by
            have eInl : Multiplicative (ZMod (2 ^ (n - 1))) ≃* C0 :=
              MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
                ⟨fun a b h => SemidirectProduct.inl_injective (congr_arg Subtype.val h),
                  SemidirectProduct.inl.rangeRestrict_surjective⟩
            rw [← Nat.card_congr eInl.toEquiv, Nat.card_eq_fintype_card]; simp [ZMod.card]
          have hQ_card : Nat.card Q = 2 ^ (n - 1) * 2 := by
            let eP : SemidihedralGroup n hn ≃ Multiplicative (ZMod (2 ^ (n - 1))) × Multiplicative (ZMod 2) :=
              { toFun := fun x => (x.left, x.right), invFun := fun p => ⟨p.1, p.2⟩,
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
            rw [Nat.card_congr (eSD.toEquiv.trans eP), Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            simp [ZMod.card]
          have hC_card : Nat.card (C0.comap eSD.toMonoidHom) = 2 ^ (n - 1) := by
            have eC : C0.comap eSD.toMonoidHom ≃ C0 :=
              { toFun := fun x => ⟨eSD x.1, x.2⟩
                invFun := fun y => ⟨eSD.symm y.1, by simp [y.2]⟩
                left_inv := fun x => Subtype.ext (eSD.symm_apply_apply x.1)
                right_inv := fun y => Subtype.ext (eSD.apply_symm_apply y.1) }
            rw [Nat.card_congr eC, hC0_card]
          have hm := Subgroup.card_mul_index (C0.comap eSD.toMonoidHom)
          rw [hC_card, hQ_card] at hm
          have hpos : 0 < 2 ^ (n - 1) := pow_pos (by decide) _
          have : (C0.comap eSD.toMonoidHom).index = 2 := by nlinarith
          omega
    obtain ⟨C, hCcyc, hCidx⟩ := hex_cyc_idx2
    let CK : Subgroup K := C.subgroupOf K
    haveI : IsCyclic (CK.map K.subtype) := isCyclic_of_le_main (show (CK.map K.subtype) ≤ C from fun x hx => by
      rcases hx with ⟨y, hy, rfl⟩; exact hy) hCcyc
    have hCK_cyc : IsCyclic CK :=
      isCyclic_of_surjective (CK.equivMapOfInjective K.subtype Subtype.val_injective).symm.toMonoidHom
        (CK.equivMapOfInjective K.subtype Subtype.val_injective).symm.surjective
    have hCK_idx : CK.index ≤ 2 := by
      let φ : K ⧸ CK → Q ⧸ C := Quotient.lift (fun x : K => QuotientGroup.mk x.1) (fun a b hab => by
        have h1 : a⁻¹ * b ∈ CK := QuotientGroup.leftRel_apply.mp hab
        exact QuotientGroup.eq.mpr h1)
      have hφ_inj : Function.Injective φ := fun x y hxy => by
        induction x using QuotientGroup.induction_on with
        | H a =>
          induction y using QuotientGroup.induction_on with
          | H b =>
            have h1 : (QuotientGroup.mk a.1 : Q ⧸ C) = QuotientGroup.mk b.1 := hxy
            have h2 : a.1⁻¹ * b.1 ∈ C := QuotientGroup.eq.mp h1
            exact QuotientGroup.eq.mpr (show a⁻¹ * b ∈ CK from h2)
      have hle := Nat.card_le_card_of_injective φ hφ_inj
      rw [← Subgroup.index_eq_card, ← Subgroup.index_eq_card] at hle
      exact hle.trans hCidx
    -- Image of CK in K / Φ(K) is cyclic of exponent 2 (order ≤ 2) and index ≤ 2, so |K / Φ(K)| ≤ 4!
    let A := CK.map (QuotientGroup.mk' (frattini K))
    haveI : IsCyclic ((QuotientGroup.mk' (frattini K)).comp CK.subtype).range :=
      isCyclic_of_surjective ((QuotientGroup.mk' (frattini K)).comp CK.subtype).rangeRestrict
        ((QuotientGroup.mk' (frattini K)).comp CK.subtype).rangeRestrict_surjective
    have hA_eq : ((QuotientGroup.mk' (frattini K)).comp CK.subtype).range = A := by
      ext q; simp [A, Subgroup.mem_map]
    have hA_cyc : IsCyclic A :=
      isCyclic_of_surjective (MulEquiv.subgroupCongr hA_eq).toMonoidHom (MulEquiv.subgroupCongr hA_eq).surjective
    have hQ_exp2 : ∀ y : K ⧸ frattini K, y ^ 2 = 1 := fun y => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact power_subgroup_le_frattini hKp (Subgroup.subset_closure ⟨x, rfl⟩)
    have hA_card : Nat.card A ≤ 2 := by
      obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := A)
      have ha2 : a ^ 2 = 1 := Subtype.ext (hQ_exp2 a.1)
      have hord := orderOf_dvd_of_pow_eq_one ha2
      rw [orderOf_eq_card_of_forall_mem_zpowers ha] at hord
      exact Nat.le_of_dvd (by decide) hord
    have hA_idx : A.index ≤ 2 := by
      let ψ : K ⧸ CK → (K ⧸ frattini K) ⧸ A :=
        Quotient.lift (fun x : K => QuotientGroup.mk (QuotientGroup.mk x)) (fun a b hab => by
          apply QuotientGroup.eq.mpr
          exact ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab, by simp⟩)
      have hψ_surj : Function.Surjective ψ := fun q => by
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
        exact ⟨QuotientGroup.mk x, rfl⟩
      have hle := Nat.card_le_card_of_surjective ψ hψ_surj
      rw [← Subgroup.index_eq_card, ← Subgroup.index_eq_card] at hle
      exact hle.trans hCK_idx
    have hcard_le4 : Nat.card (K ⧸ frattini K) ≤ 4 := by
      have hm := Subgroup.card_mul_index A
      nlinarith
    rw [hr] at hcard_le4
    have : 2 ^ r ≤ 2 ^ 2 := hcard_le4
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
  · -- Case 5: q odd and Q ≃* Heis3 q (|Q| = q^3)!
    -- If K < Q, |K| ≤ q^2 so |K / Φ(K)| ≤ q^2. If K = Q, Φ(K) ≥ K' = Z(Heis3 q) (order q), so |K / Φ(K)| ≤ q^2!
    have hQ_card : Nat.card Q = q ^ 3 := by
      rw [Nat.card_congr eH.toEquiv, heis3_card q]
    by_cases hKtop : K = ⊤
    · have hK_card : Nat.card K = q ^ 3 := by rw [hKtop, Subgroup.card_top, hQ_card]
      have hfrat_gt1 : 1 < Nat.card (frattini K) := by
        -- K' ≤ Φ(K) and K ≃* Heis3 q is nonabelian, so K' ≠ ⊥!
        have hcomm_le : commutator K ≤ frattini K := by
          have := hKp.isNilpotent
          unfold frattini Order.radical
          apply le_iInf; intro M; apply le_iInf; intro hM
          have hn := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
          have hc := isCyclic_of_prime_card (M.index_eq_card.symm.trans (hKp.isCoatom_iff_index_eq_prime.mp hM))
          rw [← QuotientGroup.ker_mk' M]
          exact Abelianization.commutator_subset_ker (QuotientGroup.mk' M)
        have hK_na : ¬ IsMulCommutative K := fun hab => by
          let eKH : K ≃* Heis3 q := (MulEquiv.subgroupCongr hKtop).trans (Subgroup.topEquiv.trans eH)
          have hH_ab : IsMulCommutative (Heis3 q) := ⟨⟨fun a b => by
            obtain ⟨x, rfl⟩ := eKH.surjective a; obtain ⟨y, rfl⟩ := eKH.surjective b
            rw [← map_mul, ← map_mul, hab.is_comm.comm x y]⟩⟩
          let x0 : Heis3 q := ⟨![1, 0], 0⟩
          let y0 : Heis3 q := ⟨![0, 1], 0⟩
          have hc := heis3_commutator_eq q hq_odd x0 y0
          have h1 : x0 * y0 * x0⁻¹ * y0⁻¹ = 1 :=
            calc x0 * y0 * x0⁻¹ * y0⁻¹ = y0 * x0 * x0⁻¹ * y0⁻¹ := by rw [hH_ab.is_comm.comm x0 y0]
              _ = 1 := by group
          rw [commutatorElement_def, h1] at hc
          have hz := congr_arg Heis3.z hc
          change (0 : ZMod q) = sympForm ![1, 0] ![0, 1] at hz
          simp [sympForm] at hz
        have hcomm_ne : commutator K ≠ ⊥ := fun hb => hK_na (by
          have hqab := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (le_of_eq hb)
          exact ⟨⟨fun a b => by
            have := QuotientGroup.eq.mp (hqab.is_comm.comm (QuotientGroup.mk a) (QuotientGroup.mk b))
            change (a * b)⁻¹ * (b * a) ∈ (⊥ : Subgroup K) at this
            rw [Subgroup.mem_bot] at this
            calc a * b = (b * a) * ((a * b)⁻¹ * (b * a))⁻¹ := by group
              _ = b * a := by rw [this, inv_one, mul_one]⟩⟩)
        have hfrat_ne : frattini K ≠ ⊥ := fun hb => hcomm_ne (le_bot_iff.mp (hcomm_le.trans (le_of_eq hb)))
        exact Finite.one_lt_card_iff_nontrivial.mpr (by
          by_contra hnt; apply hfrat_ne; rw [eq_bot_iff]; intro x hx
          have hss : Subsingleton (frattini K) := not_nontrivial_iff_subsingleton.mp hnt
          exact congr_arg Subtype.val (hss.elim ⟨x, hx⟩ 1))
      have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini K)
      rw [hK_card, hr] at hm
      have hle : q ^ r < q ^ 3 := by
        have hpos : 0 < q ^ r := pow_pos hq.pos r
        nlinarith
      have hlt : r < 3 := (Nat.pow_lt_pow_iff_right hq.one_lt).mp hle
      omega
    · have hK_lt : Nat.card K < q ^ 3 := by
        have hle := Subgroup.card_le_card_group K
        rw [hQ_card] at hle
        refine lt_of_le_of_ne hle fun heq => hKtop ?_
        exact Subgroup.eq_top_of_card_eq K (heq.trans hQ_card.symm)
      obtain ⟨k, hk⟩ := hKp.exists_card_eq
      rw [hk] at hK_lt
      have hk_lt : k < 3 := (Nat.pow_lt_pow_iff_right hq.one_lt).mp hK_lt
      have h1 : q ^ r ≤ q ^ k := by
        rw [← hr, ← hk]
        have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini K)
        have hpos : 0 < Nat.card (frattini K) := Nat.card_pos
        nlinarith
      have hr_le : r ≤ k := (Nat.pow_le_pow_iff_right hq.one_lt).mp h1
      omega

/-- Cardinality of `MulAut (Multiplicative (Fin 2 → ZMod q))` divides `q * (q - 1)^2 * (q + 1)`
(in fact equals it, since every group automorphism is `𝔽_q`-linear hence lies in `GL_2(q)`). -/
private lemma card_mulAut_elemAb_sq_dvd (q : ℕ) [Fact q.Prime] :
    Nat.card (MulAut (Multiplicative (Fin 2 → ZMod q))) ∣ q * (q - 1) ^ 2 * (q + 1) := by
  have hq : q.Prime := Fact.out
  let toGL : MulAut (Multiplicative (Fin 2 → ZMod q)) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod q) :=
    let mkLin (φ : MulAut (Multiplicative (Fin 2 → ZMod q))) : (Fin 2 → ZMod q) →ₗ[ZMod q] (Fin 2 → ZMod q) :=
      { toFun := fun x => Multiplicative.toAdd (φ (Multiplicative.ofAdd x))
        map_add' := fun x y => by simp [ofAdd_add]
        map_smul' := fun c x => by
          have hsmul : ∀ (n : ℕ) (y : Fin 2 → ZMod q),
              Multiplicative.toAdd (φ (Multiplicative.ofAdd (n • y))) =
              n • Multiplicative.toAdd (φ (Multiplicative.ofAdd y)) := fun n y => by
            induction n with
            | zero => simp
            | succ n ih => rw [succ_nsmul, ofAdd_add, map_mul, toAdd_mul, ih, succ_nsmul]
          have hc1 : c • x = c.val • x := by ext i; simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
          have hc2 : c • Multiplicative.toAdd (φ (Multiplicative.ofAdd x)) =
              c.val • Multiplicative.toAdd (φ (Multiplicative.ofAdd x)) := by
            ext i; simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
          change Multiplicative.toAdd (φ (Multiplicative.ofAdd (c • x))) =
            c • Multiplicative.toAdd (φ (Multiplicative.ofAdd x))
          rw [hc1, hc2]; exact hsmul c.val x }
    { toFun := fun φ =>
        ⟨LinearMap.toMatrix' (mkLin φ), LinearMap.toMatrix' (mkLin φ⁻¹),
          by rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]; congr 1
             apply LinearMap.ext; intro x; simp [mkLin],
          by rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]; congr 1
             apply LinearMap.ext; intro x; simp [mkLin]⟩
      map_one' := Units.ext (by
        have h1 : mkLin 1 = LinearMap.id := by apply LinearMap.ext; intro x; simp [mkLin]
        change LinearMap.toMatrix' (mkLin 1) = 1; rw [h1, LinearMap.toMatrix'_id])
      map_mul' := fun φ₁ φ₂ => Units.ext (by
        have h1 : mkLin (φ₁ * φ₂) = (mkLin φ₁).comp (mkLin φ₂) := by apply LinearMap.ext; intro x; simp [mkLin]
        change LinearMap.toMatrix' (mkLin (φ₁ * φ₂)) = LinearMap.toMatrix' (mkLin φ₁) * LinearMap.toMatrix' (mkLin φ₂)
        rw [h1, LinearMap.toMatrix'_comp]) }
  have htoGL_inj : Function.Injective toGL := by
    rw [injective_iff_map_eq_one]; intro φ hφ
    apply MulEquiv.ext; intro x
    have hM : LinearMap.toMatrix' _ = (1 : Matrix (Fin 2) (Fin 2) (ZMod q)) := congr_arg Units.val hφ
    have hL : ∀ v : Fin 2 → ZMod q, Multiplicative.toAdd (φ (Multiplicative.ofAdd v)) = v := fun v => by
      have := congr_fun (congr_arg DFunLike.coe (congr_arg Matrix.toLin' hM)) v
      rw [Matrix.toLin'_toMatrix', Matrix.toLin'_one] at this
      simpa using this
    apply Multiplicative.toAdd.injective
    have := hL (Multiplicative.toAdd x)
    simpa using this
  have hdvd_GL : Nat.card (MulAut (Multiplicative (Fin 2 → ZMod q))) ∣
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod q)) := by
    have e := MulEquiv.ofBijective toGL.rangeRestrict
      ⟨fun a b h => htoGL_inj (congr_arg Subtype.val h), toGL.rangeRestrict_surjective⟩
    rw [Nat.card_congr e.toEquiv]
    exact Subgroup.card_subgroup_dvd_card toGL.range
  -- Compute |GL_2(q)| = (q^2 - 1) * (q^2 - q) = q * (q - 1)^2 * (q + 1)!
  have hGL_card : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod q)) = q * (q - 1) ^ 2 * (q + 1) := by
    let P := {p : (Fin 2 → ZMod q) × (Fin 2 → ZMod q) // p.1 0 * p.2 1 - p.1 1 * p.2 0 ≠ 0}
    let eGL : Matrix.GeneralLinearGroup (Fin 2) (ZMod q) ≃ P :=
      { toFun := fun A => ⟨(fun j => A.1 0 j, fun j => A.1 1 j), by
          have hne := Units.ne_zero (Matrix.GeneralLinearGroup.det A)
          rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at hne
          exact hne⟩
        invFun := fun ⟨⟨r0, r1⟩, hdet⟩ =>
          Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![r0, r1])
            (by rw [Matrix.det_fin_two]; exact hdet)
        left_inv := fun A => Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
        right_inv := fun ⟨⟨r0, r1⟩, _⟩ => Subtype.ext (Prod.ext (by ext j; rfl) (by ext j; rfl)) }
    rw [Nat.card_congr eGL, Nat.card_eq_fintype_card]
    -- Count pairs (r0, r1) with det ≠ 0: r0 ≠ 0 (q^2 - 1 choices), and for each r0 ≠ 0,
    -- r1 ∉ 𝔽_q • r0 (q^2 - q choices)!
    let NZ := {r0 : Fin 2 → ZMod q // r0 ≠ 0}
    have hsum : Fintype.card P = ∑ r0 : NZ, Fintype.card {r1 : Fin 2 → ZMod q // r0.1 0 * r1 1 - r0.1 1 * r1 0 ≠ 0} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨r0, r1⟩, hdet⟩ => ⟨⟨r0, fun h0 => hdet (by rw [h0]; simp)⟩, ⟨r1, hdet⟩⟩
          invFun := fun ⟨r0, ⟨r1, hdet⟩⟩ => ⟨⟨r0.1, r1⟩, hdet⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hfib : ∀ r0 : NZ, Fintype.card {r1 : Fin 2 → ZMod q // r0.1 0 * r1 1 - r0.1 1 * r1 0 ≠ 0} = q ^ 2 - q := fun r0 => by
      have hcompl := Fintype.card_subtype_compl (fun r1 : Fin 2 → ZMod q => r0.1 0 * r1 1 - r0.1 1 * r1 0 = 0)
      have htot : Fintype.card (Fin 2 → ZMod q) = q ^ 2 := by simp [ZMod.card]
      have hker : Fintype.card {r1 : Fin 2 → ZMod q // r0.1 0 * r1 1 - r0.1 1 * r1 0 = 0} = q := by
        by_cases h0 : r0.1 0 ≠ 0
        · let eK : {r1 : Fin 2 → ZMod q // r0.1 0 * r1 1 - r0.1 1 * r1 0 = 0} ≃ ZMod q :=
            { toFun := fun r1 => r1.1 0
              invFun := fun t => ⟨![t, (r0.1 0)⁻¹ * r0.1 1 * t], by
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
                rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h0, one_mul, sub_self]⟩
              left_inv := fun ⟨r1, hr1⟩ => Subtype.ext (by
                ext i; fin_cases i
                · simp
                · simp only [Matrix.cons_val_one, Matrix.head_cons]
                  have h1 : r0.1 0 * r1 1 = r0.1 1 * r1 0 := sub_eq_zero.mp hr1
                  calc (r0.1 0)⁻¹ * r0.1 1 * r1 0 = (r0.1 0)⁻¹ * (r0.1 1 * r1 0) := by ring
                    _ = (r0.1 0)⁻¹ * (r0.1 0 * r1 1) := by rw [← h1]
                    _ = ((r0.1 0)⁻¹ * r0.1 0) * r1 1 := by ring
                    _ = r1 1 := by rw [inv_mul_cancel₀ h0, one_mul])
              right_inv := fun _ => rfl }
          rw [Fintype.card_congr eK, ZMod.card]
        · push Not at h0
          have h1 : r0.1 1 ≠ 0 := fun h1 => r0.2 (by ext i; fin_cases i <;> assumption)
          let eK : {r1 : Fin 2 → ZMod q // r0.1 0 * r1 1 - r0.1 1 * r1 0 = 0} ≃ ZMod q :=
            { toFun := fun r1 => r1.1 1
              invFun := fun t => ⟨![0, t], by simp [h0]⟩
              left_inv := fun ⟨r1, hr1⟩ => Subtype.ext (by
                rw [h0, zero_mul, zero_sub, neg_eq_zero] at hr1
                have hr10 : r1 0 = 0 := (mul_eq_zero.mp hr1).resolve_left h1
                ext i; fin_cases i <;> simp [hr10])
              right_inv := fun _ => rfl }
          rw [Fintype.card_congr eK, ZMod.card]
      rw [htot, hker] at hcompl; exact hcompl
    have hNZ_card : Fintype.card NZ = q ^ 2 - 1 := by
      have hcompl := Fintype.card_subtype_compl (fun r0 : Fin 2 → ZMod q => r0 = 0)
      rw [Fintype.card_subtype_eq] at hcompl
      have htot : Fintype.card (Fin 2 → ZMod q) = q ^ 2 := by simp [ZMod.card]
      rw [htot] at hcompl; exact hcompl
    rw [hsum]; simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, hNZ_card]
    have hq1 : 1 ≤ q := hq.one_lt.le
    zify [hq1, show q ≤ q ^ 2 by nlinarith, show 1 ≤ q ^ 2 by nlinarith]
    ring
  rwa [hGL_card] at hdvd_GL

end SolvableMainHelpers

/-! ## Section 3: Joint Strong Induction for Proposition 3.3 and Table 2 -/

private lemma solvable_sylow_table_and_p_ge_5 :
    ∀ n : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = n →
      Group.IsSolvable G → HasPropertyR G →
      (∀ (p : ℕ), p.Prime → p ∣ Nat.card G → ∀ P : Sylow p G, InSolvableSylowTable p P) ∧
      (∀ (p : ℕ), p.Prime → 5 ≤ p → p ∣ Nat.card G →
        ∀ P : Sylow p (G ⧸ corePPrimeSubgroup G p),
          (P : Subgroup (G ⧸ corePPrimeSubgroup G p)).Normal) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard hSolv hR
    -- First prove part 2: for every prime p ≥ 5 dividing |G|, P ∈ Syl_p(G / O_{p'}(G)) is normal!
    have hPart2 : ∀ (p : ℕ), p.Prime → 5 ≤ p → p ∣ Nat.card G →
        ∀ P : Sylow p (G ⧸ corePPrimeSubgroup G p),
          (P : Subgroup (G ⧸ corePPrimeSubgroup G p)).Normal := by
      intro p hp hp5 hdvd P
      by_contra hnn
      have : Fact p.Prime := ⟨hp⟩
      have h32 := lem_3_2_coprime_reduction_proved hSolv hR p hp hdvd
      let X := G ⧸ corePPrimeSubgroup G p
      let N := corePSubgroup X p
      let H := X ⧸ N
      let ΦN : Subgroup X := (frattini N).map N.subtype
      have hΦN_norm : ΦN.Normal := by
        constructor; intro x hx g; rcases hx with ⟨u, hu, rfl⟩
        let φ : MulAut N :=
          { toFun := fun n => ⟨g * n.1 * g⁻¹, (corePSubgroup_normal X p).conj_mem n.1 n.2 g⟩
            invFun := fun n => ⟨g⁻¹ * n.1 * g, by simpa [mul_assoc] using (corePSubgroup_normal X p).conj_mem' n.1 n.2 g⟩
            left_inv := fun n => by ext; simp [mul_assoc]
            right_inv := fun n => by ext; simp [mul_assoc]
            map_mul' := fun a b => by ext; simp [mul_assoc] }
        have hchar : (frattini N).Characteristic := inferInstance
        exact ⟨φ u, (Subgroup.characteristic_iff_map_le.mp hchar φ) ⟨u, hu, rfl⟩, rfl⟩
      let Xbar := X ⧸ ΦN
      let V : Subgroup Xbar := N.map (QuotientGroup.mk' ΦN)
      let d := genRank p N
      have hRX : HasPropertyR X := h32.1
      have hH_faith : ∀ g : X, (∀ n : N, g * n.1 * g⁻¹ * n.1⁻¹ ∈ ΦN) → g ∈ N := h32.2.2.2.1
      have hH_p_d2 : p ∣ Nat.card H ∧ 2 ≤ d := h32.2.2.2.2.2.1 P hnn
      have hp_dvd_H : p ∣ Nat.card H := hH_p_d2.1
      have hd_ge2 : 2 ≤ d := hH_p_d2.2
      have hp_ne2 : p ≠ 2 := by omega
      have hFit := h32.2.2.2.2.2.2.2 hp_dvd_H hp_ne2
      obtain ⟨q, hq_prime, hq_ne_p, hKq, hKnc⟩ := hFit
      have : Fact q.Prime := ⟨hq_prime⟩
      let K : Subgroup H := fittingSubgroup H
      have hK_norm : K.Normal := inferInstance
      have hSolvH : Group.IsSolvable H := inferInstance
      have hRH : HasPropertyR H := lem_2_1_basics_proved.1 N hRX
      have hRXbar : HasPropertyR Xbar := lem_2_1_basics_proved.1 ΦN hRX
      have hFXbar : HasConditionF Xbar := hasConditionF_tfae_proved.1.mpr (fun r hr hdr =>
        (lem_2_2_brauer_proved r hr hdr (Classical.arbitrary _)).2.1
          ((lem_2_1_basics_proved.2.2.mp hRXbar) r hr hdr))
      have hV_norm : V.Normal := normal_map_mk'_main ΦN N
      have hN_p : IsPGroup p N := isPGroup_corePSubgroup p
      -- V ≃* N / Φ(N) is elementary abelian of order p^d!
      let πΦ : N →* V :=
        { toFun := fun n => ⟨QuotientGroup.mk' ΦN n.1, ⟨n.1, n.2, rfl⟩⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
      have hπΦ_surj : Function.Surjective πΦ := by rintro ⟨v, n, hn, rfl⟩; exact ⟨⟨n, hn⟩, rfl⟩
      have hπΦ_ker : πΦ.ker = frattini N := by
        ext ⟨n, hn⟩; rw [MonoidHom.mem_ker, Subtype.ext_iff]
        change (QuotientGroup.mk n : Xbar) = 1 ↔ (⟨n, hn⟩ : N) ∈ frattini N
        rw [QuotientGroup.eq_one_iff]
        constructor
        · rintro ⟨u, hu, heq⟩; exact (Subtype.ext heq : u = ⟨n, hn⟩) ▸ hu
        · intro h; exact ⟨⟨n, hn⟩, h, rfl⟩
      let eVN : (N ⧸ frattini N) ≃* V :=
        (QuotientGroup.quotientMulEquivOfEq hπΦ_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective πΦ hπΦ_surj)
      have hV_p : IsPGroup p V := (hN_p.to_quotient (frattini N)).of_surjective eVN.toMonoidHom eVN.surjective
      have hV_ab : IsMulCommutative V := by
        have hcomm_le : commutator N ≤ frattini N := by
          have := hN_p.isNilpotent
          unfold frattini Order.radical
          apply le_iInf; intro M; apply le_iInf; intro hM
          have hn := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
          have hc := isCyclic_of_prime_card (M.index_eq_card.symm.trans (hN_p.isCoatom_iff_index_eq_prime.mp hM))
          rw [← QuotientGroup.ker_mk' M]
          exact Abelianization.commutator_subset_ker (QuotientGroup.mk' M)
        have hcomm_q : IsMulCommutative (N ⧸ frattini N) :=
          Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcomm_le
        exact ⟨⟨fun a b => by
          obtain ⟨x, rfl⟩ := eVN.surjective a; obtain ⟨y, rfl⟩ := eVN.surjective b
          rw [← map_mul, ← map_mul, hcomm_q.is_comm.comm x y]⟩⟩
      have hV_exp : ∀ v : V, v ^ p = 1 := fun v => by
        obtain ⟨q0, rfl⟩ := eVN.surjective v; rw [← map_pow]
        suffices hq0 : q0 ^ p = 1 by rw [hq0, map_one]
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q0
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        exact power_subgroup_le_frattini hN_p (Subgroup.subset_closure ⟨x, rfl⟩)
      have hV_card : Nat.card V = p ^ d := by
        rw [← Nat.card_congr eVN.toEquiv]
        obtain ⟨k, hk⟩ := (hN_p.to_quotient (frattini N)).exists_card_eq
        have hdk : d = k := by
          dsimp only [d, genRank]; rw [hk, hp.factorization_pow, Finsupp.single_eq_same]
        rw [hdk, hk]
      -- |H| < |G| = n (since |N| ≥ |V| = p^d ≥ p^2 > 1)!
      have hH_card_lt : Nat.card H < n := by
        have hN_ge : 1 < Nat.card N := by
          have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini N)
          rw [Nat.card_congr eVN.toEquiv, hV_card] at hm
          have hp2 : 1 < p ^ d := lt_of_lt_of_le (by have := hp.two_le; rw [pow_one]; omega : 1 < p ^ 1)
            (Nat.pow_le_pow_right hp.pos (by omega))
          have hpos : 0 < Nat.card (frattini N) := Nat.card_pos
          nlinarith
        have hXH := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        have hGX := Subgroup.card_eq_card_quotient_mul_card_subgroup (corePPrimeSubgroup G p)
        have hposH : 0 < Nat.card H := Nat.card_pos
        have hposO : 0 < Nat.card (corePPrimeSubgroup G p) := Nat.card_pos
        have hltX : Nat.card H < Nat.card X := by nlinarith
        have hleG : Nat.card X ≤ Nat.card G := by nlinarith
        omega
      -- Canonical isomorphism Xbar / V ≃* H and faithful action actH : H →* MulAut V!
      let πXV : Xbar →* H :=
        QuotientGroup.lift ΦN (QuotientGroup.mk' N) (fun x hx => by
          rcases hx with ⟨u, _, rfl⟩; exact (QuotientGroup.eq_one_iff u.1).mpr u.2)
      have hπXV_surj : Function.Surjective πXV := fun h => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h; exact ⟨QuotientGroup.mk x, rfl⟩
      have hπXV_ker : πXV.ker = V := by
        ext q0; induction q0 using QuotientGroup.induction_on with
        | H x =>
          change (QuotientGroup.mk x : H) = 1 ↔ (QuotientGroup.mk x : Xbar) ∈ V
          rw [QuotientGroup.eq_one_iff, Subgroup.mem_map]
          constructor
          · intro hx; exact ⟨x, hx, rfl⟩
          · rintro ⟨a, ha, heq⟩
            have hdiff : a⁻¹ * x ∈ ΦN := QuotientGroup.eq.mp heq
            rcases hdiff with ⟨u, _, hu⟩; change u.1 = a⁻¹ * x at hu
            have : x = a * u.1 := by rw [hu]; group
            rw [this]; exact N.mul_mem ha u.2
      let eXbarV_H : (Xbar ⧸ V) ≃* H :=
        (QuotientGroup.quotientMulEquivOfEq hπXV_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective πXV hπXV_surj)
      let actXbar : Xbar →* MulAut V :=
        { toFun := fun g =>
            { toFun := fun v => ⟨g * v.1 * g⁻¹, hV_norm.conj_mem v.1 v.2 g⟩
              invFun := fun v => ⟨g⁻¹ * v.1 * g, by simpa [mul_assoc] using hV_norm.conj_mem' v.1 v.2 g⟩
              left_inv := fun v => Subtype.ext (by group)
              right_inv := fun v => Subtype.ext (by group)
              map_mul' := fun a b => Subtype.ext (by
                change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
          map_one' := by ext v; simp
          map_mul' := fun a b => by
            ext v; change (a * b) * v.1 * (a * b)⁻¹ = a * (b * v.1 * b⁻¹) * a⁻¹
            rw [mul_inv_rev]; simp only [mul_assoc] }
      let actH : H →* MulAut V :=
        (QuotientGroup.lift V actXbar (fun x hx => by
          ext v
          have : (⟨x, hx⟩ : V) * v * (⟨x, hx⟩ : V)⁻¹ = v := by rw [hV_ab.is_comm.comm]; group
          exact congr_arg Subtype.val this)).comp eXbarV_H.symm.toMonoidHom
      have hactH_mk : ∀ (x : X) (v : V),
          (actH (QuotientGroup.mk x : H) v).1 = (QuotientGroup.mk x : Xbar) * v.1 * (QuotientGroup.mk x : Xbar)⁻¹ := fun x v => by
        have he : eXbarV_H (QuotientGroup.mk (QuotientGroup.mk x : Xbar) : Xbar ⧸ V) = (QuotientGroup.mk x : H) := rfl
        rw [← he]; simp only [actH, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]; rfl
      have hactH_inj : Function.Injective actH := by
        rw [injective_iff_map_eq_one]; intro h hh
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h
        rw [QuotientGroup.eq_one_iff]
        apply hH_faith x; intro a
        have h1 := congr_arg Subtype.val (MulEquiv.congr_fun hh ⟨QuotientGroup.mk a.1, ⟨a.1, a.2, rfl⟩⟩)
        rw [hactH_mk] at h1
        change (QuotientGroup.mk (x * a.1 * x⁻¹) : Xbar) = QuotientGroup.mk a.1 at h1
        have h2 : (QuotientGroup.mk (x * a.1 * x⁻¹ * a.1⁻¹) : Xbar) = 1 := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, mul_inv_cancel]
        exact (QuotientGroup.eq_one_iff _).mp h2
      -- Dichotomy on K = fittingSubgroup H:
      rcases noncyclic_pgroup_contains_elem_sq_or_quaternion hq_prime hKq hKnc with ⟨E, ⟨eE⟩⟩ | ⟨rfl, m, hm2, ⟨eQ⟩⟩
      · -- Subcase A: K contains E ≃* C_q^2!
        -- 1. Prime-field constraint gives q ∣ (p - 1)!
        have hPF := lem_3_2_prime_field_proved hFXbar p hp V hV_p hV_ab hV_exp d hV_card
        let E' : Subgroup (Xbar ⧸ V) := (E.map K.subtype).map eXbarV_H.symm.toMonoidHom
        have eE' : E' ≃* Multiplicative (Fin 2 → ZMod q) :=
          (((E.equivMapOfInjective K.subtype Subtype.val_injective).trans
            ((E.map K.subtype).equivMapOfInjective eXbarV_H.symm.toMonoidHom eXbarV_H.symm.injective)).symm).trans eE
        have hE'_faith : ∀ y : Xbar, (QuotientGroup.mk y : Xbar ⧸ V) ∈ E' → (∀ v : V, y * v.1 * y⁻¹ = v.1) → y ∈ V := by
          intro y _ htriv
          have h1 : actH (eXbarV_H (QuotientGroup.mk y)) = 1 := by
            ext v; induction y using QuotientGroup.induction_on with
            | H x => rw [show eXbarV_H (QuotientGroup.mk (QuotientGroup.mk x : Xbar)) = QuotientGroup.mk x from rfl,
              hactH_mk]; exact htriv v
          have h2 : eXbarV_H (QuotientGroup.mk y) = 1 := hactH_inj (h1.trans (map_one actH).symm)
          exact (QuotientGroup.eq_one_iff y).mp (eXbarV_H.injective (h2.trans (map_one eXbarV_H).symm))
        have hq_dvd_pm1 : q ∣ (p - 1) := (hPF.2 q hq_prime hq_ne_p E' ⟨eE'⟩ hE'_faith).1
        -- 2. H has NO subgroup F ≃* C_q^3 (else some v ∈ V \ {1} has stabilizer S ≤ F of order ≥ q^2,
        --    lifting to a noncyclic q-subgroup of C_{Xbar}(v), violating HasLocalConditionF Xbar q)!
        have hNoCube_H : ∀ F : Subgroup H, ¬ Nonempty (F ≃* Multiplicative (Fin 3 → ZMod q)) := by
          rintro F ⟨eF⟩
          obtain ⟨v, hv_ne1, S, hS_ge, hS_fix⟩ := elemAb_cube_has_noncyclic_point_stabilizer
            hq_dvd_pm1 (by omega) hV_ab hV_exp hV_card actH F eF
          have hS_nc : ¬ IsCyclic S := by
            intro hScyc
            have hS_exp : ∀ s : S, s ^ q = 1 := fun s => Subtype.ext (by
              apply eF.injective; rw [Subgroup.coe_pow, map_pow, Subgroup.coe_one, map_one]
              apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]
              ext i; simp [nsmul_eq_mul])
            obtain ⟨s0, hs0⟩ := IsCyclic.exists_generator (α := S)
            have hord : orderOf s0 ∣ q := orderOf_dvd_of_pow_eq_one (hS_exp s0)
            rw [orderOf_eq_card_of_forall_mem_zpowers hs0] at hord
            have hle : Nat.card S ≤ q := Nat.le_of_dvd hq_prime.pos hord
            have : q ^ 2 ≤ q := hS_ge.trans hle
            have := hq_prime.two_le; nlinarith
          let SH : Subgroup H := S.map F.subtype
          have eSH : S ≃* SH := S.equivMapOfInjective F.subtype Subtype.val_injective
          have hSH_p : IsPGroup q SH := by
            have hFp : IsPGroup q F := IsPGroup.of_card (n := 3) (by
              rw [Nat.card_congr eF.toEquiv, Nat.card_eq_fintype_card]; simp [ZMod.card])
            exact (hFp.of_injective S.subtype Subtype.val_injective).of_surjective eSH.toMonoidHom eSH.surjective
          have hSH_nc : ¬ IsCyclic SH := fun hc => hS_nc (isCyclic_of_surjective eSH.symm.toMonoidHom eSH.symm.surjective)
          -- Lift SH to a Sylow q-subgroup Stilde of preimage of SH in Xbar!
          let preS : Subgroup Xbar := (SH.map eXbarV_H.symm.toMonoidHom).comap (QuotientGroup.mk' V)
          obtain ⟨Stilde⟩ := (inferInstance : Nonempty (Sylow q preS))
          obtain ⟨ks, hSH_card⟩ := hSH_p.exists_card_eq
          have hpreS_card : Nat.card preS = p ^ d * q ^ ks := by
            let f : preS →* SH :=
              { toFun := fun y => ⟨eXbarV_H (QuotientGroup.mk y.1), by
                  rcases y.2 with ⟨s, hs, heq⟩
                  have h1 : eXbarV_H (QuotientGroup.mk y.1) = s := by
                    change eXbarV_H (QuotientGroup.mk' V y.1) = s
                    rw [← heq]; exact eXbarV_H.apply_symm_apply s
                  exact h1 ▸ hs⟩
                map_one' := Subtype.ext (by simp)
                map_mul' := fun a b => Subtype.ext (by simp) }
            have hf_surj : Function.Surjective f := fun ⟨s, hs⟩ => by
              obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (eXbarV_H.symm s)
              refine ⟨⟨y, ⟨s, hs, hy.symm⟩⟩, Subtype.ext (by
                change eXbarV_H (QuotientGroup.mk y) = s; rw [hy, eXbarV_H.apply_symm_apply])⟩
            have hf_ker : Nat.card f.ker = p ^ d := by
              refine (Nat.card_congr
                { toFun := fun ⟨⟨y, _⟩, hy⟩ => ⟨y, (QuotientGroup.eq_one_iff y).mp
                    (eXbarV_H.injective ((congr_arg Subtype.val hy).trans (map_one eXbarV_H).symm))⟩
                  invFun := fun ⟨y, hy⟩ => ⟨⟨y, by
                    change QuotientGroup.mk' V y ∈ SH.map eXbarV_H.symm.toMonoidHom
                    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).mpr hy]; exact Subgroup.one_mem _⟩,
                    Subtype.ext (by change eXbarV_H (QuotientGroup.mk y) = 1; rw [(QuotientGroup.eq_one_iff y).mpr hy, map_one])⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }).trans hV_card
            have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
            rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv,
              hSH_card, hf_ker, mul_comm] at hm
            exact hm
          have hSt_card : Nat.card Stilde = q ^ ks := by
            have h1 := Stilde.card_eq_multiplicity; change Nat.card Stilde = pPart q (Nat.card preS) at h1
            rw [h1, hpreS_card]; unfold pPart
            rw [Nat.factorization_mul (pow_ne_zero d hp.ne_zero) (pow_ne_zero ks hq_prime.ne_zero),
              Finsupp.add_apply, hp.factorization_pow, hq_prime.factorization_pow,
              Finsupp.single_eq_of_ne hq_ne_p, Finsupp.single_eq_same, zero_add]
          let projS : Stilde →* SH :=
            { toFun := fun u => ⟨eXbarV_H (QuotientGroup.mk u.1.1), by
                rcases u.1.2 with ⟨s, hs, heq⟩
                have h1 : eXbarV_H (QuotientGroup.mk u.1.1) = s := by
                  change eXbarV_H (QuotientGroup.mk' V u.1.1) = s
                  rw [← heq]; exact eXbarV_H.apply_symm_apply s
                exact h1 ▸ hs⟩
              map_one' := Subtype.ext (by simp)
              map_mul' := fun a b => Subtype.ext (by simp) }
          have hprojS_inj : Function.Injective projS := by
            rw [injective_iff_map_eq_one]; intro u hu
            have huV : u.1.1 ∈ V := (QuotientGroup.eq_one_iff u.1.1).mp
              (eXbarV_H.injective ((congr_arg Subtype.val hu).trans (map_one eXbarV_H).symm))
            have hup : u ^ p = 1 := Subtype.ext (Subtype.ext (by
              change u.1.1 ^ p = 1; exact congr_arg Subtype.val (hV_exp ⟨u.1.1, huV⟩)))
            obtain ⟨r, hr⟩ := Stilde.isPGroup'.exists_orderOf_eq_pow u
            have hdvd : q ^ r ∣ p := hr ▸ orderOf_dvd_of_pow_eq_one hup
            have hr0 : r = 0 := by
              by_contra hne
              exact hq_ne_p ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp ((dvd_pow_self q hne).trans hdvd))
            rw [hr0, pow_zero] at hr; exact orderOf_eq_one_iff.mp hr
          have hprojS_bij := bijective_of_injective_of_card_eq hprojS_inj (hSt_card.trans hSH_card.symm)
          have hSt_nc : ¬ IsCyclic Stilde := fun hc => hSH_nc (isCyclic_of_surjective projS hprojS_bij.2)
          have hSt_comm : ∀ u : Stilde, u.1.1 * v.1 = v.1 * u.1.1 := fun u => by
            obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective u.1.1
            have hxSH : (QuotientGroup.mk x : H) ∈ SH := by
              rcases u.1.2 with ⟨s, hs, heq⟩
              have h1 : (QuotientGroup.mk x : H) = s := by
                change eXbarV_H (QuotientGroup.mk' V (QuotientGroup.mk x : Xbar)) = s
                rw [hx, ← heq]; exact eXbarV_H.apply_symm_apply s
              exact h1 ▸ hs
            rcases hxSH with ⟨s, hs, hxs⟩
            have hfix := congr_arg Subtype.val (hS_fix ⟨s, hs⟩)
            change (actH s.1 v).1 = v.1 at hfix
            change s.1 = (QuotientGroup.mk x : H) at hxs
            rw [hxs, hactH_mk, hx] at hfix
            calc u.1.1 * v.1 = (u.1.1 * v.1 * u.1.1⁻¹) * u.1.1 := by group
              _ = v.1 * u.1.1 := by rw [hfix]
          let C := Subgroup.centralizer ({v.1} : Set Xbar)
          let embC : Stilde →* C :=
            { toFun := fun u => ⟨u.1.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
                rw [Set.mem_singleton_iff] at hw; subst hw; exact (hSt_comm u).symm⟩
              map_one' := Subtype.ext rfl
              map_mul' := fun _ _ => Subtype.ext rfl }
          have hembC_inj : Function.Injective embC := fun a b h =>
            Subtype.ext (Subtype.ext (congr_arg (Subtype.val : C → Xbar) h))
          have hImg_p : IsPGroup q embC.range :=
            Stilde.isPGroup'.of_surjective embC.rangeRestrict embC.rangeRestrict_surjective
          obtain ⟨Qq, hQq⟩ := hImg_p.exists_le_sylow
          have hloc_q : HasLocalConditionF Xbar q := hasConditionF_tfae_proved.1.mp hFXbar q hq_prime (by
            have hq_dvd_S : q ∣ Nat.card SH := by
              rw [← Nat.card_congr eSH.toEquiv]
              obtain ⟨r, hr⟩ := (hSH_p.of_injective eSH.toMonoidHom eSH.injective).exists_card_eq
              rw [hr] at hS_ge ⊢
              have hr1 : 1 ≤ r := by
                by_contra h0; push Not at h0
                have : r = 0 := by omega
                rw [this, pow_zero] at hS_ge; have := hq_prime.two_le; nlinarith
              exact dvd_pow_self q (by omega)
            rw [hSH_card] at hq_dvd_S
            exact hq_dvd_S.trans ((dvd_mul_left _ _).trans (hpreS_card ▸ Subgroup.card_subgroup_dvd_card preS)))
          have hv_ne1' : v.1 ≠ 1 := fun h => hv_ne1 (Subtype.ext h)
          have hv_cop_q : Nat.Coprime (orderOf v.1) q := by
            have hop : orderOf v.1 = p := orderOf_eq_prime (congr_arg Subtype.val (hV_exp v)) hv_ne1'
            rw [hop]; exact (Nat.coprime_primes hp hq_prime).mpr hq_ne_p.symm
          have hQq_cyc : IsCyclic Qq := hloc_q v.1 hv_ne1' hv_cop_q Qq
          have hSt_cyc : IsCyclic Stilde := by
            let f : Stilde →* Qq :=
              { toFun := fun u => ⟨embC u, hQq ⟨u, rfl⟩⟩
                map_one' := Subtype.ext (map_one embC)
                map_mul' := fun a b => Subtype.ext (map_mul embC a b) }
            have hf_inj : Function.Injective f := fun a b h => hembC_inj (congr_arg Subtype.val h)
            let eImg : Stilde ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
              ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
            exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective
          exact hSt_nc hSt_cyc
        -- 3. Apply IH to H (|H| < n) at prime q!
        obtain ⟨QH, hK_le_QH⟩ := hKq.exists_le_sylow
        have hq_dvd_H : q ∣ Nat.card H := by
          obtain ⟨r, hr⟩ := hKq.exists_card_eq
          have hr1 : 1 ≤ r := by
            by_contra h0; push Not at h0
            have : r = 0 := by omega
            rw [this, pow_zero] at hr
            have : Subsingleton K := (Nat.card_eq_one_iff_unique.mp hr).1
            exact hKnc inferInstance
          exact (dvd_pow_self q (by omega)).trans (hr ▸ Subgroup.card_subgroup_dvd_card K)
        have hQH_tab : InSolvableSylowTable q QH := (ih (Nat.card H) hH_card_lt H rfl hSolvH hRH).1 q hq_prime hq_dvd_H QH
        have hNoCube_QH : ∀ F : Subgroup QH, ¬ Nonempty (F ≃* Multiplicative (Fin 3 → ZMod q)) := by
          rintro F ⟨eF⟩
          exact hNoCube_H (F.map (QH : Subgroup H).subtype)
            ⟨(F.equivMapOfInjective (QH : Subgroup H).subtype Subtype.val_injective).symm.trans eF⟩
        let K_in_QH : Subgroup QH := K.subgroupOf (QH : Subgroup H)
        have eKQH : K ≃* K_in_QH :=
          { toFun := fun k => ⟨⟨k.1, hK_le_QH k.2⟩, k.2⟩
            invFun := fun k => ⟨k.1.1, k.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl }
        have hKQH_nc : ¬ IsCyclic K_in_QH := fun hc => hKnc (isCyclic_of_surjective eKQH.symm.toMonoidHom eKQH.symm.surjective)
        have hKfrat_card_QH : Nat.card (K_in_QH ⧸ frattini K_in_QH) = q ^ 2 :=
          card_quot_frattini_eq_sq_of_table QH hQH_tab hNoCube_QH K_in_QH hKQH_nc
        have hKfrat_card : Nat.card (K ⧸ frattini K) = q ^ 2 := by
          have eFrat : (K ⧸ frattini K) ≃* (K_in_QH ⧸ frattini K_in_QH) := by
            have hmap : (frattini K).map eKQH.toMonoidHom = frattini K_in_QH := by
              -- Transfer frattini across MulEquiv eKQH!
              unfold frattini Order.radical
              ext y; simp only [Subgroup.mem_map, Subgroup.mem_iInf]
              constructor
              · rintro ⟨x, hx, rfl⟩ M hM
                have hM' : IsCoatom (M.comap eKQH.toMonoidHom) := by
                  refine ⟨fun htop => hM.1 (by
                    ext z; simp only [Subgroup.mem_top, iff_true]
                    have := htop ▸ Subgroup.mem_top (eKQH.symm z); simpa using this), fun L hL => ?_⟩
                  have hlt : M < L.map eKQH.toMonoidHom := lt_of_le_of_ne
                    (fun z hz => ⟨eKQH.symm z, le_of_lt hL (by simpa using hz), eKQH.apply_symm_apply z⟩)
                    (fun heq => ne_of_lt hL (by
                      ext a; simp only [Subgroup.mem_comap, heq, Subgroup.mem_map]
                      exact ⟨by rintro ⟨b, hb, hba⟩; exact eKQH.injective hba ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩))
                  have htop := hM.2 _ hlt
                  ext a; simp only [Subgroup.mem_top, iff_true]
                  rcases (htop ▸ Subgroup.mem_top (eKQH a) : eKQH a ∈ L.map eKQH.toMonoidHom) with ⟨b, hb, hba⟩
                  exact eKQH.injective hba ▸ hb
                exact hx _ hM'
              · intro hy
                refine ⟨eKQH.symm y, fun M hM => ?_, eKQH.apply_symm_apply y⟩
                have hM' : IsCoatom (M.map eKQH.toMonoidHom) := by
                  refine ⟨fun htop => hM.1 (by
                    ext a; simp only [Subgroup.mem_top, iff_true]
                    rcases (htop ▸ Subgroup.mem_top (eKQH a) : eKQH a ∈ M.map eKQH.toMonoidHom) with ⟨b, hb, hba⟩
                    exact eKQH.injective hba ▸ hb), fun L hL => ?_⟩
                  have hlt : M < L.comap eKQH.toMonoidHom := lt_of_le_of_ne
                    (fun a ha => le_of_lt hL ⟨a, ha, rfl⟩)
                    (fun heq => ne_of_lt hL (by
                      ext z; simp only [Subgroup.mem_map]
                      exact ⟨by rintro ⟨a, ha, haz⟩; exact haz ▸ le_of_lt hL ⟨a, ha, rfl⟩,
                        fun hz => ⟨eKQH.symm z, heq ▸ (by simpa using hz), eKQH.apply_symm_apply z⟩⟩))
                  have htop := hM.2 _ hlt
                  ext z; simp only [Subgroup.mem_top, iff_true]
                  have := htop ▸ Subgroup.mem_top (eKQH.symm z)
                  simpa using this
                rcases hy _ hM' with ⟨a, ha, hay⟩
                exact (eKQH.injective (hay.trans (eKQH.apply_symm_apply y).symm)) ▸ ha
            exact QuotientGroup.congr (frattini K) (frattini K_in_QH) eKQH hmap
          rw [Nat.card_congr eFrat.toEquiv, hKfrat_card_QH]
        -- 4. Pick h_p ∈ H of order p; conjugation on K induces an automorphism of K / Φ(K) ≃* C_q^2 of order p!
        obtain ⟨hp_elt, hhp_ord⟩ := exists_prime_orderOf_dvd_card' p hp_dvd_H
        have hhp_pow : hp_elt ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hhp_ord)
        let αK : MulAut K :=
          { toFun := fun k => ⟨hp_elt * k.1 * hp_elt⁻¹, hK_norm.conj_mem k.1 k.2 hp_elt⟩
            invFun := fun k => ⟨hp_elt⁻¹ * k.1 * hp_elt, by simpa [mul_assoc] using hK_norm.conj_mem' k.1 k.2 hp_elt⟩
            left_inv := fun k => Subtype.ext (by group)
            right_inv := fun k => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by
              change hp_elt * (a.1 * b.1) * hp_elt⁻¹ = (hp_elt * a.1 * hp_elt⁻¹) * (hp_elt * b.1 * hp_elt⁻¹); group) }
        have hαK_pow : αK ^ p = 1 := by
          have hpow : ∀ r : ℕ, ∀ k : K, ((αK ^ r) k).1 = hp_elt ^ r * k.1 * (hp_elt ^ r)⁻¹ := fun r => by
            induction r with
            | zero => intro k; simp
            | succ r ihr =>
              intro k
              calc ((αK ^ (r + 1)) k).1 = hp_elt * ((αK ^ r) k).1 * hp_elt⁻¹ := by rw [pow_succ', MulAut.mul_apply]; rfl
                _ = hp_elt * (hp_elt ^ r * k.1 * (hp_elt ^ r)⁻¹) * hp_elt⁻¹ := by rw [ihr k]
                _ = hp_elt ^ (r + 1) * k.1 * (hp_elt ^ (r + 1))⁻¹ := by
                    rw [pow_succ', show (hp_elt * hp_elt ^ r)⁻¹ = (hp_elt ^ r)⁻¹ * hp_elt⁻¹ from mul_inv_rev hp_elt (hp_elt ^ r)]
                    simp only [mul_assoc]
          ext k; exact (hpow p k).trans (by rw [hhp_pow]; simp)
        have hαK_ne1 : αK ≠ 1 := fun h1 => by
          have hcent : hp_elt ∈ Subgroup.centralizer (K : Set H) := Subgroup.mem_centralizer_iff.mpr fun k hk => by
            have := congr_arg Subtype.val (MulEquiv.congr_fun h1 ⟨k, hk⟩)
            change hp_elt * k * hp_elt⁻¹ = k at this
            calc k * hp_elt = (hp_elt * k * hp_elt⁻¹) * hp_elt := by rw [this]
              _ = hp_elt * k := by group
          have hhp_K : hp_elt ∈ K := centralizer_fittingSubgroup_le_of_isSolvable hSolvH hcent
          obtain ⟨r, hr⟩ := hKq.exists_orderOf_eq_pow ⟨hp_elt, hhp_K⟩
          have ho : orderOf hp_elt = q ^ r := (orderOf_injective K.subtype Subtype.val_injective ⟨hp_elt, hhp_K⟩).trans hr
          rw [hhp_ord] at ho
          exact hq_ne_p ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (by
            have hr1 : 1 ≤ r := by
              by_contra h0; push Not at h0; have : r = 0 := by omega
              rw [this, pow_zero] at ho; exact hp.ne_one ho
            exact (dvd_pow_self q (by omega)).trans (dvd_of_eq ho.symm)))
        -- Induce αbar : MulAut (K / Φ(K)); by burnside_coprime_aut_frattini, αbar ≠ 1 and αbar ^ p = 1!
        let αbar : MulAut (K ⧸ frattini K) :=
          let hchar : (frattini K).Characteristic := inferInstance
          let f : (K ⧸ frattini K) →* (K ⧸ frattini K) :=
            QuotientGroup.lift (frattini K) ((QuotientGroup.mk' (frattini K)).comp αK.toMonoidHom)
              (fun k hk => (QuotientGroup.eq_one_iff _).mpr ((Subgroup.characteristic_iff_le_comap.mp hchar αK) hk))
          let g : (K ⧸ frattini K) →* (K ⧸ frattini K) :=
            QuotientGroup.lift (frattini K) ((QuotientGroup.mk' (frattini K)).comp αK.symm.toMonoidHom)
              (fun k hk => (QuotientGroup.eq_one_iff _).mpr ((Subgroup.characteristic_iff_le_comap.mp hchar αK.symm) hk))
          { toFun := f
            invFun := g
            left_inv := fun x => by
              induction x using QuotientGroup.induction_on with
              | H k => change QuotientGroup.mk (αK.symm (αK k)) = QuotientGroup.mk k; simp
            right_inv := fun x => by
              induction x using QuotientGroup.induction_on with
              | H k => change QuotientGroup.mk (αK (αK.symm k)) = QuotientGroup.mk k; simp
            map_mul' := map_mul f }
        have hαbar_pow : αbar ^ p = 1 := by
          have hpow : ∀ r : ℕ, ∀ k : K, (αbar ^ r) (QuotientGroup.mk k) = QuotientGroup.mk ((αK ^ r) k) := fun r => by
            induction r with
            | zero => intro k; simp
            | succ r ihr => intro k; rw [pow_succ', MulAut.mul_apply, pow_succ', MulAut.mul_apply, ihr]; rfl
          apply MulEquiv.ext; intro x
          induction x using QuotientGroup.induction_on with
          | H k => rw [hpow p k, hαK_pow, MulAut.one_apply, MulAut.one_apply]
        have hαbar_ne1 : αbar ≠ 1 := fun h1 => hαK_ne1 (burnside_coprime_aut_frattini hq_ne_p.symm hKq αK hαK_pow fun k => by
          have hk := MulEquiv.congr_fun h1 (QuotientGroup.mk k)
          change (QuotientGroup.mk (αK k) : K ⧸ frattini K) = QuotientGroup.mk k at hk
          have : k⁻¹ * αK k ∈ frattini K := QuotientGroup.eq.mp hk.symm
          have hnorm : (frattini K).Normal := inferInstance
          have := hnorm.conj_mem (k⁻¹ * αK k) this k
          simpa [mul_assoc] using this)
        have hαbar_ord : orderOf αbar = p := orderOf_eq_prime hαbar_pow hαbar_ne1
        have hp_dvd_Aut : p ∣ Nat.card (MulAut (K ⧸ frattini K)) := by
          let _ : Fintype (MulAut (K ⧸ frattini K)) := Fintype.ofFinite _
          have hdvd : orderOf αbar ∣ Nat.card (MulAut (K ⧸ frattini K)) := by
            rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
          rwa [hαbar_ord] at hdvd
        -- Identify K / Φ(K) ≃* C_q^2!
        have hKF_ab : IsMulCommutative (K ⧸ frattini K) := by
          have hcomm_le : commutator K ≤ frattini K := by
            have := hKq.isNilpotent
            unfold frattini Order.radical
            apply le_iInf; intro M; apply le_iInf; intro hM
            have hn := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
            have hc := isCyclic_of_prime_card (M.index_eq_card.symm.trans (hKq.isCoatom_iff_index_eq_prime.mp hM))
            rw [← QuotientGroup.ker_mk' M]
            exact Abelianization.commutator_subset_ker (QuotientGroup.mk' M)
          exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcomm_le
        have hKF_exp : ∀ x : K ⧸ frattini K, x ^ q = 1 := fun x => by
          obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
          rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
          exact power_subgroup_le_frattini hKq (Subgroup.subset_closure ⟨k, rfl⟩)
        obtain ⟨eKF⟩ := elemAb_iso_fin_35 q 2 hKF_ab hKF_exp hKfrat_card
        have hcard_Aut_eq : Nat.card (MulAut (K ⧸ frattini K)) =
            Nat.card (MulAut (Multiplicative (Fin 2 → ZMod q))) :=
          Nat.card_congr
            { toFun := fun φ => eKF.symm.trans (φ.trans eKF)
              invFun := fun ψ => eKF.trans (ψ.trans eKF.symm)
              left_inv := fun φ => by ext x; simp
              right_inv := fun ψ => by ext x; simp }
        rw [hcard_Aut_eq] at hp_dvd_Aut
        have hp_dvd_prod : p ∣ q * (q - 1) ^ 2 * (q + 1) := hp_dvd_Aut.trans (card_mulAut_elemAb_sq_dvd q)
        -- Contradiction: since q ∣ (p - 1) and p ≥ 5 is odd, q + 1 < p!
        have hq_add1_lt_p : q + 1 < p := by
          by_cases hq2 : q = 2
          · omega
          · have h2_dvd : 2 ∣ (p - 1) := by
              have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne2
              omega
            have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_prime).mpr (Ne.symm hq2)
            have h2q_dvd : 2 * q ∣ (p - 1) := hcop2q.mul_dvd_of_dvd_of_dvd h2_dvd hq_dvd_pm1
            have h2q_le : 2 * q ≤ p - 1 := Nat.le_of_dvd (by omega) h2q_dvd
            have := hq_prime.two_le; omega
        rcases hp.dvd_mul.mp hp_dvd_prod with h1 | h3
        · rcases hp.dvd_mul.mp h1 with hq_div | hqm1
          · exact absurd (Nat.le_of_dvd hq_prime.pos hq_div) (by omega)
          · exact absurd (Nat.le_of_dvd (by have := hq_prime.two_le; omega) (hp.dvd_of_dvd_pow hqm1)) (by omega)
        · exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)
      · -- Subcase B: K ≃* Q_{2^m} (m ≥ 2) -> pick h_p ∈ H of order p ≥ 5; acts nontrivially on K, contradicting quaternion_odd_aut_forces_Q8!
        obtain ⟨hp_elt, hhp_ord⟩ := exists_prime_orderOf_dvd_card' p hp_dvd_H
        have hhp_pow : hp_elt ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hhp_ord)
        let αK : MulAut K :=
          { toFun := fun k => ⟨hp_elt * k.1 * hp_elt⁻¹, hK_norm.conj_mem k.1 k.2 hp_elt⟩
            invFun := fun k => ⟨hp_elt⁻¹ * k.1 * hp_elt, by simpa [mul_assoc] using hK_norm.conj_mem' k.1 k.2 hp_elt⟩
            left_inv := fun k => Subtype.ext (by group)
            right_inv := fun k => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by
              change hp_elt * (a.1 * b.1) * hp_elt⁻¹ = (hp_elt * a.1 * hp_elt⁻¹) * (hp_elt * b.1 * hp_elt⁻¹); group) }
        have hαK_pow : αK ^ p = 1 := by
          have hpow : ∀ r : ℕ, ∀ k : K, ((αK ^ r) k).1 = hp_elt ^ r * k.1 * (hp_elt ^ r)⁻¹ := fun r => by
            induction r with
            | zero => intro k; simp
            | succ r ihr =>
              intro k
              calc ((αK ^ (r + 1)) k).1 = hp_elt * ((αK ^ r) k).1 * hp_elt⁻¹ := by rw [pow_succ', MulAut.mul_apply]; rfl
                _ = hp_elt * (hp_elt ^ r * k.1 * (hp_elt ^ r)⁻¹) * hp_elt⁻¹ := by rw [ihr k]
                _ = hp_elt ^ (r + 1) * k.1 * (hp_elt ^ (r + 1))⁻¹ := by
                    rw [pow_succ', show (hp_elt * hp_elt ^ r)⁻¹ = (hp_elt ^ r)⁻¹ * hp_elt⁻¹ from mul_inv_rev hp_elt (hp_elt ^ r)]
                    simp only [mul_assoc]
          ext k; exact (hpow p k).trans (by rw [hhp_pow]; simp)
        have hαK_ne1 : αK ≠ 1 := fun h1 => by
          have hcent : hp_elt ∈ Subgroup.centralizer (K : Set H) := Subgroup.mem_centralizer_iff.mpr fun k hk => by
            have := congr_arg Subtype.val (MulEquiv.congr_fun h1 ⟨k, hk⟩)
            change hp_elt * k * hp_elt⁻¹ = k at this
            calc k * hp_elt = (hp_elt * k * hp_elt⁻¹) * hp_elt := by rw [this]
              _ = hp_elt * k := by group
          have hhp_K : hp_elt ∈ K := centralizer_fittingSubgroup_le_of_isSolvable hSolvH hcent
          obtain ⟨r, hr⟩ := hKq.exists_orderOf_eq_pow ⟨hp_elt, hhp_K⟩
          have ho : orderOf hp_elt = 2 ^ r := (orderOf_injective K.subtype Subtype.val_injective ⟨hp_elt, hhp_K⟩).trans hr
          rw [hhp_ord] at ho
          have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (dvd_of_eq ho)
          have hle2 := Nat.le_of_dvd (by decide) hp_dvd2
          omega
        have hp_eq3 : p = 3 := (quaternion_odd_aut_forces_Q8 hm2 hp hp_ne2 eQ αK hαK_ne1 hαK_pow).1
        omega
    -- Second prove part 1: every Sylow p-subgroup of G lies in Table 2!
    refine ⟨?_, hPart2⟩
    intro p hp hdvd P
    have : Fact p.Prime := ⟨hp⟩
    have h32 := lem_3_2_coprime_reduction_proved hSolv hR p hp hdvd
    let X := G ⧸ corePPrimeSubgroup G p
    obtain ⟨PX⟩ := (inferInstance : Nonempty (Sylow p X))
    rw [h32.2.1 P PX]
    by_cases hNorm : (PX : Subgroup X).Normal
    · exact prop_3_1_normal_sylow_proved p hp h32.1 PX hNorm
    · -- Nonnormal Sylow p in X: case split on p = 2, p = 3, p ≥ 5!
      by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨hIso, _, _, _⟩ := prop_3_5_p_eq_2_proved G hSolv hR PX hNorm
        rcases hIso with h | h | h
        · obtain ⟨e⟩ := h
          obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 2 (Equiv.Perm (Fin 4))))
          exact inSolvableSylowTable_of_mulEquiv e PX Q
            (inSolvableSylowTable_S4 2 Nat.prime_two (by rw [card_S4]; decide) Q)
        · obtain ⟨e⟩ := h
          obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))))
          exact inSolvableSylowTable_of_mulEquiv e PX Q
            (inSolvableSylowTable_GL2_3 2 Nat.prime_two (by rw [card_GL2_3]; decide) Q)
        · obtain ⟨e⟩ := h
          obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 2 (TwoMinusPGL2 3)))
          exact inSolvableSylowTable_of_mulEquiv e PX Q
            (inSolvableSylowTable_TwoMinusPGL2_3 2 Nat.prime_two (by rw [card_TwoMinusPGL2_3]; decide) Q)
      · by_cases hp3 : p = 3
        · subst hp3
          obtain ⟨⟨e⟩, _⟩ := prop_3_4_p_eq_3_proved G hSolv hR PX hNorm
          obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 3 AGL2_3))
          exact inSolvableSylowTable_of_mulEquiv e PX Q
            (inSolvableSylowTable_AGL2_3 3 Nat.prime_three (by rw [card_AGL2_3]; decide) Q)
        · have hp5 : 5 ≤ p := by
            have h2 := hp.two_le
            by_contra hlt
            have hp4 : p = 4 := by omega
            subst hp4; exact absurd hp (by decide)
          exact absurd (hPart2 p hp hp5 hdvd PX) hNorm

/-- **Proposition 3.3** (Odd `p ≥ 5`: `P` is always normal in `X = G / O_{p'}(G)`; exact signature
matching `Rukolaine.Paper.prop_3_3_p_ge_5`). -/
theorem prop_3_3_p_ge_5_proved (G : Type) [Group G] [Finite G]
    (hSolv : Group.IsSolvable G) (hR : HasPropertyR G)
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hdvd : p ∣ Nat.card G) :
    ∀ P : Sylow p (G ⧸ corePPrimeSubgroup G p),
      (P : Subgroup (G ⧸ corePPrimeSubgroup G p)).Normal :=
  (solvable_sylow_table_and_p_ge_5 (Nat.card G) G rfl hSolv hR).2 p hp hp5 hdvd

/-! ## Section 4: Helpers for Theorem 1.2 (b) — Recursive Five-Base Construction -/

section Theorem12Helpers

/-- Every nontrivial finite solvable group `B` whose Sylow subgroups are all cyclic has a
nontrivial characteristic Sylow `r`-subgroup (namely, for the largest prime `r ∣ |B|`,
`Syl_r(B)` lies inside `F(B)` and is therefore unique and characteristic!). -/
private lemma exists_char_sylow_of_solvable_all_sylow_cyclic {B : Type*} [Group B] [Finite B]
    (hB_solv : Group.IsSolvable B) (hB_nt : Nontrivial B)
    (hAllCyc : ∀ (q : ℕ) [Fact q.Prime] (Q : Sylow q B), IsCyclic Q) :
    ∃ (r : ℕ) (_ : Fact r.Prime) (R : Sylow r B),
      (R : Subgroup B).Characteristic ∧ (R : Subgroup B) ≠ ⊥ := by
  -- Pick the largest prime r dividing Nat.card B!
  have hcard_gt1 : 1 < Nat.card B := Finite.one_lt_card_iff_nontrivial.mpr hB_nt
  let primes : Finset ℕ := (Nat.card B).primeFactors
  have hprimes_ne : primes.Nonempty := by
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card B ≠ 1)
    exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqd, Nat.card_pos.ne'⟩⟩
  let r := primes.max' hprimes_ne
  have hr_mem : r ∈ primes := Finset.max'_mem primes hprimes_ne
  have hr_prime : r.Prime := (Nat.mem_primeFactors.mp hr_mem).1
  have hr_dvd : r ∣ Nat.card B := (Nat.mem_primeFactors.mp hr_mem).2.1
  have hr_max : ∀ q : ℕ, q.Prime → q ∣ Nat.card B → q ≤ r := fun q hq hqd =>
    Finset.le_max' primes q (Nat.mem_primeFactors.mpr ⟨hq, hqd, Nat.card_pos.ne'⟩)
  have : Fact r.Prime := ⟨hr_prime⟩
  obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow r B))
  -- F := fittingSubgroup B is nilpotent with all Sylows cyclic, hence cyclic!
  let F := fittingSubgroup B
  have hF_nilp : Group.IsNilpotent F := isNilpotent_fittingSubgroup
  have hF_cyc : IsCyclic F := isCyclic_of_nilpotent_sylows_cyclic hF_nilp (fun q hq Q => by
    obtain ⟨QB, hQ_le⟩ := (Q.isPGroup'.of_surjective (Q.equivMapOfInjective F.subtype Subtype.val_injective).toMonoidHom
      (Q.equivMapOfInjective F.subtype Subtype.val_injective).surjective).exists_le_sylow
    have hQB_cyc : IsCyclic QB := hAllCyc q QB
    have hQ_map_cyc : IsCyclic ((Q : Subgroup F).map F.subtype) := isCyclic_of_le_main hQ_le hQB_cyc
    exact isCyclic_of_surjective (Q.equivMapOfInjective F.subtype Subtype.val_injective).symm.toMonoidHom
      (Q.equivMapOfInjective F.subtype Subtype.val_injective).symm.surjective)
  -- Show R centralizes F (hence R ≤ C_B(F) ≤ F)!
  have hR_le_F : (R : Subgroup B) ≤ F := by
    intro x hxR
    apply centralizer_fittingSubgroup_le_of_isSolvable hB_solv
    rw [Subgroup.mem_centralizer_iff]
    -- Show x commutes with every generator of F, i.e., with every Sylow q-subgroup of F!
    -- Even simpler: by strong induction on orderOf y (for y ∈ F), show y * x = x * y,
    -- splitting y into prime-power components!
    intro y hyF
    have hcomm_prime_pow : ∀ (q : ℕ) [Fact q.Prime] (z : F), IsPGroup q (Subgroup.zpowers z) →
        z.1 * x = x * z.1 := by
      intro q hq z hzp
      have hq_prime : q.Prime := Fact.out
      obtain ⟨Q, hQ_le⟩ := hzp.exists_le_sylow
      by_cases hqr : q = r
      · subst hqr
        -- Q is a normal r-subgroup of B (characteristic in F ◁ B!), hence Q ≤ R!
        -- Since R is cyclic (abelian), x commutes with z.1!
        let QB : Subgroup B := (Q : Subgroup F).map F.subtype
        have hQ_norm_F : (Q : Subgroup F).Normal := sylow_normal_of_isNilpotent_main hF_nilp Q
        have hQB_p : IsPGroup r QB :=
          Q.isPGroup'.of_surjective (Q.equivMapOfInjective F.subtype Subtype.val_injective).toMonoidHom
            (Q.equivMapOfInjective F.subtype Subtype.val_injective).surjective
        have hQB_norm : QB.Normal := by
          constructor; intro a ha g
          rcases ha with ⟨u, hu, rfl⟩
          -- Q is the UNIQUE Sylow r-subgroup of F (since Q ◁ F)!
          have hgu_F : g * u.1 * g⁻¹ ∈ F := (fittingSubgroup_normal B).conj_mem u.1 u.2 g
          let φ : MulAut F :=
            { toFun := fun f => ⟨g * f.1 * g⁻¹, (fittingSubgroup_normal B).conj_mem f.1 f.2 g⟩
              invFun := fun f => ⟨g⁻¹ * f.1 * g, by simpa [mul_assoc] using (fittingSubgroup_normal B).conj_mem' f.1 f.2 g⟩
              left_inv := fun f => Subtype.ext (by group)
              right_inv := fun f => Subtype.ext (by group)
              map_mul' := fun a b => Subtype.ext (by
                change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
          have hQ_img_p : IsPGroup r ((Q : Subgroup F).map φ.toMonoidHom) :=
            Q.isPGroup'.of_surjective (Q.equivMapOfInjective φ.toMonoidHom φ.injective).toMonoidHom
              (Q.equivMapOfInjective φ.toMonoidHom φ.injective).surjective
          obtain ⟨Q', hQ'⟩ := hQ_img_p.exists_le_sylow
          have hQ_eq : Q' = Q :=
            Sylow.ext (Subgroup.eq_of_le_of_card_ge (Q'.isPGroup'.le_sylow_of_normal Q)
              (by rw [Q'.card_eq_multiplicity, Q.card_eq_multiplicity]))
          exact ⟨φ u, hQ_eq ▸ hQ' ⟨u, hu, rfl⟩, rfl⟩
        have hQB_le_R : QB ≤ (R : Subgroup B) := hQB_p.le_sylow_of_normal R
        have hzR : z.1 ∈ (R : Subgroup B) := hQB_le_R ⟨z, hQ_le (Subgroup.mem_zpowers z), rfl⟩
        have hR_cyc : IsCyclic R := hAllCyc r R
        have hR_ab : IsMulCommutative R := inferInstance
        exact congr_arg Subtype.val (hR_ab.is_comm.comm ⟨z.1, hzR⟩ ⟨x, hxR⟩)
      · -- q ≠ r: Q is a cyclic q-group normalized by x (r-element), with q < r!
        -- Show r ∤ |MulAut Q| (since |MulAut C_{q^k}| = φ(q^k) ∣ q^k * (q - 1), and q < r)!
        have hQ_norm_F : (Q : Subgroup F).Normal := sylow_normal_of_isNilpotent_main hF_nilp Q
        have hQ_char : ∀ g : B, ∀ u : F, u ∈ (Q : Subgroup F) →
            (⟨g * u.1 * g⁻¹, (fittingSubgroup_normal B).conj_mem u.1 u.2 g⟩ : F) ∈ (Q : Subgroup F) := by
          intro g u hu
          let φ : MulAut F :=
            { toFun := fun f => ⟨g * f.1 * g⁻¹, (fittingSubgroup_normal B).conj_mem f.1 f.2 g⟩
              invFun := fun f => ⟨g⁻¹ * f.1 * g, by simpa [mul_assoc] using (fittingSubgroup_normal B).conj_mem' f.1 f.2 g⟩
              left_inv := fun f => Subtype.ext (by group)
              right_inv := fun f => Subtype.ext (by group)
              map_mul' := fun a b => Subtype.ext (by
                change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
          have hQ_img_p : IsPGroup q ((Q : Subgroup F).map φ.toMonoidHom) :=
            Q.isPGroup'.of_surjective (Q.equivMapOfInjective φ.toMonoidHom φ.injective).toMonoidHom
              (Q.equivMapOfInjective φ.toMonoidHom φ.injective).surjective
          obtain ⟨Q', hQ'⟩ := hQ_img_p.exists_le_sylow
          have hQ_eq : Q' = Q :=
            Sylow.ext (Subgroup.eq_of_le_of_card_ge (Q'.isPGroup'.le_sylow_of_normal Q)
              (by rw [Q'.card_eq_multiplicity, Q.card_eq_multiplicity]))
          exact hQ_eq ▸ hQ' ⟨u, hu, rfl⟩
        -- Define α : MulAut Q by conjugation by x!
        let α : MulAut Q :=
          { toFun := fun u => ⟨⟨x * u.1.1 * x⁻¹, (fittingSubgroup_normal B).conj_mem u.1.1 u.1.2 x⟩, hQ_char x u.1 u.2⟩
            invFun := fun u => ⟨⟨x⁻¹ * u.1.1 * x, by simpa [mul_assoc] using (fittingSubgroup_normal B).conj_mem' u.1.1 u.1.2 x⟩,
              by simpa [mul_assoc] using hQ_char x⁻¹ u.1 u.2⟩
            left_inv := fun u => Subtype.ext (Subtype.ext (by group))
            right_inv := fun u => Subtype.ext (Subtype.ext (by group))
            map_mul' := fun a b => Subtype.ext (Subtype.ext (by
              change x * (a.1.1 * b.1.1) * x⁻¹ = (x * a.1.1 * x⁻¹) * (x * b.1.1 * x⁻¹); group)) }
        -- orderOf α is a power of r (since x ∈ R is an r-element)!
        obtain ⟨k_x, hk_x⟩ := R.isPGroup'.exists_orderOf_eq_pow ⟨x, hxR⟩
        have hx_pow : x ^ (r ^ k_x) = 1 := by
          have := pow_orderOf_eq_one (⟨x, hxR⟩ : R)
          rw [hk_x] at this; exact congr_arg Subtype.val this
        have hα_pow : α ^ (r ^ k_x) = 1 := by
          have hpow : ∀ t : ℕ, ∀ u : Q, ((α ^ t) u).1.1 = x ^ t * u.1.1 * (x ^ t)⁻¹ := fun t => by
            induction t with
            | zero => intro u; simp
            | succ t ih =>
              intro u; rw [pow_succ', MulAut.mul_apply, pow_succ']
              change x * ((α ^ t) u).1.1 * x⁻¹ = (x * x ^ t) * u.1.1 * (x * x ^ t)⁻¹
              rw [ih, mul_inv_rev]; simp only [mul_assoc]
          apply MulEquiv.ext; intro u; apply Subtype.ext; apply Subtype.ext
          exact (hpow (r ^ k_x) u).trans (by rw [hx_pow]; simp)
        -- Meanwhile Q is cyclic of order q^a, so |MulAut Q| ∣ φ(q^a) = q^(a-1)*(q-1) (when a ≥ 1),
        -- which is NOT divisible by r (since q < r)!
        have hα_eq1 : α = 1 := by
          by_cases hQ1 : Nat.card Q ≤ 1
          · have hpos : 0 < Nat.card Q := Nat.card_pos
            have hss : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp (by omega)).1
            apply MulEquiv.ext; intro u; exact hss.elim _ _
          · push Not at hQ1
            obtain ⟨a, ha⟩ := Q.isPGroup'.exists_card_eq
            have ha1 : 1 ≤ a := by
              by_contra h0; push Not at h0; have : a = 0 := by omega
              rw [this, pow_zero] at ha; omega
            have hq_dvd_B : q ∣ Nat.card B :=
              (dvd_pow_self q (by omega)).trans (ha ▸ (Subgroup.card_subgroup_dvd_card (Q : Subgroup F)).trans
                (Subgroup.card_subgroup_dvd_card F))
            have hq_lt_r : q < r := lt_of_le_of_ne (hr_max q hq_prime hq_dvd_B) hqr
            have hQ_cyc : IsCyclic Q := isCyclic_of_le_main (show (Q : Subgroup F) ≤ ⊤ from le_top)
              (isCyclic_of_surjective (Subgroup.topEquiv (G := F)).symm.toMonoidHom
                (Subgroup.topEquiv (G := F)).symm.surjective)
            obtain ⟨gQ, hgQ⟩ := IsCyclic.exists_generator (α := Q)
            have hgQ_ord : orderOf gQ = q ^ a := (orderOf_eq_card_of_forall_mem_zpowers hgQ).trans ha
            -- Embed MulAut Q → (ZMod (q^a))ˣ!
            have : NeZero (q ^ a) := ⟨pow_ne_zero a hq_prime.ne_zero⟩
            let eQ_Z : Q ≃* Multiplicative (ZMod (q ^ a)) :=
              (MulEquiv.ofBijective
                ({ toFun := fun u : Multiplicative (ZMod (q ^ a)) => gQ ^ (Multiplicative.toAdd u).val
                   map_one' := by simp
                   map_mul' := fun u v => by
                     change gQ ^ (Multiplicative.toAdd u + Multiplicative.toAdd v).val = _
                     rw [ZMod.val_add, ← pow_add]
                     have hmod := Nat.div_add_mod ((Multiplicative.toAdd u).val + (Multiplicative.toAdd v).val) (q ^ a)
                     have hgQ_pow : gQ ^ (q ^ a) = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hgQ_ord)
                     conv_rhs => rw [← hmod, pow_add, pow_mul, hgQ_pow, one_pow, one_mul] } :
                  Multiplicative (ZMod (q ^ a)) →* Q)
                (bijective_of_injective_of_card_eq
                  (fun u v huv => by
                    have hmod := pow_eq_pow_iff_modEq.mp huv
                    rw [hgQ_ord, Nat.ModEq, Nat.mod_eq_of_lt (Multiplicative.toAdd u).val_lt,
                      Nat.mod_eq_of_lt (Multiplicative.toAdd v).val_lt] at hmod
                    exact Multiplicative.toAdd.injective (ZMod.val_injective (q ^ a) hmod))
                  (by rw [Nat.card_eq_fintype_card, ha]; simp [ZMod.card]))).symm
            let toUnits : MulAut Q →* (ZMod (q ^ a))ˣ :=
              { toFun := fun ψ =>
                  let c : ZMod (q ^ a) := Multiplicative.toAdd (eQ_Z (ψ (eQ_Z.symm (Multiplicative.ofAdd 1))))
                  let d : ZMod (q ^ a) := Multiplicative.toAdd (eQ_Z (ψ⁻¹ (eQ_Z.symm (Multiplicative.ofAdd 1))))
                  have hmul_c : ∀ ψ' : MulAut Q, ∀ u : ZMod (q ^ a),
                      Multiplicative.toAdd (eQ_Z (ψ' (eQ_Z.symm (Multiplicative.ofAdd u)))) =
                      u * Multiplicative.toAdd (eQ_Z (ψ' (eQ_Z.symm (Multiplicative.ofAdd 1)))) := fun ψ' u => by
                    have hu : (Multiplicative.ofAdd u : Multiplicative (ZMod (q ^ a))) =
                        (Multiplicative.ofAdd 1) ^ u.val := by
                      apply Multiplicative.toAdd.injective
                      rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
                    rw [hu, map_pow, map_pow, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
                  ⟨c, d,
                    by have h1 := hmul_c ψ⁻¹ c
                       rw [ofAdd_toAdd, eQ_Z.symm_apply_apply] at h1
                       have h2 : ψ⁻¹ (ψ (eQ_Z.symm (Multiplicative.ofAdd 1))) = eQ_Z.symm (Multiplicative.ofAdd 1) := by simp
                       rw [h2, eQ_Z.apply_symm_apply, toAdd_ofAdd] at h1
                       exact h1.symm,
                    by have h1 := hmul_c ψ d
                       rw [ofAdd_toAdd, eQ_Z.symm_apply_apply] at h1
                       have h2 : ψ (ψ⁻¹ (eQ_Z.symm (Multiplicative.ofAdd 1))) = eQ_Z.symm (Multiplicative.ofAdd 1) := by simp
                       rw [h2, eQ_Z.apply_symm_apply, toAdd_ofAdd] at h1
                       exact h1.symm⟩
                map_one' := Units.ext (by simp)
                map_mul' := fun ψ₁ ψ₂ => Units.ext (by
                  change Multiplicative.toAdd (eQ_Z (ψ₁ (ψ₂ (eQ_Z.symm (Multiplicative.ofAdd 1))))) = _
                  set u := Multiplicative.toAdd (eQ_Z (ψ₂ (eQ_Z.symm (Multiplicative.ofAdd 1))))
                  have h1 : ψ₂ (eQ_Z.symm (Multiplicative.ofAdd 1)) = eQ_Z.symm (Multiplicative.ofAdd u) := by
                    apply eQ_Z.injective; simp [u]
                  conv_lhs => rw [h1]
                  have hu : (Multiplicative.ofAdd u : Multiplicative (ZMod (q ^ a))) =
                      (Multiplicative.ofAdd 1) ^ u.val := by
                    apply Multiplicative.toAdd.injective
                    rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
                  conv_lhs => rw [hu, map_pow, map_pow, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
                  exact mul_comm _ _) }
            have htoU_inj : Function.Injective toUnits := by
              rw [injective_iff_map_eq_one]; intro ψ hψ
              have h1 : Multiplicative.toAdd (eQ_Z (ψ (eQ_Z.symm (Multiplicative.ofAdd 1)))) = 1 :=
                congr_arg Units.val hψ
              apply MulEquiv.ext; intro y
              let u := Multiplicative.toAdd (eQ_Z y)
              have hy : y = eQ_Z.symm (Multiplicative.ofAdd u) := by apply eQ_Z.injective; simp [u]
              have hu : (Multiplicative.ofAdd u : Multiplicative (ZMod (q ^ a))) =
                  (Multiplicative.ofAdd 1) ^ u.val := by
                apply Multiplicative.toAdd.injective
                rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
              rw [hy, hu, map_pow, map_pow]; apply eQ_Z.injective
              rw [map_pow, MulAut.one_apply, map_pow, eQ_Z.apply_symm_apply]
              have hψ1 : eQ_Z (ψ (eQ_Z.symm (Multiplicative.ofAdd 1))) = Multiplicative.ofAdd 1 :=
                Multiplicative.toAdd.injective (h1.trans (toAdd_ofAdd 1).symm)
              rw [hψ1]
            have hα_ord_dvd_r : orderOf α ∣ r ^ k_x := orderOf_dvd_of_pow_eq_one hα_pow
            have hα_ord_dvd_tot : orderOf α ∣ Nat.totient (q ^ a) := by
              let _ : Fintype (ZMod (q ^ a))ˣ := Fintype.ofFinite _
              have h1 : orderOf (toUnits α) ∣ Fintype.card (ZMod (q ^ a))ˣ := orderOf_dvd_card
              rw [ZMod.card_units_eq_totient, orderOf_injective toUnits htoU_inj α] at h1
              exact h1
            rw [Nat.totient_prime_pow hq_prime (by omega)] at hα_ord_dvd_tot
            have hcop : Nat.Coprime (r ^ k_x) (q ^ (a - 1) * (q - 1)) := by
              apply Nat.Coprime.pow_left
              rw [hr_prime.coprime_iff_not_dvd]; intro hd
              rcases hr_prime.dvd_mul.mp hd with h1 | h2
              · exact absurd (Nat.le_of_dvd hq_prime.pos (hr_prime.dvd_of_dvd_pow h1)) (by omega)
              · exact absurd (Nat.le_of_dvd (by have := hq_prime.two_le; omega) h2) (by omega)
            have hord1 : orderOf α = 1 :=
              Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hα_ord_dvd_r hα_ord_dvd_tot)
            exact orderOf_eq_one_iff.mp hord1
        have hfix := congr_arg (fun w : Q => w.1.1) (MulEquiv.congr_fun hα_eq1 ⟨z, hQ_le (Subgroup.mem_zpowers z)⟩)
        change x * z.1 * x⁻¹ = z.1 at hfix
        calc z.1 * x = (x * z.1 * x⁻¹) * x := by rw [hfix]
          _ = x * z.1 := by group
    -- Now prove y * x = x * y for ANY y ∈ F by strong induction on orderOf y!
    have hcomm_all : ∀ m : ℕ, ∀ z : F, orderOf z = m → z.1 * x = x * z.1 := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro z hz_ord
        by_cases hm1 : m ≤ 1
        · have hpos : 0 < m := hz_ord ▸ orderOf_pos z
          have hz1 : z = 1 := orderOf_eq_one_iff.mp (hz_ord.trans (by omega))
          rw [hz1]; simp
        · push Not at hm1
          obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
          have : Fact q.Prime := ⟨hq⟩
          let r0 := pPart q m
          let s0 := m / r0
          have hr0_dvd : r0 ∣ m := Nat.ordProj_dvd m q
          have hr0s0 : r0 * s0 = m := Nat.mul_div_cancel' hr0_dvd
          have hr0_gt1 : 1 < r0 := by
            dsimp only [r0, pPart]
            have h1 : 1 ≤ m.factorization q := (hq.dvd_iff_one_le_factorization (by omega)).mp hqd
            exact lt_of_lt_of_le hq.one_lt (Nat.le_self_pow (by omega) q)
          have hs0_pos : 0 < s0 := by
            by_contra h0; push Not at h0
            have : s0 = 0 := Nat.eq_zero_of_le_zero h0
            rw [this, mul_zero] at hr0s0; omega
          have hs0_lt : s0 < m := by nlinarith
          have hcop_rs : Nat.Coprime r0 s0 := by
            dsimp only [r0, pPart]; apply Nat.Coprime.pow_left
            rw [hq.coprime_iff_not_dvd]; intro hqs
            have hmul : q * pPart q m ∣ m := by
              rcases hqs with ⟨t, ht⟩
              refine ⟨t, ?_⟩
              calc m = r0 * s0 := hr0s0.symm
                _ = pPart q m * (q * t) := by rw [ht]
                _ = q * pPart q m * t := by ring
            unfold pPart at hmul; rw [← pow_succ'] at hmul
            have hle := (hq.pow_dvd_iff_le_factorization (by omega)).mp hmul
            omega
          have hzs_p : IsPGroup q (Subgroup.zpowers (z ^ s0)) := by
            rw [IsPGroup.iff_card, Nat.card_zpowers, orderOf_pow, hz_ord]
            have hgcd : Nat.gcd m s0 = s0 := Nat.gcd_eq_right ⟨r0, by rw [← hr0s0, mul_comm]⟩
            rw [hgcd, show m / s0 = r0 by rw [← hr0s0, Nat.mul_div_cancel _ hs0_pos]]
            exact ⟨m.factorization q, rfl⟩
          have hzs_comm : (z ^ s0).1 * x = x * (z ^ s0).1 := hcomm_prime_pow q (z ^ s0) hzs_p
          have hzr_ord : orderOf (z ^ r0) = s0 := by rw [orderOf_pow, hz_ord, Nat.gcd_eq_right hr0_dvd]
          have hzr_comm : (z ^ r0).1 * x = x * (z ^ r0).1 := ihm s0 hs0_lt (z ^ r0) hzr_ord
          have hbez : (Nat.gcd r0 s0 : ℤ) = (r0 : ℤ) * Nat.gcdA r0 s0 + (s0 : ℤ) * Nat.gcdB r0 s0 := Nat.gcd_eq_gcd_ab r0 s0
          rw [hcop_rs.gcd_eq_one, Nat.cast_one] at hbez
          have hz_eq : z.1 = (z.1 ^ r0) ^ Nat.gcdA r0 s0 * (z.1 ^ s0) ^ Nat.gcdB r0 s0 := by
            rw [← zpow_natCast z.1 r0, ← zpow_natCast z.1 s0, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez, zpow_one]
          have hc1 : Commute ((z.1 ^ r0) ^ Nat.gcdA r0 s0) x := Commute.zpow_left hzr_comm _
          have hc2 : Commute ((z.1 ^ s0) ^ Nat.gcdB r0 s0) x := Commute.zpow_left hzs_comm _
          rw [hz_eq]; exact (hc1.mul_left hc2).eq
    exact hcomm_all (orderOf (⟨y, hyF⟩ : F)) ⟨y, hyF⟩ rfl
  -- Now R ≤ F and F is nilpotent, so R is the UNIQUE Sylow r-subgroup of B, hence characteristic and ≠ ⊥!
  have hR_uniq : ∀ R' : Sylow r B, R' = R := by
    intro R'
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq B R R'
    have hR_le_F' : ((R' : Subgroup B)) ≤ F := by
      rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
      rintro _ ⟨a, ha, rfl⟩; exact (fittingSubgroup_normal B).conj_mem a (hR_le_F ha) g
    have hRF_norm : ((R : Subgroup B).subgroupOf F).Normal := by
      -- R.subgroupOf F is a Sylow r-subgroup of the nilpotent group F!
      have hRF_p : IsPGroup r ((R : Subgroup B).subgroupOf F) :=
        R.isPGroup'.of_injective
          ({ toFun := fun u => ⟨u.1.1, u.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl } :
            (R : Subgroup B).subgroupOf F →* R)
          (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : R => z.1) h)))
      have hRF_card : Nat.card ((R : Subgroup B).subgroupOf F) = Nat.card R :=
        Nat.card_congr (Equiv.mk (fun u => ⟨u.1.1, u.2⟩) (fun u => ⟨⟨u.1, hR_le_F u.2⟩, u.2⟩) (fun _ => rfl) (fun _ => rfl))
      obtain ⟨SF, hSF⟩ := hRF_p.exists_le_sylow
      have hSF_card : Nat.card SF = Nat.card R := by
        have h1 := SF.card_eq_multiplicity; change Nat.card SF = pPart r (Nat.card F) at h1
        have h2 := R.card_eq_multiplicity; change Nat.card R = pPart r (Nat.card B) at h2
        have hd1 : Nat.card R ∣ Nat.card SF := by rw [← hRF_card]; exact Subgroup.card_dvd_of_le hSF
        have hd2 : Nat.card SF ∣ Nat.card R := by
          rw [h1, h2]; exact Nat.pow_dvd_pow r ((Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
            (Subgroup.card_subgroup_dvd_card F) r)
        exact Nat.dvd_antisymm hd2 hd1
      have hEq : (R : Subgroup B).subgroupOf F = (SF : Subgroup F) :=
        Subgroup.eq_of_le_of_card_ge hSF (by rw [hRF_card, hSF_card])
      rw [hEq]; exact sylow_normal_of_isNilpotent_main hF_nilp SF
    have hR'F_p : IsPGroup r ((R' : Subgroup B).subgroupOf F) :=
      R'.isPGroup'.of_injective
        ({ toFun := fun u => ⟨u.1.1, u.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl } :
          (R' : Subgroup B).subgroupOf F →* R')
        (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : R' => z.1) h)))
    have hR'F_card : Nat.card ((R' : Subgroup B).subgroupOf F) = Nat.card R := by
      refine (Nat.card_congr (Equiv.mk (fun u : (R' : Subgroup B).subgroupOf F => (⟨u.1.1, u.2⟩ : R'))
        (fun u : R' => (⟨⟨u.1, hR_le_F' u.2⟩, u.2⟩ : (R' : Subgroup B).subgroupOf F)) (fun _ => rfl) (fun _ => rfl))).trans ?_
      have h1 := R'.card_eq_multiplicity; have h2 := R.card_eq_multiplicity
      exact h1.trans h2.symm
    obtain ⟨SF, hSF⟩ := hR'F_p.exists_le_sylow
    have hRF_p : IsPGroup r ((R : Subgroup B).subgroupOf F) :=
      R.isPGroup'.of_injective
        ({ toFun := fun u => ⟨u.1.1, u.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl } :
          (R : Subgroup B).subgroupOf F →* R)
        (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : R => z.1) h)))
    have hRF_le_SF : (R : Subgroup B).subgroupOf F ≤ (SF : Subgroup F) := hRF_p.le_sylow_of_normal SF
    have hRF_card : Nat.card ((R : Subgroup B).subgroupOf F) = Nat.card R :=
      Nat.card_congr (Equiv.mk (fun u => ⟨u.1.1, u.2⟩) (fun u => ⟨⟨u.1, hR_le_F u.2⟩, u.2⟩) (fun _ => rfl) (fun _ => rfl))
    have hSF_card : Nat.card SF = Nat.card R := by
      have h1 := SF.card_eq_multiplicity; change Nat.card SF = pPart r (Nat.card F) at h1
      have h2 := R.card_eq_multiplicity; change Nat.card R = pPart r (Nat.card B) at h2
      have hd1 : Nat.card R ∣ Nat.card SF := by rw [← hRF_card]; exact Subgroup.card_dvd_of_le hRF_le_SF
      have hd2 : Nat.card SF ∣ Nat.card R := by
        rw [h1, h2]; exact Nat.pow_dvd_pow r ((Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
          (Subgroup.card_subgroup_dvd_card F) r)
      exact Nat.dvd_antisymm hd2 hd1
    have hEq1 := Subgroup.eq_of_le_of_card_ge hRF_le_SF (by rw [hRF_card, hSF_card])
    have hEq2 := Subgroup.eq_of_le_of_card_ge hSF (by rw [hR'F_card, hSF_card])
    apply Sylow.ext; ext w; constructor
    · intro hw; exact (show (⟨w, hR_le_F' hw⟩ : F) ∈ (R : Subgroup B).subgroupOf F by rw [hEq1, ← hEq2]; exact hw)
    · intro hw; exact (show (⟨w, hR_le_F hw⟩ : F) ∈ (R' : Subgroup B).subgroupOf F by rw [hEq2, ← hEq1]; exact hw)
  refine ⟨r, ⟨hr_prime⟩, R, ?_, ?_⟩
  · rw [Subgroup.characteristic_iff_map_le]; intro φ
    have hφR_p : IsPGroup r ((R : Subgroup B).map φ.toMonoidHom) :=
      R.isPGroup'.of_surjective (R.equivMapOfInjective φ.toMonoidHom φ.injective).toMonoidHom
        (R.equivMapOfInjective φ.toMonoidHom φ.injective).surjective
    obtain ⟨R', hR'⟩ := hφR_p.exists_le_sylow
    rw [hR_uniq R'] at hR'; exact hR'
  · intro hb
    have h1 : Nat.card R = 1 := by change Nat.card (R : Subgroup B) = 1; rw [hb]; exact Subgroup.card_bot
    have h2 := R.card_eq_multiplicity; change Nat.card R = pPart r (Nat.card B) at h2
    rw [h2] at h1; unfold pPart at h1
    have hge : 1 ≤ (Nat.card B).factorization r := (hr_prime.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hr_dvd
    have : 1 < r ^ (Nat.card B).factorization r := lt_of_lt_of_le hr_prime.one_lt (Nat.le_self_pow (by omega) r)
    omega

/-- In `G = P ⋊[φ] H` with `P` a normal Sylow `p`-subgroup (`p ∤ |H|`),
`InTableForAction p φ ↔ InSolvableSylowTable p P_in`. -/
private lemma inTableForAction_iff_semidirect_sylow
    {P H : Type*} [Group P] [Finite P] [Group H] [Finite H]
    (p : ℕ) [Fact p.Prime] (φ : H →* MulAut P)
    (hPp : IsPGroup p P) (hCop : ¬ p ∣ Nat.card H)
    (Pin : Sylow p (P ⋊[φ] H)) :
    InTableForAction p φ ↔ InSolvableSylowTable p Pin := by
  have hp : p.Prime := Fact.out
  let Psub : Subgroup (P ⋊[φ] H) := SemidirectProduct.inl.range
  have hPsub_norm : Psub.Normal := by
    constructor; intro y hy g; rcases hy with ⟨a, rfl⟩
    refine ⟨g.left * φ g.right a * g.left⁻¹, ?_⟩
    ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.inv_right, mul_assoc]
  let eP : P ≃* Psub := MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
    ⟨fun a b h => SemidirectProduct.inl_injective (congr_arg Subtype.val h),
      SemidirectProduct.inl.rangeRestrict_surjective⟩
  have hPsub_p : IsPGroup p Psub := hPp.of_surjective eP.toMonoidHom eP.surjective
  have hPsub_card : Nat.card Psub = pPart p (Nat.card (P ⋊[φ] H)) := by
    rw [← Nat.card_congr eP.toEquiv]
    have hprod : Nat.card (P ⋊[φ] H) = Nat.card P * Nat.card H := by
      let e : (P ⋊[φ] H) ≃ P × H :=
        { toFun := fun x => (x.left, x.right), invFun := fun p => ⟨p.1, p.2⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_prod]
    rw [hprod]; obtain ⟨k, hk⟩ := hPp.exists_card_eq; rw [hk]; unfold pPart
    rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) Nat.card_pos.ne', Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hCop, add_zero]
  obtain ⟨P0, hP0_eq⟩ : ∃ P0 : Sylow p (P ⋊[φ] H), (P0 : Subgroup (P ⋊[φ] H)) = Psub :=
    ⟨sylowOfCardEqPPart Psub hPsub_p hPsub_card, rfl⟩
  have hPin_iff : InSolvableSylowTable p P0 ↔ InSolvableSylowTable p Pin :=
    ⟨inSolvableSylowTable_of_sylow, inSolvableSylowTable_of_sylow⟩
  rw [← hPin_iff]
  let eP0 : P ≃* P0 := eP.trans (MulEquiv.subgroupCongr hP0_eq.symm)
  have heP0_val : ∀ x : P, (eP0 x).1 = SemidirectProduct.inl x := fun _ => rfl
  -- Key observation: conjugation by (u, h) ∈ N(P0) = ⊤ acts on P as conj(u) ∘ φ(h),
  -- which equals φ(h) on Abelianization P and on Z(P) (and on all of P when P is abelian)!
  have hconj_eq : ∀ (g : Subgroup.normalizer ((P0 : Subgroup (P ⋊[φ] H)) : Set (P ⋊[φ] H))) (a : P),
      eP0.symm (normalizerConjAction (P0 : Subgroup (P ⋊[φ] H)) g (eP0 a)) =
      g.1.left * φ g.1.right a * g.1.left⁻¹ := fun g a => by
    apply eP0.injective; rw [eP0.apply_symm_apply]; apply Subtype.ext
    rw [show (normalizerConjAction (P0 : Subgroup (P ⋊[φ] H)) g (eP0 a)).1 = g.1 * (eP0 a).1 * g.1⁻¹ from rfl,
      heP0_val, heP0_val]
    ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.inv_right, mul_assoc]
  have hinr_norm : ∀ h : H, (SemidirectProduct.inr h : P ⋊[φ] H) ∈ Subgroup.normalizer ((P0 : Subgroup (P ⋊[φ] H)) : Set (P ⋊[φ] H)) :=
    fun h => (Subgroup.mem_normalizer_iff).mpr fun x => by
      rw [hP0_eq]
      constructor
      · intro hx; exact hPsub_norm.conj_mem x hx (SemidirectProduct.inr h)
      · intro hx; simpa [mul_assoc] using hPsub_norm.conj_mem' _ hx (SemidirectProduct.inr h)
  have hconj_inr : ∀ (h : H) (a : P),
      eP0 (φ h a) = normalizerConjAction (P0 : Subgroup (P ⋊[φ] H)) ⟨SemidirectProduct.inr h, hinr_norm h⟩ (eP0 a) :=
    fun h a => by
      apply eP0.symm.injective; rw [eP0.symm_apply_apply, hconj_eq]; simp
  -- Prove the equivalence across all 5 cases of InTableForAction!
  have hAb_equiv : IsMulCommutative P → (InTableForAction p φ ↔ InSolvableSylowTable p P0) := fun hPab =>
    inTableForAction_iff_of_equiv eP0
      (fun h => ⟨⟨SemidirectProduct.inr h, hinr_norm h⟩, hconj_inr h⟩)
      (fun g => ⟨g.1.right, fun a => by
        apply eP0.symm.injective; rw [eP0.symm_apply_apply, hconj_eq]
        rw [hPab.is_comm.comm g.1.left (φ g.1.right a)]; group⟩)
  constructor
  · rintro (hcyc | ⟨⟨e2⟩, hL⟩ | ⟨f, hf, ⟨ef⟩, hT⟩ | ⟨hp2, hM⟩ | ⟨hp', hp2, ⟨eH⟩, hL, hD⟩)
    · exact Or.inl (eP0.isCyclic.mp hcyc)
    · have hPab : IsMulCommutative P := ⟨⟨fun a b => e2.injective (by
        rw [map_mul, map_mul]; apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_mul, add_comm])⟩⟩
      exact (hAb_equiv hPab).mp (Or.inr (Or.inl ⟨⟨e2⟩, hL⟩))
    · have hPab : IsMulCommutative P := ⟨⟨fun a b => ef.injective (by
        rw [map_mul, map_mul]; apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_mul, add_comm])⟩⟩
      exact (hAb_equiv hPab).mp (Or.inr (Or.inr (Or.inl ⟨f, hf, ⟨ef⟩, hT⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2, ?_⟩)))
      rcases hM with ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩
      · exact Or.inl ⟨n, hn, ⟨eP0.symm.trans e⟩⟩
      · exact Or.inr (Or.inl ⟨n, hn, ⟨eP0.symm.trans e⟩⟩)
      · exact Or.inr (Or.inr ⟨n, hn, ⟨eP0.symm.trans e⟩⟩)
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hp', hp2, ⟨eP0.symm.trans eH⟩, ?_, ?_⟩)))
      · intro μ hμ k
        let μ' : LinearChar (Abelianization P) := μ.comp (abelianizationEquiv eP0).toMonoidHom
        have hμ' : μ' ≠ 1 := fun h => hμ (by
          apply MonoidHom.ext; intro y; obtain ⟨x, rfl⟩ := (abelianizationEquiv eP0).surjective y
          exact DFunLike.congr_fun h x)
        obtain ⟨h, hh⟩ := hL μ' hμ' k
        refine ⟨⟨SemidirectProduct.inr h, hinr_norm h⟩, funext fun y => ?_⟩
        obtain ⟨x, rfl⟩ := (abelianizationEquiv eP0).surjective y
        have hx := congr_fun hh x
        have hint : actionOnAbelianization (normalizerConjAction (P0 : Subgroup (P ⋊[φ] H)))
            ⟨SemidirectProduct.inr h, hinr_norm h⟩ (abelianizationEquiv eP0 x) =
            abelianizationEquiv eP0 (actionOnAbelianization φ h x) := by
          induction x using QuotientGroup.induction_on with
          | H a =>
            change Abelianization.of (normalizerConjAction (P0 : Subgroup (P ⋊[φ] H))
              ⟨SemidirectProduct.inr h, hinr_norm h⟩ (eP0 a)) = Abelianization.of (eP0 (φ h a))
            rw [← hconj_inr h a]
        rw [hint]; exact hx
      · intro k
        obtain ⟨h, hh⟩ := hD k
        refine ⟨⟨SemidirectProduct.inr h, hinr_norm h⟩, fun z hz => ?_⟩
        obtain ⟨a, rfl⟩ := eP0.surjective z
        have haZ : a ∈ Subgroup.center P := Subgroup.mem_center_iff.mpr fun b =>
          eP0.injective (by rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.mp hz (eP0 b))
        rw [← hconj_inr h a, hh a haZ, map_pow]
  · rintro (hcyc | ⟨⟨e2⟩, hL⟩ | ⟨f, hf, ⟨ef⟩, hT⟩ | ⟨hp2, hM⟩ | ⟨hp', hp2, ⟨eH⟩, hL, hD⟩)
    · exact Or.inl (eP0.isCyclic.mpr hcyc)
    · have hPab : IsMulCommutative P := ⟨⟨fun a b => (eP0.trans e2).injective (by
        rw [map_mul, map_mul]; apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_mul, add_comm])⟩⟩
      exact (hAb_equiv hPab).mpr (Or.inr (Or.inl ⟨⟨e2⟩, hL⟩))
    · have hPab : IsMulCommutative P := ⟨⟨fun a b => (eP0.trans ef).injective (by
        rw [map_mul, map_mul]; apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_mul, add_comm])⟩⟩
      exact (hAb_equiv hPab).mpr (Or.inr (Or.inr (Or.inl ⟨f, hf, ⟨ef⟩, hT⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2, ?_⟩)))
      rcases hM with ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩
      · exact Or.inl ⟨n, hn, ⟨eP0.trans e⟩⟩
      · exact Or.inr (Or.inl ⟨n, hn, ⟨eP0.trans e⟩⟩)
      · exact Or.inr (Or.inr ⟨n, hn, ⟨eP0.trans e⟩⟩)
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hp', hp2, ⟨eP0.trans eH⟩, ?_, ?_⟩)))
      · intro μ hμ k
        let μ0 : LinearChar (Abelianization P0) := μ.comp (abelianizationEquiv eP0.symm).toMonoidHom
        have hμ0 : μ0 ≠ 1 := fun h => hμ (by
          apply MonoidHom.ext; intro x; obtain ⟨y, rfl⟩ := (abelianizationEquiv eP0.symm).surjective x
          exact DFunLike.congr_fun h y)
        obtain ⟨g, hg⟩ := hL μ0 hμ0 k
        refine ⟨g.1.right, funext fun x => ?_⟩
        have hy := congr_fun hg (abelianizationEquiv eP0 x)
        have hact : actionOnAbelianization (normalizerConjAction (P0 : Subgroup (P ⋊[φ] H))) g
            (abelianizationEquiv eP0 x) = abelianizationEquiv eP0 (actionOnAbelianization φ g.1.right x) := by
          induction x using QuotientGroup.induction_on with
          | H a =>
            change Abelianization.of (normalizerConjAction (P0 : Subgroup (P ⋊[φ] H)) g (eP0 a)) =
              Abelianization.of (eP0 (φ g.1.right a))
            have h1 : normalizerConjAction (P0 : Subgroup (P ⋊[φ] H)) g (eP0 a) =
                eP0 (g.1.left * φ g.1.right a * g.1.left⁻¹) := by
              apply eP0.symm.injective; rw [eP0.symm_apply_apply, hconj_eq]
            rw [h1, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
            rw [mul_comm (Abelianization.of (eP0 g.1.left)), mul_assoc, mul_inv_cancel, mul_one]
        rw [hact] at hy
        have hcancel : ∀ z : Abelianization P, abelianizationEquiv eP0.symm (abelianizationEquiv eP0 z) = z := fun z => by
          induction z using QuotientGroup.induction_on with
          | H a => change Abelianization.of (eP0.symm (eP0 a)) = Abelianization.of a; rw [eP0.symm_apply_apply]
        simpa [μ0, hcancel] using hy
      · intro k
        obtain ⟨g, hg⟩ := hD k
        refine ⟨g.1.right, fun a haZ => ?_⟩
        have hZ0 : eP0 a ∈ Subgroup.center P0 := Subgroup.mem_center_iff.mpr fun y => by
          obtain ⟨b, rfl⟩ := eP0.surjective y
          rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp haZ b]
        have h1 := congr_arg eP0.symm (hg (eP0 a) hZ0)
        rw [hconj_eq, map_pow, eP0.symm_apply_apply] at h1
        have hφaZ : φ g.1.right a ∈ Subgroup.center P := Subgroup.mem_center_iff.mpr fun b => by
          obtain ⟨c, rfl⟩ := (φ g.1.right).surjective b
          rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp haZ c]
        have hcomm : g.1.left * φ g.1.right a = φ g.1.right a * g.1.left :=
          Subgroup.mem_center_iff.mp hφaZ g.1.left
        rw [hcomm, mul_inv_cancel_right] at h1
        exact h1

end Theorem12Helpers

/-! ## Section 5: Proof of Theorem 1.2 (Complete Solvable Classification) -/

/-- **Theorem 1.2** (Complete Classification of Solvable Rukolaine Groups, CFSG-free; exact
signature matching `Rukolaine.Paper.thm_1_2_solvable`). -/
private lemma semidirect_sylow_table_ne {P H : Type*} [Group P] [Finite P] [Group H] [Finite H]
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (φ : H →* MulAut P)
    (hPp : IsPGroup p P) (hqp : q ≠ p)
    (hHTab : ∀ QH : Sylow q H, InSolvableSylowTable q QH)
    (Q : Sylow q (P ⋊[φ] H)) :
    InSolvableSylowTable q Q := by
  have hp : p.Prime := Fact.out
  obtain ⟨QH⟩ := (inferInstance : Nonempty (Sylow q H))
  let Q0_sub : Subgroup (P ⋊[φ] H) := (QH : Subgroup H).map SemidirectProduct.inr
  let eQ_sub : QH ≃* Q0_sub := (QH : Subgroup H).equivMapOfInjective SemidirectProduct.inr SemidirectProduct.inr_injective
  have hQ0_p : IsPGroup q Q0_sub := QH.isPGroup'.of_surjective eQ_sub.toMonoidHom eQ_sub.surjective
  have hQ0_card : Nat.card Q0_sub = pPart q (Nat.card (P ⋊[φ] H)) := by
    rw [← Nat.card_congr eQ_sub.toEquiv]
    have h1 := QH.card_eq_multiplicity; change Nat.card QH = pPart q (Nat.card H) at h1
    have hprod : Nat.card (P ⋊[φ] H) = Nat.card P * Nat.card H := by
      let e : (P ⋊[φ] H) ≃ P × H := ⟨fun z => (z.left, z.right), fun w => ⟨w.1, w.2⟩, fun _ => rfl, fun _ => rfl⟩
      rw [Nat.card_congr e, Nat.card_prod]
    rw [h1, hprod]; obtain ⟨k, hk⟩ := hPp.exists_card_eq; rw [hk]; unfold pPart
    rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) Nat.card_pos.ne', Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
  obtain ⟨Q0, hQ0_eq⟩ : ∃ Q0 : Sylow q (P ⋊[φ] H), (Q0 : Subgroup (P ⋊[φ] H)) = Q0_sub :=
    ⟨sylowOfCardEqPPart Q0_sub hQ0_p hQ0_card, rfl⟩
  apply inSolvableSylowTable_of_sylow (P₁ := Q0)
  let eQ : QH ≃* Q0 := eQ_sub.trans (MulEquiv.subgroupCongr hQ0_eq.symm)
  have heQ_val : ∀ u : QH, (eQ u).1 = SemidirectProduct.inr u.1 := fun _ => rfl
  refine (inTableForAction_iff_of_equiv eQ ?_ ?_).mp (hHTab QH)
  · intro nH
    have hn_norm : SemidirectProduct.inr nH.1 ∈ Subgroup.normalizer ((Q0 : Subgroup (P ⋊[φ] H)) : Set (P ⋊[φ] H)) := by
      rw [Subgroup.mem_normalizer_iff]; intro z
      rw [hQ0_eq, Subgroup.mem_map, Subgroup.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨nH.1 * a * nH.1⁻¹, (Subgroup.mem_normalizer_iff.mp nH.2 a).mp ha, ?_⟩
        simp [map_mul, map_inv]
      · rintro ⟨b, hb, hbz⟩
        have hz_eq : z = SemidirectProduct.inr (nH.1⁻¹ * b * nH.1) := by
          calc z = (SemidirectProduct.inr nH.1)⁻¹ * (SemidirectProduct.inr nH.1 * z * (SemidirectProduct.inr nH.1)⁻¹) *
                SemidirectProduct.inr nH.1 := by group
            _ = (SemidirectProduct.inr nH.1)⁻¹ * SemidirectProduct.inr b * SemidirectProduct.inr nH.1 := by rw [← hbz]
            _ = SemidirectProduct.inr (nH.1⁻¹ * b * nH.1) := by simp [map_mul, map_inv]
        have hmem : nH.1⁻¹ * b * nH.1 ∈ (QH : Subgroup H) := by
          have := (Subgroup.mem_normalizer_iff.mp nH.2 (nH.1⁻¹ * b * nH.1)).mpr
          have heq : nH.1 * (nH.1⁻¹ * b * nH.1) * nH.1⁻¹ = b := by group
          exact this (by rwa [heq])
        exact ⟨nH.1⁻¹ * b * nH.1, hmem, hz_eq.symm⟩
    refine ⟨⟨SemidirectProduct.inr nH.1, hn_norm⟩, fun a => Subtype.ext (by
      rw [heQ_val, show (normalizerConjAction (Q0 : Subgroup (P ⋊[φ] H)) ⟨SemidirectProduct.inr nH.1, hn_norm⟩ (eQ a)).1 =
        SemidirectProduct.inr nH.1 * (eQ a).1 * (SemidirectProduct.inr nH.1)⁻¹ from rfl, heQ_val]
      change SemidirectProduct.inr (nH.1 * a.1 * nH.1⁻¹) = _
      simp [map_mul, map_inv])⟩
  · intro g
    have hQ0_mem : ∀ x : P ⋊[φ] H, x ∈ (Q0 : Subgroup (P ⋊[φ] H)) ↔ x ∈ Q0_sub := fun x => by
      rw [hQ0_eq]
    have hg_norm : g.1.right ∈ Subgroup.normalizer ((QH : Subgroup H) : Set H) := by
      rw [Subgroup.mem_normalizer_iff]; intro a
      have h1 := Subgroup.mem_normalizer_iff.mp g.2 (SemidirectProduct.inr a)
      rw [hQ0_mem, hQ0_mem, Subgroup.mem_map, Subgroup.mem_map] at h1
      constructor
      · intro ha
        obtain ⟨b, hb, hba⟩ := h1.mp ⟨a, ha, rfl⟩
        have hreq : b = g.1.right * a * g.1.right⁻¹ := by
          have := congr_arg SemidirectProduct.right hba
          simpa [SemidirectProduct.mul_right, SemidirectProduct.inv_right] using this
        exact hreq ▸ hb
      · intro ha
        have hconj_in : g.1 * SemidirectProduct.inr a * g.1⁻¹ ∈ (Q0 : Subgroup (P ⋊[φ] H)) := by
          have hb : SemidirectProduct.inr (g.1.right * a * g.1.right⁻¹) ∈ (Q0 : Subgroup (P ⋊[φ] H)) :=
            (hQ0_mem _).mpr ⟨g.1.right * a * g.1.right⁻¹, ha, rfl⟩
          have hginv : g.1⁻¹ ∈ Subgroup.normalizer ((Q0 : Subgroup (P ⋊[φ] H)) : Set (P ⋊[φ] H)) := inv_mem g.2
          have h2 := (Subgroup.mem_normalizer_iff.mp hginv _).mp hb
          rw [hQ0_mem] at h2; rcases h2 with ⟨c, hc, hce⟩
          have hca : c = a := by
            have := congr_arg SemidirectProduct.right hce
            simpa [SemidirectProduct.mul_right, SemidirectProduct.inv_right, mul_assoc] using this
          rw [hca] at hce
          have h3 : g.1 * SemidirectProduct.inr a * g.1⁻¹ = SemidirectProduct.inr (g.1.right * a * g.1.right⁻¹) := by
            calc g.1 * SemidirectProduct.inr a * g.1⁻¹
                = g.1 * (g.1⁻¹ * SemidirectProduct.inr (g.1.right * a * g.1.right⁻¹) * g.1⁻¹⁻¹) * g.1⁻¹ := by rw [← hce]
              _ = SemidirectProduct.inr (g.1.right * a * g.1.right⁻¹) := by group
          rw [h3]; exact hb
        rcases h1.mpr ((hQ0_mem _).mp hconj_in) with ⟨c, hc, hca⟩
        exact (SemidirectProduct.inr_injective hca) ▸ hc
    refine ⟨⟨g.1.right, hg_norm⟩, fun a => Subtype.ext (by
      rw [heQ_val, show (normalizerConjAction (Q0 : Subgroup (P ⋊[φ] H)) g (eQ a)).1 = g.1 * (eQ a).1 * g.1⁻¹ from rfl, heQ_val]
      have hmem : g.1 * SemidirectProduct.inr a.1 * g.1⁻¹ ∈ (Q0 : Subgroup (P ⋊[φ] H)) :=
        (Subgroup.mem_normalizer_iff.mp g.2 (SemidirectProduct.inr a.1)).mp ((hQ0_mem _).mpr ⟨a.1, a.2, rfl⟩)
      rw [hQ0_mem] at hmem; rcases hmem with ⟨b, _, hb⟩
      have hbr : b = g.1.right * a.1 * g.1.right⁻¹ := by
        have := congr_arg SemidirectProduct.right hb
        simpa [SemidirectProduct.mul_right, SemidirectProduct.inv_right] using this
      change SemidirectProduct.inr (g.1.right * a.1 * g.1.right⁻¹) = _
      rw [← hbr, hb])⟩

theorem thm_1_2_solvable_proved (G : Type) [Group G] [Finite G] :
    (Group.IsSolvable G →
      (HasPropertyR G ↔
        HasConditionF G ∧
        ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∀ P : Sylow p G, InSolvableSylowTable p P)) ∧
    ((Group.IsSolvable G ∧ HasPropertyR G) ↔ SolvableRukolaineGen G) := by
  -- Part (a): Table-2 iff for solvable groups!
  have hPartA : ∀ (K : Type) [Group K] [Finite K], Group.IsSolvable K →
      (HasPropertyR K ↔
        HasConditionF K ∧
        ∀ p : ℕ, p.Prime → p ∣ Nat.card K → ∀ P : Sylow p K, InSolvableSylowTable p P) := by
    intro K _ _ hKSolv
    constructor
    · intro hKR
      refine ⟨hasConditionF_tfae_proved.1.mpr (fun p hp hdvd =>
          (lem_2_2_brauer_proved p hp hdvd (Classical.arbitrary _)).2.1
            ((lem_2_1_basics_proved.2.2.mp hKR) p hp hdvd)),
        (solvable_sylow_table_and_p_ge_5 (Nat.card K) K rfl hKSolv hKR).1⟩
    · rintro ⟨hKF, hKTab⟩
      exact hasPropertyR_of_sylow_table hKF hKTab
  refine ⟨hPartA G, ?_⟩
  constructor
  · -- Part (b) (→): Solvable + HasPropertyR → SolvableRukolaineGen (strong induction on |G|)!
    suffices hGen : ∀ n : ℕ, ∀ (K : Type) [Group K] [Finite K], Nat.card K = n →
        Group.IsSolvable K → HasPropertyR K → SolvableRukolaineGen K by
      rintro ⟨hSolv, hR⟩; exact hGen (Nat.card G) G rfl hSolv hR
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro K _ _ hcard hKSolv hKR
      by_cases hK1 : Nat.card K ≤ 1
      · have hpos : 0 < Nat.card K := Nat.card_pos
        have hss : Subsingleton K := (Nat.card_eq_one_iff_unique.mp (by omega)).1
        exact SolvableRukolaineGen.base_triv K ⟨
          { toFun := fun _ => (), invFun := fun _ => 1,
            left_inv := fun x => hss.elim 1 x, right_inv := fun _ => rfl,
            map_mul' := fun _ _ => rfl }⟩
      · push Not at hK1
        have hK_nt : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp hK1
        -- Case split: does K have a nontrivial normal Sylow p-subgroup?
        by_cases hExNorm : ∃ (p : ℕ) (_ : p.Prime) (P : Sylow p K),
            (P : Subgroup K).Normal ∧ (P : Subgroup K) ≠ ⊥
        · obtain ⟨p, hp, P, hP_norm, hP_ne⟩ := hExNorm
          have : Fact p.Prime := ⟨hp⟩
          have hP_gt1 : 1 < Nat.card P := Finite.one_lt_card_iff_nontrivial.mpr (by
            by_contra hnt; apply hP_ne; rw [eq_bot_iff]; intro x hx
            have hss : Subsingleton P := not_nontrivial_iff_subsingleton.mp hnt
            exact congr_arg Subtype.val (hss.elim ⟨x, hx⟩ 1))
          have hp_dvd_K : p ∣ Nat.card K := by
            obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
            have hk1 : 1 ≤ k := by
              by_contra h0; push Not at h0; have : k = 0 := by omega
              rw [this, pow_zero] at hk; omega
            exact (dvd_pow_self p (by omega)).trans (hk ▸ Subgroup.card_subgroup_dvd_card (P : Subgroup K))
          -- Schur-Zassenhaus: P is a normal Hall subgroup of K, so K = P ⋊ H!
          have hP_cop : Nat.Coprime (Nat.card P) (P : Subgroup K).index := by
            have h1 := P.card_eq_multiplicity; change Nat.card P = pPart p (Nat.card K) at h1
            have h2 := Subgroup.card_mul_index (P : Subgroup K)
            rw [h1] at h2 ⊢; unfold pPart
            apply Nat.Coprime.pow_left
            rw [hp.coprime_iff_not_dvd]; intro hd
            rcases hd with ⟨m, hm⟩
            have hmul : p * pPart p (Nat.card K) ∣ Nat.card K :=
              ⟨m, by calc Nat.card K = pPart p (Nat.card K) * (P : Subgroup K).index := h2.symm
                _ = pPart p (Nat.card K) * (p * m) := by rw [hm]
                _ = p * pPart p (Nat.card K) * m := by ring⟩
            unfold pPart at hmul; rw [← pow_succ'] at hmul
            have hle := (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hmul
            omega
          obtain ⟨H, hH_comp⟩ := Subgroup.exists_right_complement'_of_coprime hP_cop
          -- Define conjugation action φ : H →* MulAut P and isomorphism K ≃* P ⋊[φ] H!
          let φ : H →* MulAut P :=
            { toFun := fun h =>
                { toFun := fun a => ⟨h.1 * a.1 * h.1⁻¹, hP_norm.conj_mem a.1 a.2 h.1⟩
                  invFun := fun a => ⟨h.1⁻¹ * a.1 * h.1, by simpa [mul_assoc] using hP_norm.conj_mem' a.1 a.2 h.1⟩
                  left_inv := fun a => Subtype.ext (by group)
                  right_inv := fun a => Subtype.ext (by group)
                  map_mul' := fun a b => Subtype.ext (by
                    change h.1 * (a.1 * b.1) * h.1⁻¹ = (h.1 * a.1 * h.1⁻¹) * (h.1 * b.1 * h.1⁻¹); group) }
              map_one' := by ext a; simp
              map_mul' := fun h₁ h₂ => by
                ext a; change (h₁.1 * h₂.1) * a.1 * (h₁.1 * h₂.1)⁻¹ = h₁.1 * (h₂.1 * a.1 * h₂.1⁻¹) * h₁.1⁻¹
                rw [mul_inv_rev]; simp only [mul_assoc] }
          let ψ : (P ⋊[φ] H) →* K :=
            { toFun := fun x => x.left.1 * x.right.1
              map_one' := by simp
              map_mul' := fun x y => by
                change (x.left.1 * (x.right.1 * y.left.1 * x.right.1⁻¹)) * (x.right.1 * y.right.1) =
                  (x.left.1 * x.right.1) * (y.left.1 * y.right.1)
                group }
          have hψ_bij : Function.Bijective ψ := by
            have hbij := (Subgroup.isComplement_iff_bijective (P : Subgroup K) H).mp (Subgroup.isComplement'_def.mp hH_comp)
            constructor
            · intro x y hxy
              have h1 := hbij.1 (show (fun q : ↥(P : Subgroup K) × ↥H => q.1.1 * q.2.1) (x.left, x.right) =
                (fun q : ↥(P : Subgroup K) × ↥H => q.1.1 * q.2.1) (y.left, y.right) from hxy)
              exact SemidirectProduct.ext (congr_arg Prod.fst h1) (congr_arg Prod.snd h1)
            · intro k
              obtain ⟨⟨a, b⟩, hab⟩ := hbij.2 k
              exact ⟨⟨a, b⟩, hab⟩
          let eK : K ≃* (P ⋊[φ] H) := (MulEquiv.ofBijective ψ hψ_bij).symm
          have hH_card_eq : Nat.card H = (P : Subgroup K).index := by
            have h1 := Subgroup.card_mul_index (P : Subgroup K)
            have h2 : Nat.card P * Nat.card H = Nat.card K := by
              rw [← Nat.card_prod]
              let e : (P ⋊[φ] H) ≃ P × H := ⟨fun x => (x.left, x.right), fun q => ⟨q.1, q.2⟩, fun _ => rfl, fun _ => rfl⟩
              rw [← Nat.card_congr e, ← Nat.card_congr eK.toEquiv]
            exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h2.trans h1.symm)
          have hH_card_lt : Nat.card H < n := by
            have hm := Subgroup.card_mul_index (P : Subgroup K)
            rw [← hH_card_eq, hcard] at hm
            have hpos : 0 < Nat.card H := Nat.card_pos
            nlinarith
          have hH_cop_p : ¬ p ∣ Nat.card H := by
            rw [hH_card_eq]
            have hP_p : p ∣ Nat.card P := by
              obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
              have hk1 : 1 ≤ k := by
                by_contra h0; push Not at h0; have : k = 0 := by omega
                rw [this, pow_zero] at hk; omega
              exact (dvd_pow_self p (by omega)).trans (dvd_of_eq hk.symm)
            intro hd
            have : p ∣ 1 := hP_cop ▸ Nat.dvd_gcd hP_p hd
            exact hp.not_dvd_one this
          -- H ≃* K ⧸ P is solvable and satisfies HasPropertyR, so SolvableRukolaineGen H by IH!
          have eHQ : H ≃* (K ⧸ (P : Subgroup K)) :=
            MulEquiv.ofBijective ((QuotientGroup.mk' (P : Subgroup K)).comp H.subtype)
              (bijective_of_injective_of_card_eq
                (by
                  rw [injective_iff_map_eq_one]; intro h hh
                  have hhP : h.1 ∈ (P : Subgroup K) := (QuotientGroup.eq_one_iff h.1).mp hh
                  have h1 : h.1 = 1 := Subgroup.disjoint_def.mp hH_comp.disjoint hhP h.2
                  exact Subtype.ext h1)
                (by rw [hH_card_eq, Subgroup.index_eq_card]))
          have hH_solv : Group.IsSolvable H := isSolvable_of_mulEquiv eHQ inferInstance
          have hH_R : HasPropertyR H := hasPropertyR_of_mulEquiv eHQ (lem_2_1_basics_proved.1 (P : Subgroup K) hKR)
          have hH_gen : SolvableRukolaineGen H := ih (Nat.card H) hH_card_lt H rfl hH_solv hH_R
          have hKF : HasConditionF K := (hPartA K hKSolv).mp hKR |>.1
          have hP_tab : InSolvableSylowTable p P := (hPartA K hKSolv).mp hKR |>.2 p hp hp_dvd_K P
          -- Verify (hi), (hii), (hiii)!
          have hi : InTableForAction p φ := by
            obtain ⟨Pin⟩ := (inferInstance : Nonempty (Sylow p (P ⋊[φ] H)))
            rw [inTableForAction_iff_semidirect_sylow p φ P.isPGroup' hH_cop_p Pin]
            exact inSolvableSylowTable_of_mulEquiv eK.symm Pin P hP_tab
          have hii : ∀ h : H, h ≠ 1 → IsCyclic (fixedSubgroup φ h) := fun h hh => by
            have hh_ne1 : h.1 ≠ 1 := fun h1 => hh (Subtype.ext h1)
            have hh_cop : Nat.Coprime (orderOf h.1) p := by
              let _ : Fintype H := Fintype.ofFinite H
              have hd : orderOf h.1 ∣ Nat.card H := by
                change orderOf (H.subtype h) ∣ Nat.card H
                rw [orderOf_injective H.subtype Subtype.val_injective h, Nat.card_eq_fintype_card]
                exact orderOf_dvd_card
              exact (hp.coprime_iff_not_dvd.mpr hH_cop_p).symm.coprime_dvd_left hd
            have hloc_p : HasLocalConditionF K p := hasConditionF_tfae_proved.1.mp hKF p hp hp_dvd_K
            let emb : fixedSubgroup φ h →* Subgroup.centralizer ({h.1} : Set K) :=
              { toFun := fun a => ⟨a.1.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
                  rw [Set.mem_singleton_iff] at hw; subst hw
                  have ha := congr_arg Subtype.val a.2
                  change h.1 * a.1.1 * h.1⁻¹ = a.1.1 at ha
                  calc h.1 * a.1.1 = (h.1 * a.1.1 * h.1⁻¹) * h.1 := by group
                    _ = a.1.1 * h.1 := by rw [ha]⟩
                map_one' := Subtype.ext rfl
                map_mul' := fun _ _ => Subtype.ext rfl }
            have hemb_inj : Function.Injective emb := fun a b hab =>
              Subtype.ext (Subtype.ext (congr_arg (fun z : Subgroup.centralizer ({h.1} : Set K) => z.1) hab))
            have himg_p : IsPGroup p emb.range :=
              (P.isPGroup'.of_injective (fixedSubgroup φ h).subtype Subtype.val_injective).of_surjective
                emb.rangeRestrict emb.rangeRestrict_surjective
            obtain ⟨Q, hQ⟩ := himg_p.exists_le_sylow
            have hQ_cyc : IsCyclic Q := hloc_p h.1 hh_ne1 hh_cop Q
            have hImg_cyc : IsCyclic emb.range := isCyclic_of_le_main hQ hQ_cyc
            let eImg : fixedSubgroup φ h ≃* emb.range :=
              MulEquiv.ofBijective emb.rangeRestrict ⟨fun a b hab => hemb_inj (congr_arg Subtype.val hab), emb.rangeRestrict_surjective⟩
            exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective
          have hiii : ∀ x : P, x ≠ 1 → ∀ q : ℕ, q.Prime →
              ∀ Q : Sylow q (stabilizerSubgroup φ x), IsCyclic Q := fun x hx q hq Q => by
            have : Fact q.Prime := ⟨hq⟩
            by_cases hqp : q = p
            · subst hqp
              have hQ_card1 : Nat.card Q = 1 := by
                have h1 := Q.card_eq_multiplicity
                change Nat.card Q = pPart q (Nat.card (stabilizerSubgroup φ x)) at h1
                rw [h1]; unfold pPart
                have hnd : ¬ q ∣ Nat.card (stabilizerSubgroup φ x) := fun hd =>
                  hH_cop_p (hd.trans (Subgroup.card_subgroup_dvd_card (stabilizerSubgroup φ x)))
                rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
              have : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp hQ_card1).1
              exact inferInstance
            · have hx_ne1 : x.1 ≠ 1 := fun h1 => hx (Subtype.ext h1)
              have hx_cop : Nat.Coprime (orderOf x.1) q := by
                obtain ⟨k, hk⟩ := P.isPGroup'.exists_orderOf_eq_pow x
                have ho : orderOf x.1 = p ^ k := (orderOf_injective (P : Subgroup K).subtype Subtype.val_injective x).trans hk
                rw [ho]; exact ((Nat.coprime_primes hp hq).mpr (Ne.symm hqp)).pow_left k
              by_cases hq_dvd_K : q ∣ Nat.card K
              · have hloc_q : HasLocalConditionF K q := hasConditionF_tfae_proved.1.mp hKF q hq hq_dvd_K
                let emb : Q →* Subgroup.centralizer ({x.1} : Set K) :=
                  { toFun := fun u => ⟨u.1.1.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
                      rw [Set.mem_singleton_iff] at hw; subst hw
                      have hu := congr_arg Subtype.val u.1.2
                      change u.1.1.1 * x.1 * u.1.1.1⁻¹ = x.1 at hu
                      calc x.1 * u.1.1.1 = (u.1.1.1 * x.1 * u.1.1.1⁻¹) * u.1.1.1 := by rw [hu]
                        _ = u.1.1.1 * x.1 := by group⟩
                    map_one' := Subtype.ext rfl
                    map_mul' := fun _ _ => Subtype.ext rfl }
                have hemb_inj : Function.Injective emb := fun a b hab =>
                  Subtype.ext (Subtype.ext (Subtype.ext (congr_arg (fun z : Subgroup.centralizer ({x.1} : Set K) => z.1) hab)))
                have himg_q : IsPGroup q emb.range := Q.isPGroup'.of_surjective emb.rangeRestrict emb.rangeRestrict_surjective
                obtain ⟨QK, hQK⟩ := himg_q.exists_le_sylow
                have hQK_cyc : IsCyclic QK := hloc_q x.1 hx_ne1 hx_cop QK
                have hImg_cyc : IsCyclic emb.range := isCyclic_of_le_main hQK hQK_cyc
                let eImg : Q ≃* emb.range :=
                  MulEquiv.ofBijective emb.rangeRestrict ⟨fun a b hab => hemb_inj (congr_arg Subtype.val hab), emb.rangeRestrict_surjective⟩
                exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective
              · have hQ_card1 : Nat.card Q = 1 := by
                  have h1 := Q.card_eq_multiplicity
                  change Nat.card Q = pPart q (Nat.card (stabilizerSubgroup φ x)) at h1
                  rw [h1]; unfold pPart
                  have hnd : ¬ q ∣ Nat.card (stabilizerSubgroup φ x) := fun hd =>
                    hq_dvd_K (hd.trans ((Subgroup.card_subgroup_dvd_card _).trans (Subgroup.card_subgroup_dvd_card H)))
                  rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
                have : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp hQ_card1).1
                exact inferInstance
          have hP_nt : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hP_gt1
          exact SolvableRukolaineGen.semidirect p hp φ ⟨eK⟩ hH_gen hH_cop_p hP_nt P.isPGroup' hi hii hiii
        · -- NO nontrivial normal Sylow subgroup! Analyze F := fittingSubgroup K!
          push Not at hExNorm
          let F := fittingSubgroup K
          have hF_nilp : Group.IsNilpotent F := isNilpotent_fittingSubgroup
          have hF_ne : F ≠ ⊥ := by
            intro hb
            have hC := centralizer_fittingSubgroup_le_of_isSolvable hKSolv
            have htop : Subgroup.centralizer (F : Set K) = ⊤ := by
              rw [eq_top_iff]; intro g _; rw [Subgroup.mem_centralizer_iff]; intro x hx
              change x ∈ F at hx; rw [hb, Subgroup.mem_bot] at hx; rw [hx]; simp
            have hKbot : (⊤ : Subgroup K) = ⊥ := le_bot_iff.mp (hb ▸ htop ▸ hC)
            obtain ⟨x, hx⟩ := exists_ne (1 : K)
            exact hx (Subgroup.mem_bot.mp (hKbot ▸ Subgroup.mem_top x))
          have hKF : HasConditionF K := (hPartA K hKSolv).mp hKR |>.1
          by_cases hF_cyc : IsCyclic F
          · -- F is cyclic: derive a contradiction by constructing a nontrivial normal Sylow subgroup!
            exfalso
            -- Step 1: K / F ↪ MulAut F is abelian!
            let conjF : K →* MulAut F :=
              { toFun := fun g =>
                  { toFun := fun f => ⟨g * f.1 * g⁻¹, (fittingSubgroup_normal K).conj_mem f.1 f.2 g⟩
                    invFun := fun f => ⟨g⁻¹ * f.1 * g, by simpa [mul_assoc] using (fittingSubgroup_normal K).conj_mem' f.1 f.2 g⟩
                    left_inv := fun f => Subtype.ext (by group)
                    right_inv := fun f => Subtype.ext (by group)
                    map_mul' := fun a b => Subtype.ext (by
                      change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
                map_one' := by ext f; simp
                map_mul' := fun a b => by
                  ext f; change (a * b) * f.1 * (a * b)⁻¹ = a * (b * f.1 * b⁻¹) * a⁻¹
                  rw [mul_inv_rev]; simp only [mul_assoc] }
            have hconjF_ker : conjF.ker ≤ F := fun g hg =>
              centralizer_fittingSubgroup_le_of_isSolvable hKSolv (Subgroup.mem_centralizer_iff.mpr fun f hf => by
                have := congr_arg Subtype.val (MulEquiv.congr_fun hg ⟨f, hf⟩)
                change g * f * g⁻¹ = f at this
                calc f * g = (g * f * g⁻¹) * g := by rw [this]
                  _ = g * f := by group)
            have hAutF_ab : IsMulCommutative (MulAut F) := isMulCommutative_mulAut_of_isCyclic
            have hKF_ab : IsMulCommutative (K ⧸ F) := ⟨⟨fun a b => by
              obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
              obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
              rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
              apply hconjF_ker
              rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, hAutF_ab.is_comm.comm (conjF x) (conjF y),
                inv_mul_cancel]⟩⟩
            -- Step 2: Every odd Sylow subgroup of K is cyclic!
            have hOddSyl_cyc : ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ∀ Q : Sylow q K, IsCyclic Q := by
              intro q hq hq2 Q
              have hq_prime : q.Prime := Fact.out
              by_contra hQnc
              -- If q ∣ |K / F|, since K / F is abelian, K / F (hence K) surjects onto C_q, contradicting Lemma 2.5(2)!
              by_cases hq_KF : q ∣ Nat.card (K ⧸ F)
              · -- Build surjection K / F →* Multiplicative (ZMod q) (using Sylow q of abelian K / F)!
                obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow q (K ⧸ F)))
                have hR_norm : (R : Subgroup (K ⧸ F)).Normal :=
                  sylow_normal_of_isNilpotent_main (by
                    let : CommGroup (K ⧸ F) := { (inferInstance : Group (K ⧸ F)) with mul_comm := hKF_ab.is_comm.comm }
                    exact inferInstance) R
                have hR_cop : Nat.Coprime (Nat.card R) (R : Subgroup (K ⧸ F)).index := by
                  have h1 := R.card_eq_multiplicity; change Nat.card R = pPart q (Nat.card (K ⧸ F)) at h1
                  have h2 := Subgroup.card_mul_index (R : Subgroup (K ⧸ F))
                  rw [h1] at h2 ⊢; unfold pPart; apply Nat.Coprime.pow_left
                  rw [hq_prime.coprime_iff_not_dvd]; intro hd; rcases hd with ⟨m, hm⟩
                  have hmul : q * pPart q (Nat.card (K ⧸ F)) ∣ Nat.card (K ⧸ F) :=
                    ⟨m, by calc Nat.card (K ⧸ F) = pPart q (Nat.card (K ⧸ F)) * (R : Subgroup (K ⧸ F)).index := h2.symm
                      _ = pPart q (Nat.card (K ⧸ F)) * (q * m) := by rw [hm]
                      _ = q * pPart q (Nat.card (K ⧸ F)) * m := by ring⟩
                  unfold pPart at hmul; rw [← pow_succ'] at hmul
                  have hle := (hq_prime.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hmul; omega
                obtain ⟨M, hM_comp⟩ := Subgroup.exists_right_complement'_of_coprime hR_cop
                have hM_norm : M.Normal := by
                  constructor; intro x hx g; rw [hKF_ab.is_comm.comm g x, mul_inv_cancel_right]; exact hx
                -- (K / F) / M ≃* R is a nontrivial q-group, hence has a maximal subgroup of index q -> surjects onto C_q!
                have hR_gt1 : 1 < Nat.card R := by
                  have h1 := R.card_eq_multiplicity; change Nat.card R = pPart q (Nat.card (K ⧸ F)) at h1
                  rw [h1]; unfold pPart
                  have hge : 1 ≤ (Nat.card (K ⧸ F)).factorization q :=
                    (hq_prime.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hq_KF
                  exact lt_of_lt_of_le hq_prime.one_lt (Nat.le_self_pow (by omega) q)
                have hR_nt : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp hR_gt1
                -- A nontrivial finite q-group has a maximal subgroup L (coatom) of index q!
                have hex_coatom : ∃ L : Subgroup R, IsCoatom L := by
                  letI : Fintype (Subgroup R) := Fintype.ofFinite (Subgroup R)
                  let S : Finset (Subgroup R) := Finset.univ.filter (fun L : Subgroup R => L ≠ ⊤)
                  have hS_ne : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt bot_lt_top⟩⟩
                  obtain ⟨L, hLS, hLmax⟩ := Finset.exists_max_image S (fun L => Nat.card L) hS_ne
                  refine ⟨L, (Finset.mem_filter.mp hLS).2, fun M hLM => ?_⟩
                  by_contra hMne
                  have hMle := hLmax M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMne⟩)
                  have hEq := Subgroup.eq_of_le_of_card_ge (le_of_lt hLM) hMle
                  exact ne_of_lt hLM hEq
                obtain ⟨L, hL⟩ := hex_coatom
                have hL_norm : L.Normal :=
                  Subgroup.NormalizerCondition.normal_of_coatom L (by have := R.isPGroup'.isNilpotent; exact Group.normalizerCondition_of_isNilpotent) hL
                have hL_idx : L.index = q := R.isPGroup'.isCoatom_iff_index_eq_prime.mp hL
                have hRL_card : Nat.card (R ⧸ L) = q := by rw [← Subgroup.index_eq_card, hL_idx]
                have hRL_cyc : IsCyclic (R ⧸ L) := isCyclic_of_prime_card hRL_card
                obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := R ⧸ L)
                have hg_ord : orderOf g = q := (orderOf_eq_card_of_forall_mem_zpowers hg).trans hRL_card
                let eRL : (R ⧸ L) ≃* Multiplicative (ZMod q) :=
                  (MulEquiv.ofBijective
                    ({ toFun := fun u : Multiplicative (ZMod q) => g ^ (Multiplicative.toAdd u).val
                       map_one' := by simp
                       map_mul' := fun u v => by
                         change g ^ (Multiplicative.toAdd u + Multiplicative.toAdd v).val = _
                         rw [ZMod.val_add, ← pow_add]
                         have hmod := Nat.div_add_mod ((Multiplicative.toAdd u).val + (Multiplicative.toAdd v).val) q
                         have hgq : g ^ q = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hg_ord)
                         conv_rhs => rw [← hmod, pow_add, pow_mul, hgq, one_pow, one_mul] } :
                      Multiplicative (ZMod q) →* (R ⧸ L))
                    (bijective_of_injective_of_card_eq
                      (fun u v huv => by
                        have hmod := pow_eq_pow_iff_modEq.mp huv
                        rw [hg_ord, Nat.ModEq, Nat.mod_eq_of_lt (Multiplicative.toAdd u).val_lt,
                          Nat.mod_eq_of_lt (Multiplicative.toAdd v).val_lt] at hmod
                        exact Multiplicative.toAdd.injective (ZMod.val_injective q hmod))
                      (by rw [Nat.card_eq_fintype_card, hRL_card]; simp [ZMod.card]))).symm
                let eKFM_R : ((K ⧸ F) ⧸ M) ≃* R :=
                  (MulEquiv.ofBijective ((QuotientGroup.mk' M).comp (R : Subgroup (K ⧸ F)).subtype)
                    (bijective_of_injective_of_card_eq
                      (by
                        rw [injective_iff_map_eq_one]; intro x hx
                        have hxM : x.1 ∈ M := (QuotientGroup.eq_one_iff x.1).mp hx
                        exact Subtype.ext (Subgroup.disjoint_def.mp hM_comp.disjoint x.2 hxM))
                      (by
                        have hbij := (Subgroup.isComplement_iff_bijective (R : Subgroup (K ⧸ F)) M).mp (Subgroup.isComplement'_def.mp hM_comp)
                        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup M
                        have h2 : Nat.card R * Nat.card M = Nat.card (K ⧸ F) := by
                          rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ hbij)]
                        exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h2.trans h1)))).symm
                let φK : K →* Multiplicative (ZMod q) :=
                  eRL.toMonoidHom.comp ((QuotientGroup.mk' L).comp
                    (eKFM_R.toMonoidHom.comp ((QuotientGroup.mk' M).comp (QuotientGroup.mk' F))))
                have hφK_surj : Function.Surjective φK :=
                  eRL.surjective.comp ((QuotientGroup.mk'_surjective L).comp
                    (eKFM_R.surjective.comp ((QuotientGroup.mk'_surjective M).comp (QuotientGroup.mk'_surjective F))))
                have hq_dvd_K : q ∣ Nat.card K := hq_KF.trans ⟨Nat.card F, Subgroup.card_eq_card_quotient_mul_card_subgroup F⟩
                have hloc_q : HasLocalPropertyR K q := (lem_2_1_basics_proved.2.2.mp hKR) q hq_prime hq_dvd_K
                exact hq2 ((lem_2_5_small_support_proved q hq_prime Q hQnc hloc_q).2.2 ⟨φK, hφK_surj⟩).1
              · -- q ∤ |K / F|, so Q ≤ F is cyclic!
                have hQ_le_F : (Q : Subgroup K) ≤ F := by
                  intro x hxQ
                  obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow ⟨x, hxQ⟩
                  have hxk : (QuotientGroup.mk x : K ⧸ F) ^ (q ^ k) = 1 := by
                    rw [← QuotientGroup.mk_pow]
                    have h1 : x ^ (q ^ k) = 1 := by
                      have h0 := pow_orderOf_eq_one (⟨x, hxQ⟩ : Q)
                      rw [hk] at h0; exact congr_arg Subtype.val h0
                    rw [h1]; rfl
                  let _ : Fintype (K ⧸ F) := Fintype.ofFinite _
                  have hd1 : orderOf (QuotientGroup.mk x : K ⧸ F) ∣ q ^ k := orderOf_dvd_of_pow_eq_one hxk
                  have hd2 : orderOf (QuotientGroup.mk x : K ⧸ F) ∣ Nat.card (K ⧸ F) := by
                    rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
                  have hcop : Nat.Coprime (q ^ k) (Nat.card (K ⧸ F)) :=
                    (hq_prime.coprime_iff_not_dvd.mpr hq_KF).pow_left k
                  have hord1 : orderOf (QuotientGroup.mk x : K ⧸ F) = 1 :=
                    Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2)
                  exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp hord1)
                exact hQnc (isCyclic_of_le_main hQ_le_F hF_cyc)
            -- Step 3: Build the characteristic odd Hall subgroup B of K!
            -- F_odd := {x ∈ F | Odd (orderOf x)} ◁ K, K_pre := preimage of {y ∈ K/F | Odd (orderOf y)} ◁ K.
            -- In K_pre / F_odd, F / F_odd is a central cyclic 2-group (since |Aut(C_{2^a})| is a 2-group!),
            -- and the quotient K_pre / F is abelian of odd order, so K_pre / F_odd is NILPOTENT!
            -- Its odd Hall subgroup lifts to a normal odd Hall subgroup B ◁ K!
            let F_odd : Subgroup K :=
              { carrier := {x : K | x ∈ F ∧ Odd (orderOf x)}
                one_mem' := ⟨F.one_mem, by simp⟩
                mul_mem' := fun {a b} ⟨haF, haO⟩ ⟨hbF, hbO⟩ => by
                  refine ⟨F.mul_mem haF hbF, ?_⟩
                  have hcomm : Commute a b := congr_arg Subtype.val (hF_cyc.isMulCommutative.is_comm.comm ⟨a, haF⟩ ⟨b, hbF⟩)
                  have hdvd : orderOf (a * b) ∣ orderOf a * orderOf b := hcomm.orderOf_mul_dvd_mul_orderOf
                  exact (haO.mul hbO).of_dvd_nat hdvd
                inv_mem' := fun {a} ⟨haF, haO⟩ => ⟨F.inv_mem haF, by rwa [orderOf_inv]⟩ }
            have hF_odd_norm : F_odd.Normal := by
              constructor; intro x ⟨hxF, hxO⟩ g
              refine ⟨(fittingSubgroup_normal K).conj_mem x hxF g, ?_⟩
              have ho : orderOf (g * x * g⁻¹) = orderOf x :=
                orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x
              rwa [ho]
            let OddKF : Subgroup (K ⧸ F) :=
              { carrier := {q : K ⧸ F | Odd (orderOf q)}
                one_mem' := by simp
                mul_mem' := fun {a b} ha hb => by
                  have hcomm : Commute a b := hKF_ab.is_comm.comm a b
                  exact (ha.mul hb).of_dvd_nat hcomm.orderOf_mul_dvd_mul_orderOf
                inv_mem' := fun {a} ha => by change Odd (orderOf a⁻¹); rwa [orderOf_inv] }
            have hOddKF_norm : OddKF.Normal := by
              constructor; intro x hx g; rw [hKF_ab.is_comm.comm g x, mul_inv_cancel_right]; exact hx
            let K_pre : Subgroup K := OddKF.comap (QuotientGroup.mk' F)
            have hK_pre_norm : K_pre.Normal := hOddKF_norm.comap (QuotientGroup.mk' F)
            have hF_odd_le_Kpre : F_odd ≤ K_pre := fun x ⟨hxF, _⟩ => by
              change Odd (orderOf (QuotientGroup.mk x : K ⧸ F))
              rw [(QuotientGroup.eq_one_iff x).mpr hxF]; simp
            have hF_le_Kpre : F ≤ K_pre := fun x hxF => by
              change Odd (orderOf (QuotientGroup.mk x : K ⧸ F))
              rw [(QuotientGroup.eq_one_iff x).mpr hxF]; simp
            -- Define B := {x ∈ K_pre | Odd (orderOf (mk x : K / F_odd))}!
            -- Wait: let's prove K_pre / F_odd is NILPOTENT first!
            let QK := K_pre ⧸ F_odd.subgroupOf K_pre
            let FQ : Subgroup QK := (F.subgroupOf K_pre).map (QuotientGroup.mk' (F_odd.subgroupOf K_pre))
            have hF_odd_sub_norm : (F_odd.subgroupOf K_pre).Normal := Subgroup.normal_subgroupOf
            have hF_sub_norm : (F.subgroupOf K_pre).Normal := Subgroup.normal_subgroupOf
            have hFQ_norm : FQ.Normal := normal_map_mk'_main (F_odd.subgroupOf K_pre) (F.subgroupOf K_pre)
            -- FQ is a cyclic 2-group!
            have hFQ_cyc : IsCyclic FQ := by
              let f : F →* FQ :=
                { toFun := fun a => ⟨QuotientGroup.mk ⟨a.1, hF_le_Kpre a.2⟩, ⟨⟨a.1, hF_le_Kpre a.2⟩, a.2, rfl⟩⟩
                  map_one' := Subtype.ext rfl
                  map_mul' := fun _ _ => Subtype.ext rfl }
              exact isCyclic_of_surjective f (by rintro ⟨_, ⟨a, ha, rfl⟩⟩; exact ⟨⟨a.1, ha⟩, rfl⟩)
            have hFQ_2 : IsPGroup 2 FQ := by
              have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
              rw [IsPGroup.iff_orderOf]
              intro u
              rcases u.2 with ⟨a, haF, ha_eq⟩
              -- Decompose orderOf a.1 = 2^e * m (m odd); then (a.1)^(2^e) ∈ F_odd, so u^(2^e) = 1!
              let m0 := orderOf a.1
              let e := m0.factorization 2
              have h2e_dvd : 2 ^ e ∣ m0 := Nat.ordProj_dvd m0 2
              let oddPart := m0 / 2 ^ e
              have hm0_eq : 2 ^ e * oddPart = m0 := Nat.mul_div_cancel' h2e_dvd
              have hodd_part : Odd oddPart := by
                rw [Nat.odd_iff]
                by_contra hev
                have h2d : 2 ∣ oddPart := by omega
                rcases h2d with ⟨t, ht⟩
                have hmul : 2 ^ (e + 1) ∣ m0 := ⟨t, by rw [pow_succ, ← hm0_eq, ht]; ring⟩
                have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (show m0 ≠ 0 from (orderOf_pos a.1).ne')).mp hmul
                dsimp only [e] at hle; omega
              have ha2e_odd : a.1 ^ (2 ^ e) ∈ F_odd := by
                refine ⟨F.pow_mem haF (2 ^ e), ?_⟩
                rw [orderOf_pow, show Nat.gcd (orderOf a.1) (2 ^ e) = 2 ^ e from Nat.gcd_eq_right h2e_dvd]
                exact hodd_part
              have hu_pow : u ^ (2 ^ e) = 1 := by
                apply Subtype.ext; rw [Subgroup.coe_pow, ← ha_eq]
                change (QuotientGroup.mk (a ^ (2 ^ e)) : QK) = 1
                exact (QuotientGroup.eq_one_iff _).mpr ha2e_odd
              obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hu_pow)
              exact ⟨j, hj⟩
            -- QK / FQ has odd order (embeds into OddKF)!
            have hQKFQ_odd : Odd (Nat.card (QK ⧸ FQ)) := by
              let π : QK →* OddKF :=
                QuotientGroup.lift (F_odd.subgroupOf K_pre)
                  ({ toFun := fun g => ⟨QuotientGroup.mk g.1, g.2⟩
                     map_one' := Subtype.ext rfl
                     map_mul' := fun _ _ => Subtype.ext rfl } : K_pre →* OddKF)
                  (fun g hg => Subtype.ext ((QuotientGroup.eq_one_iff g.1).mpr hg.1))
              have hπ_ker : π.ker = FQ := by
                ext q; induction q using QuotientGroup.induction_on with
                | H g =>
                  rw [MonoidHom.mem_ker]
                  change (⟨QuotientGroup.mk g.1, g.2⟩ : OddKF) = 1 ↔ QuotientGroup.mk g ∈ FQ
                  rw [Subtype.ext_iff]
                  change (QuotientGroup.mk g.1 : K ⧸ F) = 1 ↔ QuotientGroup.mk g ∈ FQ
                  rw [QuotientGroup.eq_one_iff]
                  constructor
                  · intro hgF; exact ⟨g, hgF, rfl⟩
                  · rintro ⟨a, haF, hag⟩
                    have hdiff : a⁻¹ * g ∈ F_odd.subgroupOf K_pre := QuotientGroup.eq.mp hag
                    have : g.1 = a.1 * (a.1⁻¹ * g.1) := by group
                    rw [this]; exact F.mul_mem haF hdiff.1
              have hOddKF_odd : Odd (Nat.card OddKF) := by
                rw [Nat.odd_iff]; by_contra hev
                have h2d : 2 ∣ Nat.card OddKF := by omega
                obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h2d
                have hord : orderOf x.1 = 2 := (orderOf_injective OddKF.subtype Subtype.val_injective x).trans hx
                have hodd : Odd (orderOf x.1) := x.2; rw [hord] at hodd; exact absurd hodd (by decide)
              have hdvd : Nat.card (QK ⧸ FQ) ∣ Nat.card OddKF := by
                rw [← hπ_ker, Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv]
                exact Subgroup.card_subgroup_dvd_card π.range
              exact hOddKF_odd.of_dvd_nat hdvd
            -- FQ ≤ Z(QK) because Aut(cyclic 2-group) is a 2-group, while QK / FQ has odd order!
            have hFQ_cent : FQ ≤ Subgroup.center QK := by
              intro y hyFQ
              rw [Subgroup.mem_center_iff]; intro g
              -- Conjugation by g on FQ is an automorphism of cyclic 2-group FQ; its order divides both 2-power (|Aut FQ|) and odd (|QK/FQ|)!
              let conjFQ : QK →* MulAut FQ :=
                { toFun := fun q =>
                    { toFun := fun u => ⟨q * u.1 * q⁻¹, hFQ_norm.conj_mem u.1 u.2 q⟩
                      invFun := fun u => ⟨q⁻¹ * u.1 * q, by simpa [mul_assoc] using hFQ_norm.conj_mem' u.1 u.2 q⟩
                      left_inv := fun u => Subtype.ext (by group)
                      right_inv := fun u => Subtype.ext (by group)
                      map_mul' := fun a b => Subtype.ext (by
                        change q * (a.1 * b.1) * q⁻¹ = (q * a.1 * q⁻¹) * (q * b.1 * q⁻¹); group) }
                  map_one' := by ext u; simp
                  map_mul' := fun a b => by
                    ext u
                    change (a * b) * u.1 * (a * b)⁻¹ = a * (b * u.1 * b⁻¹) * a⁻¹
                    rw [show (a * b)⁻¹ = b⁻¹ * a⁻¹ from mul_inv_rev a b]; simp only [mul_assoc] }
              -- conjFQ factors through QK / FQ (since FQ is cyclic, hence abelian)!
              have hFQ_le_ker : FQ ≤ conjFQ.ker := fun u hu => by
                apply MulEquiv.ext; intro v; apply Subtype.ext
                change u * v.1 * u⁻¹ = v.1
                have hcomm : u * v.1 = v.1 * u := congr_arg Subtype.val (hFQ_cyc.isMulCommutative.is_comm.comm ⟨u, hu⟩ v)
                rw [hcomm]; group
              have hord_odd : Odd (orderOf (conjFQ g)) := by
                let φ' : (QK ⧸ FQ) →* MulAut FQ := QuotientGroup.lift FQ conjFQ hFQ_le_ker
                have h1 : conjFQ g = φ' (QuotientGroup.mk g) := rfl
                rw [h1]
                let _ : Fintype (QK ⧸ FQ) := Fintype.ofFinite _
                have hd1 : orderOf (φ' (QuotientGroup.mk g)) ∣ orderOf (QuotientGroup.mk g : QK ⧸ FQ) := orderOf_map_dvd φ' _
                have hd2 : orderOf (QuotientGroup.mk g : QK ⧸ FQ) ∣ Nat.card (QK ⧸ FQ) := by
                  rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
                exact hQKFQ_odd.of_dvd_nat (hd1.trans hd2)
              -- |MulAut FQ| is a 2-power (since FQ is a cyclic 2-group of order 2^a, φ(2^a) ∣ 2^a)!
              have hord_2pow : ∃ k : ℕ, orderOf (conjFQ g) = 2 ^ k := by
                by_cases hFQ1 : Nat.card FQ ≤ 1
                · have hpos : 0 < Nat.card FQ := Nat.card_pos
                  have hss : Subsingleton FQ := (Nat.card_eq_one_iff_unique.mp (by omega)).1
                  have h1 : conjFQ g = 1 := MulEquiv.ext fun u => hss.elim _ _
                  exact ⟨0, by rw [h1, orderOf_one, pow_zero]⟩
                · push Not at hFQ1
                  obtain ⟨a, ha⟩ := hFQ_2.exists_card_eq
                  have ha1 : 1 ≤ a := by
                    by_contra h0; push Not at h0; have : a = 0 := by omega
                    rw [this, pow_zero] at ha; omega
                  obtain ⟨gF, hgF⟩ := IsCyclic.exists_generator (α := FQ)
                  have hgF_ord : orderOf gF = 2 ^ a := (orderOf_eq_card_of_forall_mem_zpowers hgF).trans ha
                  have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by decide)⟩
                  let eFZ : FQ ≃* Multiplicative (ZMod (2 ^ a)) :=
                    (MulEquiv.ofBijective
                      ({ toFun := fun u : Multiplicative (ZMod (2 ^ a)) => gF ^ (Multiplicative.toAdd u).val
                         map_one' := by simp
                         map_mul' := fun u v => by
                           change gF ^ (Multiplicative.toAdd u + Multiplicative.toAdd v).val = _
                           rw [ZMod.val_add, ← pow_add]
                           have hmod := Nat.div_add_mod ((Multiplicative.toAdd u).val + (Multiplicative.toAdd v).val) (2 ^ a)
                           have hgF_pow : gF ^ (2 ^ a) = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hgF_ord)
                           conv_rhs => rw [← hmod, pow_add, pow_mul, hgF_pow, one_pow, one_mul] } :
                        Multiplicative (ZMod (2 ^ a)) →* FQ)
                      (bijective_of_injective_of_card_eq
                        (fun u v huv => by
                          have hmod := pow_eq_pow_iff_modEq.mp huv
                          rw [hgF_ord, Nat.ModEq, Nat.mod_eq_of_lt (Multiplicative.toAdd u).val_lt,
                            Nat.mod_eq_of_lt (Multiplicative.toAdd v).val_lt] at hmod
                          exact Multiplicative.toAdd.injective (ZMod.val_injective (2 ^ a) hmod))
                        (by rw [Nat.card_eq_fintype_card, ha]; simp [ZMod.card]))).symm
                  let toU : MulAut FQ →* (ZMod (2 ^ a))ˣ :=
                    { toFun := fun ψ =>
                        let c := Multiplicative.toAdd (eFZ (ψ (eFZ.symm (Multiplicative.ofAdd 1))))
                        let d := Multiplicative.toAdd (eFZ (ψ⁻¹ (eFZ.symm (Multiplicative.ofAdd 1))))
                        have hmc : ∀ ψ' : MulAut FQ, ∀ u : ZMod (2 ^ a),
                            Multiplicative.toAdd (eFZ (ψ' (eFZ.symm (Multiplicative.ofAdd u)))) =
                            u * Multiplicative.toAdd (eFZ (ψ' (eFZ.symm (Multiplicative.ofAdd 1)))) := fun ψ' u => by
                          have hu : (Multiplicative.ofAdd u : Multiplicative (ZMod (2 ^ a))) = (Multiplicative.ofAdd 1) ^ u.val := by
                            apply Multiplicative.toAdd.injective
                            rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
                          rw [hu, map_pow, map_pow, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
                        ⟨c, d,
                          by have h1 := hmc ψ⁻¹ c; rw [ofAdd_toAdd, eFZ.symm_apply_apply] at h1
                             have h2 : ψ⁻¹ (ψ (eFZ.symm (Multiplicative.ofAdd 1))) = eFZ.symm (Multiplicative.ofAdd 1) := by simp
                             rw [h2, eFZ.apply_symm_apply, toAdd_ofAdd] at h1; exact h1.symm,
                          by have h1 := hmc ψ d; rw [ofAdd_toAdd, eFZ.symm_apply_apply] at h1
                             have h2 : ψ (ψ⁻¹ (eFZ.symm (Multiplicative.ofAdd 1))) = eFZ.symm (Multiplicative.ofAdd 1) := by simp
                             rw [h2, eFZ.apply_symm_apply, toAdd_ofAdd] at h1; exact h1.symm⟩
                      map_one' := Units.ext (by simp)
                      map_mul' := fun ψ₁ ψ₂ => Units.ext (by
                        change Multiplicative.toAdd (eFZ (ψ₁ (ψ₂ (eFZ.symm (Multiplicative.ofAdd 1))))) = _
                        set u := Multiplicative.toAdd (eFZ (ψ₂ (eFZ.symm (Multiplicative.ofAdd 1))))
                        have h1 : ψ₂ (eFZ.symm (Multiplicative.ofAdd 1)) = eFZ.symm (Multiplicative.ofAdd u) := by
                          apply eFZ.injective; simp [u]
                        conv_lhs => rw [h1]
                        have hu : (Multiplicative.ofAdd u : Multiplicative (ZMod (2 ^ a))) = (Multiplicative.ofAdd 1) ^ u.val := by
                          apply Multiplicative.toAdd.injective
                          rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
                        conv_lhs => rw [hu, map_pow, map_pow, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
                        exact mul_comm _ _) }
                  have htoU_inj : Function.Injective toU := by
                    rw [injective_iff_map_eq_one]; intro ψ hψ
                    have h1 : Multiplicative.toAdd (eFZ (ψ (eFZ.symm (Multiplicative.ofAdd 1)))) = 1 := congr_arg Units.val hψ
                    apply MulEquiv.ext; intro y
                    let u := Multiplicative.toAdd (eFZ y)
                    have hy : y = eFZ.symm (Multiplicative.ofAdd u) := by apply eFZ.injective; simp [u]
                    have hu : (Multiplicative.ofAdd u : Multiplicative (ZMod (2 ^ a))) = (Multiplicative.ofAdd 1) ^ u.val := by
                      apply Multiplicative.toAdd.injective
                      rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
                    rw [hy, hu, map_pow, map_pow]; apply eFZ.injective
                    rw [map_pow, MulAut.one_apply, map_pow, eFZ.apply_symm_apply]
                    have hψ1 : eFZ (ψ (eFZ.symm (Multiplicative.ofAdd 1))) = Multiplicative.ofAdd 1 :=
                      Multiplicative.toAdd.injective (h1.trans (toAdd_ofAdd 1).symm)
                    rw [hψ1]
                  let _ : Fintype (ZMod (2 ^ a))ˣ := Fintype.ofFinite _
                  have hdvd : orderOf (conjFQ g) ∣ 2 ^ (a - 1) := by
                    have h1 : orderOf (toU (conjFQ g)) ∣ Fintype.card (ZMod (2 ^ a))ˣ := orderOf_dvd_card
                    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega),
                      show 2 ^ (a - 1) * (2 - 1) = 2 ^ (a - 1) by simp, orderOf_injective toU htoU_inj (conjFQ g)] at h1
                    exact h1
                  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
                  exact ⟨j, hj⟩
              obtain ⟨k, hk⟩ := hord_2pow
              have hk0 : k = 0 := by
                by_contra hne
                have h2d : 2 ∣ orderOf (conjFQ g) := hk ▸ dvd_pow_self 2 hne
                rw [Nat.odd_iff] at hord_odd; rcases h2d with ⟨t, ht⟩; omega
              rw [hk0, pow_zero] at hk
              have h1 : conjFQ g = 1 := orderOf_eq_one_iff.mp hk
              have hy' := congr_arg Subtype.val (MulEquiv.congr_fun h1 ⟨y, hyFQ⟩)
              change g * y * g⁻¹ = y at hy'
              calc g * y = (g * y * g⁻¹) * g := by group
                _ = y * g := by rw [hy']
            -- Since FQ ≤ Z(QK) and QK / FQ is abelian (embeds into K / F), QK is NILPOTENT (in fact class ≤ 2)!
            -- Even simpler: since FQ is a central 2-group and QK / FQ has odd order, by Schur-Zassenhaus
            -- FQ has a complement Bbar ◁ QK (which is the unique, hence characteristic, odd Hall subgroup of QK)!
            have hFQ_cop : Nat.Coprime (Nat.card FQ) FQ.index := by
              rw [Subgroup.index_eq_card]
              obtain ⟨a, ha⟩ := hFQ_2.exists_card_eq
              rw [ha]; apply Nat.Coprime.pow_left
              rw [Nat.prime_two.coprime_iff_not_dvd]; intro h2d
              rcases h2d with ⟨t, ht⟩; rw [Nat.odd_iff] at hQKFQ_odd; omega
            obtain ⟨Bbar, hBbar_comp⟩ := Subgroup.exists_right_complement'_of_coprime hFQ_cop
            have hBbar_odd : Odd (Nat.card Bbar) := by
              have hbij := (Subgroup.isComplement_iff_bijective FQ Bbar).mp (Subgroup.isComplement'_def.mp hBbar_comp)
              have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup FQ
              have h2 : Nat.card FQ * Nat.card Bbar = Nat.card QK := by
                rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ hbij)]
              have hEq : Nat.card Bbar = Nat.card (QK ⧸ FQ) :=
                Nat.eq_of_mul_eq_mul_left Nat.card_pos (h2.trans (h1.trans (mul_comm _ _)))
              rwa [hEq]
            -- Bbar = {q : QK | Odd (orderOf q)}! Hence Bbar is CHARACTERISTIC in QK!
            have hBbar_char : ∀ q : QK, q ∈ Bbar ↔ Odd (orderOf q) := fun q => by
              constructor
              · intro hq
                let _ : Fintype Bbar := Fintype.ofFinite Bbar
                have hd : orderOf q ∣ Nat.card Bbar := by
                  change orderOf (Bbar.subtype ⟨q, hq⟩) ∣ Nat.card Bbar
                  rw [orderOf_injective Bbar.subtype Subtype.val_injective ⟨q, hq⟩, Nat.card_eq_fintype_card]
                  exact orderOf_dvd_card
                exact hBbar_odd.of_dvd_nat hd
              · intro hq_odd
                have hmul := ((isComplement'_iff_disj_mul _ _).mp hBbar_comp).2
                have : q ∈ (FQ : Set QK) * (Bbar : Set QK) := by rw [hmul]; trivial
                rcases Set.mem_mul.mp this with ⟨u, hu, b, hb, rfl⟩
                have hcomm : Commute u b := (Subgroup.mem_center_iff.mp (hFQ_cent hu) b).symm
                -- Show u = 1: b has odd order, u * b has odd order, and u commutes with b, so u has odd order AND 2-power order!
                have hb_odd : Odd (orderOf b) := by
                  let _ : Fintype Bbar := Fintype.ofFinite Bbar
                  have hd : orderOf b ∣ Nat.card Bbar := by
                    change orderOf (Bbar.subtype ⟨b, hb⟩) ∣ Nat.card Bbar
                    rw [orderOf_injective Bbar.subtype Subtype.val_injective ⟨b, hb⟩, Nat.card_eq_fintype_card]
                    exact orderOf_dvd_card
                  exact hBbar_odd.of_dvd_nat hd
                have hu_odd : Odd (orderOf u) := by
                  have hcomm2 : Commute (u * b) b⁻¹ := (hcomm.mul_left (Commute.refl b)).inv_right
                  have hu_eq : u = (u * b) * b⁻¹ := by group
                  rw [hu_eq]
                  exact (hq_odd.mul (by rwa [orderOf_inv])).of_dvd_nat hcomm2.orderOf_mul_dvd_mul_orderOf
                obtain ⟨j, hj⟩ := hFQ_2.exists_orderOf_eq_pow ⟨u, hu⟩
                have ho : orderOf u = 2 ^ j := (orderOf_injective FQ.subtype Subtype.val_injective ⟨u, hu⟩).trans hj
                have hj0 : j = 0 := by
                  by_contra hne
                  have h2d : 2 ∣ orderOf u := ho ▸ dvd_pow_self 2 hne
                  rcases h2d with ⟨t, ht⟩; rw [Nat.odd_iff] at hu_odd; omega
                rw [hj0, pow_zero] at ho
                rw [orderOf_eq_one_iff.mp ho, one_mul]; exact hb
            -- Lift Bbar to B ≤ K_pre ≤ K! B is a normal odd Hall subgroup of K!
            let B : Subgroup K := (Bbar.comap (QuotientGroup.mk' (F_odd.subgroupOf K_pre))).map K_pre.subtype
            have hB_norm : B.Normal := by
              constructor; intro x hx g
              rcases hx with ⟨y, hyB, rfl⟩
              have hgy_Kpre : g * y.1 * g⁻¹ ∈ K_pre := hK_pre_norm.conj_mem y.1 y.2 g
              refine ⟨⟨g * y.1 * g⁻¹, hgy_Kpre⟩, ?_, rfl⟩
              change QuotientGroup.mk ⟨g * y.1 * g⁻¹, hgy_Kpre⟩ ∈ Bbar
              rw [hBbar_char]
              -- Conjugation by g induces an automorphism of QK, preserving orderOf!
              let αg : MulAut QK :=
                let φ1 : K_pre →* K_pre :=
                  { toFun := fun u => ⟨g * u.1 * g⁻¹, hK_pre_norm.conj_mem u.1 u.2 g⟩
                    map_one' := Subtype.ext (by simp)
                    map_mul' := fun a b => Subtype.ext (by
                      change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
                let φ2 : K_pre →* K_pre :=
                  { toFun := fun u => ⟨g⁻¹ * u.1 * g, by simpa [mul_assoc] using hK_pre_norm.conj_mem' u.1 u.2 g⟩
                    map_one' := Subtype.ext (by simp)
                    map_mul' := fun a b => Subtype.ext (by
                      change g⁻¹ * (a.1 * b.1) * g = (g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g); group) }
                { toFun := QuotientGroup.lift (F_odd.subgroupOf K_pre) ((QuotientGroup.mk' _).comp φ1)
                    (fun u hu => (QuotientGroup.eq_one_iff _).mpr (hF_odd_norm.conj_mem u.1 hu g))
                  invFun := QuotientGroup.lift (F_odd.subgroupOf K_pre) ((QuotientGroup.mk' _).comp φ2)
                    (fun u hu => (QuotientGroup.eq_one_iff _).mpr (by
                      change g⁻¹ * u.1 * g ∈ F_odd
                      have h := hF_odd_norm.conj_mem' u.1 hu g
                      simpa [mul_assoc] using h))
                  left_inv := fun q => by
                    induction q using QuotientGroup.induction_on with
                    | H u => change QuotientGroup.mk (φ2 (φ1 u)) = QuotientGroup.mk u; congr 1; ext; change g⁻¹ * (g * u.1 * g⁻¹) * g = u.1; group
                  right_inv := fun q => by
                    induction q using QuotientGroup.induction_on with
                    | H u => change QuotientGroup.mk (φ1 (φ2 u)) = QuotientGroup.mk u; congr 1; ext; change g * (g⁻¹ * u.1 * g) * g⁻¹ = u.1; group
                  map_mul' := map_mul _ }
              have hord_eq : orderOf (QuotientGroup.mk ⟨g * y.1 * g⁻¹, hgy_Kpre⟩ : QK) = orderOf (QuotientGroup.mk y : QK) :=
                orderOf_injective αg.toMonoidHom αg.injective (QuotientGroup.mk y)
              rw [hord_eq]; exact (hBbar_char _).mp hyB
            have hB_odd : Odd (Nat.card B) := by
              have eB : (Bbar.comap (QuotientGroup.mk' (F_odd.subgroupOf K_pre))) ≃* B :=
                (Bbar.comap (QuotientGroup.mk' (F_odd.subgroupOf K_pre))).equivMapOfInjective K_pre.subtype Subtype.val_injective
              rw [← Nat.card_congr eB.toEquiv]
              let πB : (Bbar.comap (QuotientGroup.mk' (F_odd.subgroupOf K_pre))) →* Bbar :=
                { toFun := fun u => ⟨QuotientGroup.mk u.1, u.2⟩
                  map_one' := Subtype.ext rfl
                  map_mul' := fun _ _ => Subtype.ext rfl }
              have hπB_surj : Function.Surjective πB := fun ⟨q, hq⟩ => by
                obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨⟨u, hq⟩, rfl⟩
              have hker_card : Nat.card πB.ker = Nat.card F_odd := by
                refine Nat.card_congr
                  { toFun := fun ⟨u, hu⟩ => ⟨u.1.1, (QuotientGroup.eq_one_iff u.1).mp (congr_arg Subtype.val hu)⟩
                    invFun := fun ⟨x, hx⟩ => ⟨⟨⟨x, hF_odd_le_Kpre hx⟩, by
                      change (QuotientGroup.mk ⟨x, hF_odd_le_Kpre hx⟩ : QK) ∈ Bbar
                      have h1 : (QuotientGroup.mk ⟨x, hF_odd_le_Kpre hx⟩ : QK) = 1 := (QuotientGroup.eq_one_iff _).mpr hx
                      rw [h1]; exact Bbar.one_mem⟩,
                      Subtype.ext ((QuotientGroup.eq_one_iff _).mpr hx)⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
              have hF_odd_odd : Odd (Nat.card F_odd) := by
                rw [Nat.odd_iff]; by_contra hev
                have h2d : 2 ∣ Nat.card F_odd := by omega
                obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h2d
                have ho : orderOf x.1 = 2 := (orderOf_injective F_odd.subtype Subtype.val_injective x).trans hx
                have := x.2.2; rw [ho] at this; exact absurd this (by decide)
              have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup πB.ker
              rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πB hπB_surj).toEquiv, hker_card] at hm
              rw [hm]; exact hBbar_odd.mul hF_odd_odd
            -- Index [K : B] is a power of 2!
            have hB_idx_2pow : ∀ (q : ℕ), q.Prime → q ≠ 2 → ¬ q ∣ B.index := by
              intro q hq hq2 hq_idx
              -- [K : B] = [K : K_pre] * [K_pre : B] = [K/F : OddKF] * [QK : Bbar] = [K/F : OddKF] * |FQ|!
              have hKpre_idx_2pow : ¬ q ∣ K_pre.index := by
                have h1 : K_pre.index = OddKF.index := by
                  rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
                  refine Nat.card_congr (QuotientGroup.quotientMulEquivOfEq (by rfl) |>.toEquiv.trans ?_)
                  exact
                    { toFun := Quotient.lift (fun x : K => QuotientGroup.mk (QuotientGroup.mk x : K ⧸ F)) (fun a b hab => by
                        have h1 : a⁻¹ * b ∈ K_pre := QuotientGroup.leftRel_apply.mp hab
                        apply QuotientGroup.eq.mpr; exact h1)
                      invFun := Quotient.lift (Quotient.lift (fun x : K => QuotientGroup.mk x) (fun a b hab => by
                        have h1 : a⁻¹ * b ∈ F := QuotientGroup.leftRel_apply.mp hab
                        apply QuotientGroup.eq.mpr; exact hF_le_Kpre h1)) (fun x y hxy => by
                        induction x using QuotientGroup.induction_on with
                        | H a =>
                          induction y using QuotientGroup.induction_on with
                          | H b =>
                            have h1 : (QuotientGroup.mk a : K ⧸ F)⁻¹ * QuotientGroup.mk b ∈ OddKF := QuotientGroup.leftRel_apply.mp hxy
                            apply QuotientGroup.eq.mpr; exact h1)
                      left_inv := fun q0 => by induction q0 using QuotientGroup.induction_on with | H a => rfl
                      right_inv := fun q0 => by
                        induction q0 using QuotientGroup.induction_on with
                        | H y => induction y using QuotientGroup.induction_on with | H a => rfl }
                rw [h1]
                intro hd
                have : Fact q.Prime := ⟨hq⟩
                -- (K/F) / OddKF is a 2-group (every element has 2-power order)!
                obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := (K ⧸ F) ⧸ OddKF) q (by rwa [← Subgroup.index_eq_card])
                obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
                -- Decompose orderOf y = 2^e * m (m odd): y^(2^e) ∈ OddKF, so z^(2^e) = 1!
                let m0 := orderOf y
                let e := m0.factorization 2
                have h2e_dvd : 2 ^ e ∣ m0 := Nat.ordProj_dvd m0 2
                let oddPart := m0 / 2 ^ e
                have hm0_eq : 2 ^ e * oddPart = m0 := Nat.mul_div_cancel' h2e_dvd
                have hodd_part : Odd oddPart := by
                  rw [Nat.odd_iff]; by_contra hev
                  have h2d : 2 ∣ oddPart := by omega
                  rcases h2d with ⟨t, ht⟩
                  have hmul : 2 ^ (e + 1) ∣ m0 := ⟨t, by rw [pow_succ, ← hm0_eq, ht]; ring⟩
                  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (show m0 ≠ 0 from (orderOf_pos y).ne')).mp hmul; dsimp only [e] at hle; omega
                have hy2e : y ^ (2 ^ e) ∈ OddKF := by
                  change Odd (orderOf (y ^ (2 ^ e)))
                  rw [orderOf_pow, show Nat.gcd (orderOf y) (2 ^ e) = 2 ^ e from Nat.gcd_eq_right h2e_dvd]
                  exact hodd_part
                have hz2e : (QuotientGroup.mk y : (K ⧸ F) ⧸ OddKF) ^ (2 ^ e) = 1 := by
                  rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hy2e
                have hqd2 : q ∣ 2 ^ e := hz ▸ orderOf_dvd_of_pow_eq_one hz2e
                exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqd2))
              have hB_le_Kpre : B ≤ K_pre := fun x hx => by rcases hx with ⟨y, _, rfl⟩; exact y.2
              have hidx_mul : B.index = K_pre.index * (B.subgroupOf K_pre).index := by
                have h1 := Subgroup.card_mul_index B
                have h2 := Subgroup.card_mul_index K_pre
                have h3 := Subgroup.card_mul_index (B.subgroupOf K_pre)
                have hB_eq : Nat.card (B.subgroupOf K_pre) = Nat.card B :=
                  Nat.card_congr (Equiv.mk (fun u => ⟨u.1.1, u.2⟩) (fun u => ⟨⟨u.1, hB_le_Kpre u.2⟩, u.2⟩) (fun _ => rfl) (fun _ => rfl))
                rw [hB_eq] at h3
                have hpos : 0 < Nat.card B := Nat.card_pos
                nlinarith
              have hBK_idx : (B.subgroupOf K_pre).index = Nat.card FQ := by
                have h1 : B.subgroupOf K_pre = Bbar.comap (QuotientGroup.mk' (F_odd.subgroupOf K_pre)) := by
                  ext u; simp [B, Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.mem_comap]
                rw [h1, Subgroup.index_eq_card]
                have e1 : (K_pre ⧸ Bbar.comap (QuotientGroup.mk' (F_odd.subgroupOf K_pre))) ≃ (QK ⧸ Bbar) :=
                  { toFun := Quotient.lift (fun u : K_pre => QuotientGroup.mk (QuotientGroup.mk u : QK)) (fun a b hab => by
                      apply QuotientGroup.eq.mpr; simpa using QuotientGroup.leftRel_apply.mp hab)
                    invFun := Quotient.lift (Quotient.lift (fun u : K_pre => QuotientGroup.mk u) (fun a b hab => by
                      apply QuotientGroup.eq.mpr
                      change QuotientGroup.mk (a⁻¹ * b) ∈ Bbar
                      rw [(QuotientGroup.eq_one_iff _).mpr (QuotientGroup.leftRel_apply.mp hab)]; exact Bbar.one_mem)) (fun x y hxy => by
                      induction x using QuotientGroup.induction_on with
                      | H a => induction y using QuotientGroup.induction_on with | H b =>
                        apply QuotientGroup.eq.mpr; simpa [Subgroup.mem_comap] using QuotientGroup.leftRel_apply.mp hxy)
                    left_inv := fun q0 => by induction q0 using QuotientGroup.induction_on with | H a => rfl
                    right_inv := fun q0 => by
                      induction q0 using QuotientGroup.induction_on with
                      | H y => induction y using QuotientGroup.induction_on with | H a => rfl }
                rw [Nat.card_congr e1]
                have hbij := (Subgroup.isComplement_iff_bijective FQ Bbar).mp (Subgroup.isComplement'_def.mp hBbar_comp)
                have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup Bbar
                have h3 : Nat.card FQ * Nat.card Bbar = Nat.card QK := by
                  rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ hbij)]
                exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h2.symm.trans h3.symm)
              rw [hidx_mul, hBK_idx] at hq_idx
              rcases hq.dvd_mul.mp hq_idx with h1 | h2
              · exact hKpre_idx_2pow h1
              · obtain ⟨a, ha⟩ := hFQ_2.exists_card_eq; rw [ha] at h2
                exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
            -- Now case split on B = ⊥ vs B ≠ ⊥!
            by_cases hBbot : B = ⊥
            · -- B = ⊥, so |K| = B.index has NO odd prime factors -> K is a nontrivial 2-group!
              have hK_2p : IsPGroup 2 K := by
                have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
                rw [IsPGroup.iff_card]
                have hB1 : Nat.card B = 1 := by rw [hBbot]; exact Subgroup.card_bot
                have hK_idx : Nat.card K = B.index := by
                  have hm := Subgroup.card_mul_index B; rw [hB1, one_mul] at hm; exact hm.symm
                refine ⟨(Nat.card K).factorization 2, ?_⟩
                apply Nat.eq_of_factorization_eq Nat.card_pos.ne' (pow_ne_zero _ (by decide))
                intro q
                by_cases hq2 : q = 2
                · subst hq2; rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
                · rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hq2]
                  by_cases hq : q.Prime
                  · exact Nat.factorization_eq_zero_of_not_dvd (hK_idx ▸ hB_idx_2pow q hq hq2)
                  · exact Nat.factorization_eq_zero_of_not_prime _ hq
              have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
              obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 K))
              have hP2_top : (P2 : Subgroup K) = ⊤ := Subgroup.eq_top_of_card_eq _ (by
                have h1 := P2.card_eq_multiplicity; change Nat.card P2 = pPart 2 (Nat.card K) at h1
                obtain ⟨e, he⟩ := hK_2p.exists_card_eq
                rw [h1, he]; unfold pPart; rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same])
              have hb := hExNorm 2 Nat.prime_two P2 (hP2_top ▸ Subgroup.normal_top)
              have h1 : Nat.card K = 1 := by
                rw [← Subgroup.card_top, ← hP2_top, hb]; exact Subgroup.card_bot
              omega
            · -- B ≠ ⊥: B is a nontrivial solvable odd-order group with ALL Sylows cyclic!
              have hB_nt : Nontrivial B := by
                by_contra hnt; apply hBbot; rw [eq_bot_iff]; intro x hx
                have hss : Subsingleton B := not_nontrivial_iff_subsingleton.mp hnt
                exact congr_arg Subtype.val (hss.elim ⟨x, hx⟩ 1)
              have hB_solv : Group.IsSolvable B := inferInstance
              have hB_allCyc : ∀ (q : ℕ) [Fact q.Prime] (Q : Sylow q B), IsCyclic Q := by
                intro q hq Q
                have hq_prime : q.Prime := Fact.out
                by_cases hq2 : q = 2
                · subst hq2
                  have hQ1 : Nat.card Q = 1 := by
                    have h1 := Q.card_eq_multiplicity; change Nat.card Q = pPart 2 (Nat.card B) at h1
                    rw [h1]; unfold pPart
                    have hnd : ¬ 2 ∣ Nat.card B := fun ⟨t, ht⟩ => by rw [Nat.odd_iff] at hB_odd; omega
                    rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
                  have : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp hQ1).1
                  exact inferInstance
                · obtain ⟨QK, hQ_le⟩ := (Q.isPGroup'.of_surjective
                    (Q.equivMapOfInjective B.subtype Subtype.val_injective).toMonoidHom
                    (Q.equivMapOfInjective B.subtype Subtype.val_injective).surjective).exists_le_sylow
                  have hQK_cyc : IsCyclic QK := hOddSyl_cyc q hq2 QK
                  have hQm_cyc : IsCyclic ((Q : Subgroup B).map B.subtype) := isCyclic_of_le_main hQ_le hQK_cyc
                  exact isCyclic_of_surjective (Q.equivMapOfInjective B.subtype Subtype.val_injective).symm.toMonoidHom
                    (Q.equivMapOfInjective B.subtype Subtype.val_injective).symm.surjective
              obtain ⟨r, hr_fact, R, hR_char, hR_ne⟩ :=
                exists_char_sylow_of_solvable_all_sylow_cyclic hB_solv hB_nt hB_allCyc
              have hr_prime : r.Prime := hr_fact.out
              have hr_ne2 : r ≠ 2 := by
                intro hr2; subst hr2
                have hR_gt1 : 1 < Nat.card R := Finite.one_lt_card_iff_nontrivial.mpr (by
                  by_contra hnt; apply hR_ne; rw [eq_bot_iff]; intro x hx
                  have hss : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
                  exact congr_arg Subtype.val (hss.elim ⟨x, hx⟩ 1))
                obtain ⟨k, hk⟩ := R.isPGroup'.exists_card_eq
                have hk1 : 1 ≤ k := by
                  by_contra h0; push Not at h0; have : k = 0 := by omega
                  rw [this, pow_zero] at hk; exact absurd hk hR_gt1.ne'
                have h2d : 2 ∣ Nat.card B := (dvd_pow_self 2 (by omega)).trans (hk ▸ Subgroup.card_subgroup_dvd_card (R : Subgroup B))
                rcases h2d with ⟨t, ht⟩; rw [Nat.odd_iff] at hB_odd; omega
              -- R.map B.subtype is a nontrivial NORMAL Sylow r-subgroup of K!
              let RK : Subgroup K := (R : Subgroup B).map B.subtype
              have hRK_norm : RK.Normal := by
                constructor; intro x hx g; rcases hx with ⟨u, hu, rfl⟩
                let φ : MulAut B :=
                  { toFun := fun b => ⟨g * b.1 * g⁻¹, hB_norm.conj_mem b.1 b.2 g⟩
                    invFun := fun b => ⟨g⁻¹ * b.1 * g, by simpa [mul_assoc] using hB_norm.conj_mem' b.1 b.2 g⟩
                    left_inv := fun b => Subtype.ext (by group)
                    right_inv := fun b => Subtype.ext (by group)
                    map_mul' := fun a b => Subtype.ext (by
                      change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
                exact ⟨φ u, (Subgroup.characteristic_iff_map_le.mp hR_char φ) ⟨u, hu, rfl⟩, rfl⟩
              have hRK_p : IsPGroup r RK :=
                R.isPGroup'.of_surjective (R.equivMapOfInjective B.subtype Subtype.val_injective).toMonoidHom
                  (R.equivMapOfInjective B.subtype Subtype.val_injective).surjective
              have hRK_card : Nat.card RK = pPart r (Nat.card K) := by
                rw [← Nat.card_congr (R.equivMapOfInjective B.subtype Subtype.val_injective).toEquiv]
                have h1 := R.card_eq_multiplicity; change Nat.card R = pPart r (Nat.card B) at h1
                rw [h1]; unfold pPart
                have hm := Subgroup.card_mul_index B
                rw [← hm, Nat.factorization_mul Nat.card_pos.ne' (Subgroup.index_ne_zero_of_finite),
                  Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (hB_idx_2pow r hr_prime hr_ne2), add_zero]
              obtain ⟨SK, hSK_eq⟩ : ∃ SK : Sylow r K, (SK : Subgroup K) = RK :=
                ⟨sylowOfCardEqPPart RK hRK_p hRK_card, rfl⟩
              have hSK_ne : (SK : Subgroup K) ≠ ⊥ := fun hb => hR_ne (by
                rw [eq_bot_iff]; intro u hu
                have : u.1 ∈ (SK : Subgroup K) := hSK_eq ▸ ⟨u, hu, rfl⟩
                rw [hb, Subgroup.mem_bot] at this; exact Subtype.ext this)
              exact hSK_ne (hExNorm r hr_prime SK (hSK_eq ▸ hRK_norm))
          · -- F is noncyclic! By HasConditionF K, F is a p-group for a single prime p,
            -- and O_{p'}(K) = ⊥! Apply Prop 3.3, 3.4, 3.5!
            have hF_pgroup : ∃ (p : ℕ), p.Prime ∧ IsPGroup p F := by
              -- Pick a prime p such that Sylow p F is noncyclic (exists since F is nilpotent and noncyclic)!
              have hex_nc : ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p F), ¬ IsCyclic P := by
                by_contra hall; push Not at hall
                exact hF_cyc (isCyclic_of_nilpotent_sylows_cyclic hF_nilp hall)
              obtain ⟨p, hp_fact, PF, hPF_nc⟩ := hex_nc
              have hp : p.Prime := hp_fact.out
              refine ⟨p, hp, ?_⟩
              rw [IsPGroup.iff_card]
              refine ⟨(Nat.card F).factorization p, ?_⟩
              apply Nat.eq_of_factorization_eq Nat.card_pos.ne' (pow_ne_zero _ hp.ne_zero)
              intro q
              by_cases hqp : q = p
              · subst hqp; rw [hp.factorization_pow, Finsupp.single_eq_same]
              · rw [hp.factorization_pow, Finsupp.single_eq_of_ne hqp]
                by_cases hq : q.Prime
                · by_contra hne0
                  have hqd : q ∣ Nat.card F := (hq.dvd_iff_one_le_factorization Nat.card_pos.ne').mpr (by omega)
                  have : Fact q.Prime := ⟨hq⟩
                  obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card' q hqd
                  have hy_ne1 : y.1 ≠ 1 := fun h1 => hq.ne_one (by
                    have := (Subgroup.orderOf_coe y).trans hy_ord
                    rw [h1, orderOf_one] at this; exact this.symm)
                  have hy_cop : Nat.Coprime (orderOf y.1) p := by
                    rw [Subgroup.orderOf_coe y, hy_ord]
                    exact (Nat.coprime_primes hq hp).mpr hqp
                  have hPF_comm : ∀ a : PF, y.1 * a.1.1 = a.1.1 * y.1 := fun a => by
                    have : Fact q.Prime := ⟨hq⟩
                    have h1 := commute_of_nilpotent_prime_main hF_nilp hqp PF a y hy_ord
                    exact (congr_arg Subtype.val h1).symm
                  -- Embed PF into Sylow p (C_K(y.1)), violating HasLocalConditionF K p!
                  have hp_dvd_K : p ∣ Nat.card K := by
                    obtain ⟨k, hk⟩ := PF.isPGroup'.exists_card_eq
                    have hk1 : 1 ≤ k := by
                      by_contra h0; push Not at h0; have : k = 0 := by omega
                      rw [this, pow_zero] at hk
                      have : Subsingleton PF := (Nat.card_eq_one_iff_unique.mp hk).1
                      exact hPF_nc inferInstance
                    exact (dvd_pow_self p (by omega)).trans (hk ▸ (Subgroup.card_subgroup_dvd_card (PF : Subgroup F)).trans
                      (Subgroup.card_subgroup_dvd_card F))
                  have hloc_p : HasLocalConditionF K p := hasConditionF_tfae_proved.1.mp hKF p hp hp_dvd_K
                  let emb : PF →* Subgroup.centralizer ({y.1} : Set K) :=
                    { toFun := fun a => ⟨a.1.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
                        rw [Set.mem_singleton_iff] at hw; subst hw; exact hPF_comm a⟩
                      map_one' := Subtype.ext rfl
                      map_mul' := fun _ _ => Subtype.ext rfl }
                  have hemb_inj : Function.Injective emb := fun a b hab =>
                    Subtype.ext (Subtype.ext (congr_arg (fun z : Subgroup.centralizer ({y.1} : Set K) => z.1) hab))
                  have himg_p : IsPGroup p emb.range := PF.isPGroup'.of_surjective emb.rangeRestrict emb.rangeRestrict_surjective
                  obtain ⟨Q, hQ⟩ := himg_p.exists_le_sylow
                  have hQ_cyc : IsCyclic Q := hloc_p y.1 hy_ne1 hy_cop Q
                  have hImg_cyc : IsCyclic emb.range := isCyclic_of_le_main hQ hQ_cyc
                  let eImg : PF ≃* emb.range :=
                    MulEquiv.ofBijective emb.rangeRestrict ⟨fun a b hab => hemb_inj (congr_arg Subtype.val hab), emb.rangeRestrict_surjective⟩
                  exact hPF_nc (isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective)
                · exact Nat.factorization_eq_zero_of_not_prime _ hq
            obtain ⟨p, hp, hFp⟩ := hF_pgroup
            have : Fact p.Prime := ⟨hp⟩
            -- O_{p'}(K) = ⊥ (else F(O_{p'}(K)) is a nontrivial normal nilpotent p'-subgroup ≤ F, impossible)!
            have hOp'_bot : corePPrimeSubgroup K p = ⊥ := by
              by_contra hne
              let M := corePPrimeSubgroup K p
              have hM_solv : Group.IsSolvable M := inferInstance
              have hM_nt : Nontrivial M := by
                by_contra hnt; apply hne; rw [eq_bot_iff]; intro x hx
                have hss : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnt
                exact congr_arg Subtype.val (hss.elim ⟨x, hx⟩ 1)
              let FM : Subgroup M := fittingSubgroup M
              have hFM_ne : FM ≠ ⊥ := by
                intro hb
                have hC := centralizer_fittingSubgroup_le_of_isSolvable hM_solv
                have htop : Subgroup.centralizer (FM : Set M) = ⊤ := by
                  rw [eq_top_iff]; intro g _; rw [Subgroup.mem_centralizer_iff]; intro x hx
                  rw [hb] at hx; change x ∈ (⊥ : Subgroup M) at hx; rw [Subgroup.mem_bot] at hx; rw [hx]; simp
                have hMbot : (⊤ : Subgroup M) = ⊥ := le_bot_iff.mp (hb ▸ htop ▸ hC)
                obtain ⟨x, hx⟩ := exists_ne (1 : M)
                exact hx (Subgroup.mem_bot.mp (hMbot ▸ Subgroup.mem_top x))
              let FMK : Subgroup K := FM.map M.subtype
              have hFMK_norm : FMK.Normal := by
                constructor; intro x hx g; rcases hx with ⟨u, hu, rfl⟩
                let φ : MulAut M :=
                  { toFun := fun m => ⟨g * m.1 * g⁻¹, (corePPrimeSubgroup_normal K p).conj_mem m.1 m.2 g⟩
                    invFun := fun m => ⟨g⁻¹ * m.1 * g, by simpa [mul_assoc] using (corePPrimeSubgroup_normal K p).conj_mem' m.1 m.2 g⟩
                    left_inv := fun m => Subtype.ext (by group)
                    right_inv := fun m => Subtype.ext (by group)
                    map_mul' := fun a b => Subtype.ext (by
                      change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
                have hFM_char : FM.Characteristic := by
                  rw [Subgroup.characteristic_iff_map_le]; intro ψ
                  have h1 : (FM.map ψ.toMonoidHom).Normal := by
                    constructor; intro y hy z; rcases hy with ⟨w, hw, rfl⟩
                    refine ⟨ψ.symm z * w * (ψ.symm z)⁻¹, (fittingSubgroup_normal M).conj_mem w hw (ψ.symm z), ?_⟩
                    simp [map_mul, map_inv]
                  have : Group.IsNilpotent FM := isNilpotent_fittingSubgroup
                  have h2 : Group.IsNilpotent (FM.map ψ.toMonoidHom) :=
                    Group.nilpotent_of_surjective (FM.equivMapOfInjective ψ.toMonoidHom ψ.injective).toMonoidHom
                      (FM.equivMapOfInjective ψ.toMonoidHom ψ.injective).surjective
                  exact le_fittingSubgroup h1 h2
                exact ⟨φ u, (Subgroup.characteristic_iff_map_le.mp hFM_char φ) ⟨u, hu, rfl⟩, rfl⟩
              have : Group.IsNilpotent FM := isNilpotent_fittingSubgroup
              have hFMK_nilp : Group.IsNilpotent FMK :=
                Group.nilpotent_of_surjective (FM.equivMapOfInjective M.subtype Subtype.val_injective).toMonoidHom
                  (FM.equivMapOfInjective M.subtype Subtype.val_injective).surjective
              have hFMK_le_F : FMK ≤ F := le_fittingSubgroup hFMK_norm hFMK_nilp
              -- FMK ≤ F (p-group) AND FMK ≤ M (p'-group), so FMK = ⊥, contradicting FM ≠ ⊥!
              have hFMK_bot : FMK = ⊥ := by
                rw [eq_bot_iff]; intro x hx
                obtain ⟨k, hk⟩ := hFp.exists_orderOf_eq_pow ⟨x, hFMK_le_F hx⟩
                have ho1 : orderOf x = p ^ k := (orderOf_injective F.subtype Subtype.val_injective ⟨x, hFMK_le_F hx⟩).trans hk
                have hxM : x ∈ M := by rcases hx with ⟨u, _, rfl⟩; exact u.2
                let _ : Fintype M := Fintype.ofFinite M
                have hd2 : orderOf x ∣ Nat.card M := by
                  rw [Subgroup.orderOf_coe (⟨x, hxM⟩ : M), Nat.card_eq_fintype_card]
                  exact orderOf_dvd_card
                have hcop : Nat.Coprime (p ^ k) (Nat.card M) :=
                  (coprime_card_corePPrimeSubgroup p).symm.pow_left k
                have hord1 : orderOf x = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (dvd_of_eq ho1) hd2)
                exact orderOf_eq_one_iff.mp hord1
              apply hFM_ne; rw [eq_bot_iff]; intro u hu
              have : u.1 ∈ FMK := ⟨u, hu, rfl⟩
              rw [hFMK_bot, Subgroup.mem_bot] at this; exact Subtype.ext this
            -- So K ≃* K / O_{p'}(K)!
            let eKX : K ≃* (K ⧸ corePPrimeSubgroup K p) :=
              QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hOp'_bot.symm)
            obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p K))
            have hP_ne : (P : Subgroup K) ≠ ⊥ := fun hb => by
              have hF_le_P : F ≤ (P : Subgroup K) := hFp.le_sylow_of_normal P
              exact hF_ne (le_bot_iff.mp (hF_le_P.trans (le_of_eq hb)))
            have hP_nn : ¬ (P : Subgroup K).Normal := fun hN => hP_ne (hExNorm p hp P hN)
            -- Transfer P to PX : Sylow p (K / O_{p'}(K)) (nonnormal!)
            let PX : Sylow p (K ⧸ corePPrimeSubgroup K p) := P.mapSurjective (QuotientGroup.mk'_surjective _)
            have hPX_nn : ¬ (PX : Subgroup (K ⧸ corePPrimeSubgroup K p)).Normal := fun hN => hP_nn (by
              constructor; intro x hx g
              have hmem : QuotientGroup.mk (g * x * g⁻¹) ∈ (PX : Subgroup (K ⧸ corePPrimeSubgroup K p)) :=
                hN.conj_mem (QuotientGroup.mk x) ⟨x, hx, rfl⟩ (QuotientGroup.mk g)
              rcases hmem with ⟨a, haP, hax⟩
              have hdiff : a⁻¹ * (g * x * g⁻¹) ∈ corePPrimeSubgroup K p := QuotientGroup.eq.mp hax
              rw [hOp'_bot, Subgroup.mem_bot] at hdiff
              exact (eq_of_inv_mul_eq_one hdiff) ▸ haP)
            have hp_dvd_K : p ∣ Nat.card K := by
              obtain ⟨k, hk⟩ := hFp.exists_card_eq
              have hk1 : 1 ≤ k := by
                by_contra h0; push Not at h0; have : k = 0 := by omega
                rw [this, pow_zero] at hk
                have : Subsingleton F := (Nat.card_eq_one_iff_unique.mp hk).1
                exact hF_cyc inferInstance
              exact (dvd_pow_self p (by omega)).trans (hk ▸ Subgroup.card_subgroup_dvd_card F)
            by_cases hp2 : p = 2
            · subst hp2
              obtain ⟨hIso, _, _, _⟩ := prop_3_5_p_eq_2_proved K hKSolv hKR PX hPX_nn
              rcases hIso with h | h | h
              · obtain ⟨e⟩ := h; exact SolvableRukolaineGen.base_S4 K ⟨eKX.trans e⟩
              · obtain ⟨e⟩ := h; exact SolvableRukolaineGen.base_GL2_3 K ⟨eKX.trans e⟩
              · obtain ⟨e⟩ := h; exact SolvableRukolaineGen.base_2mS4 K ⟨eKX.trans e⟩
            · by_cases hp3 : p = 3
              · subst hp3
                obtain ⟨⟨e⟩, _⟩ := prop_3_4_p_eq_3_proved K hKSolv hKR PX hPX_nn
                exact SolvableRukolaineGen.base_AGL2_3 K ⟨eKX.trans e⟩
              · have hp5 : 5 ≤ p := by
                  have h2 := hp.two_le; by_contra hlt; have : p = 4 := by omega
                  subst this; exact absurd hp (by decide)
                exact absurd (prop_3_3_p_ge_5_proved K hKSolv hKR p hp hp5 hp_dvd_K PX) hPX_nn
  · -- Part (b) (←): SolvableRukolaineGen G → Group.IsSolvable G ∧ HasPropertyR G!
    intro hGen
    induction hGen with
    | base_triv K hIso =>
      obtain ⟨e⟩ := hIso
      refine ⟨isSolvable_of_mulEquiv e inferInstance, hasPropertyR_of_mulEquiv e ?_⟩
      apply hasPropertyR_of_sylow_table
      · exact hasConditionF_tfae_proved.1.mpr (fun p hp hdvd => by
          rw [Nat.card_eq_fintype_card, Fintype.card_unit] at hdvd; exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one)
      · intro p hp hdvd; rw [Nat.card_eq_fintype_card, Fintype.card_unit] at hdvd
        exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one
    | base_S4 K hIso =>
      obtain ⟨e⟩ := hIso
      exact ⟨isSolvable_of_mulEquiv e isSolvable_S4, hasPropertyR_of_mulEquiv e hasPropertyR_S4⟩
    | base_GL2_3 K hIso =>
      obtain ⟨e⟩ := hIso
      exact ⟨isSolvable_of_mulEquiv e isSolvable_GL2_3, hasPropertyR_of_mulEquiv e hasPropertyR_GL2_3⟩
    | base_2mS4 K hIso =>
      obtain ⟨e⟩ := hIso
      exact ⟨isSolvable_of_mulEquiv e isSolvable_TwoMinusPGL2_3, hasPropertyR_of_mulEquiv e hasPropertyR_TwoMinusPGL2_3⟩
    | base_AGL2_3 K hIso =>
      obtain ⟨e⟩ := hIso
      exact ⟨isSolvable_of_mulEquiv e isSolvable_AGL2_3, hasPropertyR_of_mulEquiv e hasPropertyR_AGL2_3⟩
    | @semidirect K P H _ _ _ _ _ _ p hp φ hIso _ hCop hP_nt hPp hi hii hiii ihH =>
      obtain ⟨hH_solv, hH_R⟩ := ihH
      obtain ⟨eK⟩ := hIso
      have : Fact p.Prime := ⟨hp⟩
      haveI : Group.IsNilpotent P := hPp.isNilpotent
      have hP_solv : Group.IsSolvable P := inferInstance
      have hPH_solv : Group.IsSolvable (P ⋊[φ] H) := isSolvable_semidirect φ hP_solv hH_solv
      refine ⟨isSolvable_of_mulEquiv eK hPH_solv, hasPropertyR_of_mulEquiv eK ?_⟩
      -- Prove HasPropertyR (P ⋊[φ] H) via Part (a) ← (`hasPropertyR_of_sylow_table`)!
      have hHF : HasConditionF H := (hPartA H hH_solv).mp hH_R |>.1
      have hHTab := (hPartA H hH_solv).mp hH_R |>.2
      apply hasPropertyR_of_sylow_table
      · -- 1. HasConditionF (P ⋊[φ] H) via HasLocalConditionF at every prime q!
        rw [hasConditionF_tfae_proved.1]
        intro q hq hqdvd x hx_ne1 hx_cop Q
        have : Fact q.Prime := ⟨hq⟩
        by_cases hqp : q = p
        · subst hqp
          -- By Schur-Zassenhaus conjugacy, x is conjugate by some u ∈ P to inr h (h ≠ 1)!
          obtain ⟨u, h, hu_conj⟩ := exists_conj_inr_of_coprime hPp hCop x hx_cop
          have hh_ne1 : h ≠ 1 := fun h1 => hx_ne1 (by
            rw [h1, map_one] at hu_conj
            calc x = (SemidirectProduct.inl u)⁻¹ * (SemidirectProduct.inl u * x * (SemidirectProduct.inl u)⁻¹) * SemidirectProduct.inl u := by group
              _ = 1 := by rw [hu_conj]; group)
          -- Conjugation by inl u maps Q injectively into fixedSubgroup φ h (cyclic by hii)!
          let emb : Q →* fixedSubgroup φ h :=
            { toFun := fun y =>
                let y' : P ⋊[φ] H := SemidirectProduct.inl u * y.1.1 * (SemidirectProduct.inl u)⁻¹
                have hy'_inP : y'.right = 1 := by
                  obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow y
                  have hyk : y'.right ^ (q ^ k) = 1 := by
                    have h1 : y.1.1 ^ (q ^ k) = 1 := by
                      have := pow_orderOf_eq_one y; rw [hk] at this
                      exact congr_arg (fun w : Subgroup.centralizer ({x} : Set (P ⋊[φ] H)) => w.1) (congr_arg Subtype.val this)
                    have h2 : y' ^ (q ^ k) = 1 := by dsimp only [y']; rw [conj_pow, h1]; group
                    have := congr_arg SemidirectProduct.rightHom h2; simpa [map_pow] using this
                  let _ : Fintype H := Fintype.ofFinite H
                  have hd1 : orderOf y'.right ∣ q ^ k := orderOf_dvd_of_pow_eq_one hyk
                  have hd2 : orderOf y'.right ∣ Nat.card H := by rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
                  have hcop : Nat.Coprime (q ^ k) (Nat.card H) := (hq.coprime_iff_not_dvd.mpr hCop).pow_left k
                  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2))
                ⟨y'.left, by
                  change φ h y'.left = y'.left
                  have hcomm : SemidirectProduct.inr h * y' = y' * SemidirectProduct.inr h := by
                    have hyx : x * y.1.1 = y.1.1 * x := Subgroup.mem_centralizer_iff.mp y.1.2 x rfl
                    rw [← hu_conj]; dsimp only [y']
                    calc (SemidirectProduct.inl u * x * (SemidirectProduct.inl u)⁻¹) *
                          (SemidirectProduct.inl u * y.1.1 * (SemidirectProduct.inl u)⁻¹)
                        = SemidirectProduct.inl u * (x * y.1.1) * (SemidirectProduct.inl u)⁻¹ := by group
                      _ = SemidirectProduct.inl u * (y.1.1 * x) * (SemidirectProduct.inl u)⁻¹ := by rw [hyx]
                      _ = (SemidirectProduct.inl u * y.1.1 * (SemidirectProduct.inl u)⁻¹) *
                          (SemidirectProduct.inl u * x * (SemidirectProduct.inl u)⁻¹) := by group
                  have hl := congr_arg SemidirectProduct.left hcomm
                  simpa [SemidirectProduct.mul_left, hy'_inP] using hl⟩
              map_one' := Subtype.ext (by simp)
              map_mul' := fun a b => Subtype.ext (by
                have ha_r : (SemidirectProduct.inl u * a.1.1 * (SemidirectProduct.inl u)⁻¹).right = 1 := by
                  obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow a
                  have h1 : a.1.1 ^ (q ^ k) = 1 := by
                    have := pow_orderOf_eq_one a; rw [hk] at this
                    exact congr_arg (fun w : Subgroup.centralizer ({x} : Set (P ⋊[φ] H)) => w.1) (congr_arg Subtype.val this)
                  have h2 : (SemidirectProduct.inl u * a.1.1 * (SemidirectProduct.inl u)⁻¹) ^ (q ^ k) = 1 := by rw [conj_pow, h1]; group
                  have h3 : (SemidirectProduct.inl u * a.1.1 * (SemidirectProduct.inl u)⁻¹).right ^ (q ^ k) = 1 := by
                    have hrh := congr_arg SemidirectProduct.rightHom h2
                    rw [map_pow, map_one] at hrh; exact hrh
                  let _ : Fintype H := Fintype.ofFinite H
                  have hd1 : orderOf (SemidirectProduct.inl u * a.1.1 * (SemidirectProduct.inl u)⁻¹).right ∣ q ^ k := orderOf_dvd_of_pow_eq_one h3
                  have hd2 : orderOf (SemidirectProduct.inl u * a.1.1 * (SemidirectProduct.inl u)⁻¹).right ∣ Nat.card H := by
                    rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
                  have hcop : Nat.Coprime (q ^ k) (Nat.card H) := (hq.coprime_iff_not_dvd.mpr hCop).pow_left k
                  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2))
                have hmul : SemidirectProduct.inl u * (a.1.1 * b.1.1) * (SemidirectProduct.inl u)⁻¹ =
                    (SemidirectProduct.inl u * a.1.1 * (SemidirectProduct.inl u)⁻¹) *
                    (SemidirectProduct.inl u * b.1.1 * (SemidirectProduct.inl u)⁻¹) := by group
                change (SemidirectProduct.inl u * (a.1.1 * b.1.1) * (SemidirectProduct.inl u)⁻¹).left =
                  (SemidirectProduct.inl u * a.1.1 * (SemidirectProduct.inl u)⁻¹).left *
                  (SemidirectProduct.inl u * b.1.1 * (SemidirectProduct.inl u)⁻¹).left
                rw [hmul, SemidirectProduct.mul_left, ha_r, map_one, MulAut.one_apply]) }
          have hemb_inj : Function.Injective emb := by
            rw [injective_iff_map_eq_one]; intro y hy
            have hy_l : (SemidirectProduct.inl u * y.1.1 * (SemidirectProduct.inl u)⁻¹).left = 1 := congr_arg Subtype.val hy
            have hy_r : (SemidirectProduct.inl u * y.1.1 * (SemidirectProduct.inl u)⁻¹).right = 1 := by
              obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow y
              have h1 : y.1.1 ^ (q ^ k) = 1 := by
                have := pow_orderOf_eq_one y; rw [hk] at this
                exact congr_arg (fun w : Subgroup.centralizer ({x} : Set (P ⋊[φ] H)) => w.1) (congr_arg Subtype.val this)
              have h2 : (SemidirectProduct.inl u * y.1.1 * (SemidirectProduct.inl u)⁻¹) ^ (q ^ k) = 1 := by rw [conj_pow, h1]; group
              have h3 : (SemidirectProduct.inl u * y.1.1 * (SemidirectProduct.inl u)⁻¹).right ^ (q ^ k) = 1 := by
                have hrh := congr_arg SemidirectProduct.rightHom h2
                rw [map_pow, map_one] at hrh; exact hrh
              let _ : Fintype H := Fintype.ofFinite H
              have hd1 := orderOf_dvd_of_pow_eq_one h3
              have hd2 : orderOf (SemidirectProduct.inl u * y.1.1 * (SemidirectProduct.inl u)⁻¹).right ∣ Nat.card H := by
                rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
              have hcop : Nat.Coprime (q ^ k) (Nat.card H) := (hq.coprime_iff_not_dvd.mpr hCop).pow_left k
              exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2))
            have hy'1 : SemidirectProduct.inl u * y.1.1 * (SemidirectProduct.inl u)⁻¹ = 1 :=
              SemidirectProduct.ext hy_l hy_r
            apply Subtype.ext; apply Subtype.ext
            calc y.1.1 = (SemidirectProduct.inl u)⁻¹ * (SemidirectProduct.inl u * y.1.1 * (SemidirectProduct.inl u)⁻¹) * SemidirectProduct.inl u := by group
              _ = 1 := by rw [hy'1]; group
          let eImg : Q ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict
            ⟨fun a b hab => hemb_inj (congr_arg Subtype.val hab), emb.rangeRestrict_surjective⟩
          haveI : IsCyclic (fixedSubgroup φ h) := hii h hh_ne1
          have hImg_cyc : IsCyclic emb.range := isCyclic_of_le_main (show emb.range ≤ ⊤ from le_top)
            (isCyclic_of_surjective (Subgroup.topEquiv (G := fixedSubgroup φ h)).symm.toMonoidHom
              (Subgroup.topEquiv (G := fixedSubgroup φ h)).symm.surjective)
          exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective
        · -- q ≠ p: rightHom is INJECTIVE on Q (since ker rightHom = P is a p-group)!
          have hright_inj : Function.Injective (SemidirectProduct.rightHom.comp
              ((Subgroup.centralizer ({x} : Set (P ⋊[φ] H))).subtype.comp (Q : Subgroup _).subtype)) := by
            rw [injective_iff_map_eq_one]; intro y hy
            have hy_r : y.1.1.right = 1 := hy
            obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow y
            have hy_q : orderOf y.1.1.left ∣ q ^ k := by
              have h1 : y.1.1 ^ (q ^ k) = 1 := by
                have := pow_orderOf_eq_one y; rw [hk] at this
                exact congr_arg (fun w : Subgroup.centralizer ({x} : Set (P ⋊[φ] H)) => w.1) (congr_arg Subtype.val this)
              have h2 : SemidirectProduct.inl y.1.1.left = y.1.1 := SemidirectProduct.ext rfl hy_r.symm
              rw [← h2, ← map_pow] at h1
              exact orderOf_dvd_of_pow_eq_one (SemidirectProduct.inl_injective (h1.trans (map_one _).symm))
            obtain ⟨j, hj⟩ := hPp.exists_orderOf_eq_pow y.1.1.left
            have hcop : Nat.Coprime (q ^ k) (p ^ j) := ((Nat.coprime_primes hq hp).mpr hqp).pow k j
            have hord1 : orderOf y.1.1.left = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hy_q (dvd_of_eq hj))
            exact Subtype.ext (Subtype.ext (SemidirectProduct.ext (orderOf_eq_one_iff.mp hord1) hy_r))
          by_cases hxr : x.right = 1
          · -- x = inl a with a ≠ 1: conjugate Q (a q-subgroup, q ≠ p) by some u ∈ P into inr(H)!
            -- Then u * Q * u⁻¹ ≤ inr(H) centralizes inl(u * x.left * u⁻¹), so rightHom embeds it into stabilizerSubgroup φ (u * x.left * u⁻¹)!
            have ha_ne1 : x.left ≠ 1 := fun h1 => hx_ne1 (SemidirectProduct.ext h1 hxr)
            let Q_G : Subgroup (P ⋊[φ] H) :=
              (Q : Subgroup (Subgroup.centralizer ({x} : Set (P ⋊[φ] H)))).map
                (Subgroup.centralizer ({x} : Set (P ⋊[φ] H))).subtype
            have hQG_p : IsPGroup q Q_G :=
              Q.isPGroup'.of_surjective
                ((Q : Subgroup (Subgroup.centralizer ({x} : Set (P ⋊[φ] H)))).equivMapOfInjective
                  (Subgroup.centralizer ({x} : Set (P ⋊[φ] H))).subtype Subtype.val_injective).toMonoidHom
                ((Q : Subgroup (Subgroup.centralizer ({x} : Set (P ⋊[φ] H)))).equivMapOfInjective
                  (Subgroup.centralizer ({x} : Set (P ⋊[φ] H))).subtype Subtype.val_injective).surjective
            have hQG_cop : Nat.Coprime (Nat.card Q_G) p := by
              obtain ⟨k, hk⟩ := hQG_p.exists_card_eq
              rw [hk]; exact ((Nat.coprime_primes hq hp).mpr hqp).pow_left k
            obtain ⟨u, hu⟩ := exists_conj_subgroup_le_inr_of_coprime hPp Q_G hQG_cop
            let a' : P := u * x.left * u⁻¹
            have ha'_ne1 : a' ≠ 1 := fun h1 => ha_ne1 (by
              calc x.left = u⁻¹ * (u * x.left * u⁻¹) * u := by group
                _ = 1 := by rw [show u * x.left * u⁻¹ = a' from rfl, h1]; group)
            have hconj_x : SemidirectProduct.inl u * x * (SemidirectProduct.inl u)⁻¹ = SemidirectProduct.inl a' := by
              have hx_eq : x = SemidirectProduct.inl x.left := SemidirectProduct.ext rfl hxr
              rw [hx_eq, ← map_inv, ← map_mul, ← map_mul]
            let emb : Q →* stabilizerSubgroup φ a' :=
              { toFun := fun y =>
                  have hy_inr : SemidirectProduct.inl u * y.1.1 * (SemidirectProduct.inl u)⁻¹ ∈ SemidirectProduct.inr.range :=
                    hu ⟨y.1.1, ⟨y.1, y.2, rfl⟩, rfl⟩
                  ⟨y.1.1.right, by
                    rcases hy_inr with ⟨h, hh⟩
                    have h_eq : h = y.1.1.right := by
                      have := congr_arg SemidirectProduct.right hh
                      simpa [SemidirectProduct.mul_right, SemidirectProduct.inv_right] using this
                    subst h_eq
                    change φ y.1.1.right a' = a'
                    have hcomm : (SemidirectProduct.inl u * y.1.1 * (SemidirectProduct.inl u)⁻¹) *
                        (SemidirectProduct.inl u * x * (SemidirectProduct.inl u)⁻¹) =
                        (SemidirectProduct.inl u * x * (SemidirectProduct.inl u)⁻¹) *
                        (SemidirectProduct.inl u * y.1.1 * (SemidirectProduct.inl u)⁻¹) := by
                      have hyx : x * y.1.1 = y.1.1 * x := Subgroup.mem_centralizer_iff.mp y.1.2 x rfl
                      calc (SemidirectProduct.inl u * y.1.1 * (SemidirectProduct.inl u)⁻¹) *
                            (SemidirectProduct.inl u * x * (SemidirectProduct.inl u)⁻¹)
                          = SemidirectProduct.inl u * (y.1.1 * x) * (SemidirectProduct.inl u)⁻¹ := by group
                        _ = SemidirectProduct.inl u * (x * y.1.1) * (SemidirectProduct.inl u)⁻¹ := by rw [← hyx]
                        _ = (SemidirectProduct.inl u * x * (SemidirectProduct.inl u)⁻¹) *
                            (SemidirectProduct.inl u * y.1.1 * (SemidirectProduct.inl u)⁻¹) := by group
                    rw [← hh, hconj_x] at hcomm
                    have hl := congr_arg SemidirectProduct.left hcomm
                    simpa [SemidirectProduct.mul_left] using hl⟩
                map_one' := Subtype.ext rfl
                map_mul' := fun _ _ => Subtype.ext rfl }
            have hemb_inj : Function.Injective emb := fun a b hab =>
              hright_inj (congr_arg Subtype.val hab)
            have himg_q : IsPGroup q emb.range := Q.isPGroup'.of_surjective emb.rangeRestrict emb.rangeRestrict_surjective
            obtain ⟨QS, hQS⟩ := himg_q.exists_le_sylow
            have hQS_cyc : IsCyclic QS := hiii a' ha'_ne1 q hq QS
            have hImg_cyc : IsCyclic emb.range := isCyclic_of_le_main hQS hQS_cyc
            let eImg : Q ≃* emb.range :=
              MulEquiv.ofBijective emb.rangeRestrict ⟨fun a b hab => hemb_inj (congr_arg Subtype.val hab), emb.rangeRestrict_surjective⟩
            exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective
          · -- x.right ≠ 1: rightHom maps Q injectively into C_H(x.right), with gcd(orderOf x.right, q) = 1 -> cyclic by hHF!
            have hxr_cop : Nat.Coprime (orderOf x.right) q := hx_cop.coprime_dvd_left (orderOf_map_dvd SemidirectProduct.rightHom x)
            have hq_dvd_H : q ∣ Nat.card H := by
              have h1 : Nat.card (P ⋊[φ] H) = Nat.card P * Nat.card H := by
                let e : (P ⋊[φ] H) ≃ P × H := ⟨fun z => (z.left, z.right), fun w => ⟨w.1, w.2⟩, fun _ => rfl, fun _ => rfl⟩
                rw [Nat.card_congr e, Nat.card_prod]
              rw [h1] at hqdvd
              rcases hq.dvd_mul.mp hqdvd with hP | hH
              · obtain ⟨k, hk⟩ := hPp.exists_card_eq; rw [hk] at hP
                exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hP)) hqp
              · exact hH
            have hloc_H : HasLocalConditionF H q := hasConditionF_tfae_proved.1.mp hHF q hq hq_dvd_H
            let emb : Q →* Subgroup.centralizer ({x.right} : Set H) :=
              { toFun := fun y => ⟨y.1.1.right, Subgroup.mem_centralizer_iff.mpr fun w hw => by
                  rw [Set.mem_singleton_iff] at hw; subst hw
                  have hcomm : x * y.1.1 = y.1.1 * x := Subgroup.mem_centralizer_iff.mp y.1.2 x rfl
                  exact congr_arg SemidirectProduct.right hcomm⟩
                map_one' := Subtype.ext rfl
                map_mul' := fun _ _ => Subtype.ext rfl }
            have hemb_inj : Function.Injective emb := fun a b hab =>
              hright_inj (congr_arg Subtype.val hab)
            have himg_q : IsPGroup q emb.range := Q.isPGroup'.of_surjective emb.rangeRestrict emb.rangeRestrict_surjective
            obtain ⟨QH, hQH⟩ := himg_q.exists_le_sylow
            have hQH_cyc : IsCyclic QH := hloc_H x.right hxr hxr_cop QH
            have hImg_cyc : IsCyclic emb.range := isCyclic_of_le_main hQH hQH_cyc
            obtain ⟨g0, hg0⟩ := hImg_cyc.exists_generator
            obtain ⟨q0, hq0⟩ := emb.rangeRestrict_surjective g0
            refine ⟨q0, fun y => ?_⟩
            rcases hg0 (emb.rangeRestrict y) with ⟨k, hk⟩
            exact ⟨k, hemb_inj (by
              have h1 : emb.rangeRestrict (q0 ^ k) = emb.rangeRestrict y := by rw [map_zpow, hq0]; exact hk
              exact congr_arg Subtype.val h1)⟩
      · -- 2. InSolvableSylowTable q Q for every prime q ∣ |P ⋊ H|!
        intro q hq hqdvd Q
        have : Fact q.Prime := ⟨hq⟩
        by_cases hqp : q = p
        · subst hqp
          exact (inTableForAction_iff_semidirect_sylow q φ hPp hCop Q).mp hi
        · have hq_dvd_H : q ∣ Nat.card H := by
            have h1 : Nat.card (P ⋊[φ] H) = Nat.card P * Nat.card H := by
              let e : (P ⋊[φ] H) ≃ P × H := ⟨fun z => (z.left, z.right), fun w => ⟨w.1, w.2⟩, fun _ => rfl, fun _ => rfl⟩
              rw [Nat.card_congr e, Nat.card_prod]
            rw [h1] at hqdvd
            rcases hq.dvd_mul.mp hqdvd with hP | hH
            · obtain ⟨k, hk⟩ := hPp.exists_card_eq; rw [hk] at hP
              exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hP)) hqp
            · exact hH
          exact semidirect_sylow_table_ne p q φ hPp hqp (hHTab q hq hq_dvd_H) Q

end Rukolaine.Proofs
