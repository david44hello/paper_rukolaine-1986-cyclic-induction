/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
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
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Defs.SolvableDefs
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.CoprimeReduction
public import Rukolaine.Proofs.NormalSylow
public import Rukolaine.Proofs.PGroupDichotomy
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.SolvableBaseGroups
public import Rukolaine.Proofs.TausskyMaxClass
public import Rukolaine.Proofs.TausskyTheorem

/-!
# Helpers for Proposition 3.5 (`p = 2` Nonnormal Sylow Classification)

Clean, self-contained helper lemmas for `Rukolaine.Proofs.SolvableProp35`:
- `isCyclic_of_nilpotent_sylows_cyclic`
- `isMulCommutative_mulAut_of_isCyclic`
- `no_C4_quotient_of_hasPropertyR_noncyclic_sylow2`
- `no_order3_aut_dihedral`
- `no_order3_aut_semidihedral`
- `exp4_C4sq_exclusion`
- `q8_by_s3_iso_gl2_or_2m`
-/

@[expose] public section

noncomputable section

open scoped Classical MatrixGroups

namespace Rukolaine.Proofs

private lemma pPart_two_4_35 : pPart 2 4 = 4 := by
  unfold pPart
  have h : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]

private lemma pPart_two_96_35 : pPart 2 96 = 32 := by
  unfold pPart
  have h : (96 : ℕ) = 3 * 2 ^ 5 := by norm_num
  rw [h, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_three, Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3),
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, zero_add]; norm_num

private lemma eq_six_of_dvd_six_35 {k : ℕ} (h1 : k ∣ 6) (hn1 : k ≠ 1) (hn2 : k ≠ 2) (hn3 : k ≠ 3) :
    k = 6 := by
  have hpos : 0 < k := Nat.pos_of_dvd_of_pos h1 (by decide)
  have hle := Nat.le_of_dvd (by decide) h1
  interval_cases k <;> simp_all

private lemma eq_four_of_dvd_four_35 {k : ℕ} (h1 : k ∣ 4) (hn1 : k ≠ 1) (hn2 : k ≠ 2) :
    k = 4 := by
  have hpos : 0 < k := Nat.pos_of_dvd_of_pos h1 (by decide)
  have hle := Nat.le_of_dvd (by decide) h1
  interval_cases k <;> simp_all

private lemma orderOf_Iu_35 : orderOf (Units.mk0 Complex.I Complex.I_ne_zero) = 4 := by
  let Iu : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hIu4 : Iu ^ 4 = 1 := Units.ext (by simp [Iu, show (4 : ℕ) = 2 * 2 by rfl])
  have hdvd := orderOf_dvd_of_pow_eq_one hIu4
  have hne1 : orderOf Iu ≠ 1 := fun h => by
    have := congr_arg Complex.im (congr_arg Units.val (orderOf_eq_one_iff.mp h))
    simp [Iu] at this
  have hne2 : orderOf Iu ≠ 2 := fun h => by
    have hp := pow_orderOf_eq_one Iu; rw [h] at hp
    have h1 : Complex.I ^ 2 = 1 := congr_arg Units.val hp
    rw [Complex.I_sq] at h1; norm_num at h1
  exact eq_four_of_dvd_four_35 hdvd hne1 hne2

private lemma sylow_normal_of_isNilpotent_35 {K : Type*} [Group K] [Finite K]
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
        left_inv := fun ⟨x, _⟩ => Subtype.ext (by group)
        right_inv := fun a => Subtype.ext (by group) }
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
  have hEq1 : (P : Subgroup K).subgroupOf N = (S : Subgroup N) :=
    Subgroup.eq_of_le_of_card_ge hPN_le_S (by rw [hPN_card, hS_eq_PN])
  have hEq2 : ((g • P : Sylow p K) : Subgroup K).subgroupOf N = (S : Subgroup N) :=
    Subgroup.eq_of_le_of_card_ge hS (by rw [hgPN_card, hS_eq_PN])
  have hEq3 : (g • P : Sylow p K) = P := by
    apply Sylow.ext; ext x; constructor
    · intro hx
      have : (⟨x, hgP_le_N hx⟩ : N) ∈ (P : Subgroup K).subgroupOf N := by rw [hEq1, ← hEq2]; exact hx
      exact this
    · intro hx
      have : (⟨x, hP_le_N hx⟩ : N) ∈ ((g • P : Sylow p K) : Subgroup K).subgroupOf N := by rw [hEq2, ← hEq1]; exact hx
      exact this
  apply hg_n
  change g ∈ Subgroup.normalizer ((P : Subgroup K) : Set K)
  rw [Subgroup.mem_normalizer_iff]; intro x
  have h : (g * x * g⁻¹ ∈ ((g • P : Sylow p K) : Subgroup K)) ↔ (g * x * g⁻¹ ∈ (P : Subgroup K)) :=
    iff_of_eq (congr_arg (fun Q : Sylow p K => g * x * g⁻¹ ∈ (Q : Subgroup K)) hEq3)
  rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h
  constructor
  · intro hx; exact h.mp ⟨x, hx, rfl⟩
  · intro hx
    rcases h.mpr hx with ⟨a, ha, hax⟩
    have : a = x := by
      change g * a * g⁻¹ = g * x * g⁻¹ at hax
      calc a = g⁻¹ * (g * a * g⁻¹) * g := by group
        _ = g⁻¹ * (g * x * g⁻¹) * g := by rw [hax]
        _ = x := by group
    exact this ▸ ha

lemma elemAb_iso_fin_35 {V : Type*} [Group V] [Finite V]
    (p d : ℕ) [Fact p.Prime] (hVab : IsMulCommutative V) (hVexp : ∀ v : V, v ^ p = 1)
    (hVcard : Nat.card V = p ^ d) :
    Nonempty (V ≃* Multiplicative (Fin d → ZMod p)) := by
  have hp : p.Prime := Fact.out
  let : CommGroup V := { (inferInstance : Group V) with mul_comm := hVab.is_comm.comm }
  let _ : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule (fun a =>
    show Additive.ofMul (a.toMul ^ p) = Additive.ofMul 1 from congr_arg Additive.ofMul (hVexp a.toMul))
  let I : Type _ := Module.Basis.ofVectorSpaceIndex (ZMod p) (Additive V)
  let B : Module.Basis I (ZMod p) (Additive V) := Module.Basis.ofVectorSpace (ZMod p) (Additive V)
  let finI : Fintype I := Fintype.ofFinite I
  let r := @Fintype.card I finI
  let v : I ≃ Fin r := @Fintype.equivFin I finI
  let l : Additive V ≃+ (Fin r → ZMod p) := (B.reindex v).equivFun.toAddEquiv
  let e : V ≃* Multiplicative (Fin r → ZMod p) :=
    (MulEquiv.multiplicativeAdditive (H := V)).symm.trans l.toMultiplicative
  have hcard_r : Nat.card V = p ^ r := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; simp [ZMod.card]
  have hdr : r = d := Nat.pow_right_injective hp.one_lt (hcard_r.symm.trans hVcard)
  subst hdr
  exact ⟨e⟩

/-- In a finite nilpotent group, elements of coprime orders commute. -/
private lemma commute_of_nilpotent_coprime {K : Type*} [Group K] [Finite K]
    (hNilp : Group.IsNilpotent K) {p : ℕ} [Fact p.Prime]
    (P : Sylow p K) (a : P) :
    ∀ (m : ℕ) (b : K), orderOf b = m → Nat.Coprime m p → a.1 * b = b * a.1 := by
  have hP_norm : (P : Subgroup K).Normal := sylow_normal_of_isNilpotent_35 hNilp P
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro b hb_ord hcop
    by_cases hm1 : m ≤ 1
    · have hm_pos : 0 < m := hb_ord ▸ orderOf_pos b
      have hb1 : b = 1 := orderOf_eq_one_iff.mp (hb_ord.trans (by omega))
      simp [hb1]
    · push Not at hm1
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hqp : q ≠ p := fun h => by
        subst h; have := Nat.dvd_gcd hqdvd (dvd_refl q); rw [hcop] at this; exact hq.ne_one (Nat.dvd_one.mp this)
      have : Fact q.Prime := ⟨hq⟩
      let r := pPart q m
      let s := m / r
      have hr_dvd : r ∣ m := Nat.ordProj_dvd m q
      have hrs : r * s = m := Nat.mul_div_cancel' hr_dvd
      have hr_gt1 : 1 < r := by
        dsimp only [r, pPart]
        have h1 : 1 ≤ m.factorization q := (hq.dvd_iff_one_le_factorization (by omega)).mp hqdvd
        exact lt_of_lt_of_le hq.one_lt (Nat.le_self_pow (by omega) q)
      have hs_pos : 0 < s := by
        by_contra h0; push Not at h0
        have : s = 0 := Nat.eq_zero_of_le_zero h0
        rw [this, mul_zero] at hrs; omega
      have hs_lt : s < m := by nlinarith
      have hcop_rs : Nat.Coprime r s := by
        dsimp only [r, pPart]
        apply Nat.Coprime.pow_left
        rw [hq.coprime_iff_not_dvd]
        intro hqs
        have hmul : q * pPart q m ∣ m := by
          rcases hqs with ⟨t, ht⟩
          exact ⟨t, by calc m = r * s := hrs.symm
            _ = pPart q m * (q * t) := by rw [ht]
            _ = q * pPart q m * t := by ring⟩
        unfold pPart at hmul; rw [← pow_succ'] at hmul
        have hle := (hq.pow_dvd_iff_le_factorization (by omega)).mp hmul
        omega
      have hbs_comm : a.1 * (b ^ s) = (b ^ s) * a.1 := by
        have hbs_p : IsPGroup q (Subgroup.zpowers (b ^ s)) := by
          rw [IsPGroup.iff_card, Nat.card_zpowers, orderOf_pow, hb_ord]
          have hgcd : Nat.gcd m s = s := Nat.gcd_eq_right ⟨r, by rw [← hrs, mul_comm]⟩
          rw [hgcd, show m / s = r by rw [← hrs, Nat.mul_div_cancel _ hs_pos]]
          exact ⟨m.factorization q, rfl⟩
        obtain ⟨Q, hQ_le⟩ := hbs_p.exists_le_sylow
        have hQ_norm : (Q : Subgroup K).Normal := sylow_normal_of_isNilpotent_35 hNilp Q
        have hPQ_bot : (P : Subgroup K) ⊓ (Q : Subgroup K) = ⊥ := by
          rw [eq_bot_iff]; intro z ⟨hzP, hzQ⟩
          obtain ⟨k1, hk1⟩ := P.isPGroup'.exists_orderOf_eq_pow ⟨z, hzP⟩
          obtain ⟨k2, hk2⟩ := Q.isPGroup'.exists_orderOf_eq_pow ⟨z, hzQ⟩
          have ho1 : orderOf z = p ^ k1 := (orderOf_injective (P : Subgroup K).subtype Subtype.val_injective ⟨z, hzP⟩).trans hk1
          have ho2 : orderOf z = q ^ k2 := (orderOf_injective (Q : Subgroup K).subtype Subtype.val_injective ⟨z, hzQ⟩).trans hk2
          have hcop_pq : Nat.Coprime (p ^ k1) (q ^ k2) :=
            ((Nat.coprime_primes (Fact.out : p.Prime) hq).mpr (Ne.symm hqp)).pow k1 k2
          have h1 : orderOf z = 1 := by
            rw [← ho1, ← ho2] at hcop_pq; exact Nat.gcd_self (orderOf z) ▸ hcop_pq
          exact orderOf_eq_one_iff.mp h1
        have hcomm_mem : a.1 * (b ^ s) * a.1⁻¹ * (b ^ s)⁻¹ ∈ (P : Subgroup K) ⊓ (Q : Subgroup K) := by
          refine ⟨?_, ?_⟩
          · have h1 : (b ^ s) * a.1⁻¹ * (b ^ s)⁻¹ ∈ (P : Subgroup K) := hP_norm.conj_mem a.1⁻¹ (inv_mem a.2) (b ^ s)
            have h2 := (P : Subgroup K).mul_mem a.2 h1
            change a.1 * b ^ s * a.1⁻¹ * (b ^ s)⁻¹ ∈ (P : Subgroup K)
            simpa [mul_assoc] using h2
          · have h1 : a.1 * (b ^ s) * a.1⁻¹ ∈ (Q : Subgroup K) := hQ_norm.conj_mem (b ^ s) (hQ_le (Subgroup.mem_zpowers _)) a.1
            exact Q.mul_mem h1 (inv_mem (hQ_le (Subgroup.mem_zpowers _)))
        rw [hPQ_bot, Subgroup.mem_bot] at hcomm_mem
        calc a.1 * b ^ s = (a.1 * b ^ s * a.1⁻¹ * (b ^ s)⁻¹) * (b ^ s * a.1) := by group
          _ = b ^ s * a.1 := by rw [hcomm_mem, one_mul]
      have hbr_ord : orderOf (b ^ r) = s := by
        rw [orderOf_pow, hb_ord, Nat.gcd_eq_right hr_dvd]
      have hbr_cop : Nat.Coprime s p := hcop.coprime_dvd_left ⟨r, by rw [← hrs, mul_comm]⟩
      have hbr_comm : a.1 * (b ^ r) = (b ^ r) * a.1 := ih s hs_lt (b ^ r) hbr_ord hbr_cop
      have hbez : (Nat.gcd r s : ℤ) = (r : ℤ) * Nat.gcdA r s + (s : ℤ) * Nat.gcdB r s := Nat.gcd_eq_gcd_ab r s
      rw [hcop_rs.gcd_eq_one, Nat.cast_one] at hbez
      have hb_eq : b = (b ^ r) ^ Nat.gcdA r s * (b ^ s) ^ Nat.gcdB r s := by
        rw [← zpow_natCast b r, ← zpow_natCast b s, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez, zpow_one]
      have hc1 : Commute a.1 ((b ^ r) ^ Nat.gcdA r s) := Commute.zpow_right hbr_comm _
      have hc2 : Commute a.1 ((b ^ s) ^ Nat.gcdB r s) := Commute.zpow_right hbs_comm _
      rw [hb_eq]; exact (hc1.mul_right hc2).eq

/-- A finite nilpotent group whose Sylow `p`-subgroups are all cyclic is cyclic. -/
lemma isCyclic_of_nilpotent_sylows_cyclic.{u} {D : Type u} [Group D] [Finite D]
    (hNilp : Group.IsNilpotent D)
    (hSyl : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p D), IsCyclic P) :
    IsCyclic D := by
  suffices h : ∀ (n : ℕ) (K : Type u) [Group K] [Finite K], Nat.card K = n →
      Group.IsNilpotent K → (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p K), IsCyclic P) → IsCyclic K by
    exact h (Nat.card D) D rfl hNilp hSyl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro K _ _ hcard hKnilp hKsyl
    by_cases hn1 : n ≤ 1
    · have hpos : 0 < Nat.card K := Nat.card_pos
      have : Subsingleton K := (Nat.card_eq_one_iff_unique.mp (by omega)).1
      exact inferInstance
    · push Not at hn1
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p K))
      have hP_norm : (P : Subgroup K).Normal := sylow_normal_of_isNilpotent_35 hKnilp P
      have hP_cyc : IsCyclic P := hKsyl p P
      have hP_card : Nat.card P = pPart p n := by
        have h1 := P.card_eq_multiplicity; change Nat.card P = pPart p (Nat.card K) at h1; rwa [hcard] at h1
      have hP_gt1 : 1 < Nat.card P := by
        rw [hP_card]; unfold pPart
        have h1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hdvd
        exact lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) p)
      have hQ_card_lt : Nat.card (K ⧸ (P : Subgroup K)) < n := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (P : Subgroup K)
        rw [hcard] at h1
        have hpos : 0 < Nat.card (K ⧸ (P : Subgroup K)) := Nat.card_pos
        nlinarith
      have hQ_cop : Nat.Coprime (Nat.card (K ⧸ (P : Subgroup K))) p := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (P : Subgroup K)
        rw [hcard, hP_card] at h1
        rw [Nat.coprime_comm]
        exact hp.coprime_iff_not_dvd.mpr fun hpd => by
          have hmul : p * pPart p n ∣ n := by
            rcases hpd with ⟨m, hm⟩
            exact ⟨m, by calc n = Nat.card (K ⧸ (P : Subgroup K)) * pPart p n := h1
              _ = (p * m) * pPart p n := by rw [hm]
              _ = p * pPart p n * m := by ring⟩
          unfold pPart at hmul; rw [← pow_succ'] at hmul
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hmul
          omega
      have hQ_syl : ∀ (q : ℕ) [Fact q.Prime] (Q : Sylow q (K ⧸ (P : Subgroup K))), IsCyclic Q := by
        intro q hq Q
        by_cases hqp : q = p
        · have h1 : Nat.card Q = 1 := by
            have hc := Q.card_eq_multiplicity
            change Nat.card Q = pPart q (Nat.card (K ⧸ (P : Subgroup K))) at hc
            have hq_nd : ¬ q ∣ Nat.card (K ⧸ (P : Subgroup K)) := hqp ▸ (hp.coprime_iff_not_dvd.mp hQ_cop.symm)
            rw [hc]; unfold pPart; rw [Nat.factorization_eq_zero_of_not_dvd hq_nd, pow_zero]
          have : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp h1).1
          exact inferInstance
        · obtain ⟨Q0⟩ := (inferInstance : Nonempty (Sylow q K))
          have hQ0_cyc : IsCyclic Q0 := hKsyl q Q0
          let Q1 : Sylow q (K ⧸ (P : Subgroup K)) := Q0.mapSurjective (QuotientGroup.mk'_surjective _)
          have hQ1_cyc : IsCyclic Q1 := by
            let f : Q0 →* Q1 :=
              { toFun := fun x => ⟨QuotientGroup.mk x.1, ⟨x.1, x.2, rfl⟩⟩
                map_one' := Subtype.ext rfl
                map_mul' := fun _ _ => Subtype.ext rfl }
            exact isCyclic_of_surjective f (by rintro ⟨y, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
          obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (K ⧸ (P : Subgroup K)) Q1 Q
          let eConj : Q1 ≃* Q :=
            { toFun := fun y => ⟨g * y.1 * g⁻¹, by
                rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨y.1, y.2, rfl⟩⟩
              invFun := fun ⟨y, hy⟩ => ⟨g⁻¹ * y * g, by
                rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hy
                rcases hy with ⟨z, hz, heq⟩
                exact (show g⁻¹ * y * g = z by rw [← heq]; simp [MulAut.conj_apply, mul_assoc]) ▸ hz⟩
              left_inv := fun y => Subtype.ext (by group)
              right_inv := fun ⟨y, _⟩ => Subtype.ext (by group)
              map_mul' := fun u v => Subtype.ext (by
                change g * (u.1 * v.1) * g⁻¹ = (g * u.1 * g⁻¹) * (g * v.1 * g⁻¹); group) }
          exact isCyclic_of_surjective eConj.toMonoidHom eConj.surjective
      have hQ_cyc : IsCyclic (K ⧸ (P : Subgroup K)) := ih _ hQ_card_lt (K ⧸ (P : Subgroup K)) rfl inferInstance hQ_syl
      have hcop_P : Nat.Coprime (Nat.card P) (P : Subgroup K).index := by
        rw [Subgroup.index_eq_card, hP_card]; unfold pPart; exact hQ_cop.symm.pow_left _
      obtain ⟨M, hM_comp⟩ := Subgroup.exists_right_complement'_of_coprime hcop_P
      have hM_card : Nat.card M = Nat.card (K ⧸ (P : Subgroup K)) := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (P : Subgroup K)
        have hbij := (Subgroup.isComplement_iff_bijective (P : Subgroup K) M).mp (Subgroup.isComplement'_def.mp hM_comp)
        have h2 : Nat.card P * Nat.card M = Nat.card K := by
          rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ hbij)]
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h2.trans (h1.trans (mul_comm _ _)))
      have hM_cyc : IsCyclic M := by
        let πM : M →* (K ⧸ (P : Subgroup K)) := (QuotientGroup.mk' (P : Subgroup K)).comp M.subtype
        have hπM_inj : Function.Injective πM := by
          rw [injective_iff_map_eq_one]; intro x hx
          have hxP : x.1 ∈ (P : Subgroup K) := (QuotientGroup.eq_one_iff x.1).mp hx
          have hbot : (P : Subgroup K) ⊓ M = ⊥ := hM_comp.disjoint.eq_bot
          have : x.1 ∈ (P : Subgroup K) ⊓ M := ⟨hxP, x.2⟩
          rw [hbot, Subgroup.mem_bot] at this; exact Subtype.ext this
        have hπM_bij := bijective_of_injective_of_card_eq hπM_inj hM_card
        exact isCyclic_of_surjective (MulEquiv.ofBijective πM hπM_bij).symm.toMonoidHom
          (MulEquiv.ofBijective πM hπM_bij).symm.surjective
      obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := P)
      obtain ⟨b, hb⟩ := IsCyclic.exists_generator (α := M)
      have ha_ord : orderOf a.1 = Nat.card P := by
        have h1 : orderOf a.1 = orderOf a := orderOf_injective (P : Subgroup K).subtype Subtype.val_injective a
        rw [h1, orderOf_eq_card_of_forall_mem_zpowers ha]
      have hb_ord : orderOf b.1 = Nat.card M := by
        have h1 : orderOf b.1 = orderOf b := orderOf_injective M.subtype Subtype.val_injective b
        rw [h1, orderOf_eq_card_of_forall_mem_zpowers hb]
      have hcop_ab : Nat.Coprime (orderOf a.1) (orderOf b.1) := by
        rw [ha_ord, hb_ord, hM_card, hP_card]; unfold pPart; exact hQ_cop.symm.pow_left _
      have hcomm_ab : Commute a.1 b.1 :=
        commute_of_nilpotent_coprime hKnilp P a (Nat.card M) b.1 hb_ord (hM_card ▸ hQ_cop)
      have hab_ord : orderOf (a.1 * b.1) = Nat.card K := by
        rw [hcomm_ab.orderOf_mul_eq_mul_orderOf_of_coprime hcop_ab, ha_ord, hb_ord, hM_card]
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (P : Subgroup K)
        rw [mul_comm]; exact h1.symm
      exact isCyclic_of_orderOf_eq_card (a.1 * b.1) hab_ord

/-- The automorphism group of a cyclic group is abelian. -/
lemma isMulCommutative_mulAut_of_isCyclic {D : Type*} [Group D] [IsCyclic D] :
    IsMulCommutative (MulAut D) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := D)
  constructor; constructor; intro φ ψ
  ext x
  obtain ⟨k, rfl⟩ := hg x
  obtain ⟨a, ha⟩ := hg (φ g)
  obtain ⟨b, hb⟩ := hg (ψ g)
  change φ (ψ (g ^ k)) = ψ (φ (g ^ k))
  rw [map_zpow, map_zpow, map_zpow, map_zpow]
  have ha' : φ g = g ^ a := ha.symm
  have hb' : ψ g = g ^ b := hb.symm
  rw [hb', map_zpow, ha', map_zpow, hb', ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
  congr 1; ring

/-- A Rukolaine group with noncyclic Sylow `2`-subgroup has no surjective homomorphism onto `C_4`. -/
lemma no_C4_quotient_of_hasPropertyR_noncyclic_sylow2 {G : Type*} [Group G] [Finite G]
    (hR : HasPropertyR G) (P : Sylow 2 G) (hPnc : ¬ IsCyclic P)
    (φ : G →* Multiplicative (ZMod 4)) (hsurj : Function.Surjective φ) : False := by
  have hdvd2 : 2 ∣ Nat.card G := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have hc4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
      rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv, hc4] at h1
    exact (by decide : 2 ∣ 4).trans ⟨Nat.card φ.ker, h1⟩
  have hloc2 : HasLocalPropertyR G 2 := (lem_2_1_basics_proved.2.2.mp hR) 2 Nat.prime_two hdvd2
  have hlt4 := (lem_2_5_small_support_proved 2 Nat.prime_two P hPnc hloc2).2.1
  let Iu : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hIu4 : Iu ^ 4 = 1 := Units.ext (by simp [Iu, show (4 : ℕ) = 2 * 2 by rfl])
  let μ : LinearChar G :=
    { toFun := fun g => Iu ^ (Multiplicative.toAdd (φ g)).val
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        simp only [map_mul, toAdd_mul, ZMod.val_add, ← pow_add]
        have hmod := Nat.div_add_mod ((Multiplicative.toAdd (φ g₁)).val + (Multiplicative.toAdd (φ g₂)).val) 4
        conv_rhs => rw [← hmod, pow_add, pow_mul, hIu4, one_pow, one_mul] }
  have hord_lt : orderOf (μ.comp (P : Subgroup G).subtype) < 4 := hlt4 μ
  have hφP_surj : Function.Surjective (φ.comp (P : Subgroup G).subtype) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let Q : Sylow 2 (Multiplicative (ZMod 4)) := P.mapSurjective hsurj
    have hQ_card : Nat.card Q = 4 := by
      have h1 := Q.card_eq_multiplicity
      change Nat.card Q = pPart 2 (Nat.card (Multiplicative (ZMod 4))) at h1
      rw [h1, Nat.card_eq_fintype_card, show Fintype.card (Multiplicative (ZMod 4)) = 4 by simp [ZMod.card], pPart_two_4_35]
    have hQ_top : (Q : Subgroup (Multiplicative (ZMod 4))) = ⊤ :=
      Subgroup.eq_of_le_of_card_ge le_top (by
        rw [hQ_card, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]; simp [ZMod.card])
    intro y
    have hy : y ∈ (Q : Subgroup (Multiplicative (ZMod 4))) := hQ_top ▸ Subgroup.mem_top y
    rcases hy with ⟨x, hxP, rfl⟩; exact ⟨⟨x, hxP⟩, rfl⟩
  obtain ⟨x, hx⟩ := hφP_surj (Multiplicative.ofAdd (1 : ZMod 4))
  have hμx : (μ.comp (P : Subgroup G).subtype) x = Iu := by
    change Iu ^ (Multiplicative.toAdd (φ x.1)).val = Iu
    rw [show φ x.1 = Multiplicative.ofAdd (1 : ZMod 4) from hx, toAdd_ofAdd,
      show (1 : ZMod 4).val = 1 by decide, pow_one]
  have hord_ge4 : 4 ∣ orderOf (μ.comp (P : Subgroup G).subtype) := by
    have hpow := pow_orderOf_eq_one (μ.comp (P : Subgroup G).subtype)
    have hx_pow : Iu ^ orderOf (μ.comp (P : Subgroup G).subtype) = 1 := by
      have h1 := DFunLike.congr_fun hpow x
      change ((μ.comp (P : Subgroup G).subtype) x) ^ orderOf (μ.comp (P : Subgroup G).subtype) = 1 at h1
      rwa [hμx] at h1
    rw [← orderOf_Iu_35]; exact orderOf_dvd_of_pow_eq_one hx_pow
  have hord_pos : 0 < orderOf (μ.comp (P : Subgroup G).subtype) := by
    refine orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, ?_⟩)
    apply MonoidHom.ext; intro y
    change ((μ.comp (P : Subgroup G).subtype) y) ^ 4 = 1
    change (Iu ^ (Multiplicative.toAdd (φ y.1)).val) ^ 4 = 1
    rw [← pow_mul, mul_comm, pow_mul, hIu4, one_pow]
  have := Nat.le_of_dvd hord_pos hord_ge4
  omega

private lemma no_order3_aut_of_char_index2 {P : Type*} [Group P]
    (α : MulAut P) (hα3 : α ^ 3 = 1)
    (φ : P →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
    (hker_le : φ.ker ≤ commutator P)
    (hsurj : Function.Surjective φ)
    (hpres : ∀ x : P, (φ (α x)).2 = (φ x).2) :
    ∀ x : P, Abelianization.of (α x) = Abelianization.of x := by
  have hker_eq : φ.ker = commutator P :=
    le_antisymm hker_le (Abelianization.commutator_subset_ker φ)
  have hchar : (commutator P).Characteristic := inferInstance
  have hφ_eq : ∀ x y : P, φ x = φ y → φ (α x) = φ (α y) := fun x y hxy => by
    have hmem : y⁻¹ * x ∈ commutator P := hker_eq ▸ (by simp [hxy])
    have hmem' : α (y⁻¹ * x) ∈ commutator P :=
      (Subgroup.characteristic_iff_map_le.mp hchar α) ⟨_, hmem, rfl⟩
    have hker : φ (α (y⁻¹ * x)) = 1 := by
      have : α (y⁻¹ * x) ∈ φ.ker := hker_eq.symm ▸ hmem'
      exact this
    simp only [map_mul, map_inv] at hker
    exact (eq_of_inv_mul_eq_one hker).symm
  -- Build induced automorphism αbar on C_2 × C_2!
  let a1 : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 1, 1)
  let a2 : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
  let αbar : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := fun v => φ (α (hsurj v).choose)
  have hαbar_φ : ∀ x : P, αbar (φ x) = φ (α x) := fun x =>
    hφ_eq (hsurj (φ x)).choose x (hsurj (φ x)).choose_spec
  have hαbar_mul : ∀ u v, αbar (u * v) = αbar u * αbar v := fun u v => by
    obtain ⟨x, rfl⟩ := hsurj u; obtain ⟨y, rfl⟩ := hsurj v
    rw [← map_mul, hαbar_φ, hαbar_φ, hαbar_φ, map_mul, map_mul]
  have hαbar_one : αbar 1 = 1 := by
    have := hαbar_φ 1; simpa using this
  have hαbar_3 : ∀ v, αbar (αbar (αbar v)) = v := fun v => by
    obtain ⟨x, rfl⟩ := hsurj v
    rw [hαbar_φ x, hαbar_φ (α x), hαbar_φ (α (α x))]
    have h3 : (α ^ 3) x = x := by rw [hα3]; rfl
    rw [pow_three, MulAut.mul_apply, MulAut.mul_apply] at h3
    rw [h3]
  have hαbar_snd : ∀ v, (αbar v).2 = v.2 := fun v => by
    obtain ⟨x, rfl⟩ := hsurj v; rw [hαbar_φ]; exact hpres x
  have hαbar_inj : Function.Injective αbar := fun u v huv => by
    rw [← hαbar_3 u, ← hαbar_3 v, huv]
  have hz2 : ∀ u : Multiplicative (ZMod 2), u = 1 ∨ u = Multiplicative.ofAdd 1 := fun u => by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd u) with h0 | h1
    · left; exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
    · right; exact Multiplicative.toAdd.injective (h1.trans (toAdd_ofAdd 1).symm)
  have h1_ne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := fun h => by
    have := congr_arg Multiplicative.toAdd h; simp at this
  have h1_sq : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
    apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_ofAdd, toAdd_one]; decide
  have ha1_fix : αbar a1 = a1 := by
    have h2 : (αbar a1).2 = 1 := hαbar_snd a1
    rcases hz2 (αbar a1).1 with h0 | h1
    · exfalso; have : αbar a1 = 1 := Prod.ext h0 h2
      have := hαbar_inj (this.trans hαbar_one.symm)
      exact h1_ne (congr_arg Prod.fst this)
    · exact Prod.ext h1 h2
  have ha2_fix : αbar a2 = a2 := by
    have h2 : (αbar a2).2 = Multiplicative.ofAdd 1 := hαbar_snd a2
    rcases hz2 (αbar a2).1 with h0 | h1
    · exact Prod.ext h0 h2
    · exfalso
      have hstep1 : αbar a2 = a1 * a2 := Prod.ext (by simp [a1, a2, h1]) (by simp [a1, a2, h2])
      have hstep2 : αbar (αbar a2) = a2 := by
        rw [hstep1, hαbar_mul, ha1_fix, hstep1, ← mul_assoc]
        have ha1_sq : a1 * a1 = 1 := Prod.ext h1_sq (one_mul 1)
        rw [ha1_sq, one_mul]
      have hstep3 := hαbar_3 a2
      rw [hstep2, hstep1] at hstep3
      exact h1_ne (congr_arg Prod.fst hstep3)
  have hαbar_id : ∀ v, αbar v = v := fun ⟨u1, u2⟩ => by
    rcases hz2 u1 with rfl | rfl <;> rcases hz2 u2 with rfl | rfl
    · exact hαbar_one
    · exact ha2_fix
    · exact ha1_fix
    · have : (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)) = a1 * a2 := by
        ext <;> simp [a1, a2]
      rw [this, hαbar_mul, ha1_fix, ha2_fix]
  intro x
  have hmem : x⁻¹ * α x ∈ commutator P := hker_eq ▸ (by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← hαbar_φ, hαbar_id, inv_mul_cancel])
  change (QuotientGroup.mk (α x) : Abelianization P) = QuotientGroup.mk x
  rw [QuotientGroup.eq]
  have : (α x)⁻¹ * x ∈ commutator P := by
    have := inv_mem hmem; simpa [mul_inv_rev] using this
  exact this

/-- No `DihedralGroup (2^(n-1))` (`n ≥ 3`) admits an automorphism of order `3` acting nontrivially
on its abelianization. -/
lemma no_order3_aut_dihedral {n : ℕ} (hn : 3 ≤ n) (α : MulAut (DihedralGroup (2 ^ (n - 1))))
    (hα3 : α ^ 3 = 1) (hact_nt : ∃ x : DihedralGroup (2 ^ (n - 1)),
      Abelianization.of (α x) ≠ Abelianization.of x) : False := by
  let m := 2 ^ (n - 1)
  have hm4 : 4 ≤ m := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  let R : Subgroup (DihedralGroup m) :=
    { carrier := {x | ∃ k : ZMod m, x = DihedralGroup.r k}
      one_mem' := ⟨0, rfl⟩
      mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
      inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩ }
  have hr_pow : ∀ t : ℕ, (DihedralGroup.r (1 : ZMod m)) ^ t = DihedralGroup.r (t : ZMod m) := fun t => by
    induction t with
    | zero => rw [pow_zero, Nat.cast_zero]; rfl
    | succ t ih => rw [pow_succ, ih]; change DihedralGroup.r ((t : ZMod m) + 1) = _; push_cast; rfl
  have hR_inv : ∀ x ∈ R, α x ∈ R := by
    intro x hx
    have hα_r1 : α (DihedralGroup.r 1) ∈ R := by
      cases h : α (DihedralGroup.r 1) with
      | r k => exact ⟨k, rfl⟩
      | sr k =>
        exfalso
        have hsq : (α (DihedralGroup.r 1)) ^ 2 = 1 := by
          rw [h, sq]; change DihedralGroup.r (k - k) = DihedralGroup.r 0; rw [sub_self]
        have hr2 : (DihedralGroup.r (1 : ZMod m)) ^ 2 = 1 := α.injective (by rw [map_pow, hsq, map_one])
        rw [hr_pow 2] at hr2
        have hval : (2 : ZMod m) = 0 := by
          change DihedralGroup.r (2 : ZMod m) = DihedralGroup.r 0 at hr2
          injection hr2
        have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp hval
        have := Nat.le_of_dvd (by decide) hdvd; omega
    rcases hx with ⟨k, rfl⟩
    have hpow : DihedralGroup.r k = (DihedralGroup.r (1 : ZMod m)) ^ k.val := by
      rw [hr_pow k.val, ZMod.natCast_zmod_val]
    rw [hpow, map_pow]; exact R.pow_mem hα_r1 k.val
  have hR_iff : ∀ x, α x ∈ R ↔ x ∈ R := fun x =>
    ⟨fun h => by
      have h3 : (α ^ 3) x = x := by rw [hα3]; rfl
      rw [← h3, pow_three, MulAut.mul_apply, MulAut.mul_apply]
      exact hR_inv _ (hR_inv _ h), hR_inv x⟩
  let φ : DihedralGroup m →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    { toFun := fun x => match x with
        | DihedralGroup.r k => (Multiplicative.ofAdd (k.val : ZMod 2), 1)
        | DihedralGroup.sr k => (Multiplicative.ofAdd (k.val : ZMod 2), Multiplicative.ofAdd 1)
      map_one' := by change (Multiplicative.ofAdd ((0 : ZMod m).val : ZMod 2), 1) = (1, 1); simp
      map_mul' := fun x y => by
        have hm2 : 2 ∣ m := dvd_pow_self 2 (by omega)
        have hadd : ∀ a b : ZMod m, ((a + b).val : ZMod 2) = (a.val : ZMod 2) + (b.val : ZMod 2) := fun a b => by
          rw [ZMod.val_add]; symm
          have hmod := Nat.div_add_mod (a.val + b.val) m
          have h0 : ((m : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff m 2).mpr hm2
          have h1 := congr_arg (Nat.cast (R := ZMod 2)) hmod
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, h0, zero_mul, zero_add] at h1; exact h1.symm
        have hsub : ∀ a b : ZMod m, ((a - b).val : ZMod 2) = (a.val : ZMod 2) + (b.val : ZMod 2) := fun a b => by
          have h1 := hadd (a - b) b; rw [sub_add_cancel] at h1
          have h2z : ∀ u : ZMod 2, u + u = 0 := by decide
          calc ((a - b).val : ZMod 2) = ((a - b).val : ZMod 2) + ((b.val : ZMod 2) + (b.val : ZMod 2)) := by rw [h2z, add_zero]
            _ = (((a - b).val : ZMod 2) + (b.val : ZMod 2)) + (b.val : ZMod 2) := by ring
            _ = (a.val : ZMod 2) + (b.val : ZMod 2) := by rw [← h1]
        have hone1 : (1 : ZMod 2) + 1 = 0 := by decide
        cases x with
        | r i => cases y with
          | r j => apply Prod.ext <;> simp [← ofAdd_add, hadd]
          | sr j => apply Prod.ext <;> simp [← ofAdd_add, hsub, add_comm]
        | sr i => cases y with
          | r j => apply Prod.ext <;> simp [← ofAdd_add, hadd]
          | sr j => apply Prod.ext
                    · simp [← ofAdd_add, hsub, add_comm]
                    · change 1 = Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1
                      rw [← ofAdd_add, hone1]; rfl }
  have hker_le_comm : φ.ker ≤ commutator (DihedralGroup m) := by
    intro x hx
    cases x with
    | sr k =>
      have h2 := congr_arg Prod.snd hx
      change Multiplicative.ofAdd (1 : ZMod 2) = 1 at h2
      exact absurd (congr_arg Multiplicative.toAdd h2) (by decide)
    | r k =>
      have h1 := congr_arg (fun p => Multiplicative.toAdd p.1) hx
      change (k.val : ZMod 2) = 0 at h1
      rcases (ZMod.natCast_eq_zero_iff k.val 2).mp h1 with ⟨t, ht⟩
      have hcomm : DihedralGroup.sr (0 : ZMod m) * DihedralGroup.r (-(t : ZMod m)) *
          (DihedralGroup.sr (0 : ZMod m))⁻¹ * (DihedralGroup.r (-(t : ZMod m)))⁻¹ = DihedralGroup.r k := by
        have hsr0_inv : (DihedralGroup.sr (0 : ZMod m))⁻¹ = DihedralGroup.sr 0 := rfl
        have hr_inv : (DihedralGroup.r (-(t : ZMod m)))⁻¹ = DihedralGroup.r (t : ZMod m) := by
          change DihedralGroup.r (-(-(t : ZMod m))) = _; rw [neg_neg]
        rw [hsr0_inv, hr_inv, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r]
        congr 1
        have : (0 : ZMod m) - (0 + -(t : ZMod m)) + (t : ZMod m) = ((2 * t : ℕ) : ZMod m) := by push_cast; ring
        rw [this, ← ht, ZMod.natCast_zmod_val]
      rw [← hcomm]
      change _ ∈ ⁅(⊤ : Subgroup (DihedralGroup m)), ⊤⁆
      simpa [commutatorElement_def] using
        Subgroup.commutator_mem_commutator (Subgroup.mem_top (DihedralGroup.sr (0 : ZMod m)))
          (Subgroup.mem_top (DihedralGroup.r (-(t : ZMod m))))
  have hsurj : Function.Surjective φ := by
    rintro ⟨u1, u2⟩
    have hz2 : ∀ u : Multiplicative (ZMod 2), u = 1 ∨ u = Multiplicative.ofAdd 1 := fun u => by
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd u) with h0 | h1
      · left; exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
      · right; exact Multiplicative.toAdd.injective (h1.trans (toAdd_ofAdd 1).symm)
    rcases hz2 u1 with rfl | rfl <;> rcases hz2 u2 with rfl | rfl
    · exact ⟨DihedralGroup.r 0, Prod.ext (by change Multiplicative.ofAdd ((0 : ZMod m).val : ZMod 2) = 1; simp) rfl⟩
    · exact ⟨DihedralGroup.sr 0, Prod.ext (by change Multiplicative.ofAdd ((0 : ZMod m).val : ZMod 2) = 1; simp) rfl⟩
    · exact ⟨DihedralGroup.r 1, Prod.ext (by change Multiplicative.ofAdd ((1 : ZMod m).val : ZMod 2) = _; rw [ZMod.val_one]; rfl) rfl⟩
    · exact ⟨DihedralGroup.sr 1, Prod.ext (by change Multiplicative.ofAdd ((1 : ZMod m).val : ZMod 2) = _; rw [ZMod.val_one]; rfl) rfl⟩
  have hpres : ∀ x : DihedralGroup m, (φ (α x)).2 = (φ x).2 := fun x => by
    cases hx : x with
    | r k =>
      rcases hR_inv (DihedralGroup.r k) ⟨k, rfl⟩ with ⟨j, hj⟩
      rw [hj]; rfl
    | sr k =>
      have hnotR : α (DihedralGroup.sr k) ∉ R := fun h => by
        rcases (hR_iff _).mp h with ⟨j, hj⟩; cases hj
      cases h : α (DihedralGroup.sr k) with
      | r j => exact absurd ⟨j, h⟩ hnotR
      | sr j => rfl
  obtain ⟨x, hx⟩ := hact_nt
  exact hx (no_order3_aut_of_char_index2 α hα3 φ hker_le_comm hsurj hpres x)

/-- No `SemidihedralGroup n hn` (`n ≥ 4`) admits an automorphism of order `3` acting nontrivially
on its abelianization. -/
lemma no_order3_aut_semidihedral {n : ℕ} (hn : 4 ≤ n) (α : MulAut (SemidihedralGroup n hn))
    (hα3 : α ^ 3 = 1) (hact_nt : ∃ x : SemidihedralGroup n hn,
      Abelianization.of (α x) ≠ Abelianization.of x) : False := by
  let m := 2 ^ (n - 1)
  have hm8 : 8 ≤ m := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have hm2 : 2 ∣ m := dvd_pow_self 2 (by omega)
  let R : Subgroup (SemidihedralGroup n hn) := SemidirectProduct.inl.range
  have hsr_pow4 : ∀ x : SemidihedralGroup n hn, x.right = Multiplicative.ofAdd 1 → x ^ 4 = 1 := fun x hx => by
    have hsq : x ^ 2 = SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd x.left * (2 ^ (n - 2) : ZMod m))) := by
      rw [sq]; apply SemidirectProduct.ext
      · simp only [SemidirectProduct.mul_left, hx, SemidirectProduct.left_inl]
        apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_ofAdd]
        have hact : Multiplicative.toAdd (sdAction n hn (Multiplicative.ofAdd (1 : ZMod 2)) x.left) =
            (2 ^ (n - 2) - 1 : ZMod m) * Multiplicative.toAdd x.left := by
          simp [sdAction, sdAuto, sdFactor, show (1 : ZMod 2).val = 1 by decide]
        rw [hact]; ring
      · simp only [SemidirectProduct.mul_right, hx, SemidirectProduct.right_inl]
        apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_ofAdd, toAdd_one]; decide
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, ← map_pow]
    suffices h0 : (Multiplicative.ofAdd (Multiplicative.toAdd x.left * (2 ^ (n - 2) : ZMod m))) ^ 2 = 1 by
      rw [h0, map_one]
    apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul]
    have h2m : ((2 : ZMod m) * (2 ^ (n - 2) : ZMod m)) = 0 := by
      have heq : 2 * 2 ^ (n - 2) = m := by dsimp only [m]; rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
      calc (2 : ZMod m) * (2 ^ (n - 2) : ZMod m) = ((2 * 2 ^ (n - 2) : ℕ) : ZMod m) := by push_cast; rfl
        _ = (m : ZMod m) := by rw [heq]
        _ = 0 := ZMod.natCast_self m
    calc ((2 : ℕ) : ZMod m) * (Multiplicative.toAdd x.left * (2 ^ (n - 2) : ZMod m))
        = Multiplicative.toAdd x.left * ((2 : ZMod m) * (2 ^ (n - 2) : ZMod m)) := by push_cast; ring
      _ = 0 := by rw [h2m, mul_zero]
  have hz2 : ∀ u : Multiplicative (ZMod 2), u = 1 ∨ u = Multiplicative.ofAdd 1 := fun u => by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd u) with h0 | h1
    · left; exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
    · right; exact Multiplicative.toAdd.injective (h1.trans (toAdd_ofAdd 1).symm)
  have hmemR_iff : ∀ x : SemidihedralGroup n hn, x ∈ R ↔ x.right = 1 := fun x => by
    constructor
    · rintro ⟨a, rfl⟩; rfl
    · intro hr; exact ⟨x.left, SemidirectProduct.ext rfl hr.symm⟩
  have hR_inv : ∀ x ∈ R, α x ∈ R := by
    intro x hx
    have hα_a1 : α (SemidirectProduct.inl (Multiplicative.ofAdd 1)) ∈ R := by
      rw [hmemR_iff]
      rcases hz2 (α (SemidirectProduct.inl (Multiplicative.ofAdd 1))).right with h1 | h2
      · exact h1
      · exfalso
        have h4 : (α (SemidirectProduct.inl (Multiplicative.ofAdd 1))) ^ 4 = 1 := hsr_pow4 _ h2
        have ha4 : (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod m)) : SemidihedralGroup n hn) ^ 4 = 1 :=
          α.injective (by rw [map_pow, h4, map_one])
        rw [← map_pow] at ha4
        have h1 : (Multiplicative.ofAdd (1 : ZMod m)) ^ 4 = 1 :=
          SemidirectProduct.inl_injective (ha4.trans (map_one _).symm)
        have hval : (4 : ZMod m) = 0 := by
          have := congr_arg Multiplicative.toAdd h1
          simpa [toAdd_pow, nsmul_eq_mul] using this
        have hdvd : m ∣ 4 := (ZMod.natCast_eq_zero_iff 4 m).mp hval
        have := Nat.le_of_dvd (by decide) hdvd; omega
    rcases hx with ⟨a, rfl⟩
    have ha_pow : a = (Multiplicative.ofAdd (1 : ZMod m)) ^ (Multiplicative.toAdd a).val := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [ha_pow, map_pow, map_pow]; exact R.pow_mem hα_a1 _
  have hR_iff : ∀ x, α x ∈ R ↔ x ∈ R := fun x =>
    ⟨fun h => by
      have h3 : (α ^ 3) x = x := by rw [hα3]; rfl
      rw [← h3, pow_three, MulAut.mul_apply, MulAut.mul_apply]
      exact hR_inv _ (hR_inv _ h), hR_inv x⟩
  let cast2 : ZMod m →+* ZMod 2 := ZMod.castHom hm2 (ZMod 2)
  let φ : SemidihedralGroup n hn →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    { toFun := fun x => (Multiplicative.ofAdd (cast2 (Multiplicative.toAdd x.left)), x.right)
      map_one' := by simp
      map_mul' := fun x y => by
        apply Prod.ext
        · simp only [SemidirectProduct.mul_left, toAdd_mul, map_add, ofAdd_add]
          congr 1; apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd]
          rcases hz2 x.right with hx1 | hx2
          · rw [hx1, map_one, MulAut.one_apply]
          · rw [hx2]
            have hact : Multiplicative.toAdd (sdAction n hn (Multiplicative.ofAdd (1 : ZMod 2)) y.left) =
                (2 ^ (n - 2) - 1 : ZMod m) * Multiplicative.toAdd y.left := by
              simp [sdAction, sdAuto, sdFactor, show (1 : ZMod 2).val = 1 by decide]
            rw [hact, map_mul, map_sub, map_pow, map_ofNat, map_one, show (2 : ZMod 2) = 0 by decide,
              zero_pow (by omega), zero_sub, neg_one_mul]
            exact (by decide : ∀ u : ZMod 2, -u = u) _
        · rfl }
  have hker_le_comm : φ.ker ≤ commutator (SemidihedralGroup n hn) := by
    intro x hx
    have hxr : x.right = 1 := congr_arg Prod.snd hx
    have hxl : cast2 (Multiplicative.toAdd x.left) = 0 := by
      have := congr_arg (fun p => Multiplicative.toAdd p.1) hx; simpa [φ] using this
    have hx_ev : 2 ∣ (Multiplicative.toAdd x.left).val := by
      have hcast : ((Multiplicative.toAdd x.left).val : ZMod 2) = 0 := by
        have h1 := congr_arg cast2 (ZMod.natCast_zmod_val (Multiplicative.toAdd x.left))
        rw [map_natCast, hxl] at h1; exact h1
      exact (ZMod.natCast_eq_zero_iff _ 2).mp hcast
    rcases hx_ev with ⟨t, ht⟩
    have hunit : IsUnit ((2 ^ (n - 3) : ZMod m) - 1) := by
      rw [← ZMod.natCast_zmod_val ((2 ^ (n - 3) : ZMod m) - 1), ZMod.isUnit_iff_coprime]
      have hodd : ¬ 2 ∣ ((2 ^ (n - 3) : ZMod m) - 1).val := by
        intro h2d
        have h0 : (((2 ^ (n - 3) : ZMod m) - 1).val : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ 2).mpr h2d
        have hc := congr_arg cast2 (ZMod.natCast_zmod_val ((2 ^ (n - 3) : ZMod m) - 1))
        have hnz : n - 3 ≠ 0 := by omega
        simp only [map_natCast, map_sub, map_pow, map_ofNat, map_one, show (2 : ZMod 2) = 0 by decide,
          zero_pow hnz, zero_sub] at hc
        rw [h0] at hc
        exact absurd hc.symm (by decide : (-1 : ZMod 2) ≠ 0)
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm.pow_right (n - 1)
    obtain ⟨u, hu⟩ := hunit
    let c : ZMod m := (t : ZMod m) * (u⁻¹ : (ZMod m)ˣ).1
    let g_s : SemidihedralGroup n hn := SemidirectProduct.inr (Multiplicative.ofAdd 1)
    let g_a : SemidihedralGroup n hn := SemidirectProduct.inl (Multiplicative.ofAdd c)
    have hcomm : g_s * g_a * g_s⁻¹ * g_a⁻¹ = x := by
      have hgs_inv : g_s⁻¹ = g_s := (eq_inv_of_mul_eq_one_left (by
        apply SemidirectProduct.ext
        · simp [g_s]
        · simp only [g_s, SemidirectProduct.mul_right, SemidirectProduct.right_inr, SemidirectProduct.one_right]
          apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_ofAdd, toAdd_one]; decide)).symm
      rw [hgs_inv]
      apply SemidirectProduct.ext
      · simp only [g_s, g_a, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
          SemidirectProduct.left_inr, SemidirectProduct.right_inr, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl, SemidirectProduct.inv_left,
          one_mul, mul_one, map_one, MulAut.one_apply, inv_one]
        apply Multiplicative.toAdd.injective
        have hact : Multiplicative.toAdd (sdAction n hn (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd c)) =
            (2 ^ (n - 2) - 1 : ZMod m) * c := by
          simp [sdAction, sdAuto, sdFactor, show (1 : ZMod 2).val = 1 by decide]
        have hsq1 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by
          apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_ofAdd, toAdd_one]; decide
        simp only [hsq1, map_one, MulAut.one_apply, toAdd_mul, toAdd_inv, toAdd_ofAdd, hact]
        have h2pow : (2 : ZMod m) * (2 ^ (n - 3) : ZMod m) = (2 ^ (n - 2) : ZMod m) := by
          rw [← pow_succ', show n - 3 + 1 = n - 2 by omega]
        calc (2 ^ (n - 2) - 1 : ZMod m) * c + -c
            = c * (2 * ((2 ^ (n - 3) : ZMod m) - 1)) := by rw [mul_sub, mul_one, h2pow]; ring
          _ = 2 * ((t : ZMod m) * ((u⁻¹ : (ZMod m)ˣ).1 * (u : (ZMod m)ˣ).1)) := by dsimp only [c]; rw [hu]; ring
          _ = ((2 * t : ℕ) : ZMod m) := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]; push_cast; ring
          _ = Multiplicative.toAdd x.left := by rw [← ht, ZMod.natCast_zmod_val]
      · simp only [g_s, g_a, SemidirectProduct.mul_right, SemidirectProduct.right_inr,
          SemidirectProduct.right_inl, SemidirectProduct.inv_right, mul_one, inv_one, hxr]
        apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_ofAdd, toAdd_one]; decide
    rw [← hcomm]
    change _ ∈ ⁅(⊤ : Subgroup (SemidihedralGroup n hn)), ⊤⁆
    simpa [commutatorElement_def] using
      Subgroup.commutator_mem_commutator (Subgroup.mem_top g_s) (Subgroup.mem_top g_a)
  have hsurj : Function.Surjective φ := by
    rintro ⟨u1, u2⟩
    rcases hz2 u1 with rfl | rfl
    · exact ⟨SemidirectProduct.inr u2, by simp [φ]⟩
    · exact ⟨SemidirectProduct.inl (Multiplicative.ofAdd 1) * SemidirectProduct.inr u2, by simp [φ]⟩
  have hpres : ∀ x : SemidihedralGroup n hn, (φ (α x)).2 = (φ x).2 := fun x => by
    change (α x).right = x.right
    rcases hz2 x.right with hx1 | hx2
    · exact (hmemR_iff (α x)).mp (hR_inv x ((hmemR_iff x).mpr hx1)) |>.trans hx1.symm
    · rcases hz2 (α x).right with h1 | h2
      · exfalso
        have hxR : x ∈ R := (hR_iff x).mp ((hmemR_iff (α x)).mpr h1)
        have hx1 : x.right = 1 := (hmemR_iff x).mp hxR
        have := congr_arg Multiplicative.toAdd (hx1.symm.trans hx2); simp at this
      · rw [h2, hx2]
  obtain ⟨x, hx⟩ := hact_nt
  exact hx (no_order3_aut_of_char_index2 α hα3 φ hker_le_comm hsurj hpres x)

/-- Exclusion of `exp(N/N') ≥ 4` via Lemma 2.5(1) (`charInner` on `U = A^2`). -/
lemma exp4_C4sq_exclusion {Z : Type*} [Group Z] [Finite Z]
    (hRZ : HasPropertyR Z)
    (A : Subgroup Z) [A.Normal] (hA_ab : IsMulCommutative A)
    (hA_exp4 : ∀ a : A, a ^ 4 = 1)
    (hA_card : Nat.card A = 16)
    (hA2_card : Nat.card (Subgroup.closure {y : A | ∃ x : A, y = x ^ 2}) = 4)
    (hZ_card : Nat.card Z = 96)
    (x3 : Z) (hx3_ord : orderOf x3 = 3)
    (hx3_fpf : ∀ a : A, x3 * a.1 * x3⁻¹ = a.1 → a = 1)
    (PZ : Sylow 2 Z) (hA_le_PZ : A ≤ (PZ : Subgroup Z))
    (t : Z) (ht_PZ : t ∈ (PZ : Subgroup Z)) (ht_notA : t ∉ A)
    (ht_nt : ∃ a : A, ⟨t * a.1 * t⁻¹ * a.1⁻¹, A.mul_mem (Subgroup.Normal.conj_mem inferInstance a.1 a.2 t) (inv_mem a.2)⟩ ∉
      Subgroup.closure {y : A | ∃ x : A, y = x ^ 2}) :
    False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let U : Subgroup A := Subgroup.closure {y : A | ∃ x : A, y = x ^ 2}
  have hPZ_card : Nat.card PZ = 32 := by
    have h1 := PZ.card_eq_multiplicity; change Nat.card PZ = pPart 2 (Nat.card Z) at h1
    rw [h1, hZ_card, pPart_two_96_35]
  have hA_p : IsPGroup 2 A := IsPGroup.of_card (n := 4) hA_card
  have hA_nc : ¬ IsCyclic A := fun hcyc => by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A)
    have hord := orderOf_eq_card_of_forall_mem_zpowers hg
    have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one (hA_exp4 g)
    rw [hord, hA_card] at hdvd; revert hdvd; decide
  have hPZ_nc : ¬ IsCyclic PZ := fun hcyc => hA_nc (by
    let f : A →* PZ := { toFun := fun a => ⟨a.1, hA_le_PZ a.2⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
    have hf_inj : Function.Injective f := fun a b h => Subtype.ext (congr_arg (Subtype.val : PZ → Z) h)
    let eImg : A ≃* f.range := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
    exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective)
  have hloc2 : HasLocalPropertyR Z 2 := (lem_2_1_basics_proved.2.2.mp hRZ) 2 Nat.prime_two (by rw [hZ_card]; decide)
  let conjA (g : Z) : MulAut A :=
    { toFun := fun a => ⟨g * a.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance a.1 a.2 g⟩
      invFun := fun a => ⟨g⁻¹ * a.1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance a.1 a.2 g⟩
      left_inv := fun a => Subtype.ext (by group)
      right_inv := fun a => Subtype.ext (by group)
      map_mul' := fun a b => Subtype.ext (by
        change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
  have hA_idx_PZ : (A.subgroupOf (PZ : Subgroup Z)).index = 2 := by
    have h1 := Subgroup.card_mul_index (A.subgroupOf (PZ : Subgroup Z))
    have h2 : Nat.card (A.subgroupOf (PZ : Subgroup Z)) = 16 := by
      let e : A ≃ A.subgroupOf (PZ : Subgroup Z) :=
        { toFun := fun a => ⟨⟨a.1, hA_le_PZ a.2⟩, a.2⟩
          invFun := fun b => ⟨b.1.1, b.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Nat.card_congr e, hA_card]
    rw [h2, hPZ_card] at h1; omega
  have ht2_A : t ^ 2 ∈ A := by
    have : (A.subgroupOf (PZ : Subgroup Z)).Normal := Subgroup.normal_of_index_eq_two hA_idx_PZ
    have hq_card : Nat.card (PZ ⧸ A.subgroupOf (PZ : Subgroup Z)) = 2 := by
      rw [← Subgroup.index_eq_card, hA_idx_PZ]
    let _ : Fintype (PZ ⧸ A.subgroupOf (PZ : Subgroup Z)) := Fintype.ofFinite _
    have hfc : Fintype.card (PZ ⧸ A.subgroupOf (PZ : Subgroup Z)) = 2 := by rw [← Nat.card_eq_fintype_card, hq_card]
    have hpow := pow_card_eq_one (x := (QuotientGroup.mk ⟨t, ht_PZ⟩ : PZ ⧸ A.subgroupOf (PZ : Subgroup Z)))
    rw [hfc, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hpow
    exact hpow
  have hconj_t_sq : ∀ a : A, conjA t (conjA t a) = a := fun a => Subtype.ext (by
    change t * (t * a.1 * t⁻¹) * t⁻¹ = a.1
    have hcomm : (⟨t ^ 2, ht2_A⟩ : A) * a = a * ⟨t ^ 2, ht2_A⟩ := hA_ab.is_comm.comm _ _
    have h1 : t ^ 2 * a.1 = a.1 * t ^ 2 := congr_arg Subtype.val hcomm
    calc t * (t * a.1 * t⁻¹) * t⁻¹ = (t ^ 2 * a.1) * (t ^ 2)⁻¹ := by rw [sq]; group
      _ = (a.1 * t ^ 2) * (t ^ 2)⁻¹ := by rw [h1]
      _ = a.1 := by group)
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := hA_ab.is_comm.comm }
  let sqHom : A →* A := { toFun := fun a => a ^ 2, map_one' := one_pow 2, map_mul' := fun a b => mul_pow a b 2 }
  have hU_eq_range : U = sqHom.range := by
    apply le_antisymm
    · rw [Subgroup.closure_le]; rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro _ ⟨a, rfl⟩; exact Subgroup.subset_closure ⟨a, rfl⟩
  have hU_le_ker : U ≤ sqHom.ker := by
    rw [hU_eq_range]; rintro _ ⟨a, rfl⟩; change (a ^ 2) ^ 2 = 1; rw [← pow_mul]; exact hA_exp4 a
  have hker_card : Nat.card sqHom.ker = 4 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup sqHom.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv, ← hU_eq_range,
      hA2_card, hA_card] at h1; omega
  have hU_eq_ker : U = sqHom.ker := Subgroup.eq_of_le_of_card_ge hU_le_ker (by rw [hA2_card, hker_card])
  have hU_exp2 : ∀ u : U, u ^ 2 = 1 := fun u => Subtype.ext (by
    have hu : u.1 ∈ sqHom.ker := hU_eq_ker ▸ u.2
    exact hu)
  obtain ⟨a₀, ha₀⟩ := ht_nt
  let u₀ : A := a₀ ^ 2
  have hu₀_mem : u₀ ∈ U := Subgroup.subset_closure ⟨a₀, rfl⟩
  have htu₀_ne : u₀ * (conjA t u₀) ≠ 1 := by
    intro h1
    have hsq1 : (conjA t a₀ * a₀⁻¹) ^ 2 = 1 := by
      rw [mul_pow, inv_pow, ← map_pow (conjA t)]
      change conjA t u₀ * u₀⁻¹ = 1
      have hu₀_inv : u₀⁻¹ = u₀ := (eq_inv_of_mul_eq_one_left (by
        rw [← sq]; exact congr_arg Subtype.val (hU_exp2 ⟨u₀, hu₀_mem⟩))).symm
      rw [hu₀_inv, mul_comm]; exact h1
    have hmem_ker : conjA t a₀ * a₀⁻¹ ∈ U := hU_eq_ker.symm ▸ hsq1
    exact ha₀ hmem_ker
  -- Construct A ≃* Multiplicative (Fin 2 → ZMod 4)!
  have hA_iso_C4sq : Nonempty (A ≃* Multiplicative (Fin 2 → ZMod 4)) := by
    have hAU_card : Nat.card (A ⧸ U) = 4 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup U; rw [hA_card, hA2_card] at h1; omega
    have hAU_exp2 : ∀ q : A ⧸ U, q ^ 2 = 1 := fun q => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact Subgroup.subset_closure ⟨a, rfl⟩
    obtain ⟨eAU⟩ := elemAb_iso_fin_35 2 2 inferInstance hAU_exp2 hAU_card
    obtain ⟨a₁, ha₁⟩ := QuotientGroup.mk_surjective (eAU.symm (Multiplicative.ofAdd ![1, 0]))
    obtain ⟨a₂, ha₂⟩ := QuotientGroup.mk_surjective (eAU.symm (Multiplicative.ofAdd ![0, 1]))
    let φ4 : Multiplicative (Fin 2 → ZMod 4) →* A :=
      { toFun := fun v => a₁ ^ (Multiplicative.toAdd v 0).val * a₂ ^ (Multiplicative.toAdd v 1).val
        map_one' := by simp
        map_mul' := fun v w => by
          have hpow4 : ∀ (a : A) (k : ℕ), a ^ k = a ^ (k % 4) := fun a k => by
            have hmod := Nat.div_add_mod k 4
            conv_lhs => rw [← hmod, pow_add, pow_mul, hA_exp4 a, one_pow, one_mul]
          simp only [toAdd_mul, Pi.add_apply, ZMod.val_add]
          rw [← hpow4 a₁, ← hpow4 a₂, pow_add, pow_add]; ac_rfl }
    have hφ4_inj : Function.Injective φ4 := by
      rw [injective_iff_map_eq_one]; intro v hv
      have hv_mod2 : ∀ j : Fin 2, 2 ∣ (Multiplicative.toAdd v j).val := by
        have hq : QuotientGroup.mk (φ4 v) = (1 : A ⧸ U) := by rw [hv]; rfl
        have h1 : eAU (QuotientGroup.mk (φ4 v)) = 1 := by rw [hq, map_one]
        change eAU (QuotientGroup.mk (a₁ ^ (Multiplicative.toAdd v 0).val * a₂ ^ (Multiplicative.toAdd v 1).val)) = 1 at h1
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_pow, ha₁, ha₂,
          map_mul, map_pow, map_pow, eAU.apply_symm_apply, eAU.apply_symm_apply] at h1
        have h2 := congr_arg Multiplicative.toAdd h1
        have hf2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
        intro j; have hj := congr_fun h2 j
        rcases hf2 j with rfl | rfl
        · rw [toAdd_mul, toAdd_pow, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, Pi.add_apply,
            Pi.smul_apply, Pi.smul_apply, toAdd_one, Pi.zero_apply] at hj
          simp only [nsmul_eq_mul, Matrix.cons_val_zero, mul_one, mul_zero, add_zero] at hj
          exact (ZMod.natCast_eq_zero_iff _ 2).mp hj
        · rw [toAdd_mul, toAdd_pow, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, Pi.add_apply,
            Pi.smul_apply, Pi.smul_apply, toAdd_one, Pi.zero_apply] at hj
          simp only [nsmul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add] at hj
          exact (ZMod.natCast_eq_zero_iff _ 2).mp hj
      rcases hv_mod2 0 with ⟨k0, hk0⟩; rcases hv_mod2 1 with ⟨k1, hk1⟩
      have hsq_mem : a₁ ^ k0 * a₂ ^ k1 ∈ sqHom.ker := by
        change (a₁ ^ k0 * a₂ ^ k1) ^ 2 = 1
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k0 2, mul_comm k1 2, ← hk0, ← hk1]; exact hv
      rw [← hU_eq_ker] at hsq_mem
      have hq2 : eAU (QuotientGroup.mk (a₁ ^ k0 * a₂ ^ k1)) = 1 := by
        rw [(QuotientGroup.eq_one_iff _).mpr hsq_mem, map_one]
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_pow, ha₁, ha₂,
        map_mul, map_pow, map_pow, eAU.apply_symm_apply, eAU.apply_symm_apply] at hq2
      have h2 := congr_arg Multiplicative.toAdd hq2
      have hk0_ev : 2 ∣ k0 := by
        have := congr_fun h2 0
        rw [toAdd_mul, toAdd_pow, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, toAdd_one, Pi.zero_apply] at this
        simp only [nsmul_eq_mul, Matrix.cons_val_zero, mul_one, mul_zero, add_zero] at this
        exact (ZMod.natCast_eq_zero_iff _ 2).mp this
      have hk1_ev : 2 ∣ k1 := by
        have := congr_fun h2 1
        rw [toAdd_mul, toAdd_pow, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, toAdd_one, Pi.zero_apply] at this
        simp only [nsmul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add] at this
        exact (ZMod.natCast_eq_zero_iff _ 2).mp this
      apply Multiplicative.toAdd.injective; ext j
      have hlt0 := (Multiplicative.toAdd v 0).val_lt; have hlt1 := (Multiplicative.toAdd v 1).val_lt
      have hf2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      rcases hf2 j with rfl | rfl
      · have h0 : (Multiplicative.toAdd v 0).val = 0 := by rcases hk0_ev with ⟨r, rfl⟩; omega
        exact ZMod.val_injective 4 (h0.trans ZMod.val_zero.symm)
      · have h1 : (Multiplicative.toAdd v 1).val = 0 := by rcases hk1_ev with ⟨r, rfl⟩; omega
        exact ZMod.val_injective 4 (h1.trans ZMod.val_zero.symm)
    have hφ4_bij := bijective_of_injective_of_card_eq hφ4_inj (by rw [Nat.card_eq_fintype_card, hA_card]; simp [ZMod.card])
    exact ⟨(MulEquiv.ofBijective φ4 hφ4_bij).symm⟩
  obtain ⟨eA⟩ := hA_iso_C4sq
  let w₀ : A := u₀ * conjA t u₀
  have hw₀_ne1 : w₀ ≠ 1 := htu₀_ne
  have hw₀_inU : w₀ ∈ U := by
    have htu₀_inU : conjA t u₀ ∈ U := by rw [hU_eq_range]; exact ⟨conjA t a₀, (map_pow (conjA t) a₀ 2).symm⟩
    exact U.mul_mem hu₀_mem htu₀_inU
  have hw₀_sq : w₀ ^ 2 = 1 := congr_arg Subtype.val (hU_exp2 ⟨w₀, hw₀_inU⟩)
  have hex_coord : ∃ j : Fin 2, Multiplicative.toAdd (eA w₀) j = 2 := by
    have hv2 : ∀ j : Fin 2, Multiplicative.toAdd (eA w₀) j = 0 ∨ Multiplicative.toAdd (eA w₀) j = 2 := fun j => by
      have h1 : (eA w₀) ^ 2 = 1 := by rw [← map_pow, hw₀_sq, map_one]
      have h2 := congr_fun (congr_arg Multiplicative.toAdd h1) j
      simp only [toAdd_pow, Pi.smul_apply, toAdd_one, Pi.zero_apply] at h2
      have hcases : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
      rcases hcases (Multiplicative.toAdd (eA w₀) j) with hz | hz | hz | hz
      · exact Or.inl hz
      · exfalso; rw [hz] at h2; revert h2; decide
      · exact Or.inr hz
      · exfalso; rw [hz] at h2; revert h2; decide
    by_contra hall; push Not at hall
    apply hw₀_ne1; apply eA.injective; apply Multiplicative.toAdd.injective; ext j
    rw [map_one, toAdd_one]
    exact (hv2 j).resolve_right (hall j)
  obtain ⟨j₀, hj₀⟩ := hex_coord
  let Iu : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hIu4 : Iu ^ 4 = 1 := Units.ext (by simp [Iu, show (4 : ℕ) = 2 * 2 by rfl])
  let y : LinearChar A :=
    { toFun := fun a => Iu ^ (Multiplicative.toAdd (eA a) j₀).val
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [map_mul, toAdd_mul, Pi.add_apply, ZMod.val_add, ← pow_add]
        have hmod := Nat.div_add_mod ((Multiplicative.toAdd (eA a) j₀).val + (Multiplicative.toAdd (eA b) j₀).val) 4
        conv_rhs => rw [← hmod, pow_add, pow_mul, hIu4, one_pow, one_mul] }
  have hy_w0 : y w₀ = -1 := Units.ext (by
    change (Iu ^ (Multiplicative.toAdd (eA w₀) j₀).val : ℂ) = -1
    rw [hj₀, show (2 : ZMod 4).val = 2 by decide]; simp [Iu, Complex.I_sq])
  let ψ : LinearChar A :=
    { toFun := fun a => y a * y (conjA t a), map_one' := by simp, map_mul' := fun a b => by simp only [map_mul]; ac_rfl }
  have hψ_t : ∀ a : A, ψ (conjA t a) = ψ a := fun a => by
    change y (conjA t a) * y (conjA t (conjA t a)) = y a * y (conjA t a); rw [hconj_t_sq a, mul_comm]
  have hψ_u0 : ψ u₀ = -1 := by change y u₀ * y (conjA t u₀) = -1; rw [← map_mul]; exact hy_w0
  have hPZ_decomp : ∀ g : PZ, (g.1 ∈ A) ∨ (g.1 * t⁻¹ ∈ A) := fun g => by
    have : (A.subgroupOf (PZ : Subgroup Z)).Normal := Subgroup.normal_of_index_eq_two hA_idx_PZ
    have hq_card : Nat.card (PZ ⧸ A.subgroupOf (PZ : Subgroup Z)) = 2 := by rw [← Subgroup.index_eq_card, hA_idx_PZ]
    by_cases hA : g.1 ∈ A
    · exact Or.inl hA
    · right
      have htq : (QuotientGroup.mk ⟨t, ht_PZ⟩ : PZ ⧸ A.subgroupOf (PZ : Subgroup Z)) ≠ 1 := fun h =>
        ht_notA ((QuotientGroup.eq_one_iff (⟨t, ht_PZ⟩ : PZ)).mp h)
      have hgq : (QuotientGroup.mk g : PZ ⧸ A.subgroupOf (PZ : Subgroup Z)) ≠ 1 := fun h =>
        hA ((QuotientGroup.eq_one_iff g).mp h)
      have heq : (QuotientGroup.mk g : PZ ⧸ A.subgroupOf (PZ : Subgroup Z)) = QuotientGroup.mk ⟨t, ht_PZ⟩ := by
        by_contra hne
        let f : Fin 3 → (PZ ⧸ A.subgroupOf (PZ : Subgroup Z)) := ![1, QuotientGroup.mk ⟨t, ht_PZ⟩, QuotientGroup.mk g]
        have hf_inj : Function.Injective f := by
          intro i j hij
          have hf3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
          rcases hf3 i with rfl | rfl | rfl <;> rcases hf3 j with rfl | rfl | rfl
          · rfl
          · exact absurd hij.symm htq
          · exact absurd hij.symm hgq
          · exact absurd hij htq
          · rfl
          · exact absurd hij.symm hne
          · exact absurd hij hgq
          · exact absurd hij hne
          · rfl
        have := Nat.card_le_card_of_injective f hf_inj
        rw [Nat.card_eq_fintype_card, Fintype.card_fin, hq_card] at this; omega
      have h1 : (QuotientGroup.mk (g * ⟨t, ht_PZ⟩⁻¹) : PZ ⧸ A.subgroupOf (PZ : Subgroup Z)) = 1 := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, heq, mul_inv_cancel]
      exact (QuotientGroup.eq_one_iff (g * ⟨t, ht_PZ⟩⁻¹)).mp h1
  have hex_c : ∃ c : ℂˣ, c * c = ψ ⟨t ^ 2, ht2_A⟩ := by
    have h4u : (ψ ⟨t ^ 2, ht2_A⟩) ^ 4 = 1 := by rw [← map_pow, hA_exp4, map_one]
    have h4 : ((ψ ⟨t ^ 2, ht2_A⟩ : ℂˣ) : ℂ) ^ 4 = 1 := congr_arg Units.val h4u
    let r2 : ℂ := Real.sqrt 2 / 2
    have hr2_sq : r2 * r2 = 1 / 2 := by
      dsimp only [r2]
      have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      calc (Real.sqrt 2 / 2 : ℂ) * (Real.sqrt 2 / 2) = ((Real.sqrt 2 : ℂ) * Real.sqrt 2) / 4 := by ring
        _ = 2 / 4 := by rw [hsq]
        _ = 1 / 2 := by norm_num
    have hfact : ((ψ ⟨t ^ 2, ht2_A⟩ : ℂ) - 1) * ((ψ ⟨t ^ 2, ht2_A⟩ : ℂ) + 1) *
        ((ψ ⟨t ^ 2, ht2_A⟩ : ℂ) - Complex.I) * ((ψ ⟨t ^ 2, ht2_A⟩ : ℂ) + Complex.I) = 0 := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc ((ψ ⟨t ^ 2, ht2_A⟩ : ℂ) - 1) * ((ψ ⟨t ^ 2, ht2_A⟩ : ℂ) + 1) *
            ((ψ ⟨t ^ 2, ht2_A⟩ : ℂ) - Complex.I) * ((ψ ⟨t ^ 2, ht2_A⟩ : ℂ) + Complex.I)
          = ((ψ ⟨t ^ 2, ht2_A⟩ : ℂ) ^ 2 - 1) * ((ψ ⟨t ^ 2, ht2_A⟩ : ℂ) ^ 2 - Complex.I ^ 2) := by ring
        _ = (ψ ⟨t ^ 2, ht2_A⟩ : ℂ) ^ 4 - 1 := by rw [hI2]; ring
        _ = 0 := by rw [h4, sub_self]
    have hmk : ∀ z : ℂ, z * z = (ψ ⟨t ^ 2, ht2_A⟩ : ℂ) → ∃ c : ℂˣ, c * c = ψ ⟨t ^ 2, ht2_A⟩ := fun z hz => by
      have hzne : z ≠ 0 := fun h0 => (Units.ne_zero (ψ ⟨t ^ 2, ht2_A⟩)) (by rw [← hz, h0, zero_mul])
      exact ⟨Units.mk0 z hzne, Units.ext hz⟩
    rcases mul_eq_zero.mp hfact with h123 | h4'
    · rcases mul_eq_zero.mp h123 with h12 | h3'
      · rcases mul_eq_zero.mp h12 with h1' | h2'
        · exact hmk 1 (by rw [sub_eq_zero.mp h1']; ring)
        · exact hmk Complex.I (by rw [eq_neg_of_add_eq_zero_left h2', ← sq, Complex.I_sq])
      · refine hmk (r2 + r2 * Complex.I) ?_
        rw [sub_eq_zero.mp h3']
        calc (r2 + r2 * Complex.I) * (r2 + r2 * Complex.I)
            = r2 * r2 * (1 + Complex.I ^ 2) + 2 * (r2 * r2) * Complex.I := by ring
          _ = Complex.I := by rw [Complex.I_sq, hr2_sq]; ring
    · refine hmk (r2 - r2 * Complex.I) ?_
      rw [eq_neg_of_add_eq_zero_left h4']
      calc (r2 - r2 * Complex.I) * (r2 - r2 * Complex.I)
          = r2 * r2 * (1 + Complex.I ^ 2) - 2 * (r2 * r2) * Complex.I := by ring
        _ = -Complex.I := by rw [Complex.I_sq, hr2_sq]; ring
  obtain ⟨c, hc_sq⟩ := hex_c
  let ψtilde : LinearChar PZ :=
    { toFun := fun g => if hA : g.1 ∈ A then ψ ⟨g.1, hA⟩
        else ψ ⟨g.1 * t⁻¹, (hPZ_decomp g).resolve_left hA⟩ * c
      map_one' := by
        change (if hA : (1 : Z) ∈ A then ψ ⟨1, hA⟩ else _) = 1
        simp only [A.one_mem, ↓reduceDIte]; exact map_one ψ
      map_mul' := fun g₁ g₂ => by
        by_cases h1 : g₁.1 ∈ A <;> by_cases h2 : g₂.1 ∈ A
        · have h12 : (g₁ * g₂).1 ∈ A := A.mul_mem h1 h2
          simp only [h1, h2, h12, ↓reduceDIte]; exact map_mul ψ ⟨g₁.1, h1⟩ ⟨g₂.1, h2⟩
        · have h12 : (g₁ * g₂).1 ∉ A := fun h => h2 (by
            have : g₂.1 = g₁.1⁻¹ * (g₁ * g₂).1 := by simp
            rw [this]; exact A.mul_mem (A.inv_mem h1) h)
          simp only [h1, h2, h12, ↓reduceDIte]
          have h2' := (hPZ_decomp g₂).resolve_left h2
          have hmul : (⟨(g₁ * g₂).1 * t⁻¹, (hPZ_decomp (g₁ * g₂)).resolve_left h12⟩ : A) =
              ⟨g₁.1, h1⟩ * ⟨g₂.1 * t⁻¹, h2'⟩ := Subtype.ext (by simp [mul_assoc])
          rw [hmul, map_mul, mul_assoc]
        · have h12 : (g₁ * g₂).1 ∉ A := fun h => h1 (by
            have : g₁.1 = (g₁ * g₂).1 * g₂.1⁻¹ := by simp
            rw [this]; exact A.mul_mem h (A.inv_mem h2))
          simp only [h1, h2, h12, ↓reduceDIte]
          have h1' := (hPZ_decomp g₁).resolve_left h1
          have hmul : (⟨(g₁ * g₂).1 * t⁻¹, (hPZ_decomp (g₁ * g₂)).resolve_left h12⟩ : A) =
              ⟨g₁.1 * t⁻¹, h1'⟩ * conjA t ⟨g₂.1, h2⟩ := Subtype.ext (by
            change g₁.1 * g₂.1 * t⁻¹ = (g₁.1 * t⁻¹) * (t * g₂.1 * t⁻¹); group)
          rw [hmul, map_mul, hψ_t ⟨g₂.1, h2⟩]; ac_rfl
        · have h1' := (hPZ_decomp g₁).resolve_left h1
          have h2' := (hPZ_decomp g₂).resolve_left h2
          have h12 : (g₁ * g₂).1 ∈ A := by
            have heq : (g₁ * g₂).1 = (g₁.1 * t⁻¹) * (t * (g₂.1 * t⁻¹) * t⁻¹) * t ^ 2 := by
              change g₁.1 * g₂.1 = _; rw [sq]; group
            rw [heq]; exact A.mul_mem (A.mul_mem h1' (Subgroup.Normal.conj_mem inferInstance _ h2' t)) ht2_A
          simp only [h1, h2, h12, ↓reduceDIte]
          have hmul : (⟨(g₁ * g₂).1, h12⟩ : A) =
              ⟨g₁.1 * t⁻¹, h1'⟩ * conjA t ⟨g₂.1 * t⁻¹, h2'⟩ * ⟨t ^ 2, ht2_A⟩ := Subtype.ext (by
            change g₁.1 * g₂.1 = (g₁.1 * t⁻¹) * (t * (g₂.1 * t⁻¹) * t⁻¹) * t ^ 2; rw [sq]; group)
          rw [hmul, map_mul, map_mul, hψ_t ⟨g₂.1 * t⁻¹, h2'⟩, ← hc_sq]; ac_rfl }
  let χ : Z → ℂ := indChar (PZ : Subgroup Z) (LinearChar.toFunC ψtilde)
  have hχ_in : χ ∈ charRing Z := indChar_mem_charRing (PZ : Subgroup Z) (linearChar_mem_charRing ψtilde)
  obtain ⟨k, hα_cyc⟩ := hRZ χ hχ_in
  let α : Z → ℂ := χ - (k : ℂ) • trivChar Z
  have hχ_eq : χ = (k : ℂ) • trivChar Z + α := by simp [α]
  have hαA : resChar A α ∈ cyclicIndSubgroup A := lem_2_1_basics_proved.2.1 A α hα_cyc
  obtain ⟨β, hβ_char, hαU⟩ := (lem_2_5_small_support_proved 2 Nat.prime_two PZ hPZ_nc hloc2).1 A hA_p hA_ab hA_nc (resChar A α) hαA
  have hx3_not_PZ : x3 ∉ (PZ : Subgroup Z) := fun h => by
    obtain ⟨m, hm⟩ := PZ.isPGroup'.exists_orderOf_eq_pow ⟨x3, h⟩
    have h3 : 3 = 2 ^ m := by
      have h1 := orderOf_injective (PZ : Subgroup Z).subtype Subtype.val_injective ⟨x3, h⟩
      change orderOf x3 = orderOf (⟨x3, h⟩ : PZ) at h1
      rw [← hx3_ord, h1, hm]
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (show 3 ∣ 2 ^ m by rw [h3]); omega
  have hx3_pow3 : x3 ^ 3 = 1 := hx3_ord ▸ pow_orderOf_eq_one x3
  have hx3_inv : x3⁻¹ = x3 ^ 2 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hx3_pow3)).symm
  have hχ_on_A : ∀ a : A, χ a.1 = (ψ a : ℂ) + (ψ (conjA x3 a) : ℂ) + (ψ (conjA (x3 ^ 2) a) : ℂ) := fun a => by
    let _ : Fintype Z := Fintype.ofFinite Z
    let _ : Fintype PZ := Fintype.ofFinite PZ
    dsimp only [χ]
    unfold indChar LinearChar.toFunC
    rw [Nat.card_eq_fintype_card]
    have hterm : ∀ g : Z,
        (if h : g⁻¹ * a.1 * g ∈ (PZ : Subgroup Z) then ((ψtilde ⟨g⁻¹ * a.1 * g, h⟩ : ℂˣ) : ℂ) else 0) =
        (ψ (conjA g⁻¹ a) : ℂ) := fun g => by
      have hA : g⁻¹ * a.1 * g ∈ A := by simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 g⁻¹
      have hP : g⁻¹ * a.1 * g ∈ (PZ : Subgroup Z) := hA_le_PZ hA
      rw [dite_eq_left hP]
      congr 1
      change (if hA' : g⁻¹ * a.1 * g ∈ A then ψ ⟨g⁻¹ * a.1 * g, hA'⟩ else _) = ψ (conjA g⁻¹ a)
      rw [dite_eq_left hA]; congr 1; apply Subtype.ext; change g⁻¹ * a.1 * g = g⁻¹ * a.1 * g⁻¹⁻¹; simp
    simp_rw [hterm]
    rw [← Fintype.sum_equiv (Equiv.inv Z) (fun g => ((ψ (conjA g a) : ℂˣ) : ℂ))
      (fun g => ((ψ (conjA g⁻¹ a) : ℂˣ) : ℂ)) (fun g => by simp)]
    let eZ : Fin 3 × PZ ≃ Z :=
      Equiv.ofBijective (fun q => q.2.1 * x3 ^ q.1.val) (bijective_of_injective_of_card_eq
        (fun ⟨r₁, p₁⟩ ⟨r₂, p₂⟩ heq => by
          have hr : r₁ = r₂ := by
            have hmem : x3 ^ r₁.val * (x3 ^ r₂.val)⁻¹ ∈ (PZ : Subgroup Z) := by
              have : x3 ^ r₁.val * (x3 ^ r₂.val)⁻¹ = p₁.1⁻¹ * p₂.1 := by
                calc x3 ^ r₁.val * (x3 ^ r₂.val)⁻¹ = p₁.1⁻¹ * (p₁.1 * x3 ^ r₁.val) * (x3 ^ r₂.val)⁻¹ := by group
                  _ = p₁.1⁻¹ * (p₂.1 * x3 ^ r₂.val) * (x3 ^ r₂.val)⁻¹ := by rw [heq]
                  _ = p₁.1⁻¹ * p₂.1 := by group
              rw [this]; exact PZ.mul_mem (inv_mem p₁.2) p₂.2
            have hf3 : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide
            rcases hf3 r₁ with rfl | rfl | rfl <;> rcases hf3 r₂ with rfl | rfl | rfl
            · rfl
            · exfalso; simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, one_mul] at hmem; exact hx3_not_PZ (inv_mem_iff.mp hmem)
            · exfalso; simp only [Fin.val_zero, pow_zero, one_mul] at hmem
              change (x3 ^ 2)⁻¹ ∈ (PZ : Subgroup Z) at hmem
              exact hx3_not_PZ (by rw [← inv_inv x3, hx3_inv]; exact hmem)
            · exfalso; simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, inv_one, mul_one] at hmem; exact hx3_not_PZ hmem
            · rfl
            · exfalso; have : x3⁻¹ ∈ (PZ : Subgroup Z) := by
                change x3 ^ 1 * (x3 ^ 2)⁻¹ ∈ (PZ : Subgroup Z) at hmem
                have e : x3 ^ 1 * (x3 ^ 2)⁻¹ = x3⁻¹ := by rw [pow_one, sq]; group
                rwa [e] at hmem
              exact hx3_not_PZ (inv_mem_iff.mp this)
            · exfalso; simp only [Fin.val_zero, pow_zero, inv_one, mul_one] at hmem
              change x3 ^ 2 ∈ (PZ : Subgroup Z) at hmem
              exact hx3_not_PZ (inv_mem_iff.mp (hx3_inv ▸ hmem))
            · exfalso; have : x3 ∈ (PZ : Subgroup Z) := by
                change x3 ^ 2 * (x3 ^ 1)⁻¹ ∈ (PZ : Subgroup Z) at hmem
                have e : x3 ^ 2 * (x3 ^ 1)⁻¹ = x3 := by rw [pow_one, sq]; group
                rwa [e] at hmem
              exact hx3_not_PZ this
            · rfl
          subst hr; exact Prod.ext rfl (Subtype.ext (mul_right_cancel heq)))
        (by rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, hPZ_card, hZ_card]))
    rw [← Fintype.sum_equiv eZ (fun q => ((ψ (conjA (eZ q) a) : ℂˣ) : ℂ)) (fun g => ((ψ (conjA g a) : ℂˣ) : ℂ)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hψ_PZ : ∀ (p : PZ) (b : A), ψ (conjA p.1 b) = ψ b := fun p b => by
      rcases hPZ_decomp p with hpA | hptA
      · congr 1; apply Subtype.ext; change p.1 * b.1 * p.1⁻¹ = b.1
        have h2 : p.1 * b.1 = b.1 * p.1 := by simpa using congr_arg Subtype.val (mul_comm (⟨p.1, hpA⟩ : A) b)
        rw [h2]; group
      · have h1 : conjA p.1 b = conjA t b := Subtype.ext (by
          change p.1 * b.1 * p.1⁻¹ = t * b.1 * t⁻¹
          have h2 : (p.1 * t⁻¹) * (t * b.1 * t⁻¹) = (t * b.1 * t⁻¹) * (p.1 * t⁻¹) :=
            congr_arg Subtype.val (mul_comm (⟨p.1 * t⁻¹, hptA⟩ : A) (conjA t b))
          calc p.1 * b.1 * p.1⁻¹ = ((p.1 * t⁻¹) * (t * b.1 * t⁻¹)) * (p.1 * t⁻¹)⁻¹ := by group
            _ = ((t * b.1 * t⁻¹) * (p.1 * t⁻¹)) * (p.1 * t⁻¹)⁻¹ := by rw [h2]
            _ = t * b.1 * t⁻¹ := by group)
        rw [h1, hψ_t b]
    have hinner : ∀ r : Fin 3, ∑ p : PZ, ((ψ (conjA (eZ (r, p)) a) : ℂˣ) : ℂ) =
        (Fintype.card PZ : ℂ) * (ψ (conjA (x3 ^ r.val) a) : ℂ) := fun r => by
      have hterm' : ∀ p : PZ, ψ (conjA (eZ (r, p)) a) = ψ (conjA (x3 ^ r.val) a) := fun p => by
        have hcomp : conjA (p.1 * x3 ^ r.val) a = conjA p.1 (conjA (x3 ^ r.val) a) := Subtype.ext (by
          change (p.1 * x3 ^ r.val) * a.1 * (p.1 * x3 ^ r.val)⁻¹ = p.1 * (x3 ^ r.val * a.1 * (x3 ^ r.val)⁻¹) * p.1⁻¹; group)
        change ψ (conjA (p.1 * x3 ^ r.val) a) = _; rw [hcomp, hψ_PZ p]
      simp_rw [hterm', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    have hcard_ne : (Fintype.card PZ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [← Nat.card_eq_fintype_card, hPZ_card]; decide)
    rw [inv_mul_cancel_left₀ hcard_ne, Fin.sum_univ_three]; simp [conjA]
  let ψU (r : Fin 3) : LinearChar U :=
    { toFun := fun u => ψ (conjA (x3 ^ r.val) u.1), map_one' := by simp, map_mul' := fun a b => by simp [map_mul] }
  have hψU_0_ne1 : ψU 0 ≠ 1 := fun h => by
    have := DFunLike.congr_fun h ⟨u₀, hu₀_mem⟩
    simp only [ψU, MonoidHom.coe_mk, OneHom.coe_mk, Fin.val_zero, pow_zero, conjA, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      one_mul, inv_one, mul_one, MonoidHom.one_apply] at this
    rw [hψ_u0] at this; exact (by norm_num : (-1 : ℂ) ≠ 1) (congr_arg Units.val this)
  have hψU_0_ne_1 : ψU 0 ≠ ψU 1 := fun h => by
    have hker_card2 : Nat.card (ψU 0).ker = 2 := by
      have hvals : ∀ u : U, (ψU 0) u = 1 ∨ (ψU 0) u = -1 := fun u => by
        have hsq1 : ((ψU 0) u) ^ 2 = 1 := by rw [← map_pow, hU_exp2 u, map_one]
        exact (sq_eq_one_iff.mp (congr_arg Units.val hsq1)).imp Units.ext Units.ext
      have hrange2 : Nat.card (ψU 0).range = 2 := by
        let f : (ψU 0).range → Bool := fun z => decide (z.1 = 1)
        have hf_inj : Function.Injective f := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hf => by
          rcases hz₁ with ⟨u₁, hu₁⟩; rcases hz₂ with ⟨u₂, hu₂⟩
          subst hu₁; subst hu₂
          apply Subtype.ext
          rcases hvals u₁ with h1 | h1 <;> rcases hvals u₂ with h2 | h2
          · exact h1.trans h2.symm
          · exfalso; have hval : decide ((ψU 0) u₁ = 1) = decide ((ψU 0) u₂ = 1) := hf
            rw [h1, h2] at hval
            have hm1 : (-1 : ℂˣ) ≠ 1 := fun h => (by norm_num : (-1 : ℂ) ≠ 1) (congr_arg Units.val h)
            simp [hm1] at hval
          · exfalso; have hval : decide ((ψU 0) u₁ = 1) = decide ((ψU 0) u₂ = 1) := hf
            rw [h1, h2] at hval
            have hm1 : (-1 : ℂˣ) ≠ 1 := fun h => (by norm_num : (-1 : ℂ) ≠ 1) (congr_arg Units.val h)
            simp [hm1] at hval
          · exact h1.trans h2.symm
        have : Finite (ψU 0).range := Finite.of_surjective (ψU 0).rangeRestrict (ψU 0).rangeRestrict_surjective
        have hle2 : Nat.card (ψU 0).range ≤ 2 := (Nat.card_le_card_of_injective f hf_inj).trans (by rw [Nat.card_eq_fintype_card]; decide)
        have hgt1 : 1 < Nat.card (ψU 0).range := Finite.one_lt_card_iff_nontrivial.mpr
          ⟨⟨1, 1, map_one _⟩, ⟨-1, ⟨u₀, hu₀_mem⟩, by simpa [ψU, conjA] using hψ_u0⟩, fun heq => by
            have := congr_arg (fun z : (ψU 0).range => (z.1 : ℂ)) heq; norm_num at this⟩
        omega
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (ψU 0).ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (ψU 0)).toEquiv, hrange2, hA2_card] at h1; omega
    have : Nontrivial (ψU 0).ker := Finite.one_lt_card_iff_nontrivial.mp (by omega : 1 < Nat.card (ψU 0).ker)
    obtain ⟨k0, hk0_ne1⟩ := exists_ne (1 : (ψU 0).ker)
    have hck_U : conjA x3 k0.1.1 ∈ U := by
      have hk2 : k0.1.1 ∈ sqHom.range := hU_eq_range ▸ k0.1.2
      rcases hk2 with ⟨a, ha⟩
      have hmem : conjA x3 k0.1.1 ∈ sqHom.range :=
        ⟨conjA x3 a, by change (conjA x3 a) ^ 2 = _; change a ^ 2 = k0.1.1 at ha; rw [← map_pow, ha]⟩
      exact (SetLike.ext_iff.mp hU_eq_range _).mpr hmem
    have hck_ker : (⟨conjA x3 k0.1.1, hck_U⟩ : U) ∈ (ψU 0).ker := by
      have h1 := DFunLike.congr_fun h k0.1
      change ψ (conjA (x3 ^ 0) k0.1.1) = ψ (conjA (x3 ^ 1) k0.1.1) at h1
      have h2 : ψ (conjA (x3 ^ 0) k0.1.1) = 1 := k0.2
      rw [h2, pow_one] at h1; change ψ (conjA (x3 ^ 0) (conjA x3 k0.1.1)) = 1; simpa [conjA] using h1.symm
    have hck_ne1 : (⟨⟨conjA x3 k0.1.1, hck_U⟩, hck_ker⟩ : (ψU 0).ker) ≠ 1 := fun h1 => hk0_ne1 (Subtype.ext (Subtype.ext (by
      have h2 : x3 * k0.1.1.1 * x3⁻¹ = 1 := congr_arg (fun z : (ψU 0).ker => z.1.1.1) h1
      apply Subtype.ext; calc k0.1.1.1 = x3⁻¹ * (x3 * k0.1.1.1 * x3⁻¹) * x3 := by group
        _ = 1 := by rw [h2]; group)))
    have hck_eq : (⟨⟨conjA x3 k0.1.1, hck_U⟩, hck_ker⟩ : (ψU 0).ker) = k0 := by
      by_contra hne
      let emb : Fin 3 → (ψU 0).ker := ![1, k0, ⟨⟨conjA x3 k0.1.1, hck_U⟩, hck_ker⟩]
      have hemb_inj : Function.Injective emb := by
        intro i j hij
        have hf3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
        rcases hf3 i with rfl | rfl | rfl <;> rcases hf3 j with rfl | rfl | rfl
        · rfl
        · exact absurd hij.symm hk0_ne1
        · exact absurd hij.symm hck_ne1
        · exact absurd hij hk0_ne1
        · rfl
        · exact absurd hij.symm hne
        · exact absurd hij hck_ne1
        · exact absurd hij hne
        · rfl
      have := Nat.card_le_card_of_injective emb hemb_inj
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hker_card2] at this; omega
    exact hk0_ne1 (Subtype.ext (Subtype.ext (hx3_fpf k0.1.1 (congr_arg (fun z : (ψU 0).ker => z.1.1.1) hck_eq))))
  have hψU_0_ne_2 : ψU 0 ≠ ψU 2 := fun h => hψU_0_ne_1 (by
    apply MonoidHom.ext; intro u
    have hcu : conjA x3 u.1 ∈ U := by
      have hu2 : u.1 ∈ sqHom.range := hU_eq_range ▸ u.2
      rcases hu2 with ⟨a, ha⟩
      have hmem : conjA x3 u.1 ∈ sqHom.range :=
        ⟨conjA x3 a, by change (conjA x3 a) ^ 2 = _; change a ^ 2 = u.1 at ha; rw [← map_pow, ha]⟩
      exact (SetLike.ext_iff.mp hU_eq_range _).mpr hmem
    have h1 := DFunLike.congr_fun h ⟨conjA x3 u.1, hcu⟩
    change ψ (conjA (x3 ^ 0) (conjA x3 u.1)) = ψ (conjA (x3 ^ 2) (conjA x3 u.1)) at h1
    rw [pow_zero] at h1
    have h3 : conjA (x3 ^ 2) (conjA x3 u.1) = u.1 := Subtype.ext (by
      change x3 ^ 2 * (x3 * u.1.1 * x3⁻¹) * (x3 ^ 2)⁻¹ = u.1.1
      calc x3 ^ 2 * (x3 * u.1.1 * x3⁻¹) * (x3 ^ 2)⁻¹ = x3 ^ 3 * u.1.1 * (x3 ^ 3)⁻¹ := by rw [pow_succ]; group
        _ = u.1.1 := by rw [hx3_pow3]; group)
    have h4 : conjA 1 (conjA x3 u.1) = conjA x3 u.1 := by simp [conjA]
    have h5 : conjA 1 u.1 = u.1 := by simp [conjA]
    rw [h4, h3] at h1
    change ψ (conjA (x3 ^ 0) u.1) = ψ (conjA (x3 ^ 1) u.1)
    rw [pow_zero, pow_one, h5]; exact h1.symm)
  have hresU_eq : resChar U (resChar A χ) = (k : ℂ) • trivChar U + (2 : ℂ) • β := by
    ext u; have h1 := congr_fun hχ_eq u.1.1; have h2 := congr_fun hαU u
    simp only [resChar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, trivChar, Pi.one_apply, Nat.cast_ofNat] at h1 h2 ⊢
    rw [h1, h2]
  have hresU_sum : resChar U (resChar A χ) =
      LinearChar.toFunC (ψU 0) + LinearChar.toFunC (ψU 1) + LinearChar.toFunC (ψU 2) := by
    ext u; change χ u.1.1 = _; rw [hχ_on_A u.1]; simp [LinearChar.toFunC, ψU, conjA]
  have hlin_orth : ∀ (μ₁ μ₂ : LinearChar U),
      charInner (LinearChar.toFunC μ₁) (LinearChar.toFunC μ₂) = if μ₁ = μ₂ then 1 else 0 := fun μ₁ μ₂ => by
    let _ : Fintype U := Fintype.ofFinite U
    unfold charInner LinearChar.toFunC
    rw [Nat.card_eq_fintype_card]
    have hsum : ∑ u : U, (μ₁ u : ℂ) * (μ₂ u⁻¹ : ℂ) = if μ₁ = μ₂ then (Fintype.card U : ℂ) else 0 := by
      have hinv : ∀ u : U, (μ₂ u⁻¹ : ℂ) = ((μ₂ u)⁻¹ : ℂˣ) := fun u => by rw [map_inv]
      simp_rw [hinv]
      split_ifs with heq
      · subst heq
        have h1 : ∀ u : U, (μ₁ u : ℂ) * ((μ₁ u)⁻¹ : ℂˣ) = 1 := fun u => by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      · obtain ⟨v, hv⟩ : ∃ v : U, μ₁ v * (μ₂ v)⁻¹ ≠ 1 := by
          by_contra hall; push Not at hall; apply heq; apply MonoidHom.ext; intro v; exact eq_of_mul_inv_eq_one (hall v)
        let S := ∑ u : U, (μ₁ u : ℂ) * ((μ₂ u)⁻¹ : ℂˣ)
        have hmul : ((μ₁ v * (μ₂ v)⁻¹ : ℂˣ) : ℂ) * S = S := by
          dsimp only [S]; rw [Finset.mul_sum]
          have hrew : ∀ u : U, ((μ₁ v * (μ₂ v)⁻¹ : ℂˣ) : ℂ) * ((μ₁ u : ℂ) * ((μ₂ u)⁻¹ : ℂˣ)) =
              (μ₁ (v * u) : ℂ) * ((μ₂ (v * u))⁻¹ : ℂˣ) := fun u => by
            rw [map_mul, map_mul, mul_inv]; simp only [Units.val_mul]; ring
          simp_rw [hrew]
          exact Fintype.sum_equiv (Equiv.mulLeft v) _ _ (fun _ => rfl)
        have hvne : ((μ₁ v * (μ₂ v)⁻¹ : ℂˣ) : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hv (Units.ext h))
        exact (mul_eq_zero.mp (show (((μ₁ v * (μ₂ v)⁻¹ : ℂˣ) : ℂ) - 1) * S = 0 by linear_combination hmul)).resolve_left hvne
    rw [hsum]
    have hcard_ne : (Fintype.card U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [← Nat.card_eq_fintype_card, hA2_card]; decide)
    split_ifs <;> simp [hcard_ne]
  have hLHS : charInner (resChar U (resChar A χ)) (LinearChar.toFunC (ψU 0)) = 1 := by
    rw [hresU_sum, charInner_add_left, charInner_add_left, hlin_orth, hlin_orth, hlin_orth]
    simp [hψU_0_ne_1.symm, hψU_0_ne_2.symm]
  have htriv_orth : charInner (trivChar U) (LinearChar.toFunC (ψU 0)) = 0 := by
    have h1 := hlin_orth 1 (ψU 0); simp only [hψU_0_ne1.symm, ↓reduceIte] at h1
    exact h1
  have hβ_int_all : ∀ f ∈ charRing U, ∃ m : ℤ, charInner f (LinearChar.toFunC (ψU 0)) = (m : ℂ) := by
    intro f hf
    rw [charRing_eq_closure_linearChar_of_comm U] at hf
    induction hf using AddSubgroup.closure_induction with
    | mem g hg =>
      rcases hg with ⟨μ, rfl⟩
      rw [hlin_orth μ (ψU 0)]; split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    | zero => exact ⟨0, by simp [charInner]⟩
    | add f₁ f₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨m₁, hm₁⟩; rcases ih₂ with ⟨m₂, hm₂⟩
      exact ⟨m₁ + m₂, by rw [charInner_add_left, hm₁, hm₂]; push_cast; rfl⟩
    | neg f _ ih =>
      rcases ih with ⟨m, hm⟩
      exact ⟨-m, by rw [charInner_neg_left, hm]; push_cast; rfl⟩
  obtain ⟨m, hm⟩ := hβ_int_all β hβ_char
  have hRHS : charInner (resChar U (resChar A χ)) (LinearChar.toFunC (ψU 0)) = ((2 * m : ℤ) : ℂ) := by
    rw [hresU_eq, charInner_add_left, charInner_smul_left, charInner_smul_left, htriv_orth, hm]; push_cast; ring
  have hZ : (1 : ℤ) = 2 * m := Int.cast_injective (α := ℂ) (by
    have h1 := hLHS.symm.trans hRHS
    simpa [Int.cast_mul, Int.cast_ofNat] using h1)
  omega

/-- Any group `X` of order `48` with a normal subgroup `N ≃* Q_8` such that `X/N` is nonabelian
of order `6` and `C_X(N) ≤ N` is isomorphic to either `GL_2(3)` or `TwoMinusPGL2 3`. -/
lemma q8_by_s3_iso_gl2_or_2m {X : Type*} [Group X] [Finite X]
    (hX_card : Nat.card X = 48)
    (N : Subgroup X) [N.Normal] (eN : N ≃* QuaternionGroup 2)
    (hH_na : ¬ IsMulCommutative (X ⧸ N))
    (hfaith : ∀ g : X, (∀ u : N, g * u.1 * g⁻¹ = u.1) → g ∈ N) :
    Nonempty (X ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) ∨
    Nonempty (X ≃* TwoMinusPGL2 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hN_card : Nat.card N = 8 := by rw [Nat.card_congr eN.toEquiv, Nat.card_eq_fintype_card]; decide
  have hH_card : Nat.card (X ⧸ N) = 6 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N; rw [hX_card, hN_card] at h1; omega
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' 3 (by rw [hX_card]; decide)
  have hx3 : x ^ 3 = 1 := hx_ord ▸ pow_orderOf_eq_one x
  have hx_notN : x ∉ N := fun h => by
    have h8 : (⟨x, h⟩ : N) ^ 8 = 1 := by
      let _ : Fintype N := Fintype.ofFinite N
      have h1 := pow_card_eq_one (x := (⟨x, h⟩ : N))
      rwa [← Nat.card_eq_fintype_card, hN_card] at h1
    have hdvd : 3 ∣ 8 := hx_ord ▸ orderOf_dvd_of_pow_eq_one (congr_arg Subtype.val h8)
    revert hdvd; decide
  let zN : N := eN.symm (QuaternionGroup.a 2)
  have hz_sq : zN ^ 2 = 1 := eN.injective (by rw [map_pow, map_one, eN.apply_symm_apply]; decide)
  have hz_ne1 : zN ≠ 1 := fun h => by
    have := congr_arg eN h; rw [eN.apply_symm_apply, map_one] at this
    exact (by decide : (QuaternionGroup.a (2 : ZMod 4) : QuaternionGroup 2) ≠ 1) this
  have hN_uniq_inv : ∀ u : N, u ^ 2 = 1 → u = 1 ∨ u = zN := fun u hu => by
    have h1 : (eN u) ^ 2 = 1 := by rw [← map_pow, hu, map_one]
    rcases (by decide : ∀ q : QuaternionGroup 2, q ^ 2 = 1 → q = 1 ∨ q = QuaternionGroup.a 2) (eN u) h1 with h | h
    · exact Or.inl (eN.injective (h.trans (map_one eN).symm))
    · exact Or.inr (eN.injective (h.trans (eN.apply_symm_apply _).symm))
  have hz_cent : ∀ g : X, g * zN.1 * g⁻¹ = zN.1 := fun g => by
    let u : N := ⟨g * zN.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance zN.1 zN.2 g⟩
    have hu2 : u ^ 2 = 1 := Subtype.ext (by
      change (g * zN.1 * g⁻¹) ^ 2 = 1; rw [conj_pow, ← Subgroup.coe_pow, hz_sq, Subgroup.coe_one]; group)
    have hu_ne1 : u ≠ 1 := fun h => hz_ne1 (Subtype.ext (by
      have h1 : g * zN.1 * g⁻¹ = 1 := congr_arg Subtype.val h
      calc zN.1 = g⁻¹ * (g * zN.1 * g⁻¹) * g := by group
        _ = 1 := by rw [h1]; group))
    exact congr_arg Subtype.val ((hN_uniq_inv u hu2).resolve_left hu_ne1)
  have hN_ord4_sq : ∀ u : N, u ≠ 1 → u ≠ zN → u ^ 2 = zN := fun u h1 hz => by
    have hq : eN u ≠ 1 ∧ eN u ≠ QuaternionGroup.a 2 :=
      ⟨fun h => h1 (eN.injective (h.trans (map_one eN).symm)), fun h => hz (eN.injective (h.trans (eN.apply_symm_apply _).symm))⟩
    exact eN.injective (by
      rw [map_pow, eN.apply_symm_apply]
      exact (by decide : ∀ q : QuaternionGroup 2, q ≠ 1 → q ≠ QuaternionGroup.a 2 → q ^ 2 = QuaternionGroup.a 2) (eN u) hq.1 hq.2)
  have hN_noncomm_ord4 : ∀ u v : N, u ^ 2 = zN → v ^ 2 = zN → v ≠ u → v ≠ u⁻¹ → v * u = zN * (u * v) := fun u v hu hv h1 h2 => by
    apply eN.injective; rw [map_mul, map_mul, map_mul, eN.apply_symm_apply]
    have hu' : (eN u) ^ 2 = QuaternionGroup.a 2 := by rw [← map_pow, hu, eN.apply_symm_apply]
    have hv' : (eN v) ^ 2 = QuaternionGroup.a 2 := by rw [← map_pow, hv, eN.apply_symm_apply]
    have h1' : eN v ≠ eN u := fun h => h1 (eN.injective h)
    have h2' : eN v ≠ (eN u)⁻¹ := fun h => h2 (eN.injective (h.trans (map_inv eN u).symm))
    exact (by decide : ∀ a b : QuaternionGroup 2, a ^ 2 = QuaternionGroup.a 2 → b ^ 2 = QuaternionGroup.a 2 →
      b ≠ a → b ≠ a⁻¹ → b * a = QuaternionGroup.a 2 * (a * b)) (eN u) (eN v) hu' hv' h1' h2'
  -- Pick u₀ ∈ N of order 4 moved by x!
  have hex_u0 : ∃ u₀ : N, u₀ ^ 2 = zN ∧ x * u₀.1 * x⁻¹ ≠ u₀.1 := by
    by_contra hall; push Not at hall
    apply hx_notN; apply hfaith x; intro u
    by_cases h1 : u = 1
    · rw [h1]; simp
    · by_cases hz : u = zN
      · rw [hz]; exact hz_cent x
      · exact hall u (hN_ord4_sq u h1 hz)
  obtain ⟨u₀, hu₀_sq, hu₀_moved⟩ := hex_u0
  let u₁ : N := ⟨x * u₀.1 * x⁻¹, Subgroup.Normal.conj_mem inferInstance u₀.1 u₀.2 x⟩
  have hu₁_sq : u₁ ^ 2 = zN := Subtype.ext (by
    change (x * u₀.1 * x⁻¹) ^ 2 = zN.1; rw [conj_pow, ← Subgroup.coe_pow, hu₀_sq]; exact hz_cent x)
  have hu₁_ne : u₁ ≠ u₀ := fun h => hu₀_moved (congr_arg Subtype.val h)
  have hu₁_ne_inv : u₁ ≠ u₀⁻¹ := fun h => by
    have h1 : x * u₀.1 * x⁻¹ = u₀.1⁻¹ := congr_arg Subtype.val h
    have h3 : x ^ 3 * u₀.1 * (x ^ 3)⁻¹ = u₀.1⁻¹ := by
      have h2 : x * (x * u₀.1 * x⁻¹) * x⁻¹ = u₀.1 := by
        rw [h1]; calc x * u₀.1⁻¹ * x⁻¹ = (x * u₀.1 * x⁻¹)⁻¹ := by group
          _ = u₀.1 := by rw [h1, inv_inv]
      calc x ^ 3 * u₀.1 * (x ^ 3)⁻¹ = x * (x * (x * u₀.1 * x⁻¹) * x⁻¹) * x⁻¹ := by rw [pow_three]; group
        _ = x * u₀.1 * x⁻¹ := by rw [h2]
        _ = u₀.1⁻¹ := h1
    rw [hx3] at h3; simp only [one_mul, inv_one, mul_one] at h3
    have hsq1 : u₀ ^ 2 = 1 := Subtype.ext (by rw [sq]; calc u₀.1 * u₀.1 = u₀.1 * u₀.1⁻¹ := by rw [← h3]
      _ = 1 := mul_inv_cancel _)
    exact hz_ne1 (hu₀_sq.symm.trans hsq1)
  let u₂ : N := u₀ * u₁
  have hconj_u1_eq : (⟨x * u₁.1 * x⁻¹, Subgroup.Normal.conj_mem inferInstance u₁.1 u₁.2 x⟩ : N) = u₂ ∨
      (⟨x * u₁.1 * x⁻¹, Subgroup.Normal.conj_mem inferInstance u₁.1 u₁.2 x⟩ : N) = u₂⁻¹ := by
    let w : N := ⟨x * u₁.1 * x⁻¹, Subgroup.Normal.conj_mem inferInstance u₁.1 u₁.2 x⟩
    have hw_sq : w ^ 2 = zN := Subtype.ext (by
      change (x * u₁.1 * x⁻¹) ^ 2 = zN.1; rw [conj_pow, ← Subgroup.coe_pow, hu₁_sq]; exact hz_cent x)
    have hw_ne_u1 : w ≠ u₁ := fun h => hu₁_ne (Subtype.ext (by
      have h1 : x * u₁.1 * x⁻¹ = u₁.1 := congr_arg Subtype.val h
      calc u₁.1 = x⁻¹ * (x * u₁.1 * x⁻¹) * x := by group
        _ = x⁻¹ * u₁.1 * x := by rw [h1]
        _ = u₀.1 := by change x⁻¹ * (x * u₀.1 * x⁻¹) * x = u₀.1; group))
    have hw_ne_u1i : w ≠ u₁⁻¹ := fun h => hu₁_ne_inv (Subtype.ext (by
      have h1 : x * u₁.1 * x⁻¹ = u₁.1⁻¹ := congr_arg Subtype.val h
      calc u₁.1 = (x⁻¹ * (x * u₁.1 * x⁻¹) * x) := by group
        _ = (x⁻¹ * u₁.1 * x)⁻¹ := by rw [h1]; group
        _ = u₀.1⁻¹ := by change (x⁻¹ * (x * u₀.1 * x⁻¹) * x)⁻¹ = u₀.1⁻¹; group))
    have hw_ne_u0 : w ≠ u₀ := fun h => hu₁_ne (Subtype.ext (by
      have h1 : x * u₁.1 * x⁻¹ = u₀.1 := congr_arg Subtype.val h
      calc u₁.1 = x * u₀.1 * x⁻¹ := rfl
        _ = x * (x * u₁.1 * x⁻¹) * x⁻¹ := by rw [h1]
        _ = x ^ 3 * u₀.1 * (x ^ 3)⁻¹ := by change x * (x * (x * u₀.1 * x⁻¹) * x⁻¹) * x⁻¹ = _; rw [pow_three]; group
        _ = u₀.1 := by rw [hx3]; group))
    have hw_ne_u0i : w ≠ u₀⁻¹ := fun h => hu₁_ne_inv (Subtype.ext (by
      have h1 : x * u₁.1 * x⁻¹ = u₀.1⁻¹ := congr_arg Subtype.val h
      calc u₁.1 = x * u₀.1 * x⁻¹ := rfl
        _ = (x * u₀.1⁻¹ * x⁻¹)⁻¹ := by group
        _ = (x * (x * u₁.1 * x⁻¹) * x⁻¹)⁻¹ := by rw [h1]
        _ = (x ^ 3 * u₀.1 * (x ^ 3)⁻¹)⁻¹ := by change (x * (x * (x * u₀.1 * x⁻¹) * x⁻¹) * x⁻¹)⁻¹ = _; rw [pow_three]; group
        _ = u₀.1⁻¹ := by rw [hx3]; group))
    have hq_dich : ∀ a b c : QuaternionGroup 2,
        a ^ 2 = QuaternionGroup.a 2 → b ^ 2 = QuaternionGroup.a 2 → c ^ 2 = QuaternionGroup.a 2 →
        b ≠ a → b ≠ a⁻¹ → c ≠ a → c ≠ a⁻¹ → c ≠ b → c ≠ b⁻¹ → c = a * b ∨ c = (a * b)⁻¹ := by decide
    have hres := hq_dich (eN u₀) (eN u₁) (eN w)
      (by rw [← map_pow, hu₀_sq, eN.apply_symm_apply])
      (by rw [← map_pow, hu₁_sq, eN.apply_symm_apply])
      (by rw [← map_pow, hw_sq, eN.apply_symm_apply])
      (fun h => hu₁_ne (eN.injective h)) (fun h => hu₁_ne_inv (eN.injective (h.trans (map_inv eN _).symm)))
      (fun h => hw_ne_u0 (eN.injective h)) (fun h => hw_ne_u0i (eN.injective (h.trans (map_inv eN _).symm)))
      (fun h => hw_ne_u1 (eN.injective h)) (fun h => hw_ne_u1i (eN.injective (h.trans (map_inv eN _).symm)))
    rcases hres with h | h
    · left; exact eN.injective (h.trans (map_mul eN u₀ u₁).symm)
    · right; exact eN.injective (h.trans (by rw [← map_mul, ← map_inv]))
  -- Extract canonical (i, j, k) in N satisfying x*i*x⁻¹ = j and x*j*x⁻¹ = k!
  have hex_ijk : ∃ i j k : N, i ^ 2 = zN ∧ j ^ 2 = zN ∧ i * j = k ∧ j * i = zN * k ∧
      x * i.1 * x⁻¹ = j.1 ∧ x * j.1 * x⁻¹ = k.1 := by
    rcases hconj_u1_eq with h | h
    · exact ⟨u₀, u₁, u₂, hu₀_sq, hu₁_sq, rfl, hN_noncomm_ord4 u₀ u₁ hu₀_sq hu₁_sq hu₁_ne hu₁_ne_inv, rfl, congr_arg Subtype.val h⟩
    · refine ⟨u₀⁻¹, u₁⁻¹, u₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [inv_pow, hu₀_sq]; exact (eq_inv_of_mul_eq_one_left (by simpa [sq] using hz_sq)).symm
      · rw [inv_pow, hu₁_sq]; exact (eq_inv_of_mul_eq_one_left (by simpa [sq] using hz_sq)).symm
      · have hu0i : u₀⁻¹ = zN * u₀ := (eq_inv_of_mul_eq_one_left (by
          calc (zN * u₀) * u₀ = zN * u₀ ^ 2 := by rw [sq]; group
            _ = zN ^ 2 := by rw [hu₀_sq, sq]
            _ = 1 := hz_sq)).symm
        have hu1i : u₁⁻¹ = zN * u₁ := (eq_inv_of_mul_eq_one_left (by
          calc (zN * u₁) * u₁ = zN * u₁ ^ 2 := by rw [sq]; group
            _ = zN ^ 2 := by rw [hu₁_sq, sq]
            _ = 1 := hz_sq)).symm
        have hz_comm : ∀ v : N, v * zN = zN * v := fun v => Subtype.ext (by
          change v.1 * zN.1 = zN.1 * v.1
          calc v.1 * zN.1 = (v.1 * zN.1 * v.1⁻¹) * v.1 := by group
            _ = zN.1 * v.1 := by rw [hz_cent v.1])
        rw [hu0i, hu1i]; calc zN * u₀ * (zN * u₁) = zN * (u₀ * zN) * u₁ := by group
          _ = zN ^ 2 * (u₀ * u₁) := by rw [hz_comm u₀, sq]; group
          _ = u₂ := by rw [hz_sq, one_mul]
      · have hji := hN_noncomm_ord4 u₀ u₁ hu₀_sq hu₁_sq hu₁_ne hu₁_ne_inv
        have hu0i : u₀⁻¹ = zN * u₀ := (eq_inv_of_mul_eq_one_left (by rw [mul_assoc, ← sq, hu₀_sq, ← sq, hz_sq])).symm
        have hu1i : u₁⁻¹ = zN * u₁ := (eq_inv_of_mul_eq_one_left (by rw [mul_assoc, ← sq, hu₁_sq, ← sq, hz_sq])).symm
        have hz_comm : ∀ v : N, v * zN = zN * v := fun v => Subtype.ext (by
          change v.1 * zN.1 = zN.1 * v.1
          calc v.1 * zN.1 = (v.1 * zN.1 * v.1⁻¹) * v.1 := by group
            _ = zN.1 * v.1 := by rw [hz_cent v.1])
        rw [hu0i, hu1i]; calc zN * u₁ * (zN * u₀) = zN * (u₁ * zN) * u₀ := by group
          _ = zN ^ 2 * (u₁ * u₀) := by rw [hz_comm u₁, sq]; group
          _ = zN * u₂ := by rw [hz_sq, one_mul, hji]
      · change x * u₀.1⁻¹ * x⁻¹ = u₁.1⁻¹; calc x * u₀.1⁻¹ * x⁻¹ = (x * u₀.1 * x⁻¹)⁻¹ := by group
          _ = u₁.1⁻¹ := rfl
      · change x * u₁.1⁻¹ * x⁻¹ = u₂.1
        have h1 : x * u₁.1 * x⁻¹ = u₂.1⁻¹ := congr_arg Subtype.val h
        calc x * u₁.1⁻¹ * x⁻¹ = (x * u₁.1 * x⁻¹)⁻¹ := by group
          _ = u₂.1 := by rw [h1, inv_inv]
  obtain ⟨iN, jN, kN, hi_sq, hj_sq, hijk, hji, hxi, hxj⟩ := hex_ijk
  have hxk : x * kN.1 * x⁻¹ = iN.1 := by
    calc x * kN.1 * x⁻¹ = x * (x * jN.1 * x⁻¹) * x⁻¹ := by rw [hxj]
      _ = x ^ 3 * iN.1 * (x ^ 3)⁻¹ := by rw [← hxi, pow_three]; group
      _ = iN.1 := by rw [hx3]; group
  -- Find t₀ ∈ N_X(⟨x⟩) \ (N ⊔ ⟨x⟩) by Sylow conjugacy in the index-2 subgroup M := N ⊔ ⟨x⟩!
  let M : Subgroup X := N ⊔ Subgroup.zpowers x
  have hM_card : Nat.card M = 24 := by
    have hdisj : N ⊓ Subgroup.zpowers x = ⊥ := by
      rw [eq_bot_iff]; intro g ⟨hgN, ⟨m, hm⟩⟩
      change x ^ m = g at hm
      have h3m : (3 : ℤ) ∣ m := by
        have h1 : (QuotientGroup.mk x : X ⧸ N) ^ m = 1 := by
          rw [← QuotientGroup.mk_zpow, hm, QuotientGroup.eq_one_iff]; exact hgN
        have hord_q : orderOf (QuotientGroup.mk x : X ⧸ N) = 3 := by
          have hdvd : orderOf (QuotientGroup.mk x : X ⧸ N) ∣ 3 :=
            orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, hx3]; rfl)
          exact (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left
            (fun h => hx_notN ((QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp h)))
        have h1' : (orderOf (QuotientGroup.mk x : X ⧸ N) : ℤ) ∣ m := orderOf_dvd_iff_zpow_eq_one.mpr h1
        rwa [hord_q] at h1'
      rcases h3m with ⟨r, rfl⟩
      rw [← hm, zpow_mul, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, hx3, one_zpow]
      exact Subgroup.one_mem _
    let f : N × Subgroup.zpowers x → M := fun p => ⟨p.1.1 * p.2.1, Subgroup.mul_mem_sup p.1.2 p.2.2⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => ?_, fun ⟨g, hg⟩ => ?_⟩
      · have h1 : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congr_arg Subtype.val h
        have hmem : a₂.1⁻¹ * a₁.1 ∈ N ⊓ Subgroup.zpowers x :=
          ⟨N.mul_mem (inv_mem a₂.2) a₁.2, by
            have : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by
              calc a₂.1⁻¹ * a₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) * b₁.1⁻¹ := by group
                _ = a₂.1⁻¹ * (a₂.1 * b₂.1) * b₁.1⁻¹ := by rw [h1]
                _ = b₂.1 * b₁.1⁻¹ := by group
            rw [this]; exact (Subgroup.zpowers x).mul_mem b₂.2 (inv_mem b₁.2)⟩
        rw [hdisj, Subgroup.mem_bot] at hmem
        have ha : a₁ = a₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
        subst ha; exact Prod.ext rfl (Subtype.ext (mul_left_cancel h1))
      · change g ∈ ((N ⊔ Subgroup.zpowers x : Subgroup X) : Set X) at hg
        rw [Subgroup.normal_mul N (Subgroup.zpowers x)] at hg
        rcases Set.mem_mul.mp hg with ⟨a, ha, b, hb, rfl⟩
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, hN_card, Nat.card_zpowers, hx_ord]
  have hM_idx2 : M.index = 2 := by
    have h1 := Subgroup.card_mul_index M; rw [hM_card, hX_card] at h1; omega
  have hM_norm : M.Normal := Subgroup.normal_of_index_eq_two hM_idx2
  have hex_s : ∃ s : X, s ∉ M := by
    by_contra hall; push Not at hall
    have htop : M = ⊤ := eq_top_iff.mpr fun g _ => hall g
    have : Nat.card M = 48 := by rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hX_card]
    omega
  obtain ⟨s, hs_notM⟩ := hex_s
  -- Sylow 3-subgroups of M: ⟨x⟩ and s * ⟨x⟩ * s⁻¹ are both Sylow 3-subgroups of M, hence conjugate in M!
  have hx_M : x ∈ M := Subgroup.mem_sup_right (Subgroup.mem_zpowers x)
  have hsx_M : s * x * s⁻¹ ∈ M := hM_norm.conj_mem x hx_M s
  let Px : Subgroup M := (Subgroup.zpowers x).subgroupOf M
  let Psx : Subgroup M := (Subgroup.zpowers (s * x * s⁻¹)).subgroupOf M
  have hPx_card : Nat.card Px = 3 := by
    let e : Px ≃ Subgroup.zpowers x :=
      { toFun := fun y => ⟨y.1.1, y.2⟩, invFun := fun y => ⟨⟨y.1, Subgroup.mem_sup_right y.2⟩, y.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_zpowers, hx_ord]
  have hPsx_card : Nat.card Psx = 3 := by
    let e : Psx ≃ Subgroup.zpowers (s * x * s⁻¹) :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun y => ⟨⟨y.1, by rcases y.2 with ⟨k, hk⟩; change (s * x * s⁻¹) ^ k = y.1 at hk; rw [← hk]; exact M.zpow_mem hsx_M k⟩, y.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hconj_ord : orderOf (s * x * s⁻¹) = orderOf x :=
      orderOf_injective (MulAut.conj s).toMonoidHom (MulAut.conj s).injective x
    rw [Nat.card_congr e, Nat.card_zpowers, hconj_ord, hx_ord]
  have hP3_24 : pPart 3 24 = 3 := by
    unfold pPart; rw [show (24 : ℕ) = 3 * 2 ^ 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_three, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), add_zero, pow_one]
  let Sx : Sylow 3 M := sylowOfCardEqPPart Px (IsPGroup.of_card (n := 1) hPx_card) (by rw [hPx_card, hM_card, hP3_24])
  let Ssx : Sylow 3 M := sylowOfCardEqPPart Psx (IsPGroup.of_card (n := 1) hPsx_card) (by rw [hPsx_card, hM_card, hP3_24])
  obtain ⟨m, hm_conj⟩ := MulAction.exists_smul_eq M Ssx Sx
  let t₀ : X := m.1 * s
  have ht0_notM : t₀ ∉ M := fun h => hs_notM (by
    have : s = m.1⁻¹ * t₀ := by dsimp only [t₀]; group
    rw [this]; exact M.mul_mem (inv_mem m.2) h)
  have ht0_norm_x : t₀ * x * t₀⁻¹ = x ∨ t₀ * x * t₀⁻¹ = x⁻¹ := by
    have hmem : (⟨t₀ * x * t₀⁻¹, hM_norm.conj_mem x hx_M t₀⟩ : M) ∈ (Sx : Subgroup M) := by
      rw [← hm_conj, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
      refine ⟨⟨s * x * s⁻¹, hsx_M⟩, Subgroup.mem_zpowers (s * x * s⁻¹), Subtype.ext ?_⟩
      change m.1 * (s * x * s⁻¹) * m.1⁻¹ = (m.1 * s) * x * (m.1 * s)⁻¹; group
    rcases (hmem : t₀ * x * t₀⁻¹ ∈ Subgroup.zpowers x) with ⟨k, hk⟩
    change x ^ k = t₀ * x * t₀⁻¹ at hk
    have hmod : k ≡ (k.natMod 3 : ℤ) [ZMOD 3] := by
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
      simp [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg k (by decide : (3 : ℤ) ≠ 0))]
    have hk_eq : x ^ k = x ^ (k.natMod 3) := by
      simpa using zpow_eq_zpow_iff_modEq.mpr (show k ≡ (k.natMod 3 : ℤ) [ZMOD orderOf x] by rw [hx_ord]; exact hmod)
    rw [hk_eq] at hk
    have hlt : k.natMod 3 < 3 := by
      have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 3)
      have := Int.emod_nonneg k (by decide : (3 : ℤ) ≠ 0); unfold Int.natMod; omega
    interval_cases r : k.natMod 3
    · exfalso; rw [pow_zero] at hk
      have hx1 : x = 1 := by calc x = t₀⁻¹ * (t₀ * x * t₀⁻¹) * t₀ := by group
        _ = 1 := by rw [← hk]; group
      rw [hx1, orderOf_one] at hx_ord; omega
    · left; rw [pow_one] at hk; exact hk.symm
    · right; rw [← hk]
      exact (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hx3))
  have ht0_inv_x : t₀ * x * t₀⁻¹ = x⁻¹ := ht0_norm_x.resolve_left fun hcomm => hH_na (by
    -- If t₀ commuted with x, then X/N (order 6) would be generated by commuting ⟨mk x⟩ (order 3) and mk t₀!
    have hgen : ∀ q : X ⧸ N, ∃ (a : Fin 3) (b : Fin 2), q = (QuotientGroup.mk x : X ⧸ N) ^ a.val * (QuotientGroup.mk t₀) ^ b.val := by
      intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hM_or : g ∈ M ∨ g * t₀⁻¹ ∈ M := by
        by_cases hg : g ∈ M
        · exact Or.inl hg
        · right
          have hqM : Nat.card (X ⧸ M) = 2 := by rw [← Subgroup.index_eq_card, hM_idx2]
          have hg1 : (QuotientGroup.mk g : X ⧸ M) ≠ 1 := fun h => hg ((QuotientGroup.eq_one_iff g).mp h)
          have ht1 : (QuotientGroup.mk t₀ : X ⧸ M) ≠ 1 := fun h => ht0_notM ((QuotientGroup.eq_one_iff t₀).mp h)
          have heq : (QuotientGroup.mk g : X ⧸ M) = QuotientGroup.mk t₀ := by
            by_contra hne
            let f : Fin 3 → (X ⧸ M) := ![1, QuotientGroup.mk t₀, QuotientGroup.mk g]
            have hf_inj : Function.Injective f := by
              intro i j hij; have hf3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
              rcases hf3 i with rfl | rfl | rfl <;> rcases hf3 j with rfl | rfl | rfl
              · rfl
              · exact absurd hij.symm ht1
              · exact absurd hij.symm hg1
              · exact absurd hij ht1
              · rfl
              · exact absurd hij.symm hne
              · exact absurd hij hg1
              · exact absurd hij hne
              · rfl
            have := Nat.card_le_card_of_injective f hf_inj
            rw [Nat.card_eq_fintype_card, Fintype.card_fin, hqM] at this; omega
          exact (QuotientGroup.eq_one_iff (g * t₀⁻¹)).mp (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, heq, mul_inv_cancel])
      have hM_repr : ∀ u ∈ M, ∃ a : Fin 3, (QuotientGroup.mk u : X ⧸ N) = (QuotientGroup.mk x : X ⧸ N) ^ a.val := fun u hu => by
        change u ∈ ((N ⊔ Subgroup.zpowers x : Subgroup X) : Set X) at hu
        rw [Subgroup.normal_mul N (Subgroup.zpowers x)] at hu
        rcases Set.mem_mul.mp hu with ⟨n, hn, _, ⟨k, rfl⟩, rfl⟩
        have hmod : k ≡ (k.natMod 3 : ℤ) [ZMOD 3] := by
          rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
          simp [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg k (by decide : (3 : ℤ) ≠ 0))]
        have hk_eq : x ^ k = x ^ (k.natMod 3) := by
          simpa using zpow_eq_zpow_iff_modEq.mpr (show k ≡ (k.natMod 3 : ℤ) [ZMOD orderOf x] by rw [hx_ord]; exact hmod)
        have hlt : k.natMod 3 < 3 := by
          have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 3)
          have := Int.emod_nonneg k (by decide : (3 : ℤ) ≠ 0); unfold Int.natMod; omega
        refine ⟨⟨k.natMod 3, hlt⟩, ?_⟩
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).mpr hn, one_mul]
        change (QuotientGroup.mk (x ^ k) : X ⧸ N) = (QuotientGroup.mk x : X ⧸ N) ^ k.natMod 3
        rw [hk_eq, QuotientGroup.mk_pow]
      rcases hM_or with hgM | hgtM
      · obtain ⟨a, ha⟩ := hM_repr g hgM; exact ⟨a, 0, by simp [ha]⟩
      · obtain ⟨a, ha⟩ := hM_repr (g * t₀⁻¹) hgtM
        refine ⟨a, 1, ?_⟩
        have : g = (g * t₀⁻¹) * t₀ := by group
        change (QuotientGroup.mk g : X ⧸ N) = (QuotientGroup.mk x : X ⧸ N) ^ a.val * (QuotientGroup.mk t₀ : X ⧸ N) ^ 1
        rw [pow_one, this, QuotientGroup.mk_mul, ha]
    have hcomm_q : (QuotientGroup.mk t₀ : X ⧸ N) * QuotientGroup.mk x = QuotientGroup.mk x * QuotientGroup.mk t₀ := by
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]; congr 1
      calc t₀ * x = (t₀ * x * t₀⁻¹) * t₀ := by group
        _ = x * t₀ := by rw [hcomm]
    constructor; constructor; intro q₁ q₂
    obtain ⟨a₁, b₁, rfl⟩ := hgen q₁; obtain ⟨a₂, b₂, rfl⟩ := hgen q₂
    have hc : Commute (QuotientGroup.mk x : X ⧸ N) (QuotientGroup.mk t₀) := hcomm_q.symm
    have h1 := (hc.pow_left a₂.val).pow_right b₁.val
    calc (QuotientGroup.mk x : X ⧸ N) ^ a₁.val * QuotientGroup.mk t₀ ^ b₁.val *
            (QuotientGroup.mk x ^ a₂.val * QuotientGroup.mk t₀ ^ b₂.val)
        = QuotientGroup.mk x ^ a₁.val * (QuotientGroup.mk t₀ ^ b₁.val * QuotientGroup.mk x ^ a₂.val) * QuotientGroup.mk t₀ ^ b₂.val := by group
      _ = QuotientGroup.mk x ^ (a₁.val + a₂.val) * QuotientGroup.mk t₀ ^ (b₁.val + b₂.val) := by rw [h1.symm.eq, pow_add, pow_add]; group
      _ = QuotientGroup.mk x ^ a₂.val * (QuotientGroup.mk x ^ a₁.val * QuotientGroup.mk t₀ ^ b₂.val) * QuotientGroup.mk t₀ ^ b₁.val := by
            rw [add_comm a₁.val a₂.val, add_comm b₁.val b₂.val, pow_add, pow_add]; group
      _ = QuotientGroup.mk x ^ a₂.val * QuotientGroup.mk t₀ ^ b₂.val *
            (QuotientGroup.mk x ^ a₁.val * QuotientGroup.mk t₀ ^ b₁.val) := by rw [((hc.pow_left a₁.val).pow_right b₂.val).eq]; group)
  -- Show t₀^2 ∈ N and commutes with x, so t₀^2 = 1 ∨ t₀^2 = zN.1!
  have ht0_sq_N : t₀ ^ 2 ∈ N := by
    have hsqM : t₀ ^ 2 ∈ M := by
      have hqM : Nat.card (X ⧸ M) = 2 := by rw [← Subgroup.index_eq_card, hM_idx2]
      let _ : Fintype (X ⧸ M) := Fintype.ofFinite _
      have h1 := pow_card_eq_one (x := (QuotientGroup.mk t₀ : X ⧸ M))
      rw [← Nat.card_eq_fintype_card, hqM, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1; exact h1
    -- Also (mk t₀ : X/N) inverts (mk x : X/N) of order 3; if t₀^2 ∉ N, then (mk t₀)^2 has order 3, so mk t₀ has order 6 -> X/N cyclic!
    by_contra hnotN
    have hq_t2 : (QuotientGroup.mk t₀ : X ⧸ N) ^ 2 ≠ 1 := fun h => hnotN ((QuotientGroup.eq_one_iff _).mp (by rwa [QuotientGroup.mk_pow]))
    -- Since t₀^2 ∈ M = N ⊔ ⟨x⟩ and t₀^2 ∉ N, (mk t₀)^2 = (mk x)^1 or (mk x)^2, so (mk t₀)^2 has order 3,
    -- hence mk t₀ has order 6, making X/N cyclic (abelian), contradicting hH_na!
    have hq_t6 : (QuotientGroup.mk t₀ : X ⧸ N) ^ 6 = 1 := by
      let _ : Fintype (X ⧸ N) := Fintype.ofFinite _
      have h1 := pow_card_eq_one (x := (QuotientGroup.mk t₀ : X ⧸ N))
      rwa [← Nat.card_eq_fintype_card, hH_card] at h1
    have hq_t3 : (QuotientGroup.mk t₀ : X ⧸ N) ^ 3 ≠ 1 := fun h3 => by
      have ht0_M : t₀ ^ 3 ∈ N := (QuotientGroup.eq_one_iff _).mp (by rwa [QuotientGroup.mk_pow])
      have ht0_inM : t₀ ^ 3 ∈ M := Subgroup.mem_sup_left ht0_M
      have : t₀ = t₀ ^ 3 * (t₀ ^ 2)⁻¹ := by rw [pow_succ]; group
      exact ht0_notM (this ▸ M.mul_mem ht0_inM (inv_mem hsqM))
    have hord6 : orderOf (QuotientGroup.mk t₀ : X ⧸ N) = 6 := by
      have hdvd := orderOf_dvd_of_pow_eq_one hq_t6
      have hne1 : orderOf (QuotientGroup.mk t₀ : X ⧸ N) ≠ 1 := fun h => hq_t2 (by rw [orderOf_eq_one_iff.mp h, one_pow])
      have hne2 : orderOf (QuotientGroup.mk t₀ : X ⧸ N) ≠ 2 := fun h => hq_t2 (by
        have hp := pow_orderOf_eq_one (QuotientGroup.mk t₀ : X ⧸ N); rw [h] at hp; exact hp)
      have hne3 : orderOf (QuotientGroup.mk t₀ : X ⧸ N) ≠ 3 := fun h => hq_t3 (by
        have hp := pow_orderOf_eq_one (QuotientGroup.mk t₀ : X ⧸ N); rw [h] at hp; exact hp)
      exact eq_six_of_dvd_six_35 hdvd hne1 hne2 hne3
    have : IsCyclic (X ⧸ N) := isCyclic_of_orderOf_eq_card (QuotientGroup.mk t₀) (hord6.trans hH_card.symm)
    exact hH_na inferInstance
  have hi_sq_val : iN.1 ^ 2 = zN.1 := congr_arg Subtype.val hi_sq
  have hj_sq_val : jN.1 ^ 2 = zN.1 := congr_arg Subtype.val hj_sq
  have ht0_sq_cases : t₀ ^ 2 = 1 ∨ t₀ ^ 2 = iN.1 ^ 2 := by
    have hcomm : x * t₀ ^ 2 * x⁻¹ = t₀ ^ 2 := by
      have h1 : t₀ ^ 2 * x * (t₀ ^ 2)⁻¹ = x := by
        calc t₀ ^ 2 * x * (t₀ ^ 2)⁻¹ = t₀ * (t₀ * x * t₀⁻¹) * t₀⁻¹ := by rw [sq]; group
          _ = t₀ * x⁻¹ * t₀⁻¹ := by rw [ht0_inv_x]
          _ = (t₀ * x * t₀⁻¹)⁻¹ := by group
          _ = x := by rw [ht0_inv_x, inv_inv]
      calc x * t₀ ^ 2 * x⁻¹ = (t₀ ^ 2 * x * (t₀ ^ 2)⁻¹) * t₀ ^ 2 * x⁻¹ := by rw [h1]
        _ = t₀ ^ 2 := by group
    -- Any element of N commuting with x must be 1 or zN (since x moves all 6 elements of order 4: i↦j↦k↦i, i⁻¹↦j⁻¹↦k⁻¹↦i⁻¹)!
    have hfixN : ∀ u : N, x * u.1 * x⁻¹ = u.1 → u = 1 ∨ u = zN := fun u hu => by
      by_contra hne; push Not at hne
      have hu_sq : u ^ 2 = zN := hN_ord4_sq u hne.1 hne.2
      -- Every element of order 4 in N is one of iN, iN⁻¹, jN, jN⁻¹, kN, kN⁻¹!
      have h6 : ∀ v : N, v ^ 2 = zN → v = iN ∨ v = iN⁻¹ ∨ v = jN ∨ v = jN⁻¹ ∨ v = kN ∨ v = kN⁻¹ := fun v hv => by
        have hq : ∀ a b c : QuaternionGroup 2,
            a ^ 2 = QuaternionGroup.a 2 → b ^ 2 = QuaternionGroup.a 2 → c ^ 2 = QuaternionGroup.a 2 →
            b ≠ a → b ≠ a⁻¹ → c = a * b ∨ c = (a * b)⁻¹ ∨ c = a ∨ c = a⁻¹ ∨ c = b ∨ c = b⁻¹ := by decide
        have hres := hq (eN iN) (eN jN) (eN v)
          (by rw [← map_pow, hi_sq, eN.apply_symm_apply])
          (by rw [← map_pow, hj_sq, eN.apply_symm_apply])
          (by rw [← map_pow, hv, eN.apply_symm_apply])
          (fun h => by
            have h1 : jN = iN := eN.injective h
            have : jN * iN = zN * kN := hji
            rw [h1, ← sq, hi_sq, ← hijk, h1, ← sq, hi_sq] at this
            exact hz_ne1 (mul_left_cancel (a := zN) (by rw [mul_one]; exact this.symm)))
          (fun h => by
            have h1 : jN = iN⁻¹ := eN.injective (h.trans (map_inv eN _).symm)
            have : kN = iN * jN := hijk.symm
            rw [h1, mul_inv_cancel] at this
            have hk_ne1 : kN ≠ 1 := fun h0 => by
              have h2 : x * jN.1 * x⁻¹ = 1 := hxj.trans (congr_arg Subtype.val h0)
              have hj1 : jN = 1 := Subtype.ext (by calc jN.1 = x⁻¹ * (x * jN.1 * x⁻¹) * x := by group
                _ = 1 := by rw [h2]; group)
              exact hz_ne1 (hj_sq.symm.trans (by rw [hj1, one_pow]))
            exact hk_ne1 this)
        rcases hres with h | h | h | h | h | h
        · right; right; right; right; left; exact eN.injective (h.trans (by rw [← map_mul, hijk]))
        · right; right; right; right; right; exact eN.injective (h.trans (by rw [← map_mul, hijk, ← map_inv]))
        · left; exact eN.injective h
        · right; left; exact eN.injective (h.trans (map_inv eN _).symm)
        · right; right; left; exact eN.injective h
        · right; right; right; left; exact eN.injective (h.trans (map_inv eN _).symm)
      have hne_ij : iN ≠ jN := fun h => by
        have := hji; rw [← h, ← sq, hi_sq, ← hijk, ← h, ← sq, hi_sq] at this
        exact hz_ne1 (mul_left_cancel (a := zN) (by rw [mul_one]; exact this.symm))
      have hne_jk : jN ≠ kN := fun h => hne_ij (Subtype.ext (by
        have h1 : x * iN.1 * x⁻¹ = x * jN.1 * x⁻¹ := hxi.trans ((congr_arg Subtype.val h).trans hxj.symm)
        exact mul_left_cancel (mul_right_cancel h1)))
      have hne_ki : kN ≠ iN := fun h => hne_jk (Subtype.ext (by
        have h1 : x * jN.1 * x⁻¹ = x * kN.1 * x⁻¹ := hxj.trans ((congr_arg Subtype.val h).trans hxk.symm)
        exact mul_left_cancel (mul_right_cancel h1)))
      rcases h6 u hu_sq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hne_ij (Subtype.ext (hu.symm.trans hxi))
      · exact hne_ij (Subtype.ext (by
          have : (x * iN.1 * x⁻¹)⁻¹ = iN.1⁻¹ := by calc (x * iN.1 * x⁻¹)⁻¹ = x * iN.1⁻¹ * x⁻¹ := by group
            _ = iN.1⁻¹ := hu
          rw [hxi] at this; exact (inv_inj.mp this).symm))
      · exact hne_jk (Subtype.ext (hu.symm.trans hxj))
      · exact hne_jk (Subtype.ext (by
          have : (x * jN.1 * x⁻¹)⁻¹ = jN.1⁻¹ := by calc (x * jN.1 * x⁻¹)⁻¹ = x * jN.1⁻¹ * x⁻¹ := by group
            _ = jN.1⁻¹ := hu
          rw [hxj] at this; exact (inv_inj.mp this).symm))
      · exact hne_ki (Subtype.ext (hu.symm.trans hxk))
      · exact hne_ki (Subtype.ext (by
          have : (x * kN.1 * x⁻¹)⁻¹ = kN.1⁻¹ := by calc (x * kN.1 * x⁻¹)⁻¹ = x * kN.1⁻¹ * x⁻¹ := by group
            _ = kN.1⁻¹ := hu
          rw [hxk] at this; exact (inv_inj.mp this).symm))
    rcases hfixN ⟨t₀ ^ 2, ht0_sq_N⟩ hcomm with h1 | hz
    · left; exact congr_arg Subtype.val h1
    · right; rw [hi_sq_val]; exact congr_arg Subtype.val hz
  -- Conjugate t₀ by 1, x, or x^2 so that t stabilizes ⟨iN⟩!
  have ht0_acts_order2 : ∀ u : N, t₀ * (t₀ * u.1 * t₀⁻¹) * t₀⁻¹ = u.1 := fun u => by
    have hcomm : t₀ ^ 2 * u.1 = u.1 * t₀ ^ 2 := by
      rcases ht0_sq_cases with h1 | h2
      · rw [h1, one_mul, mul_one]
      · rw [h2, hi_sq_val]
        calc zN.1 * u.1 = (u.1 * zN.1 * u.1⁻¹) * u.1 := by rw [hz_cent u.1]
          _ = u.1 * zN.1 := by group
    calc t₀ * (t₀ * u.1 * t₀⁻¹) * t₀⁻¹ = (t₀ ^ 2 * u.1) * (t₀ ^ 2)⁻¹ := by rw [sq]; group
      _ = (u.1 * t₀ ^ 2) * (t₀ ^ 2)⁻¹ := by rw [hcomm]
      _ = u.1 := by group
  -- Check where t₀ sends iN: it's one of ±iN, ±jN, ±kN!
  -- If t₀(iN) = ±iN: take t := t₀.
  -- If t₀(iN) = ±jN: take t := x⁻¹ * t₀ * x (Wait: (x * t₀ * x⁻¹) * i = x * t₀(k) * x⁻¹... check:
  --   if t₀(iN) = ±jN, then t₀(jN) = ±iN, so t₀(kN) = ±kN! Then t := x * t₀ * x⁻¹ sends iN to x * t₀(kN) * x⁻¹ = x * (±kN) * x⁻¹ = ±iN!!).
  -- If t₀(iN) = ±kN: then t₀(kN) = ±iN, so t₀(jN) = ±jN! Then t := x⁻¹ * t₀ * x sends iN to x⁻¹ * t₀(jN) * x = x⁻¹ * (±jN) * x = ±iN!!
  have h6N : ∀ v : N, v ^ 2 = zN → v = iN ∨ v = iN⁻¹ ∨ v = jN ∨ v = jN⁻¹ ∨ v = kN ∨ v = kN⁻¹ := fun v hv => by
    have hq : ∀ a b c : QuaternionGroup 2,
        a ^ 2 = QuaternionGroup.a 2 → b ^ 2 = QuaternionGroup.a 2 → c ^ 2 = QuaternionGroup.a 2 →
        b ≠ a → b ≠ a⁻¹ → c = a * b ∨ c = (a * b)⁻¹ ∨ c = a ∨ c = a⁻¹ ∨ c = b ∨ c = b⁻¹ := by decide
    have hne_ij : eN jN ≠ eN iN := fun h => by
      have h1 : jN = iN := eN.injective h
      have := hji; rw [h1, ← sq, hi_sq, ← hijk, h1, ← sq, hi_sq] at this
      exact hz_ne1 (mul_left_cancel (a := zN) (by rw [mul_one]; exact this.symm))
    have hne_iji : eN jN ≠ (eN iN)⁻¹ := fun h => by
      have h1 : jN = iN⁻¹ := eN.injective (h.trans (map_inv eN _).symm)
      have hk1 : kN = 1 := by rw [← hijk, h1, mul_inv_cancel]
      have hj1 : jN = 1 := Subtype.ext (by
        have h2 : x * jN.1 * x⁻¹ = 1 := hxj.trans (congr_arg Subtype.val hk1)
        calc jN.1 = x⁻¹ * (x * jN.1 * x⁻¹) * x := by group
          _ = 1 := by rw [h2]; group)
      exact hz_ne1 (hj_sq.symm.trans (by rw [hj1, one_pow]))
    rcases hq (eN iN) (eN jN) (eN v)
      (by rw [← map_pow, hi_sq, eN.apply_symm_apply])
      (by rw [← map_pow, hj_sq, eN.apply_symm_apply])
      (by rw [← map_pow, hv, eN.apply_symm_apply]) hne_ij hne_iji with h | h | h | h | h | h
    · right; right; right; right; left; exact eN.injective (h.trans (by rw [← map_mul, hijk]))
    · right; right; right; right; right; exact eN.injective (h.trans (by rw [← map_mul, hijk, ← map_inv]))
    · left; exact eN.injective h
    · right; left; exact eN.injective (h.trans (map_inv eN _).symm)
    · right; right; left; exact eN.injective h
    · right; right; right; left; exact eN.injective (h.trans (map_inv eN _).symm)
  have hex_t : ∃ t : X, t * x * t⁻¹ = x⁻¹ ∧ (t * iN.1 * t⁻¹ = iN.1 ∨ t * iN.1 * t⁻¹ = iN.1⁻¹) ∧
      (t ^ 2 = 1 ∨ t ^ 2 = iN.1 ^ 2) := by
    let ti : N := ⟨t₀ * iN.1 * t₀⁻¹, Subgroup.Normal.conj_mem inferInstance iN.1 iN.2 t₀⟩
    have hti_sq : ti ^ 2 = zN := Subtype.ext (by
      change (t₀ * iN.1 * t₀⁻¹) ^ 2 = zN.1; rw [conj_pow, hi_sq_val]; exact hz_cent t₀)
    have hconj_t0 : ∀ r : ℕ, (x ^ r * t₀ * (x ^ r)⁻¹) * x * (x ^ r * t₀ * (x ^ r)⁻¹)⁻¹ = x⁻¹ ∧
        ((x ^ r * t₀ * (x ^ r)⁻¹) ^ 2 = 1 ∨ (x ^ r * t₀ * (x ^ r)⁻¹) ^ 2 = iN.1 ^ 2) := fun r => by
      refine ⟨?_, ?_⟩
      · calc (x ^ r * t₀ * (x ^ r)⁻¹) * x * (x ^ r * t₀ * (x ^ r)⁻¹)⁻¹
            = x ^ r * (t₀ * ((x ^ r)⁻¹ * x * x ^ r) * t₀⁻¹) * (x ^ r)⁻¹ := by group
          _ = x ^ r * (t₀ * x * t₀⁻¹) * (x ^ r)⁻¹ := by
              have : (x ^ r)⁻¹ * x * x ^ r = x := by
                rw [mul_assoc, (Commute.pow_right rfl r).eq, ← mul_assoc, inv_mul_cancel, one_mul]
              rw [this]
          _ = x ^ r * x⁻¹ * (x ^ r)⁻¹ := by rw [ht0_inv_x]
          _ = x⁻¹ := by
              have : x ^ r * x⁻¹ = x⁻¹ * x ^ r := (Commute.pow_left rfl r).inv_right.eq
              rw [this]; group
      · rw [conj_pow]
        rcases ht0_sq_cases with h1 | h2
        · left; rw [h1]; group
        · right; rw [h2, hi_sq_val, hz_cent]
    have hx_inv_i : x⁻¹ * iN.1 * x = kN.1 := by
      calc x⁻¹ * iN.1 * x = x⁻¹ * (x * kN.1 * x⁻¹) * x := by rw [hxk]
        _ = kN.1 := by group
    have hx_inv_j : x⁻¹ * jN.1 * x = iN.1 := by
      calc x⁻¹ * jN.1 * x = x⁻¹ * (x * iN.1 * x⁻¹) * x := by rw [hxi]
        _ = iN.1 := by group
    have hx_inv_k : x⁻¹ * kN.1 * x = jN.1 := by
      calc x⁻¹ * kN.1 * x = x⁻¹ * (x * jN.1 * x⁻¹) * x := by rw [hxj]
        _ = jN.1 := by group
    have hti_to_tk : ∀ a : X, t₀ * iN.1 * t₀⁻¹ = a → t₀ * kN.1 * t₀⁻¹ = x * a * x⁻¹ := fun a ha => by
      calc t₀ * kN.1 * t₀⁻¹ = t₀ * (x⁻¹ * iN.1 * x) * t₀⁻¹ := by rw [hx_inv_i]
        _ = (t₀ * x⁻¹ * t₀⁻¹) * (t₀ * iN.1 * t₀⁻¹) * (t₀ * x⁻¹ * t₀⁻¹)⁻¹ := by group
        _ = x * a * x⁻¹ := by
            have htxi : t₀ * x⁻¹ * t₀⁻¹ = x := by
              calc t₀ * x⁻¹ * t₀⁻¹ = (t₀ * x * t₀⁻¹)⁻¹ := by group
                _ = x := by rw [ht0_inv_x, inv_inv]
            rw [htxi, ha]
    have hti_to_tj : ∀ a : X, t₀ * iN.1 * t₀⁻¹ = a → t₀ * jN.1 * t₀⁻¹ = x⁻¹ * a * x := fun a ha => by
      calc t₀ * jN.1 * t₀⁻¹ = t₀ * (x * iN.1 * x⁻¹) * t₀⁻¹ := by rw [hxi]
        _ = (t₀ * x * t₀⁻¹) * (t₀ * iN.1 * t₀⁻¹) * (t₀ * x * t₀⁻¹)⁻¹ := by group
        _ = x⁻¹ * a * x := by rw [ht0_inv_x, ha]; group
    rcases h6N ti hti_sq with h | h | h | h | h | h
    · exact ⟨t₀, ht0_inv_x, Or.inl (congr_arg Subtype.val h), ht0_sq_cases⟩
    · exact ⟨t₀, ht0_inv_x, Or.inr (congr_arg Subtype.val h), ht0_sq_cases⟩
    · -- t₀(i) = j => t₀(k) = x j x⁻¹ = k => (x t₀ x⁻¹)(i) = x t₀(k) x⁻¹ = x k x⁻¹ = i!
      have h1 := hconj_t0 1; rw [pow_one] at h1
      refine ⟨x * t₀ * x⁻¹, h1.1, Or.inl ?_, h1.2⟩
      calc (x * t₀ * x⁻¹) * iN.1 * (x * t₀ * x⁻¹)⁻¹ = x * (t₀ * (x⁻¹ * iN.1 * x) * t₀⁻¹) * x⁻¹ := by group
        _ = x * (t₀ * kN.1 * t₀⁻¹) * x⁻¹ := by rw [hx_inv_i]
        _ = x * (x * jN.1 * x⁻¹) * x⁻¹ := by rw [hti_to_tk jN.1 (congr_arg Subtype.val h)]
        _ = iN.1 := by rw [hxj, hxk]
    · -- t₀(i) = j⁻¹ => t₀(k) = k⁻¹ => (x t₀ x⁻¹)(i) = i⁻¹!
      have h1 := hconj_t0 1; rw [pow_one] at h1
      refine ⟨x * t₀ * x⁻¹, h1.1, Or.inr ?_, h1.2⟩
      calc (x * t₀ * x⁻¹) * iN.1 * (x * t₀ * x⁻¹)⁻¹ = x * (t₀ * (x⁻¹ * iN.1 * x) * t₀⁻¹) * x⁻¹ := by group
        _ = x * (t₀ * kN.1 * t₀⁻¹) * x⁻¹ := by rw [hx_inv_i]
        _ = x * (x * jN.1⁻¹ * x⁻¹) * x⁻¹ := by rw [hti_to_tk jN.1⁻¹ (congr_arg Subtype.val h)]
        _ = (x * (x * jN.1 * x⁻¹) * x⁻¹)⁻¹ := by simp [mul_assoc]
        _ = iN.1⁻¹ := by rw [hxj, hxk]
    · -- t₀(i) = k => t₀(j) = x⁻¹ k x = j => (x² t₀ x⁻²)(i) = x⁻¹ t₀(j) x = x⁻¹ j x = i!
      have h2 := hconj_t0 2
      have hx2 : x ^ 2 = x⁻¹ := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hx3))
      refine ⟨x ^ 2 * t₀ * (x ^ 2)⁻¹, h2.1, Or.inl ?_, h2.2⟩
      rw [hx2, inv_inv]
      calc (x⁻¹ * t₀ * x) * iN.1 * (x⁻¹ * t₀ * x)⁻¹ = x⁻¹ * (t₀ * (x * iN.1 * x⁻¹) * t₀⁻¹) * x := by group
        _ = x⁻¹ * (t₀ * jN.1 * t₀⁻¹) * x := by rw [hxi]
        _ = x⁻¹ * (x⁻¹ * kN.1 * x) * x := by rw [hti_to_tj kN.1 (congr_arg Subtype.val h)]
        _ = iN.1 := by rw [hx_inv_k, hx_inv_j]
    · -- t₀(i) = k⁻¹ => t₀(j) = j⁻¹ => (x² t₀ x⁻²)(i) = i⁻¹!
      have h2 := hconj_t0 2
      have hx2 : x ^ 2 = x⁻¹ := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hx3))
      refine ⟨x ^ 2 * t₀ * (x ^ 2)⁻¹, h2.1, Or.inr ?_, h2.2⟩
      rw [hx2, inv_inv]
      calc (x⁻¹ * t₀ * x) * iN.1 * (x⁻¹ * t₀ * x)⁻¹ = x⁻¹ * (t₀ * (x * iN.1 * x⁻¹) * t₀⁻¹) * x := by group
        _ = x⁻¹ * (t₀ * jN.1 * t₀⁻¹) * x := by rw [hxi]
        _ = x⁻¹ * (x⁻¹ * kN.1⁻¹ * x) * x := by rw [hti_to_tj kN.1⁻¹ (congr_arg Subtype.val h)]
        _ = (x⁻¹ * (x⁻¹ * kN.1 * x) * x)⁻¹ := by simp [mul_assoc]
        _ = iN.1⁻¹ := by rw [hx_inv_k, hx_inv_j]
  obtain ⟨t, htx, hti_or, ht_sq⟩ := hex_t
  -- Rule out t * i * t⁻¹ = i!
  have hti : t * iN.1 * t⁻¹ = iN.1⁻¹ := hti_or.resolve_left fun hfix_i => by
    have ht_j : t * jN.1 * t⁻¹ = kN.1 := by
      calc t * jN.1 * t⁻¹ = t * (x * iN.1 * x⁻¹) * t⁻¹ := by rw [hxi]
        _ = (t * x * t⁻¹) * (t * iN.1 * t⁻¹) * (t * x * t⁻¹)⁻¹ := by group
        _ = x⁻¹ * iN.1 * x := by rw [htx, hfix_i]; group
        _ = kN.1 := by calc x⁻¹ * iN.1 * x = x⁻¹ * (x * kN.1 * x⁻¹) * x := by rw [hxk]
          _ = kN.1 := by group
    have ht_k1 : t * kN.1 * t⁻¹ = jN.1 := by
      calc t * kN.1 * t⁻¹ = t * (x * jN.1 * x⁻¹) * t⁻¹ := by rw [hxj]
        _ = (t * x * t⁻¹) * (t * jN.1 * t⁻¹) * (t * x * t⁻¹)⁻¹ := by group
        _ = x⁻¹ * kN.1 * x := by rw [htx, ht_j]; group
        _ = jN.1 := by calc x⁻¹ * kN.1 * x = x⁻¹ * (x * jN.1 * x⁻¹) * x := by rw [hxj]
          _ = jN.1 := by group
    have ht_k2 : t * kN.1 * t⁻¹ = jN.1⁻¹ := by
      have hik : iN * kN = jN⁻¹ := by
        rw [← hijk, ← mul_assoc, ← sq, hi_sq]
        exact eq_inv_of_mul_eq_one_left (by
          calc (zN * jN) * jN = zN * jN ^ 2 := by rw [sq, mul_assoc]
            _ = zN ^ 2 := by rw [hj_sq, sq]
            _ = 1 := hz_sq)
      calc t * kN.1 * t⁻¹ = t * (iN.1 * jN.1) * t⁻¹ := by rw [← congr_arg Subtype.val hijk]; rfl
        _ = (t * iN.1 * t⁻¹) * (t * jN.1 * t⁻¹) := by group
        _ = iN.1 * kN.1 := by rw [hfix_i, ht_j]
        _ = jN.1⁻¹ := congr_arg Subtype.val hik
    have hj_inv : jN.1 = jN.1⁻¹ := ht_k1.symm.trans ht_k2
    have hj2_1 : jN ^ 2 = 1 := Subtype.ext (by rw [sq]; calc jN.1 * jN.1 = jN.1 * jN.1⁻¹ := by rw [← hj_inv]
      _ = 1 := mul_inv_cancel _)
    exact hz_ne1 (hj_sq.symm.trans hj2_1)
  -- Apply mulEquiv_of_Q8_S3_presentation!
  have hi2_ne : iN.1 ^ 2 ≠ 1 := fun h => hz_ne1 (hi_sq.symm.trans (Subtype.ext h))
  have hi4 : iN.1 ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hi_sq_val]; exact congr_arg Subtype.val hz_sq
  have hj2_eq : jN.1 ^ 2 = iN.1 ^ 2 := hj_sq_val.trans hi_sq_val.symm
  have hji_eq : jN.1 * iN.1 = iN.1 ^ 2 * kN.1 := by
    rw [hi_sq_val]; exact congr_arg Subtype.val hji
  rcases ht_sq with ht1 | hti2
  · left
    obtain ⟨i₂, j₂, k₂, x₂, t₂, hi₂_ne, hi₂_4, hj₂, hk₂, hji₂, hx₂_3, hx₂_i, hx₂_j, ht₂_x, ht₂_i, ht₂_sq⟩ :=
      exists_Q8_S3_presentation_GL2_3
    exact mulEquiv_of_Q8_S3_presentation hX_card card_GL2_3 iN.1 jN.1 kN.1 x t i₂ j₂ k₂ x₂ t₂
      hi2_ne hi4 hj2_eq (congr_arg Subtype.val hijk) hji_eq hx3 hxi hxj htx hti
      hi₂_ne hi₂_4 hj₂ hk₂ hji₂ hx₂_3 hx₂_i hx₂_j ht₂_x ht₂_i (Or.inl ⟨ht1, ht₂_sq⟩)
  · right
    obtain ⟨i₂, j₂, k₂, x₂, t₂, hi₂_ne, hi₂_4, hj₂, hk₂, hji₂, hx₂_3, hx₂_i, hx₂_j, ht₂_x, ht₂_i, ht₂_sq⟩ :=
      exists_Q8_S3_presentation_TwoMinusPGL2_3
    exact mulEquiv_of_Q8_S3_presentation hX_card card_TwoMinusPGL2_3 iN.1 jN.1 kN.1 x t i₂ j₂ k₂ x₂ t₂
      hi2_ne hi4 hj2_eq (congr_arg Subtype.val hijk) hji_eq hx3 hxi hxj htx hti
      hi₂_ne hi₂_4 hj₂ hk₂ hji₂ hx₂_3 hx₂_i hx₂_j ht₂_x ht₂_i (Or.inr ⟨hti2, ht₂_sq⟩)

end Rukolaine.Proofs
