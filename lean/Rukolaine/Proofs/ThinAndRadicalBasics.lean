/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Tactic.Group
public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Defs.ExternalHypotheses
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.CentralizerInertia
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.CoprimeReduction
public import Rukolaine.Proofs.NormalSylow
public import Rukolaine.Proofs.PGroupDichotomy
public import Rukolaine.Proofs.SolvableProp35Helpers

/-!
# Thinness and Radical Basics (Lemma 4.1, Lemma 5.1, Burnside Cyclic-Sylow-2 Solvability)

This module proves:
- `burnside_solvable_of_cyclic_sylow2`: given `FeitThompson`, every finite group with cyclic
  Sylow `2`-subgroup is solvable (via the sign of the regular left-multiplication action).
- `lem_4_1_thin_part1_proved`: Lemma 4.1(1) (given `FeitThompson`).
- `lem_4_1_thin_part2_proved`: Lemma 4.1(2) (CFSG-free, zero external hypotheses).
- `lem_5_1_rad_basics_12_proved`: Lemma 5.1(1)–(2) (given `FeitThompson`).
- `lem_5_1_rad_basics_3_proved`: Lemma 5.1(3) (CFSG-free, zero external hypotheses).
- `tits_not_hasPropertyR`: `IsAlmostSimpleWithSocle G S → IsTitsGroup S → ¬ HasPropertyR G`
  (given `ATLASThinGroupFacts`).
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace Rukolaine.Proofs

/-! ## Section 1: Elementary Helpers and Burnside Normal `2`-Complement -/

section ThinHelpers

private lemma isCyclic_of_le_thin {G : Type*} [Group G] {A B : Subgroup G}
    (hAB : A ≤ B) (hB : IsCyclic B) : IsCyclic A := by
  let f : A →* B :=
    { toFun := fun a => ⟨a.1, hAB a.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  have hf_inj : Function.Injective f := fun a b h => Subtype.ext (congr_arg (Subtype.val : B → G) h)
  let e : A ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
  exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective

private lemma sylow_normal_of_isNilpotent_thin {K : Type*} [Group K] [Finite K]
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
  have h : (g * x * g⁻¹ ∈ ((g • P : Sylow p K) : Subgroup K)) ↔ (g * x * g⁻¹ ∈ (P : Subgroup K)) :=
    iff_of_eq (congr_arg (fun Q : Sylow p K => g * x * g⁻¹ ∈ (Q : Subgroup K)) hEq3)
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

/-- Condition `(F)` is inherited by subgroups. -/
lemma hasConditionF_of_subgroup {G : Type*} [Group G] [Finite G]
    (hF : HasConditionF G) (H : Subgroup G) : HasConditionF H := by
  rw [hasConditionF_tfae_proved.1] at hF ⊢
  intro p hp hpdvd x hx_ne1 hx_cop Q
  have : Fact p.Prime := ⟨hp⟩
  have hp_G : p ∣ Nat.card G := hpdvd.trans (Subgroup.card_subgroup_dvd_card H)
  have hloc := hF p hp hp_G
  have hx_ne1' : x.1 ≠ 1 := fun h => hx_ne1 (Subtype.ext h)
  have hx_cop' : Nat.Coprime (orderOf x.1) p := by
    rwa [Subgroup.orderOf_coe]
  let emb : Q →* Subgroup.centralizer ({x.1} : Set G) :=
    { toFun := fun q => ⟨q.1.1.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
        rw [Set.mem_singleton_iff] at hw; subst hw
        exact congr_arg Subtype.val (Subgroup.mem_centralizer_iff.mp q.1.2 x rfl)⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  have hemb_inj : Function.Injective emb := fun a b h =>
    Subtype.ext (Subtype.ext (Subtype.ext (congr_arg (Subtype.val : Subgroup.centralizer ({x.1} : Set G) → G) h)))
  have himg_p : IsPGroup p emb.range :=
    Q.isPGroup'.of_surjective emb.rangeRestrict emb.rangeRestrict_surjective
  obtain ⟨QG, hQG⟩ := himg_p.exists_le_sylow
  have hQG_cyc : IsCyclic QG := hloc x.1 hx_ne1' hx_cop' QG
  have hImg_cyc : IsCyclic emb.range := isCyclic_of_le_thin hQG hQG_cyc
  let eImg : Q ≃* emb.range :=
    MulEquiv.ofBijective emb.rangeRestrict ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
  exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective

/-- Solvable radical is solvable. -/
lemma isSolvable_solvableRadical {G : Type*} [Group G] [Finite G] :
    Group.IsSolvable (solvableRadical G) := by
  let S : Set (Subgroup G) := {N | N.Normal ∧ Group.IsSolvable N}
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let T : Finset (Subgroup G) := Finset.univ.filter (fun N => N ∈ S)
  have hsup_solv : ∀ (M N : Subgroup G), M.Normal → Group.IsSolvable M →
      N.Normal → Group.IsSolvable N → Group.IsSolvable (M ⊔ N : Subgroup G) := by
    intro M N hMn hMs hNn hNs
    let M' : Subgroup (M ⊔ N : Subgroup G) := M.subgroupOf (M ⊔ N)
    have hM'_norm : M'.Normal := Subgroup.normal_subgroupOf
    have hM'_solv : Group.IsSolvable M' := by
      let e : M ≃* M' :=
        { toFun := fun a => ⟨⟨a.1, Subgroup.mem_sup_left a.2⟩, a.2⟩
          invFun := fun b => ⟨b.1.1, b.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      have : Group.IsSolvable M := hMs
      exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
    let π : N →* ((M ⊔ N : Subgroup G) ⧸ M') :=
      (QuotientGroup.mk' M').comp
        { toFun := fun b => ⟨b.1, Subgroup.mem_sup_right b.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
    have hπ_surj : Function.Surjective π := fun q => by
      obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
      have hg' : g ∈ ((M ⊔ N : Subgroup G) : Set G) := hg
      have : M.Normal := hMn
      rw [Subgroup.normal_mul M N] at hg'
      rcases Set.mem_mul.mp hg' with ⟨a, ha, b, hb, rfl⟩
      refine ⟨⟨b, hb⟩, ?_⟩
      change (QuotientGroup.mk ⟨b, Subgroup.mem_sup_right hb⟩ : (M ⊔ N : Subgroup G) ⧸ M') =
        QuotientGroup.mk ⟨a * b, hg⟩
      rw [QuotientGroup.eq]
      change b⁻¹ * (a * b) ∈ M
      have h1 : b⁻¹ * a * b ∈ M := by simpa [mul_assoc] using hMn.conj_mem' a ha b
      simpa [mul_assoc] using h1
    have hQ_solv : Group.IsSolvable ((M ⊔ N : Subgroup G) ⧸ M') := by
      have : Group.IsSolvable N := hNs
      exact Group.isSolvable_of_surjective (f := π) hπ_surj
    exact Group.isSolvable_of_ker_le_range M'.subtype (QuotientGroup.mk' M')
      (fun x hx => ⟨⟨x, (QuotientGroup.eq_one_iff x).mp hx⟩, rfl⟩)
  -- Fold sup over the finite set T of all normal solvable subgroups!
  have hfold : ∀ (U : Finset (Subgroup G)), (∀ N ∈ U, N.Normal ∧ Group.IsSolvable N) →
      (U.sup (id : Subgroup G → Subgroup G)).Normal ∧ Group.IsSolvable ↥(U.sup (id : Subgroup G → Subgroup G)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _; rw [Finset.sup_empty]
      exact ⟨Subgroup.normal_bot, by
        have : Subsingleton (⊥ : Subgroup G) := inferInstance
        exact inferInstance⟩
    | insert a U ha ih =>
      intro hU
      have h1 := hU a (Finset.mem_insert_self a U)
      have h2 := ih (fun N hN => hU N (Finset.mem_insert_of_mem hN))
      rw [Finset.sup_insert, id_eq]
      refine ⟨?_, hsup_solv a (U.sup id) h1.1 h1.2 h2.1 h2.2⟩
      constructor; intro x hx g
      have hx' : x ∈ ((a ⊔ U.sup id : Subgroup G) : Set G) := hx
      have := h1.1
      rw [Subgroup.normal_mul a (U.sup id)] at hx'
      rcases Set.mem_mul.mp hx' with ⟨u, hu, v, hv, rfl⟩
      have heq : g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) := by group
      rw [heq]
      exact Subgroup.mul_mem_sup (h1.1.conj_mem u hu g) (h2.1.conj_mem v hv g)
  have hT_eq : T.sup id = solvableRadical G := by
    apply le_antisymm
    · rw [Finset.sup_le_iff]; intro N hN
      exact le_sSup (Finset.mem_filter.mp hN).2
    · apply sSup_le; intro N hN
      exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ N, hN⟩)
  have hT_solv := (hfold T (fun N hN => (Finset.mem_filter.mp hN).2)).2
  rw [← hT_eq]; exact hT_solv

lemma le_solvableRadical {G : Type*} [Group G] {N : Subgroup G}
    (hNorm : N.Normal) (hSolv : Group.IsSolvable N) : N ≤ solvableRadical G :=
  le_sSup ⟨hNorm, hSolv⟩

lemma characteristic_solvableRadical {G : Type*} [Group G] [Finite G] :
    (solvableRadical G).Characteristic := by
  rw [Subgroup.characteristic_iff_map_le]; intro φ
  have hNorm : ((solvableRadical G).map φ.toMonoidHom).Normal := by
    constructor; intro x hx g; rcases hx with ⟨y, hy, rfl⟩
    refine ⟨φ.symm g * y * (φ.symm g)⁻¹, (solvableRadical_normal G).conj_mem y hy (φ.symm g), ?_⟩
    simp [map_mul, map_inv]
  have hSolv : Group.IsSolvable ((solvableRadical G).map φ.toMonoidHom) := by
    have : Group.IsSolvable (solvableRadical G) := isSolvable_solvableRadical
    exact Group.isSolvable_of_surjective (f := ((solvableRadical G).equivMapOfInjective φ.toMonoidHom φ.injective).toMonoidHom)
      ((solvableRadical G).equivMapOfInjective φ.toMonoidHom φ.injective).surjective
  exact le_solvableRadical hNorm hSolv

/-- Sign of left multiplication by an element `x` of even order `2^a` in a finite group `G`
of cardinality `2^a * m` (`m` odd) is `-1` (Burnside's transfer/Cayley sign lemma). -/
private lemma sign_mulLeft_eq_neg_one {G : Type*} [Group G] [Fintype G]
    (x : G) {a m : ℕ} (ha : 1 ≤ a) (hord : orderOf x = 2 ^ a)
    (hcard : Fintype.card G = 2 ^ a * m) (hm_odd : Odd m) :
    Equiv.Perm.sign (Equiv.mulLeft x) = -1 := by
  -- Partition G into m right cosets of H := zpowers x (size 2^a); on each coset, mulLeft x is a single 2^a-cycle!
  let H := Subgroup.zpowers x
  have hH_card : Fintype.card H = 2 ^ a := by rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord]
  -- Pick a transversal of right cosets H * g (i.e. representatives of G / H via Quotient.out on left cosets of H inverted,
  -- or simply `Q := Quotient (QuotientGroup.rightRel H)`!)
  let R := Quotient (QuotientGroup.rightRel H)
  let _ : Fintype R := Fintype.ofFinite R
  let e : R × Fin (2 ^ a) ≃ G :=
    { toFun := fun p => x ^ p.2.val * p.1.out
      invFun := fun g =>
        let r : R := Quotient.mk (QuotientGroup.rightRel H) g
        have hmem : g * r.out⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq r))
        let k : ℤ := hmem.choose
        ⟨r, ⟨k.natMod (2 ^ a), by
          have hpos : (0 : ℤ) < 2 ^ a := by positivity
          have h1 := Int.emod_lt_of_pos k hpos
          have h2 := Int.emod_nonneg k hpos.ne'
          unfold Int.natMod
          exact (Int.toNat_lt h2).mpr (by exact_mod_cast h1)⟩⟩
      left_inv := fun ⟨r, i⟩ => by
        have hrel : QuotientGroup.rightRel H (x ^ i.val * r.out) r.out := by
          rw [QuotientGroup.rightRel_apply]
          have : r.out * (x ^ i.val * r.out)⁻¹ = (x ^ i.val)⁻¹ := by group
          rw [this]; exact ⟨-(i.val : ℤ), by simp⟩
        have hr : (Quotient.mk (QuotientGroup.rightRel H) (x ^ i.val * r.out) : R) = r :=
          (Quotient.sound hrel).trans (Quotient.out_eq r)
        apply Prod.ext hr
        have hspec : x ^ (QuotientGroup.rightRel_apply.mp
            (Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel H) (x ^ i.val * r.out))))).choose =
            x ^ i.val * r.out * (Quotient.mk (QuotientGroup.rightRel H) (x ^ i.val * r.out)).out⁻¹ :=
          (QuotientGroup.rightRel_apply.mp
            (Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel H) (x ^ i.val * r.out))))).choose_spec
        have hspec' : x ^ (QuotientGroup.rightRel_apply.mp
            (Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel H) (x ^ i.val * r.out))))).choose =
            x ^ i.val := by
          calc _ = x ^ i.val * r.out * (Quotient.mk (QuotientGroup.rightRel H) (x ^ i.val * r.out)).out⁻¹ := hspec
            _ = x ^ i.val * r.out * r.out⁻¹ := by rw [hr]
            _ = x ^ i.val := by group
        have hmod := zpow_eq_zpow_iff_modEq.mp (hspec'.trans (zpow_natCast x i.val).symm)
        rw [hord] at hmod
        apply Fin.ext
        have hmod2 : (QuotientGroup.rightRel_apply.mp
            (Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel H) (x ^ i.val * r.out))))).choose.natMod (2 ^ a) =
            i.val := by
          have h1 := Int.ModEq.eq hmod
          rw [Int.emod_eq_of_lt (Nat.cast_nonneg i.val) (by exact_mod_cast i.isLt)] at h1
          have h1' : (QuotientGroup.rightRel_apply.mp
              (Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel H) (x ^ i.val * r.out))))).choose %
              (2 ^ a : ℤ) = (i.val : ℤ) := by simpa using h1
          unfold Int.natMod; rw [h1']; exact Int.toNat_natCast i.val
        exact hmod2
      right_inv := fun g => by
        let r : R := Quotient.mk (QuotientGroup.rightRel H) g
        have hmem : g * r.out⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq r))
        let k : ℤ := hmem.choose
        have hk : x ^ k = g * r.out⁻¹ := hmem.choose_spec
        have hmod : k ≡ (k.natMod (2 ^ a) : ℤ) [ZMOD (2 ^ a : ℤ)] := by
          have hpos : (0 : ℤ) < 2 ^ a := by positivity
          rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
          simp [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')]
        have hxk : x ^ (k.natMod (2 ^ a)) = x ^ k := by
          simpa using (zpow_eq_zpow_iff_modEq.mpr (show k ≡ (k.natMod (2 ^ a) : ℤ) [ZMOD orderOf x] by
            rw [hord]; exact hmod)).symm
        change x ^ (k.natMod (2 ^ a)) * r.out = g
        rw [hxk, hk]; group }
  have hR_card : Fintype.card R = m := by
    have h1 := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin, hcard, mul_comm] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) a) h1
  -- Conjugate Equiv.mulLeft x by e.symm to get the permutation (r, i) ↦ (r, (i + 1) mod 2^a) on R × Fin (2^a)!
  let shift : Equiv.Perm (Fin (2 ^ a)) :=
    { toFun := fun i => ⟨(i.val + 1) % 2 ^ a, Nat.mod_lt _ (pow_pos (by decide) a)⟩
      invFun := fun i => ⟨(i.val + (2 ^ a - 1)) % 2 ^ a, Nat.mod_lt _ (pow_pos (by decide) a)⟩
      left_inv := fun i => Fin.ext (by
        have hpos : 0 < 2 ^ a := pow_pos (by decide) a
        change ((i.val + 1) % 2 ^ a + (2 ^ a - 1)) % 2 ^ a = i.val
        rw [Nat.mod_add_mod, show i.val + 1 + (2 ^ a - 1) = i.val + 2 ^ a by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      right_inv := fun i => Fin.ext (by
        have hpos : 0 < 2 ^ a := pow_pos (by decide) a
        change ((i.val + (2 ^ a - 1)) % 2 ^ a + 1) % 2 ^ a = i.val
        rw [Nat.mod_add_mod, show i.val + (2 ^ a - 1) + 1 = i.val + 2 ^ a by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]) }
  let prodShift : Equiv.Perm (R × Fin (2 ^ a)) := Equiv.prodCongr (Equiv.refl R) shift
  have hconj : e.permCongr prodShift = Equiv.mulLeft x := by
    ext g
    obtain ⟨⟨r, i⟩, rfl⟩ := e.surjective g
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.coe_mulLeft, prodShift,
      Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
    change x ^ ((i.val + 1) % 2 ^ a) * r.out = x * (x ^ i.val * r.out)
    rw [← mul_assoc, ← pow_succ']
    congr 1
    have hmod := Nat.div_add_mod (i.val + 1) (2 ^ a)
    have hx_pow : x ^ (2 ^ a) = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hord)
    conv_rhs => rw [← hmod, pow_add, pow_mul, hx_pow, one_pow, one_mul]
  rw [← hconj, Equiv.Perm.sign_permCongr]
  -- Sign of shift on Fin (2^a) is -1 (it's a single cycle of even length 2^a ≥ 2)!
  have hshift_cycle : shift.IsCycle := by
    refine ⟨⟨0, pow_pos (by decide) a⟩, ?_, ?_⟩
    · intro h
      have h1 := congr_arg Fin.val h
      change (0 + 1) % 2 ^ a = 0 at h1
      have hge : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha)
      rw [zero_add, Nat.mod_eq_of_lt (by omega)] at h1; omega
    · intro j _
      have hpow0 : ∀ k : ℕ, (shift ^ k) ⟨0, pow_pos (by decide) a⟩ = ⟨k % 2 ^ a, Nat.mod_lt _ (pow_pos (by decide) a)⟩ := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih]; apply Fin.ext
          change (k % 2 ^ a + 1) % 2 ^ a = (k + 1) % 2 ^ a
          rw [Nat.mod_add_mod]
      refine ⟨(j.val : ℤ), ?_⟩
      rw [zpow_natCast, hpow0]; exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hshift_supp : shift.support = Finset.univ := by
    ext i; simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    intro h
    have h1 := congr_arg Fin.val h
    change (i.val + 1) % 2 ^ a = i.val at h1
    have hge : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha)
    by_cases hlt : i.val + 1 < 2 ^ a
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have : i.val + 1 = 2 ^ a := by omega
      rw [this, Nat.mod_self] at h1; omega
  have hshift_sign : Equiv.Perm.sign shift = -1 := by
    rw [hshift_cycle.sign, hshift_supp, Finset.card_univ, Fintype.card_fin]
    have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', show a - 1 + 1 = a by omega]
    have hodd_add : Odd (2 ^ a + 1) := ⟨2 ^ (a - 1), by omega⟩
    exact Units.ext (by simpa [pow_succ] using hodd_add.neg_one_pow)
  -- Decompose prodShift inductively over U : Finset R!
  let copy (r : R) : Equiv.Perm (R × Fin (2 ^ a)) :=
    { toFun := fun p => if p.1 = r then (r, shift p.2) else p
      invFun := fun p => if p.1 = r then (r, shift.symm p.2) else p
      left_inv := fun ⟨r', i⟩ => by by_cases h : r' = r <;> simp [h]
      right_inv := fun ⟨r', i⟩ => by by_cases h : r' = r <;> simp [h] }
  have hcopy_sign : ∀ r : R, Equiv.Perm.sign (copy r) = -1 := fun r => by
    let emb : Fin (2 ^ a) ↪ R × Fin (2 ^ a) := ⟨fun i => (r, i), fun _ _ h => congr_arg Prod.snd h⟩
    have hcopy_eq : copy r = shift.extendDomain (Equiv.ofInjective emb emb.injective) :=
      Equiv.ext fun ⟨r', i⟩ => by
        by_cases h : r' = r
        · subst h
          have h1 : (Equiv.ofInjective emb emb.injective i : R × Fin (2 ^ a)) = (r', i) := rfl
          have h2 := Equiv.Perm.extendDomain_apply_image shift (Equiv.ofInjective emb emb.injective) i
          change (if r' = r' then (r', shift i) else (r', i)) = _
          simp only [↓reduceIte]; rw [← h1, h2]; rfl
        · have hnot : (r', i) ∉ Set.range emb := by rintro ⟨j, hj⟩; exact h (congr_arg Prod.fst hj).symm
          change (if r' = r then (r, shift i) else (r', i)) = _
          simp only [h, ↓reduceIte]; rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hnot]
    rw [hcopy_eq, Equiv.Perm.sign_extendDomain, hshift_sign]
  let prodOn (U : Finset R) : Equiv.Perm (R × Fin (2 ^ a)) :=
    { toFun := fun p => if p.1 ∈ U then (p.1, shift p.2) else p
      invFun := fun p => if p.1 ∈ U then (p.1, shift.symm p.2) else p
      left_inv := fun ⟨r', i⟩ => by by_cases h : r' ∈ U <;> simp [h]
      right_inv := fun ⟨r', i⟩ => by by_cases h : r' ∈ U <;> simp [h] }
  have hprodOn_sign : ∀ U : Finset R, Equiv.Perm.sign (prodOn U) = (-1 : ℤˣ) ^ U.card := fun U => by
    induction U using Finset.induction_on with
    | empty =>
      have : prodOn ∅ = 1 := Equiv.ext fun ⟨r', i⟩ => by simp [prodOn]
      rw [this, map_one, Finset.card_empty, pow_zero]
    | insert r U hr ih =>
      have hmul : prodOn (insert r U) = copy r * prodOn U := Equiv.ext fun ⟨r', i⟩ => by
        by_cases h1 : r' = r <;> by_cases h2 : r' ∈ U
        · exact absurd (h1 ▸ h2) hr
        · subst h1; simp [prodOn, copy, h2]
        · simp [prodOn, copy, h1, h2]
        · simp [prodOn, copy, h1, h2]
      rw [hmul, map_mul, hcopy_sign r, ih, Finset.card_insert_of_notMem hr, pow_succ']
  have hfull : prodShift = prodOn Finset.univ := Equiv.ext fun ⟨r', i⟩ => by simp [prodShift, prodOn]
  rw [hfull, hprodOn_sign, Finset.card_univ, hR_card]
  exact Units.ext (by simpa using hm_odd.neg_one_pow)

/-- **Burnside's normal `2`-complement solvability theorem** (given `FeitThompson`):
every finite group with cyclic Sylow `2`-subgroup is solvable! -/
theorem burnside_solvable_of_cyclic_sylow2 (hFT : FeitThompson) :
    ∀ n : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = n →
      (∀ P : Sylow 2 G, IsCyclic P) → Group.IsSolvable G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard hSyl2
    by_cases hOdd : Odd (Nat.card G)
    · exact hFT G hOdd
    · have h2dvd : 2 ∣ Nat.card G := by
        rw [Nat.not_odd_iff_even] at hOdd; exact even_iff_two_dvd.mp hOdd
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
      have hP_cyc : IsCyclic P := hSyl2 P
      obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := P)
      obtain ⟨a, ha⟩ := P.isPGroup'.exists_card_eq
      have hP_part : Nat.card P = pPart 2 (Nat.card G) := P.card_eq_multiplicity
      have ha1 : 1 ≤ a := by
        by_contra h0; push Not at h0; have : a = 0 := by omega
        rw [this, pow_zero] at ha
        have h1 : 1 ≤ (Nat.card G).factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization Nat.card_pos.ne').mp h2dvd
        rw [hP_part] at ha; unfold pPart at ha
        have : 2 ≤ 2 ^ (Nat.card G).factorization 2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide) h1)
        omega
      let m := (P : Subgroup G).index
      have hm_odd : Odd m := by
        rw [Nat.odd_iff]; by_contra hev
        have h2m : 2 ∣ m := by omega
        rcases h2m with ⟨t, ht⟩
        have hmul : 2 * pPart 2 (Nat.card G) ∣ Nat.card G := by
          have hm := Subgroup.card_mul_index (P : Subgroup G)
          rw [hP_part] at hm
          exact ⟨t, by calc Nat.card G = pPart 2 (Nat.card G) * m := hm.symm
            _ = pPart 2 (Nat.card G) * (2 * t) := by rw [ht]
            _ = 2 * pPart 2 (Nat.card G) * t := by ring⟩
        unfold pPart at hmul; rw [← pow_succ'] at hmul
        have hle := (Nat.prime_two.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hmul; omega
      let _ : Fintype G := Fintype.ofFinite G
      have hG_card : Fintype.card G = 2 ^ a * m := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.card_mul_index (P : Subgroup G), ha]
      have hx_ord : orderOf x.1 = 2 ^ a := by
        rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hx, ha]
      let signHom : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G G)
      have hsign_x : signHom x.1 = -1 := sign_mulLeft_eq_neg_one x.1 ha1 hx_ord hG_card hm_odd
      have hsign_surj : Function.Surjective signHom := fun u => by
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, map_one signHom⟩
        · exact ⟨x.1, hsign_x⟩
      let K := signHom.ker
      have hK_card_lt : Nat.card K < n := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
        have hZ2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective signHom hsign_surj).toEquiv,
          hZ2, hcard] at h1
        have hpos : 0 < Nat.card K := Nat.card_pos
        omega
      have hK_syl2 : ∀ Q : Sylow 2 K, IsCyclic Q := fun Q => by
        obtain ⟨QG, hQG⟩ := (Q.isPGroup'.of_surjective (Q.equivMapOfInjective K.subtype Subtype.val_injective).toMonoidHom
          (Q.equivMapOfInjective K.subtype Subtype.val_injective).surjective).exists_le_sylow
        have hQ_map_cyc : IsCyclic ((Q : Subgroup K).map K.subtype) := isCyclic_of_le_thin hQG (hSyl2 QG)
        exact isCyclic_of_surjective (Q.equivMapOfInjective K.subtype Subtype.val_injective).symm.toMonoidHom
          (Q.equivMapOfInjective K.subtype Subtype.val_injective).symm.surjective
      have hK_solv : Group.IsSolvable K := ih (Nat.card K) hK_card_lt K rfl hK_syl2
      have hZ_solv : Group.IsSolvable ℤˣ := inferInstance
      exact Group.isSolvable_of_ker_le_range K.subtype signHom (fun g hg => ⟨⟨g, hg⟩, rfl⟩)

/-- Every finite nonsolvable group (given `FeitThompson`) has a noncyclic Sylow `2`-subgroup
and an element of odd prime order. -/
lemma nonsolvable_has_noncyclic_sylow2_and_odd_prime (hFT : FeitThompson)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) :
    (∀ P : Sylow 2 G, ¬ IsCyclic P) ∧
    (∃ (q : ℕ) (y : G), q.Prime ∧ q ≠ 2 ∧ orderOf y = q) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro P hPcyc
    apply hns
    apply burnside_solvable_of_cyclic_sylow2 hFT (Nat.card G) G rfl
    intro Q
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
    let e : P ≃* Q :=
      { toFun := fun a => ⟨g * a.1 * g⁻¹, by
          rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨a.1, a.2, rfl⟩⟩
        invFun := fun ⟨a0, ha0⟩ => ⟨g⁻¹ * a0 * g, by
          rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at ha0
          rcases ha0 with ⟨b, hb, hba⟩
          exact (show g⁻¹ * a0 * g = b by rw [← hba]; simp [MulAut.conj_apply, mul_assoc]) ▸ hb⟩
        left_inv := fun _ => Subtype.ext (by group)
        right_inv := fun _ => Subtype.ext (by group)
        map_mul' := fun a b => Subtype.ext (by
          change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
    exact isCyclic_of_surjective e.toMonoidHom e.surjective
  · -- If no odd prime divided |G|, G would be a 2-group, hence nilpotent, hence solvable!
    by_contra hall; push Not at hall
    apply hns
    have h2p : IsPGroup 2 G := by
      rw [IsPGroup.iff_card]
      refine ⟨(Nat.card G).factorization 2, ?_⟩
      apply Nat.eq_of_factorization_eq Nat.card_pos.ne' (pow_ne_zero _ (by decide))
      intro q
      by_cases hq2 : q = 2
      · subst hq2; rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      · rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hq2]
        by_cases hq : q.Prime
        · by_contra hne0
          have hqd : q ∣ Nat.card G := (hq.dvd_iff_one_le_factorization Nat.card_pos.ne').mpr (by omega)
          have : Fact q.Prime := ⟨hq⟩
          obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' q hqd
          exact hall q y hq hq2 hy
        · exact Nat.factorization_eq_zero_of_not_prime _ hq
    have : Group.IsNilpotent G := h2p.isNilpotent
    exact inferInstance

/-- Every nontrivial finite group has a minimal normal subgroup. -/
lemma exists_minimalNormal {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, IsMinimalNormal N := by
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let S : Finset (Subgroup G) := Finset.univ.filter (fun N => N.Normal ∧ N ≠ ⊥)
  have hS_ne : S.Nonempty := ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.normal_top, top_ne_bot⟩⟩
  obtain ⟨N, hN_mem, hN_min⟩ := S.exists_min_image (fun K => Nat.card K) hS_ne
  obtain ⟨hNn, hNne⟩ := (Finset.mem_filter.mp hN_mem).2
  refine ⟨N, hNn, hNne, fun K hKn hKN => ?_⟩
  by_cases hKb : K = ⊥
  · exact Or.inl hKb
  · right
    have hK_mem : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ K, hKn, hKb⟩
    exact Subgroup.eq_of_le_of_card_ge hKN (hN_min K hK_mem)

end ThinHelpers

/-! ## Section 2: Lemma 4.1 (Radical-Free Reduction and Thinness Lemma) -/

/-- **Lemma 4.1(1)** (Radical-free reduction, given `FeitThompson`; exact signature matching
`Rukolaine.Paper.lem_4_1_thin_part1`). -/
theorem lem_4_1_thin_part1_proved (hFT : FeitThompson)
    (G : Type) [Group G] [Finite G] [Nontrivial G]
    (hF : HasConditionF G) (hRad : solvableRadical G = ⊥) :
    IsAlmostSimple G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, hS_norm, hS_ne, hS_min⟩ := exists_minimalNormal (G := G)
  have hS_ns : ¬ Group.IsSolvable S := fun hsolv =>
    hS_ne (le_bot_iff.mp ((le_solvableRadical hS_norm hsolv).trans (le_of_eq hRad)))
  -- Helper: two commuting nonsolvable subgroups of G cannot exist under Condition (F)!
  have hno_comm_ns : ∀ (A B : Subgroup G), ¬ Group.IsSolvable A → ¬ Group.IsSolvable B →
      (∀ a ∈ A, ∀ b ∈ B, a * b = b * a) → False := by
    intro A B hAns hBns hcomm
    obtain ⟨hA_nc, _⟩ := nonsolvable_has_noncyclic_sylow2_and_odd_prime hFT A hAns
    obtain ⟨_, q, y, hq, hq2, hy_ord⟩ := nonsolvable_has_noncyclic_sylow2_and_odd_prime hFT B hBns
    obtain ⟨PA⟩ := (inferInstance : Nonempty (Sylow 2 A))
    have hPA_nc : ¬ IsCyclic PA := hA_nc PA
    have hy_ne1 : y.1 ≠ 1 := fun h1 => hq.ne_one (by
      have := (Subgroup.orderOf_coe y).trans hy_ord
      rw [h1, orderOf_one] at this; exact this.symm)
    have hy_cop2 : Nat.Coprime (orderOf y.1) 2 := by
      rw [Subgroup.orderOf_coe, hy_ord]
      exact (Nat.coprime_primes hq Nat.prime_two).mpr hq2
    have h2_dvd_G : 2 ∣ Nat.card G := by
      obtain ⟨k, hk⟩ := PA.isPGroup'.exists_card_eq
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0; have : k = 0 := by omega
        rw [this, pow_zero] at hk
        have : Subsingleton PA := (Nat.card_eq_one_iff_unique.mp hk).1
        exact hPA_nc inferInstance
      exact (dvd_pow_self 2 (by omega)).trans (hk ▸ (Subgroup.card_subgroup_dvd_card (PA : Subgroup A)).trans
        (Subgroup.card_subgroup_dvd_card A))
    have hloc2 := hasConditionF_tfae_proved.1.mp hF 2 Nat.prime_two h2_dvd_G
    let emb : PA →* Subgroup.centralizer ({y.1} : Set G) :=
      { toFun := fun a => ⟨a.1.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
          rw [Set.mem_singleton_iff] at hw; subst hw; exact (hcomm a.1.1 a.1.2 y.1 y.2).symm⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
    have hemb_inj : Function.Injective emb := fun a b h =>
      Subtype.ext (Subtype.ext (congr_arg (Subtype.val : Subgroup.centralizer ({y.1} : Set G) → G) h))
    have himg_p : IsPGroup 2 emb.range := PA.isPGroup'.of_surjective emb.rangeRestrict emb.rangeRestrict_surjective
    obtain ⟨Q2, hQ2⟩ := himg_p.exists_le_sylow
    have hQ2_cyc : IsCyclic Q2 := hloc2 y.1 hy_ne1 hy_cop2 Q2
    have hImg_cyc : IsCyclic emb.range := isCyclic_of_le_thin hQ2 hQ2_cyc
    let eImg : PA ≃* emb.range :=
      MulEquiv.ofBijective emb.rangeRestrict ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
    exact hPA_nc (isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective)
  -- Step 1: S is simple!
  have hS_simp : IsSimpleGroup S := by
    have hS_nt : Nontrivial S := by
      by_contra hnt; apply hS_ne; rw [eq_bot_iff]; intro x hx
      have hss : Subsingleton S := not_nontrivial_iff_subsingleton.mp hnt
      exact congr_arg Subtype.val (hss.elim ⟨x, hx⟩ 1)
    refine ⟨fun K hK => ?_⟩
    by_cases hKb : K = ⊥
    · exact Or.inl hKb
    · right
      by_contra hK_ne_top
      -- Pick a minimal normal subgroup T of S (exists since S is nontrivial)!
      obtain ⟨T, hT_norm, hT_ne, hT_min⟩ := exists_minimalNormal (G := S)
      -- Actually pick a minimal normal subgroup T ≤ K (or just note: if K < ⊤, pick minimal normal T of S with T ≤ K)!
      let _ : Fintype (Subgroup S) := Fintype.ofFinite _
      let U : Finset (Subgroup S) := Finset.univ.filter (fun M => M.Normal ∧ M ≠ ⊥ ∧ M ≤ K)
      have hU_ne : U.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK, hKb, le_refl K⟩⟩
      obtain ⟨M, hM_mem, hM_min⟩ := U.exists_min_image (fun L => Nat.card L) hU_ne
      obtain ⟨hMn, hMne, hMK⟩ := (Finset.mem_filter.mp hM_mem).2
      have hM_lt_top : M ≠ ⊤ := fun ht => hK_ne_top (eq_top_iff.mpr (ht ▸ hMK))
      -- M is minimal normal in S!
      have hM_minS : IsMinimalNormal M := ⟨hMn, hMne, fun L hLn hLM => by
        by_cases hLb : L = ⊥
        · exact Or.inl hLb
        · right
          have hL_mem : L ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ L, hLn, hLb, hLM.trans hMK⟩
          exact Subgroup.eq_of_le_of_card_ge hLM (hM_min L hL_mem)⟩
      -- M is nonsolvable (else solvableRadical S ≠ ⊥ is characteristic in S ◁ G, contradicting Sol(G) = ⊥)!
      have hM_ns : ¬ Group.IsSolvable M := fun hMsolv => by
        have hRadS_ne : solvableRadical S ≠ ⊥ := fun hb => hMne (le_bot_iff.mp ((le_solvableRadical hMn hMsolv).trans (le_of_eq hb)))
        let RadSG : Subgroup G := (solvableRadical S).map S.subtype
        have hRadSG_norm : RadSG.Normal := by
          constructor; intro x hx g; rcases hx with ⟨u, hu, rfl⟩
          let φ : MulAut S :=
            { toFun := fun s => ⟨g * s.1 * g⁻¹, hS_norm.conj_mem s.1 s.2 g⟩
              invFun := fun s => ⟨g⁻¹ * s.1 * g, by simpa [mul_assoc] using hS_norm.conj_mem' s.1 s.2 g⟩
              left_inv := fun s => Subtype.ext (by group)
              right_inv := fun s => Subtype.ext (by group)
              map_mul' := fun a b => Subtype.ext (by
                change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
          exact ⟨φ u, (Subgroup.characteristic_iff_map_le.mp characteristic_solvableRadical φ) ⟨u, hu, rfl⟩, rfl⟩
        have hRadSG_solv : Group.IsSolvable RadSG := by
          have : Group.IsSolvable (solvableRadical S) := isSolvable_solvableRadical
          exact Group.isSolvable_of_surjective (f := ((solvableRadical S).equivMapOfInjective S.subtype Subtype.val_injective).toMonoidHom)
            ((solvableRadical S).equivMapOfInjective S.subtype Subtype.val_injective).surjective
        have hRadSG_bot : RadSG = ⊥ := le_bot_iff.mp ((le_solvableRadical hRadSG_norm hRadSG_solv).trans (le_of_eq hRad))
        apply hRadS_ne; rw [eq_bot_iff]; intro u hu
        have : u.1 ∈ RadSG := ⟨u, hu, rfl⟩
        rw [hRadSG_bot, Subgroup.mem_bot] at this; exact Subtype.ext this
      -- Since S is minimal normal in G and M.map S.subtype < S, some g ∈ G moves M to a distinct minimal normal M2 of S!
      let MG : Subgroup G := M.map S.subtype
      have hMG_lt_S : MG ≠ S := fun heq => hM_lt_top (by
        rw [eq_top_iff]; intro s _
        have : s.1 ∈ MG := heq.symm ▸ s.2
        rcases this with ⟨u, hu, hus⟩; exact (Subtype.ext hus) ▸ hu)
      have hMG_ne_bot : MG ≠ ⊥ := fun hb => hMne (by
        rw [eq_bot_iff]; intro u hu
        have : u.1 ∈ MG := ⟨u, hu, rfl⟩
        rw [hb, Subgroup.mem_bot] at this; exact Subtype.ext this)
      have hMG_not_norm : ¬ MG.Normal := fun hN => by
        rcases hS_min MG hN (fun x hx => by rcases hx with ⟨u, _, rfl⟩; exact u.2) with hb | hs
        · exact hMG_ne_bot hb
        · exact hMG_lt_S hs
      have hex_g : ∃ g : G, MG.map (MulAut.conj g).toMonoidHom ≠ MG := by
        by_contra hall; push Not at hall
        apply hMG_not_norm; constructor; intro x hx g
        rw [← hall g]; exact ⟨x, hx, rfl⟩
      obtain ⟨g, hg_ne⟩ := hex_g
      let MG2 : Subgroup G := MG.map (MulAut.conj g).toMonoidHom
      have hMG2_le_S : MG2 ≤ S := by
        rintro _ ⟨x, ⟨u, _, rfl⟩, rfl⟩; exact hS_norm.conj_mem u.1 u.2 g
      let M2 : Subgroup S := MG2.subgroupOf S
      have hM2_norm : M2.Normal := by
        constructor; intro a ha s
        rcases ha with ⟨x, ⟨u, hu, rfl⟩, hax⟩
        have hs' : g⁻¹ * s.1 * g ∈ S := by simpa [mul_assoc] using hS_norm.conj_mem' s.1 s.2 g
        refine ⟨(g⁻¹ * s.1 * g) * u.1 * (g⁻¹ * s.1 * g)⁻¹,
          ⟨⟨g⁻¹ * s.1 * g, hs'⟩ * u * ⟨g⁻¹ * s.1 * g, hs'⟩⁻¹, hMn.conj_mem u hu ⟨g⁻¹ * s.1 * g, hs'⟩, rfl⟩, ?_⟩
        change g * ((g⁻¹ * s.1 * g) * u.1 * (g⁻¹ * s.1 * g)⁻¹) * g⁻¹ = s.1 * a.1 * s.1⁻¹
        change g * u.1 * g⁻¹ = a.1 at hax; rw [← hax]; group
      have hM_inf_M2 : M ⊓ M2 = ⊥ := by
        rcases hM_minS.2.2 (M ⊓ M2) (Subgroup.normal_inf_normal M M2) inf_le_left with hb | hEq
        · exact hb
        · exfalso
          have hle : MG ≤ MG2 := by
            rintro _ ⟨u, hu, rfl⟩
            have : u ∈ M ⊓ M2 := hEq.symm ▸ hu
            exact this.2
          have hcard_eq : Nat.card MG = Nat.card MG2 :=
            Nat.card_congr (MG.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).toEquiv
          exact hg_ne (Subgroup.eq_of_le_of_card_ge hle (le_of_eq hcard_eq.symm)).symm
      have hMG_comm : ∀ a ∈ MG, ∀ b ∈ MG2, a * b = b * a := fun a ha b hb => by
        rcases ha with ⟨ua, hua, rfl⟩
        have hbS : b ∈ S := hMG2_le_S hb
        let ub : S := ⟨b, hbS⟩
        have hcomm : ua * ub * ua⁻¹ * ub⁻¹ ∈ M ⊓ M2 :=
          ⟨by have h1 : ub * ua⁻¹ * ub⁻¹ ∈ M := hMn.conj_mem ua⁻¹ (M.inv_mem hua) ub
              exact (show ua * ub * ua⁻¹ * ub⁻¹ = ua * (ub * ua⁻¹ * ub⁻¹) by group) ▸ M.mul_mem hua h1,
           M2.mul_mem (hM2_norm.conj_mem ub hb ua) (inv_mem hb)⟩
        rw [hM_inf_M2, Subgroup.mem_bot] at hcomm
        have h1 : ua.1 * b * ua.1⁻¹ * b⁻¹ = 1 := congr_arg Subtype.val hcomm
        calc ua.1 * b = (ua.1 * b * ua.1⁻¹ * b⁻¹) * (b * ua.1) := by group
          _ = b * ua.1 := by rw [h1, one_mul]
      have hMG_ns : ¬ Group.IsSolvable MG := fun hs => hM_ns (by
        have : Group.IsSolvable MG := hs
        exact Group.isSolvable_of_surjective (f := (M.equivMapOfInjective S.subtype Subtype.val_injective).symm.toMonoidHom)
          (M.equivMapOfInjective S.subtype Subtype.val_injective).symm.surjective)
      have hMG2_ns : ¬ Group.IsSolvable MG2 := fun hs => hMG_ns (by
        have : Group.IsSolvable MG2 := hs
        exact Group.isSolvable_of_surjective (f := (MG.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm.toMonoidHom)
          (MG.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm.surjective)
      exact hno_comm_ns MG MG2 hMG_ns hMG2_ns hMG_comm
  -- Step 2: C_G(S) = ⊥!
  have hC_bot : Subgroup.centralizer (S : Set G) = ⊥ := by
    by_contra hne
    have hC_norm : (Subgroup.centralizer (S : Set G)).Normal := by
      constructor; intro x hx g; rw [Subgroup.mem_centralizer_iff]; intro s hs
      have hs' : g⁻¹ * s * g ∈ S := by simpa [mul_assoc] using hS_norm.conj_mem' s hs g
      have hc := Subgroup.mem_centralizer_iff.mp hx (g⁻¹ * s * g) hs'
      calc s * (g * x * g⁻¹) = g * ((g⁻¹ * s * g) * x) * g⁻¹ := by group
        _ = g * (x * (g⁻¹ * s * g)) * g⁻¹ := by rw [hc]
        _ = (g * x * g⁻¹) * s := by group
    have hC_ns : ¬ Group.IsSolvable (Subgroup.centralizer (S : Set G)) := fun hsolv =>
      hne (le_bot_iff.mp ((le_solvableRadical hC_norm hsolv).trans (le_of_eq hRad)))
    exact hno_comm_ns S (Subgroup.centralizer (S : Set G)) hS_ns hC_ns
      (fun a ha b hb => Subgroup.mem_centralizer_iff.mp hb a ha)
  exact ⟨S, hS_norm, hS_simp, hS_ns, hC_bot⟩

/-! ## Section 3: Lemma 5.1 (Radical Basics) and Tits Exclusion -/

/-- **Lemma 5.1(1)–(2)** (Radical basics, given `FeitThompson`; exact signature matching
`Rukolaine.Paper.lem_5_1_rad_basics_12`). -/
theorem lem_5_1_rad_basics_12_proved (hFT : FeitThompson)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) (hR : HasPropertyR G) :
    (∀ N : Subgroup G, N.Normal → ∀ r : ℕ, r.Prime → r ≠ 2 → Nat.card N ≠ r) ∧
    (solvableRadical G ≠ ⊥ → ∃ r : ℕ, r.Prime ∧ fittingSubgroup G = corePSubgroup G r) := by
  have hF : HasConditionF G := hasConditionF_tfae_proved.1.mpr (fun p hp hdvd =>
    (lem_2_2_brauer_proved p hp hdvd (Classical.arbitrary _)).2.1
      ((lem_2_1_basics_proved.2.2.mp hR) p hp hdvd))
  have hPart1 : ∀ N : Subgroup G, N.Normal → ∀ r : ℕ, r.Prime → r ≠ 2 → Nat.card N ≠ r := by
    intro N hNn r hr hr2 hNcard
    have : Fact r.Prime := ⟨hr⟩
    have hN_cyc : IsCyclic N := isCyclic_of_prime_card hNcard
    -- Conjugation G →* MulAut N has abelian image, so commutator G ≤ C_G(N)!
    let conjN : G →* MulAut N :=
      { toFun := fun g =>
          { toFun := fun a => ⟨g * a.1 * g⁻¹, hNn.conj_mem a.1 a.2 g⟩
            invFun := fun a => ⟨g⁻¹ * a.1 * g, by simpa [mul_assoc] using hNn.conj_mem' a.1 a.2 g⟩
            left_inv := fun _ => Subtype.ext (by group)
            right_inv := fun _ => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by
              change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
        map_one' := by ext a; simp
        map_mul' := fun a b => by
          ext x; change (a * b) * x.1 * (a * b)⁻¹ = a * (b * x.1 * b⁻¹) * a⁻¹
          rw [mul_inv_rev]; simp only [mul_assoc] }
    have hAutN_ab : IsMulCommutative (MulAut N) := isMulCommutative_mulAut_of_isCyclic
    have hcomm_le : commutator G ≤ conjN.ker := by
      let : CommGroup (MulAut N) := { (inferInstance : Group (MulAut N)) with mul_comm := hAutN_ab.is_comm.comm }
      exact Abelianization.commutator_subset_ker conjN
    -- commutator G is nonsolvable (else G is an extension of abelian G/G' by solvable G', hence solvable)!
    have hG'_ns : ¬ Group.IsSolvable (commutator G) := fun hsolv => hns (by
      have hAb_solv : Group.IsSolvable (Abelianization G) := inferInstance
      exact Group.isSolvable_of_ker_le_range (commutator G).subtype (QuotientGroup.mk' (commutator G))
        (fun x hx => ⟨⟨x, (QuotientGroup.eq_one_iff x).mp hx⟩, rfl⟩))
    obtain ⟨hG'_nc, _⟩ := nonsolvable_has_noncyclic_sylow2_and_odd_prime hFT (commutator G) hG'_ns
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 (commutator G)))
    have hP2_nc : ¬ IsCyclic P2 := hG'_nc P2
    -- Generator y of N has odd prime order r and is centralized by P2!
    obtain ⟨y, hy⟩ := IsCyclic.exists_generator (α := N)
    have hy_ord : orderOf y.1 = r := (orderOf_injective N.subtype Subtype.val_injective y).trans
      ((orderOf_eq_card_of_forall_mem_zpowers hy).trans hNcard)
    have hy_ne1 : y.1 ≠ 1 := fun h1 => hr.ne_one (by rw [h1, orderOf_one] at hy_ord; exact hy_ord.symm)
    have hy_cop2 : Nat.Coprime (orderOf y.1) 2 := by rw [hy_ord]; exact (Nat.coprime_primes hr Nat.prime_two).mpr hr2
    have h2_dvd_G : 2 ∣ Nat.card G := by
      obtain ⟨k, hk⟩ := P2.isPGroup'.exists_card_eq
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0; have : k = 0 := by omega
        rw [this, pow_zero] at hk
        have : Subsingleton P2 := (Nat.card_eq_one_iff_unique.mp hk).1
        exact hP2_nc inferInstance
      exact (dvd_pow_self 2 (by omega)).trans (hk ▸ (Subgroup.card_subgroup_dvd_card (P2 : Subgroup (commutator G))).trans
        (Subgroup.card_subgroup_dvd_card (commutator G)))
    have hloc2 := hasConditionF_tfae_proved.1.mp hF 2 Nat.prime_two h2_dvd_G
    let emb : P2 →* Subgroup.centralizer ({y.1} : Set G) :=
      { toFun := fun a => ⟨a.1.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
          rw [Set.mem_singleton_iff] at hw; subst hw
          have hc := congr_arg Subtype.val (MulEquiv.congr_fun (hcomm_le a.1.2) y)
          change a.1.1 * y.1 * a.1.1⁻¹ = y.1 at hc
          calc y.1 * a.1.1 = (a.1.1 * y.1 * a.1.1⁻¹) * a.1.1 := by rw [hc]
            _ = a.1.1 * y.1 := by group⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
    have hemb_inj : Function.Injective emb := fun a b h =>
      Subtype.ext (Subtype.ext (congr_arg (Subtype.val : Subgroup.centralizer ({y.1} : Set G) → G) h))
    have himg_2 : IsPGroup 2 emb.range := P2.isPGroup'.of_surjective emb.rangeRestrict emb.rangeRestrict_surjective
    obtain ⟨Q2, hQ2⟩ := himg_2.exists_le_sylow
    have hQ2_cyc : IsCyclic Q2 := hloc2 y.1 hy_ne1 hy_cop2 Q2
    have hImg_cyc : IsCyclic emb.range := isCyclic_of_le_thin hQ2 hQ2_cyc
    let eImg : P2 ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict
      ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
    exact hP2_nc (isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective)
  refine ⟨hPart1, fun hRad_ne => ?_⟩
  -- Part 2: F := fittingSubgroup G ≠ ⊥ is a nilpotent group!
  let F := fittingSubgroup G
  have hF_nilp : Group.IsNilpotent F := isNilpotent_fittingSubgroup
  have hF_ne : F ≠ ⊥ := by
    let S := solvableRadical G
    have hS_solv : Group.IsSolvable S := isSolvable_solvableRadical
    have hS_nt : Nontrivial S := by
      by_contra hnt; apply hRad_ne; rw [eq_bot_iff]; intro x hx
      have hss : Subsingleton S := not_nontrivial_iff_subsingleton.mp hnt
      exact congr_arg Subtype.val (hss.elim ⟨x, hx⟩ 1)
    let FS := fittingSubgroup S
    have hFS_ne : FS ≠ ⊥ := by
      intro hb
      have hC := centralizer_fittingSubgroup_le_of_isSolvable hS_solv
      have htop : Subgroup.centralizer (FS : Set S) = ⊤ := by
        rw [eq_top_iff]; intro g _; rw [Subgroup.mem_centralizer_iff]; intro x hx
        change x ∈ FS at hx; rw [hb, Subgroup.mem_bot] at hx; rw [hx]; simp
      have hbot : (⊤ : Subgroup S) = ⊥ := le_bot_iff.mp (hb ▸ htop ▸ hC)
      obtain ⟨x, hx⟩ := exists_ne (1 : S)
      exact hx (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top x))
    let FSG : Subgroup G := FS.map S.subtype
    have hFSG_norm : FSG.Normal := by
      constructor; intro x hx g; rcases hx with ⟨u, hu, rfl⟩
      let φ : MulAut S :=
        { toFun := fun s => ⟨g * s.1 * g⁻¹, (solvableRadical_normal G).conj_mem s.1 s.2 g⟩
          invFun := fun s => ⟨g⁻¹ * s.1 * g, by simpa [mul_assoc] using (solvableRadical_normal G).conj_mem' s.1 s.2 g⟩
          left_inv := fun _ => Subtype.ext (by group)
          right_inv := fun _ => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by
            change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
      have hFS_char : FS.Characteristic := by
        rw [Subgroup.characteristic_iff_map_le]; intro ψ
        have h1 : (FS.map ψ.toMonoidHom).Normal := by
          constructor; intro y hy z; rcases hy with ⟨w, hw, rfl⟩
          refine ⟨ψ.symm z * w * (ψ.symm z)⁻¹, (fittingSubgroup_normal S).conj_mem w hw (ψ.symm z), ?_⟩
          simp [map_mul, map_inv]
        have : Group.IsNilpotent FS := isNilpotent_fittingSubgroup
        have h2 : Group.IsNilpotent (FS.map ψ.toMonoidHom) :=
          Group.nilpotent_of_surjective (FS.equivMapOfInjective ψ.toMonoidHom ψ.injective).toMonoidHom
            (FS.equivMapOfInjective ψ.toMonoidHom ψ.injective).surjective
        exact le_fittingSubgroup h1 h2
      exact ⟨φ u, (Subgroup.characteristic_iff_map_le.mp hFS_char φ) ⟨u, hu, rfl⟩, rfl⟩
    have : Group.IsNilpotent FS := isNilpotent_fittingSubgroup
    have hFSG_nilp : Group.IsNilpotent FSG :=
      Group.nilpotent_of_surjective (FS.equivMapOfInjective S.subtype Subtype.val_injective).toMonoidHom
        (FS.equivMapOfInjective S.subtype Subtype.val_injective).surjective
    have hFSG_le : FSG ≤ F := le_fittingSubgroup hFSG_norm hFSG_nilp
    intro hb; apply hFS_ne; rw [eq_bot_iff]; intro u hu
    have : u.1 ∈ F := hFSG_le ⟨u, hu, rfl⟩
    rw [hb, Subgroup.mem_bot] at this; exact Subtype.ext this
  -- Every prime-order subgroup of cyclic F would be characteristic in F ◁ G, hence normal in G -> no odd prime divides cyclic F!
  -- And if F is noncyclic, by HasConditionF G (direct product of Sylows!), F is an r-group for a single prime r!
  have hF_p : ∃ r : ℕ, r.Prime ∧ IsPGroup r F := by
    by_cases hF_cyc : IsCyclic F
    · -- F is cyclic ≠ ⊥; no odd prime q divides |F| (else unique subgroup of order q is normal in G, contradicting hPart1)!
      refine ⟨2, Nat.prime_two, ?_⟩
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [IsPGroup.iff_card]
      refine ⟨(Nat.card F).factorization 2, ?_⟩
      apply Nat.eq_of_factorization_eq Nat.card_pos.ne' (pow_ne_zero _ (by decide))
      intro q
      by_cases hq2 : q = 2
      · subst hq2; rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      · rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hq2]
        by_cases hq : q.Prime
        · by_contra hne0
          have hqd : q ∣ Nat.card F := (hq.dvd_iff_one_le_factorization Nat.card_pos.ne').mpr (by omega)
          -- The unique subgroup {x ∈ F | x ^ q = 1} has order q and is normal in G!
          let Nq : Subgroup G :=
            { carrier := {x : G | x ∈ F ∧ x ^ q = 1}
              one_mem' := ⟨F.one_mem, one_pow q⟩
              mul_mem' := fun {a b} ⟨haF, haq⟩ ⟨hbF, hbq⟩ => by
                refine ⟨F.mul_mem haF hbF, ?_⟩
                have hc : Commute a b := congr_arg Subtype.val (hF_cyc.isMulCommutative.is_comm.comm ⟨a, haF⟩ ⟨b, hbF⟩)
                rw [hc.mul_pow, haq, hbq, one_mul]
              inv_mem' := fun {a} ⟨haF, haq⟩ => ⟨F.inv_mem haF, by rw [inv_pow, haq, inv_one]⟩ }
          have hNq_norm : Nq.Normal := by
            constructor; intro x ⟨hxF, hxq⟩ g
            exact ⟨(fittingSubgroup_normal G).conj_mem x hxF g, by rw [conj_pow, hxq]; group⟩
          -- Show Nat.card Nq = q (since F is cyclic of order divisible by q)!
          obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := F)
          have hg_ord : orderOf g = Nat.card F := orderOf_eq_card_of_forall_mem_zpowers hg
          rcases hqd with ⟨m, hm⟩
          let y : F := g ^ m
          have hy_ord : orderOf y = q := by
            rw [orderOf_pow, hg_ord, hm, Nat.gcd_eq_right (dvd_mul_left m q)]
            have hm_pos : 0 < m := by
              by_contra h0; push Not at h0; have : m = 0 := by omega
              rw [this, mul_zero] at hm; exact Nat.card_pos.ne' hm
            exact Nat.mul_div_cancel q hm_pos
          have hNq_eq : Nq = (Subgroup.zpowers y).map F.subtype := by
            ext x; simp only [Nq, Subgroup.mem_mk, Subgroup.mem_map]; constructor
            · rintro ⟨hxF, hxq⟩
              refine ⟨⟨x, hxF⟩, ?_, rfl⟩
              obtain ⟨k, hk⟩ := hg ⟨x, hxF⟩
              have hk' : g ^ k = ⟨x, hxF⟩ := hk
              have hgk : g ^ (k * q) = 1 := by
                rw [zpow_mul, hk', zpow_natCast]; exact Subtype.ext (by simpa using hxq)
              have hdvd : (Nat.card F : ℤ) ∣ k * q := by
                rw [← hg_ord]; exact orderOf_dvd_iff_zpow_eq_one.mpr hgk
              rw [hm] at hdvd; push_cast at hdvd
              rcases hdvd with ⟨t, ht⟩
              have hkt : k = m * t := by
                have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
                exact mul_right_cancel₀ hq0 (by linarith)
              refine ⟨t, ?_⟩
              change (g ^ m) ^ t = ⟨x, hxF⟩
              rw [← zpow_natCast, ← zpow_mul, ← hkt]; exact hk
            · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
              refine ⟨(y ^ t).2, ?_⟩
              have hyq : y ^ q = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hy_ord)
              change (y ^ t).1 ^ q = 1
              have : (y ^ t) ^ q = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hyq, one_zpow]
              exact congr_arg Subtype.val this
          have hNq_card : Nat.card Nq = q := by
            rw [hNq_eq, ← Nat.card_congr ((Subgroup.zpowers y).equivMapOfInjective F.subtype Subtype.val_injective).toEquiv,
              Nat.card_zpowers, hy_ord]
          exact hPart1 Nq hNq_norm q hq hq2 hNq_card
        · exact Nat.factorization_eq_zero_of_not_prime _ hq
    · -- F is noncyclic nilpotent -> has a noncyclic Sylow r-subgroup PF; by Condition (F), no q ≠ r divides |F|!
      have hex_nc : ∃ (r : ℕ) (_ : Fact r.Prime) (PF : Sylow r F), ¬ IsCyclic PF := by
        by_contra hall; push Not at hall
        exact hF_cyc (isCyclic_of_nilpotent_sylows_cyclic hF_nilp hall)
      obtain ⟨r, hr_fact, PF, hPF_nc⟩ := hex_nc
      have hr : r.Prime := hr_fact.out
      refine ⟨r, hr, ?_⟩
      rw [IsPGroup.iff_card]
      refine ⟨(Nat.card F).factorization r, ?_⟩
      apply Nat.eq_of_factorization_eq Nat.card_pos.ne' (pow_ne_zero _ hr.ne_zero)
      intro q
      by_cases hqr : q = r
      · subst hqr; rw [hr.factorization_pow, Finsupp.single_eq_same]
      · rw [hr.factorization_pow, Finsupp.single_eq_of_ne hqr]
        by_cases hq : q.Prime
        · by_contra hne0
          have hqd : q ∣ Nat.card F := (hq.dvd_iff_one_le_factorization Nat.card_pos.ne').mpr (by omega)
          have : Fact q.Prime := ⟨hq⟩
          obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card' q hqd
          -- F is nilpotent, so PF and y commute! Embed PF into Sylow r (C_G(y.1)), violating HasConditionF G!
          have hy_ne1 : y.1 ≠ 1 := fun h1 => hq.ne_one (by
            have := (Subgroup.orderOf_coe y).trans hy_ord
            rw [h1, orderOf_one] at this; exact this.symm)
          have hy_cop : Nat.Coprime (orderOf y.1) r := by
            rw [Subgroup.orderOf_coe, hy_ord]
            exact (Nat.coprime_primes hq hr).mpr hqr
          have hr_dvd_G : r ∣ Nat.card G := by
            obtain ⟨k, hk⟩ := PF.isPGroup'.exists_card_eq
            have hk1 : 1 ≤ k := by
              by_contra h0; push Not at h0; have : k = 0 := by omega
              rw [this, pow_zero] at hk
              have : Subsingleton PF := (Nat.card_eq_one_iff_unique.mp hk).1
              exact hPF_nc inferInstance
            exact (dvd_pow_self r (by omega)).trans (hk ▸ (Subgroup.card_subgroup_dvd_card (PF : Subgroup F)).trans
              (Subgroup.card_subgroup_dvd_card F))
          have hloc_r := hasConditionF_tfae_proved.1.mp hF r hr hr_dvd_G
          have hcomm_y : ∀ a : PF, y.1 * a.1.1 = a.1.1 * y.1 := fun a => by
            -- PF and zpowers y are coprime p-subgroups in nilpotent F, so they commute!
            have hyp : IsPGroup q (Subgroup.zpowers y) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy_ord, pow_one])
            obtain ⟨Q, hQ_le⟩ := hyp.exists_le_sylow
            have hPF_norm : (PF : Subgroup F).Normal := sylow_normal_of_isNilpotent_thin hF_nilp PF
            have hQ_norm : (Q : Subgroup F).Normal := sylow_normal_of_isNilpotent_thin hF_nilp Q
            have hbot : (PF : Subgroup F) ⊓ (Q : Subgroup F) = ⊥ := by
              rw [eq_bot_iff]; intro z ⟨hz1, hz2⟩
              obtain ⟨k1, hk1⟩ := PF.isPGroup'.exists_orderOf_eq_pow ⟨z, hz1⟩
              obtain ⟨k2, hk2⟩ := Q.isPGroup'.exists_orderOf_eq_pow ⟨z, hz2⟩
              have ho1 : orderOf z = r ^ k1 := (orderOf_injective (PF : Subgroup F).subtype Subtype.val_injective ⟨z, hz1⟩).trans hk1
              have ho2 : orderOf z = q ^ k2 := (orderOf_injective (Q : Subgroup F).subtype Subtype.val_injective ⟨z, hz2⟩).trans hk2
              have hcop := ((Nat.coprime_primes hr hq).mpr (Ne.symm hqr)).pow k1 k2
              rw [← ho1, ← ho2] at hcop
              exact orderOf_eq_one_iff.mp (Nat.gcd_self (orderOf z) ▸ hcop)
            have hcm : a.1 * y * a.1⁻¹ * y⁻¹ ∈ (PF : Subgroup F) ⊓ (Q : Subgroup F) :=
              ⟨by have h1 := hPF_norm.conj_mem a.1⁻¹ (inv_mem a.2) y
                  have h2 := (PF : Subgroup F).mul_mem a.2 h1
                  change a.1 * y * a.1⁻¹ * y⁻¹ ∈ (PF : Subgroup F); simpa [mul_assoc] using h2,
               (Q : Subgroup F).mul_mem (hQ_norm.conj_mem y (hQ_le (Subgroup.mem_zpowers y)) a.1)
                 (inv_mem (hQ_le (Subgroup.mem_zpowers y)))⟩
            rw [hbot, Subgroup.mem_bot] at hcm
            have h1 : a.1.1 * y.1 * a.1.1⁻¹ * y.1⁻¹ = 1 := congr_arg Subtype.val hcm
            calc y.1 * a.1.1 = (a.1.1 * y.1 * a.1.1⁻¹ * y.1⁻¹)⁻¹ * (a.1.1 * y.1) := by group
              _ = a.1.1 * y.1 := by rw [h1, inv_one, one_mul]
          let emb : PF →* Subgroup.centralizer ({y.1} : Set G) :=
            { toFun := fun a => ⟨a.1.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
                rw [Set.mem_singleton_iff] at hw; subst hw; exact hcomm_y a⟩
              map_one' := Subtype.ext rfl
              map_mul' := fun _ _ => Subtype.ext rfl }
          have hemb_inj : Function.Injective emb := fun a b h =>
            Subtype.ext (Subtype.ext (congr_arg (Subtype.val : Subgroup.centralizer ({y.1} : Set G) → G) h))
          have himg_r : IsPGroup r emb.range := PF.isPGroup'.of_surjective emb.rangeRestrict emb.rangeRestrict_surjective
          obtain ⟨Qr, hQr⟩ := himg_r.exists_le_sylow
          have hQr_cyc : IsCyclic Qr := hloc_r y.1 hy_ne1 hy_cop Qr
          have hImg_cyc : IsCyclic emb.range := isCyclic_of_le_thin hQr hQr_cyc
          let eImg : PF ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict
            ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
          exact hPF_nc (isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective)
        · exact Nat.factorization_eq_zero_of_not_prime _ hq
  obtain ⟨r, hr, hFr⟩ := hF_p
  have : Fact r.Prime := ⟨hr⟩
  refine ⟨r, hr, le_antisymm (le_corePSubgroup (fittingSubgroup_normal G) hFr) ?_⟩
  exact le_fittingSubgroup (corePSubgroup_normal G r) (isPGroup_corePSubgroup r).isNilpotent

/-- **Proposition 4.3(5) / Remark 1.4 Tits exclusion** (given `ATLASThinGroupFacts`):
no almost-simple group with socle `²F_4(2)'` satisfies `(R)`. -/
theorem tits_not_hasPropertyR (hATLAS : ATLASThinGroupFacts)
    {G : Type} [Group G] [Finite G] (S : Subgroup G)
    (hAS : IsAlmostSimpleWithSocle G S) (hTits : IsTitsGroup S) :
    ¬ HasPropertyR G := by
  intro hR
  obtain ⟨P, x₁, x₂, x₃, hx₁, hx₂, hx₃, h12, h13, h23, hc1, hc2, hc3⟩ := hATLAS.2.1.2 G S hAS hTits
  have h2_dvd_G : 2 ∣ Nat.card G :=
    (by decide : 2 ∣ 17971200).trans (hTits.2 ▸ Subgroup.card_subgroup_dvd_card S)
  have hloc2 : HasLocalPropertyR G 2 := (lem_2_1_basics_proved.2.2.mp hR) 2 Nat.prime_two h2_dvd_G
  have hP_nc : ¬ IsCyclic P := by
    intro hPcyc
    have hle : pPart 2 (Nat.card (Subgroup.centralizer ({x₁} : Set G))) ≤ Nat.card P := by
      have h1 : Nat.card P = pPart 2 (Nat.card G) := P.card_eq_multiplicity
      rw [h1]; unfold pPart
      exact Nat.pow_le_pow_right (by decide)
        ((Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
          (Subgroup.card_subgroup_dvd_card _) 2)
    have hexp_eq : Monoid.exponent P = Nat.card P := by
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := P)
      have hd1 : Nat.card P ∣ Monoid.exponent P := by
        rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
        exact orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one g)
      have hd2 : Monoid.exponent P ∣ Nat.card P := by
        rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]; intro y
        let _ : Fintype P := Fintype.ofFinite P
        rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      exact Nat.dvd_antisymm hd2 hd1
    rw [hexp_eq] at hc1
    have hpos : 0 < Nat.card P := Nat.card_pos
    nlinarith
  have hle2 := (lem_2_3_centralizer_proved 2 Nat.prime_two P hP_nc hloc2).1
  -- Show maxCyclicOrder G 2 x ≤ Monoid.exponent P for every 2-element x!
  have hm_le_exp : ∀ x : G, maxCyclicOrder G 2 x ≤ Monoid.exponent P := fun x => by
    unfold maxCyclicOrder
    by_cases hne : {n : ℕ | ∃ (C : Subgroup G) (g : G), IsPGroup 2 C ∧ IsCyclic C ∧ g * x * g⁻¹ ∈ C ∧ Nat.card C = n}.Nonempty
    · apply csSup_le hne
      rintro m ⟨C, _, hCp, hCcyc, _, rfl⟩
      obtain ⟨Q, hQ⟩ := hCp.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q P
      obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := C)
      have hcg : g * c.1 * g⁻¹ ∈ (P : Subgroup G) := by
        rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
        exact ⟨c.1, hQ c.2, rfl⟩
      have hdvd : orderOf (⟨g * c.1 * g⁻¹, hcg⟩ : P) ∣ Monoid.exponent P :=
        orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one _)
      have ho : orderOf (⟨g * c.1 * g⁻¹, hcg⟩ : P) = Nat.card C := by
        have h1 : orderOf (g * c.1 * g⁻¹) = orderOf c.1 :=
          orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective c.1
        rw [← Subgroup.orderOf_coe (⟨g * c.1 * g⁻¹, hcg⟩ : P), h1, Subgroup.orderOf_coe c, orderOf_eq_card_of_forall_mem_zpowers hc]
      rw [ho] at hdvd
      have hexp_pos : 0 < Monoid.exponent P := by
        by_contra h0; push Not at h0
        have heq0 : Monoid.exponent P = 0 := by omega
        have hne : Monoid.exponent P ≠ 0 := Monoid.exponent_ne_zero_of_finite
        exact hne heq0
      exact Nat.le_of_dvd hexp_pos hdvd
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _
  -- Build 3 distinct elements in the set of ConjClasses G with m(x)^2 < |C_G(x)|_2!
  have hmem_class : ∀ (x : G), IsPElement 2 x →
      (Monoid.exponent P) ^ 2 < pPart 2 (Nat.card (Subgroup.centralizer ({x} : Set G))) →
      ∀ y ∈ (ConjClasses.mk x).carrier, IsPElement 2 y ∧
        (maxCyclicOrder G 2 y) ^ 2 < pPart 2 (Nat.card (Subgroup.centralizer ({y} : Set G))) := by
    intro x hx hcx y hy
    have hconj : IsConj x y := (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hy)).symm
    obtain ⟨g, hg⟩ := isConj_iff.mp hconj
    rw [← hg]
    refine ⟨?_, ?_⟩
    · rcases hx with ⟨k, hk⟩
      exact ⟨k, (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x).trans hk⟩
    · have hcent_eq : Nat.card (Subgroup.centralizer ({g * x * g⁻¹} : Set G)) =
          Nat.card (Subgroup.centralizer ({x} : Set G)) := by
        refine Nat.card_congr
          { toFun := fun z => ⟨g⁻¹ * z.1 * g, Subgroup.mem_centralizer_iff.mpr fun w hw => by
              rw [Set.mem_singleton_iff] at hw; subst w
              have hz := Subgroup.mem_centralizer_iff.mp z.2 (g * x * g⁻¹) rfl
              calc x * (g⁻¹ * z.1 * g) = g⁻¹ * ((g * x * g⁻¹) * z.1) * g := by group
                _ = g⁻¹ * (z.1 * (g * x * g⁻¹)) * g := by rw [hz]
                _ = (g⁻¹ * z.1 * g) * x := by group⟩
            invFun := fun z => ⟨g * z.1 * g⁻¹, Subgroup.mem_centralizer_iff.mpr fun w hw => by
              rw [Set.mem_singleton_iff] at hw; subst w
              have hz := Subgroup.mem_centralizer_iff.mp z.2 x rfl
              calc (g * x * g⁻¹) * (g * z.1 * g⁻¹) = g * (x * z.1) * g⁻¹ := by group
                _ = g * (z.1 * x) * g⁻¹ := by rw [hz]
                _ = (g * z.1 * g⁻¹) * (g * x * g⁻¹) := by group⟩
            left_inv := fun _ => Subtype.ext (by group)
            right_inv := fun _ => Subtype.ext (by group) }
      rw [hcent_eq]
      exact lt_of_le_of_lt (Nat.pow_le_pow_left (hm_le_exp _) 2) hcx
  let emb3 : Fin 3 → {c : ConjClasses G // ∀ y ∈ c.carrier, IsPElement 2 y ∧
      (maxCyclicOrder G 2 y) ^ 2 < pPart 2 (Nat.card (Subgroup.centralizer ({y} : Set G)))} :=
    ![⟨ConjClasses.mk x₁, hmem_class x₁ hx₁ hc1⟩,
      ⟨ConjClasses.mk x₂, hmem_class x₂ hx₂ hc2⟩,
      ⟨ConjClasses.mk x₃, hmem_class x₃ hx₃ hc3⟩]
  have hemb3_inj : Function.Injective emb3 := fun i j hij => by
    have hneq : ∀ {a b : G}, (∀ g : G, g * a * g⁻¹ ≠ b) → ConjClasses.mk a ≠ ConjClasses.mk b := fun hab heq => by
      obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
      exact hab g hg
    have h12' : ConjClasses.mk x₁ ≠ ConjClasses.mk x₂ := hneq h12
    have h13' : ConjClasses.mk x₁ ≠ ConjClasses.mk x₃ := hneq h13
    have h23' : ConjClasses.mk x₂ ≠ ConjClasses.mk x₃ := hneq h23
    have hval := congr_arg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp [emb3] at hval <;>
      first | rfl | exact absurd hval h12' | exact absurd hval h13' | exact absurd hval.symm h12' |
        exact absurd hval h23' | exact absurd hval.symm h13' | exact absurd hval.symm h23'
  have hge3 : 3 ≤ Nat.card {c : ConjClasses G // ∀ y ∈ c.carrier, IsPElement 2 y ∧
      (maxCyclicOrder G 2 y) ^ 2 < pPart 2 (Nat.card (Subgroup.centralizer ({y} : Set G)))} := by
    have h1 := Nat.card_le_card_of_injective emb3 hemb3_inj
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  omega

end Rukolaine.Proofs
