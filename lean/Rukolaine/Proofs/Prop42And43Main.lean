/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Defs.ExternalHypotheses
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.PGroupDichotomy
public import Rukolaine.Proofs.ThinAndRadicalBasics
public import Rukolaine.Proofs.Prop42And43Matrix
public import Rukolaine.Proofs.PSL2Classification
public import Rukolaine.Proofs.PSL3Fermat
public import Rukolaine.Proofs.PSL3_3AndPSL3_4
public import Rukolaine.Proofs.PSL3_4Exclusion
public import Rukolaine.Proofs.PSL3Overgroups
public import Rukolaine.Proofs.PSU3Mersenne
public import Rukolaine.Proofs.PSU3Overgroups
public import Rukolaine.Proofs.SuzukiSection4

/-!
# Section 4 Main Assembly: Propositions 4.2, 4.3, `M_11`/`J_1` Sufficiency, and Remark 1.4

This module assembles the Section 4 simple and almost-simple classification outside `PSL_2(q)`:
- `hasPropertyR_M11_proved` and `hasPropertyR_J1_proved` (from `ATLASThinGroupFacts` +
  `hasPropertyR_of_sylow_table`),
- `prop_4_2_thin_F_forward` (exact forward classification of simple `(F)`-groups on Aschbacher's
  thin list) and `prop_4_2_thin_F_reverse_non_tits` (converse for every non-Tits survivor; plus
  `prop_4_2_thin_F_full` given an explicit `IsTitsGroup S → HasConditionF S` hypothesis),
- `prop_4_3_non_psl2_proved` (complete decision for all almost-simple socles outside `PSL_2(q)`),
- `rem_1_4_family_exclusions_proved` (quotient exclusions for Suzuki, Tits, and `PSU_3(q)`).
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical

private lemma isSimpleGroup_of_mulEquiv {A B : Type*} [Group A] [Group B]
    (f : A ≃* B) (hA : IsSimpleGroup A) : IsSimpleGroup B := by
  haveI : Nontrivial A := hA.toNontrivial
  haveI : Nontrivial B := f.injective.nontrivial
  refine ⟨fun K hK => ?_⟩
  haveI : (K.comap f.toMonoidHom).Normal := ⟨fun a ha g => by
    simp only [Subgroup.mem_comap, map_mul, map_inv] at ha ⊢
    exact hK.conj_mem _ ha (f g)⟩
  rcases hA.eq_bot_or_eq_top_of_normal (K.comap f.toMonoidHom) with hb | ht
  · left; rw [eq_bot_iff]; intro b hbK
    have h1 : f.symm b ∈ K.comap f.toMonoidHom := by simp [Subgroup.mem_comap, hbK]
    rw [hb, Subgroup.mem_bot] at h1
    rw [← f.apply_symm_apply b, h1, map_one]; exact Subgroup.one_mem _
  · right; rw [eq_top_iff]; intro b _
    have h1 : f.symm b ∈ K.comap f.toMonoidHom := by rw [ht]; trivial
    simpa [Subgroup.mem_comap] using h1

/-- Transport `IsSimpleGroup` across a `MulEquiv` (exported in `_root_.MulEquiv` for Section 4–5). -/
theorem _root_.MulEquiv.isSimpleGroup_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsSimpleGroup G ↔ IsSimpleGroup H :=
  ⟨isSimpleGroup_of_mulEquiv e, isSimpleGroup_of_mulEquiv e.symm⟩

namespace Rukolaine.Proofs

/-! ## Helper: Transporting `HasConditionF` across `≃*` -/

theorem hasConditionF_of_mulEquiv {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (e : G ≃* H) (hH : HasConditionF H) : HasConditionF G := by
  rw [hasConditionF_tfae_proved.1] at hH ⊢
  intro p hp hpG x hx_ne1 hx_cop Q
  haveI : Fact p.Prime := ⟨hp⟩
  have hpH : p ∣ Nat.card H := by rwa [← Nat.card_congr e.toEquiv]
  have hex_ne1 : e x ≠ 1 := fun h => hx_ne1 (e.injective (h.trans (map_one e).symm))
  have hex_cop : Nat.Coprime (orderOf (e x)) p := by
    have ho : orderOf (e x) = orderOf x := orderOf_injective e.toMonoidHom e.injective x
    rwa [ho]
  let eC : Subgroup.centralizer ({x} : Set G) ≃* Subgroup.centralizer ({e x} : Set H) :=
    { toFun := fun g => ⟨e g.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
        rw [Set.mem_singleton_iff] at hw; rw [hw]
        rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp g.2 x rfl]⟩
      invFun := fun g => ⟨e.symm g.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
        rw [Set.mem_singleton_iff] at hw; rw [hw]
        apply e.injective; rw [map_mul, map_mul, e.apply_symm_apply]
        exact Subgroup.mem_centralizer_iff.mp g.2 (e x) rfl⟩
      left_inv := fun g => Subtype.ext (e.symm_apply_apply g.1)
      right_inv := fun g => Subtype.ext (e.apply_symm_apply g.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul e _ _) }
  have hQ_p : IsPGroup p ((Q : Subgroup _).map eC.toMonoidHom) :=
    Q.isPGroup'.of_surjective (Q.equivMapOfInjective eC.toMonoidHom eC.injective).toMonoidHom
      (Q.equivMapOfInjective eC.toMonoidHom eC.injective).surjective
  obtain ⟨Q', hQ'⟩ := hQ_p.exists_le_sylow
  have hQ'_cyc : IsCyclic Q' := hH p hp hpH (e x) hex_ne1 hex_cop Q'
  haveI : IsCyclic Q' := hQ'_cyc
  let emb : Q →* Q' :=
    { toFun := fun g => ⟨eC g.1, hQ' ⟨g.1, g.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one eC)
      map_mul' := fun _ _ => Subtype.ext (map_mul eC _ _) }
  have hemb_inj : Function.Injective emb := fun a b h =>
    Subtype.ext (eC.injective (congr_arg Subtype.val h))
  let eImg := MulEquiv.ofBijective emb.rangeRestrict
    ⟨fun a b h => hemb_inj (congr_arg (Subtype.val : emb.range → Q') h), emb.rangeRestrict_surjective⟩
  haveI : IsCyclic emb.range := inferInstance
  exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective

/-! ## Sufficiency for `M_11` and `J_1` -/

/-- `M_{11}` satisfies Property `(R)` (from `ATLASThinGroupFacts` + unified Table-2 sufficiency). -/
theorem hasPropertyR_M11_proved (hATLAS : ATLASThinGroupFacts) :
    HasPropertyR M11Group := by
  have hM := hATLAS.2.2.1
  have hF : HasConditionF M11Group := hM.2.2.2.1
  have hSD : ∀ P : Sylow 2 M11Group, Nonempty (P ≃* SemidihedralGroup 4 (by decide)) :=
    hM.2.2.2.2.2.1
  have hSyl3 : ∀ P : Sylow 3 M11Group,
      Nonempty (P ≃* Multiplicative (Fin 2 → ZMod 3)) ∧
      ActionTransitiveOnPuncturedDual (normalizerConjAction (P : Subgroup M11Group)) :=
    hM.2.2.2.2.2.2.1
  have hOther : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ P : Sylow p M11Group, IsCyclic P :=
    hM.2.2.2.2.2.2.2
  apply hasPropertyR_of_sylow_table hF
  intro p hp _hdvd P
  by_cases hp2 : p = 2
  · subst hp2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨4, le_refl 4, hSD P⟩)⟩)))
  · by_cases hp3 : p = 3
    · subst hp3
      obtain ⟨e3, hTrans3⟩ := hSyl3 P
      have hLine3 : ActionPuncturedLineStable 3 (normalizerConjAction (P : Subgroup M11Group)) := by
        intro μ hμ k
        let μk : LinearChar P := μ ^ k.val.val
        have hμk_ne : μk ≠ 1 := by
          intro h1
          have hμ3 : ∀ x : P, μ x ^ 3 = 1 := fun x => by
            obtain ⟨e⟩ := e3
            have hx3 : x ^ 3 = 1 := e.injective (by
              rw [map_pow, map_one]; apply Multiplicative.toAdd.injective
              ext i; simp only [toAdd_pow, toAdd_one, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
              have h3 : ((3 : ℕ) : ZMod 3) = 0 := rfl; rw [h3, zero_mul])
            rw [← map_pow, hx3, map_one]
          have hk_cases : k.val.val = 1 ∨ k.val.val = 2 := by
            have hlt := k.val.val_lt
            have hne0 : k.val.val ≠ 0 := fun h0 => k.ne_zero (ZMod.val_injective 3 (by rw [h0, ZMod.val_zero]))
            omega
          apply hμ; apply MonoidHom.ext; intro x
          have hkx : μ x ^ k.val.val = 1 := DFunLike.congr_fun h1 x
          rcases hk_cases with hk1 | hk2
          · rw [hk1, pow_one] at hkx; change μ x = 1; exact hkx
          · rw [hk2] at hkx
            have h3 := hμ3 x
            rw [pow_succ, hkx, one_mul] at h3
            change μ x = 1; exact h3
        obtain ⟨h, hh⟩ := hTrans3 μ μk hμ hμk_ne
        exact ⟨h, hh⟩
      exact Or.inr (Or.inl ⟨e3, hLine3⟩)
    · exact Or.inl (hOther p hp hp2 hp3 P)

/-- `J_1` satisfies Property `(R)` (from `ATLASThinGroupFacts` + unified Table-2 sufficiency). -/
theorem hasPropertyR_J1_proved (hATLAS : ATLASThinGroupFacts) :
    HasPropertyR J1Group := by
  have hJ := hATLAS.2.2.2.1
  have hF : HasConditionF J1Group := hJ.2.2.2.1
  have hSyl2 : ∀ P : Sylow 2 J1Group,
      Nonempty (P ≃* Multiplicative (Fin 3 → ZMod 2)) ∧
      ActionTransitiveOnPuncturedDual (normalizerConjAction (P : Subgroup J1Group)) :=
    hJ.2.2.2.2.2.1
  have hOdd : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ P : Sylow p J1Group, IsCyclic P :=
    hJ.2.2.2.2.2.2.1
  apply hasPropertyR_of_sylow_table hF
  intro p hp _hdvd P
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨e2, hTrans2⟩ := hSyl2 P
    exact Or.inr (Or.inr (Or.inl ⟨3, by decide, e2, hTrans2⟩))
  · exact Or.inl (hOdd p hp hp2 P)

/-! ## Proposition 4.2: Simple Survivors of Condition `(F)` -/

/-- **Proposition 4.2 (forward direction)**: every nonabelian simple `(F)`-group belongs to
Aschbacher's thin list, and every `(F)`-group on Aschbacher's list lies in `InSimpleConditionFList`. -/
theorem prop_4_2_thin_F_forward
    (hAsch : AschbacherThinTheorem) (hATLAS : ATLASThinGroupFacts)
    (S : Type) [Group S] [Finite S] (hSimp : IsSimpleGroup S) (hns : ¬ Group.IsSolvable S) :
    (HasConditionF S → InAschbacherThinList S) ∧
    (InAschbacherThinList S → HasConditionF S → InSimpleConditionFList S) := by
  constructor
  · intro hF
    exact hAsch S hSimp hns (lem_4_1_thin_part2_proved hF)
  · intro hThin hF
    rcases hThin with
      ⟨p, f, hpF, hf1, hq4, ⟨e⟩⟩ |
      ⟨p, a, b, hpF, hp2, hb1, hpEq, ⟨e⟩⟩ |
      ⟨p, a, b, hpF, hp2, hb1, hpEq, ⟨e⟩⟩ |
      he |
      ⟨f, hf2, ⟨e⟩⟩ |
      ⟨m, hm1, ⟨e⟩⟩ |
      hTits |
      hTri |
      he |
      he
    · exact Or.inl ⟨p, f, hpF, hf1, hq4, ⟨e⟩⟩
    · have hb_cases : b = 0 ∨ b = 1 := by omega
      rcases hb_cases with rfl | rfl
      · simp only [pow_zero, mul_one] at hpEq
        exact Or.inr (Or.inl ⟨p, a, hpF, hp2, hpEq, ⟨e⟩⟩)
      · exfalso
        have h3dvd : 3 ∣ p - 1 := by rw [hpEq, pow_one]; exact dvd_mul_left 3 (2 ^ a)
        exact not_hasConditionF_PSL3_of_three_dvd p hp2 h3dvd (hasConditionF_of_mulEquiv e.symm hF)
    · have hb_cases : b = 0 ∨ b = 1 := by omega
      rcases hb_cases with rfl | rfl
      · simp only [pow_zero, mul_one] at hpEq
        exact Or.inr (Or.inr (Or.inl ⟨p, a, hpF, hp2, hpEq, ⟨e⟩⟩))
      · exfalso
        have h3dvd : 3 ∣ p + 1 := by rw [hpEq, pow_one]; exact dvd_mul_left 3 (2 ^ a)
        exact not_hasConditionF_PSU3_of_three_dvd p hp2 h3dvd (hasConditionF_of_mulEquiv e.symm hF)
    · exact Or.inr (Or.inr (Or.inr (Or.inl he)))
    · exfalso
      exact not_hasConditionF_PSU3_even f hf2 (hasConditionF_of_mulEquiv e.symm hF)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm1, ⟨e⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hTits)))))
    · exact absurd hF (hATLAS.1 S hTri)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he))))))

/-- **Proposition 4.2 (reverse direction for all non-Tits survivors)**: every non-Tits group
in `InSimpleConditionFList` satisfies Condition `(F)`. -/
theorem prop_4_2_thin_F_reverse_non_tits
    (hATLAS : ATLASThinGroupFacts)
    (S : Type) [Group S] [Finite S]
    (hList : InSimpleConditionFList S) (hNotTits : ¬ IsTitsGroup S) :
    HasConditionF S := by
  rcases hList with
    ⟨p, f, hpF, hf1, _hq4, ⟨e⟩⟩ |
    ⟨p, a, hpF, hp2, hpEq, ⟨e⟩⟩ |
    ⟨p, a, hpF, hp2, hpEq, ⟨e⟩⟩ |
    he |
    ⟨m, hm1, ⟨e⟩⟩ |
    hTits |
    he |
    he
  · haveI : NeZero f := ⟨by omega⟩
    exact hasConditionF_of_mulEquiv e (psl2_hasConditionF_and_odd_sylow (GaloisField p f) p).1
  · exact hasConditionF_of_mulEquiv e (hasConditionF_PSL3_fermat p a hp2 hpEq)
  · exact hasConditionF_of_mulEquiv e (hasConditionF_PSU3_mersenne p a hp2 hpEq)
  · obtain ⟨e⟩ := he; exact hasConditionF_of_mulEquiv e hasConditionF_PSL3_4
  · exact hasConditionF_of_mulEquiv e (hasConditionF_Suzuki m hm1)
  · exact absurd hTits hNotTits
  · obtain ⟨e⟩ := he; exact hasConditionF_of_mulEquiv e hATLAS.2.2.1.2.2.2.1
  · obtain ⟨e⟩ := he; exact hasConditionF_of_mulEquiv e hATLAS.2.2.2.1.2.2.2.1

/-- **Proposition 4.2 (full iff, given `IsTitsGroup S → HasConditionF S`)**. -/
theorem prop_4_2_thin_F_full
    (hAsch : AschbacherThinTheorem) (hATLAS : ATLASThinGroupFacts)
    (hTitsF : ∀ (T : Type) [Group T] [Finite T], IsTitsGroup T → HasConditionF T)
    (S : Type) [Group S] [Finite S] (hSimp : IsSimpleGroup S) (hns : ¬ Group.IsSolvable S) :
    (HasConditionF S → InAschbacherThinList S) ∧
    (InAschbacherThinList S → (HasConditionF S ↔ InSimpleConditionFList S)) := by
  obtain ⟨h1, h2⟩ := prop_4_2_thin_F_forward hAsch hATLAS S hSimp hns
  refine ⟨h1, fun hThin => ⟨h2 hThin, fun hList => ?_⟩⟩
  by_cases hT : IsTitsGroup S
  · exact hTitsF S hT
  · exact prop_4_2_thin_F_reverse_non_tits hATLAS S hList hT

/-- **Proposition 4.2** (exact signature of `Rukolaine.Paper.prop_4_2_thin_F`). -/
theorem prop_4_2_thin_F_proved
    (hAsch : AschbacherThinTheorem) (hATLAS : ATLASThinGroupFacts)
    (S : Type) [Group S] [Finite S] (hSimp : IsSimpleGroup S) (hns : ¬ Group.IsSolvable S) :
    (HasConditionF S → InAschbacherThinList S) ∧
    (InAschbacherThinList S → (HasConditionF S ↔ InSimpleConditionFList S)) :=
  prop_4_2_thin_F_full hAsch hATLAS hATLAS.2.1.1 S hSimp hns

/-! ## Proposition 4.3: Complete Decision for Almost-Simple Socles Outside `PSL_2(q)` -/

/-- **Proposition 4.3** (exact signature of `Rukolaine.Paper.prop_4_3_non_psl2`). -/
theorem prop_4_3_non_psl2_proved
    (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (S : Subgroup G)
    (hAS : IsAlmostSimpleWithSocle G S)
    (hF : InSimpleConditionFList S)
    (hNotPSL2 : ¬ ∃ (p f : ℕ) (_ : Fact p.Prime), 1 ≤ f ∧ 4 ≤ p ^ f ∧
      Nonempty (S ≃* PSL(2, GaloisField p f))) :
    HasPropertyR G ↔
      Nonempty (G ≃* PSL(3, ZMod 3)) ∨
      Nonempty (G ≃* M11Group) ∨
      Nonempty (G ≃* J1Group) := by
  constructor
  · intro hR
    rcases hF with
      ⟨p, f, hpF, hf1, hq4, ⟨eS⟩⟩ |
      ⟨p, a, hpF, hp2, hpEq, ⟨eS⟩⟩ |
      ⟨p, a, hpF, hp2, hpEq, ⟨eS⟩⟩ |
      heS |
      ⟨m, hm1, ⟨eS⟩⟩ |
      hTits |
      heS |
      heS
    · exact absurd ⟨p, f, hpF, hf1, hq4, ⟨eS⟩⟩ hNotPSL2
    · by_cases hStop : S = ⊤
      · have eG : G ≃* PSL(3, ZMod p) :=
          ((MulEquiv.subgroupCongr hStop).trans Subgroup.topEquiv).symm.trans eS
        have hp_prime : p.Prime := Fact.out
        have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
        by_cases ha2 : 2 ≤ a
        · exact absurd (hasPropertyR_of_mulEquiv eG.symm hR)
            (not_hasPropertyR_PSL3_fermat p a ha2 hpEq)
        · have ha_cases : a = 0 ∨ a = 1 := by omega
          rcases ha_cases with rfl | rfl
          · omega
          · have hp_eq3 : p = 3 := by omega
            subst hp_eq3
            exact Or.inl ⟨eG⟩
      · exact absurd hR (not_hasPropertyR_PSL3_fermat_overgroup p a hp2 hpEq G S hAS eS hStop)
    · exact absurd hR (not_hasPropertyR_PSU3_mersenne_overgroup p a hp2 hpEq G S hAS eS)
    · exact absurd hR (not_hasPropertyR_PSL3_4_overgroup G S hAS heS)
    · exact absurd hR (not_hasPropertyR_Suzuki_overgroup m hm1 G S hAS eS)
    · exact absurd hR (tits_not_hasPropertyR hATLAS S hAS hTits)
    · obtain ⟨eS⟩ := heS
      have hStop : S = ⊤ := hATLAS.2.2.1.2.2.2.2.1 G S hAS ⟨eS⟩
      have eG : G ≃* M11Group :=
        ((MulEquiv.subgroupCongr hStop).trans Subgroup.topEquiv).symm.trans eS
      exact Or.inr (Or.inl ⟨eG⟩)
    · obtain ⟨eS⟩ := heS
      have hStop : S = ⊤ := hATLAS.2.2.2.1.2.2.2.2.1 G S hAS ⟨eS⟩
      have eG : G ≃* J1Group :=
        ((MulEquiv.subgroupCongr hStop).trans Subgroup.topEquiv).symm.trans eS
      exact Or.inr (Or.inr ⟨eG⟩)
  · rintro (he | he | he)
    · obtain ⟨e⟩ := he; exact hasPropertyR_of_mulEquiv e hasPropertyR_PSL3_3
    · obtain ⟨e⟩ := he; exact hasPropertyR_of_mulEquiv e (hasPropertyR_M11_proved hATLAS)
    · obtain ⟨e⟩ := he; exact hasPropertyR_of_mulEquiv e (hasPropertyR_J1_proved hATLAS)

/-! ## Remark 1.4: Excluded Nonsolvable Families and Quotients -/

/-- **Remark 1.4 (excluded nonsolvable families)** (exact signature of
`Rukolaine.Paper.rem_1_4_family_exclusions`). -/
theorem rem_1_4_family_exclusions_proved
    (hATLAS : ATLASThinGroupFacts)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    ((∃ m : ℕ, 1 ≤ m ∧ Nonempty ((G ⧸ N) ≃* SuzukiGroup m)) ∨
     IsTitsGroup (G ⧸ N) ∨
     (∃ (p f : ℕ) (_ : Fact p.Prime), 1 ≤ f ∧ 3 ≤ p ^ f ∧ Nonempty ((G ⧸ N) ≃* PSU3 p f))) →
    ¬ HasPropertyR G := by
  intro hQ hR
  have hRQ : HasPropertyR (G ⧸ N) := lem_2_1_basics_proved.1 N hR
  rcases hQ with ⟨m, hm, ⟨e⟩⟩ | hTits | ⟨p, f, hpF, hf1, hq3, ⟨e⟩⟩
  · exact not_hasPropertyR_Suzuki m hm (hasPropertyR_of_mulEquiv e.symm hRQ)
  · -- Construct `IsAlmostSimpleWithSocle (G ⧸ N) ⊤` from `IsTitsGroup (G ⧸ N)`.
    have hSimpQ : IsSimpleGroup (G ⧸ N) := hTits.1
    have hCardQ : Nat.card (G ⧸ N) = 17971200 := hTits.2
    have hnsQ : ¬ Group.IsSolvable (G ⧸ N) := by
      intro hSolv
      have hcomm : commutator (G ⧸ N) = ⊥ ∨ commutator (G ⧸ N) = ⊤ :=
        hSimpQ.eq_bot_or_eq_top_of_normal (commutator (G ⧸ N))
      rcases hcomm with hbot | htop
      · -- Abelian simple group has prime order, impossible since 17971200 is composite!
        have hAb : IsMulCommutative (G ⧸ N) := ⟨⟨fun a b => by
          have hc : a * b * a⁻¹ * b⁻¹ ∈ commutator (G ⧸ N) := Subgroup.subset_closure ⟨a, trivial, b, trivial, rfl⟩
          rw [hbot, Subgroup.mem_bot] at hc
          calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
            _ = b * a := by rw [hc, one_mul]⟩⟩
        letI : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
        have h2 : 2 ∣ Fintype.card (G ⧸ N) := by rw [← Nat.card_eq_fintype_card, hCardQ]; decide
        haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 2 h2
        let H : Subgroup (G ⧸ N) := Subgroup.zpowers x
        haveI : H.Normal := ⟨fun y hy g => by
          have : g * y * g⁻¹ = y := by rw [hAb.is_comm.comm g y]; group
          rwa [this]⟩
        rcases hSimpQ.eq_bot_or_eq_top_of_normal H with hHbot | hHtop
        · have hx1 : x = 1 := (Subgroup.mem_bot.mp (hHbot ▸ Subgroup.mem_zpowers x))
          rw [hx1, orderOf_one] at hx; exact (by decide : 1 ≠ 2) hx
        · have hcardH : Nat.card H = 2 := by rw [Nat.card_zpowers, hx]
          rw [hHtop, Subgroup.card_top, hCardQ] at hcardH
          exact (by decide : 17971200 ≠ 2) hcardH
      · -- Solvable group cannot be perfect (`commutator = ⊤`) unless trivial!
        have hder : ∀ k : ℕ, derivedSeries (G ⧸ N) k = ⊤ := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [derivedSeries_succ, ih]; exact htop
        obtain ⟨n, hn⟩ := hSolv.solvable
        have htop_bot : (⊤ : Subgroup (G ⧸ N)) = ⊥ := (hder n).symm.trans hn
        have h1 : Nat.card (G ⧸ N) = 1 := by
          rw [← Subgroup.card_top, htop_bot, Subgroup.card_bot]
        omega
    have hZbot : Subgroup.centralizer ((⊤ : Subgroup (G ⧸ N)) : Set (G ⧸ N)) = ⊥ := by
      haveI : (Subgroup.centralizer ((⊤ : Subgroup (G ⧸ N)) : Set (G ⧸ N))).Normal :=
        Subgroup.normal_centralizer
      rcases hSimpQ.eq_bot_or_eq_top_of_normal
          (Subgroup.centralizer ((⊤ : Subgroup (G ⧸ N)) : Set (G ⧸ N))) with hbot | htop
      · exact hbot
      · exfalso; apply hnsQ
        letI : CommGroup (G ⧸ N) :=
          { (inferInstance : Group (G ⧸ N)) with
            mul_comm := fun a b => by
              have ha : a ∈ Subgroup.centralizer ((⊤ : Subgroup (G ⧸ N)) : Set (G ⧸ N)) :=
                htop.symm ▸ Subgroup.mem_top a
              exact (Subgroup.mem_centralizer_iff.mp ha b trivial).symm }
        infer_instance
    have hSimpTop : IsSimpleGroup (⊤ : Subgroup (G ⧸ N)) :=
      Subgroup.topEquiv.isSimpleGroup_iff.mpr hSimpQ
    have hnsTop : ¬ Group.IsSolvable (⊤ : Subgroup (G ⧸ N)) := fun h => by
      haveI : Group.IsSolvable (⊤ : Subgroup (G ⧸ N)) := h
      exact hnsQ (Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := G ⧸ N)).toMonoidHom)
        (Subgroup.topEquiv (G := G ⧸ N)).surjective)
    have hTitsTop : IsTitsGroup (⊤ : Subgroup (G ⧸ N)) :=
      ⟨hSimpTop, by rw [Nat.card_congr Subgroup.topEquiv.toEquiv]; exact hCardQ⟩
    have hAS : IsAlmostSimpleWithSocle (G ⧸ N) ⊤ :=
      ⟨inferInstance, hSimpTop, hnsTop, hZbot⟩
    exact tits_not_hasPropertyR hATLAS ⊤ hAS hTitsTop hRQ
  · exact not_hasPropertyR_PSU3_all p f hf1 hq3 (hasPropertyR_of_mulEquiv e.symm hRQ)

end Rukolaine.Proofs
