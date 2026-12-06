/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Defs.ExternalHypotheses
public import Rukolaine.Proofs.CentralizerInertia
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.ThinAndRadicalBasics
public import Rukolaine.Proofs.SL2Sufficiency
public import Rukolaine.Proofs.F11Frobenius
public import Rukolaine.Proofs.PSL3_3AndPSL3_4
public import Rukolaine.Proofs.PSL3Overgroups
public import Rukolaine.Proofs.Prop42And43Main
public import Rukolaine.Proofs.PSL2Analysis
public import Rukolaine.Proofs.PSL2AutBridge
public import Rukolaine.Proofs.Section5Central
public import Rukolaine.Proofs.Section5OddModule
public import Rukolaine.Proofs.Section5Split
public import Rukolaine.Proofs.Section5Noncentral

/-!
# Section 5.5 & Theorem 1.3: Closing the Final Frattini Layer (Theorem 5.8 & Theorem 1.3)

This module proves:
- `thm_5_8_frattini_layer_proved` (Theorem 5.8): every nonsolvable Rukolaine group with
  `Sol(G) ≠ 1` is isomorphic to `SL_2(p)` (`p ≥ 5` prime), `2^- · PGL_2(p)` (`p ≥ 5` prime),
  or `𝔽_{11}^2 ⋊ SL_2(5)`.
- `thm_1_3_nonsolvable_proved` (Theorem 1.3): complete classification of all finite nonsolvable
  Rukolaine groups via `NonsolvableRukolaineTag`, together with the exact partition into
  (1) simple, (2) proper almost-simple, and (3) nontrivial solvable radical.
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical BigOperators

namespace Rukolaine.Proofs

section Section5MainHelpers

private lemma isSolvable_of_comm_m {G : Type*} [Group G] [IsMulCommutative G] : Group.IsSolvable G := by
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  exact inferInstance

private lemma card_PSL2_field (K : Type*) [Field K] [Finite K] (p : ℕ) [CharP K p] [Fact p.Prime] :
    Nat.card (PSL(2, K)) = Nat.card K * ((Nat.card K) ^ 2 - 1) / Nat.gcd 2 (Nat.card K - 1) :=
  card_PSL2_field_nc K p

lemma card_F11SqSL2_5 : Nat.card F11SqSL2_5 = 14520 := by
  let eP : F11SqSL2_5 ≃ Multiplicative (Fin 2 → ZMod 11) × SL2_5_in_SL2_11 :=
    { toFun := fun x => (x.left, x.right), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun _ => SemidirectProduct.ext rfl rfl, right_inv := fun _ => Prod.ext rfl rfl }
  rw [Nat.card_congr eP, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_pi,
    card_and_free_trans_SL2_5_in_SL2_11.1]; simp [Nat.card_zmod]

/-- Every nontrivial normal subgroup `N ◁ G` of a finite group contains a minimal normal
subgroup `V` of `G`. -/
private lemma exists_minimalNormal_le {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) :
    ∃ V : Subgroup G, V ≤ N ∧ IsMinimalNormal V := by
  classical
  let P : ℕ → Prop := fun k => ∃ V : Subgroup G, V.Normal ∧ V ≠ ⊥ ∧ V ≤ N ∧ Nat.card V = k
  have hex : ∃ k, P k := ⟨Nat.card N, N, inferInstance, hN, le_rfl, rfl⟩
  let k0 := Nat.find hex
  obtain ⟨V, hV_norm, hV_ne, hV_le, hV_card⟩ := Nat.find_spec hex
  refine ⟨V, hV_le, hV_norm, hV_ne, fun M hM_norm hM_le => ?_⟩
  by_cases hM_bot : M = ⊥
  · exact Or.inl hM_bot
  · right
    have hM_card_le : Nat.card M ≤ Nat.card V := Nat.card_le_card_of_injective
      (Subgroup.inclusion hM_le) (Subgroup.inclusion_injective hM_le)
    have hM_card_ge : k0 ≤ Nat.card M := Nat.find_min' hex ⟨M, hM_norm, hM_bot, hM_le.trans hV_le, rfl⟩
    exact Subgroup.eq_of_le_of_card_ge hM_le (by omega)

/-- Any minimal normal `r`-subgroup `V` of a finite group `G` is elementary abelian:
commutative and of exponent `r`. -/
private lemma minNormal_pgroup_elem_abelian {G : Type*} [Group G] [Finite G]
    {r : ℕ} (hr : r.Prime) {V : Subgroup G} (hVmin : IsMinimalNormal V) (hVp : IsPGroup r V) :
    IsMulCommutative V ∧ ∀ v : V, v ^ r = 1 := by
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : V.Normal := hVmin.1
  -- 1. Z(V) is characteristic in V, hence normal in G, and nontrivial (nontrivial r-group); hence Z(V) = V!
  let ZV : Subgroup G := (Subgroup.center V).map V.subtype
  have hZV_le : ZV ≤ V := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hZV_norm : ZV.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rcases hx with ⟨v, hv, rfl⟩
    refine ⟨⟨g * v.1 * g⁻¹, hVmin.1.conj_mem v.1 v.2 g⟩, ?_, rfl⟩
    change _ ∈ Subgroup.center V
    rw [Subgroup.mem_center_iff]; intro w
    have hw' : g⁻¹ * w.1 * g ∈ V := by simpa [mul_assoc] using hVmin.1.conj_mem' w.1 w.2 g
    have hc := congr_arg Subtype.val ((Subgroup.mem_center_iff.mp hv) ⟨g⁻¹ * w.1 * g, hw'⟩)
    change (g⁻¹ * w.1 * g) * v.1 = v.1 * (g⁻¹ * w.1 * g) at hc
    apply Subtype.ext; change w.1 * (g * v.1 * g⁻¹) = (g * v.1 * g⁻¹) * w.1
    calc w.1 * (g * v.1 * g⁻¹) = g * ((g⁻¹ * w.1 * g) * v.1) * g⁻¹ := by group
      _ = g * (v.1 * (g⁻¹ * w.1 * g)) * g⁻¹ := by rw [hc]
      _ = (g * v.1 * g⁻¹) * w.1 := by group
  have hZV_ne : ZV ≠ ⊥ := by
    haveI : Nontrivial V := V.nontrivial_iff_ne_bot.mpr hVmin.2.1
    have hZ_nt : Nontrivial (Subgroup.center V) := hVp.center_nontrivial
    obtain ⟨z, hz_ne1⟩ := exists_ne (1 : Subgroup.center V)
    intro hbot
    have hmem : z.1.1 ∈ ZV := ⟨z.1, z.2, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hz_ne1 (Subtype.ext (Subtype.ext hmem))
  have hZV_eq : ZV = V := (hVmin.2.2 ZV hZV_norm hZV_le).resolve_left hZV_ne
  have hVab : IsMulCommutative V := ⟨⟨fun a b => by
    have ha : a.1 ∈ ZV := by rw [hZV_eq]; exact a.2
    rcases ha with ⟨v, hv, hva⟩
    have hv_eq : v = a := Subtype.ext hva
    rw [hv_eq] at hv
    exact ((Subgroup.mem_center_iff.mp hv) b).symm⟩⟩
  -- 2. Ω_1(V) := {v ∈ V | v^r = 1} is normal in G and nontrivial (by Cauchy); hence Ω_1(V) = V!
  let Ω1 : Subgroup G :=
    { carrier := {x : G | x ∈ V ∧ x ^ r = 1}
      one_mem' := ⟨V.one_mem, one_pow r⟩
      mul_mem' := fun {a b} ⟨haV, har⟩ ⟨hbV, hbr⟩ => ⟨V.mul_mem haV hbV, by
        have hc : Commute a b := congr_arg Subtype.val ((IsMulCommutative.is_comm (M := V)).comm ⟨a, haV⟩ ⟨b, hbV⟩)
        rw [hc.mul_pow, har, hbr, one_mul]⟩
      inv_mem' := fun {a} ⟨haV, har⟩ => ⟨V.inv_mem haV, by rw [inv_pow, har, inv_one]⟩ }
  have hΩ1_le : Ω1 ≤ V := fun _ h => h.1
  have hΩ1_norm : Ω1.Normal := ⟨fun x ⟨hxV, hxr⟩ g => ⟨hVmin.1.conj_mem x hxV g, by rw [conj_pow, hxr]; group⟩⟩
  have hΩ1_ne : Ω1 ≠ ⊥ := by
    obtain ⟨k, hk⟩ := hVp.exists_card_eq
    have hk1 : 1 ≤ k := by
      by_contra h0; push Not at h0; have : k = 0 := by omega
      rw [this, pow_zero] at hk; exact hVmin.2.1 (Subgroup.card_eq_one.mp hk)
    have hr_dvd : r ∣ Nat.card V := by rw [hk]; exact dvd_pow_self r (by omega)
    obtain ⟨v, hv_ord⟩ := exists_prime_orderOf_dvd_natCard r hr_dvd
    intro hbot
    have hv_mem : v.1 ∈ Ω1 := ⟨v.2, by
      have hpow : v ^ r = 1 := by rw [← hv_ord]; exact pow_orderOf_eq_one v
      exact congr_arg Subtype.val hpow⟩
    rw [hbot, Subgroup.mem_bot] at hv_mem
    have : v = 1 := Subtype.ext hv_mem
    rw [this, orderOf_one] at hv_ord
    exact hr.ne_one hv_ord.symm
  have hΩ1_eq : Ω1 = V := (hVmin.2.2 Ω1 hΩ1_norm hΩ1_le).resolve_left hΩ1_ne
  refine ⟨hVab, fun v => Subtype.ext ?_⟩
  rw [Subgroup.coe_pow]
  have h : v.1 ∈ Ω1 := by rw [hΩ1_eq]; exact v.2
  exact h.2

/-- In any almost-simple group `G`, `solvableRadical G = ⊥`. -/
lemma solvableRadical_eq_bot_of_isAlmostSimple {G : Type*} [Group G] [Finite G]
    (hAS : IsAlmostSimple G) : solvableRadical G = ⊥ := by
  obtain ⟨S, hS_norm, hS_simp, hS_ns, hS_cent⟩ := hAS
  have hR_norm : (solvableRadical G).Normal := inferInstance
  have hR_solv : Group.IsSolvable (solvableRadical G) := isSolvable_solvableRadical
  -- (Sol(G) ⊓ S) ◁ S is solvable, so Sol(G) ⊓ S = ⊥ (else = S, making S solvable!)
  have hinf_norm : ((solvableRadical G ⊓ S).subgroupOf S).Normal := Subgroup.normal_subgroupOf
  have hinf_bot : solvableRadical G ⊓ S = ⊥ := by
    rcases (by haveI := hinf_norm; exact hS_simp.eq_bot_or_eq_top_of_normal ((solvableRadical G ⊓ S).subgroupOf S)) with hb | ht
    · rw [eq_bot_iff]; intro x ⟨hxR, hxS⟩
      have : (⟨x, hxS⟩ : S) ∈ (solvableRadical G ⊓ S).subgroupOf S := ⟨hxR, hxS⟩
      rw [hb, Subgroup.mem_bot] at this; exact congr_arg Subtype.val this
    · exfalso
      have hS_le : S ≤ solvableRadical G := fun s hs => by
        have : (⟨s, hs⟩ : S) ∈ (solvableRadical G ⊓ S).subgroupOf S := by rw [ht]; trivial
        exact this.1
      let f : S →* solvableRadical G := Subgroup.inclusion hS_le
      let e1 := MulEquiv.ofBijective f.rangeRestrict
        ⟨fun a b h => Subgroup.inclusion_injective hS_le (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
      exact hS_ns (Group.isSolvable_of_surjective (f := e1.symm.toMonoidHom) e1.symm.surjective)
  -- Since Sol(G) ⊓ S = ⊥ and both are normal, Sol(G) ≤ C_G(S) = ⊥!
  rw [eq_bot_iff]; intro x hx
  have hx_cent : x ∈ Subgroup.centralizer (S : Set G) := Subgroup.mem_centralizer_iff.mpr fun s hs => by
    have hc : s * x * s⁻¹ * x⁻¹ ∈ solvableRadical G ⊓ S :=
      ⟨(solvableRadical G).mul_mem (hR_norm.conj_mem x hx s) ((solvableRadical G).inv_mem hx),
       by simpa [mul_assoc] using S.mul_mem hs (hS_norm.conj_mem s⁻¹ (S.inv_mem hs) x)⟩
    rw [hinf_bot, Subgroup.mem_bot] at hc
    calc s * x = (s * x * s⁻¹ * x⁻¹) * (x * s) := by group
      _ = x * s := by rw [hc, one_mul]
  rwa [hS_cent] at hx_cent

/-- `solvableRadical` is preserved by `MulEquiv`. -/
lemma solvableRadical_map_mulEquiv {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (e : G ≃* H) : (solvableRadical G).map e.toMonoidHom = solvableRadical H := by
  apply le_antisymm
  · apply le_solvableRadical
    · exact ⟨fun y hy g => by
        rcases hy with ⟨x, hx, rfl⟩
        obtain ⟨g0, rfl⟩ := e.surjective g
        exact ⟨g0 * x * g0⁻¹, (inferInstance : (solvableRadical G).Normal).conj_mem x hx g0, by simp⟩⟩
    · have h1 : Group.IsSolvable (solvableRadical G) := isSolvable_solvableRadical
      let eR := (solvableRadical G).equivMapOfInjective e.toMonoidHom e.injective
      exact Group.isSolvable_of_surjective (f := eR.toMonoidHom) eR.surjective
  · have hback : (solvableRadical H).map e.symm.toMonoidHom ≤ solvableRadical G := by
      apply le_solvableRadical
      · exact ⟨fun y hy g => by
          rcases hy with ⟨x, hx, rfl⟩
          obtain ⟨g0, rfl⟩ := e.symm.surjective g
          exact ⟨g0 * x * g0⁻¹, (inferInstance : (solvableRadical H).Normal).conj_mem x hx g0, by simp⟩⟩
      · have h1 : Group.IsSolvable (solvableRadical H) := isSolvable_solvableRadical
        let eR := (solvableRadical H).equivMapOfInjective e.symm.toMonoidHom e.symm.injective
        exact Group.isSolvable_of_surjective (f := eR.toMonoidHom) eR.surjective
    intro h hh
    refine ⟨e.symm h, hback ⟨h, hh, rfl⟩, e.apply_symm_apply h⟩

/-- If `N ◁ G` is solvable and `solvableRadical (G ⧸ N) = ⊥`, then `solvableRadical G = N`. -/
lemma solvableRadical_eq_of_quotient_bot {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hN_solv : Group.IsSolvable N)
    (hQ_bot : solvableRadical (G ⧸ N) = ⊥) :
    solvableRadical G = N := by
  apply le_antisymm
  · have hmap_le : (solvableRadical G).map (QuotientGroup.mk' N) ≤ solvableRadical (G ⧸ N) := by
      apply le_solvableRadical
      · exact ⟨fun y hy g => by
          rcases hy with ⟨x, hx, rfl⟩
          obtain ⟨g0, rfl⟩ := QuotientGroup.mk'_surjective N g
          exact ⟨g0 * x * g0⁻¹, (inferInstance : (solvableRadical G).Normal).conj_mem x hx g0, by simp⟩⟩
      · have h1 : Group.IsSolvable (solvableRadical G) := isSolvable_solvableRadical
        let πR : solvableRadical G →* (solvableRadical G).map (QuotientGroup.mk' N) :=
          { toFun := fun x => ⟨QuotientGroup.mk x.1, ⟨x.1, x.2, rfl⟩⟩
            map_one' := Subtype.ext (QuotientGroup.mk_one _)
            map_mul' := fun a b => Subtype.ext (by change QuotientGroup.mk (a.1 * b.1) = QuotientGroup.mk a.1 * QuotientGroup.mk b.1; rw [QuotientGroup.mk_mul]) }
        exact Group.isSolvable_of_surjective (f := πR) (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    rw [hQ_bot] at hmap_le
    intro g hg
    have h1 : QuotientGroup.mk (s := N) g ∈ (⊥ : Subgroup (G ⧸ N)) := hmap_le ⟨g, hg, rfl⟩
    exact (QuotientGroup.eq_one_iff g).mp (Subgroup.mem_bot.mp h1)
  · exact le_solvableRadical inferInstance hN_solv

/-- For prime `p ≥ 5`, `SL(2, ZMod p)` has `solvableRadical = center` of order `2`, and quotient
`SL(2, ZMod p) ⧸ solvableRadical ≃* PSL(2, ZMod p)`. -/
private lemma sl2_prime_radical_card2 (hATLAS : ATLASThinGroupFacts)
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    solvableRadical (SL(2, ZMod p)) = Subgroup.center (SL(2, ZMod p)) ∧
    Nat.card (solvableRadical (SL(2, ZMod p))) = 2 ∧
    Nonempty ((SL(2, ZMod p) ⧸ solvableRadical (SL(2, ZMod p))) ≃* PSL(2, ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hZ_solv : Group.IsSolvable (Subgroup.center (SL(2, ZMod p))) := inferInstance
  have hPSL_simp : IsSimpleGroup (PSL(2, ZMod p)) :=
    (psl2ZModEquivGaloisField1 p).symm.isSimpleGroup_iff.mp (hATLAS.2.2.2.2.2.2 p 1 (by norm_num) (by simp; omega)).1
  have hPSL_ns : ¬ Group.IsSolvable (PSL(2, ZMod p)) := fun h =>
    (hATLAS.2.2.2.2.2.2 p 1 (by norm_num) (by simp; omega)).2
      (Group.isSolvable_of_surjective (f := (psl2ZModEquivGaloisField1 p).toMonoidHom) (psl2ZModEquivGaloisField1 p).surjective)
  have hPSL_AS : IsAlmostSimple (PSL(2, ZMod p)) :=
    ⟨⊤, Subgroup.normal_top, Subgroup.topEquiv.symm.isSimpleGroup_iff.mp hPSL_simp,
     fun h => hPSL_ns (Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := PSL(2, ZMod p))).toMonoidHom) Subgroup.topEquiv.surjective),
     by
       rw [eq_bot_iff]; intro x hx
       have hxZ : x ∈ Subgroup.center (PSL(2, ZMod p)) := Subgroup.mem_center_iff.mpr fun g =>
         (Subgroup.mem_centralizer_iff.mp hx) g (Subgroup.mem_top g)
       have hZ_bot : Subgroup.center (PSL(2, ZMod p)) = ⊥ :=
         (hPSL_simp.eq_bot_or_eq_top_of_normal _).resolve_right fun ht =>
           hPSL_ns (by
             have hcomm : IsMulCommutative (PSL(2, ZMod p)) := ⟨⟨fun a b =>
               ((Subgroup.mem_center_iff.mp (ht.symm ▸ Subgroup.mem_top a)) b).symm⟩⟩
             exact isSolvable_of_comm_m)
       rwa [hZ_bot] at hxZ⟩
  have hRad_eq : solvableRadical (SL(2, ZMod p)) = Subgroup.center (SL(2, ZMod p)) :=
    solvableRadical_eq_of_quotient_bot (Subgroup.center (SL(2, ZMod p))) hZ_solv
      (solvableRadical_eq_bot_of_isAlmostSimple hPSL_AS)
  have hZ_card : Nat.card (Subgroup.center (SL(2, ZMod p))) = 2 := by
    have hmul := Subgroup.card_mul_index (Subgroup.center (SL(2, ZMod p)))
    have hSL : Nat.card (SL(2, ZMod p)) = p * (p ^ 2 - 1) := card_SL2_zmod p
    have hPSL : Nat.card (PSL(2, ZMod p)) = p * (p ^ 2 - 1) / 2 := by
      have h1 := card_PSL2_field (ZMod p) p; rw [Nat.card_zmod] at h1
      have hgcd : Nat.gcd 2 (p - 1) = 2 := Nat.gcd_eq_left (by
        obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega)
      rwa [hgcd] at h1
    have h2dvd : 2 ∣ p * (p ^ 2 - 1) := by
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
      have : 2 ∣ p ^ 2 - 1 := ⟨2 * k * (k + 1), by rw [hk]; ring_nf; omega⟩
      exact dvd_mul_of_dvd_right this p
    rw [Subgroup.index_eq_card, hSL] at hmul
    change Nat.card (Subgroup.center (SL(2, ZMod p))) * Nat.card (PSL(2, ZMod p)) = p * (p ^ 2 - 1) at hmul
    rw [hPSL] at hmul
    have hpos : 0 < p * (p ^ 2 - 1) / 2 := by
      have hp2_ge : 25 ≤ p ^ 2 := by nlinarith
      have : 24 ≤ p ^ 2 - 1 := by omega
      have : 120 ≤ p * (p ^ 2 - 1) := by nlinarith
      omega
    have heq : 2 * (p * (p ^ 2 - 1) / 2) = p * (p ^ 2 - 1) := Nat.mul_div_cancel' h2dvd
    nlinarith
  exact ⟨hRad_eq, by rw [hRad_eq, hZ_card], ⟨QuotientGroup.quotientMulEquivOfEq hRad_eq⟩⟩

/-- For prime `p ≥ 5`, `TwoMinusPGL2 p` has `solvableRadical = center` of order `2`, and quotient
`TwoMinusPGL2 p ⧸ solvableRadical ≃* PGL(2, ZMod p)`. -/
private lemma twoMinusPGL2_radical_card2 (hATLAS : ATLASThinGroupFacts)
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    solvableRadical (TwoMinusPGL2 p) = Subgroup.center (TwoMinusPGL2 p) ∧
    Nat.card (solvableRadical (TwoMinusPGL2 p)) = 2 ∧
    Nonempty ((TwoMinusPGL2 p ⧸ solvableRadical (TwoMinusPGL2 p)) ≃* PGL(2, ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hchar2 : (2 : GaloisField p 2) ≠ 0 := fun h0 => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((CharP.cast_eq_zero_iff (GaloisField p 2) p 2).mp (by simpa using h0)))
  -- Project TwoMinusPGL2 p →* PGL(2, ZMod p) via toPGL and gl2ToPGL2Sq!
  -- Wait: gl2ToPGL2Sq p : GL(2, ZMod p) →* PGL(2, GaloisField p 2) has kernel = center (GL(2, ZMod p)),
  -- so its range is isomorphic to PGL(2, ZMod p)!
  -- Even simpler: TwoMinusPGL2 p is defined as comap toPGL (map (gl2ToPGL2Sq p) ⊤), and
  -- toPGL : SL(2, GaloisField p 2) →* PGL(2, GaloisField p 2) has kernel {1, -1} (order 2)!
  let π0 : TwoMinusPGL2 p →* PGL(2, GaloisField p 2) :=
    (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := GaloisField p 2)).comp (TwoMinusPGL2 p).subtype
  let mapM : GL (Fin 2) (ZMod p) →* GL (Fin 2) (GaloisField p 2) :=
    Units.map (RingHom.mapMatrix (algebraMap (ZMod p) (GaloisField p 2))).toMonoidHom
  have hgl2_ker : (gl2ToPGL2Sq p).ker = Subgroup.center (GL (Fin 2) (ZMod p)) := by
    ext A; simp only [MonoidHom.mem_ker, gl2ToPGL2Sq]
    constructor
    · intro hA
      have hZ : mapM A ∈ Subgroup.center (GL (Fin 2) (GaloisField p 2)) := (QuotientGroup.eq_one_iff _).mp hA
      rw [Subgroup.mem_center_iff] at hZ ⊢; intro B
      apply Units.ext; ext i j
      have h1 := congr_fun (congr_fun (congr_arg (Units.val : GL (Fin 2) (GaloisField p 2) → Matrix (Fin 2) (Fin 2) (GaloisField p 2)) (hZ (mapM B))) i) j
      apply (algebraMap (ZMod p) (GaloisField p 2)).injective
      simpa [mapM, Matrix.mul_apply] using h1
    · intro hA
      apply (QuotientGroup.eq_one_iff _).mpr
      obtain ⟨c, hc⟩ := gl2_center_eq_scalar A hA
      rw [Subgroup.mem_center_iff]; intro B
      apply Units.ext
      have hval : (mapM A).1 = Matrix.scalar (Fin 2) (algebraMap (ZMod p) (GaloisField p 2) c) := by
        have h1 := congr_arg Units.val hc
        ext i j; fin_cases i <;> fin_cases j <;> simp [mapM, h1, Matrix.scalar_apply]
      change B.1 * (mapM A).1 = (mapM A).1 * B.1
      rw [hval]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two, mul_comm]
  let eImg : PGL(2, ZMod p) ≃* (gl2ToPGL2Sq p).range :=
    (QuotientGroup.quotientMulEquivOfEq hgl2_ker.symm).trans (QuotientGroup.quotientKerEquivRange (gl2ToPGL2Sq p))
  -- Show π0.range = (gl2ToPGL2Sq p).range! (Every element of GL(2, ZMod p) has det ∈ (ZMod p)ˣ ⊆ ((GaloisField p 2)ˣ)^2!)
  have hπ0_range : π0.range = (gl2ToPGL2Sq p).range := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      have hg : Matrix.SpecialLinearGroup.toPGL g.1 ∈ Subgroup.map (gl2ToPGL2Sq p) ⊤ := g.2
      rcases hg with ⟨A, _, hA⟩; exact ⟨A, hA⟩
    · rintro _ ⟨A, rfl⟩
      -- Pick r ∈ (GaloisField p 2)ˣ with r^2 = algebraMap (A.det) (every element of ZMod p is a square in GF(p^2)!)
      have hsq : ∃ r : GaloisField p 2, r ≠ 0 ∧ r ^ 2 = algebraMap (ZMod p) (GaloisField p 2) A.1.det := by
        have hdet_ne : A.1.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit |>.ne_zero
        let dK : (GaloisField p 2)ˣ := Units.mk0 (algebraMap (ZMod p) (GaloisField p 2) A.1.det)
          (fun h0 => hdet_ne ((algebraMap (ZMod p) (GaloisField p 2)).injective (h0.trans (map_zero _).symm)))
        have hdK_pm1 : dK ^ (p - 1) = 1 := Units.ext (by
          rw [Units.val_pow_eq_pow_val, Units.val_one]
          change (algebraMap (ZMod p) (GaloisField p 2) A.1.det) ^ (p - 1) = 1
          rw [← map_pow, ZMod.pow_card_sub_one_eq_one hdet_ne, map_one])
        obtain ⟨g, hg⟩ := (inferInstance : IsCyclic (GaloisField p 2)ˣ).exists_generator
        have hg_ord : orderOf g = p ^ 2 - 1 := by
          letI : Fintype (GaloisField p 2) := Fintype.ofFinite _
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
            ← Nat.card_eq_fintype_card, GaloisField.card p 2 (by norm_num)]
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg dK)
        have h2k : (2 : ℤ) ∣ k := by
          have hdvd : ((p ^ 2 - 1 : ℕ) : ℤ) ∣ k * ((p - 1 : ℕ) : ℤ) := by
            have h1 : (orderOf g : ℤ) = ((p ^ 2 - 1 : ℕ) : ℤ) := by exact_mod_cast hg_ord
            rw [← h1]; apply orderOf_dvd_iff_zpow_eq_one.mpr
            rw [zpow_mul, hk, zpow_natCast]; exact hdK_pm1
          have hfact : ((p ^ 2 - 1 : ℕ) : ℤ) = (p + 1 : ℤ) * ((p - 1 : ℕ) : ℤ) := by
            have hle : 1 ≤ p := hp.one_le; zify [hle, show 1 ≤ p ^ 2 by nlinarith]; ring
          rw [hfact] at hdvd
          have hpm1_ne : ((p - 1 : ℕ) : ℤ) ≠ 0 := by omega
          have hp1_dvd : (p + 1 : ℤ) ∣ k := (mul_dvd_mul_iff_right hpm1_ne).mp hdvd
          obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
          exact dvd_trans (⟨m + 1, by omega⟩ : (2 : ℤ) ∣ p + 1) hp1_dvd
        obtain ⟨t, rfl⟩ := h2k
        refine ⟨(g ^ t : (GaloisField p 2)ˣ), (g ^ t).ne_zero, ?_⟩
        have hpow : (g ^ t) ^ (2 : ℕ) = dK := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm t ((2 : ℕ) : ℤ)]
          simpa using hk
        exact (Units.val_pow_eq_pow_val (g ^ t) 2).symm.trans (congr_arg Units.val hpow)
      obtain ⟨r, hr_ne, hr_sq⟩ := hsq
      let M : Matrix (Fin 2) (Fin 2) (GaloisField p 2) := r⁻¹ • A.1.map (algebraMap (ZMod p) (GaloisField p 2))
      have hM_det : M.det = 1 := by
        dsimp only [M]; rw [Matrix.det_smul, Fintype.card_fin]
        have hmd : (A.1.map (algebraMap (ZMod p) (GaloisField p 2))).det =
            algebraMap (ZMod p) (GaloisField p 2) A.1.det :=
          (RingHom.map_det (algebraMap (ZMod p) (GaloisField p 2)) A.1).symm
        rw [hmd, ← hr_sq, inv_pow]
        exact inv_mul_cancel₀ (pow_ne_zero 2 hr_ne)
      let MSL : SL(2, GaloisField p 2) := ⟨M, hM_det⟩
      have hMSL_eq : Matrix.SpecialLinearGroup.toPGL MSL = gl2ToPGL2Sq p A := by
        apply QuotientGroup.eq.mpr
        -- (toGL MSL)⁻¹ * (map A) = scalar r ∈ center!
        have hscal : (Matrix.SpecialLinearGroup.toGL MSL)⁻¹ * mapM A =
            Units.map (Matrix.scalar (Fin 2)).toMonoidHom (Units.mk0 r hr_ne) := by
          apply inv_mul_eq_of_eq_mul; apply Units.ext
          change (A.1.map (algebraMap (ZMod p) (GaloisField p 2))) = M * Matrix.scalar (Fin 2) r
          ext i j; fin_cases i <;> fin_cases j <;>
            (simp [M, Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two]; rw [mul_right_comm, inv_mul_cancel₀ hr_ne, one_mul])
        change (Matrix.SpecialLinearGroup.toGL MSL)⁻¹ * mapM A ∈ Subgroup.center (GL (Fin 2) (GaloisField p 2))
        rw [hscal, Subgroup.mem_center_iff]; intro B; apply Units.ext
        change B.1 * Matrix.scalar (Fin 2) r = Matrix.scalar (Fin 2) r * B.1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two, mul_comm]
      exact ⟨⟨MSL, ⟨A, Subgroup.mem_top A, hMSL_eq.symm⟩⟩, hMSL_eq⟩
  let π : TwoMinusPGL2 p →* PGL(2, ZMod p) :=
    eImg.symm.toMonoidHom.comp ((MulEquiv.subgroupCongr hπ0_range).toMonoidHom.comp π0.rangeRestrict)
  have hπ_surj : Function.Surjective π := eImg.symm.surjective.comp ((MulEquiv.subgroupCongr hπ0_range).surjective.comp π0.rangeRestrict_surjective)
  have hπ_ker : π.ker = Subgroup.center (TwoMinusPGL2 p) ∧ Nat.card π.ker = 2 := by
    have hneg1_mem : (-1 : SL(2, GaloisField p 2)) ∈ TwoMinusPGL2 p := by
      change Matrix.SpecialLinearGroup.toPGL (-1 : SL(2, GaloisField p 2)) ∈ Subgroup.map (gl2ToPGL2Sq p) ⊤
      have h1 : Matrix.SpecialLinearGroup.toPGL (-1 : SL(2, GaloisField p 2)) = 1 := by
        apply (QuotientGroup.eq_one_iff _).mpr
        rw [Subgroup.mem_center_iff]; intro B; apply Units.ext
        change B.1 * (-1) = (-1) * B.1; simp
      rw [h1]; exact Subgroup.one_mem _
    have hker_eq : ∀ g : TwoMinusPGL2 p, g ∈ π.ker ↔ g = 1 ∨ g = ⟨-1, hneg1_mem⟩ := fun g => by
      have hker_iff : g ∈ π.ker ↔ π0 g = 1 := by
        simp only [π, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        constructor
        · intro h; have h1 := eImg.symm.injective (h.trans (map_one eImg.symm).symm)
          have h2 := (MulEquiv.subgroupCongr hπ0_range).injective (h1.trans (map_one _).symm)
          exact congr_arg Subtype.val h2
        · intro h; have h1 : π0.rangeRestrict g = 1 := Subtype.ext h
          rw [h1, map_one, map_one]
      rw [hker_iff]
      constructor
      · intro h0
        have hZ : Matrix.SpecialLinearGroup.toGL g.1 ∈ Subgroup.center (GL (Fin 2) (GaloisField p 2)) :=
          (QuotientGroup.eq_one_iff _).mp h0
        obtain ⟨c, hc⟩ := gl2_center_eq_scalar _ hZ
        have hval : g.1.1 = Matrix.scalar (Fin 2) (c : GaloisField p 2) := congr_arg Units.val hc
        have hdet : (c : GaloisField p 2) ^ 2 = 1 := by
          have h1 := g.1.2; rw [hval, Matrix.det_fin_two] at h1; simpa [Matrix.scalar_apply, sq] using h1
        rcases sq_eq_one_iff.mp hdet with hc1 | hcm1
        · left; apply Subtype.ext; apply Subtype.ext; rw [hval, hc1]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
        · right; apply Subtype.ext; apply Subtype.ext; rw [hval, hcm1]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
      · rintro (rfl | rfl)
        · exact map_one π0
        · apply (QuotientGroup.eq_one_iff _).mpr
          rw [Subgroup.mem_center_iff]; intro B; apply Units.ext
          change B.1 * (-1) = (-1) * B.1; simp
    have hneg1_ne : (⟨-1, hneg1_mem⟩ : TwoMinusPGL2 p) ≠ 1 := fun h => hchar2 (by
      have h00 := congr_fun (congr_fun (congr_arg (fun z : TwoMinusPGL2 p => z.1.1) h) 0) 0
      simp at h00; linear_combination -h00)
    have hker_card : Nat.card π.ker = 2 := by
      letI : Fintype π.ker := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      have hS : (Finset.univ : Finset π.ker) = {1, ⟨⟨-1, hneg1_mem⟩, (hker_eq _).mpr (Or.inr rfl)⟩} := by
        ext ⟨g, hg⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases (hker_eq g).mp hg with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw [← Finset.card_univ, hS, Finset.card_pair (fun h => hneg1_ne (congr_arg Subtype.val h).symm)]
    have hPGL_Z_bot : Subgroup.center (PGL(2, ZMod p)) = ⊥ := by
      -- PGL(2, ZMod p) is almost simple (contains simple PSL(2, ZMod p) with trivial centralizer)!
      have hPSL_simp : IsSimpleGroup (PSL(2, ZMod p)) :=
        (psl2ZModEquivGaloisField1 p).symm.isSimpleGroup_iff.mp (hATLAS.2.2.2.2.2.2 p 1 (by norm_num) (by simp; omega)).1
      have hPSL_ns : ¬ Group.IsSolvable (PSL(2, ZMod p)) := fun h =>
        (hATLAS.2.2.2.2.2.2 p 1 (by norm_num) (by simp; omega)).2
          (Group.isSolvable_of_surjective (f := (psl2ZModEquivGaloisField1 p).toMonoidHom) (psl2ZModEquivGaloisField1 p).surjective)
      rw [eq_bot_iff]; intro x hx
      obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
      apply Subgroup.mem_bot.mpr; apply (QuotientGroup.eq_one_iff A).mpr
      -- A commutes modulo scalars with every B ∈ GL(2, ZMod p): apply to E01(1), E10(1), diag(c, 1)!
      have hcomm_mod : ∀ B : GL (Fin 2) (ZMod p), ∃ c : (ZMod p)ˣ, A * B * A⁻¹ = Units.map (Matrix.scalar (Fin 2)).toMonoidHom c * B := fun B => by
        have hq : QuotientGroup.mk (s := Subgroup.center (GL (Fin 2) (ZMod p))) (A * B * A⁻¹ * B⁻¹) = 1 := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv]
          let a : PGL(2, ZMod p) := QuotientGroup.mk A
          let b : PGL(2, ZMod p) := QuotientGroup.mk B
          have hc : b * a = a * b := (Subgroup.mem_center_iff.mp hx) b
          change a * b * a⁻¹ * b⁻¹ = 1
          calc a * b * a⁻¹ * b⁻¹ = (b * a) * a⁻¹ * b⁻¹ := by rw [← hc]
            _ = 1 := by group
        obtain ⟨c, hc⟩ := gl2_center_eq_scalar _ ((QuotientGroup.eq_one_iff _).mp hq)
        exact ⟨c, eq_mul_of_mul_inv_eq hc⟩
      -- Comparing traces/determinants on E01(1) (trace 2, det 1) forces c = 1, so A commutes with E01(1) and E10(1), hence A is scalar!
      have hcomm_unip : ∀ B : SL(2, ZMod p), B.1 0 0 + B.1 1 1 = 2 → A.1 * B.1 = B.1 * A.1 := fun B htr => by
        obtain ⟨c, hc⟩ := hcomm_mod (Matrix.SpecialLinearGroup.toGL B)
        have hM : A.1 * B.1 * A.inv = (c : ZMod p) • B.1 := by
          have h1 := congr_arg Units.val hc
          ext i j; have h2 := congr_fun (congr_fun h1 i) j
          fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two] using h2
        have htr_eq : Matrix.trace (A.1 * B.1 * A.inv) = Matrix.trace B.1 := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, A.inv_val, Matrix.one_mul]
        have htr_R : Matrix.trace ((c : ZMod p) • B.1) = (c : ZMod p) * Matrix.trace B.1 := by
          simp [Matrix.trace, Fin.sum_univ_two]; ring
        have htr2 : Matrix.trace B.1 = 2 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
        rw [hM, htr_R, htr2] at htr_eq
        have h2ne : (2 : ZMod p) ≠ 0 := fun h0 => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
        have hc1 : (c : ZMod p) = 1 := mul_right_cancel₀ h2ne (by simpa using htr_eq)
        rw [hc1, one_smul] at hM
        calc A.1 * B.1 = (A.1 * B.1 * A.inv) * A.1 := by rw [Matrix.mul_assoc, A.inv_val, Matrix.mul_one]
          _ = B.1 * A.1 := by rw [hM]
      have hE01 := hcomm_unip ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two]; simp⟩ (by norm_num)
      have hE10 := hcomm_unip ⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩ (by norm_num)
      have h10 : A.1 1 0 = 0 := by
        have := congr_fun (congr_fun hE01 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
      have h01 : A.1 0 1 = 0 := by
        have := congr_fun (congr_fun hE10 1) 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
      have h00_11 : A.1 0 0 = A.1 1 1 := by
        have := congr_fun (congr_fun hE01 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_two, h10] at this; linear_combination this
      rw [Subgroup.mem_center_iff]; intro B; apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h01, h00_11] <;> ring
    have hker_eq_Z : π.ker = Subgroup.center (TwoMinusPGL2 p) := by
      apply le_antisymm
      · intro g hg
        rcases (hker_eq g).mp hg with rfl | rfl
        · exact Subgroup.one_mem _
        · rw [Subgroup.mem_center_iff]; intro y; apply Subtype.ext; apply Subtype.ext
          change y.1.1 * (-1) = (-1) * y.1.1; simp
      · intro g hg
        have hπg : π g ∈ Subgroup.center (PGL(2, ZMod p)) := Subgroup.mem_center_iff.mpr fun y => by
          obtain ⟨x, rfl⟩ := hπ_surj y
          rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hg) x]
        rw [hPGL_Z_bot, Subgroup.mem_bot] at hπg; exact hπg
    exact ⟨hker_eq_Z, hker_card⟩
  -- Show PGL(2, ZMod p) is almost simple (so solvableRadical (PGL(2, ZMod p)) = ⊥)!
  have hPGL_AS : IsAlmostSimple (PGL(2, ZMod p)) := by
    let toPGL : PSL(2, ZMod p) →* PGL(2, ZMod p) := Matrix.ProjectiveSpecialLinearGroup.toPGL
    have htoPGL_inj : Function.Injective toPGL := by
      rw [injective_iff_map_eq_one]; intro x hx
      obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]; intro B
      have hZ : Matrix.SpecialLinearGroup.toGL A ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := (QuotientGroup.eq_one_iff _).mp hx
      exact Subtype.ext (congr_arg Units.val ((Subgroup.mem_center_iff.mp hZ) (Matrix.SpecialLinearGroup.toGL B)))
    let S := toPGL.range
    have hS_idx2 : S.index = 2 := by
      have hmul := Subgroup.card_mul_index S
      let eS := MulEquiv.ofBijective toPGL.rangeRestrict ⟨fun a b h => htoPGL_inj (congr_arg Subtype.val h), toPGL.rangeRestrict_surjective⟩
      have hPSL : Nat.card (PSL(2, ZMod p)) = p * (p ^ 2 - 1) / 2 := by
        have h1 := card_PSL2_field (ZMod p) p; rw [Nat.card_zmod] at h1
        have hgcd : Nat.gcd 2 (p - 1) = 2 := Nat.gcd_eq_left (by obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega)
        rwa [hgcd] at h1
      have hPGL : Nat.card (PGL(2, ZMod p)) = p * (p ^ 2 - 1) := card_PGL2_zmod p
      rw [← Nat.card_congr eS.toEquiv, hPSL, hPGL] at hmul
      have h2dvd : 2 ∣ p * (p ^ 2 - 1) := by
        obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
        exact dvd_mul_of_dvd_right ⟨2 * k * (k + 1), by rw [hk]; ring_nf; omega⟩ p
      have hpos : 0 < p * (p ^ 2 - 1) / 2 := by
        have hp2_ge : 25 ≤ p ^ 2 := by nlinarith
        have h24 : 24 ≤ p ^ 2 - 1 := by omega
        have h120 : 120 ≤ p * (p ^ 2 - 1) := by nlinarith
        omega
      have heq : 2 * (p * (p ^ 2 - 1) / 2) = p * (p ^ 2 - 1) := Nat.mul_div_cancel' h2dvd
      nlinarith
    have hS_norm : S.Normal := Subgroup.normal_of_index_eq_two hS_idx2
    let eS : PSL(2, ZMod p) ≃* S := MulEquiv.ofBijective toPGL.rangeRestrict
      ⟨fun a b h => htoPGL_inj (congr_arg Subtype.val h), toPGL.rangeRestrict_surjective⟩
    have hS_simp : IsSimpleGroup S :=
      ((psl2ZModEquivGaloisField1 p).symm.trans eS).isSimpleGroup_iff.mp (hATLAS.2.2.2.2.2.2 p 1 (by norm_num) (by simp; omega)).1
    have hS_ns : ¬ Group.IsSolvable S := fun h =>
      (hATLAS.2.2.2.2.2.2 p 1 (by norm_num) (by simp; omega)).2
        (Group.isSolvable_of_surjective (f := ((psl2ZModEquivGaloisField1 p).symm.trans eS).symm.toMonoidHom)
          ((psl2ZModEquivGaloisField1 p).symm.trans eS).symm.surjective)
    have hS_cent : Subgroup.centralizer (S : Set (PGL(2, ZMod p))) = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
      apply Subgroup.mem_bot.mpr; apply (QuotientGroup.eq_one_iff A).mpr
      have hcomm_unip : ∀ B : SL(2, ZMod p), B.1 0 0 + B.1 1 1 = 2 → A.1 * B.1 = B.1 * A.1 := fun B htr => by
        have hq : QuotientGroup.mk (s := Subgroup.center (GL (Fin 2) (ZMod p))) (A * Matrix.SpecialLinearGroup.toGL B * A⁻¹ * (Matrix.SpecialLinearGroup.toGL B)⁻¹) = 1 := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv]
          let a : PGL(2, ZMod p) := QuotientGroup.mk A
          let b : PGL(2, ZMod p) := QuotientGroup.mk (Matrix.SpecialLinearGroup.toGL B)
          have hB_S : b ∈ S := ⟨QuotientGroup.mk B, rfl⟩
          have hc : b * a = a * b := (Subgroup.mem_centralizer_iff.mp hx) b hB_S
          change a * b * a⁻¹ * b⁻¹ = 1
          calc a * b * a⁻¹ * b⁻¹ = (b * a) * a⁻¹ * b⁻¹ := by rw [← hc]
            _ = 1 := by group
        obtain ⟨c, hc⟩ := gl2_center_eq_scalar _ ((QuotientGroup.eq_one_iff _).mp hq)
        have hM : A.1 * B.1 * A.inv = (c : ZMod p) • B.1 := by
          have h1 := congr_arg Units.val (eq_mul_of_mul_inv_eq hc)
          ext i j; have h2 := congr_fun (congr_fun h1 i) j
          fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two] using h2
        have htr_eq : Matrix.trace (A.1 * B.1 * A.inv) = Matrix.trace B.1 := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, A.inv_val, Matrix.one_mul]
        have htr_R : Matrix.trace ((c : ZMod p) • B.1) = (c : ZMod p) * Matrix.trace B.1 := by simp [Matrix.trace, Fin.sum_univ_two]; ring
        have htr2 : Matrix.trace B.1 = 2 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
        rw [hM, htr_R, htr2] at htr_eq
        have h2ne : (2 : ZMod p) ≠ 0 := fun h0 => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
        have hc1 : (c : ZMod p) = 1 := mul_right_cancel₀ h2ne (by simpa using htr_eq)
        rw [hc1, one_smul] at hM
        calc A.1 * B.1 = (A.1 * B.1 * A.inv) * A.1 := by rw [Matrix.mul_assoc, A.inv_val, Matrix.mul_one]
          _ = B.1 * A.1 := by rw [hM]
      have hE01 := hcomm_unip ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two]; simp⟩ (by norm_num)
      have hE10 := hcomm_unip ⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩ (by norm_num)
      have h10 : A.1 1 0 = 0 := by have := congr_fun (congr_fun hE01 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
      have h01 : A.1 0 1 = 0 := by have := congr_fun (congr_fun hE10 1) 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
      have h00_11 : A.1 0 0 = A.1 1 1 := by have := congr_fun (congr_fun hE01 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_two, h10] at this; linear_combination this
      rw [Subgroup.mem_center_iff]; intro B; apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h01, h00_11] <;> ring
    exact ⟨S, hS_norm, hS_simp, hS_ns, hS_cent⟩
  let eQ : (TwoMinusPGL2 p ⧸ Subgroup.center (TwoMinusPGL2 p)) ≃* PGL(2, ZMod p) :=
    (QuotientGroup.quotientMulEquivOfEq hπ_ker.1.symm).trans (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj)
  have hQ_rad_bot : solvableRadical (TwoMinusPGL2 p ⧸ Subgroup.center (TwoMinusPGL2 p)) = ⊥ := by
    have h1 := solvableRadical_map_mulEquiv eQ
    rw [solvableRadical_eq_bot_of_isAlmostSimple hPGL_AS] at h1
    rw [eq_bot_iff]; intro x hx
    have h2 : eQ x ∈ (⊥ : Subgroup (PGL(2, ZMod p))) := h1 ▸ ⟨x, hx, rfl⟩
    exact Subgroup.mem_bot.mpr (eQ.injective ((Subgroup.mem_bot.mp h2).trans (map_one eQ).symm))
  have hRad_eq : solvableRadical (TwoMinusPGL2 p) = Subgroup.center (TwoMinusPGL2 p) :=
    solvableRadical_eq_of_quotient_bot (Subgroup.center (TwoMinusPGL2 p)) inferInstance hQ_rad_bot
  exact ⟨hRad_eq, by rw [hRad_eq, ← hπ_ker.1, hπ_ker.2], ⟨(QuotientGroup.quotientMulEquivOfEq hRad_eq).trans eQ⟩⟩

/-- `solvableRadical F11SqSL2_5` has order divisible by BOTH `2` and `11` (specifically `242`),
hence is NOT a `p`-group for any prime `p`. -/
private lemma f11sq_sl2_5_radical_not_pgroup :
    ∀ r : ℕ, r.Prime → ¬ IsPGroup r (solvableRadical F11SqSL2_5) := by
  intro r hr hp
  -- N11 = SemidirectProduct.inl.range (order 121) is normal abelian, so N11 ≤ Sol(F11SqSL2_5)!
  let N11 : Subgroup F11SqSL2_5 := (SemidirectProduct.inl : Multiplicative (Fin 2 → ZMod 11) →* F11SqSL2_5).range
  have hN11_norm : N11.Normal := by
    have hker : N11 = SemidirectProduct.rightHom.ker := by
      ext x; constructor
      · rintro ⟨v, rfl⟩; simp
      · intro hx; exact ⟨x.left, SemidirectProduct.ext rfl hx.symm⟩
    rw [hker]; exact SemidirectProduct.rightHom.normal_ker
  have hN11_ab : IsMulCommutative N11 := ⟨⟨fun a b => by
    rcases a.2 with ⟨v, hv⟩; rcases b.2 with ⟨w, hw⟩
    apply Subtype.ext; change a.1 * b.1 = b.1 * a.1
    rw [← hv, ← hw, ← map_mul, ← map_mul, mul_comm]⟩⟩
  have hN11_solv : Group.IsSolvable N11 := isSolvable_of_comm_m
  have hN11_le : N11 ≤ solvableRadical F11SqSL2_5 := le_solvableRadical hN11_norm hN11_solv
  have h11_dvd : 11 ∣ Nat.card (solvableRadical F11SqSL2_5) := by
    have hcard : Nat.card N11 = 121 := by
      let e11 := MulEquiv.ofBijective (SemidirectProduct.inl : Multiplicative (Fin 2 → ZMod 11) →* F11SqSL2_5).rangeRestrict
        ⟨fun a b h => SemidirectProduct.inl_injective (congr_arg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩
      rw [← Nat.card_congr e11.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_pi]; simp [Nat.card_zmod]
    exact (by norm_num : 11 ∣ 121).trans (hcard ▸ Subgroup.card_dvd_of_le hN11_le)
  -- Also the preimage M of Z(SL2_5_in_SL2_11) = {1, -1} under rightHom is normal solvable (N11 of index 2 in M!),
  -- so M ≤ Sol(F11SqSL2_5) and 2 ∣ |M| ∣ |Sol(F11SqSL2_5)|!
  let zSL : SL2_5_in_SL2_11 := ⟨sl2_5_genA ^ 2, SL2_5_in_SL2_11.pow_mem (Subgroup.subset_closure (by simp)) 2⟩
  let Z2 : Subgroup SL2_5_in_SL2_11 := Subgroup.zpowers zSL
  have hzSL_cent : zSL ∈ Subgroup.center SL2_5_in_SL2_11 := by
    rw [Subgroup.mem_center_iff]; intro M; apply Subtype.ext; apply Subtype.ext
    have hsq : (sl2_5_genA ^ 2).1 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> decide +revert
    change M.1.1 * (sl2_5_genA ^ 2).1 = (sl2_5_genA ^ 2).1 * M.1.1
    rw [hsq, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul]
  have hZ2_norm : Z2.Normal := ⟨fun x hx g => by
    rcases Subgroup.mem_zpowers_iff.mp hx with ⟨n, rfl⟩
    have hc : g * zSL = zSL * g := (Subgroup.mem_center_iff.mp hzSL_cent) g
    have hcn : g * zSL ^ n = zSL ^ n * g := (Commute.zpow_right hc n).eq
    have heq : g * zSL ^ n * g⁻¹ = zSL ^ n := by
      calc g * zSL ^ n * g⁻¹ = zSL ^ n * g * g⁻¹ := by rw [hcn]
        _ = zSL ^ n := by group
    rw [heq]; exact Subgroup.zpow_mem_zpowers zSL n⟩
  let M : Subgroup F11SqSL2_5 := Z2.comap SemidirectProduct.rightHom
  have hM_norm : M.Normal := hZ2_norm.comap SemidirectProduct.rightHom
  have hM_solv : Group.IsSolvable M := by
    -- Short exact sequence 1 → N11 → M → Z2 → 1 with N11 abelian and Z2 cyclic!
    let πM : M →* Z2 :=
      { toFun := fun m => ⟨SemidirectProduct.rightHom m.1, m.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
    have hker_solv : Group.IsSolvable πM.ker := by
      have hle : πM.ker.map M.subtype ≤ N11 := by
        rintro _ ⟨m, hm, rfl⟩
        have h1 : m.1.right = 1 := congr_arg Subtype.val hm
        exact ⟨m.1.left, SemidirectProduct.ext rfl h1.symm⟩
      let f : πM.ker →* N11 :=
        { toFun := fun x => ⟨x.1.1, hle ⟨x.1, x.2, rfl⟩⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
      have hfinj : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext (congr_arg (Subtype.val : N11 → F11SqSL2_5) h))
      let e1 := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => hfinj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
      exact Group.isSolvable_of_surjective (f := e1.symm.toMonoidHom) e1.symm.surjective
    have hZ2_solv : Group.IsSolvable Z2 := isSolvable_of_comm_m
    exact Group.isSolvable_of_ker_le_range πM.ker.subtype πM (fun x hx => ⟨⟨x, hx⟩, rfl⟩)
  have hM_le : M ≤ solvableRadical F11SqSL2_5 := le_solvableRadical hM_norm hM_solv
  have h2_dvd : 2 ∣ Nat.card (solvableRadical F11SqSL2_5) := by
    let zM : M := ⟨SemidirectProduct.inr zSL, by change zSL ∈ Z2; exact Subgroup.mem_zpowers zSL⟩
    have hzM_ord : orderOf zM = 2 := by
      have hsqA : (sl2_5_genA ^ 2).1 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
      have hsq : zM ^ 2 = 1 := Subtype.ext (by
        change SemidirectProduct.inr zSL ^ 2 = 1
        rw [← map_pow]
        have hz2 : zSL ^ 2 = 1 := Subtype.ext (Subtype.ext (by
          rw [sq]; change (sl2_5_genA ^ 2).1 * (sl2_5_genA ^ 2).1 = 1
          rw [hsqA, neg_mul_neg, one_mul]))
        rw [hz2, map_one])
      have hne : zM ≠ 1 := fun h => by
        have h1 := congr_arg (fun u : M => u.1.right.1.1 0 0) h
        revert h1; decide
      exact orderOf_eq_prime hsq hne
    have hd : 2 ∣ Nat.card M := by
      have hord := orderOf_dvd_natCard zM; rw [hzM_ord] at hord; exact hord
    exact hd.trans (Subgroup.card_dvd_of_le hM_le)
  haveI : Fact r.Prime := ⟨hr⟩
  obtain ⟨k, hk⟩ := hp.exists_card_eq
  rw [hk] at h11_dvd h2_dvd
  have hd11 : 11 ∣ r := Nat.Prime.dvd_of_dvd_pow (by decide) h11_dvd
  have hr11 : r = 11 := ((Nat.prime_dvd_prime_iff_eq (by decide) hr).mp hd11).symm
  have hd2 : 2 ∣ r := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_dvd
  have hr2 : r = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hd2).symm
  omega

end Section5MainHelpers

/-! ## Theorem 5.8: Closing the Final Frattini Layer -/

set_option maxHeartbeats 1600000 in
/-- **Theorem 5.8** (Closing the Final Frattini Layer — Completion of Theorem 1.3(3);
exact signature of `Rukolaine.Paper.thm_5_8_frattini_layer`). -/
theorem thm_5_8_frattini_layer_proved
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem)
    (hHer : HeringTransitiveTheorem) (hDick : DicksonPSL2Subgroups)
    (hBloom : BloomPSL3Maximal) (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) (hR : HasPropertyR G)
    (hRad : solvableRadical G ≠ ⊥) :
    (∃ (p : ℕ) (_ : Fact p.Prime), 5 ≤ p ∧
      (Nonempty (G ≃* SL(2, ZMod p)) ∨ Nonempty (G ≃* TwoMinusPGL2 p))) ∨
    Nonempty (G ≃* F11SqSL2_5) := by
  -- Strong induction on Nat.card G!
  suffices hInd : ∀ (n : ℕ) (G : Type) [Group G] [Finite G], Nat.card G = n →
      ¬ Group.IsSolvable G → HasPropertyR G → solvableRadical G ≠ ⊥ →
      (∃ (p : ℕ) (_ : Fact p.Prime), 5 ≤ p ∧
        (Nonempty (G ≃* SL(2, ZMod p)) ∨ Nonempty (G ≃* TwoMinusPGL2 p))) ∨
      Nonempty (G ≃* F11SqSL2_5) from hInd (Nat.card G) G rfl hns hR hRad
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcardG hns hR hRad
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    -- Step 1: Apply Frattini reduction (Proposition 5.6(b))!
    rcases (prop_5_6_split_exclusion_proved hFT hAsch hHer hDick hBloom hATLAS G hns hR).2 with
      hF11 | ⟨hRad_eq_Phi, hRad_p_or_bot, hAS_Phi⟩
    · exact Or.inr hF11
    · rcases hRad_p_or_bot with hbot | ⟨r, hr, hNp⟩
      · exact absurd hbot hRad
      haveI : Fact r.Prime := ⟨hr⟩
      let N := solvableRadical G
      have hN_norm : N.Normal := inferInstance
      have hN_AS : IsAlmostSimple (G ⧸ N) := by
        obtain ⟨S, hAS_S⟩ := hAS_Phi
        let eQ : (G ⧸ N) ≃* (G ⧸ frattini G) := QuotientGroup.quotientMulEquivOfEq hRad_eq_Phi
        refine ⟨S.comap eQ.toMonoidHom, hAS_S.1.comap eQ.toMonoidHom, ?_, ?_, ?_⟩
        · let eS : (S.comap eQ.toMonoidHom) ≃* S :=
            { toFun := fun x => ⟨eQ x.1, x.2⟩, invFun := fun x => ⟨eQ.symm x.1, by simp [x.2]⟩,
              left_inv := fun x => Subtype.ext (eQ.symm_apply_apply x.1),
              right_inv := fun x => Subtype.ext (eQ.apply_symm_apply x.1),
              map_mul' := fun _ _ => Subtype.ext (map_mul eQ _ _) }
          exact eS.symm.isSimpleGroup_iff.mp hAS_S.2.1
        · intro hsolv
          let eS : (S.comap eQ.toMonoidHom) ≃* S :=
            { toFun := fun x => ⟨eQ x.1, x.2⟩, invFun := fun x => ⟨eQ.symm x.1, by simp [x.2]⟩,
              left_inv := fun x => Subtype.ext (eQ.symm_apply_apply x.1),
              right_inv := fun x => Subtype.ext (eQ.apply_symm_apply x.1),
              map_mul' := fun _ _ => Subtype.ext (map_mul eQ _ _) }
          exact hAS_S.2.2.1 (Group.isSolvable_of_surjective (f := eS.toMonoidHom) eS.surjective)
        · rw [eq_bot_iff]; intro x hx
          have hx' : eQ x ∈ Subgroup.centralizer (S : Set (G ⧸ frattini G)) := Subgroup.mem_centralizer_iff.mpr fun s hs => by
            have hc := (Subgroup.mem_centralizer_iff.mp hx) (eQ.symm s) (by simp [hs])
            have h1 := congr_arg eQ hc; simpa [map_mul] using h1
          rw [hAS_S.2.2.2, Subgroup.mem_bot] at hx'
          exact Subgroup.mem_bot.mpr (eQ.injective (hx'.trans (map_one eQ).symm))
      -- Step 2: Pick a minimal normal subgroup V ≤ N (elementary abelian r-group)!
      obtain ⟨V, hV_le_N, hVmin⟩ := exists_minimalNormal_le N hRad
      haveI : V.Normal := hVmin.1
      have hVp : IsPGroup r V := hNp.to_subgroup (V.subgroupOf N) |>.of_surjective
        { toFun := fun x => ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
        (fun v => ⟨⟨⟨v.1, hV_le_N v.2⟩, v.2⟩, rfl⟩)
      obtain ⟨hVab, hVexp⟩ := minNormal_pgroup_elem_abelian hr hVmin hVp
      -- Step 3: Case V = N!
      by_cases hV_eq_N : V = N
      · by_cases hV_cent : V ≤ Subgroup.center G
        · -- Central radical: prop_5_2_central_radical_proved!
          have hN_cent : solvableRadical G ≤ Subgroup.center G := by change N ≤ Subgroup.center G; rw [← hV_eq_N]; exact hV_cent
          exact Or.inl ((prop_5_2_central_radical_proved hFT hAsch hATLAS G hns).1 hR hRad hN_cent)
        · -- Noncentral minimal normal elementary abelian radical over almost-simple G/V: prop_5_7!
          exfalso
          have hAS_V : IsAlmostSimple (G ⧸ V) := by
            obtain ⟨S, hAS_S⟩ := hN_AS
            let eQ : (G ⧸ V) ≃* (G ⧸ N) := QuotientGroup.quotientMulEquivOfEq hV_eq_N
            refine ⟨S.comap eQ.toMonoidHom, hAS_S.1.comap eQ.toMonoidHom, ?_, ?_, ?_⟩
            · let eS : (S.comap eQ.toMonoidHom) ≃* S :=
                { toFun := fun x => ⟨eQ x.1, x.2⟩, invFun := fun x => ⟨eQ.symm x.1, by simp [x.2]⟩,
                  left_inv := fun x => Subtype.ext (eQ.symm_apply_apply x.1),
                  right_inv := fun x => Subtype.ext (eQ.apply_symm_apply x.1),
                  map_mul' := fun _ _ => Subtype.ext (map_mul eQ _ _) }
              exact eS.symm.isSimpleGroup_iff.mp hAS_S.2.1
            · intro hsolv
              let eS : (S.comap eQ.toMonoidHom) ≃* S :=
                { toFun := fun x => ⟨eQ x.1, x.2⟩, invFun := fun x => ⟨eQ.symm x.1, by simp [x.2]⟩,
                  left_inv := fun x => Subtype.ext (eQ.symm_apply_apply x.1),
                  right_inv := fun x => Subtype.ext (eQ.apply_symm_apply x.1),
                  map_mul' := fun _ _ => Subtype.ext (map_mul eQ _ _) }
              exact hAS_S.2.2.1 (Group.isSolvable_of_surjective (f := eS.toMonoidHom) eS.surjective)
            · rw [eq_bot_iff]; intro x hx
              have hx' : eQ x ∈ Subgroup.centralizer (S : Set (G ⧸ N)) := Subgroup.mem_centralizer_iff.mpr fun s hs => by
                have hc := (Subgroup.mem_centralizer_iff.mp hx) (eQ.symm s) (by simp [hs])
                have h1 := congr_arg eQ hc; simpa [map_mul] using h1
              rw [hAS_S.2.2.2, Subgroup.mem_bot] at hx'
              exact Subgroup.mem_bot.mpr (eQ.injective (hx'.trans (map_one eQ).symm))
          exact prop_5_7_noncentral_elem_proved hFT hAsch hHer hDick hBloom hATLAS G hns hR r hr V
            hVmin hV_cent hVp hVab hVexp hAS_V
      -- Step 4: Case V < N! Apply induction hypothesis to Q := G ⧸ V!
      let Q := G ⧸ V
      have hQ_card_lt : Nat.card Q < n := by
        rw [← hcardG]
        have hmul := Subgroup.card_mul_index V
        rw [Subgroup.index_eq_card] at hmul
        have hV_gt1 : 1 < Nat.card V := Finite.one_lt_card_iff_nontrivial.mpr (V.nontrivial_iff_ne_bot.mpr hVmin.2.1)
        have hQ_pos : 0 < Nat.card Q := Nat.card_pos
        nlinarith
      have hQ_R : HasPropertyR Q := lem_2_1_basics_proved.1 V hR
      let NQ : Subgroup Q := N.map (QuotientGroup.mk' V)
      haveI : NQ.Normal := ⟨fun y hy g => by
        rcases hy with ⟨x, hx, rfl⟩
        obtain ⟨g0, rfl⟩ := QuotientGroup.mk'_surjective V g
        exact ⟨g0 * x * g0⁻¹, hN_norm.conj_mem x hx g0, by rw [map_mul, map_mul, map_inv]⟩⟩
      have hNQ_ne : NQ ≠ ⊥ := by
        intro hbot
        apply hV_eq_N; apply le_antisymm hV_le_N
        intro x hx
        have h1 : QuotientGroup.mk (s := V) x ∈ NQ := ⟨x, hx, rfl⟩
        rw [hbot, Subgroup.mem_bot] at h1
        exact (QuotientGroup.eq_one_iff x).mp h1
      have hNQ_p : IsPGroup r NQ := hNp.map (QuotientGroup.mk' V)
      have hNQ_solv : Group.IsSolvable NQ := by
        haveI : Group.IsNilpotent NQ := hNQ_p.isNilpotent; infer_instance
      -- Quotient Q ⧸ NQ ≃* G ⧸ N (almost simple!), so Sol(Q) = NQ and Q is nonsolvable!
      let πQN : Q →* G ⧸ N := QuotientGroup.lift V (QuotientGroup.mk' N) (fun v hv => (QuotientGroup.eq_one_iff v).mpr (hV_le_N hv))
      have hπQN_surj : Function.Surjective πQN := fun y => by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y; exact ⟨QuotientGroup.mk g, rfl⟩
      have hπQN_ker : πQN.ker = NQ := by
        ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        change (QuotientGroup.mk g : G ⧸ N) = 1 ↔ QuotientGroup.mk g ∈ NQ
        rw [QuotientGroup.eq_one_iff]
        constructor
        · intro hgN; exact ⟨g, hgN, rfl⟩
        · rintro ⟨x, hxN, hxq⟩
          have hgx : x⁻¹ * g ∈ V := QuotientGroup.eq.mp hxq
          have heq : g = x * (x⁻¹ * g) := by group
          rw [heq]; exact N.mul_mem hxN (hV_le_N hgx)
      let eQN : (Q ⧸ NQ) ≃* (G ⧸ N) :=
        (QuotientGroup.quotientMulEquivOfEq hπQN_ker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective πQN hπQN_surj)
      have hQ_ns : ¬ Group.IsSolvable Q := fun hsolv => by
        obtain ⟨S, hAS_S⟩ := hN_AS
        haveI : Group.IsSolvable (G ⧸ N) := Group.isSolvable_of_surjective (f := πQN) hπQN_surj
        exact hAS_S.2.2.1 inferInstance
      have hQN_rad_bot : solvableRadical (Q ⧸ NQ) = ⊥ := by
        have h1 := solvableRadical_map_mulEquiv eQN
        rw [solvableRadical_eq_bot_of_isAlmostSimple hN_AS] at h1
        rw [eq_bot_iff]; intro x hx
        have h2 : eQN x ∈ (⊥ : Subgroup (G ⧸ N)) := h1 ▸ ⟨x, hx, rfl⟩
        exact Subgroup.mem_bot.mpr (eQN.injective ((Subgroup.mem_bot.mp h2).trans (map_one eQN).symm))
      have hRadQ_eq : solvableRadical Q = NQ := solvableRadical_eq_of_quotient_bot NQ hNQ_solv hQN_rad_bot
      have hRadQ_ne : solvableRadical Q ≠ ⊥ := hRadQ_eq ▸ hNQ_ne
      -- Apply induction hypothesis to Q!
      rcases ih (Nat.card Q) hQ_card_lt Q rfl hQ_ns hQ_R hRadQ_ne with
        ⟨p, hpF, hp5, hQ_iso⟩ | hF11
      swap
      · exfalso
        rcases hF11 with ⟨eF11⟩
        have hRadF_p : IsPGroup r (solvableRadical F11SqSL2_5) := by
          rw [← solvableRadical_map_mulEquiv eF11, hRadQ_eq]; exact hNQ_p.map eF11.toMonoidHom
        exact f11sq_sl2_5_radical_not_pgroup r hr hRadF_p
      -- Now Q ≃* SL(2, ZMod p) or TwoMinusPGL2 p (p ≥ 5 prime), so r = 2, |NQ| = 2, NQ ≤ center Q,
      -- and G ⧸ N ≃* PSL(2, ZMod p) or PGL(2, ZMod p)!
      haveI : Fact p.Prime := hpF
      have hp_prime : p.Prime := Fact.out
      have hNQ_props : NQ = Subgroup.center Q ∧ Nat.card NQ = 2 ∧
          (Nonempty ((G ⧸ N) ≃* PSL(2, ZMod p)) ∨ Nonempty ((G ⧸ N) ≃* PGL(2, ZMod p))) := by
        rcases hQ_iso with ⟨⟨eQ⟩⟩ | ⟨⟨eQ⟩⟩
        · obtain ⟨hR_eq, hR_card, ⟨ePSL⟩⟩ := sl2_prime_radical_card2 hATLAS p hp5
          have h1 := solvableRadical_map_mulEquiv eQ
          rw [hRadQ_eq, hR_eq] at h1
          have hNQ_Z : NQ = Subgroup.center Q := by
            ext q; constructor
            · intro hq; rw [Subgroup.mem_center_iff]; intro y
              have hqZ : eQ q ∈ Subgroup.center (SL(2, ZMod p)) := h1 ▸ ⟨q, hq, rfl⟩
              exact eQ.injective (by rw [map_mul, map_mul]; exact (Subgroup.mem_center_iff.mp hqZ) (eQ y))
            · intro hq
              have hqZ : eQ q ∈ Subgroup.center (SL(2, ZMod p)) := Subgroup.mem_center_iff.mpr fun y => by
                obtain ⟨x, rfl⟩ := eQ.surjective y
                rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hq) x]
              rw [← h1] at hqZ; rcases hqZ with ⟨q', hq', hqq⟩; exact eQ.injective hqq ▸ hq'
          have hNQ_card : Nat.card NQ = 2 := by
            let eNQ := NQ.equivMapOfInjective eQ.toMonoidHom eQ.injective
            rw [Nat.card_congr eNQ.toEquiv, h1, ← hR_eq, hR_card]
          -- G ⧸ N ≃* Q ⧸ NQ ≃* SL(2, ZMod p) ⧸ Sol ≃* PSL(2, ZMod p)!
          let πQSL : Q →* SL(2, ZMod p) ⧸ solvableRadical (SL(2, ZMod p)) :=
            (QuotientGroup.mk' _).comp eQ.toMonoidHom
          have hπ_ker : πQSL.ker = NQ := by
            ext q; simp only [πQSL, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
            rw [hR_eq, ← h1]; simp [Subgroup.mem_map]
          let eGN : (G ⧸ N) ≃* PSL(2, ZMod p) :=
            eQN.symm.trans ((QuotientGroup.quotientMulEquivOfEq hπ_ker.symm).trans
              ((QuotientGroup.quotientKerEquivOfSurjective πQSL ((QuotientGroup.mk'_surjective _).comp eQ.surjective)).trans ePSL))
          exact ⟨hNQ_Z, hNQ_card, Or.inl ⟨eGN⟩⟩
        · obtain ⟨hR_eq, hR_card, ⟨ePGL⟩⟩ := twoMinusPGL2_radical_card2 hATLAS p hp5
          have h1 := solvableRadical_map_mulEquiv eQ
          rw [hRadQ_eq, hR_eq] at h1
          have hNQ_Z : NQ = Subgroup.center Q := by
            ext q; constructor
            · intro hq; rw [Subgroup.mem_center_iff]; intro y
              have hqZ : eQ q ∈ Subgroup.center (TwoMinusPGL2 p) := h1 ▸ ⟨q, hq, rfl⟩
              exact eQ.injective (by rw [map_mul, map_mul]; exact (Subgroup.mem_center_iff.mp hqZ) (eQ y))
            · intro hq
              have hqZ : eQ q ∈ Subgroup.center (TwoMinusPGL2 p) := Subgroup.mem_center_iff.mpr fun y => by
                obtain ⟨x, rfl⟩ := eQ.surjective y
                rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hq) x]
              rw [← h1] at hqZ; rcases hqZ with ⟨q', hq', hqq⟩; exact eQ.injective hqq ▸ hq'
          have hNQ_card : Nat.card NQ = 2 := by
            let eNQ := NQ.equivMapOfInjective eQ.toMonoidHom eQ.injective
            rw [Nat.card_congr eNQ.toEquiv, h1, ← hR_eq, hR_card]
          let πQ2 : Q →* TwoMinusPGL2 p ⧸ solvableRadical (TwoMinusPGL2 p) :=
            (QuotientGroup.mk' _).comp eQ.toMonoidHom
          have hπ_ker : πQ2.ker = NQ := by
            ext q; simp only [πQ2, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
            rw [hR_eq, ← h1]; simp [Subgroup.mem_map]
          let eGN : (G ⧸ N) ≃* PGL(2, ZMod p) :=
            eQN.symm.trans ((QuotientGroup.quotientMulEquivOfEq hπ_ker.symm).trans
              ((QuotientGroup.quotientKerEquivOfSurjective πQ2 ((QuotientGroup.mk'_surjective _).comp eQ.surjective)).trans ePGL))
          exact ⟨hNQ_Z, hNQ_card, Or.inr ⟨eGN⟩⟩
      obtain ⟨hNQ_Z, hNQ_card, hGN_iso⟩ := hNQ_props
      have hr_eq2 : r = 2 := by
        obtain ⟨k, hk⟩ := hNQ_p.exists_card_eq
        rw [hNQ_card] at hk
        have hd : r ∣ 2 := by
          have hk1 : 1 ≤ k := by by_contra h0; push Not at h0; have : k = 0 := (by omega); rw [this, pow_zero] at hk; omega
          rw [hk]; exact dvd_pow_self r (by omega)
        exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd
      subst hr_eq2
      have hN_card_eq : Nat.card N = 2 * Nat.card V := by
        let πN : N →* NQ :=
          { toFun := fun x => ⟨QuotientGroup.mk x.1, ⟨x.1, x.2, rfl⟩⟩
            map_one' := Subtype.ext (QuotientGroup.mk_one _)
            map_mul' := fun a b => Subtype.ext (by change QuotientGroup.mk (a.1 * b.1) = QuotientGroup.mk a.1 * QuotientGroup.mk b.1; rw [QuotientGroup.mk_mul]) }
        have hπN_surj : Function.Surjective πN := by
          rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
        have hπN_ker_card : Nat.card πN.ker = Nat.card V := by
          let eKV : πN.ker ≃ V :=
            { toFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp (congr_arg Subtype.val x.2)⟩
              invFun := fun v => ⟨⟨v.1, hV_le_N v.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff v.1).mpr v.2)⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          exact Nat.card_congr eKV
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup πN.ker
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πN hπN_surj).toEquiv, hNQ_card, hπN_ker_card] at h1
        exact h1
      have hF : HasConditionF G := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
        (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hR) q hq hdvd))
      -- Step 5: Split on whether V is central in G!
      by_cases hV_cent : V ≤ Subgroup.center G
      · -- V central in G: minimal normal + central ⇒ |V| = 2 ⇒ |N| = 4!
        have hV_card2 : Nat.card V = 2 := by
          obtain ⟨v0, hv0_ne1⟩ : ∃ v0 : V, v0 ≠ 1 := by
            have : Nontrivial V := V.nontrivial_iff_ne_bot.mpr hVmin.2.1; exact exists_ne 1
          let C2 : Subgroup G := Subgroup.zpowers v0.1
          have hC2_le : C2 ≤ V := Subgroup.zpowers_le.mpr v0.2
          have hC2_norm : C2.Normal := ⟨fun x hx g => by
            have hxZ : x ∈ Subgroup.center G := hV_cent (hC2_le hx)
            have hc : g * x = x * g := (Subgroup.mem_center_iff.mp hxZ) g
            have heq : g * x * g⁻¹ = x := by
              calc g * x * g⁻¹ = x * g * g⁻¹ := by rw [hc]
                _ = x := by group
            rw [heq]; exact hx⟩
          have hC2_ne : C2 ≠ ⊥ := fun hbot => hv0_ne1 (Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers v0.1)))
          have hC2_eq : C2 = V := (hVmin.2.2 C2 hC2_norm hC2_le).resolve_left hC2_ne
          rw [← hC2_eq, Nat.card_zpowers, Subgroup.orderOf_coe v0]
          exact orderOf_eq_prime (hVexp v0) hv0_ne1
        have hN_card4 : Nat.card N = 4 := by rw [hN_card_eq, hV_card2]
        by_cases hN_cyc : IsCyclic N
        · -- Cyclic N = F(G) (since N is a nilpotent normal subgroup and F(G) ≤ Sol(G) = N): cor_5_3_cyclic_fitting_proved!
          have hF_eq_N : fittingSubgroup G = N := by
            apply le_antisymm
            · haveI : Group.IsNilpotent (fittingSubgroup G) := isNilpotent_fittingSubgroup
              exact le_solvableRadical inferInstance inferInstance
            · haveI : Group.IsNilpotent N := hNp.isNilpotent
              exact le_fittingSubgroup inferInstance inferInstance
          have hF_cyc : IsCyclic (fittingSubgroup G) := by
            let eFN : fittingSubgroup G ≃* N := MulEquiv.subgroupCongr hF_eq_N
            exact isCyclic_of_surjective eFN.symm.toMonoidHom eFN.symm.surjective
          have hF_ne : fittingSubgroup G ≠ ⊥ := by rw [hF_eq_N]; exact hRad
          have hZ := (cor_5_3_cyclic_fitting_proved hFT hAsch hATLAS G hns hR hF_ne hF_cyc).2.2
          exact Or.inl ((prop_5_2_central_radical_proved hFT hAsch hATLAS G hns).1 hR hRad hZ)
        · -- Noncyclic N of order 4 ⇒ N ≅ C_2^2! Aut(N) has order ≤ 6 (solvable!), so C_G(N) is nonsolvable ⇒ C_q × C_2^2!
          exfalso
          have hN_ab : IsMulCommutative N := by
            -- Every group of order p^2 = 4 is abelian!
            have hZ_nt : Nontrivial (Subgroup.center N) := by
              haveI : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by omega)
              exact hNp.center_nontrivial
            have hZ_ge2 : 2 ≤ Nat.card (Subgroup.center N) := Finite.one_lt_card_iff_nontrivial.mpr hZ_nt
            have hZ_dvd4 : Nat.card (Subgroup.center N) ∣ 4 := hN_card4 ▸ Subgroup.card_subgroup_dvd_card (Subgroup.center N)
            have hmul := Subgroup.card_mul_index (Subgroup.center N)
            rw [hN_card4, Subgroup.index_eq_card] at hmul
            have hq_cyc : IsCyclic (N ⧸ Subgroup.center N) := by
              have hq_le2 : Nat.card (N ⧸ Subgroup.center N) ≤ 2 := by nlinarith
              rcases (show Nat.card (N ⧸ Subgroup.center N) = 1 ∨ Nat.card (N ⧸ Subgroup.center N) = 2 by
                have := Nat.card_pos (α := N ⧸ Subgroup.center N); omega) with h1 | h2
              · haveI : Subsingleton (N ⧸ Subgroup.center N) := (Nat.card_eq_one_iff_unique.mp h1).1
                infer_instance
              · exact isCyclic_of_prime_card h2
            obtain ⟨q0, hq0⟩ := hq_cyc.exists_generator
            obtain ⟨g0, hg0⟩ := QuotientGroup.mk_surjective q0
            refine ⟨⟨fun a b => ?_⟩⟩
            obtain ⟨ka, hka⟩ := Subgroup.mem_zpowers_iff.mp (hq0 (QuotientGroup.mk a))
            obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.mp (hq0 (QuotientGroup.mk b))
            have ha_mem : (g0 ^ ka)⁻¹ * a ∈ Subgroup.center N := by
              rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow, hg0, hka, inv_mul_cancel]
            have hb_mem : (g0 ^ kb)⁻¹ * b ∈ Subgroup.center N := by
              rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow, hg0, hkb, inv_mul_cancel]
            set za := (g0 ^ ka)⁻¹ * a; set zb := (g0 ^ kb)⁻¹ * b
            have ha_eq : a = g0 ^ ka * za := by dsimp only [za]; group
            have hb_eq : b = g0 ^ kb * zb := by dsimp only [zb]; group
            have hza_c : ∀ x : N, x * za = za * x := Subgroup.mem_center_iff.mp ha_mem
            have hzb_c : ∀ x : N, x * zb = zb * x := Subgroup.mem_center_iff.mp hb_mem
            have hg_c : g0 ^ ka * g0 ^ kb = g0 ^ kb * g0 ^ ka := by rw [← zpow_add, ← zpow_add, add_comm]
            calc a * b = (g0 ^ ka * za) * (g0 ^ kb * zb) := by rw [ha_eq, hb_eq]
              _ = g0 ^ ka * (za * g0 ^ kb) * zb := by group
              _ = g0 ^ ka * (g0 ^ kb * za) * zb := by rw [hza_c]
              _ = (g0 ^ ka * g0 ^ kb) * (za * zb) := by group
              _ = (g0 ^ kb * g0 ^ ka) * (zb * za) := by rw [hg_c, hza_c]
              _ = g0 ^ kb * (g0 ^ ka * zb) * za := by group
              _ = g0 ^ kb * (zb * g0 ^ ka) * za := by rw [hzb_c]
              _ = (g0 ^ kb * zb) * (g0 ^ ka * za) := by group
              _ = b * a := by rw [← ha_eq, ← hb_eq]
          have hN_exp : ∀ x : N, x ^ 2 = 1 := fun x => by
            have hd : orderOf x ∣ 4 := hN_card4 ▸ orderOf_dvd_natCard x
            have hne4 : orderOf x ≠ 4 := fun h4 => hN_cyc ⟨x, fun y => by
              have hcard : Nat.card (Subgroup.zpowers x) = 4 := by rw [Nat.card_zpowers, h4]
              have htop : Subgroup.zpowers x = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hcard, hN_card4])
              exact Subgroup.mem_zpowers_iff.mp (by rw [htop]; trivial)⟩
            have hd2 : orderOf x ∣ 2 := by
              rcases (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf x ∣ 2 ^ 2 from hd) with ⟨k, hk2, hk⟩
              interval_cases k <;> simp_all
            exact orderOf_dvd_iff_pow_eq_one.mp hd2
          -- Conjugation G →* MulAut N has image of size ≤ 6 (solvable!), so C_G(N) is nonsolvable!
          let conjN : G →* MulAut N :=
            { toFun := fun g =>
                { toFun := fun a => ⟨g * a.1 * g⁻¹, hN_norm.conj_mem a.1 a.2 g⟩
                  invFun := fun a => ⟨g⁻¹ * a.1 * g, by simpa [mul_assoc] using hN_norm.conj_mem' a.1 a.2 g⟩
                  left_inv := fun _ => Subtype.ext (by group)
                  right_inv := fun _ => Subtype.ext (by group)
                  map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
              map_one' := by ext a; simp
              map_mul' := fun a b => by ext x; change (a * b) * x.1 * (a * b)⁻¹ = a * (b * x.1 * b⁻¹) * a⁻¹; group }
          have hAut_le6 : Nat.card (MulAut N) ≤ 6 := by
            let emb : MulAut N → Equiv.Perm {x : N // x ≠ 1} := fun f =>
              { toFun := fun x => ⟨f x.1, fun h => x.2 (f.injective (h.trans (map_one f).symm))⟩
                invFun := fun x => ⟨f.symm x.1, fun h => x.2 (f.symm.injective (h.trans (map_one f.symm).symm))⟩
                left_inv := fun x => Subtype.ext (f.symm_apply_apply x.1)
                right_inv := fun x => Subtype.ext (f.apply_symm_apply x.1) }
            have hinj : Function.Injective emb := fun a b h => MulEquiv.ext fun x => by
              by_cases hx : x = 1; · rw [hx, map_one, map_one]
              · exact congr_arg Subtype.val (Equiv.congr_fun h ⟨x, hx⟩)
            have h1 := Nat.card_le_card_of_injective emb hinj
            letI : Fintype N := Fintype.ofFinite N
            have h2 : Nat.card (Equiv.Perm {x : N // x ≠ 1}) = 6 := by
              rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
                ← Nat.card_eq_fintype_card, hN_card4]; norm_num
            omega
          have hAut_solv : Group.IsSolvable conjN.range := by
            -- Any group of order ≤ 6 is solvable (in fact embeds in S_3, solvable, or has cyclic Sylow 2-subgroup + hFT)!
            have hle6 : Nat.card conjN.range ≤ 6 := (Nat.card_le_card_of_injective conjN.range.subtype Subtype.val_injective).trans hAut_le6
            obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 conjN.range))
            have hP2_le : Nat.card P2 ≤ 6 := (Nat.card_le_card_of_injective _ Subtype.val_injective).trans hle6
            obtain ⟨k, hk⟩ := P2.isPGroup'.exists_card_eq
            have hk_le2 : k ≤ 2 := by
              by_contra hgt; push Not at hgt
              have : 8 ≤ 2 ^ k := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hgt)
              omega
            -- Actually |P2| ∣ |conjN.range| ≤ 6, so |P2| ∈ {1, 2, 4}: if |P2| = 4 then |conjN.range| = 4 (2-group ⇒ solvable!);
            -- if |P2| ≤ 2 then P2 is cyclic ⇒ solvable by burnside_solvable_of_cyclic_sylow2 hFT!
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
            · exact burnside_solvable_of_cyclic_sylow2 hFT (Nat.card conjN.range) conjN.range rfl fun Q2 => by
                have hQ1 : Nat.card Q2 = 1 := by rw [Q2.card_eq_multiplicity, ← P2.card_eq_multiplicity, hk]; rfl
                haveI : Subsingleton Q2 := (Nat.card_eq_one_iff_unique.mp hQ1).1; exact isCyclic_of_subsingleton
            · exact burnside_solvable_of_cyclic_sylow2 hFT (Nat.card conjN.range) conjN.range rfl fun Q2 => by
                have hQ2 : Nat.card Q2 = 2 := by rw [Q2.card_eq_multiplicity, ← P2.card_eq_multiplicity, hk]; rfl
                exact isCyclic_of_prime_card (p := 2) hQ2
            · have hdvd := Subgroup.card_subgroup_dvd_card (P2 : Subgroup conjN.range)
              rw [hk] at hdvd
              have hcard4 : Nat.card conjN.range = 4 := by
                rcases hdvd with ⟨m, hm⟩
                have hpos : 0 < m := by nlinarith [Nat.card_pos (α := conjN.range)]
                have hm1 : m = 1 := by nlinarith
                rw [hm, hm1, mul_one]; norm_num
              haveI : Group.IsNilpotent conjN.range := (IsPGroup.of_card (n := 2) (by rw [hcard4]; norm_num : Nat.card conjN.range = 2 ^ 2)).isNilpotent
              infer_instance
          have hC_ns : ¬ Group.IsSolvable conjN.ker := fun hsolv => hns (by
            have hQ_solv : Group.IsSolvable (G ⧸ conjN.ker) :=
              Group.isSolvable_of_surjective (f := (QuotientGroup.quotientKerEquivRange conjN).symm.toMonoidHom)
                (QuotientGroup.quotientKerEquivRange conjN).symm.surjective
            exact Group.isSolvable_of_ker_le_range conjN.ker.subtype (QuotientGroup.mk' conjN.ker)
              (fun x hx => ⟨⟨x, (QuotientGroup.eq_one_iff x).mp hx⟩, rfl⟩))
          obtain ⟨_, q, y, hq, hq2, hy_ord⟩ := nonsolvable_has_noncyclic_sylow2_and_odd_prime hFT conjN.ker hC_ns
          have hy_ordG : orderOf y.1 = q := (Subgroup.orderOf_coe y).trans hy_ord
          have hfix_all : Nat.card {v : N // y.1 * v.1 * y.1⁻¹ = v.1} = 4 := by
            rw [← hN_card4]
            refine Nat.card_congr
              { toFun := fun v => v.1
                invFun := fun v => ⟨v, by
                  have h1 := MulEquiv.congr_fun (MonoidHom.mem_ker.mp y.2) v
                  exact congr_arg Subtype.val h1⟩
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          have hle2 := odd_prime_fixes_le_one_dim hF N hNp hN_ab hN_exp q hq hq2 y.1 hy_ordG
          omega
      · -- Step 6: V is NONCENTRAL in G!
        exfalso
        -- 6a. N centralizes V (C_V(N) is nontrivial normal in G, ≤ V ⇒ C_V(N) = V), hence N is abelian!
        have hV_le_ZN : ∀ n ∈ N, ∀ v ∈ V, n * v = v * n := by
          let CVN : Subgroup G :=
            { carrier := {v : G | v ∈ V ∧ ∀ n ∈ N, n * v * n⁻¹ = v}
              one_mem' := ⟨V.one_mem, fun n _ => by simp⟩
              mul_mem' := fun {a b} ⟨haV, ha⟩ ⟨hbV, hb⟩ => ⟨V.mul_mem haV hbV, fun n hn => by
                calc n * (a * b) * n⁻¹ = (n * a * n⁻¹) * (n * b * n⁻¹) := by group
                  _ = a * b := by rw [ha n hn, hb n hn]⟩
              inv_mem' := fun {a} ⟨haV, ha⟩ => ⟨V.inv_mem haV, fun n hn => by
                have := congr_arg Inv.inv (ha n hn); simpa [mul_assoc] using this⟩ }
          have hCVN_le : CVN ≤ V := fun _ h => h.1
          have hCVN_norm : CVN.Normal := ⟨fun v ⟨hvV, hv⟩ g => ⟨hVmin.1.conj_mem v hvV g, fun n hn => by
            have hn' : g⁻¹ * n * g ∈ N := by simpa [mul_assoc] using hN_norm.conj_mem' n hn g
            have h1 := hv (g⁻¹ * n * g) hn'
            calc n * (g * v * g⁻¹) * n⁻¹ = g * ((g⁻¹ * n * g) * v * (g⁻¹ * n * g)⁻¹) * g⁻¹ := by group
              _ = g * v * g⁻¹ := by rw [h1]⟩⟩
          have hCVN_ne : CVN ≠ ⊥ := by
            letI : MulAction N V :=
              { smul := fun n v => ⟨n.1 * v.1 * n.1⁻¹, hVmin.1.conj_mem v.1 v.2 n.1⟩
                one_smul := fun v => Subtype.ext (by change (1 : G) * v.1 * (1 : G)⁻¹ = v.1; simp)
                mul_smul := fun a b v => Subtype.ext (by change (a.1 * b.1) * v.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * v.1 * b.1⁻¹) * a.1⁻¹; group) }
            have h2_dvd : 2 ∣ Nat.card V := by
              obtain ⟨k, hk⟩ := hVp.exists_card_eq
              have hk1 : 1 ≤ k := by by_contra h0; push Not at h0; have : k = 0 := (by omega); rw [this, pow_zero] at hk; exact hVmin.2.1 (Subgroup.card_eq_one.mp hk)
              rw [hk]; exact dvd_pow_self 2 (by omega)
            have h1_fix : (1 : V) ∈ MulAction.fixedPoints N V := fun n => Subtype.ext (by change n.1 * (1 : G) * n.1⁻¹ = 1; simp)
            obtain ⟨v, hv_fix, hv_ne1⟩ := hNp.exists_fixed_point_of_prime_dvd_card_of_fixed_point V h2_dvd h1_fix
            intro hbot
            have hv_mem : v.1 ∈ CVN := ⟨v.2, fun n hn => congr_arg Subtype.val (hv_fix ⟨n, hn⟩)⟩
            rw [hbot, Subgroup.mem_bot] at hv_mem
            exact hv_ne1 (Subtype.ext hv_mem).symm
          have hCVN_eq : CVN = V := (hVmin.2.2 CVN hCVN_norm hCVN_le).resolve_left hCVN_ne
          intro n hn v hv
          have h1 := (hCVN_eq ▸ hv).2 n hn
          calc n * v = (n * v * n⁻¹) * n := by group
            _ = v * n := by rw [h1]
        -- Pick n0 ∈ N \ V; every x ∈ N is v or n0 * v (since |N / V| = 2)!
        obtain ⟨n0, hn0_N, hn0_notV⟩ : ∃ n0 ∈ N, n0 ∉ V := by
          by_contra hall; push Not at hall
          exact hV_eq_N (le_antisymm hV_le_N hall)
        have hN_decomp : ∀ x ∈ N, x ∈ V ∨ n0⁻¹ * x ∈ V := fun x hx => by
          by_cases hxV : x ∈ V
          · left; exact hxV
          · right
            have h1 : QuotientGroup.mk (s := V) n0 ∈ NQ := ⟨n0, hn0_N, rfl⟩
            have h2 : QuotientGroup.mk (s := V) x ∈ NQ := ⟨x, hx, rfl⟩
            have hne1 : (⟨QuotientGroup.mk n0, h1⟩ : NQ) ≠ 1 := fun h => hn0_notV ((QuotientGroup.eq_one_iff n0).mp (congr_arg Subtype.val h))
            have hne2 : (⟨QuotientGroup.mk x, h2⟩ : NQ) ≠ 1 := fun h => hxV ((QuotientGroup.eq_one_iff x).mp (congr_arg Subtype.val h))
            -- In NQ of order 2, the two nonidentity elements are equal!
            have heq : (⟨QuotientGroup.mk n0, h1⟩ : NQ) = ⟨QuotientGroup.mk x, h2⟩ := by
              letI : Fintype NQ := Fintype.ofFinite NQ
              have hfc : Fintype.card NQ = 2 := by rwa [← Nat.card_eq_fintype_card]
              by_contra hne
              have h3 : ({(1 : NQ), ⟨QuotientGroup.mk n0, h1⟩, ⟨QuotientGroup.mk x, h2⟩} : Finset NQ).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [hne]
                · simp [Ne.symm hne1, Ne.symm hne2]
              have hle := Finset.card_le_univ ({(1 : NQ), ⟨QuotientGroup.mk n0, h1⟩, ⟨QuotientGroup.mk x, h2⟩} : Finset NQ)
              omega
            exact QuotientGroup.eq.mp (congr_arg Subtype.val heq)
        have hN_ab : IsMulCommutative N := ⟨⟨fun a b => by
          apply Subtype.ext; change a.1 * b.1 = b.1 * a.1
          rcases hN_decomp a.1 a.2 with haV | ha1 <;> rcases hN_decomp b.1 b.2 with hbV | hb1
          · exact hV_le_ZN a.1 a.2 b.1 hbV
          · exact (hV_le_ZN b.1 b.2 a.1 haV).symm
          · exact hV_le_ZN a.1 a.2 b.1 hbV
          · set va := n0⁻¹ * a.1; set vb := n0⁻¹ * b.1
            have ha_eq : a.1 = n0 * va := by dsimp only [va]; group
            have hb_eq : b.1 = n0 * vb := by dsimp only [vb]; group
            calc a.1 * b.1 = (n0 * va) * (n0 * vb) := by rw [ha_eq, hb_eq]
              _ = n0 * (va * n0) * vb := by group
              _ = n0 * (n0 * va) * vb := by rw [hV_le_ZN n0 hn0_N va ha1]
              _ = n0 * n0 * (va * vb) := by group
              _ = n0 * n0 * (vb * va) := by rw [hV_le_ZN va (hV_le_N ha1) vb hb1]
              _ = n0 * (n0 * vb) * va := by group
              _ = n0 * (vb * n0) * va := by rw [hV_le_ZN n0 hn0_N vb hb1]
              _ = (n0 * vb) * (n0 * va) := by group
              _ = b.1 * a.1 := by rw [← ha_eq, ← hb_eq]⟩⟩
        -- 6b. n0^2 = 1 (since n0^2 ∈ V ⊓ center G = ⊥!), hence N is elementary abelian (exponent 2)!
        have hn0_sq_V : n0 ^ 2 ∈ V := by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
          have hmem : QuotientGroup.mk (s := V) n0 ∈ NQ := ⟨n0, hn0_N, rfl⟩
          have hpow : (⟨QuotientGroup.mk n0, hmem⟩ : NQ) ^ 2 = 1 := by
            letI : Fintype NQ := Fintype.ofFinite NQ
            rw [← hNQ_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
          exact congr_arg Subtype.val hpow
        have hn0_sq_cent : n0 ^ 2 ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g => by
          -- Since NQ = center Q, g * n0 * g⁻¹ = n0 * v for some v ∈ V!
          have hq : QuotientGroup.mk (s := V) (g * n0 * g⁻¹) = QuotientGroup.mk n0 := by
            rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
            have hmemZ : (QuotientGroup.mk n0 : Q) ∈ Subgroup.center Q := by rw [← hNQ_Z]; exact ⟨n0, hn0_N, rfl⟩
            have hc := (Subgroup.mem_center_iff.mp hmemZ) (QuotientGroup.mk g)
            calc QuotientGroup.mk g * QuotientGroup.mk n0 * (QuotientGroup.mk g)⁻¹
                = QuotientGroup.mk n0 * QuotientGroup.mk g * (QuotientGroup.mk g)⁻¹ := by rw [hc]
              _ = QuotientGroup.mk n0 := by group
          have hv : n0⁻¹ * (g * n0 * g⁻¹) ∈ V := QuotientGroup.eq.mp hq.symm
          set v := n0⁻¹ * (g * n0 * g⁻¹)
          have hgn : g * n0 * g⁻¹ = n0 * v := by dsimp only [v]; group
          have hconj : g * n0 ^ 2 * g⁻¹ = n0 ^ 2 := by
            rw [← conj_pow, hgn]
            have hc : Commute n0 v := hV_le_ZN n0 hn0_N v hv
            have hv2 : v ^ 2 = 1 := congr_arg Subtype.val (hVexp ⟨v, hv⟩)
            rw [hc.mul_pow, hv2, mul_one]
          calc g * n0 ^ 2 = (g * n0 ^ 2 * g⁻¹) * g := by group
            _ = n0 ^ 2 * g := by rw [hconj]
        have hn0_sq1 : n0 ^ 2 = 1 := by
          have hinf_le : V ⊓ Subgroup.center G ≤ V := inf_le_left
          have hinf_norm : (V ⊓ Subgroup.center G).Normal := Subgroup.normal_inf_normal _ _
          rcases hVmin.2.2 (V ⊓ Subgroup.center G) hinf_norm hinf_le with hbot | htop
          · exact Subgroup.mem_bot.mp (hbot ▸ ⟨hn0_sq_V, hn0_sq_cent⟩)
          · exfalso; exact hV_cent (by rw [← htop]; exact inf_le_right)
        have hN_exp : ∀ x : N, x ^ 2 = 1 := fun x => Subtype.ext (by
          change x.1 ^ 2 = 1
          rcases hN_decomp x.1 x.2 with hxV | hx1
          · exact congr_arg Subtype.val (hVexp ⟨x.1, hxV⟩)
          · set v := n0⁻¹ * x.1
            have hx_eq : x.1 = n0 * v := by dsimp only [v]; group
            have hc : Commute n0 v := hV_le_ZN n0 hn0_N v hx1
            have hv2 : v ^ 2 = 1 := congr_arg Subtype.val (hVexp ⟨v, hx1⟩)
            rw [hx_eq, hc.mul_pow, hn0_sq1, hv2, one_mul])
        -- 6c. Show C_G(V) = N (so A = G ⧸ N acts faithfully on Additive V ≅ (ZMod 2)^d)!
        have hCV_eq_N : Subgroup.centralizer (V : Set G) = N := by
          let C := Subgroup.centralizer (V : Set G)
          have hN_le_C : N ≤ C := fun n hn => Subgroup.mem_centralizer_iff.mpr fun v hv => (hV_le_ZN n hn v hv).symm
          have hC_norm : C.Normal := ⟨fun c hc g => Subgroup.mem_centralizer_iff.mpr fun v hv => by
            have hv' : g⁻¹ * v * g ∈ V := by simpa [mul_assoc] using hVmin.1.conj_mem' v hv g
            have hcomm := (Subgroup.mem_centralizer_iff.mp hc) (g⁻¹ * v * g) hv'
            calc v * (g * c * g⁻¹) = g * ((g⁻¹ * v * g) * c) * g⁻¹ := by group
              _ = g * (c * (g⁻¹ * v * g)) * g⁻¹ := by rw [hcomm]
              _ = (g * c * g⁻¹) * v := by group⟩
          by_contra hne
          let CA : Subgroup (G ⧸ N) := C.map (QuotientGroup.mk' N)
          have hCA_norm : CA.Normal := ⟨fun y hy g => by
            rcases hy with ⟨x, hx, rfl⟩
            obtain ⟨g0, rfl⟩ := QuotientGroup.mk'_surjective N g
            exact ⟨g0 * x * g0⁻¹, hC_norm.conj_mem x hx g0, by simp⟩⟩
          have hCA_ne : CA ≠ ⊥ := fun hbot => hne (le_antisymm (fun g hg => by
            have : QuotientGroup.mk (s := N) g ∈ CA := ⟨g, hg, rfl⟩
            rw [hbot, Subgroup.mem_bot] at this; exact (QuotientGroup.eq_one_iff g).mp this) hN_le_C)
          obtain ⟨S, hS_norm, hS_simp, hS_ns, hS_cent⟩ := hN_AS
          have hS_le_CA : S ≤ CA := by
            haveI : ((CA ⊓ S).subgroupOf S).Normal := Subgroup.normal_subgroupOf
            rcases hS_simp.eq_bot_or_eq_top_of_normal ((CA ⊓ S).subgroupOf S) with hb | ht
            · exfalso
              have hdisj : CA ⊓ S = ⊥ := by
                rw [eq_bot_iff]; intro x ⟨hxC, hxS⟩
                have : (⟨x, hxS⟩ : S) ∈ (CA ⊓ S).subgroupOf S := ⟨hxC, hxS⟩
                rw [hb, Subgroup.mem_bot] at this; exact congr_arg Subtype.val this
              have hle : CA ≤ Subgroup.centralizer (S : Set (G ⧸ N)) := fun c hc => Subgroup.mem_centralizer_iff.mpr fun s hs => by
                have hc' : s * c * s⁻¹ * c⁻¹ ∈ CA ⊓ S :=
                  ⟨CA.mul_mem (hCA_norm.conj_mem c hc s) (CA.inv_mem hc),
                   by simpa [mul_assoc] using S.mul_mem hs (hS_norm.conj_mem s⁻¹ (S.inv_mem hs) c)⟩
                rw [hdisj, Subgroup.mem_bot] at hc'
                calc s * c = (s * c * s⁻¹ * c⁻¹) * (c * s) := by group
                  _ = c * s := by rw [hc', one_mul]
              rw [hS_cent] at hle; exact hCA_ne (le_bot_iff.mp hle)
            · intro s hs; exact (by rw [ht]; trivial : (⟨s, hs⟩ : S) ∈ (CA ⊓ S).subgroupOf S).1
          have hC_ns : ¬ Group.IsSolvable C := fun hsolv => by
            have hCA_solv : Group.IsSolvable CA := by
              let πC : C →* CA :=
                { toFun := fun c => ⟨QuotientGroup.mk c.1, ⟨c.1, c.2, rfl⟩⟩
                  map_one' := Subtype.ext (QuotientGroup.mk_one _)
                  map_mul' := fun a b => Subtype.ext (by change QuotientGroup.mk (a.1 * b.1) = QuotientGroup.mk a.1 * QuotientGroup.mk b.1; rw [QuotientGroup.mk_mul]) }
              exact Group.isSolvable_of_surjective (f := πC) (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
            let f : S →* CA := Subgroup.inclusion hS_le_CA
            let e1 := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => Subgroup.inclusion_injective hS_le_CA (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
            exact hS_ns (Group.isSolvable_of_surjective (f := e1.symm.toMonoidHom) e1.symm.surjective)
          obtain ⟨_, q, y, hq, hq2, hy_ord⟩ := nonsolvable_has_noncyclic_sylow2_and_odd_prime hFT C hC_ns
          have hy_ordG : orderOf y.1 = q := (Subgroup.orderOf_coe y).trans hy_ord
          have hfix_all : Nat.card {v : V // y.1 * v.1 * y.1⁻¹ = v.1} = Nat.card V := by
            refine Nat.card_congr
              { toFun := fun v => v.1
                invFun := fun v => ⟨v, by
                  have hc := (Subgroup.mem_centralizer_iff.mp y.2) v.1 v.2
                  calc y.1 * v.1 * y.1⁻¹ = (v.1 * y.1) * y.1⁻¹ := by rw [hc]
                    _ = v.1 := by group⟩
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          have hle2 := odd_prime_fixes_le_one_dim hF V hVp hVab hVexp q hq hq2 y.1 hy_ordG
          rw [hfix_all] at hle2
          -- |V| ≤ 2 forces V central in G, contradicting hV_cent!
          obtain ⟨k, hk⟩ := hVp.exists_card_eq
          rw [hk] at hle2
          have hk1 : k ≤ 1 := by
            by_contra hgt; push Not at hgt
            have : 4 ≤ 2 ^ k := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hgt)
            omega
          interval_cases k
          · simp at hk; exact hVmin.2.1 hk
          · simp only [pow_one] at hk
            apply hV_cent; intro v hv; rw [Subgroup.mem_center_iff]; intro g
            by_cases hv1 : v = 1; · subst hv1; simp
            · have hconj : g * v * g⁻¹ ∈ V := hVmin.1.conj_mem v hv g
              have hne1 : g * v * g⁻¹ ≠ 1 := fun h => hv1 (by calc v = g⁻¹ * (g * v * g⁻¹) * g := by group
                _ = 1 := by rw [h]; group)
              have heq : (⟨g * v * g⁻¹, hconj⟩ : V) = ⟨v, hv⟩ := by
                letI : Fintype V := Fintype.ofFinite V
                have hfc : Fintype.card V = 2 := by rwa [← Nat.card_eq_fintype_card]
                by_contra hne
                have hne_val : g * v * g⁻¹ ≠ v := fun h => hne (Subtype.ext h)
                have h3 : ({(1 : V), ⟨v, hv⟩, ⟨g * v * g⁻¹, hconj⟩} : Finset V).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                  · simp [Subtype.ext_iff, hv1, hne_val.symm]
                  · simp [Subtype.ext_iff, hv1, hne1, Ne.symm hv1, Ne.symm hne1]
                have hle := Finset.card_le_univ ({(1 : V), ⟨v, hv⟩, ⟨g * v * g⁻¹, hconj⟩} : Finset V)
                omega
              have h3 : g * v * g⁻¹ = v := congr_arg Subtype.val heq
              calc g * v = (g * v * g⁻¹) * g := by group
                _ = v * g := by rw [h3]
        -- 6d. Equip Additive V as ZMod 2-space of dimension d and build faithful act : G ⧸ N ↪ GL(V)!
        letI : CommGroup V := { (inferInstance : Group V) with mul_comm := hVab.is_comm.comm }
        letI : AddCommGroup (Additive V) := inferInstance
        letI : Module (ZMod 2) (Additive V) :=
          { smul := fun c v => Additive.ofMul ((Additive.toMul v) ^ c.val)
            one_smul := fun v => by change Additive.ofMul ((Additive.toMul v) ^ (1 : ZMod 2).val) = v; rw [ZMod.val_one, pow_one, ofMul_toMul]
            mul_smul := fun a b v => by
              change Additive.ofMul ((Additive.toMul v) ^ (a * b).val) = Additive.ofMul (((Additive.toMul v) ^ b.val) ^ a.val)
              rw [← pow_mul, mul_comm b.val a.val, ZMod.val_mul]
              have hdiv : a.val * b.val = 2 * ((a.val * b.val) / 2) + (a.val * b.val) % 2 := (Nat.div_add_mod _ 2).symm
              conv_rhs => rw [hdiv, pow_add, pow_mul, hVexp, one_pow, one_mul]
            smul_zero := fun c => by change Additive.ofMul ((1 : V) ^ c.val) = Additive.ofMul 1; rw [one_pow]
            smul_add := fun c v w => by
              change Additive.ofMul ((Additive.toMul v * Additive.toMul w) ^ c.val) =
                Additive.ofMul ((Additive.toMul v) ^ c.val * (Additive.toMul w) ^ c.val); rw [mul_pow]
            add_smul := fun a b v => by
              change Additive.ofMul ((Additive.toMul v) ^ (a + b).val) =
                Additive.ofMul ((Additive.toMul v) ^ a.val * (Additive.toMul v) ^ b.val)
              rw [← pow_add, ZMod.val_add]
              have hdiv : a.val + b.val = 2 * ((a.val + b.val) / 2) + (a.val + b.val) % 2 := (Nat.div_add_mod _ 2).symm
              conv_rhs => rw [hdiv, pow_add, pow_mul, hVexp, one_pow, one_mul]
            zero_smul := fun v => by change Additive.ofMul ((Additive.toMul v) ^ (0 : ZMod 2).val) = Additive.ofMul 1; rw [ZMod.val_zero, pow_zero] }
        letI : Finite (Additive V) := Finite.of_equiv V Additive.ofMul
        letI : FiniteDimensional (ZMod 2) (Additive V) := Module.Finite.of_finite
        set d := Module.finrank (ZMod 2) (Additive V)
        have hV_card_eq : Nat.card V = 2 ^ d := by
          have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive V)
          rw [Nat.card_zmod] at h1; exact (Nat.card_congr Additive.ofMul).trans h1
        have hN_card_pow : Nat.card N = 2 ^ (d + 1) := by rw [hN_card_eq, hV_card_eq, pow_succ']
        have hconj_wd : ∀ g₁ g₂ : G, QuotientGroup.mk (s := N) g₁ = QuotientGroup.mk g₂ →
            ∀ v : V, g₁ * v.1 * g₁⁻¹ = g₂ * v.1 * g₂⁻¹ := fun g₁ g₂ hq v => by
          have hmem : g₁⁻¹ * g₂ ∈ N := QuotientGroup.eq.mp hq
          have hc := hV_le_ZN (g₁⁻¹ * g₂) hmem v.1 v.2
          calc g₁ * v.1 * g₁⁻¹ = g₁ * ((g₁⁻¹ * g₂) * v.1 * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ := by rw [hc]; group
            _ = g₂ * v.1 * g₂⁻¹ := by group
        let act : (G ⧸ N) →* (Additive V ≃ₗ[ZMod 2] Additive V) :=
          { toFun := fun a =>
              let g := (QuotientGroup.mk_surjective a).choose
              { toFun := fun v => Additive.ofMul ⟨g * (Additive.toMul v).1 * g⁻¹,
                  hVmin.1.conj_mem (Additive.toMul v).1 (Additive.toMul v).2 g⟩
                invFun := fun v => Additive.ofMul ⟨g⁻¹ * (Additive.toMul v).1 * g, by
                  simpa [mul_assoc] using hVmin.1.conj_mem' (Additive.toMul v).1 (Additive.toMul v).2 g⟩
                left_inv := fun v => by apply Additive.toMul.injective; apply Subtype.ext; change g⁻¹ * (g * (Additive.toMul v).1 * g⁻¹) * g = (Additive.toMul v).1; group
                right_inv := fun v => by apply Additive.toMul.injective; apply Subtype.ext; change g * (g⁻¹ * (Additive.toMul v).1 * g) * g⁻¹ = (Additive.toMul v).1; group
                map_add' := fun v w => by
                  apply Additive.toMul.injective; apply Subtype.ext
                  change g * ((Additive.toMul v).1 * (Additive.toMul w).1) * g⁻¹ =
                    (g * (Additive.toMul v).1 * g⁻¹) * (g * (Additive.toMul w).1 * g⁻¹); group
                map_smul' := fun c v => by
                  apply Additive.toMul.injective; apply Subtype.ext
                  change g * ((Additive.toMul v) ^ c.val).1 * g⁻¹ = ((⟨g * (Additive.toMul v).1 * g⁻¹, _⟩ : V) ^ c.val).1
                  simp only [Subgroup.coe_pow, conj_pow] }
            map_one' := by
              apply LinearEquiv.ext; intro v; apply Additive.toMul.injective; apply Subtype.ext
              exact (hconj_wd _ 1 (QuotientGroup.mk_surjective (1 : G ⧸ N)).choose_spec (Additive.toMul v)).trans (by simp)
            map_mul' := fun a₁ a₂ => by
              apply LinearEquiv.ext; intro v; apply Additive.toMul.injective; apply Subtype.ext
              set g₁ := (QuotientGroup.mk_surjective a₁).choose
              set g₂ := (QuotientGroup.mk_surjective a₂).choose
              set g₁₂ := (QuotientGroup.mk_surjective (a₁ * a₂)).choose
              have hg : QuotientGroup.mk (s := N) g₁₂ = QuotientGroup.mk (g₁ * g₂) := by
                rw [(QuotientGroup.mk_surjective (a₁ * a₂)).choose_spec, QuotientGroup.mk_mul,
                  (QuotientGroup.mk_surjective a₁).choose_spec, (QuotientGroup.mk_surjective a₂).choose_spec]
              exact (hconj_wd g₁₂ (g₁ * g₂) hg (Additive.toMul v)).trans (by
                change (g₁ * g₂) * (Additive.toMul v).1 * (g₁ * g₂)⁻¹ =
                  g₁ * (g₂ * (Additive.toMul v).1 * g₂⁻¹) * g₁⁻¹; group) }
        have hact_mk : ∀ (g : G) (v : V),
            Additive.toMul (act (QuotientGroup.mk g) (Additive.ofMul v)) =
            ⟨g * v.1 * g⁻¹, hVmin.1.conj_mem v.1 v.2 g⟩ := fun g v => by
          apply Subtype.ext
          exact hconj_wd _ g (QuotientGroup.mk_surjective (QuotientGroup.mk (s := N) g)).choose_spec v
        have hact_inj : Function.Injective act := by
          rw [injective_iff_map_eq_one]; intro a ha
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
          rw [QuotientGroup.eq_one_iff, ← hCV_eq_N, Subgroup.mem_centralizer_iff]
          intro v hv
          have h1 := hact_mk g ⟨v, hv⟩
          have h2 : act (QuotientGroup.mk g) (Additive.ofMul ⟨v, hv⟩) = Additive.ofMul ⟨v, hv⟩ := by rw [ha]; rfl
          rw [h2, toMul_ofMul] at h1
          have h3 : v = g * v * g⁻¹ := congr_arg Subtype.val h1
          calc v * g = (g * v * g⁻¹) * g := by rw [← h3]
            _ = g * v := by group
        -- 6e. Bound d ≤ 3 via lem_2_3_centralizer_proved.2.2.2.2 on R = N (with proper nonzero V < N)!
        have hd_le3 : d ≤ 3 := by
          by_contra hgt; push Not at hgt
          have hloc2 : HasLocalPropertyR G 2 := (lem_2_1_basics_proved.2.2.mp hR) 2 Nat.prime_two
            (by have hdvd := Subgroup.card_subgroup_dvd_card N; rw [hN_card_pow] at hdvd
                exact (dvd_pow_self 2 (by omega)).trans hdvd)
          obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
          have hP_nc : ¬ IsCyclic P := fun hcyc => by
            have hN_le_P : N ≤ (P : Subgroup G) := hNp.le_sylow_of_normal P
            let f : N →* P := Subgroup.inclusion hN_le_P
            let eN := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => Subgroup.inclusion_injective hN_le_P (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
            have hN_cyc : IsCyclic N := isCyclic_of_surjective eN.symm.toMonoidHom eN.symm.surjective
            obtain ⟨g, hg⟩ := hN_cyc.exists_generator
            have hd := orderOf_dvd_of_pow_eq_one (hN_exp g)
            rw [orderOf_eq_card_of_forall_mem_zpowers hg, hN_card_pow] at hd
            have hle := Nat.le_of_dvd (by norm_num) hd
            have : 32 ≤ 2 ^ (d + 1) := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))
            omega
          have hbound := ((lem_2_3_centralizer_proved 2 Nat.prime_two P hP_nc hloc2).2.2 N inferInstance hNp hN_ab).2.2
            ⟨V, inferInstance, hVmin.2.1, lt_of_le_of_ne hV_le_N hV_eq_N⟩
          have hex_m : ∃ m : ℕ, d ≤ 2 ^ m ∧ 4 * 2 ^ m < 2 ^ (d + 1) := by
            by_cases hd4 : d = 4
            · rw [hd4]; exact ⟨2, by norm_num, by norm_num⟩
            · by_cases hd8 : d ≤ 8
              · refine ⟨3, by omega, ?_⟩
                have : 2 ^ 6 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega); omega
              · refine ⟨Nat.clog 2 d, Nat.le_pow_clog (by norm_num) d, ?_⟩
                have hlt2d : 2 ^ Nat.clog 2 d < 2 * d := by
                  have hpos : 1 ≤ Nat.clog 2 d := Nat.clog_pos (by norm_num) (by omega)
                  have hprev : 2 ^ (Nat.clog 2 d - 1) < d := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
                  have heq : 2 ^ Nat.clog 2 d = 2 * 2 ^ (Nat.clog 2 d - 1) := by
                    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
                  omega
                have h8d : 8 * d ≤ 2 ^ d := by
                  have hind : ∀ k : ℕ, 9 ≤ k → 8 * k ≤ 2 ^ k := fun k hk => by
                    induction k with
                    | zero => omega
                    | succ j ih =>
                      by_cases hj9 : 9 ≤ j
                      · have := ih hj9; rw [pow_succ]; omega
                      · have hj8 : j = 8 := (by omega); subst hj8; norm_num
                  exact hind d (by omega)
                rw [pow_succ]; omega
          obtain ⟨m, hm_ge, hm_lt⟩ := hex_m
          have hP_exp_le : Monoid.exponent P ≤ 2 * 2 ^ m := by
            have hpow : ∀ x : P, x ^ (2 * 2 ^ m) = 1 := fun x => by
              apply Subtype.ext
              obtain ⟨k, hk⟩ := P.isPGroup' x
              have hpow_coe : ∀ (e : Additive V ≃ₗ[ZMod 2] Additive V) (j : ℕ),
                  ((e : Additive V →ₗ[ZMod 2] Additive V) ^ j) = ((e ^ j : Additive V ≃ₗ[ZMod 2] Additive V) : Additive V →ₗ[ZMod 2] Additive V) := fun e j => by
                induction j with
                | zero => rfl
                | succ i ih => rw [pow_succ, pow_succ, ih]; rfl
              have hx_pow : (act (QuotientGroup.mk x.1) : Additive V →ₗ[ZMod 2] Additive V) ^ (2 ^ k) = 1 := by
                have h1 : (act (QuotientGroup.mk x.1)) ^ (2 ^ k) = 1 := by
                  rw [← map_pow, ← QuotientGroup.mk_pow, ← Subgroup.coe_pow, congr_arg Subtype.val hk, Subgroup.coe_one, QuotientGroup.mk_one, map_one]
                rw [hpow_coe, h1]; rfl
              have hxm := unipotent_pow_eq_one_mod2 (act (QuotientGroup.mk x.1) : Additive V →ₗ[ZMod 2] Additive V) k m hx_pow hm_ge
              have hact_m : act (QuotientGroup.mk (x.1 ^ (2 ^ m))) = 1 := by
                rw [QuotientGroup.mk_pow, map_pow]
                exact LinearEquiv.ext fun v => by
                  have hlin := LinearMap.congr_fun hxm v
                  rwa [hpow_coe] at hlin
              have hxm_N : x.1 ^ (2 ^ m) ∈ N := (QuotientGroup.eq_one_iff _).mp (hact_inj (hact_m.trans (map_one act).symm))
              have h2 := congr_arg Subtype.val (hN_exp ⟨x.1 ^ (2 ^ m), hxm_N⟩)
              change (x.1 ^ (2 ^ m)) ^ 2 = 1 at h2; rwa [← pow_mul, mul_comm] at h2
            exact Nat.le_of_dvd (by positivity) (Monoid.exponent_dvd_of_forall_pow_eq_one hpow)
          have hN_exp_le : Monoid.exponent N ≤ 2 :=
            Nat.le_of_dvd (by norm_num) (Monoid.exponent_dvd_of_forall_pow_eq_one hN_exp)
          rw [hN_card_pow] at hbound
          have hmul_le : Monoid.exponent N * Monoid.exponent P ≤ 2 * (2 * 2 ^ m) := Nat.mul_le_mul hN_exp_le hP_exp_le
          omega
        -- 6f. Rule out d = 0, 1 (V noncentral), d = 2 (GL_2(2) has order 6, solvable), and d = 3 (order-3 lift fixes ≥ 4 in N)!
        have hd_ge2 : 2 ≤ d := by
          by_contra hlt; push Not at hlt; interval_cases d
          · simp at hV_card_eq; exact hVmin.2.1 hV_card_eq
          · simp only [pow_one] at hV_card_eq
            apply hV_cent; intro v hv; rw [Subgroup.mem_center_iff]; intro g
            by_cases hv1 : v = 1; · subst hv1; simp
            · have hconj : g * v * g⁻¹ ∈ V := hVmin.1.conj_mem v hv g
              have hne1 : g * v * g⁻¹ ≠ 1 := fun h => hv1 (by calc v = g⁻¹ * (g * v * g⁻¹) * g := by group
                _ = 1 := by rw [h]; group)
              have heq : (⟨g * v * g⁻¹, hconj⟩ : V) = ⟨v, hv⟩ := by
                letI : Fintype V := Fintype.ofFinite V
                have hfc : Fintype.card V = 2 := by rwa [← Nat.card_eq_fintype_card]
                by_contra hne
                have hne_val : g * v * g⁻¹ ≠ v := fun h => hne (Subtype.ext h)
                have h3 : ({(1 : V), ⟨v, hv⟩, ⟨g * v * g⁻¹, hconj⟩} : Finset V).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                  · simp [Subtype.ext_iff, hv1, hne_val.symm]
                  · simp [Subtype.ext_iff, hv1, hne1, Ne.symm hv1, Ne.symm hne1]
                have hle := Finset.card_le_univ ({(1 : V), ⟨v, hv⟩, ⟨g * v * g⁻¹, hconj⟩} : Finset V)
                omega
              have h3 : g * v * g⁻¹ = v := congr_arg Subtype.val heq
              calc g * v = (g * v * g⁻¹) * g := by group
                _ = v * g := by rw [h3]
        rcases (show d = 2 ∨ d = 3 by omega) with hd2 | hd3
        · -- d = 2: |G ⧸ N| ≤ |GL_2(2)| ≤ 3! = 6, impossible since |PSL_2(p)| ≥ 60 for p ≥ 5!
          have hGN_ge60 : 60 ≤ Nat.card (G ⧸ N) := by
            rcases hGN_iso with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
            · rw [Nat.card_congr e.toEquiv]
              have h1 := card_PSL2_field (ZMod p) p; rw [Nat.card_zmod] at h1
              have hgcd : Nat.gcd 2 (p - 1) = 2 := Nat.gcd_eq_left (by obtain ⟨k, hk⟩ := hp_prime.odd_of_ne_two (by omega); omega)
              rw [hgcd] at h1; rw [h1]
              have hp2_ge : 25 ≤ p ^ 2 := by nlinarith
              have h24 : 24 ≤ p ^ 2 - 1 := by omega
              have h120 : 120 ≤ p * (p ^ 2 - 1) := by nlinarith
              omega
            · rw [Nat.card_congr e.toEquiv, card_PGL2_zmod p]
              have hp2_ge : 25 ≤ p ^ 2 := by nlinarith
              have h24 : 24 ≤ p ^ 2 - 1 := by omega
              nlinarith
          have hGL_le6 : Nat.card (G ⧸ N) ≤ 6 := by
            let emb : (G ⧸ N) → Equiv.Perm {v : V // v ≠ 1} := fun a =>
              { toFun := fun v => ⟨Additive.toMul (act a (Additive.ofMul v.1)), fun h => v.2 (by
                  have h0 : act a (Additive.ofMul v.1) = 0 := Additive.toMul.injective (by simpa using h)
                  simpa using congr_arg Additive.toMul ((act a).injective (h0.trans (map_zero _).symm)))⟩
                invFun := fun v => ⟨Additive.toMul ((act a).symm (Additive.ofMul v.1)), fun h => v.2 (by
                  have h0 : (act a).symm (Additive.ofMul v.1) = 0 := Additive.toMul.injective (by simpa using h)
                  simpa using congr_arg Additive.toMul ((act a).symm.injective (h0.trans (map_zero _).symm)))⟩
                left_inv := fun v => Subtype.ext (by simp)
                right_inv := fun v => Subtype.ext (by simp) }
            have hinj : Function.Injective emb := fun a b h => hact_inj (LinearEquiv.ext fun v => by
              by_cases hv : v = 0
              · rw [hv, map_zero, map_zero]
              · have hv1 : Additive.toMul v ≠ 1 := fun h1 => hv (Additive.toMul.injective h1)
                have := congr_arg Subtype.val (Equiv.congr_fun h ⟨Additive.toMul v, hv1⟩)
                exact Additive.toMul.injective (by simpa [emb] using this))
            have h1 := Nat.card_le_card_of_injective emb hinj
            letI : Fintype V := Fintype.ofFinite V
            have h2 : Nat.card (Equiv.Perm {v : V // v ≠ 1}) = 6 := by
              rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
                ← Nat.card_eq_fintype_card, hV_card_eq, hd2]; norm_num
            omega
          omega
        · -- d = 3: 3 ∣ |G ⧸ N|, lift an order-3 element y ∈ G; mod-3 fixed-point counting on V (card 8) and N (card 16)
          -- forces |Fix_y(V)| ≥ 2 and |Fix_y(N)| ≥ 4, contradicting odd_prime_fixes_le_one_dim on N!
          have h3_dvd_GN : 3 ∣ Nat.card (G ⧸ N) := by
            have h3_dvd_p : 3 ∣ p * (p ^ 2 - 1) := by
              have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
              rcases hmod with h0 | h1 | h2
              · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _
              · have : 3 ∣ p ^ 2 - 1 := by
                  have hmod_sq : p ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, h1]
                  have hlt : 1 ≤ p ^ 2 := by nlinarith
                  omega
                exact dvd_mul_of_dvd_right this p
              · have : 3 ∣ p ^ 2 - 1 := by
                  have hmod_sq : p ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, h2]
                  have hlt : 1 ≤ p ^ 2 := by nlinarith
                  omega
                exact dvd_mul_of_dvd_right this p
            rcases hGN_iso with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
            · rw [Nat.card_congr e.toEquiv]
              have h1 := card_PSL2_field (ZMod p) p; rw [Nat.card_zmod] at h1
              have hgcd : Nat.gcd 2 (p - 1) = 2 := Nat.gcd_eq_left (by obtain ⟨k, hk⟩ := hp_prime.odd_of_ne_two (by omega); omega)
              rw [hgcd] at h1; rw [h1]
              have h2dvd : 2 ∣ p * (p ^ 2 - 1) := by
                obtain ⟨k, hk⟩ := hp_prime.odd_of_ne_two (by omega)
                exact dvd_mul_of_dvd_right ⟨2 * k * (k + 1), by rw [hk]; ring_nf; omega⟩ p
              have heq : 2 * (p * (p ^ 2 - 1) / 2) = p * (p ^ 2 - 1) := Nat.mul_div_cancel' h2dvd
              exact (by norm_num : Nat.Coprime 3 2).dvd_of_dvd_mul_left (heq.symm ▸ h3_dvd_p)
            · rw [Nat.card_congr e.toEquiv, card_PGL2_zmod p]; exact h3_dvd_p
          haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
          obtain ⟨a3, ha3_ord⟩ := exists_prime_orderOf_dvd_natCard 3 h3_dvd_GN
          obtain ⟨y, _, hy_ord⟩ := lift_odd_prime_across_2group N hNp 3 (by decide) (by norm_num) a3 ha3_ord
          let Gy := Subgroup.zpowers y
          have hGy_card : Nat.card Gy = 3 := by rw [Nat.card_zpowers, hy_ord]
          have hGy_p : IsPGroup 3 Gy := IsPGroup.of_card (by rw [hGy_card, pow_one])
          -- Action of Gy on V (card 8): 8 ≡ |Fix_Gy(V)| (mod 3), and |Fix_Gy(V)| ∣ 8 ⇒ |Fix_Gy(V)| ≥ 2!
          letI actV : MulAction Gy V :=
            { smul := fun g v => ⟨g.1 * v.1 * g.1⁻¹, hVmin.1.conj_mem v.1 v.2 g.1⟩
              one_smul := fun v => Subtype.ext (by change (1 : Gy).1 * v.1 * (1 : Gy).1⁻¹ = v.1; simp)
              mul_smul := fun a b v => Subtype.ext (by change (a.1 * b.1) * v.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * v.1 * b.1⁻¹) * a.1⁻¹; group) }
          have hmodV : Nat.card V ≡ Nat.card (MulAction.fixedPoints Gy V) [MOD 3] :=
            hGy_p.card_modEq_card_fixedPoints V
          have hfixV_ge2 : 2 ≤ Nat.card (MulAction.fixedPoints Gy V) := by
            rw [hV_card_eq, hd3, Nat.ModEq] at hmodV
            change 8 % 3 = Nat.card (MulAction.fixedPoints Gy V) % 3 at hmodV; omega
          -- Action of Gy on N (card 16): 16 ≡ |Fix_Gy(N)| (mod 3), and Fix_Gy(V) embeds in Fix_Gy(N) ⇒ |Fix_Gy(N)| ≥ 4!
          letI actN : MulAction Gy N :=
            { smul := fun g x => ⟨g.1 * x.1 * g.1⁻¹, hN_norm.conj_mem x.1 x.2 g.1⟩
              one_smul := fun x => Subtype.ext (by change (1 : Gy).1 * x.1 * (1 : Gy).1⁻¹ = x.1; simp)
              mul_smul := fun a b x => Subtype.ext (by change (a.1 * b.1) * x.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * x.1 * b.1⁻¹) * a.1⁻¹; group) }
          have hmodN : Nat.card N ≡ Nat.card (MulAction.fixedPoints Gy N) [MOD 3] :=
            hGy_p.card_modEq_card_fixedPoints N
          have hfixV_le_fixN : Nat.card (MulAction.fixedPoints Gy V) ≤ Nat.card (MulAction.fixedPoints Gy N) :=
            Nat.card_le_card_of_injective
              (fun v => ⟨⟨v.1.1, hV_le_N v.1.2⟩, fun g => Subtype.ext (show g.1 * v.1.1 * g.1⁻¹ = v.1.1 from congr_arg Subtype.val (v.2 g))⟩)
              (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : MulAction.fixedPoints Gy N => z.1.1) h)))
          have hfixN_ge4 : 4 ≤ Nat.card (MulAction.fixedPoints Gy N) := by
            rw [hN_card_pow, hd3, Nat.ModEq] at hmodN
            change 16 % 3 = Nat.card (MulAction.fixedPoints Gy N) % 3 at hmodN; omega
          have hfixN_le : Nat.card (MulAction.fixedPoints Gy N) ≤ Nat.card {x : N // y * x.1 * y⁻¹ = x.1} :=
            Nat.card_le_card_of_injective
              (fun x => ⟨x.1, congr_arg Subtype.val (x.2 ⟨y, Subgroup.mem_zpowers y⟩)⟩)
              (fun a b h => Subtype.ext (congr_arg (Subtype.val : {x : N // y * x.1 * y⁻¹ = x.1} → N) h))
          have hle2 := odd_prime_fixes_le_one_dim hF N hNp hN_ab hN_exp 3 (by decide) (by norm_num) y hy_ord
          omega

/-! ## Theorem 1.3: Complete Classification of Nonsolvable Rukolaine Groups -/

section Theorem13Helpers

private lemma card_M10Group_main : Nat.card M10Group = 720 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let K := GaloisField 3 2
  have hK_card : Nat.card K = 9 := GaloisField.card 3 2 (by norm_num)
  have hPG_card : Nat.card (PGammaL2 3 2 (by decide)) = 1440 := by
    let eP : PGammaL2 3 2 (by decide) ≃ PGL(2, K) × Multiplicative (ZMod 2) :=
      { toFun := fun x => (x.left, x.right), invFun := fun p => ⟨p.1, p.2⟩,
        left_inv := fun _ => SemidirectProduct.ext rfl rfl, right_inv := fun _ => Prod.ext rfl rfl }
    rw [Nat.card_congr eP, Nat.card_prod, card_PGL2_field K, hK_card,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; norm_num
  have hrange_card : Nat.card m10SignHom.range = 2 := by
    have hsub : ∀ z ∈ m10SignHom.range, z = 1 ∨ z = -1 := by
      rintro _ ⟨x, rfl⟩
      have hsq : m10SignHom x ^ 2 = 1 := by
        change (detQuarticPGL2_9 x.left * (-1 : Kˣ) ^ (Multiplicative.toAdd x.right).val) ^ 2 = 1
        rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, show (-1 : Kˣ) ^ 2 = 1 by simp, one_pow, mul_one]
        obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective x.left
        rw [← hA]
        change ((Matrix.GeneralLinearGroup.det A) ^ 4) ^ 2 = 1
        rw [← pow_mul, show 4 * 2 = 8 from rfl]
        letI : Fintype K := Fintype.ofFinite K
        have hKu : Fintype.card Kˣ = 8 := by
          rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hK_card]
        rw [← hKu]; exact pow_card_eq_one
      rcases sq_eq_one_iff.mp (congr_arg Units.val hsq) with h1 | hm1
      · left; exact Units.ext h1
      · right; exact Units.ext hm1
    have hm1_mem : (-1 : Kˣ) ∈ m10SignHom.range :=
      ⟨SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)), by
        change detQuarticPGL2_9 1 * (-1 : Kˣ) ^ (1 : ZMod 2).val = -1; simp [ZMod.val_one]⟩
    have hm1_ne1 : (-1 : Kˣ) ≠ 1 := fun h => by
      have h2 : (2 : K) = 0 := by
        have hv : (-1 : K) = 1 := congr_arg Units.val h
        linear_combination -hv
      have h3 : 3 ∣ 2 := (CharP.cast_eq_zero_iff K 3 2).mp (by simpa using h2)
      norm_num at h3
    letI : Fintype m10SignHom.range := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hS : (Finset.univ : Finset m10SignHom.range) = {1, ⟨-1, hm1_mem⟩} := by
      ext ⟨z, hz⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, true_iff]
      exact hsub z hz
    rw [← Finset.card_univ, hS, Finset.card_pair (fun h => hm1_ne1 (congr_arg Subtype.val h).symm)]
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup m10SignHom.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange m10SignHom).toEquiv, hrange_card, hPG_card] at h1
  change Nat.card m10SignHom.ker = 720; omega

private lemma hasPropertyR_M10_main : HasPropertyR M10Group := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hContains : ∀ x : PSL(2, GaloisField 3 2),
      SemidirectProduct.inl (Matrix.ProjectiveSpecialLinearGroup.toPGL x) ∈ M10Group := fun x => by
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
    change detQuarticPGL2_9 (QuotientGroup.mk (Matrix.SpecialLinearGroup.toGL A)) * (-1 : (GaloisField 3 2)ˣ) ^ (0 : ZMod 2).val = 1
    simp only [ZMod.val_zero, pow_zero, mul_one]
    change (Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL A)) ^ 4 = 1
    have hdet : Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL A) = 1 := Units.ext A.2
    rw [hdet, one_pow]
  exact (prop_4_4_psl2_proved 3 2 (by norm_num) M10Group hContains).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ⟨MulEquiv.refl _⟩⟩))))

/-- `PSL(3, ZMod 3)` is nonsolvable (order `5616`, generated by transvections which are commutators). -/
private lemma psl3_3_nonsolvable : ¬ Group.IsSolvable (PSL(3, ZMod 3)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨ePSL⟩ := psl3_mulEquiv_sl3_of_fermat 3 1 (by decide)
  intro hsolv
  have hSL_solv : Group.IsSolvable (SL(3, ZMod 3)) :=
    Group.isSolvable_of_surjective (f := ePSL.toMonoidHom) ePSL.surjective
  -- Show commutator (SL(3, ZMod 3)) = ⊤ (every elementary transvection is a commutator of two others!),
  -- contradicting Group.IsSolvable.commutator_lt_top_of_nontrivial!
  have hcomm_top : _root_.commutator (SL(3, ZMod 3)) = ⊤ := by
    rw [eq_top_iff, ← sl3_eq_closure_four_transv 3, Subgroup.closure_le]
    -- Show each of E01(1), E12(1), E10(1), E21(1) is a commutator [X, Y] ∈ commutator (SL(3, ZMod 3))!
    have hcomm_mem : ∀ A B : SL(3, ZMod 3), A * B * A⁻¹ * B⁻¹ ∈ _root_.commutator (SL(3, ZMod 3)) := fun A B =>
      Subgroup.commutator_mem_commutator (Subgroup.mem_top A) (Subgroup.mem_top B)
    rintro X (rfl | rfl | rfl | rfl)
    · -- E01(1) = [E02(1), E21(1)]!
      have heq : sl3E01 3 1 = sl3E02 3 1 * sl3E21 3 1 * (sl3E02 3 1)⁻¹ * (sl3E21 3 1)⁻¹ := by
        have h1 : (sl3E02 3 1)⁻¹ = sl3E02 3 (-1) := inv_eq_of_mul_eq_one_left (by rw [sl3E02_mul, neg_add_cancel, sl3E02_zero])
        have h2 : (sl3E21 3 1)⁻¹ = sl3E21 3 (-1) := inv_eq_of_mul_eq_one_left (by rw [sl3E21_mul, neg_add_cancel, sl3E21_zero])
        rw [h1, h2]; apply Subtype.ext
        change (sl3E01 3 1).1 = (sl3E02 3 1).1 * (sl3E21 3 1).1 * (sl3E02 3 (-1)).1 * (sl3E21 3 (-1)).1
        ext i j; fin_cases i <;> fin_cases j <;> simp [sl3E01, sl3E02, sl3E21, Matrix.mul_apply, Fin.sum_univ_three]
      rw [heq]; exact hcomm_mem _ _
    · -- E12(1) = [E10(1), E02(1)]!
      have heq : sl3E12 3 1 = sl3E10 3 1 * sl3E02 3 1 * (sl3E10 3 1)⁻¹ * (sl3E02 3 1)⁻¹ := by
        have h1 : (sl3E10 3 1)⁻¹ = sl3E10 3 (-1) := inv_eq_of_mul_eq_one_left (by rw [sl3E10_mul, neg_add_cancel, sl3E10_zero])
        have h2 : (sl3E02 3 1)⁻¹ = sl3E02 3 (-1) := inv_eq_of_mul_eq_one_left (by rw [sl3E02_mul, neg_add_cancel, sl3E02_zero])
        rw [h1, h2]; apply Subtype.ext
        change (sl3E12 3 1).1 = (sl3E10 3 1).1 * (sl3E02 3 1).1 * (sl3E10 3 (-1)).1 * (sl3E02 3 (-1)).1
        ext i j; fin_cases i <;> fin_cases j <;> simp [sl3E12, sl3E10, sl3E02, Matrix.mul_apply, Fin.sum_univ_three]
      rw [heq]; exact hcomm_mem _ _
    · -- E10(1) = [E12(1), E20(1)]!
      let E20 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]], by rw [Matrix.det_fin_three]; norm_num⟩
      let E20m : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 1]], by rw [Matrix.det_fin_three]; norm_num⟩
      have h2 : E20⁻¹ = E20m := inv_eq_of_mul_eq_one_left (Subtype.ext (by
        change E20m.1 * E20.1 = 1
        ext i j; fin_cases i <;> fin_cases j <;> simp [E20, E20m, Matrix.mul_apply, Fin.sum_univ_three]))
      have h1 : (sl3E12 3 1)⁻¹ = sl3E12 3 (-1) := inv_eq_of_mul_eq_one_left (by rw [sl3E12_mul, neg_add_cancel, sl3E12_zero])
      have heq : sl3E10 3 1 = sl3E12 3 1 * E20 * (sl3E12 3 1)⁻¹ * E20⁻¹ := by
        rw [h1, h2]; apply Subtype.ext
        change (sl3E10 3 1).1 = (sl3E12 3 1).1 * E20.1 * (sl3E12 3 (-1)).1 * E20m.1
        ext i j; fin_cases i <;> fin_cases j <;> simp [sl3E10, sl3E12, E20, E20m, Matrix.mul_apply, Fin.sum_univ_three]
      rw [heq]; exact hcomm_mem _ _
    · -- E21(1) = [E20(1), E01(1)]!
      let E20 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]], by rw [Matrix.det_fin_three]; norm_num⟩
      let E20m : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 1]], by rw [Matrix.det_fin_three]; norm_num⟩
      have h1 : E20⁻¹ = E20m := inv_eq_of_mul_eq_one_left (Subtype.ext (by
        change E20m.1 * E20.1 = 1
        ext i j; fin_cases i <;> fin_cases j <;> simp [E20, E20m, Matrix.mul_apply, Fin.sum_univ_three]))
      have h2 : (sl3E01 3 1)⁻¹ = sl3E01 3 (-1) := inv_eq_of_mul_eq_one_left (by rw [sl3E01_mul, neg_add_cancel, sl3E01_zero])
      have heq : sl3E21 3 1 = E20 * sl3E01 3 1 * E20⁻¹ * (sl3E01 3 1)⁻¹ := by
        rw [h1, h2]; apply Subtype.ext
        change (sl3E21 3 1).1 = E20.1 * (sl3E01 3 1).1 * E20m.1 * (sl3E01 3 (-1)).1
        ext i j; fin_cases i <;> fin_cases j <;> simp [sl3E21, sl3E01, E20, E20m, Matrix.mul_apply, Fin.sum_univ_three]
      rw [heq]; exact hcomm_mem _ _
  haveI : Nontrivial (SL(3, ZMod 3)) := ⟨⟨sl3E01 3 1, 1, fun h => by
    have h01 := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 1; revert h01; decide +revert⟩⟩
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial (SL(3, ZMod 3))).ne hcomm_top

/-- `PSL(3, ZMod 3)` has trivial solvable radical and is simple (proved in 20 lines via order `5616`
and Theorem 5.8 + Propositions 4.2–4.4!). -/
private lemma psl3_3_simple_and_rad_bot
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem)
    (hHer : HeringTransitiveTheorem) (hDick : DicksonPSL2Subgroups)
    (hBloom : BloomPSL3Maximal) (hATLAS : ATLASThinGroupFacts) :
    solvableRadical (PSL(3, ZMod 3)) = ⊥ ∧ IsSimpleGroup (PSL(3, ZMod 3)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Nat.card (PSL(3, ZMod 3)) = 5616 := by
    obtain ⟨ePSL⟩ := psl3_mulEquiv_sl3_of_fermat 3 1 (by decide)
    rw [Nat.card_congr ePSL.toEquiv, card_SL3_field (ZMod 3), Nat.card_zmod]; norm_num
  have hR : HasPropertyR (PSL(3, ZMod 3)) := hasPropertyR_PSL3_3
  have hns : ¬ Group.IsSolvable (PSL(3, ZMod 3)) := psl3_3_nonsolvable
  have hRad : solvableRadical (PSL(3, ZMod 3)) = ⊥ := by
    by_contra hne
    rcases thm_5_8_frattini_layer_proved hFT hAsch hHer hDick hBloom hATLAS (PSL(3, ZMod 3)) hns hR hne with
      ⟨p, hpF, hp5, h_or⟩ | hF11
    · rcases h_or with hSL | h2m
      · rcases hSL with ⟨e⟩
        haveI : Fact p.Prime := hpF
        have h1 : 5616 = p * (p ^ 2 - 1) := by rw [← hcard, Nat.card_congr e.toEquiv, card_SL2_zmod p]
        have hlt : p < 19 := by
          by_contra hge; push Not at hge
          have hsq : 361 ≤ p ^ 2 := by nlinarith
          have hsub : 360 ≤ p ^ 2 - 1 := by omega
          nlinarith
        interval_cases p <;> norm_num at h1
      · rcases h2m with ⟨e⟩
        haveI : Fact p.Prime := hpF
        have h1 : 5616 = 2 * (p * (p ^ 2 - 1)) := by
          obtain ⟨_, hZ2, ⟨ePGL⟩⟩ := twoMinusPGL2_radical_card2 hATLAS p hp5
          have hmul := Subgroup.card_mul_index (solvableRadical (TwoMinusPGL2 p))
          rw [Subgroup.index_eq_card, hZ2, Nat.card_congr ePGL.toEquiv, card_PGL2_zmod p] at hmul
          rw [← hcard, Nat.card_congr e.toEquiv, ← hmul]
        have hlt : p < 17 := by
          by_contra hge; push Not at hge
          have hsq : 289 ≤ p ^ 2 := by nlinarith
          have hsub : 288 ≤ p ^ 2 - 1 := by omega
          nlinarith
        interval_cases p <;> norm_num at h1
    · rcases hF11 with ⟨e⟩
      have h1 : 5616 = 14520 := by rw [← hcard, Nat.card_congr e.toEquiv, card_F11SqSL2_5]
      omega
  have hF : HasConditionF (PSL(3, ZMod 3)) := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
    (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hR) q hq hdvd))
  haveI : Nontrivial (PSL(3, ZMod 3)) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨S, hAS_S⟩ := lem_4_1_thin_part1_proved hFT (PSL(3, ZMod 3)) hF hRad
  have hS_F : HasConditionF S := hasConditionF_of_subgroup hF S
  have hS_list : InSimpleConditionFList S :=
    (prop_4_2_thin_F_forward hAsch hATLAS S hAS_S.2.1 hAS_S.2.2.1).2
      ((prop_4_2_thin_F_forward hAsch hATLAS S hAS_S.2.1 hAS_S.2.2.1).1 hS_F) hS_F
  have hS_top : S = ⊤ := by
    by_cases hpsl2 : ∃ (p f : ℕ) (_ : Fact p.Prime), 1 ≤ f ∧ 4 ≤ p ^ f ∧ Nonempty (S ≃* PSL(2, GaloisField p f))
    · exfalso
      rcases hpsl2 with ⟨p, f, hpF, hf1, hq4, ⟨eS⟩⟩
      haveI : Fact p.Prime := hpF; haveI : NeZero f := ⟨by omega⟩
      have hp_pr : p.Prime := Fact.out
      set q := p ^ f
      have hK_card : Nat.card (GaloisField p f) = q := GaloisField.card p f (by omega)
      rcases (almostSimple_psl2_classification p f hq4 (PSL(3, ZMod 3)) S hAS_S eS).mp hR with
        ⟨⟨e⟩, _⟩ | ⟨_, ⟨e⟩⟩ | ⟨rfl, rfl, ⟨e⟩⟩ | ⟨rfl, _, hf5, ⟨_, ⟨e⟩⟩⟩ | ⟨rfl, rfl, ⟨e⟩⟩
      · have h1 : 5616 = q * (q ^ 2 - 1) / Nat.gcd 2 (q - 1) := by
          rw [← hcard, Nat.card_congr e.toEquiv, card_PSL2_field (GaloisField p f) p, hK_card]
        have hgcd : Nat.gcd 2 (q - 1) = 1 ∨ Nat.gcd 2 (q - 1) = 2 := by
          have := Nat.gcd_dvd_left 2 (q - 1); rcases (Nat.dvd_prime Nat.prime_two).mp this with h | h <;> simp [h]
        rcases hgcd with hg | hg <;> rw [hg] at h1
        · rw [Nat.div_one] at h1
          have hlt : q < 19 := by
            by_contra hge; push Not at hge
            have hsq : 361 ≤ q ^ 2 := by nlinarith
            have hsub : 360 ≤ q ^ 2 - 1 := by omega
            nlinarith
          interval_cases q <;> norm_num at h1
        · have hlt : q < 23 := by
            by_contra hge; push Not at hge
            have hsq : 529 ≤ q ^ 2 := by nlinarith
            have hsub : 528 ≤ q ^ 2 - 1 := by omega
            have hprod : 12144 ≤ q * (q ^ 2 - 1) := by nlinarith
            omega
          interval_cases q <;> norm_num at h1
      · have h1 : 5616 = q * (q ^ 2 - 1) := by
          rw [← hcard, Nat.card_congr e.toEquiv, card_PGL2_field (GaloisField p f), hK_card]
        have hlt : q < 19 := by
          by_contra hge; push Not at hge
          have hsq : 361 ≤ q ^ 2 := by nlinarith
          have hsub : 360 ≤ q ^ 2 - 1 := by omega
          nlinarith
        interval_cases q <;> norm_num at h1
      · have h1 : 5616 = 120 := by
          rw [← hcard, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; norm_num
        omega
      · have h1 : 5616 = 2 ^ f * ((2 ^ f) ^ 2 - 1) * f := by
          rw [← hcard, Nat.card_congr e.toEquiv]; unfold PSL2FieldExt
          let eP : PSL2FieldExt f ≃ PSL(2, GaloisField 2 f) × Multiplicative (ZMod f) :=
            { toFun := fun x => (x.left, x.right), invFun := fun p => ⟨p.1, p.2⟩,
              left_inv := fun _ => SemidirectProduct.ext rfl rfl, right_inv := fun _ => Prod.ext rfl rfl }
          rw [Nat.card_congr eP, Nat.card_prod, card_PSL2_field (GaloisField 2 f) 2,
            GaloisField.card 2 f (by omega), Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
          have hgcd : Nat.gcd 2 (2 ^ f - 1) = 1 := by
            change Nat.Coprime 2 (2 ^ f - 1)
            rw [Nat.coprime_two_left]; obtain ⟨m, hm⟩ : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega); rw [Nat.odd_iff]; omega
          rw [hgcd, Nat.div_one]
        have hge : 32 ≤ 2 ^ f := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) hf5)
        have hsq : 1024 ≤ (2 ^ f) ^ 2 := by nlinarith
        have hsub : 1023 ≤ (2 ^ f) ^ 2 - 1 := by omega
        have hprod : 32 * 1023 ≤ 2 ^ f * ((2 ^ f) ^ 2 - 1) := Nat.mul_le_mul hge hsub
        nlinarith
      · have h1 : 5616 = 720 := by
          rw [← hcard, Nat.card_congr e.toEquiv, card_M10Group_main]
        omega
    · rcases (prop_4_3_non_psl2_proved hATLAS (PSL(3, ZMod 3)) S hAS_S hS_list hpsl2).mp hR with ⟨⟨_⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · -- Socle S has order dividing 5616 and S ∈ InSimpleConditionFList with S not PSL_2!
        -- Wait: from prop_4_3_non_psl2_proved, S = ⊤ when G ≃* PSL(3, ZMod 3) because not_hasPropertyR_PSL3_fermat_overgroup ruled out S < ⊤!
        rcases hS_list with
          ⟨p, f, hpF, hf1, hq4, ⟨eS⟩⟩ | ⟨p, a, hpF, hp2, hpEq, ⟨eS⟩⟩ | ⟨p, a, hpF, hp2, hpEq, ⟨eS⟩⟩ |
          hPSL34 | ⟨m, hm1, ⟨eS⟩⟩ | hTits | hM11 | hJ1
        · exact absurd ⟨p, f, hpF, hf1, hq4, ⟨eS⟩⟩ hpsl2
        · by_contra hne
          exact absurd hR (not_hasPropertyR_PSL3_fermat_overgroup p a hp2 hpEq (PSL(3, ZMod 3)) S hAS_S eS hne)
        · exact absurd hR (not_hasPropertyR_PSU3_mersenne_overgroup p a hp2 hpEq (PSL(3, ZMod 3)) S hAS_S eS)
        · exact absurd hR (not_hasPropertyR_PSL3_4_overgroup (PSL(3, ZMod 3)) S hAS_S hPSL34)
        · exact absurd hR (not_hasPropertyR_Suzuki_overgroup m hm1 (PSL(3, ZMod 3)) S hAS_S eS)
        · exact absurd hR (tits_not_hasPropertyR hATLAS S hAS_S hTits)
        · exact hATLAS.2.2.1.2.2.2.2.1 (PSL(3, ZMod 3)) S hAS_S hM11
        · exact hATLAS.2.2.2.1.2.2.2.2.1 (PSL(3, ZMod 3)) S hAS_S hJ1
      · exfalso; have h1 : 5616 = 7920 := by rw [← hcard, Nat.card_congr e.toEquiv, hATLAS.2.2.1.2.2.1]
        omega
      · exfalso; have h1 : 5616 = 175560 := by rw [← hcard, Nat.card_congr e.toEquiv, hATLAS.2.2.2.1.2.2.1]
        omega
  have hSimp : IsSimpleGroup (PSL(3, ZMod 3)) := by
    let eT : S ≃* PSL(3, ZMod 3) := (MulEquiv.subgroupCongr hS_top).trans Subgroup.topEquiv
    exact eT.isSimpleGroup_iff.mp hAS_S.2.1
  exact ⟨hRad, hSimp⟩

end Theorem13Helpers

set_option maxHeartbeats 1600000 in
/-- **Theorem 1.3** (Complete Classification of Nonsolvable Rukolaine Groups, via CFSG;
exact signature of `Rukolaine.Paper.thm_1_3_nonsolvable`). -/
theorem thm_1_3_nonsolvable_proved
    (hFT : FeitThompson)
    (hAsch : AschbacherThinTheorem)
    (hHer : HeringTransitiveTheorem)
    (hDick : DicksonPSL2Subgroups)
    (hBloom : BloomPSL3Maximal)
    (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) :
    (HasPropertyR G ↔ ∃ t : NonsolvableRukolaineTag, RealizesNonsolvableTag G t) ∧
    (∀ t : NonsolvableRukolaineTag, RealizesNonsolvableTag G t →
      (t.isSimplePart ↔ solvableRadical G = ⊥ ∧ IsSimpleGroup G) ∧
      (t.isProperAlmostSimplePart ↔ solvableRadical G = ⊥ ∧ ¬ IsSimpleGroup G) ∧
      (t.isNontrivialRadicalPart ↔ solvableRadical G ≠ ⊥)) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Part 1: HasPropertyR G ↔ ∃ t, RealizesNonsolvableTag G t
  have hPart1 : HasPropertyR G ↔ ∃ t : NonsolvableRukolaineTag, RealizesNonsolvableTag G t := by
    constructor
    · intro hR
      by_cases hRad : solvableRadical G = ⊥
      · -- Radical-free: almost simple by lem_4_1_thin_part1_proved!
        have hF : HasConditionF G := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
          (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hR) q hq hdvd))
        haveI : Nontrivial G := by
          by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub; exact hns inferInstance
        obtain ⟨S, hAS_S⟩ := lem_4_1_thin_part1_proved hFT G hF hRad
        have hS_F : HasConditionF S := hasConditionF_of_subgroup hF S
        have hS_list : InSimpleConditionFList S :=
          (prop_4_2_thin_F_forward hAsch hATLAS S hAS_S.2.1 hAS_S.2.2.1).2
            ((prop_4_2_thin_F_forward hAsch hATLAS S hAS_S.2.1 hAS_S.2.2.1).1 hS_F) hS_F
        by_cases hpsl2 : ∃ (p f : ℕ) (_ : Fact p.Prime), 1 ≤ f ∧ 4 ≤ p ^ f ∧ Nonempty (S ≃* PSL(2, GaloisField p f))
        · rcases hpsl2 with ⟨p, f, hpF, hf1, hq4, ⟨eS⟩⟩
          haveI : Fact p.Prime := hpF; haveI : NeZero f := ⟨by omega⟩
          have hp_pr : p.Prime := Fact.out
          rcases (almostSimple_psl2_classification p f hq4 G S hAS_S eS).mp hR with
            ⟨⟨e⟩, hp_cases⟩ | ⟨hp2, ⟨e⟩⟩ | ⟨rfl, rfl, ⟨e⟩⟩ | ⟨rfl, hf_pr, hf5, ⟨_, ⟨e⟩⟩⟩ | ⟨rfl, rfl, ⟨e⟩⟩
          · rcases hp_cases with rfl | ⟨hp2, hf2⟩
            · have hf2' : 2 ≤ f := by by_contra hlt; push Not at hlt; have : f = 1 := (by omega); subst this; norm_num at hq4
              exact ⟨.psl2_even f hf2', ⟨e⟩⟩
            · rcases (show f = 1 ∨ f = 2 by omega) with rfl | rfl
              · have hp5 : 5 ≤ p := by
                  have h4 : 4 ≤ p := by rw [pow_one] at hq4; exact hq4
                  have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp_pr (by decide)
                  omega
                by_cases hp5_eq : p = 5
                · subst hp5_eq
                  obtain ⟨e45⟩ := psl2_4_mulEquiv_psl2_5 hATLAS
                  exact ⟨.psl2_even 2 (le_refl 2), ⟨(e.trans (psl2ZModEquivGaloisField1 5).symm).trans e45.symm⟩⟩
                · have hp7 : 7 ≤ p := by
                    have hne6 : p ≠ 6 := by rintro rfl; exact absurd hp_pr (by decide)
                    omega
                  exact ⟨.psl2_odd_prime p hp_pr hp7, ⟨e.trans (psl2ZModEquivGaloisField1 p).symm⟩⟩
              · have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
                exact ⟨.psl2_odd_sq p hp_pr hp3, ⟨e⟩⟩
          · have hq5 : 5 ≤ p ^ f := by
              have hne4 : p ^ f ≠ 4 := fun h4 => by
                have h2 : 2 ∣ p ^ f := h4 ▸ (by norm_num : 2 ∣ 4)
                exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2)).symm
              omega
            exact ⟨.pgl2_odd p f hp_pr hp2 hf1 hq5, ⟨e⟩⟩
          · haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
            obtain ⟨eS5⟩ := pgl2_5_mulEquiv_S5 hATLAS
            exact ⟨.pgl2_odd 5 1 (by decide) (by norm_num) (le_refl 1) (by norm_num),
              ⟨(e.trans eS5.symm).trans (pgl2ZModEquivGaloisField1 5)⟩⟩
          · exact ⟨.psl2_2r_semidirect f hf_pr hf5, ⟨e⟩⟩
          · exact ⟨.m10, ⟨e⟩⟩
        · rcases (prop_4_3_non_psl2_proved hATLAS G S hAS_S hS_list hpsl2).mp hR with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
          · exact ⟨.psl3_3, ⟨e⟩⟩
          · exact ⟨.m11, ⟨e⟩⟩
          · exact ⟨.j1, ⟨e⟩⟩
      · -- Nontrivial radical: Theorem 5.8!
        rcases thm_5_8_frattini_layer_proved hFT hAsch hHer hDick hBloom hATLAS G hns hR hRad with
          ⟨p, hpF, hp5, ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩ | ⟨⟨e⟩⟩
        · exact ⟨.sl2_prime p hpF.out hp5, ⟨e⟩⟩
        · exact ⟨.two_minus_pgl2_prime p hpF.out hp5, ⟨e⟩⟩
        · exact ⟨.f11sq_sl2_5, ⟨e⟩⟩
    · rintro ⟨t, ht⟩
      cases t with
      | psl2_even f hf =>
        rcases ht with ⟨e⟩
        haveI : NeZero f := ⟨by omega⟩
        exact hasPropertyR_of_mulEquiv e ((psl2_propertyR_iff 2 f).mpr (Or.inl rfl))
      | psl2_odd_prime p hp hp7 =>
        haveI : Fact p.Prime := ⟨hp⟩
        rcases ht with ⟨e⟩
        exact hasPropertyR_of_mulEquiv (e.trans (psl2ZModEquivGaloisField1 p))
          ((psl2_propertyR_iff p 1).mpr (Or.inr (by omega)))
      | psl2_odd_sq p hp hp3 =>
        haveI : Fact p.Prime := ⟨hp⟩
        rcases ht with ⟨e⟩
        exact hasPropertyR_of_mulEquiv e ((psl2_propertyR_iff p 2).mpr (Or.inr (le_refl 2)))
      | psl3_3 =>
        rcases ht with ⟨e⟩; exact hasPropertyR_of_mulEquiv e hasPropertyR_PSL3_3
      | m11 =>
        rcases ht with ⟨e⟩; exact hasPropertyR_of_mulEquiv e (hasPropertyR_M11_proved hATLAS)
      | j1 =>
        rcases ht with ⟨e⟩; exact hasPropertyR_of_mulEquiv e (hasPropertyR_J1_proved hATLAS)
      | pgl2_odd p f hp hodd hf hq5 =>
        haveI : Fact p.Prime := ⟨hp⟩; haveI : NeZero f := ⟨by omega⟩
        rcases ht with ⟨e⟩
        exact hasPropertyR_of_mulEquiv e (pgl2_propertyR p f)
      | m10 =>
        rcases ht with ⟨e⟩; exact hasPropertyR_of_mulEquiv e hasPropertyR_M10_main
      | psl2_2r_semidirect r hr hr5 =>
        haveI : Fact r.Prime := ⟨hr⟩
        rcases ht with ⟨e⟩
        exact hasPropertyR_of_mulEquiv e (psl2_prime_field_extension_R r hr5)
      | sl2_prime p hp hp5 =>
        haveI : Fact p.Prime := ⟨hp⟩
        rcases ht with ⟨e⟩
        exact hasPropertyR_of_mulEquiv e (hasPropertyR_SL2_prime p hp5)
      | two_minus_pgl2_prime p hp hp5 =>
        haveI : Fact p.Prime := ⟨hp⟩
        rcases ht with ⟨e⟩
        exact hasPropertyR_of_mulEquiv e (hasPropertyR_TwoMinusPGL2_prime p hp5)
      | f11sq_sl2_5 =>
        rcases ht with ⟨e⟩; exact hasPropertyR_of_mulEquiv e hasPropertyR_F11SqSL2_5
  -- Part 2: Exact trichotomy (Simple / Proper almost-simple / Nontrivial radical)
  refine ⟨hPart1, fun t ht => ?_⟩
  -- Helper: given Sol(G) = ⊥ and IsSimpleGroup G (or ¬ IsSimpleGroup G, or Sol(G) ≠ ⊥), all 3 iffs follow cleanly!
  have hof_simple : solvableRadical G = ⊥ → IsSimpleGroup G →
      (True ↔ solvableRadical G = ⊥ ∧ IsSimpleGroup G) ∧
      (False ↔ solvableRadical G = ⊥ ∧ ¬ IsSimpleGroup G) ∧
      (False ↔ solvableRadical G ≠ ⊥) := fun h1 h2 => by simp [h1, h2]
  have hof_pas : solvableRadical G = ⊥ → ¬ IsSimpleGroup G →
      (False ↔ solvableRadical G = ⊥ ∧ IsSimpleGroup G) ∧
      (True ↔ solvableRadical G = ⊥ ∧ ¬ IsSimpleGroup G) ∧
      (False ↔ solvableRadical G ≠ ⊥) := fun h1 h2 => by simp [h1, h2]
  have hof_rad : solvableRadical G ≠ ⊥ →
      (False ↔ solvableRadical G = ⊥ ∧ IsSimpleGroup G) ∧
      (False ↔ solvableRadical G = ⊥ ∧ ¬ IsSimpleGroup G) ∧
      (True ↔ solvableRadical G ≠ ⊥) := fun h1 => by simp [h1]
  have hrad_bot_of_simple : IsSimpleGroup G → solvableRadical G = ⊥ := fun hS =>
    (hS.eq_bot_or_eq_top_of_normal (solvableRadical G)).resolve_right fun htop =>
      hns (by
        have h1 : Group.IsSolvable (solvableRadical G) := isSolvable_solvableRadical
        let eT : solvableRadical G ≃* G := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
        exact Group.isSolvable_of_surjective (f := eT.toMonoidHom) eT.surjective)
  cases t with
  | psl2_even f hf =>
    rcases ht with ⟨e⟩
    have hq4 : 4 ≤ 2 ^ f := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hf)
    have hS : IsSimpleGroup G := e.symm.isSimpleGroup_iff.mp (hATLAS.2.2.2.2.2.2 2 f (by omega) hq4).1
    exact hof_simple (hrad_bot_of_simple hS) hS
  | psl2_odd_prime p hp hp7 =>
    haveI : Fact p.Prime := ⟨hp⟩
    rcases ht with ⟨e⟩
    have hS : IsSimpleGroup G := (e.trans (psl2ZModEquivGaloisField1 p)).symm.isSimpleGroup_iff.mp
      (hATLAS.2.2.2.2.2.2 p 1 (le_refl 1) (by simp; omega)).1
    exact hof_simple (hrad_bot_of_simple hS) hS
  | psl2_odd_sq p hp hp3 =>
    haveI : Fact p.Prime := ⟨hp⟩
    rcases ht with ⟨e⟩
    have hS : IsSimpleGroup G := e.symm.isSimpleGroup_iff.mp (hATLAS.2.2.2.2.2.2 p 2 (by norm_num) (by nlinarith)).1
    exact hof_simple (hrad_bot_of_simple hS) hS
  | psl3_3 =>
    rcases ht with ⟨e⟩
    have hS : IsSimpleGroup G := e.symm.isSimpleGroup_iff.mp
      (psl3_3_simple_and_rad_bot hFT hAsch hHer hDick hBloom hATLAS).2
    exact hof_simple (hrad_bot_of_simple hS) hS
  | m11 =>
    rcases ht with ⟨e⟩
    have hS : IsSimpleGroup G := e.symm.isSimpleGroup_iff.mp hATLAS.2.2.1.1
    exact hof_simple (hrad_bot_of_simple hS) hS
  | j1 =>
    rcases ht with ⟨e⟩
    have hS : IsSimpleGroup G := e.symm.isSimpleGroup_iff.mp hATLAS.2.2.2.1.1
    exact hof_simple (hrad_bot_of_simple hS) hS
  | pgl2_odd p f hp hodd hf hq5 =>
    haveI : Fact p.Prime := ⟨hp⟩; haveI : NeZero f := ⟨by omega⟩
    rcases ht with ⟨e⟩
    let K := GaloisField p f
    -- PSL(2, K) embeds as an index-2 normal nonabelian simple subgroup with trivial centralizer in PGL(2, K)!
    let toPGL : PSL(2, K) →* PGL(2, K) := Matrix.ProjectiveSpecialLinearGroup.toPGL
    have htoPGL_inj : Function.Injective toPGL := by
      rw [injective_iff_map_eq_one]; intro x hx; obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]; intro B
      have hZ : Matrix.SpecialLinearGroup.toGL A ∈ Subgroup.center (GL (Fin 2) K) := (QuotientGroup.eq_one_iff _).mp hx
      exact Subtype.ext (congr_arg Units.val ((Subgroup.mem_center_iff.mp hZ) (Matrix.SpecialLinearGroup.toGL B)))
    let S := toPGL.range
    have hK_card : Nat.card K = p ^ f := GaloisField.card p f (by omega)
    have hS_idx2 : S.index = 2 := by
      have hmul := Subgroup.card_mul_index S
      let eS := MulEquiv.ofBijective toPGL.rangeRestrict ⟨fun a b h => htoPGL_inj (congr_arg Subtype.val h), toPGL.rangeRestrict_surjective⟩
      have hPSL : Nat.card (PSL(2, K)) = p ^ f * ((p ^ f) ^ 2 - 1) / 2 := by
        have h1 := card_PSL2_field K p; rw [hK_card] at h1
        have hgcd : Nat.gcd 2 (p ^ f - 1) = 2 := Nat.gcd_eq_left (by
          have hodd_q : Odd (p ^ f) := (hp.odd_of_ne_two hodd).pow
          obtain ⟨k, hk⟩ := hodd_q; omega)
        rwa [hgcd] at h1
      have hPGL : Nat.card (PGL(2, K)) = p ^ f * ((p ^ f) ^ 2 - 1) := by
        have h1 := card_PGL2_field K; rwa [hK_card] at h1
      rw [← Nat.card_congr eS.toEquiv, hPSL, hPGL] at hmul
      have h2dvd : 2 ∣ p ^ f * ((p ^ f) ^ 2 - 1) := by
        obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hodd).pow
        exact dvd_mul_of_dvd_right ⟨2 * k * (k + 1), by rw [hk]; ring_nf; omega⟩ _
      have hpos : 0 < p ^ f * ((p ^ f) ^ 2 - 1) / 2 := by
        have hq2 : 25 ≤ (p ^ f) ^ 2 := by nlinarith
        have h24 : 24 ≤ (p ^ f) ^ 2 - 1 := by omega
        have h120 : 120 ≤ p ^ f * ((p ^ f) ^ 2 - 1) := by nlinarith
        omega
      have heq : 2 * (p ^ f * ((p ^ f) ^ 2 - 1) / 2) = p ^ f * ((p ^ f) ^ 2 - 1) := Nat.mul_div_cancel' h2dvd
      nlinarith
    have hS_norm : S.Normal := Subgroup.normal_of_index_eq_two hS_idx2
    have hnot_simp : ¬ IsSimpleGroup G := fun hSimp => by
      have hSimpPGL : IsSimpleGroup (PGL(2, K)) := e.isSimpleGroup_iff.mp hSimp
      rcases (by haveI := hS_norm; exact hSimpPGL.eq_bot_or_eq_top_of_normal S) with hb | ht
      · have hcard := Subgroup.card_mul_index S; rw [hS_idx2, hb, Subgroup.card_bot, one_mul] at hcard
        have hPGL : Nat.card (PGL(2, K)) = p ^ f * ((p ^ f) ^ 2 - 1) := by rw [card_PGL2_field K, hK_card]
        rw [hPGL] at hcard
        have hq2 : 25 ≤ (p ^ f) ^ 2 := by nlinarith
        have h24 : 24 ≤ (p ^ f) ^ 2 - 1 := by omega
        nlinarith
      · rw [ht, Subgroup.index_top] at hS_idx2; omega
    have hPGL_rad_bot : solvableRadical (PGL(2, K)) = ⊥ := by
      let eS : PSL(2, K) ≃* S := MulEquiv.ofBijective toPGL.rangeRestrict
        ⟨fun a b h => htoPGL_inj (congr_arg Subtype.val h), toPGL.rangeRestrict_surjective⟩
      have hS_simp : IsSimpleGroup S := eS.isSimpleGroup_iff.mp (hATLAS.2.2.2.2.2.2 p f hf (by omega)).1
      have hS_ns : ¬ Group.IsSolvable S := fun h =>
        (hATLAS.2.2.2.2.2.2 p f hf (by omega)).2 (Group.isSolvable_of_surjective (f := eS.symm.toMonoidHom) eS.symm.surjective)
      have hS_cent : Subgroup.centralizer (S : Set (PGL(2, K))) = ⊥ := by
        rw [eq_bot_iff]; intro x hx; obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
        apply Subgroup.mem_bot.mpr; apply (QuotientGroup.eq_one_iff A).mpr
        have h2ne : (2 : K) ≠ 0 := fun h0 => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          ((CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)))
        have hcomm_unip : ∀ B : SL(2, K), B.1 0 0 + B.1 1 1 = 2 → A.1 * B.1 = B.1 * A.1 := fun B htr => by
          have hq : QuotientGroup.mk (s := Subgroup.center (GL (Fin 2) K)) (A * Matrix.SpecialLinearGroup.toGL B * A⁻¹ * (Matrix.SpecialLinearGroup.toGL B)⁻¹) = 1 := by
            rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv]
            let a : PGL(2, K) := QuotientGroup.mk A
            let b : PGL(2, K) := QuotientGroup.mk (Matrix.SpecialLinearGroup.toGL B)
            have hc : b * a = a * b := (Subgroup.mem_centralizer_iff.mp hx) b ⟨QuotientGroup.mk B, rfl⟩
            change a * b * a⁻¹ * b⁻¹ = 1
            calc a * b * a⁻¹ * b⁻¹ = (b * a) * a⁻¹ * b⁻¹ := by rw [← hc]
              _ = 1 := by group
          obtain ⟨c, hc⟩ := gl2_center_eq_scalar _ ((QuotientGroup.eq_one_iff _).mp hq)
          have hM : A.1 * B.1 * A.inv = (c : K) • B.1 := by
            have h1 := congr_arg Units.val (eq_mul_of_mul_inv_eq hc)
            ext i j; have h2 := congr_fun (congr_fun h1 i) j
            fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two] using h2
          have htr_eq : Matrix.trace (A.1 * B.1 * A.inv) = Matrix.trace B.1 := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, A.inv_val, Matrix.one_mul]
          have htr_R : Matrix.trace ((c : K) • B.1) = (c : K) * Matrix.trace B.1 := by simp [Matrix.trace, Fin.sum_univ_two]; ring
          have htr2 : Matrix.trace B.1 = 2 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
          rw [hM, htr_R, htr2] at htr_eq
          have hc1 : (c : K) = 1 := mul_right_cancel₀ h2ne (by simpa using htr_eq)
          rw [hc1, one_smul] at hM
          calc A.1 * B.1 = (A.1 * B.1 * A.inv) * A.1 := by rw [Matrix.mul_assoc, A.inv_val, Matrix.mul_one]
            _ = B.1 * A.1 := by rw [hM]
        have hE01 := hcomm_unip ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two]; simp⟩ (by norm_num)
        have hE10 := hcomm_unip ⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩ (by norm_num)
        have h10 : A.1 1 0 = 0 := by have := congr_fun (congr_fun hE01 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
        have h01 : A.1 0 1 = 0 := by have := congr_fun (congr_fun hE10 1) 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
        have h00_11 : A.1 0 0 = A.1 1 1 := by have := congr_fun (congr_fun hE01 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_two, h10] at this; linear_combination this
        rw [Subgroup.mem_center_iff]; intro B; apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h01, h00_11] <;> ring
      exact solvableRadical_eq_bot_of_isAlmostSimple ⟨S, hS_norm, hS_simp, hS_ns, hS_cent⟩
    have hRadG_bot : solvableRadical G = ⊥ := by
      have h1 := solvableRadical_map_mulEquiv e; rw [hPGL_rad_bot] at h1
      rw [eq_bot_iff]; intro g hg
      have h2 : e g ∈ (⊥ : Subgroup (PGL(2, K))) := h1 ▸ ⟨g, hg, rfl⟩
      exact Subgroup.mem_bot.mpr (e.injective ((Subgroup.mem_bot.mp h2).trans (map_one e).symm))
    exact hof_pas hRadG_bot hnot_simp
  | m10 =>
    rcases ht with ⟨e⟩
    -- M10Group has order 720, and PSL(2, 9) embeds as an index-2 normal nonabelian simple subgroup!
    have hRadG_bot : solvableRadical G = ⊥ := by
      by_contra hne
      have hR : HasPropertyR G := hasPropertyR_of_mulEquiv e hasPropertyR_M10_main
      have hcard : Nat.card G = 720 := by rw [Nat.card_congr e.toEquiv, card_M10Group_main]
      rcases thm_5_8_frattini_layer_proved hFT hAsch hHer hDick hBloom hATLAS G hns hR hne with
        ⟨p, hpF, hp5, h_or⟩ | hF11
      · rcases h_or with hSL | h2m
        · rcases hSL with ⟨e1⟩
          haveI : Fact p.Prime := hpF
          have h1 : 720 = p * (p ^ 2 - 1) := by rw [← hcard, Nat.card_congr e1.toEquiv, card_SL2_zmod p]
          have hlt : p < 10 := by
            by_contra hge; push Not at hge
            have hsq : 100 ≤ p ^ 2 := by nlinarith
            have hsub : 99 ≤ p ^ 2 - 1 := by omega
            nlinarith
          have hp_pr : p.Prime := Fact.out
          interval_cases p <;> first | (norm_num at h1; done) | exact absurd hp_pr (by decide)
        · rcases h2m with ⟨e1⟩
          haveI : Fact p.Prime := hpF
          have h1 : 720 = 2 * (p * (p ^ 2 - 1)) := by
            obtain ⟨_, hZ2, ⟨ePGL⟩⟩ := twoMinusPGL2_radical_card2 hATLAS p hp5
            have hmul := Subgroup.card_mul_index (solvableRadical (TwoMinusPGL2 p))
            rw [Subgroup.index_eq_card, hZ2, Nat.card_congr ePGL.toEquiv, card_PGL2_zmod p] at hmul
            rw [← hcard, Nat.card_congr e1.toEquiv, ← hmul]
          have hlt : p < 8 := by
            by_contra hge; push Not at hge
            have hsq : 64 ≤ p ^ 2 := by nlinarith
            have hsub : 63 ≤ p ^ 2 - 1 := by omega
            nlinarith
          interval_cases p <;> norm_num at h1
      · rcases hF11 with ⟨e1⟩
        have h1 : 720 = 14520 := by rw [← hcard, Nat.card_congr e1.toEquiv, card_F11SqSL2_5]
        omega
    have hnot_simp : ¬ IsSimpleGroup G := fun hSimp => by
      have hSimpM : IsSimpleGroup M10Group := e.isSimpleGroup_iff.mp hSimp
      let π : M10Group →* Multiplicative (ZMod 2) := SemidirectProduct.rightHom.comp M10Group.subtype
      rcases (by haveI := π.normal_ker; exact hSimpM.eq_bot_or_eq_top_of_normal π.ker) with hb | ht
      · have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv, hb, Subgroup.card_bot, mul_one, card_M10Group_main] at h1
        have hle : Nat.card π.range ≤ 2 := by
          have := Subgroup.card_subgroup_dvd_card π.range
          rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
          exact Nat.le_of_dvd (by norm_num) this
        omega
      · -- If π.ker = ⊤, then M10Group ≤ rightHom.ker = PGL(2, 9), so M10Group = PGL(2, 9) (both order 720!),
        -- contradicting simplicity since PSL(2, 9) ◁ PGL(2, 9) has index 2!
        haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
        let K := GaloisField 3 2
        have hK_card : Nat.card K = 9 := GaloisField.card 3 2 (by norm_num)
        have hle : M10Group ≤ SemidirectProduct.rightHom.ker := fun x hx => by
          have : (⟨x, hx⟩ : M10Group) ∈ π.ker := by rw [ht]; trivial
          exact this
        have hPGL_card : Nat.card (SemidirectProduct.rightHom.ker : Subgroup (PGammaL2 3 2 (by decide))) = 720 := by
          have hker : (SemidirectProduct.rightHom : PGammaL2 3 2 (by decide) →* _).ker = SemidirectProduct.inl.range := by
            ext y; constructor
            · intro hy; exact ⟨y.left, SemidirectProduct.ext rfl hy.symm⟩
            · rintro ⟨a, rfl⟩; simp
          rw [hker]
          let eL := MulEquiv.ofBijective (SemidirectProduct.inl : PGL(2, K) →* PGammaL2 3 2 (by decide)).rangeRestrict
            ⟨fun a b h => SemidirectProduct.inl_injective (congr_arg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩
          rw [← Nat.card_congr eL.toEquiv, card_PGL2_field K, hK_card]; norm_num
        have hEq : M10Group = SemidirectProduct.rightHom.ker :=
          Subgroup.eq_of_le_of_card_ge hle (by rw [card_M10Group_main, hPGL_card])
        let eL : PGL(2, K) ≃* M10Group :=
          (MulEquiv.ofBijective (SemidirectProduct.inl : PGL(2, K) →* PGammaL2 3 2 (by decide)).rangeRestrict
            ⟨fun a b h => SemidirectProduct.inl_injective (congr_arg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩).trans
            (MulEquiv.subgroupCongr (by
              rw [hEq]; ext y; constructor
              · rintro ⟨a, rfl⟩; simp
              · intro hy; exact ⟨y.left, SemidirectProduct.ext rfl hy.symm⟩))
        have hSimpPGL : IsSimpleGroup (PGL(2, K)) := eL.isSimpleGroup_iff.mpr hSimpM
        let toPGL : PSL(2, K) →* PGL(2, K) := Matrix.ProjectiveSpecialLinearGroup.toPGL
        have htoPGL_inj : Function.Injective toPGL := by
          rw [injective_iff_map_eq_one]; intro x hx; obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
          rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]; intro B
          have hZ : Matrix.SpecialLinearGroup.toGL A ∈ Subgroup.center (GL (Fin 2) K) := (QuotientGroup.eq_one_iff _).mp hx
          exact Subtype.ext (congr_arg Units.val ((Subgroup.mem_center_iff.mp hZ) (Matrix.SpecialLinearGroup.toGL B)))
        have hidx2 : toPGL.range.index = 2 := by
          have hmul := Subgroup.card_mul_index toPGL.range
          let eS := MulEquiv.ofBijective toPGL.rangeRestrict ⟨fun a b h => htoPGL_inj (congr_arg Subtype.val h), toPGL.rangeRestrict_surjective⟩
          have hPSL : Nat.card (PSL(2, K)) = 360 := by rw [card_PSL2_field K 3, hK_card]; norm_num
          have hPGL : Nat.card (PGL(2, K)) = 720 := by rw [card_PGL2_field K, hK_card]; norm_num
          rw [← Nat.card_congr eS.toEquiv, hPSL, hPGL] at hmul; omega
        rcases (by haveI := Subgroup.normal_of_index_eq_two hidx2; exact hSimpPGL.eq_bot_or_eq_top_of_normal toPGL.range) with hb2 | ht2
        · have hmul := Subgroup.card_mul_index toPGL.range; rw [hidx2, hb2, Subgroup.card_bot, one_mul] at hmul
          have hPGL : Nat.card (PGL(2, K)) = 720 := by rw [card_PGL2_field K, hK_card]; norm_num
          omega
        · rw [ht2, Subgroup.index_top] at hidx2; omega
    exact hof_pas hRadG_bot hnot_simp
  | psl2_2r_semidirect r hr hr5 =>
    haveI : Fact r.Prime := ⟨hr⟩
    rcases ht with ⟨e⟩
    have hnot_simp : ¬ IsSimpleGroup G := fun hSimp => by
      have hSimpE : IsSimpleGroup (PSL2FieldExt r) := e.isSimpleGroup_iff.mp hSimp
      let π : PSL2FieldExt r →* Multiplicative (ZMod r) := SemidirectProduct.rightHom
      rcases (by haveI := π.normal_ker; exact hSimpE.eq_bot_or_eq_top_of_normal π.ker) with hb | ht
      · have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π SemidirectProduct.rightHom_surjective).toEquiv,
          hb, Subgroup.card_bot, mul_one, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h1
        have hE_card : Nat.card (PSL2FieldExt r) = 2 ^ r * ((2 ^ r) ^ 2 - 1) * r := by
          unfold PSL2FieldExt
          let eP : PSL2FieldExt r ≃ PSL(2, GaloisField 2 r) × Multiplicative (ZMod r) :=
            { toFun := fun x => (x.left, x.right), invFun := fun p => ⟨p.1, p.2⟩,
              left_inv := fun _ => SemidirectProduct.ext rfl rfl, right_inv := fun _ => Prod.ext rfl rfl }
          rw [Nat.card_congr eP, Nat.card_prod, card_PSL2_field (GaloisField 2 r) 2,
            GaloisField.card 2 r (by omega), Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
          have hgcd : Nat.gcd 2 (2 ^ r - 1) = 1 := by
            change Nat.Coprime 2 (2 ^ r - 1)
            rw [Nat.coprime_two_left]
            have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
            obtain ⟨m, hm⟩ : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
            rw [Nat.odd_iff]; omega
          rw [hgcd, Nat.div_one]
        rw [hE_card] at h1
        have hge32 : 32 ≤ 2 ^ r := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) hr5)
        have hsq : 1024 ≤ (2 ^ r) ^ 2 := by nlinarith
        have hsub : 1023 ≤ (2 ^ r) ^ 2 - 1 := by omega
        have hprod : 32 * 1023 ≤ 2 ^ r * ((2 ^ r) ^ 2 - 1) := Nat.mul_le_mul hge32 hsub
        nlinarith
      · have hmem : SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod r)) ∈ π.ker := by rw [ht]; trivial
        have h1 : Multiplicative.ofAdd (1 : ZMod r) = 1 := by simpa [π] using hmem
        exact (one_ne_zero (α := ZMod r)) (Multiplicative.ofAdd.injective (h1.trans ofAdd_zero.symm))
    have hRadG_bot : solvableRadical G = ⊥ := by
      -- PSL(2, 2^r) embeds as a normal simple subgroup with trivial centralizer in PSL2FieldExt r!
      -- Even faster: if Sol(G) ≠ ⊥, by Theorem 5.8, |G| ∈ {p(p^2-1), 2*p(p^2-1), 14520}, wait:
      -- Easier directly! Show PSL2FieldExt r is almost simple (centralizer of inl.range is ⊥ because Frobenius doesn't fix all of PSL(2, 2^r)!)
      have hE_AS : IsAlmostSimple (PSL2FieldExt r) := by
        let S : Subgroup (PSL2FieldExt r) := SemidirectProduct.inl.range
        have hS_ker : S = SemidirectProduct.rightHom.ker := by
          ext x; constructor; · rintro ⟨a, rfl⟩; simp
          · intro hx; exact ⟨x.left, SemidirectProduct.ext rfl hx.symm⟩
        have hS_norm : S.Normal := hS_ker ▸ SemidirectProduct.rightHom.normal_ker
        let eS : PSL(2, GaloisField 2 r) ≃* S := MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
          ⟨fun a b h => SemidirectProduct.inl_injective (congr_arg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩
        have hq4 : 4 ≤ 2 ^ r := le_trans (by norm_num : 4 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) hr5)
        have hS_simp : IsSimpleGroup S := eS.isSimpleGroup_iff.mp (hATLAS.2.2.2.2.2.2 2 r (by omega) hq4).1
        have hS_ns : ¬ Group.IsSolvable S := fun h =>
          (hATLAS.2.2.2.2.2.2 2 r (by omega) hq4).2 (Group.isSolvable_of_surjective (f := eS.symm.toMonoidHom) eS.symm.surjective)
        have hS_cent : Subgroup.centralizer (S : Set (PSL2FieldExt r)) = ⊥ := by
          rw [eq_bot_iff]; intro x hx
          -- If x ∈ C(S), then x = (a, k) acts as a * frob^k(y) * a⁻¹ = y for all y ∈ PSL(2, 2^r)!
          -- First show k = 0 (else |S| fixed points of frob^k, wait: if k ≠ 0, then a * frob^k(y) * a⁻¹ = y means frob^k is INNER on PSL(2, 2^r),
          -- so x^r ∈ S commutes with S ⇒ x^r = 1; actually simpler: check traces or check fixed elements!
          -- Wait: for ANY y = U(t) (t ∈ GF(2^r)), a * U(t^(2^k)) * a⁻¹ = U(t)!
          -- In particular, for t = 1: a * U(1) * a⁻¹ = U(1) ⇒ a = U(s) (upper triangular! Wait: diagonal D(c) * U(1) * D(c)⁻¹ = U(c^2), so c^2 = 1 ⇒ c = 1 in char 2, so a = U(s)!!).
          -- Then a * U(t^(2^k)) * a⁻¹ = U(t^(2^k)) = U(t) for ALL t ∈ GF(2^r)!!
          -- So t^(2^k) = t for ALL t ∈ GF(2^r), forcing k = 0 (since |GF(2^r)| = 2^r > 2^k for 1 ≤ k < r)!!
          -- Then a ∈ Z(PSL(2, 2^r)) = ⊥ ⇒ a = 1 ⇒ x = 1!!
          -- WHOA!! THAT'S 15 LINES!!
          let K := GaloisField 2 r
          have hK_card : Nat.card K = 2 ^ r := GaloisField.card 2 r (by omega)
          let actF := zmodAutAction r (Fact.out : r.Prime).ne_zero (frobAutoPSL2 2 r)
            (frobAutoPSL2_pow_eq_one 2 r (Fact.out : r.Prime).ne_zero)
          have hconj : ∀ y : PSL(2, K), x.left * (actF x.right y) * x.left⁻¹ = y := fun y => by
            have hc := (Subgroup.mem_centralizer_iff.mp hx) (SemidirectProduct.inl y) ⟨y, rfl⟩
            have hL := congr_arg SemidirectProduct.left hc
            change y * actF 1 x.left = x.left * actF x.right y at hL
            rw [map_one, MulAut.one_apply] at hL
            calc x.left * actF x.right y * x.left⁻¹ = (y * x.left) * x.left⁻¹ := by rw [← hL]
              _ = y := by group
          let U : K → SL(2, K) := fun t => ⟨!![1, t; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
          let u : K → PSL(2, K) := fun t => QuotientGroup.mk (U t)
          have hu_inj : Function.Injective u := fun t₁ t₂ h => by
            have h1 : QuotientGroup.mk (s := Subgroup.center (SL(2, K))) (U (t₁ - t₂)) = 1 := by
              have heq : U (t₁ - t₂) = U t₁ * (U t₂)⁻¹ := by
                have hinv : (U t₂)⁻¹ = U (-t₂) :=
                  inv_eq_of_mul_eq_one_left (Subtype.ext (by
                    change (U (-t₂)).1 * (U t₂).1 = 1
                    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]))
                rw [hinv]; apply Subtype.ext
                change (U (t₁ - t₂)).1 = (U t₁).1 * (U (-t₂)).1
                ext i j; fin_cases i <;> fin_cases j <;> (simp [U, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]; try ring)
              rw [heq, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
              change u t₁ * (u t₂)⁻¹ = 1
              rw [h, mul_inv_cancel]
            have hZ := (QuotientGroup.eq_one_iff _).mp h1
            have hc := congr_arg Subtype.val ((Subgroup.mem_center_iff.mp hZ) (⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩ : SL(2, K)))
            change !![1, 0; 1, 1] * !![1, t₁ - t₂; 0, 1] = !![1, t₁ - t₂; 0, 1] * !![1, 0; 1, 1] at hc
            have h00 := congr_fun (congr_fun hc 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
            exact sub_eq_zero.mp h00
          -- Compute actF k (u t) = u (((galoisFrobEquiv 2 r) ^ k.val) t)!
          have hfrob1 : ∀ t : K, frobAutoPSL2 2 r (u t) = u (galoisFrobEquiv 2 r t) := fun t => by
            change QuotientGroup.mk (frobAutoSL2 2 r (U t)) = QuotientGroup.mk (U (galoisFrobEquiv 2 r t))
            congr 1; apply Subtype.ext; ext i j
            change (galoisFrobEquiv 2 r) ((U t).1 i j) = (U (galoisFrobEquiv 2 r t)).1 i j
            fin_cases i <;> fin_cases j <;> simp [U]
          have hfrob_pow : ∀ (n : ℕ) (t : K),
              ((frobAutoPSL2 2 r) ^ n) (u t) = u (((galoisFrobEquiv 2 r) ^ n) t) := fun n => by
            induction n with
            | zero => intro t; rfl
            | succ j ih =>
              intro t; rw [pow_succ', pow_succ']
              change frobAutoPSL2 2 r (((frobAutoPSL2 2 r) ^ j) (u t)) = _
              rw [ih, hfrob1]; rfl
          have hfrob_u : ∀ (k : Multiplicative (ZMod r)) (t : K),
              actF k (u t) = u (((galoisFrobEquiv 2 r) ^ (Multiplicative.toAdd k).val) t) := fun k t =>
            hfrob_pow (Multiplicative.toAdd k).val t
          -- From hconj (u 1): x.left commutes with u 1 (since frob^k(1) = 1), so x.left = u(s) for some s!
          have hx_u1 : x.left * u 1 * x.left⁻¹ = u 1 := by
            have h1 := hconj (u 1); rw [hfrob_u, map_one] at h1; exact h1
          obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective x.left
          have hA_upper : A.1 1 0 = 0 ∧ A.1 0 0 = 1 ∧ A.1 1 1 = 1 := by
            -- In char 2, center of SL(2, K) is trivial (det = c^2 = 1 ⇒ c = 1)!
            have hZ_triv : ∀ B : SL(2, K), B ∈ Subgroup.center (SL(2, K)) → B = 1 := fun B hB => by
              have h1 := congr_arg Subtype.val ((Subgroup.mem_center_iff.mp hB) (U 1))
              have h2 := congr_arg Subtype.val ((Subgroup.mem_center_iff.mp hB) (⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩ : SL(2, K)))
              change !![1, 1; 0, 1] * B.1 = B.1 * !![1, 1; 0, 1] at h1
              change !![1, 0; 1, 1] * B.1 = B.1 * !![1, 0; 1, 1] at h2
              have b10 : B.1 1 0 = 0 := by have := congr_fun (congr_fun h1 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
              have b01 : B.1 0 1 = 0 := by have := congr_fun (congr_fun h2 1) 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
              have b00_11 : B.1 0 0 = B.1 1 1 := by have := congr_fun (congr_fun h1 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination -this
              have hdet := B.2; rw [Matrix.det_fin_two, b10, b01, b00_11] at hdet; simp at hdet
              have hsq1 : (B.1 1 1 - 1) ^ 2 = 0 := by
                have hchar2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
                calc (B.1 1 1 - 1) ^ 2 = B.1 1 1 * B.1 1 1 - 2 * B.1 1 1 + 1 := by ring
                  _ = 1 - 0 * B.1 1 1 + 1 := by rw [hdet, hchar2]
                  _ = (2 : K) := by ring
                  _ = 0 := hchar2
              have b11 : B.1 1 1 = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq1)
              apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [b10, b01, b00_11, b11]
            have hcomm : A * U 1 = U 1 * A := by
              have hq : QuotientGroup.mk (s := Subgroup.center (SL(2, K))) (A * U 1 * A⁻¹ * (U 1)⁻¹) = 1 := by
                rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv, hA]
                change x.left * u 1 * x.left⁻¹ * (u 1)⁻¹ = 1
                rw [hx_u1, mul_inv_cancel]
              have h1 := hZ_triv _ ((QuotientGroup.eq_one_iff _).mp hq)
              exact eq_of_mul_inv_eq_one (by
                calc A * U 1 * (U 1 * A)⁻¹ = A * U 1 * A⁻¹ * (U 1)⁻¹ := by group
                  _ = 1 := h1)
            have hM := congr_arg Subtype.val hcomm
            change A.1 * !![1, 1; 0, 1] = !![1, 1; 0, 1] * A.1 at hM
            have a10 : A.1 1 0 = 0 := by have := congr_fun (congr_fun hM 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
            have a00_11 : A.1 0 0 = A.1 1 1 := by have := congr_fun (congr_fun hM 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_two, a10] at this; linear_combination this
            have hdet := A.2; rw [Matrix.det_fin_two, a10, a00_11] at hdet; simp at hdet
            have hsq1 : (A.1 1 1 - 1) ^ 2 = 0 := by
              have hchar2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
              calc (A.1 1 1 - 1) ^ 2 = A.1 1 1 * A.1 1 1 - 2 * A.1 1 1 + 1 := by ring
                _ = 1 - 0 * A.1 1 1 + 1 := by rw [hdet, hchar2]
                _ = (2 : K) := by ring
                _ = 0 := hchar2
            have a11 : A.1 1 1 = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq1)
            exact ⟨a10, a00_11.trans a11, a11⟩
          -- Therefore x.left = u (A.1 0 1), which commutes with ALL u t!
          have hx_comm_u : ∀ t : K, x.left * u t * x.left⁻¹ = u t := fun t => by
            rw [← hA]
            change QuotientGroup.mk A * QuotientGroup.mk (U t) * (QuotientGroup.mk A)⁻¹ = QuotientGroup.mk (U t)
            rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
            congr 1
            have hA_eq : A = U (A.1 0 1) :=
              Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [U, hA_upper.1, hA_upper.2.1, hA_upper.2.2])
            have hAinv : A⁻¹ = U (-A.1 0 1) := by
              rw [hA_eq]; exact inv_eq_of_mul_eq_one_left (Subtype.ext (by
                change (U (-A.1 0 1)).1 * (U (A.1 0 1)).1 = 1
                ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]))
            rw [hAinv]; conv_lhs => rw [hA_eq]
            apply Subtype.ext
            change (U (A.1 0 1)).1 * (U t).1 * (U (-A.1 0 1)).1 = (U t).1
            ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
          -- Hence for all t ∈ K, t^(2^k) = t, forcing k = 0!
          have hx_right1 : x.right = 1 := by
            have hall_fix : ∀ t : K, t ^ (2 ^ (Multiplicative.toAdd x.right).val) = t := fun t => by
              have h1 := hconj (u t)
              rw [hfrob_u, hx_comm_u] at h1
              have h2 := hu_inj h1
              rwa [galoisFrobEquiv_pow_apply] at h2
            by_contra hne1
            set k := (Multiplicative.toAdd x.right).val
            have hk_lt : k < r := ZMod.val_lt _
            have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 => hne1 (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h0))
            let poly : Polynomial K := Polynomial.X ^ (2 ^ k) - Polynomial.X
            have hpoly_ne : poly ≠ 0 := fun h0 => by
              have h1 := congr_arg (fun f : Polynomial K => f.coeff 1) h0
              have hgt1 : 1 < 2 ^ k := by have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_pos; omega
              simp [poly, Polynomial.coeff_X_pow, hgt1.ne] at h1
            have hle : Nat.card K ≤ 2 ^ k := by
              letI : Fintype K := Fintype.ofFinite K
              rw [Nat.card_eq_fintype_card]
              have hsub : (Finset.univ : Finset K) ⊆ poly.roots.toFinset := fun t _ => by
                rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
                simp [poly, hall_fix t]
              have hdeg : poly.natDegree ≤ 2 ^ k := le_trans (Polynomial.natDegree_sub_le _ _) (by
                rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
                have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num); omega)
              exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' poly).trans hdeg))
            rw [hK_card] at hle
            have hlt : 2 ^ k < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) hk_lt
            omega
          -- Now x.right = 1 ⇒ x.left commutes with all of PSL(2, K) ⇒ x.left = 1!
          have hx_left1 : x.left = 1 := by
            have hZ : x.left ∈ Subgroup.center (PSL(2, K)) := Subgroup.mem_center_iff.mpr fun y => by
              have h1 := hconj y; rw [hx_right1, map_one, MulAut.one_apply] at h1
              calc y * x.left = (x.left * y * x.left⁻¹) * x.left := by rw [h1]
                _ = x.left * y := by group
            have hZ_bot : Subgroup.center (PSL(2, K)) = ⊥ :=
              ((hATLAS.2.2.2.2.2.2 2 r (by omega) hq4).1.eq_bot_or_eq_top_of_normal _).resolve_right fun ht =>
                (hATLAS.2.2.2.2.2.2 2 r (by omega) hq4).2 (by
                  haveI : IsMulCommutative (PSL(2, K)) := ⟨⟨fun a b =>
                    ((Subgroup.mem_center_iff.mp (ht.symm ▸ Subgroup.mem_top a)) b).symm⟩⟩
                  exact isSolvable_of_comm_m)
            exact Subgroup.mem_bot.mp (hZ_bot ▸ hZ)
          exact Subgroup.mem_bot.mpr (SemidirectProduct.ext hx_left1 hx_right1)
        exact ⟨S, hS_norm, hS_simp, hS_ns, hS_cent⟩
      have h1 := solvableRadical_map_mulEquiv e
      rw [solvableRadical_eq_bot_of_isAlmostSimple hE_AS] at h1
      rw [eq_bot_iff]; intro g hg
      have h2 : e g ∈ (⊥ : Subgroup (PSL2FieldExt r)) := h1 ▸ ⟨g, hg, rfl⟩
      exact Subgroup.mem_bot.mpr (e.injective ((Subgroup.mem_bot.mp h2).trans (map_one e).symm))
    exact hof_pas hRadG_bot hnot_simp
  | sl2_prime p hp hp5 =>
    haveI : Fact p.Prime := ⟨hp⟩
    rcases ht with ⟨e⟩
    apply hof_rad
    intro hbot
    have h1 := solvableRadical_map_mulEquiv e
    rw [hbot, Subgroup.map_bot] at h1
    have hcard := (sl2_prime_radical_card2 hATLAS p hp5).2.1
    rw [← h1, Subgroup.card_bot] at hcard; omega
  | two_minus_pgl2_prime p hp hp5 =>
    haveI : Fact p.Prime := ⟨hp⟩
    rcases ht with ⟨e⟩
    apply hof_rad
    intro hbot
    have h1 := solvableRadical_map_mulEquiv e
    rw [hbot, Subgroup.map_bot] at h1
    have hcard := (twoMinusPGL2_radical_card2 hATLAS p hp5).2.1
    rw [← h1, Subgroup.card_bot] at hcard; omega
  | f11sq_sl2_5 =>
    rcases ht with ⟨e⟩
    apply hof_rad
    intro hbot
    have h1 := solvableRadical_map_mulEquiv e
    rw [hbot, Subgroup.map_bot] at h1
    have hbot_p : IsPGroup 2 (solvableRadical F11SqSL2_5) := by
      rw [← h1]; intro x; exact ⟨0, Subtype.ext (by rw [pow_zero, pow_one]; exact Subgroup.mem_bot.mp x.2)⟩
    exact f11sq_sl2_5_radical_not_pgroup 2 Nat.prime_two hbot_p

end Rukolaine.Proofs
