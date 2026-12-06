/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module
public import Rukolaine.Proofs.CentralizerInertia
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.HeisenbergLocal
public import Rukolaine.Defs.SolvableDefs
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Rukolaine.Proofs.TausskyMaxClass

@[expose] public section
noncomputable section
open scoped Classical MatrixGroups
open Matrix Subgroup SemidirectProduct
namespace Rukolaine.Proofs

abbrev HeisExt (p : ℕ) (H : Subgroup (GL (Fin 2) (ZMod p))) :=
  Heis3 p ⋊[(gl2ActionHeis3 p).comp H.subtype] H

private def centralPoint {p : ℕ} (z : ZMod p) : Heis3 p := ⟨0,z⟩

private theorem centralPoint_mem {p : ℕ} (z : ZMod p) : centralPoint z ∈ center (Heis3 p) := by
  rw [Subgroup.mem_center_iff]; intro x
  apply Heis3.ext
  · change x.v + 0 = 0 + x.v; simp
  · change x.z + z + _ * sympForm x.v 0 = z + x.z + _ * sympForm 0 x.v
    simp [sympForm,add_comm]

private theorem heis_exponent_bound (p : ℕ) [Fact p.Prime] : Monoid.exponent (Heis3 p) ≤ p := by
  apply Nat.le_of_dvd (Fact.out : p.Prime).pos
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  exact heis3_pow_p p

private theorem local_of_R {G : Type*} [Group G] [Finite G] {p : ℕ}
    (h : HasPropertyR G) : HasLocalPropertyR G p := by
  intro χ hχ
  obtain ⟨c,hc⟩ := h χ hχ
  exact ⟨c,_,hc,0,zero_mem _,by simp⟩

section Complement
variable {p : ℕ} [Fact p.Prime] (H : Subgroup (GL (Fin 2) (ZMod p)))

private def heisSylow (hc : ¬ p ∣ Nat.card H) : Sylow p (HeisExt p H) := by
  let j : Heis3 p →* HeisExt p H := inl
  have h := (IsPGroup.of_card (heis3_card p)).of_surjective j.rangeRestrict j.rangeRestrict_surjective
  exact h.toSylow (by
    rw [show j.range = (rightHom : HeisExt p H →* H).ker from range_inl_eq_ker_rightHom,
      index_ker,MonoidHom.range_eq_top.mpr rightHom_surjective,card_top]
    exact hc)

private def heisSylowEquiv (hc : ¬ p ∣ Nat.card H) : Heis3 p ≃* heisSylow H hc :=
  MonoidHom.ofInjective (f := inl) inl_injective

private theorem conjugate_centralPoint (g : HeisExt p H) (z : ZMod p) :
    g * inl (centralPoint z) * g⁻¹ = inl (centralPoint (g.right.val.val.det*z)) := by
  let f := (gl2ActionHeis3 p).comp H.subtype
  have ha : f g.right (centralPoint z) = centralPoint (g.right.val.val.det*z) := by
    apply Heis3.ext
    · change g.right.val.val *ᵥ (0 : Fin 2 → ZMod p) = 0; simp
    · rfl
  let b := centralPoint (g.right.val.val.det*z)
  have comm : g.left * b * g.left⁻¹ = b := by rw [Subgroup.mem_center_iff.mp (centralPoint_mem _) g.left]; group; rfl
  calc
    _ = inl g.left * (inr g.right * inl (centralPoint z) * (inr g.right : HeisExt p H)⁻¹) * (inl g.left)⁻¹ := by
      conv_lhs => rw [← inl_left_mul_inr_right g]
      group
    _ = inl b := by rw [← map_inv,← inl_aut,ha,← map_inv,← map_mul,← map_mul,comm]

/-- A passing Heisenberg extension acts transitively on the nontrivial central elements,
so the determinants of its complement exhaust the prime field units. -/
theorem heisComplement_det_surjective (hc : ¬ p ∣ Nat.card H) (hR : HasPropertyR (HeisExt p H)) :
    Function.Surjective ((Matrix.GeneralLinearGroup.det : GL (Fin 2) (ZMod p) →* (ZMod p)ˣ).comp H.subtype) := by
  let P := heisSylow H hc
  let e := heisSylowEquiv H hc
  have hp := (Fact.out : p.Prime)
  have hsize : Nat.card P = p^3 := (Nat.card_congr e.symm.toEquiv).trans (heis3_card p)
  have he : Monoid.exponent P ≤ p := (Monoid.exponent_eq_of_mulEquiv e.symm).le.trans (heis_exponent_bound p)
  have hlt : Monoid.exponent P ^ 2 < Nat.card P := by
    rw [hsize]; exact (Nat.pow_le_pow_left he 2).trans_lt (Nat.pow_lt_pow_right hp.one_lt (by decide))
  have hn : ¬ IsCyclic P := fun h => by
    rw [h.exponent_eq_card,hsize] at he
    exact (not_lt_of_ge he) (by simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 3))
  have hz (z : ZMod p) : e (centralPoint z) ∈ center P := by
    rw [Subgroup.mem_center_iff]; intro x; obtain ⟨y,rfl⟩ := e.surjective x
    simpa only [← map_mul] using congrArg e (Subgroup.mem_center_iff.mp (centralPoint_mem z) y)
  have hne (z : ZMod p) (h : z ≠ 0) : e (centralPoint z) ≠ 1 := by
    intro he; apply h; exact congrArg Heis3.z (e.map_eq_one_iff.mp he)
  intro u
  obtain ⟨g,hg⟩ := ((lem_2_3_centralizer_proved p hp P hn (local_of_R hR)).2.1 hlt).2
    (e (centralPoint 1)) (e (centralPoint u.val)) (hz _) (hz _) (hne _ one_ne_zero) (hne _ u.ne_zero)
  change g * inl (centralPoint 1) * g⁻¹ = inl (centralPoint u.val) at hg
  rw [conjugate_centralPoint,mul_one] at hg
  exact ⟨g.right,Units.ext (congrArg Heis3.z (inl_injective hg))⟩

theorem heisComplement_quotient_R (hR : HasPropertyR (HeisExt p H)) : HasPropertyR H := by
  let π : HeisExt p H →* H := rightHom
  exact hasPropertyR_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective π rightHom_surjective).symm
    (lem_2_1_basics_proved.1 π.ker hR)

/-- The Sylow subgroups in the determinant kernel of a passing complement are cyclic. -/
theorem heis_det_kernel_ZGroup (hc : ¬ p ∣ Nat.card H) (hR : HasPropertyR (HeisExt p H)) :
    IsZGroup ((Matrix.GeneralLinearGroup.det : GL (Fin 2) (ZMod p) →* (ZMod p)ˣ).comp H.subtype).ker := by
  let δ := (Matrix.GeneralLinearGroup.det : GL (Fin 2) (ZMod p) →* (ZMod p)ˣ).comp H.subtype
  let K := δ.ker
  refine ⟨fun q hq Q => ?_⟩
  have : Fact q.Prime := ⟨hq⟩
  by_cases hpq : p = q
  · subst q
    have hn : Nat.card Q = 1 := Q.isPGroup'.card_eq_or_dvd.resolve_right fun hd =>
      hc ((hd.trans Q.card_subgroup_dvd_card).trans K.card_subgroup_dvd_card)
    exact @isCyclic_of_subsingleton _ _ (Nat.card_eq_one_iff_unique.mp hn).1
  let x : HeisExt p H := inl (centralPoint 1)
  have hx : x ≠ 1 := by
    intro h; have he := inl_injective (show x = inl (1 : Heis3 p) from h)
    exact one_ne_zero (congrArg Heis3.z he)
  have ho : orderOf x = p := by
    apply orderOf_eq_prime _ hx
    change (inl (centralPoint 1) : HeisExt p H)^p = 1
    rw [← map_pow]
    have he := heis3_pow_p p (centralPoint (1 : ZMod p))
    rw [he,map_one]
  let C := centralizer ({x} : Set (HeisExt p H))
  let j : K →* HeisExt p H := inr.comp K.subtype
  have hj (k : K) : j k ∈ C := by
    apply mem_centralizer_singleton_iff.mpr
    apply (mul_inv_eq_iff_eq_mul).mp
    change (inr k.val : HeisExt p H)*inl (centralPoint 1)*(inr k.val)⁻¹ = _
    rw [conjugate_centralPoint]
    have hd : k.val.val.val.det = 1 := congrArg Units.val k.prop
    simp [hd,x]
  let t := (j.codRestrict C hj).comp (Q : Subgroup K).subtype
  have ht : Function.Injective t := fun _ _ h => Subtype.ext (Subtype.ext (inr_injective (congrArg Subtype.val h)))
  obtain ⟨T,hT⟩ := (Q.isPGroup'.of_surjective t.rangeRestrict t.rangeRestrict_surjective).exists_le_sylow
  have : IsCyclic T := hasLocalConditionF_of_hasLocalPropertyR hq (local_of_R hR) x hx
    (by rw [ho]; exact (Nat.coprime_primes (Fact.out : p.Prime) hq).mpr hpq) T
  have : IsCyclic t.range := Subgroup.isCyclic_of_le hT
  exact isCyclic_of_injective t.rangeRestrict (fun _ _ h => ht (congrArg Subtype.val h))


private theorem det_quotient (hc : ¬ p ∣ Nat.card H) (hR : HasPropertyR (HeisExt p H))
    {n : ℕ} (hd : n ∣ p-1) : ∃ π : H →* Multiplicative (ZMod n), Function.Surjective π := by
  have hpp : NeZero (p-1) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
  let e : (ZMod p)ˣ ≃* Multiplicative (ZMod (p-1)) := mulEquivOfCyclicCardEq (by
    change Nat.card (ZMod p)ˣ = Nat.card (ZMod (p-1)); simp [Nat.totient_prime (Fact.out : p.Prime)])
  let f := (ZMod.castHom hd (ZMod n)).toAddMonoidHom.toMultiplicative
  let δ := (Matrix.GeneralLinearGroup.det : GL (Fin 2) (ZMod p) →* (ZMod p)ˣ).comp H.subtype
  refine ⟨f.comp (e.toMonoidHom.comp δ),?_⟩
  have hsurj : Function.Surjective f := ZMod.castHom_surjective hd
  exact hsurj.comp (e.surjective.comp (heisComplement_det_surjective H hc hR))

/-- A noncyclic odd Sylow would either lie in the determinant kernel or give an
odd-prime quotient forbidden by the small-support theorem. -/
theorem heisComplement_odd_sylow_cyclic (hc : ¬ p ∣ Nat.card H) (hR : HasPropertyR (HeisExt p H))
    {q : ℕ} (hq : q.Prime) (hodd : q ≠ 2) (Q : Sylow q H) : IsCyclic Q := by
  let : Fact q.Prime := ⟨hq⟩
  by_cases hd : q ∣ p-1
  · by_contra hn
    apply hodd
    exact ((lem_2_5_small_support_proved q hq Q hn (local_of_R (heisComplement_quotient_R H hR))).2.2
      (det_quotient H hc hR hd)).1
  · let δ := (Matrix.GeneralLinearGroup.det : GL (Fin 2) (ZMod p) →* (ZMod p)ˣ).comp H.subtype
    let K := δ.ker
    have : IsZGroup K := heis_det_kernel_ZGroup H hc hR
    let j := δ.comp (Q : Subgroup H).subtype
    have h1 : Nat.card j.range = 1 := (Q.isPGroup'.of_surjective j.rangeRestrict j.rangeRestrict_surjective).card_eq_or_dvd.resolve_right
      fun hd' => hd (by simpa [Nat.totient_prime (Fact.out : p.Prime)] using hd'.trans j.range.card_subgroup_dvd_card)
    have hker : (Q : Subgroup H) ≤ K := by
      intro x hx; change j ⟨x,hx⟩ = 1
      have hh : j ⟨x,hx⟩ ∈ j.range := ⟨_,rfl⟩
      rw [j.range.eq_bot_iff_card.mpr h1] at hh; exact hh
    let i := Subgroup.inclusion hker
    have := (Q.isPGroup'.of_surjective i.rangeRestrict i.rangeRestrict_surjective).isCyclic_of_isZGroup
    exact isCyclic_of_injective i.rangeRestrict (fun _ _ h => Subgroup.inclusion_injective hker (congrArg Subtype.val h))


private theorem cyclic_two_sylow_of_quotient_four {A : Type*} [Group A] [Finite A]
    (hR : HasPropertyR A) (π : A →* Multiplicative (ZMod 4)) (hπ : Function.Surjective π)
    (T : Sylow 2 A) : IsCyclic T := by
  classical
  by_contra hn
  let U := Multiplicative (ZMod 4)
  have hU : Nat.card U = 4 := Nat.card_zmod 4
  have hP : IsPGroup 2 U := IsPGroup.of_card (n := 2) hU
  let j := π.comp (T : Subgroup A).subtype
  have hj : Function.Surjective j := by
    have htop := (T.mapSurjective hπ).is_maximal' (hP.to_subgroup ⊤) le_top
    intro x; have hx : x ∈ (T.mapSurjective hπ : Subgroup U) := htop ▸ Subgroup.mem_top x
    obtain ⟨t,ht,he⟩ := hx; exact ⟨⟨t,ht⟩,he⟩
  let ζ := Complex.isPrimitiveRoot_exp 4 (by decide)
  let l := rootEncoding (by decide : 4 ≠ 0) ζ
  have hi : Function.Injective l := Subtype.val_injective.comp
    (ζ.isUnit_unit (by decide)).zmodEquivZPowers.toMultiplicativeLeft.injective
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := U)
  obtain ⟨x,hx⟩ := hj u
  have hbound := (lem_2_5_small_support_proved 2 Nat.prime_two T hn (local_of_R hR)).2.1 (l.comp π)
  let φ := (l.comp π).comp (T : Subgroup A).subtype
  have hd : orderOf (φ x) ∣ orderOf φ := orderOf_dvd_of_pow_eq_one (DFunLike.congr_fun (pow_orderOf_eq_one φ) x)
  have he : orderOf (φ x) = 4 := by
    change orderOf (l (j x)) = 4; rw [hx,orderOf_injective l hi,hu,hU]
  rw [he] at hd
  exact (not_lt_of_ge (Nat.le_of_dvd (orderOf_pos φ) hd)) hbound

theorem heisComplement_ZGroup_of_one_mod_four (hc : ¬ p ∣ Nat.card H)
    (hR : HasPropertyR (HeisExt p H)) (hm : p % 4 = 1) : IsZGroup H := by
  refine ⟨fun q hq Q => ?_⟩
  by_cases he : q = 2
  · subst q
    have hd : 4 ∣ p-1 := by omega
    obtain ⟨π,hπ⟩ := det_quotient H hc hR hd
    exact cyclic_two_sylow_of_quotient_four (heisComplement_quotient_R H hR) π hπ Q
  · exact heisComplement_odd_sylow_cyclic H hc hR hq he Q

private theorem inr_fusion (hc : ¬ p ∣ Nat.card H) (h : H) :
    ∃ n : normalizer (heisSylow H hc : Set (HeisExt p H)), ∀ x : Heis3 p,
      normalizerConjAction (heisSylow H hc : Subgroup (HeisExt p H)) n (heisSylowEquiv H hc x) =
      heisSylowEquiv H hc (gl2ActionHeis3 p h.val x) := by
  let j : Heis3 p →* HeisExt p H := inl
  have hnorm : j.range.Normal := by rw [show j.range = (rightHom : HeisExt p H →* H).ker from range_inl_eq_ker_rightHom]; infer_instance
  have hh : (inr h : HeisExt p H) ∈ normalizer (j.range : Set _) := j.range.normalizer_eq_top ▸ mem_top _
  refine ⟨⟨inr h,hh⟩,fun x => Subtype.ext ?_⟩
  change (inr h : HeisExt p H)*inl x*(inr h)⁻¹ = inl (((gl2ActionHeis3 p).comp H.subtype) h x)
  simpa only [map_inv] using (inl_aut (φ := (gl2ActionHeis3 p).comp H.subtype) h x).symm

private theorem local_of_scalars_and_det (hc : ¬ p ∣ Nat.card H) (ho : p ≠ 2)
    (hs : ∀ k : (ZMod p)ˣ, GeneralLinearGroup.scalar (Fin 2) k ∈ H)
    (hd : Function.Surjective ((GeneralLinearGroup.det : GL (Fin 2) (ZMod p) →* (ZMod p)ˣ).comp H.subtype))
    (hF : HasLocalConditionF (HeisExt p H) p) : HasLocalPropertyR (HeisExt p H) p := by
  let e := heisSylowEquiv H hc
  let P := heisSylow H hc
  apply (lem_2_7_part2_proved (HeisExt p H) p (Fact.out : p.Prime) ho P ⟨e.symm⟩ hF).1
  constructor
  · intro μ _ k
    obtain ⟨n,hn⟩ := inr_fusion H hc (⟨_,hs k⟩ : H)
    let φ := normalizerConjAction (P : Subgroup (HeisExt p H))
    refine ⟨n,funext (fun x => ?_)⟩
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨z,rfl⟩ := e.surjective y
    change μ ((φ n).abelianizationCongr (Abelianization.of (e z))) = _
    rw [abelianizationCongr_of,hn]
    have heq : Abelianization.of (e (gl2ActionHeis3 p (GeneralLinearGroup.scalar (Fin 2) k) z)) =
        Abelianization.of (e (z^k.val.val)) := by
      apply e.symm.abelianizationCongr.injective
      simp only [abelianizationCongr_of,MulEquiv.symm_apply_apply]
      apply (heisAbEquiv p ho).injective
      change Multiplicative.ofAdd ((GeneralLinearGroup.scalar (Fin 2) k).val *ᵥ z.v) =
        Multiplicative.ofAdd ((z^k.val.val).v)
      rw [heis3_pow_eq]; apply Multiplicative.ofAdd.injective
      simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply]
    exact (congrArg μ heq).trans (by rw [map_pow e,map_pow Abelianization.of,map_pow μ]; rfl)
  · intro k
    obtain ⟨h,hh⟩ := hd k
    obtain ⟨n,hn⟩ := inr_fusion H hc h
    refine ⟨n,fun x hx => ?_⟩
    obtain ⟨y,rfl⟩ := e.surjective x
    have hyc : y ∈ center (Heis3 p) := by
      apply Subgroup.mem_center_iff.mpr; intro z; apply e.injective
      simpa only [map_mul] using Subgroup.mem_center_iff.mp hx (e z)
    have hv := (heis3_mem_center_iff p ho y).mp hyc
    rw [hn,← map_pow e]
    apply congrArg e
    rw [heis3_pow_eq]; apply Heis3.ext
    · change h.val.val *ᵥ y.v = (k.val.val : ZMod p) • y.v; simp [hv]
    · change h.val.val.det*y.z = (k.val.val : ZMod p)*y.z
      rw [show h.val.val.det = (k:ZMod p) from congrArg Units.val hh]; simp

private theorem nondefining_sylow_cyclic [IsZGroup H] {q : ℕ} [Fact q.Prime] (hq : q ≠ p)
    (T : Sylow q (HeisExt p H)) : IsCyclic T := by
  let j := (rightHom : HeisExt p H →* H).comp (T : Subgroup _).subtype
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_one _).mpr
    intro t ht
    have h : t.val = inl t.val.left := by
      apply SemidirectProduct.ext <;> first | rfl | exact ht
    obtain ⟨k,hk⟩ := T.isPGroup' t
    have hp' : t^p = 1 := Subtype.ext (by
      change t.val^p = 1; rw [h,← map_pow,heis3_pow_p,map_one])
    have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hp') (orderOf_dvd_of_pow_eq_one hk)
    rw [((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr hq.symm |>.pow_right k).gcd_eq_one] at hd
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
  have : IsCyclic j.range := (T.isPGroup'.of_surjective j.rangeRestrict j.rangeRestrict_surjective).isCyclic_of_isZGroup
  exact isCyclic_of_injective j.rangeRestrict (fun _ _ h => hj (congrArg Subtype.val h))

private theorem heis_R_of_scalars_and_det [IsZGroup H] (hc : ¬ p ∣ Nat.card H) (ho : p ≠ 2)
    (hs : ∀ k : (ZMod p)ˣ, GeneralLinearGroup.scalar (Fin 2) k ∈ H)
    (hd : Function.Surjective ((GeneralLinearGroup.det : GL (Fin 2) (ZMod p) →* (ZMod p)ˣ).comp H.subtype))
    (hF : HasLocalConditionF (HeisExt p H) p) : HasPropertyR (HeisExt p H) := by
  apply lem_2_1_basics_proved.2.2.mpr
  intro q hq _
  by_cases he : q = p
  · subst q; exact local_of_scalars_and_det H hc ho hs hd hF
  · let : Fact q.Prime := ⟨hq⟩
    let T : Sylow q (HeisExt p H) := default
    intro χ hχ
    obtain ⟨a,ha,b,hb,hh⟩ := hasLocalFullCyclicInd_of_isCyclic_sylow hq T (nondefining_sylow_cyclic H he T) χ hχ
    exact ⟨0,a,ha,b,hb,by simpa using hh⟩

private def centralEmbedding : Multiplicative (ZMod p) →* HeisExt p H :=
  let j : Multiplicative (ZMod p) →* Heis3 p := {
    toFun u := centralPoint u.toAdd
    map_one' := rfl
    map_mul' x y := by apply Heis3.ext
                       · change 0 = (0 : Fin 2 → ZMod p)+0; simp
                       · change x.toAdd+y.toAdd = x.toAdd+y.toAdd+_*sympForm 0 0; simp [sympForm] }
  inl.comp j

private theorem fixedfree_local_F (hc : ¬ p ∣ Nat.card H)
    (hfree : ∀ h : H, h ≠ 1 → ∀ v : Fin 2 → ZMod p, h.val.val *ᵥ v = v → v = 0) :
    HasLocalConditionF (HeisExt p H) p := by
  intro g hg hcop Q
  let j := (centralizer ({g} : Set (HeisExt p H))).subtype.comp (Q : Subgroup _).subtype
  let π := (rightHom : HeisExt p H →* H).comp j
  have h1 := (Q.isPGroup'.of_surjective π.rangeRestrict π.rangeRestrict_surjective).card_eq_or_dvd.resolve_right
    (fun h => hc (h.trans π.range.card_subgroup_dvd_card))
  have hπ (t : Q) : (j t).right = 1 := by
    have hm : π t ∈ π.range := ⟨t,rfl⟩
    rw [π.range.eq_bot_iff_card.mpr h1] at hm; exact hm
  have hgr : g.right ≠ 1 := by
    intro h; apply hg; apply orderOf_eq_one_iff.mp
    have he : g = inl g.left := SemidirectProduct.ext rfl h
    have hd : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one (by rw [he,← map_pow,heis3_pow_p,map_one])
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) hd)
  let C := (centralEmbedding H).range
  have := isCyclic_of_surjective (centralEmbedding H).rangeRestrict (centralEmbedding H).rangeRestrict_surjective
  have hm (t : Q) : j t ∈ C := by
    have hcomm : j t*g = g*j t := mem_centralizer_singleton_iff.mp t.val.prop
    have ht : j t = inl (j t).left := SemidirectProduct.ext rfl (hπ t)
    have he := congrArg (fun a : HeisExt p H => a.left.v) hcomm
    change (j t).left.v + (((gl2ActionHeis3 p).comp H.subtype) (j t).right g.left).v =
      g.left.v + g.right.val.val *ᵥ (j t).left.v at he
    rw [hπ,map_one,MulAut.one_apply] at he
    have hv := hfree g.right hgr (j t).left.v (add_left_cancel ((add_comm ..).trans he).symm)
    refine ⟨.ofAdd (j t).left.z,?_⟩
    change inl (centralPoint (j t).left.z) = j t
    rw [ht]; congr 1; exact Heis3.ext hv.symm rfl
  exact isCyclic_of_injective (j.codRestrict C hm) (fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun c : C => c.val) h)))

private def heisConjugate {J : Subgroup (GL (Fin 2) (ZMod p))} (a : GL (Fin 2) (ZMod p))
    (ha : H.map (MulAut.conj a).toMonoidHom = J) : HeisExt p H ≃* HeisExt p J := by
  let j := ((MulAut.conj a).subgroupMap H).trans (MulEquiv.subgroupCongr ha)
  apply SemidirectProduct.congr (gl2ActionHeis3 p a) j
  intro h
  apply MulEquiv.ext; intro x
  have hj : (j h).val = a*h.val*a⁻¹ := rfl
  change gl2ActionHeis3 p a (gl2ActionHeis3 p h.val x) = gl2ActionHeis3 p (j h).val (gl2ActionHeis3 p a x)
  rw [hj,← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul]; group


private theorem conj_left_point (g : HeisExt p H) (x : Heis3 p) :
    g*inl x*g⁻¹ = inl (g.left*(gl2ActionHeis3 p g.right.val x)*g.left⁻¹) := by
  let f := (gl2ActionHeis3 p).comp H.subtype
  calc
    _ = inl g.left*((inr g.right : HeisExt p H)*inl x*(inr g.right)⁻¹)*(inl g.left)⁻¹ := by
      conv_lhs => rw [← inl_left_mul_inr_right g]
      group
    _ = _ := by rw [← map_inv,← inl_aut,map_mul,map_mul,map_inv]; rfl

/-- Punctured-line stability expressed on row vectors of the defining plane. -/
theorem heisComplement_row_scalings (hc : ¬ p ∣ Nat.card H) (ho : p ≠ 2)
    (hR : HasPropertyR (HeisExt p H)) (u : Fin 2 → ZMod p) (k : (ZMod p)ˣ) :
    ∃ h : H, ∀ v : Fin 2 → ZMod p, u ⬝ᵥ (h.val.val *ᵥ v) = (k:ZMod p)*(u ⬝ᵥ v) := by
  classical
  by_cases hu : u = 0
  · exact ⟨1,by simp [hu]⟩
  let P := heisSylow H hc
  let e := heisSylowEquiv H hc
  let G := HeisExt p H
  let C := (rightHom : G →* H).ker
  have hPC : (P : Subgroup G) = C := range_inl_eq_ker_rightHom
  have : (P : Subgroup G).Normal := hPC ▸ inferInstanceAs C.Normal
  have ctrl (x y : P) (g : G) (he : g*x.val*g⁻¹ = y.val) :
      ∃ n : normalizer (P : Set G), n.val*x.val*n.val⁻¹ = y.val :=
    ⟨⟨g,(P : Subgroup G).normalizer_eq_top ▸ mem_top _⟩,he⟩
  have hp := (Fact.out : p.Prime)
  have hl := local_of_R (p := p) hR
  have hact := (((lem_2_7_part2_proved G p hp ho P ⟨e.symm⟩ (hasLocalConditionF_of_hasLocalPropertyR hp hl)).2 ctrl).mp hl).1
  let z := heisZeta_prim p
  let enc := rootEncoding hp.ne_zero z
  have hinj : Function.Injective enc := Subtype.val_injective.comp (z.isUnit_unit hp.ne_zero).zmodEquivZPowers.toMultiplicativeLeft.injective
  let l : Multiplicative (Fin 2 → ZMod p) →* Multiplicative (ZMod p) := {
    toFun v := .ofAdd (u ⬝ᵥ v.toAdd)
    map_one' := by change Multiplicative.ofAdd (u ⬝ᵥ 0) = 1; simp
    map_mul' a b := congrArg Multiplicative.ofAdd (dotProduct_add ..) }
  let j := e.symm.abelianizationCongr.trans (heisAbEquiv p ho)
  let μ := enc.comp (l.comp j.toMonoidHom)
  have hμ (x : Heis3 p) : μ (Abelianization.of (e x)) = enc (.ofAdd (u ⬝ᵥ x.v)) := by
    change enc (l (heisAbEquiv p ho (e.symm.abelianizationCongr (Abelianization.of (e x))))) = _
    rw [abelianizationCongr_of,MulEquiv.symm_apply_apply]; rfl
  have hμne : μ ≠ 1 := by
    intro h; apply hu; ext i
    have hb := DFunLike.congr_fun h (Abelianization.of (e ⟨Pi.single i 1,0⟩))
    rw [hμ] at hb
    change enc (.ofAdd (u ⬝ᵥ Pi.single i 1)) = 1 at hb
    simpa using congrArg Multiplicative.toAdd (hinj (hb.trans (map_one enc).symm))
  obtain ⟨n,hn⟩ := hact μ hμne k
  refine ⟨n.val.right,fun v => ?_⟩
  let x : Heis3 p := ⟨v,0⟩
  let g := n.val
  let y := g.left * (gl2ActionHeis3 p g.right.val x) * g.left⁻¹
  have hy : y.v = g.right.val.val *ᵥ v := by
    change (g.left.v + (g.right.val.val *ᵥ v)) + -g.left.v = _; abel
  have hn' : normalizerConjAction (P : Subgroup G) n (e x) = e y := Subtype.ext (conj_left_point H g x)
  have hh := congrFun hn (Abelianization.of (e x))
  change μ (Abelianization.of (normalizerConjAction (P : Subgroup G) n (e x))) = μ (Abelianization.of (e x))^k.val.val at hh
  rw [hn',hμ,hμ,← map_pow enc] at hh
  have he := congrArg Multiplicative.toAdd (hinj hh)
  change u ⬝ᵥ y.v = k.val.val • (u ⬝ᵥ v) at he
  simpa only [hy,nsmul_eq_mul,ZMod.natCast_zmod_val] using he

end Complement

section Nonsplit
variable (p : ℕ) [Fact p.Prime]

private lemma torus_on_vectors (u : (GaloisField p 2)ˣ) (x : GaloisField p 2) :
    (nonsplitTorusHom p u).val *ᵥ (galoisSqBasis p).equivFun x = (galoisSqBasis p).equivFun (u.val*x) :=
  LinearMap.toMatrix_mulVec_repr (galoisSqBasis p) (galoisSqBasis p) _ x

private lemma torus_injective : Function.Injective (nonsplitTorusHom p) := by
  intro u v h
  have he := (torus_on_vectors p u 1).symm.trans ((congrArg (fun A : GL (Fin 2) (ZMod p) =>
    A.val *ᵥ (galoisSqBasis p).equivFun 1) h).trans (torus_on_vectors p v 1))
  apply Units.ext; simpa using (galoisSqBasis p).equivFun.injective he

private lemma torus_free (u : (GaloisField p 2)ˣ) (hu : u ≠ 1)
    (v : Fin 2 → ZMod p) (hv : (nonsplitTorusHom p u).val *ᵥ v = v) : v = 0 := by
  obtain ⟨x,rfl⟩ := (galoisSqBasis p).equivFun.surjective v
  rw [torus_on_vectors] at hv
  have h := (galoisSqBasis p).equivFun.injective hv
  have hx : x = 0 := by
    by_contra hne; apply hu; apply Units.ext; exact mul_right_cancel₀ hne (h.trans (one_mul x).symm)
  simp [hx]

private lemma torus_scalar (k : (ZMod p)ˣ) :
    nonsplitTorusHom p (Units.map (algebraMap (ZMod p) (GaloisField p 2)) k) = GeneralLinearGroup.scalar (Fin 2) k := by
  apply Units.ext
  change LinearMap.toMatrix (galoisSqBasis p) (galoisSqBasis p) _ = Matrix.scalar (Fin 2) (k:ZMod p)
  rw [← LinearMap.toMatrix_algebraMap (galoisSqBasis p)]
  congr 1; ext x; change algebraMap _ _ (k:ZMod p)*x = (k:ZMod p) • x; rw [Algebra.smul_def]

private lemma torus_det (u : (GaloisField p 2)ˣ) :
    (nonsplitTorusHom p u).det = Units.map (Algebra.norm (ZMod p) (S := GaloisField p 2)) u := by
  apply Units.ext
  change Matrix.det (LinearMap.toMatrix (galoisSqBasis p) (galoisSqBasis p) _) = Algebra.norm (ZMod p) u.val
  rw [Algebra.norm_eq_matrix_det (galoisSqBasis p)]; rfl

private lemma square_norm (u : (GaloisField p 2)ˣ) :
    Units.map (algebraMap (ZMod p) (GaloisField p 2)) (Units.map (Algebra.norm (ZMod p) (S := GaloisField p 2)) u) =
      u^(p+1) := by
  apply Units.ext
  change algebraMap _ _ (Algebra.norm (ZMod p) u.val) = _
  rw [FiniteField.algebraMap_norm_eq_pow,GaloisField.card p 2 (by decide),Nat.card_zmod]
  have hp := (Fact.out : p.Prime).two_le
  have he : p^2-1 = (p+1)*(p-1) := by cases p with | zero => omega | succ p => simp [pow_two,Nat.succ_mul,Nat.mul_succ]
  rw [he,Nat.mul_div_cancel _ (by omega : 0 < p-1)]; rfl

theorem heis_cyclic_torus_passes {g : (GaloisField p 2)ˣ} (hg : zpowers g = ⊤) {d : ℕ}
    (hd : d ∣ p+1) (hodd : Odd d) (ho : p ≠ 2) (hc : ¬ p ∣ Nat.card (zpowers (nonsplitTorusHom p g ^ d))) :
    HasPropertyR (HeisExt p (zpowers (nonsplitTorusHom p g ^ d))) := by
  let F := nonsplitTorusHom p
  let H := zpowers (F g ^ d)
  have contains (u : (GaloisField p 2)ˣ) : F (u^d) ∈ H := by
    obtain ⟨i,hi⟩ : u ∈ zpowers g := hg ▸ mem_top _
    refine ⟨i,?_⟩
    rw [← hi,map_pow,map_zpow]; calc
      _ = (F g) ^ ((d:ℤ)*i) := by rw [zpow_mul,zpow_natCast]
      _ = _ := by rw [mul_comm,zpow_mul,zpow_natCast]
  have hscalar (k : (ZMod p)ˣ) : GeneralLinearGroup.scalar (Fin 2) k ∈ H := by
    obtain ⟨u,hu⟩ := FiniteField.unitsMap_norm_surjective (ZMod p) (GaloisField p 2) k
    rw [← torus_scalar,← hu,square_norm]
    obtain ⟨m,hm⟩ := hd
    rw [hm,mul_comm d m,pow_mul]; exact contains _
  have hcop : d.Coprime (p-1) := by
    apply Nat.coprime_of_dvd
    intro l hl hl1 hl2
    have hl3 := hl1.trans hd
    have htwo : l ∣ 2 := by
      have h := Nat.dvd_sub hl3 hl2
      have hp := (Fact.out : p.Prime).two_le
      simpa only [show p+1-(p-1) = 2 by omega] using h
    have he := ((Nat.dvd_prime Nat.prime_two).mp htwo).resolve_left hl.ne_one
    exact hodd.not_two_dvd_nat (he ▸ hl1)
  have hdet : Function.Surjective ((GeneralLinearGroup.det : GL (Fin 2) (ZMod p) →* (ZMod p)ˣ).comp H.subtype) := by
    intro k
    have hk : d.Coprime (orderOf k) := hcop.coprime_dvd_right (by
      have h := orderOf_dvd_natCard k; simpa [Nat.totient_prime (Fact.out : p.Prime)] using h)
    obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime hk
    obtain ⟨u,hu⟩ := FiniteField.unitsMap_norm_surjective (ZMod p) (GaloisField p 2) (k^m)
    refine ⟨⟨F (u^d),contains u⟩,?_⟩
    change (nonsplitTorusHom p (u^d)).det = k
    rw [torus_det,map_pow,hu,← pow_mul,mul_comm, pow_mul,hm]
  apply heis_R_of_scalars_and_det H hc ho hscalar hdet
  apply fixedfree_local_F H hc
  rintro ⟨h,hh⟩ hn v hv
  obtain ⟨i,rfl⟩ := hh
  let u := (g^d)^i
  have he : (F g ^ d)^i = F u := by simp [u]
  change ((F g ^ d)^i).val *ᵥ v = v at hv
  rw [he] at hv
  exact torus_free p u (fun h => hn (Subtype.ext (he.trans ((congrArg F h).trans (map_one F))))) v hv


theorem heis_conjugate_cyclic_torus_passes (H : Subgroup (GL (Fin 2) (ZMod p)))
    (hc : ¬ p ∣ Nat.card H) (ho : p ≠ 2) (g : (GaloisField p 2)ˣ) (hg : zpowers g = ⊤)
    (d : ℕ) (hd : d ∣ p+1) (hodd : Odd d) (hConj : SubgroupConjugate H (zpowers (nonsplitTorusHom p g ^ d))) :
    HasPropertyR (HeisExt p H) := by
  obtain ⟨a,ha⟩ := hConj
  let e := ((MulAut.conj a).subgroupMap H).trans (MulEquiv.subgroupCongr ha)
  exact hasPropertyR_of_mulEquiv (heisConjugate H a ha)
    (heis_cyclic_torus_passes p hg hd hodd ho (fun h => hc (Nat.card_congr e.toEquiv ▸ h)))


private theorem frob_vectors (x : GaloisField p 2) :
    (nonsplitFrobMat p).val *ᵥ (galoisSqBasis p).equivFun x = (galoisSqBasis p).equivFun (x^p) :=
  LinearMap.toMatrix_mulVec_repr (galoisSqBasis p) (galoisSqBasis p) _ x

private theorem gl2_eq_on_vectors {a b : GL (Fin 2) (ZMod p)} (h : ∀ x : GaloisField p 2,
    a.val *ᵥ (galoisSqBasis p).equivFun x = b.val *ᵥ (galoisSqBasis p).equivFun x) : a = b := by
  apply Units.ext; apply Matrix.ext_of_mulVec_single
  intro i; obtain ⟨x,hx⟩ := (galoisSqBasis p).equivFun.surjective (Pi.single i 1); exact hx ▸ h x

private lemma frob_square : nonsplitFrobMat p ^ 2 = 1 := by
  apply gl2_eq_on_vectors p; intro x
  rw [pow_two,Units.val_mul,Units.val_one]
  rw [← mulVec_mulVec,frob_vectors,frob_vectors,← pow_mul,one_mulVec,← pow_two]
  have hh : x^(p^2) = x := by
    let := Fintype.ofFinite (GaloisField p 2)
    have hc : Fintype.card (GaloisField p 2) = p^2 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
    rw [← hc]; exact FiniteField.pow_card x
  rw [hh]

private lemma frob_conjugates (u : (GaloisField p 2)ˣ) :
    nonsplitFrobMat p * nonsplitTorusHom p u * (nonsplitFrobMat p)⁻¹ = nonsplitTorusHom p (u^p) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply gl2_eq_on_vectors p; intro x
  simp only [Units.val_mul,← mulVec_mulVec,torus_on_vectors,frob_vectors,mul_pow,Units.val_pow_eq_pow_val]

private lemma frob_not_in_torus : nonsplitFrobMat p ∉ (nonsplitTorusHom p).range := by
  rintro ⟨u,hu⟩
  have he (x : GaloisField p 2) : u.val*x = x^p := (galoisSqBasis p).equivFun.injective
    ((torus_on_vectors p u x).symm.trans ((congrArg (fun B : GL (Fin 2) (ZMod p) => B.val *ᵥ (galoisSqBasis p).equivFun x) hu).trans (frob_vectors p x)))
  have hone : (u : GaloisField p 2) = 1 := by simpa using he 1
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField p 2)ˣ)
  have hpow : g^p = g := Units.ext (by simpa [hone] using (he g.val).symm)
  have hp := (Fact.out : p.Prime).two_le
  have h1 : g^(p-1) = 1 := by
    apply mul_right_cancel (b := g)
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p),hpow,one_mul]
  have hle := Nat.le_of_dvd (show 0 < p-1 by omega) (orderOf_dvd_of_pow_eq_one h1)
  rw [hg,Nat.card_units,GaloisField.card p 2 (by decide)] at hle
  nlinarith [Nat.sub_add_cancel (show 1 ≤ p^2 from Nat.one_le_pow _ _ (by omega)),Nat.sub_add_cancel (by omega : 1 ≤ p)]

private lemma frob_det : (nonsplitFrobMat p).det = -1 := by
  let A := nonsplitFrobMat p
  have hsq : A.val * A.val = 1 := congrArg Units.val (show A*A = 1 from (pow_two A ▸ frob_square p))
  have hc (i j : Fin 2) := congrArg (fun m : Matrix (Fin 2) (Fin 2) (ZMod p) => m i j) hsq
  have h00 := hc 0 0; have h01 := hc 0 1; have h10 := hc 1 0; have h11 := hc 1 1
  simp [mul_apply,Fin.sum_univ_two] at h00 h01 h10 h11
  have htr : A.val 0 0 + A.val 1 1 = 0 := by
    by_contra ht
    have hb : A.val 0 1 = 0 := (mul_eq_zero.mp (show A.val 0 1*(A.val 0 0+A.val 1 1) = 0 by linear_combination h01)).resolve_right ht
    have hc : A.val 1 0 = 0 := (mul_eq_zero.mp (show A.val 1 0*(A.val 0 0+A.val 1 1) = 0 by linear_combination h10)).resolve_right ht
    have he : A.val 0 0 = A.val 1 1 := by
      apply sub_eq_zero.mp; exact (mul_eq_zero.mp (show (A.val 0 0-A.val 1 1)*(A.val 0 0+A.val 1 1) = 0 by linear_combination h00-h11)).resolve_right ht
    have hne : A.val 1 1 ≠ 0 := fun h => by rw [h,hb,hc] at h11; simp at h11
    let k := Units.mk0 (A.val 1 1) hne
    apply frob_not_in_torus p; refine ⟨_,(torus_scalar p k).trans (Units.ext ?_)⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.coe_scalar,k,hb,hc,he,A]
  apply Units.ext
  change A.val.det = -1
  rw [det_fin_two]; linear_combination (A.val 0 0)*htr-h00

private lemma index_two_extension_form {G : Type*} [Group G] (B : Subgroup G) (y : G)
    (hy2 : y^2 ∈ B) (hyB : ∀ b ∈ B, y*b*y⁻¹ ∈ B) :
    ∀ x ∈ (B ⊔ zpowers y), x ∈ B ∨ ∃ b ∈ B, x = b*y := by
  let C : Subgroup G := {
    carrier := {x | x ∈ B ∨ ∃ b ∈ B, x = b*y}
    one_mem' := Or.inl B.one_mem
    mul_mem' := by
      intro a b ha hb
      rcases ha with ha|⟨u,hu,rfl⟩ <;> rcases hb with hb|⟨v,hv,rfl⟩
      · exact Or.inl (B.mul_mem ha hb)
      · exact Or.inr ⟨a*v,B.mul_mem ha hv,(mul_assoc ..).symm⟩
      · exact Or.inr ⟨u*(y*b*y⁻¹),B.mul_mem hu (hyB b hb),by group⟩
      · left; have h := B.mul_mem (B.mul_mem hu (hyB v hv)) hy2
        convert h using 1; group
    inv_mem' := by
      intro a ha
      rcases ha with ha|⟨u,hu,rfl⟩
      · exact Or.inl (B.inv_mem ha)
      · exact Or.inr ⟨(y^2)⁻¹*(y*u⁻¹*y⁻¹),B.mul_mem (B.inv_mem hy2) (hyB _ (B.inv_mem hu)),by group⟩ }
  have hle : B ⊔ zpowers y ≤ C := sup_le (fun _ h => Or.inl h) (zpowers_le.mpr (Or.inr ⟨1,B.one_mem,(one_mul _).symm⟩))
  exact fun x hx => hle hx

private lemma prime_sylow_cyclic_of_index {G : Type*} [Group G] [Finite G] {l : ℕ} (hl : l.Prime)
    (C : Subgroup G) [IsCyclic C] (hi : ¬ l ∣ C.index) (T : Sylow l G) : IsCyclic T := by
  let : Fact l.Prime := ⟨hl⟩
  let S : Sylow l C := default
  let J := (S : Subgroup C).map C.subtype
  have hj : ¬ l ∣ J.index := by rw [Subgroup.index_map_subtype]; exact hl.not_dvd_mul S.not_dvd_index hi
  let U := (S.isPGroup'.map C.subtype).toSylow hj
  let e : S ≃* U := (S : Subgroup C).equivMapOfInjective C.subtype C.subtype_injective
  exact isCyclic_of_surjective ((e.trans (U.equiv T)).toMonoidHom) (e.trans (U.equiv T)).surjective


private lemma twisted_square (u : (GaloisField p 2)ˣ) :
    (nonsplitTorusHom p u*nonsplitFrobMat p)^2 =
    GeneralLinearGroup.scalar (Fin 2) (Units.map (Algebra.norm (ZMod p) (S := GaloisField p 2)) u) := by
  let F := nonsplitTorusHom p
  let s := nonsplitFrobMat p
  calc
    (F u*s)^2 = F u*(s*F u*s⁻¹)*s^2 := by simp only [pow_two]; group
    _ = F u*F (u^p) := by rw [frob_conjugates,frob_square,mul_one]
    _ = _ := by rw [← map_mul,← pow_succ',← square_norm,torus_scalar]

private theorem order_by_square {A : Type*} [Group A] [Finite A] (u : A) {m : ℕ}
    (he : orderOf (u^2) = m) (hm : 2 ∣ m) : orderOf u = 2*m := by
  have h2 : 2 ∣ orderOf u := hm.trans (he ▸ orderOf_pow_dvd 2)
  rw [orderOf_pow_of_dvd (by decide) h2] at he
  omega

theorem heis_twisted_torus_passes {g : (GaloisField p 2)ˣ} (hg : zpowers g = ⊤) {d : ℕ}
    (hd : d ∣ p+1) (heven : Even d) (hm : p % 4 = 1) (ho : p ≠ 2)
    (hc : ¬ p ∣ Nat.card (closure {nonsplitTorusHom p g ^ d, nonsplitTorusHom p g*nonsplitFrobMat p})) :
    HasPropertyR (HeisExt p (closure {nonsplitTorusHom p g ^ d, nonsplitTorusHom p g*nonsplitFrobMat p})) := by
  classical
  let F := nonsplitTorusHom p
  let s := nonsplitFrobMat p
  let a := (F g)^d
  let y := F g*s
  let B := zpowers a
  let H := closure {a,y}
  let norm := Units.map (Algebra.norm (ZMod p) (S := GaloisField p 2))
  let u := norm g
  let m := p-1
  have hp := (Fact.out : p.Prime).two_le
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨k,hk⟩ := hd
  have hu : zpowers u = ⊤ := by
    rw [show zpowers u = (zpowers g).map norm from (MonoidHom.map_zpowers _ _).symm,hg,Subgroup.map_top]
    exact norm.range_eq_top.mpr (FiniteField.unitsMap_norm_surjective _ _)
  have huord : orderOf u = m := (orderOf_eq_card_of_zpowers_eq_top hu).trans (by simp [m,Nat.totient_prime (Fact.out : p.Prime)])
  have hy2 : y^2 = GeneralLinearGroup.scalar (Fin 2) u := twisted_square p g
  have hscinj : Function.Injective (GeneralLinearGroup.scalar (Fin 2) (R := ZMod p)) :=
    fun x w h => Units.ext (by simpa [GeneralLinearGroup.coe_scalar] using congrArg (fun z : GL (Fin 2) (ZMod p) => z.val 0 0) h)
  have hyord : orderOf y = 2*m := order_by_square y (by rw [hy2,orderOf_injective _ hscinj,huord]) (by dsimp [m]; omega)
  have ha : a ∈ H := subset_closure (by simp)
  have hy : y ∈ H := subset_closure (by simp)
  have hBH : B ≤ H := zpowers_le.mpr ha
  have hyB : y ∉ B := by
    rintro ⟨i,hi⟩; apply frob_not_in_torus p
    refine ⟨g⁻¹*(g^d)^i,?_⟩
    change (F : _ →* _) _ = s
    change (F g ^ d)^i = y at hi
    rw [map_mul,map_inv,map_zpow,map_pow,hi]; dsimp [y]; group
  have hy2B : y^2 ∈ B := by
    refine ⟨(k:ℤ),?_⟩
    change (F g ^ d)^(k:ℤ) = y^2
    rw [zpow_natCast,← pow_mul,← hk,hy2,← torus_scalar, square_norm, map_pow]
  have hcon (b : GL (Fin 2) (ZMod p)) (hb : b ∈ B) : y*b*y⁻¹ ∈ B := by
    obtain ⟨i,rfl⟩ := hb
    have hbase : y*a*y⁻¹ = a^p := by
      have he : y*a*y⁻¹ = F g*(s*F (g^d)*s⁻¹)*(F g)⁻¹ := by
        dsimp [y,a]; rw [map_pow]; group
      rw [he,frob_conjugates,← map_inv,← map_mul,← map_mul]
      change F _ = (F g ^ d)^p
      rw [← map_pow,← map_pow]; congr 1; group
    change (MulAut.conj y) (a^i) ∈ B
    rw [map_zpow,show (MulAut.conj y) a = a^p from hbase]
    exact B.zpow_mem (B.pow_mem (mem_zpowers _) p) i
  have hform (x : GL (Fin 2) (ZMod p)) (hx : x ∈ H) : x ∈ B ∨ ∃ b ∈ B, x = b*y :=
    index_two_extension_form B y hy2B hcon x (((Subgroup.closure_le (B ⊔ zpowers y)).mpr (by
      intro a' ha'; rcases (Set.mem_insert_iff.mp ha') with rfl|he
      · exact (le_sup_left : B ≤ B ⊔ zpowers y) (mem_zpowers _)
      · obtain rfl := Set.mem_singleton_iff.mp he; exact (le_sup_right : zpowers y ≤ B ⊔ zpowers y) (mem_zpowers _)) : H ≤ B ⊔ zpowers y) hx)
  let C := B.subgroupOf H
  have hidx : C.index = 2 := C.index_eq_two_iff_exists_notMem_and.mpr ⟨⟨y,hy⟩,hyB,fun t => by
    rcases hform t.val t.prop with ht|⟨b,hb,hbt⟩
    · exact Or.inr ht
    · left; change t.val*y ∈ B; rw [hbt,mul_assoc,← pow_two]; exact B.mul_mem hb hy2B⟩
  have horder : orderOf g = p^2-1 := (orderOf_eq_card_of_zpowers_eq_top hg).trans (by rw [Nat.card_units,GaloisField.card p 2 (by decide)])
  have hmcard : p^2-1 = m*(p+1) := by dsimp [m]; cases p with | zero => omega | succ p => simp [pow_two,Nat.succ_mul,Nat.mul_succ]
  have hprod : p^2-1 = (m*k)*d := by rw [hmcard,hk]; ring
  have hC : Nat.card C = m*k := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBH).toEquiv,Nat.card_zpowers]
    change orderOf (F g ^ d) = _
    rw [orderOf_pow_of_dvd hd0 (by rw [orderOf_injective F (torus_injective p),horder,hprod]; exact dvd_mul_left _ _),
      orderOf_injective F (torus_injective p),horder,hprod,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd0)]
  have hH : Nat.card H = 2*(m*k) := by rw [← C.index_mul_card,hidx,hC]
  have hyI : (zpowers (⟨y,hy⟩ : H)).index = k := by
    have he := (zpowers (⟨y,hy⟩ : H)).index_mul_card
    rw [Nat.card_zpowers,Subgroup.orderOf_mk,hyord,hH] at he
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2*m by dsimp [m]; omega)
    exact he.trans (by ring)
  have hkodd : ¬ 2 ∣ k := by
    rintro ⟨b,hb⟩; obtain ⟨t,ht⟩ := heven
    have h4 : 4 ∣ p+1 := ⟨t*b,by rw [hk,ht,hb]; ring⟩
    omega
  have hcy : IsCyclic C := isCyclic_of_injective (Subgroup.subgroupOfEquivOfLe hBH).toMonoidHom (Subgroup.subgroupOfEquivOfLe hBH).injective
  have : IsZGroup H := ⟨fun q hq Q => by
    by_cases hq2 : q = 2
    · subst q; exact prime_sylow_cyclic_of_index hq (zpowers (⟨y,hy⟩ : H)) (hyI ▸ hkodd) Q
    · exact prime_sylow_cyclic_of_index hq C (by rw [hidx]; exact fun h => hq2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hq.ne_one)) Q⟩
  have hsc (b : (ZMod p)ˣ) : GeneralLinearGroup.scalar (Fin 2) b ∈ H := by
    obtain ⟨i,hi⟩ : b ∈ zpowers u := hu ▸ mem_top _
    rw [← hi,map_zpow,← hy2]; exact H.zpow_mem (H.pow_mem hy 2) i
  let δ := (GeneralLinearGroup.det : GL (Fin 2) (ZMod p) →* (ZMod p)ˣ).comp H.subtype
  have hdy : δ ⟨y,hy⟩ ^2 = u^2 := by
    change y.det^2 = u^2; rw [← map_pow,hy2,GeneralLinearGroup.det_scalar,Fintype.card_fin]
  have hu2 : orderOf (u^2) = m/2 := by
    rw [orderOf_pow_of_dvd (by decide),huord]; rw [huord]; dsimp [m]; omega
  have hdyord : orderOf (δ ⟨y,hy⟩) = m := by
    have he := order_by_square (δ ⟨y,hy⟩) (hdy ▸ hu2) (show 2 ∣ m/2 by dsimp [m]; omega)
    dsimp [m] at *; omega
  have hdets : Function.Surjective δ := by
    have ht : zpowers (δ ⟨y,hy⟩) = ⊤ := (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers,hdyord]; simp [m,Nat.totient_prime (Fact.out : p.Prime)])
    exact δ.range_eq_top.mp (top_unique (ht ▸ zpowers_le.mpr ⟨_,rfl⟩))
  apply heis_R_of_scalars_and_det H hc ho hsc hdets
  apply fixedfree_local_F H hc
  intro h hh v hv
  rcases hform h.val h.prop with ⟨i,hi⟩|⟨b,⟨i,hi⟩,he⟩
  · let w := (g^d)^i
    have hw : F w = h.val := (show F w = a^i by simp [w,a]).trans hi
    exact torus_free p w (fun h1 => hh (Subtype.ext (hw.symm.trans ((congrArg F h1).trans (map_one F))))) v (hw ▸ hv)
  · let w := (g^d)^i*g
    have hw : h.val = F w*s := by rw [he,← hi]; simp [w,y,a,mul_assoc]
    have hsq : h.val^2 = GeneralLinearGroup.scalar (Fin 2) (norm w) := hw ▸ twisted_square p w
    have hnorm : norm w ≠ 1 := by
      have he : norm w = u^((d:ℤ)*i+1) := by simp [w,u,zpow_add,zpow_mul]
      intro h1; rw [he] at h1
      have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr h1
      rw [huord] at hdvd
      have hm2 : (2:ℤ) ∣ (m:ℤ) := by exact_mod_cast (show 2 ∣ m by dsimp [m]; omega)
      have hh := hm2.trans hdvd
      have hd2 : (2:ℤ) ∣ (d:ℤ)*i := (by exact_mod_cast even_iff_two_dvd.mp heven : (2:ℤ) ∣ (d:ℤ)).trans (dvd_mul_right _ _)
      omega
    have hfix : (h.val^2).val *ᵥ v = v := by rw [pow_two,Units.val_mul,← mulVec_mulVec,hv,hv]
    rw [hsq,← torus_scalar] at hfix
    exact torus_free p _ (fun h1 => hnorm (Units.ext ((algebraMap (ZMod p) (GaloisField p 2)).injective
      ((congrArg Units.val h1).trans (map_one _).symm)))) v hfix


theorem heis_conjugate_twisted_torus_passes (H : Subgroup (GL (Fin 2) (ZMod p))) (hc : ¬ p ∣ Nat.card H)
    (ho : p ≠ 2) (g : (GaloisField p 2)ˣ) (hg : zpowers g = ⊤) (d : ℕ) (hd : d ∣ p+1) (he : Even d)
    (hm : p % 4 = 1) (hConj : SubgroupConjugate H
      (closure {nonsplitTorusHom p g ^ d,nonsplitTorusHom p g * nonsplitFrobMat p})) :
    HasPropertyR (HeisExt p H) := by
  obtain ⟨a,ha⟩ := hConj
  let e := ((MulAut.conj a).subgroupMap H).trans (MulEquiv.subgroupCongr ha)
  exact hasPropertyR_of_mulEquiv (heisConjugate H a ha)
    (heis_twisted_torus_passes p hg hd he hm ho (fun h => hc (Nat.card_congr e.toEquiv ▸ h)))

theorem allowed_heis_five_and_up (H : Subgroup (GL (Fin 2) (ZMod p))) (hc : ¬ p ∣ Nat.card H)
    (h5 : 5 ≤ p) (h : IsAllowedHeisComplement p H) : HasPropertyR (HeisExt p H) := by
  rcases h with ⟨hp,_⟩ | ⟨_,g,hg,rest⟩
  · omega
  rcases rest with ⟨d,hd,hdiv,hC⟩ | ⟨hm,d,he,hdiv,_,hC⟩
  · exact heis_conjugate_cyclic_torus_passes p H hc (by omega) g hg d hdiv hd hC
  · exact heis_conjugate_twisted_torus_passes p H hc (by omega) g hg d hdiv he hm hC
end Nonsplit

section FixedPlane
variable {p : ℕ} [Fact p.Prime]

private lemma unipotent_of_fixed_vector {A : GL (Fin 2) (ZMod p)}
    (hd : A.val.det = 1) {v : Fin 2 → ZMod p} (hv : v ≠ 0) (hfix : A.val *ᵥ v = v) :
    A ^ p = 1 := by
  let N := A.val - 1
  have hNv : N *ᵥ v = 0 := by simp [N,sub_mulVec,hfix]
  have hdet : N.det = 0 := by
    by_contra hn; exact hv (Matrix.eq_zero_of_mulVec_eq_zero hn hNv)
  have htrace : A.val 0 0 + A.val 1 1 = 2 := by
    simp [N,det_fin_two] at hdet
    rw [det_fin_two] at hd
    linear_combination hd - hdet
  have hsq : N ^ 2 = 0 := by
    rw [det_fin_two] at hd
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N,pow_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
      first | linear_combination A.val 0 0 * htrace - hd
            | linear_combination A.val 0 1 * htrace
            | linear_combination A.val 1 0 * htrace
            | linear_combination A.val 1 1 * htrace - hd
  have hp2 := (Fact.out : p.Prime).two_le
  have hpow : N ^ p = 0 := by
    calc N^p = N^(2+(p-2)) := by congr 1; omega
         _ = 0 := by rw [pow_add,hsq,zero_mul]
  apply Units.ext
  change A.val ^ p = 1
  calc _ = (1 + N)^p := by rw [show 1 + N = A.val by simp [N]]
       _ = 1 := by rw [add_pow_char_of_commute p (Commute.one_left N),one_pow,hpow,add_zero]

/-- Projection onto one coordinate is injective on the fixed space of a nonidentity
matrix of degree two. -/
private lemma fixed_coordinate {A : GL (Fin 2) (ZMod p)} (hA : A ≠ 1) :
    ∃ k : Fin 2, ∀ v : Fin 2 → ZMod p, A.val *ᵥ v = v → v k = 0 → v = 0 := by
  let N := A.val - 1
  have hn : ∃ i j, N i j ≠ 0 := by
    by_contra! h
    apply hA; apply Units.ext; apply sub_eq_zero.mp
    ext i j; exact h i j
  obtain ⟨i,j,hj⟩ := hn
  have hrow (v : Fin 2 → ZMod p) (h : A.val *ᵥ v = v) :
      N i 0 * v 0 + N i 1 * v 1 = 0 := by
    simpa [mulVec,dotProduct,Fin.sum_univ_two] using congrFun (show N *ᵥ v = 0 by simp [N,sub_mulVec,h]) i
  fin_cases j
  · refine ⟨1,fun v h hv => ?_⟩
    have h0 : v 0 = 0 := (mul_eq_zero.mp (by simpa [hv] using hrow v h)).resolve_left hj
    funext j; fin_cases j <;> assumption
  · refine ⟨0,fun v h hv => ?_⟩
    have h1 : v 1 = 0 := (mul_eq_zero.mp (by simpa [hv] using hrow v h)).resolve_left hj
    funext j; fin_cases j <;> assumption

/-- At the defining prime every faithful coprime linear complement satisfies the
centralizer condition, including complements with reflections. -/
theorem heisComplement_local_F (H : Subgroup (GL (Fin 2) (ZMod p))) (hc : ¬ p ∣ Nat.card H) :
    HasLocalConditionF (HeisExt p H) p := by
  intro g hg hcop Q
  let j := (centralizer ({g} : Set (HeisExt p H))).subtype.comp (Q : Subgroup _).subtype
  let π := (rightHom : HeisExt p H →* H).comp j
  have h1 := (Q.isPGroup'.of_surjective π.rangeRestrict π.rangeRestrict_surjective).card_eq_or_dvd.resolve_right
    (fun h => hc (h.trans π.range.card_subgroup_dvd_card))
  have hπ (t : Q) : (j t).right = 1 := by
    have hm : π t ∈ π.range := ⟨t,rfl⟩
    rw [π.range.eq_bot_iff_card.mpr h1] at hm; exact hm
  have ht (t : Q) : j t = inl (j t).left := SemidirectProduct.ext rfl (hπ t)
  have hgr : g.right.val ≠ 1 := by
    intro h; apply hg; apply orderOf_eq_one_iff.mp
    have he : g = inl g.left := SemidirectProduct.ext rfl (Subtype.ext h)
    have hd := orderOf_dvd_of_pow_eq_one (show g^p = 1 by rw [he,← map_pow,heis3_pow_p,map_one])
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) hd)
  have hcomm (t : Q) : j t*g = g*j t := mem_centralizer_singleton_iff.mp t.val.prop
  have hfix (t : Q) : g.right.val.val *ᵥ (j t).left.v = (j t).left.v := by
    have he := congrArg (fun a : HeisExt p H => a.left.v) (hcomm t)
    change (j t).left.v + (((gl2ActionHeis3 p).comp H.subtype) (j t).right g.left).v =
      g.left.v + g.right.val.val *ᵥ (j t).left.v at he
    rw [hπ,map_one,MulAut.one_apply] at he
    exact add_left_cancel ((add_comm ..).trans he).symm
  by_cases hd : g.right.val.val.det = 1
  · have hv (t : Q) : (j t).left.v = 0 := by
      by_contra hn
      have he : g.right^p = 1 := Subtype.ext (unipotent_of_fixed_vector hd hn (hfix t))
      have hdv := (Nat.dvd_prime (Fact.out : p.Prime)).mp (orderOf_dvd_of_pow_eq_one he)
      rcases hdv with h|h
      · exact hgr (congrArg Subtype.val (orderOf_eq_one_iff.mp h))
      · exact hc (by simpa only [h] using _root_.orderOf_dvd_natCard g.right)
    let C := (centralEmbedding H).range
    have := isCyclic_of_surjective (centralEmbedding H).rangeRestrict (centralEmbedding H).rangeRestrict_surjective
    have hm (t : Q) : j t ∈ C := by
      refine ⟨.ofAdd (j t).left.z,?_⟩
      change inl (centralPoint (j t).left.z) = j t
      rw [ht t]; congr 1; exact Heis3.ext (hv t).symm rfl
    exact isCyclic_of_injective (j.codRestrict C hm) (fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun c : C => c.val) h)))
  · obtain ⟨k,hk⟩ := fixed_coordinate hgr
    let l : Q →* Multiplicative (ZMod p) := {
      toFun t := .ofAdd ((j t).left.v k)
      map_one' := by rw [map_one]; rfl
      map_mul' t s := by
        rw [map_mul]
        change Multiplicative.ofAdd (((j t).left.v + ((((gl2ActionHeis3 p).comp H.subtype) (j t).right) (j s).left).v) k) = _
        rw [hπ,map_one,MulAut.one_apply]; rfl }
    apply isCyclic_of_injective l ((injective_iff_map_eq_one l).mpr ?_)
    intro t he
    have hv := hk _ (hfix t) (congrArg Multiplicative.toAdd he)
    let z := (j t).left.z
    have heq : j t = inl (centralPoint z) := (ht t).trans (congrArg inl (Heis3.ext hv rfl))
    have hconj := congrArg (fun a : HeisExt p H => a*g⁻¹) (hcomm t).symm
    simp only [heq,mul_assoc,mul_inv_cancel, mul_one] at hconj
    have hz : g.right.val.val.det*z = z := by
      have he : inl (centralPoint (g.right.val.val.det*z)) = (inl (centralPoint z) : HeisExt p H) := by
        rw [← conjugate_centralPoint H g z]
        simpa only [mul_assoc] using hconj
      exact congrArg Heis3.z (inl_injective he)
    have hz0 : z = 0 := (mul_eq_zero.mp (show (g.right.val.val.det-1)*z = 0 by linear_combination hz)).resolve_left (sub_ne_zero.mpr hd)
    apply Subtype.ext; apply Subtype.ext
    change j t = 1
    rw [heq,hz0]; rfl

end FixedPlane


section Three
private abbrev GL3plane := GL (Fin 2) (ZMod 3)

/-- Entry `i+8*t` is the matrix A^i B^t, with A of order eight and BAB = A^3. -/
private def sdMat : Fin 16 → Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  ![!![1,0;0,1],
    !![0,1;1,1],
    !![1,1;1,2],
    !![1,2;2,0],
    !![2,0;0,2],
    !![0,2;2,2],
    !![2,2;2,1],
    !![2,1;1,0],
    !![2,2;0,1],
    !![0,1;2,0],
    !![2,0;2,1],
    !![2,1;1,1],
    !![1,1;0,2],
    !![0,2;1,0],
    !![1,0;1,2],
    !![1,2;2,2]]

private def sdMul (i j : Fin 16) : Fin 16 :=
  ⟨((i.val + (if i.val < 8 then 1 else 3)*j.val) % 8 +
    8*((i.val/8+j.val/8)%2)),by omega⟩

private def sdInv : Fin 16 → Fin 16 := ![0,7,6,5,4,3,2,1,8,13,10,15,12,9,14,11]

private lemma sdMat_mul : ∀ i j, sdMat i * sdMat j = sdMat (sdMul i j) := by decide
private lemma sdMat_inverse : ∀ i, sdMat i * sdMat (sdInv i) = 1 ∧
    sdMat (sdInv i) * sdMat i = 1 := by decide

private def sdElem (i : Fin 16) : GL3plane :=
  ⟨sdMat i,sdMat (sdInv i),(sdMat_inverse i).1,(sdMat_inverse i).2⟩

private lemma sdElem_mul (i j : Fin 16) : sdElem i * sdElem j = sdElem (sdMul i j) :=
  Units.ext (sdMat_mul i j)

private lemma sdElem_injective : Function.Injective sdElem := by
  have h : ∀ i j, sdMat i = sdMat j → i = j := by decide
  exact fun i j he => h i j (congrArg Units.val he)

private def sdSub : Subgroup GL3plane where
  carrier := Set.range sdElem
  one_mem' := ⟨0,Units.ext (by decide : sdMat 0 = 1)⟩
  mul_mem' := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact ⟨sdMul i j,(sdElem_mul i j).symm⟩
  inv_mem' := by
    rintro _ ⟨i,rfl⟩; exact ⟨sdInv i,Units.ext rfl⟩

private lemma card_GL3plane : Nat.card GL3plane = 48 := by
  rw [Matrix.card_GL_field]; decide

private lemma card_sdSub : Nat.card sdSub = 16 := by
  exact (Nat.card_congr (Equiv.ofInjective sdElem sdElem_injective).symm).trans (Nat.card_fin 16)

private def sdSylow : Sylow 2 GL3plane :=
  (IsPGroup.of_card (show Nat.card sdSub = 2^4 from card_sdSub)).toSylow (by
    have h := sdSub.card_mul_index
    rw [card_sdSub,card_GL3plane] at h; omega)

private lemma three_coprime_two (H : Subgroup GL3plane) (hc : ¬3 ∣ Nat.card H) :
    IsPGroup 2 H := by
  apply isPGroup_iff_card_dvd_pow.mpr; use 4
  have h := H.card_subgroup_dvd_card
  rw [card_GL3plane] at h
  have hd : Nat.Coprime (Nat.card H) 3 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hc |>.symm
  exact hd.dvd_of_dvd_mul_left (by simpa using h : Nat.card H ∣ 3 * 2^4)


private def rotation (i : Fin 8) : Fin 16 := ⟨i.val,by omega⟩
private def outside (i : Fin 8) : Fin 16 := ⟨8+i.val,by omega⟩
private def rotMask : Fin 4 → Fin 256 := ![255,85,17,1]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma cyclic_eight_masks : ∀ m : Fin 256, m.val.testBit 0 = true →
    (∀ i j : Fin 8, m.val.testBit i.val = true → m.val.testBit j.val = true →
        m.val.testBit (i+j).val = true) → ∃ d : Fin 4, m = rotMask d := by decide

/-- The rotations in any subgroup of SD16 are the multiples of 1, 2, 4 or 8. -/
private lemma rotations_in_subgroup (H : Subgroup GL3plane) :
    ∃ d : Fin 4, ∀ i : Fin 8, sdElem (rotation i) ∈ H ↔ (rotMask d).val.testBit i.val := by
  let bs := List.ofFn fun i : Fin 8 => decide (sdElem (rotation i) ∈ H)
  let m : Fin 256 := ⟨(BitVec.ofBoolListLE bs).toNat,by
    have := (BitVec.ofBoolListLE bs).isLt; simpa [bs] using this⟩
  have hm (i : Fin 8) : m.val.testBit i.val = decide (sdElem (rotation i) ∈ H) := by
    change (BitVec.ofBoolListLE bs).getLsbD i.val = _
    rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
    fin_cases i <;> rfl
  have r0 : sdElem (rotation 0) = 1 := Units.ext (by decide)
  have hr : ∀ i j, sdMul (rotation i) (rotation j) = rotation (i+j) := by decide
  obtain ⟨d,hd⟩ := cyclic_eight_masks m (by rw [show 0 = (0 : Fin 8).val from rfl,hm,r0]; exact decide_eq_true H.one_mem) (by
    intro i j hi hj
    simp only [hm,decide_eq_true_eq] at hi hj ⊢
    rw [← hr,← sdElem_mul]; exact H.mul_mem hi hj)
  refine ⟨d,fun i => ?_⟩
  rw [← hd,hm,decide_eq_true_eq]

private def sdForm (d : Fin 4) (e : Fin 9) (i : Fin 16) : Bool :=
  if i.val < 8 then (rotMask d).val.testBit i.val
  else decide (e.val < 8) && (rotMask d).val.testBit ((i.val+8-e.val)%8)

/-- A nonempty intersection with the other coset is obtained by translating the rotations. -/
private lemma subgroup_sdForm (H : Subgroup GL3plane) :
    ∃ d e, ∀ i, sdElem i ∈ H ↔ sdForm d e i := by
  obtain ⟨d,hd⟩ := rotations_in_subgroup H
  by_cases hout : ∃ t, sdElem (outside t) ∈ H
  · obtain ⟨t,ht⟩ := hout
    refine ⟨d,⟨t.val,by omega⟩,fun i => ?_⟩
    by_cases hi : i.val < 8
    · exact (hd ⟨i.val,hi⟩).trans (by simp [sdForm,hi])
    · let k : Fin 8 := ⟨(i.val+8-t.val)%8,Nat.mod_lt _ (by decide)⟩
      have hmul : sdElem (rotation k) * sdElem (outside t) = sdElem i := by
        have key : ∀ (a : Fin 16) (b : Fin 8), 8 ≤ a.val →
            sdMul (rotation ⟨(a.val+8-b.val)%8,Nat.mod_lt _ (by decide)⟩) (outside b) = a := by decide
        exact (sdElem_mul ..).trans (congrArg sdElem (key i t (by omega)))
      rw [← hmul,H.mul_mem_cancel_right ht,hd]
      simp [sdForm,hi,k,t.isLt]
  · refine ⟨d,8,fun i => ?_⟩
    by_cases hi : i.val < 8
    · exact (hd ⟨i.val,hi⟩).trans (by simp [sdForm,hi])
    · have he : i = outside ⟨i.val-8,by omega⟩ := Fin.ext (by simp [outside]; omega)
      have hn : sdElem i ∉ H := fun h => hout ⟨_,he ▸ h⟩
      simp [sdForm,hi,hn]


private def sdTargetMask : Fin 4 → Nat := ![255,21845,4369,17425]
private def sdTestRow : Fin 4 → (Fin 2 → ZMod 3) := ![![1,0],![1,1],![1,2],![0,1]]

private def sdNegative (i : Fin 16) : Bool := decide ((i.val+i.val/8)%2 = 1)
private def sdNegates (r : Fin 4) (i : Fin 16) : Bool :=
  (![1040,16400,272,4112] r : Nat).testBit i.val

/- Exhaustion of the four rotation subgroups and the nine choices of a coset,
with the ninth choice denoting an empty coset. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma sd_candidates : ∀ (d : Fin 4) (e : Fin 9),
    (∃ i, sdForm d e i = true ∧ sdNegative i = true) →
    (∀ r, ∃ i, sdForm d e i = true ∧ sdNegates r i = true) →
    ¬ (sdForm d e 2 = true ∧ sdForm d e 9 = true) →
      ∃ c : Fin 4, ∀ i, sdForm d e i = (sdTargetMask c).testBit i.val := by decide

private lemma passing_sd_mask (H : Subgroup GL3plane) (hH : H ≤ sdSub) (hc : ¬3 ∣ Nat.card H)
    (hR : HasPropertyR (HeisExt 3 H)) :
    ∃ c : Fin 4, ∀ i, sdElem i ∈ H ↔ (sdTargetMask c).testBit i.val := by
  obtain ⟨d,e,hde⟩ := subgroup_sdForm H
  let δ := (GeneralLinearGroup.det : GL3plane →* (ZMod 3)ˣ).comp H.subtype
  have hneg : ∀ i, (sdMat i).det = -1 ↔ sdNegative i = true := by decide
  have hn : ∃ i, sdForm d e i = true ∧ sdNegative i = true := by
    obtain ⟨x,hx⟩ := heisComplement_det_surjective H hc hR (-1)
    obtain ⟨i,hi⟩ := hH x.prop
    refine ⟨i,(hde i).mp (hi ▸ x.prop),(hneg i).mp ?_⟩
    change (sdElem i).val.det = -1
    rw [hi]; exact congrArg Units.val hx
  have hrow : ∀ (r : Fin 4) (i : Fin 16),
       (∀ j : Fin 2, sdTestRow r 0 * sdMat i 0 j + sdTestRow r 1 * sdMat i 1 j = -sdTestRow r j) →
       sdNegates r i = true := by decide
  have hr : ∀ r, ∃ i, sdForm d e i = true ∧ sdNegates r i = true := by
    intro r
    obtain ⟨x,hx⟩ := heisComplement_row_scalings H hc (by decide) hR (sdTestRow r) (-1)
    obtain ⟨i,hi⟩ := hH x.prop
    refine ⟨i,(hde i).mp (hi ▸ x.prop),hrow r i fun j => ?_⟩
    have hh := hx (Pi.single j 1)
    rw [← hi] at hh
    simp only [mulVec_single_one,dotProduct_single_one,Units.val_neg,Units.val_one,neg_one_mul] at hh
    simpa [sdElem,dotProduct,Fin.sum_univ_two] using hh
  have hk : ¬ (sdForm d e 2 = true ∧ sdForm d e 9 = true) := by
    rintro ⟨h2,h9⟩
    let a : H := ⟨_,(hde 2).mpr h2⟩
    let b : H := ⟨_,(hde 9).mpr h9⟩
    have : IsZGroup δ.ker := heis_det_kernel_ZGroup H hc hR
    have hpK := (three_coprime_two H hc).to_subgroup δ.ker
    have : IsCyclic (⊤ : Subgroup δ.ker) := (hpK.to_subgroup ⊤).isCyclic_of_isZGroup
    have : IsCyclic δ.ker := isCyclic_of_surjective (Subgroup.topEquiv (G := δ.ker)).toMonoidHom Subgroup.topEquiv.surjective
    let x : δ.ker := ⟨a,Units.ext (by decide : (sdMat 2).det = 1)⟩
    let y : δ.ker := ⟨b,Units.ext (by decide : (sdMat 9).det = 1)⟩
    have hh := congrArg (fun z : δ.ker => z.val.val) (mul_comm' x y)
    change sdElem 2 * sdElem 9 = sdElem 9 * sdElem 2 at hh
    have hne : sdMul 2 9 ≠ sdMul 9 2 := by decide
    exact hne (sdElem_injective ((sdElem_mul 2 9).symm.trans (hh.trans (sdElem_mul 9 2))))
  obtain ⟨c,hc'⟩ := sd_candidates d e hn hr hk
  exact ⟨c,fun i => (hde i).trans (by rw [hc'])⟩


private def sdLeft : Fin 4 → Fin 16 := ![1,14,8,10]
private def sdRight : Fin 4 → Fin 16 := ![1,12,12,14]

private def sdPowers : Fin 16 → Fin 8 → Fin 16 :=
  ![ ![0,0,0,0,0,0,0,0],
     ![0,1,2,3,4,5,6,7],
     ![0,2,4,6,0,2,4,6],
     ![0,3,6,1,4,7,2,5],
     ![0,4,0,4,0,4,0,4],
     ![0,5,2,7,4,1,6,3],
     ![0,6,4,2,0,6,4,2],
     ![0,7,6,5,4,3,2,1],
     ![0,8,0,8,0,8,0,8],
     ![0,9,4,13,0,9,4,13],
     ![0,10,0,10,0,10,0,10],
     ![0,11,4,15,0,11,4,15],
     ![0,12,0,12,0,12,0,12],
     ![0,13,4,9,0,13,4,9],
     ![0,14,0,14,0,14,0,14],
     ![0,15,4,11,0,15,4,11]]

private def sdPow (i : Fin 16) (n : ℕ) := sdPowers i ⟨n%8,Nat.mod_lt _ (by decide)⟩

private lemma sdElem_pow (i : Fin 16) (n : Nat) : sdElem (sdPow i n) = sdElem i ^ n := by
  have hz : ∀ a, sdPowers a 0 = 0 := by decide
  have hs : ∀ (a : Fin 16) (k : Fin 8), sdPowers a (k+1) = sdMul (sdPowers a k) a := by decide
  induction n with
  | zero => rw [pow_zero]; change sdElem (sdPowers i 0) = 1; rw [hz]; exact Units.ext (by decide : sdMat 0 = 1)
  | succ n ih =>
    let k : Fin 8 := ⟨n%8,Nat.mod_lt _ (by decide)⟩
    have he : (⟨(n+1)%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = k+1 := Fin.ext (by simp [Fin.add_def,k,Nat.mod_add_mod])
    change sdElem (sdPowers i _) = _
    rw [he,hs,← sdElem_mul,pow_succ]
    exact congrArg (· * sdElem i) ih

private def sdModel (c : Fin 4) : Subgroup GL3plane where
  carrier := {x | ∃ i, (sdTargetMask c).testBit i.val = true ∧ sdElem i = x}
  one_mem' := ⟨0,(by decide : ∀ a : Fin 4, (sdTargetMask a).testBit 0 = true) c,Units.ext (by decide)⟩
  mul_mem' := by
    rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    have hm : ∀ a i j, (sdTargetMask a).testBit (i : Fin 16).val = true →
        (sdTargetMask a).testBit (j : Fin 16).val = true →
        (sdTargetMask a).testBit (sdMul i j).val = true := by decide
    exact ⟨_,hm c i j hi hj,(sdElem_mul i j).symm⟩
  inv_mem' := by
    rintro _ ⟨i,hi,rfl⟩
    have hm : ∀ a i, (sdTargetMask a).testBit (i : Fin 16).val = true →
        (sdTargetMask a).testBit (sdInv i).val = true := by decide
    exact ⟨_,hm c i hi,Units.ext rfl⟩

private lemma sdModel_closure (c : Fin 4) : sdModel c = closure {sdElem (sdLeft c),sdElem (sdRight c)} := by
  let J := closure {sdElem (sdLeft c),sdElem (sdRight c)}
  have hl : sdElem (sdLeft c) ∈ J := subset_closure (Set.mem_insert ..)
  have hr : sdElem (sdRight c) ∈ J := subset_closure (Set.mem_insert_of_mem _ rfl)
  have hw : ∀ a (i : Fin 16), (sdTargetMask a).testBit i.val = true → ∃ (n : Fin 8) (b : Fin 2),
      sdMul (sdPow (sdMul (sdLeft a) (sdRight a)) n.val) (sdPow (sdLeft a) b.val) = i := by decide
  apply le_antisymm
  · rintro _ ⟨i,hi,rfl⟩
    obtain ⟨n,b,he⟩ := hw c i hi
    rw [← he,← sdElem_mul,sdElem_pow,sdElem_pow,← sdElem_mul]
    exact J.mul_mem (J.pow_mem (J.mul_mem hl hr) _) (J.pow_mem hl _)
  · rw [Subgroup.closure_le]
    have h : ∀ a, (sdTargetMask a).testBit (sdLeft a).val = true ∧
        (sdTargetMask a).testBit (sdRight a).val = true := by decide
    rintro x (hx|hx)
    · exact ⟨_,(h c).1,hx.symm⟩
    · exact ⟨_,(h c).2,(show x = _ from hx).symm⟩

private def sdBasisChange : Fin 4 → GL3plane := ![⟨!![1,0;0,1],!![1,0;0,1],by decide,by decide⟩,
  ⟨!![1,1;1,0],!![0,1;1,2],by decide,by decide⟩,
  ⟨!![2,1;0,1],!![2,1;0,1],by decide,by decide⟩,
  ⟨!![1,0;1,1],!![1,0;2,1],by decide,by decide⟩]
private def canonicalLeft : Fin 4 → GL3plane := ![
  ⟨Matrix.of ![![(0 : ZMod 3), 1], ![1, 1]], Matrix.of ![![(-1 : ZMod 3), 1], ![1, 0]], by decide, by decide⟩,
  ⟨Matrix.of ![![(-1 : ZMod 3), 0], ![0, 1]], Matrix.of ![![(-1 : ZMod 3), 0], ![0, 1]], by decide, by decide⟩,
  ⟨Matrix.of ![![(-1 : ZMod 3), 0], ![0, 1]], Matrix.of ![![(-1 : ZMod 3), 0], ![0, 1]], by decide, by decide⟩,
  ⟨Matrix.of ![![(-1 : ZMod 3), 0], ![0, 1]], Matrix.of ![![(-1 : ZMod 3), 0], ![0, 1]], by decide, by decide⟩]
private def canonicalRight : Fin 4 → GL3plane := ![
  ⟨Matrix.of ![![(0 : ZMod 3), 1], ![1, 1]], Matrix.of ![![(-1 : ZMod 3), 1], ![1, 0]], by decide, by decide⟩,
  ⟨Matrix.of ![![(0 : ZMod 3), 1], ![1, 0]], Matrix.of ![![(0 : ZMod 3), 1], ![1, 0]], by decide, by decide⟩,
  ⟨Matrix.of ![![(1 : ZMod 3), 0], ![0, -1]], Matrix.of ![![(1 : ZMod 3), 0], ![0, -1]], by decide, by decide⟩,
  ⟨Matrix.of ![![(1 : ZMod 3), 0], ![0, -1]], Matrix.of ![![(1 : ZMod 3), 0], ![0, -1]], by decide, by decide⟩]
private def canonicalThree : Fin 4 → Subgroup GL3plane :=
  ![heisComp3_C8,heisComp3_D8,heisComp3_V4,heisComp3_V4]


set_option maxHeartbeats 12000 in
private lemma canonical_closure (c : Fin 4) :
    closure {canonicalLeft c,canonicalRight c} = canonicalThree c := by

  have cases4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases cases4 c with rfl | rfl | rfl | rfl
  · rw [show canonicalThree 0 = heisComp3_C8 from rfl]
    unfold heisComp3_C8
    apply congrArg Subgroup.closure
    have he : canonicalRight 0 = canonicalLeft 0 := Units.ext (by decide)
    calc {canonicalLeft 0,canonicalRight 0} = ({canonicalLeft 0,canonicalLeft 0} : Set GL3plane) :=
           congrArg (fun y : GL3plane => ({canonicalLeft 0,y} : Set GL3plane)) he
         _ = {canonicalLeft 0} := Set.pair_eq_singleton _
         _ = _ := congrArg (fun y : GL3plane => ({y} : Set GL3plane)) (Units.ext (by decide))
  · rw [show canonicalThree 1 = heisComp3_D8 from rfl]
    unfold heisComp3_D8
    apply congrArg Subgroup.closure
    apply congrArg₂ (fun x y : GL3plane => ({x,y} : Set GL3plane)) <;> apply Units.ext <;> decide
  · rw [show canonicalThree 2 = heisComp3_V4 from rfl]
    unfold heisComp3_V4
    apply congrArg Subgroup.closure
    apply congrArg₂ (fun x y : GL3plane => ({x,y} : Set GL3plane)) <;> apply Units.ext <;> decide
  · rw [show canonicalThree 3 = heisComp3_V4 from rfl]
    unfold heisComp3_V4
    apply congrArg Subgroup.closure
    apply congrArg₂ (fun x y : GL3plane => ({x,y} : Set GL3plane)) <;> apply Units.ext <;> decide

private lemma sd_left_change (c : Fin 4) :
    (MulAut.conj (sdBasisChange c)) (sdElem (sdLeft c)) = canonicalLeft c := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Units.ext
  exact (by decide : ∀ d, (sdBasisChange d).val * sdMat (sdLeft d) = (canonicalLeft d).val * (sdBasisChange d).val) c

private lemma sd_right_change (c : Fin 4) :
    (MulAut.conj (sdBasisChange c)) (sdElem (sdRight c)) = canonicalRight c := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Units.ext
  exact (by decide : ∀ d, (sdBasisChange d).val * sdMat (sdRight d) = (canonicalRight d).val * (sdBasisChange d).val) c

private lemma sd_basis_change (c : Fin 4) :
    (sdModel c).map (MulAut.conj (sdBasisChange c)).toMonoidHom = canonicalThree c := by
  rw [sdModel_closure,MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton]
  exact (congrArg Subgroup.closure (congrArg₂ (fun x y : GL3plane => ({x,y} : Set GL3plane))
    (sd_left_change c) (sd_right_change c))).trans (canonical_closure c)

/-- Necessity at three. A coprime complement embeds after conjugation in the explicit
semidihedral Sylow subgroup. The four passing masks give three conjugacy classes. -/
theorem heis_three_necessary (H : Subgroup (GL (Fin 2) (ZMod 3))) (hc : ¬3 ∣ Nat.card H)
    (hR : HasPropertyR (HeisExt 3 H)) : IsAllowedHeisComplement 3 H := by
  obtain ⟨S,hS⟩ := (three_coprime_two H hc).exists_le_sylow
  obtain ⟨a,ha⟩ := MulAction.exists_smul_eq GL3plane S sdSylow
  let J := H.map (MulAut.conj a).toMonoidHom
  have hJ : J ≤ sdSub := by
    have h := Subgroup.map_mono (f := (MulAut.conj a).toMonoidHom) hS
    have he : (S : Subgroup GL3plane).map (MulAut.conj a).toMonoidHom = sdSub :=
      congrArg Sylow.toSubgroup ha
    exact h.trans (le_of_eq he)
  let eqJ := (MulAut.conj a).subgroupMap H
  have hjcard : Nat.card H = Nat.card J := Nat.card_congr eqJ.toEquiv
  have hcJ : ¬3 ∣ Nat.card J := hjcard ▸ hc
  obtain ⟨c,hc'⟩ := passing_sd_mask J hJ hcJ (hasPropertyR_of_mulEquiv (heisConjugate H a rfl).symm hR)
  have he : J = sdModel c := by
    apply le_antisymm
    · intro x hx; obtain ⟨i,rfl⟩ := hJ hx
      exact ⟨i,(hc' i).mp hx,rfl⟩
    · rintro _ ⟨i,hi,rfl⟩; exact (hc' i).mpr hi
  have hcanon : SubgroupConjugate H (canonicalThree c) := by
    refine ⟨sdBasisChange c * a,?_⟩
    have h := sd_basis_change c
    rw [← he] at h
    change (H.map (MulAut.conj a).toMonoidHom).map _ = _ at h
    rw [Subgroup.map_map] at h
    have comp : (MulAut.conj (sdBasisChange c*a)).toMonoidHom =
        (MulAut.conj (sdBasisChange c)).toMonoidHom.comp (MulAut.conj a).toMonoidHom := by
      ext x : 1
      change (sdBasisChange c*a)*x*(sdBasisChange c*a)⁻¹ = sdBasisChange c*(a*x*a⁻¹)*(sdBasisChange c)⁻¹
      group
    exact (congrArg (fun f : GL3plane →* GL3plane => H.map f) comp).trans h
  refine Or.inl ⟨rfl,?_⟩
  fin_cases c
  · exact Or.inr (Or.inr hcanon)
  · exact Or.inr (Or.inl hcanon)
  · exact Or.inl hcanon
  · exact Or.inl hcanon


private lemma sdModel_le (c : Fin 4) : sdModel c ≤ sdSub := by
  rintro _ ⟨i,_,rfl⟩; exact ⟨i,rfl⟩

private lemma sdModel_coprime (c : Fin 4) : ¬3 ∣ Nat.card (sdModel c) := by
  intro h
  have hd := h.trans (Subgroup.card_dvd_of_le (sdModel_le c))
  rw [card_sdSub] at hd; exact (by decide : ¬3 ∣ 16) hd

private def dihedralCode (c : Fin 4) : DihedralGroup 4 → Fin 16
  | .r i => sdPow (sdMul (sdLeft c) (sdRight c)) i.val
  | .sr i => sdMul (sdLeft c) (sdPow (sdMul (sdLeft c) (sdRight c)) i.val)

private lemma sdModel_R (c : Fin 4) : HasPropertyR (sdModel c) := by
  by_cases hc : c = 0
  · subst c
    have he : sdModel 0 = zpowers (sdElem 1) := by
      rw [sdModel_closure,zpowers_eq_closure]
      change closure {sdElem 1,sdElem 1} = closure {sdElem 1}; simp
    rw [he]; exact hasPropertyR_of_isCyclic _
  · have hm : ∀ a : Fin 4, a ≠ 0 → ∀ x y : DihedralGroup 4,
        dihedralCode a (x*y) = sdMul (dihedralCode a x) (dihedralCode a y) := by decide
    have hc' : ∀ a : Fin 4, a ≠ 0 → ∀ x, (sdTargetMask a).testBit (dihedralCode a x).val = true := by decide
    let f : DihedralGroup 4 →* sdModel c := {
      toFun x := ⟨_,dihedralCode c x,hc' c hc x,rfl⟩
      map_one' := Subtype.ext ((congrArg sdElem ((by decide : ∀ a, dihedralCode a 1 = 0) c)).trans (Units.ext (by decide : sdMat 0 = 1)))
      map_mul' x y := Subtype.ext ((congrArg sdElem (hm c hc x y)).trans (sdElem_mul ..).symm) }
    have hall : ∀ a : Fin 4, a ≠ 0 → ∀ i : Fin 16, (sdTargetMask a).testBit i.val = true →
        ∃ x : DihedralGroup 4, dihedralCode a x = i := by decide
    have hs : Function.Surjective f := by
      intro x; obtain ⟨i,hi,hx⟩ := x.prop
      obtain ⟨w,hw⟩ := hall c hc i hi
      exact ⟨w,Subtype.ext ((congrArg sdElem hw).trans hx)⟩
    exact hasPropertyR_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hs).symm
      (lem_2_1_basics_proved.1 f.ker (hasPropertyR_dihedral_two_pow 3 (by decide)))

private lemma sdModel_det (c : Fin 4) :
    Function.Surjective ((GeneralLinearGroup.det : GL3plane →* (ZMod 3)ˣ).comp (sdModel c).subtype) := by
  have hu : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide
  have hm : ∀ a, ∃ i : Fin 16, (sdTargetMask a).testBit i.val = true ∧ (sdMat i).det = -1 := by decide
  intro u; rcases hu u with rfl | rfl
  · exact ⟨1,map_one _⟩
  · obtain ⟨i,hi,h⟩ := hm c
    exact ⟨⟨sdElem i,⟨i,hi,rfl⟩⟩,Units.ext h⟩

private lemma sdModel_scalars (c : Fin 4) (k : (ZMod 3)ˣ) :
    GeneralLinearGroup.scalar (Fin 2) k ∈ sdModel c := by
  have hu : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide
  rcases hu k with rfl | rfl
  · rw [map_one]; exact (sdModel c).one_mem
  · have hm : ∀ a, (sdTargetMask a).testBit 4 = true := by decide
    exact ⟨4,hm c,Units.ext (by decide)⟩

private lemma sdModel_local_two (c : Fin 4) : HasLocalConditionF (HeisExt 3 (sdModel c)) 2 := by
  let H := sdModel c
  let G := HeisExt 3 H
  let π : G →* H := rightHom
  have hc := sdModel_coprime c
  have hp := three_coprime_two H hc
  intro g hg hcop Q
  have hgπ : g.right = 1 := by
    by_contra hn
    have hd := (hp.dvd_orderOf hn).trans (orderOf_map_dvd π g)
    exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_refl _))
  let j := (centralizer ({g} : Set G)).subtype.comp (Q : Subgroup _).subtype
  let f := π.comp j
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_one _).mpr
    intro t ht
    have hx : j t = inl (j t).left := SemidirectProduct.ext rfl ht
    have he : t^3 = 1 := by
      apply Subtype.ext; apply Subtype.ext
      change j (t^3) = 1; rw [map_pow,hx,← map_pow,heis3_pow_p,map_one]
    obtain ⟨n,hn⟩ := Q.isPGroup' t
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 3 2).pow_right n)
      (orderOf_dvd_of_pow_eq_one he) (orderOf_dvd_of_pow_eq_one hn))
  have hcomm (t : Q) : j t * g = g * j t := mem_centralizer_singleton_iff.mp t.val.prop
  by_cases hv : g.left.v = 0
  · have he : g = inl (centralPoint g.left.z) := SemidirectProduct.ext (Heis3.ext hv rfl) hgπ
    have hz : g.left.z ≠ 0 := by intro h; exact hg (he.trans (by rw [h]; rfl))
    have hrot : ∀ a i, (sdTargetMask a).testBit (i : Fin 16).val = true → (sdMat i).det = 1 →
        ∃ n : Fin 4, sdPow 2 n.val = i := by decide
    let F := H.subtype.comp f
    let C := zpowers (sdElem 2)
    have hm (t : Q) : F t ∈ C := by
      have h := mul_inv_eq_iff_eq_mul.mpr (hcomm t)
      have hh := ((congrArg (fun z : G => j t*z*(j t)⁻¹) he).symm.trans h).trans he
      rw [conjugate_centralPoint] at hh
      have hdet : (F t).val.det = 1 := by
        apply (mul_right_cancel₀ hz)
        rw [one_mul]
        change (j t).right.val.val.det*g.left.z = g.left.z
        exact congrArg Heis3.z (inl_injective hh)
      obtain ⟨i,hi,hei⟩ := (f t).prop
      have hm : (sdElem i).val.det = 1 := hei ▸ hdet
      obtain ⟨n,hn⟩ := hrot c i hi hm
      change (f t).val ∈ zpowers (sdElem 2)
      rw [← hei,← hn,sdElem_pow]
      exact npow_mem_zpowers _ _
    exact isCyclic_of_injective (F.codRestrict C hm)
      (fun _ _ h => hf (H.subtype_injective (congrArg (fun w : C => w.val) h)))
  · let δ := (GeneralLinearGroup.det : GL3plane →* (ZMod 3)ˣ).comp (H.subtype.comp f)
    apply isCyclic_of_injective δ ((injective_iff_map_eq_one δ).mpr ?_)
    intro t ht
    have h := congrArg (fun y : G => y.left.v) (hcomm t)
    change (j t).left.v + (f t).val.val *ᵥ g.left.v =
      g.left.v + ((((gl2ActionHeis3 3).comp H.subtype) g.right) (j t).left).v at h
    rw [hgπ,map_one,MulAut.one_apply,add_comm g.left.v] at h
    have he : (f t)^3 = 1 := Subtype.ext (unipotent_of_fixed_vector
      (congrArg Units.val ht) hv (add_left_cancel h))
    have hd := (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one he)
    have h1 := hd.resolve_right fun hh => hc (by simpa only [hh] using _root_.orderOf_dvd_natCard (f t))
    exact hf ((orderOf_eq_one_iff.mp h1).trans f.map_one.symm)

private lemma sdModel_passes (c : Fin 4) : HasPropertyR (HeisExt 3 (sdModel c)) := by
  let H := sdModel c
  let G := HeisExt 3 H
  let i : H →* G := inr
  let e := MonoidHom.ofInjective (f := i) inr_injective
  have hc := sdModel_coprime c
  have hp := three_coprime_two H hc
  have hcard : Nat.card G = 3^3 * Nat.card H := (SemidirectProduct.card).trans (by rw [heis3_card])
  have hi : i.range.index = 27 := by
    have h := i.range.card_mul_index
    rw [← Nat.card_congr e.toEquiv,hcard,mul_comm (3^3)] at h
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h
  let S : Sylow 2 G := (hp.of_surjective i.rangeRestrict i.rangeRestrict_surjective).toSylow (by rw [hi]; decide)
  apply lem_2_1_basics_proved.2.2.mpr
  intro q hq hd
  by_cases h : q = 3
  · subst q; exact local_of_scalars_and_det H hc (by decide) (sdModel_scalars c) (sdModel_det c) (heisComplement_local_F H hc)
  · change q ∣ Nat.card G at hd
    rw [hcard] at hd
    have hH := (hq.dvd_mul.mp hd).resolve_left fun h3 =>
      h (((Nat.dvd_prime Nat.prime_three).mp (hq.dvd_of_dvd_pow h3)).resolve_left hq.ne_one)
    obtain ⟨n,hn⟩ := hp.exists_card_eq
    rw [hn] at hH
    have h2 := ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow hH)).resolve_left hq.ne_one
    subst q
    apply (local_iff_fusion S (sdModel_local_two c)).mpr
    have hSyl : HasPropertyR S := hasPropertyR_of_mulEquiv e.symm (sdModel_R c)
    intro θ ht; obtain ⟨a,ha⟩ := hSyl θ ht.1
    exact ⟨a,_,ha,0,zero_mem _,by simp⟩

private lemma canonical_passes (c : Fin 4) : HasPropertyR (HeisExt 3 (canonicalThree c)) :=
  hasPropertyR_of_mulEquiv (heisConjugate (sdModel c) (sdBasisChange c) (sd_basis_change c)).symm
    (sdModel_passes c)

/-- The entire exceptional case at three, with precisely the three matrix groups
used in the frozen classification. -/
theorem heis_three_iff (H : Subgroup (GL (Fin 2) (ZMod 3))) (hc : ¬3 ∣ Nat.card H) :
    HasPropertyR (HeisExt 3 H) ↔ IsAllowedHeisComplement 3 H := by
  refine ⟨heis_three_necessary H hc,?_⟩
  rintro (⟨hp,h⟩|⟨h,_⟩)
  · cases hp
    rcases h with ⟨a,ha⟩ | ⟨a,ha⟩ | ⟨a,ha⟩
    · exact hasPropertyR_of_mulEquiv (heisConjugate H a ha) (canonical_passes 2)
    · exact hasPropertyR_of_mulEquiv (heisConjugate H a ha) (canonical_passes 1)
    · exact hasPropertyR_of_mulEquiv (heisConjugate H a ha) (canonical_passes 0)
  · omega

end Three


section ComplementTorus
variable {p : ℕ} [Fact p.Prime] (H : Subgroup (GL (Fin 2) (ZMod p)))

/-- A passing complement has an abelian normal subgroup containing a nonscalar
matrix. This includes the case where its determinant kernel is central. -/
private theorem heis_normal_abelian_nonscalar (hc : ¬ p ∣ Nat.card H) (ho : p ≠ 2)
    (hR : HasPropertyR (HeisExt p H)) :
    ∃ N : Subgroup H, N.Normal ∧ IsMulCommutative N ∧
      ¬ N ≤ (center (GL (Fin 2) (ZMod p))).comap H.subtype := by
  let Z := (center (GL (Fin 2) (ZMod p))).comap H.subtype
  let δ := (GeneralLinearGroup.det : GL (Fin 2) (ZMod p) →* (ZMod p)ˣ).comp H.subtype
  let K := δ.ker
  have hδ := heisComplement_det_surjective H hc hR
  have hz : Z ≤ center H := by
    intro t ht; rw [Subgroup.mem_center_iff]; intro y; apply Subtype.ext
    exact Subgroup.mem_center_iff.mp ht y.val
  have hH : ¬ (⊤ : Subgroup H) ≤ Z := by
    intro hall
    have hs : Function.Surjective (fun u : (ZMod p)ˣ => u^2) := by
      intro k; obtain ⟨h,hh⟩ := hδ k
      have hm : h.val ∈ center (GL (Fin 2) (ZMod p)) := hall (mem_top h)
      rw [GeneralLinearGroup.center_eq_range_scalar] at hm
      obtain ⟨u,hu⟩ := hm
      exact ⟨u,by simpa [δ] using (congrArg GeneralLinearGroup.det hu).trans hh⟩
    have hi := (Finite.injective_iff_surjective (f := fun u : (ZMod p)ˣ => u^2)).mpr hs
    have he := hi (show (-1 : (ZMod p)ˣ)^2 = 1^2 by simp)
    have htwo : (2 : ZMod p) = 0 := by
      have : -(1 : ZMod p) = 1 := congrArg Units.val he
      linear_combination -this
    exact ho (((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp htwo)).resolve_left
      (Fact.out : p.Prime).ne_one)
  by_cases hk : K ≤ Z
  · have hcomm := δ.isMulCommutative_of_isCyclic_of_ker_le_center (hk.trans hz)
    exact ⟨⊤,inferInstance,by infer_instance,hH⟩
  let D := (commutator K).map K.subtype
  have hZ : IsZGroup K := heis_det_kernel_ZGroup H hc hR
  by_cases hd : D ≤ Z
  · have hd' : (Abelianization.of : K →* Abelianization K).ker ≤ center K := by
      rw [Abelianization.ker_of]
      intro x hx; apply Subgroup.mem_center_iff.mpr; intro y; apply Subtype.ext
      exact Subgroup.mem_center_iff.mp (hz (hd ⟨x,hx,rfl⟩)) y.val
    exact ⟨K,inferInstance,Abelianization.of.isMulCommutative_of_isCyclic_of_ker_le_center hd',hk⟩
  · have : IsCyclic (commutator K) := IsZGroup.isCyclic_commutator K
    have : IsCyclic D := isCyclic_of_surjective (K.subtype.subgroupMap (commutator K))
      (K.subtype.subgroupMap_surjective (commutator K))
    exact ⟨D,inferInstance,inferInstance,hd⟩


private lemma two_nonzero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h; have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
  exact hp (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (Fact.out : p.Prime).ne_one)

private lemma traceless_commutant {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (A B : Matrix (Fin 2) (Fin 2) F) (ha : A.trace = 0) (hb : B.trace = 0)
    (hn : A ≠ 0) (hc : A*B = B*A) : ∃ k : F, B = k • A := by
  have hA : A 1 1 = -A 0 0 := by
    simp [Matrix.trace,Fin.sum_univ_two] at ha; linear_combination ha
  have hB : B 1 1 = -B 0 0 := by
    simp [Matrix.trace,Fin.sum_univ_two] at hb; linear_combination hb
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) hc
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 1) hc
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 1 0) hc
  simp only [Matrix.mul_apply,Fin.sum_univ_two,hA,hB] at h00 h01 h10
  have ab : A 0 0 * B 0 1 = B 0 0 * A 0 1 := by apply mul_left_cancel₀ h2; linear_combination h01
  have ac : A 0 0 * B 1 0 = B 0 0 * A 1 0 := by apply mul_left_cancel₀ h2; linear_combination -h10
  have bc : A 0 1 * B 1 0 = B 0 1 * A 1 0 := by linear_combination h00
  by_cases a : A 0 0 ≠ 0
  · refine ⟨B 0 0 / A 0 0,?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hA,hB,smul_eq_mul] <;> field_simp <;> first | linear_combination ab | linear_combination ac
  by_cases b : A 0 1 ≠ 0
  · refine ⟨B 0 1 / A 0 1,?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hA,hB,smul_eq_mul] <;> field_simp <;> first | linear_combination -ab | linear_combination ab | linear_combination bc
  have c : A 1 0 ≠ 0 := by
    intro h; apply hn; ext i j; fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨B 1 0 / A 1 0,?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [hA,hB,smul_eq_mul] <;> field_simp <;> first | linear_combination -ac | linear_combination ac | linear_combination -bc

private lemma matrix_scalar_central {F : Type*} [Field F] {A : GL (Fin 2) F} {k : F}
    (h : A.val = k • 1) : A ∈ center (GL (Fin 2) F) := by
  apply Subgroup.mem_center_iff.mpr; intro x; apply Units.ext
  change x.val*A.val = A.val*x.val
  rw [h,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one]

private lemma regular_traceless {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A : GL (Fin 2) (ZMod p)) (hne : A ∉ center _) (hc : ¬ p ∣ orderOf A) :
    let a := A.val.trace / 2
    let T := A.val - a • 1
    T.trace = 0 ∧ T.det ≠ 0 := by
  dsimp only
  let a := A.val.trace/2
  let T := A.val - a • 1
  have h2 := two_nonzero hp
  have ht : T.trace = 0 := by
    simp [T,Matrix.trace_sub,Matrix.trace_smul,a,smul_eq_mul]; field_simp; ring
  refine ⟨ht,?_⟩
  change T.det ≠ 0
  intro hd
  have hA : T 1 1 = -T 0 0 := by
    simp [Matrix.trace,Fin.sum_univ_two] at ht; linear_combination ht
  rw [det_fin_two,hA] at hd
  have hsq : T^2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two,hA] <;> first | ring1 | linear_combination -hd
  have hnil : T^p = 0 := by
    have hp2 := (Fact.out : p.Prime).two_le
    calc _ = T^(2+(p-2)) := by congr 1; omega
         _ = 0 := by rw [pow_add,hsq,zero_mul]
  have ce : Commute (a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) T := by
    change _*_ = _*_; simp
  have hpow : (A^p).val = a^p • 1 := by
    change A.val^p = _
    calc _ = (a • 1 + T)^p := by simp [T]
         _ = _ := by rw [add_pow_char_of_commute p ce,hnil,add_zero,smul_pow,one_pow]
  let proj := Matrix.ProjGenLinGroup.mk (n := Fin 2) (R := ZMod p)
  have hpp : (proj A)^p = 1 := by
    rw [← map_pow]; exact (Matrix.ProjGenLinGroup.mk_eq_one).mpr (matrix_scalar_central hpow)
  have hdv := (Nat.dvd_prime (Fact.out : p.Prime)).mp (orderOf_dvd_of_pow_eq_one hpp)
  have h1 := hdv.resolve_right fun hh => hc (by simpa only [hh] using orderOf_map_dvd proj A)
  exact hne (Matrix.ProjGenLinGroup.mk_eq_one.mp (orderOf_eq_one_iff.mp h1))

private lemma traceless_conjugation_coeff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A g : GL (Fin 2) (ZMod p)) (hne : A ∉ center _) (hc : ¬ p ∣ orderOf A)
    (ha : Commute A (g*A*g⁻¹)) :
    let T := A.val - (A.val.trace/2) • 1
    ∃ k : ZMod p, k^2 = 1 ∧ g.val*T*(g⁻¹).val = k • T := by
  let a := A.val.trace/2
  let T := A.val-a • 1
  obtain ⟨ht,hd⟩ := regular_traceless hp A hne hc
  let B := (g*A*g⁻¹).val
  have hB : B.trace = A.val.trace := Matrix.trace_units_conj g A.val
  have he : g.val*T*((g⁻¹).val) = B-a • 1 := by
    simp only [B,T,Units.val_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,Units.mul_inv]
  have hT : T ≠ 0 := by intro h; exact hd (by change T.det = 0; simp [h])
  have hb : (B - a • 1).trace = 0 := by simpa only [T,Matrix.trace_sub,hB] using ht
  have hco : T*(B-a • 1) = (B-a • 1)*T := by
    have h : A.val*B = B*A.val := congrArg Units.val ha.eq
    simp only [T,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub,mul_one,one_mul,h]
    abel
  obtain ⟨k,hk⟩ := traceless_commutant (two_nonzero hp) T _ ht hb hT hco
  have hkd : k^2 = 1 := by
    apply mul_right_cancel₀ hd
    calc k^2*T.det = (k • T).det := by simp
         _ = (g.val*T*(g⁻¹).val).det := congrArg Matrix.det (he.trans hk).symm
         _ = 1*T.det := by rw [det_mul,det_mul]; change (g.det : ZMod p)*T.det*(g.det⁻¹ : (ZMod p)ˣ) = _; simp [mul_right_comm,g.det_ne_zero]
  exact ⟨k,hkd,he.trans hk⟩

private lemma conjugating_square_commutes {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A g : GL (Fin 2) (ZMod p)) (hne : A ∉ center _) (hc : ¬ p ∣ orderOf A)
    (ha : Commute A (g*A*g⁻¹)) : Commute A (g^2) := by
  let a := A.val.trace/2
  let T := A.val-a • 1
  obtain ⟨k,hkd,hC⟩ := traceless_conjugation_coeff hp A g hne hc ha
  have hgT : g.val*T = k • (T*g.val) := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M*g.val) hC
    simpa only [Matrix.mul_assoc,Units.inv_mul,mul_one,Matrix.smul_mul] using hh
  have hsq : g.val^2*T = T*g.val^2 := by
    calc _ = g.val*(g.val*T) := by rw [pow_two,mul_assoc]
         _ = k • ((g.val*T)*g.val) := by conv_lhs => rw [hgT,Matrix.mul_smul,← Matrix.mul_assoc]
         _ = T*g.val^2 := by rw [hgT,Matrix.smul_mul,smul_smul,← pow_two,hkd,one_smul,pow_two,Matrix.mul_assoc]
  apply Units.ext
  change A.val*g.val^2 = g.val^2*A.val
  rw [show A.val = T+a • 1 by simp [T],Matrix.add_mul,Matrix.mul_add,hsq,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]



private def rowPair {F : Type*} (u v : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F := Matrix.of ![u,v]

private lemma cyclic_test_row {F : Type*} [Field F] (A : GL (Fin 2) F) (hn : A ∉ center _) :
    ∃ u : Fin 2 → F, (rowPair u (u ᵥ* A.val)).det ≠ 0 := by
  by_cases hb : A.val 0 1 ≠ 0
  · exact ⟨![1,0],by simpa [rowPair,Matrix.det_fin_two,vecMul,dotProduct,Fin.sum_univ_two] using hb⟩
  by_cases hc : A.val 1 0 ≠ 0
  · exact ⟨![0,1],by simpa [rowPair,Matrix.det_fin_two,vecMul,dotProduct,Fin.sum_univ_two] using hc⟩
  have hd : A.val 1 1 ≠ A.val 0 0 := by
    intro hd; apply hn; apply matrix_scalar_central (k := A.val 0 0)
    ext i j; fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨![1,1],?_⟩
  simpa [rowPair,Matrix.det_fin_two,vecMul,dotProduct,Fin.sum_univ_two,not_ne_iff.mp hb,not_ne_iff.mp hc] using sub_ne_zero.mpr hd

private lemma rowPair_mul {F : Type*} [Field F] (u v : Fin 2 → F) (B : Matrix (Fin 2) (Fin 2) F) :
    rowPair u v * B = rowPair (u ᵥ* B) (v ᵥ* B) := by
  ext i j; fin_cases i <;> rfl

private lemma scalar_from_row {F : Type*} [Field F] {A B : GL (Fin 2) F} {u : Fin 2 → F}
    (hu : (rowPair u (u ᵥ* A.val)).det ≠ 0) (hc : Commute A B)
    {k : Fˣ} (hk : u ᵥ* B.val = (k : F) • u) : B = GeneralLinearGroup.scalar (Fin 2) k := by
  let U := GeneralLinearGroup.mkOfDetNeZero (rowPair u (u ᵥ* A.val)) hu
  apply mul_left_cancel (a := U)
  apply Units.ext
  change rowPair u (u ᵥ* A.val) * B.val = rowPair u (u ᵥ* A.val) * (GeneralLinearGroup.scalar (Fin 2) k).val
  have hc' : A.val*B.val = B.val*A.val := congrArg Units.val hc.eq
  have hk' : (u ᵥ* A.val) ᵥ* B.val = (k : F) • (u ᵥ* A.val) := by
    rw [vecMul_vecMul,hc',← vecMul_vecMul,hk,smul_vecMul]
  have hs (w : Fin 2 → F) : w ᵥ* (GeneralLinearGroup.scalar (Fin 2) k).val = (k : F) • w := by
    ext i; simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,mul_comm]
  rw [rowPair_mul,rowPair_mul,hk,hk',hs,hs]

/-- The square of every prime-field scalar belongs to a passing complement. -/
theorem heis_square_scalars (hc : ¬ p ∣ Nat.card H) (hp : p ≠ 2) (hR : HasPropertyR (HeisExt p H))
    (k : (ZMod p)ˣ) : GeneralLinearGroup.scalar (Fin 2) (k^2) ∈ H := by
  obtain ⟨N,hN,hcomm,hn⟩ := heis_normal_abelian_nonscalar H hc hp hR
  obtain ⟨a,ha,han⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  change a.val ∉ center (GL (Fin 2) (ZMod p)) at han
  obtain ⟨u,hu⟩ := cyclic_test_row a.val han
  obtain ⟨g,hg⟩ := heisComplement_row_scalings H hc hp hR u k
  have hrow : u ᵥ* g.val.val = (k : ZMod p) • u := by
    ext i; have h := hg (Pi.single i 1)
    simpa [mulVec_single_one,dotProduct_single_one,vecMul] using h
  have hrow2 : u ᵥ* (g.val^2).val = ((k^2 : (ZMod p)ˣ) : ZMod p) • u := by
    rw [pow_two,Units.val_mul,← vecMul_vecMul,hrow,smul_vecMul,hrow,smul_smul,Units.val_pow_eq_pow_val,pow_two]
  have hcon : Commute a.val (g.val*a.val*g.val⁻¹) := by
    let x : N := ⟨a,ha⟩
    let y : N := ⟨g*a*g⁻¹,hN.conj_mem a ha g⟩
    exact congrArg (fun z : N => z.val.val) (mul_comm' x y)
  have hoc : ¬p ∣ orderOf a.val := by
    change ¬ p ∣ orderOf (H.subtype a)
    rw [orderOf_injective H.subtype H.subtype_injective]
    exact fun hd => hc (hd.trans (_root_.orderOf_dvd_natCard a))
  have he := scalar_from_row hu (conjugating_square_commutes hp a.val g.val han hoc hcon) hrow2
  exact he ▸ H.pow_mem g.prop 2


theorem heisComplement_ZGroup_of_five_le (hc : ¬ p ∣ Nat.card H) (h5 : 5 ≤ p)
    (hR : HasPropertyR (HeisExt p H)) : IsZGroup H := by
  by_cases h : p%4 = 1
  · exact heisComplement_ZGroup_of_one_mod_four H hc hR h
  have hp := (Fact.out : p.Prime)
  obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hu' : orderOf u = p-1 := by simpa [Nat.totient_prime hp] using hu
  let s := GeneralLinearGroup.scalar (Fin 2) (R := ZMod p)
  have hs : Function.Injective s := fun a b he => Units.ext (by
    simpa [s,GeneralLinearGroup.coe_scalar] using congrArg (fun x : GL (Fin 2) (ZMod p) => x.val 0 0) he)
  let x : H := ⟨s (u^2),heis_square_scalars H hc (by omega) hR u⟩
  have he : orderOf x = m := by
    rw [← orderOf_injective H.subtype H.subtype_injective x]
    change orderOf (s (u^2)) = m
    rw [orderOf_injective s hs,orderOf_pow_of_dvd (by decide : 2 ≠ 0) (by rw [hu']; omega),hu']; omega
  have hx : x ≠ 1 := by intro hx; rw [hx,orderOf_one] at he; omega
  have hc2 : (orderOf x).Coprime 2 := by rw [he,Nat.coprime_two_right]; exact ⟨m/2,by omega⟩
  have hxz : x ∈ center H := by
    apply Subgroup.mem_center_iff.mpr; intro y; apply Subtype.ext
    exact Subgroup.mem_center_iff.mp (GeneralLinearGroup.center_eq_range_scalar (n := Fin 2) (R := ZMod p) ▸
      (show s (u^2) ∈ s.range from ⟨_,rfl⟩)) y.val
  refine ⟨fun q hq Q => ?_⟩
  by_cases hq2 : q = 2
  · subst q
    let C := centralizer ({x} : Set H)
    have hC : C = ⊤ := centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hxz)
    let e : C ≃* H := (MulEquiv.subgroupCongr hC).trans Subgroup.topEquiv
    let T := Q.mapSurjective (f := e.symm.toMonoidHom) e.symm.surjective
    have : IsCyclic T := hasLocalConditionF_of_hasLocalPropertyR Nat.prime_two
      (local_of_R (heisComplement_quotient_R H hR)) x hx hc2 T
    let eqT : Q ≃* T := (Q : Subgroup H).equivMapOfInjective e.symm.toMonoidHom e.symm.injective
    exact isCyclic_of_surjective eqT.symm.toMonoidHom eqT.symm.surjective
  · exact heisComplement_odd_sylow_cyclic H hc hR hq hq2 Q


private lemma index_generated_power {G : Type*} [Group G] [Finite G] {g : G} (hg : zpowers g = ⊤)
    {d : ℕ} (hd : d ∣ Nat.card G) : (zpowers (g^d)).index = d := by
  rw [← zpow_natCast,Subgroup.index_zpowers_zpow hg,Int.gcd_natCast_natCast,
    orderOf_eq_card_of_zpowers_eq_top hg,Nat.gcd_eq_left hd]

private lemma heis_abelian_scalars (hc : ¬p ∣ Nat.card H) (hp : p ≠ 2) (hR : HasPropertyR (HeisExt p H))
    (hab : IsMulCommutative H) (k : (ZMod p)ˣ) : GeneralLinearGroup.scalar (Fin 2) k ∈ H := by
  obtain ⟨N,_,_,hn⟩ := heis_normal_abelian_nonscalar H hc hp hR
  obtain ⟨a,_,han⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  obtain ⟨u,hu⟩ := cyclic_test_row a.val han
  obtain ⟨g,hg⟩ := heisComplement_row_scalings H hc hp hR u k
  have hrow : u ᵥ* g.val.val = (k : ZMod p) • u := by
    ext i; have h := hg (Pi.single i 1)
    simpa [mulVec_single_one,dotProduct_single_one,vecMul] using h
  exact scalar_from_row hu (show Commute a.val g.val from congrArg Subtype.val (mul_comm' a g)) hrow ▸ g.prop

private theorem heis_inside_nonsplit (hp : 5 ≤ p) (hc : ¬p ∣ Nat.card H) (hR : HasPropertyR (HeisExt p H))
    (hH : H ≤ (nonsplitTorusHom p).range) : IsAllowedHeisComplement p H := by
  let K := GaloisField p 2
  let F := nonsplitTorusHom p
  let B := H.comap F
  let d := B.index
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Kˣ)
  have hq : Nat.card Kˣ = (p+1)*(p-1) := by
    rw [Nat.card_units,GaloisField.card p 2 (by decide)]
    cases p with | zero => decide | succ p => simp [pow_two,Nat.succ_mul,Nat.mul_succ]
  have hB : B = zpowers (g^d) := IsCyclic.subgroup_eq_iff_index_eq.mpr
    (index_generated_power hg B.index_dvd_card).symm
  have hHm : B.map F = H := by rw [Subgroup.map_comap_eq,inf_eq_right.mpr hH]
  have hG : H = zpowers (F g ^ d) := by rw [← hHm,hB,MonoidHom.map_zpowers,map_pow]
  have hab : IsMulCommutative H := by rw [hG]; infer_instance
  have hS := heis_abelian_scalars H hc (by omega) hR hab
  have hN : g^(p+1) ∈ B := by
    change F (g^(p+1)) ∈ H
    rw [← square_norm,torus_scalar]
    apply hS
  have hd : d ∣ p+1 := by
    have := IsCyclic.subgroup_le_iff_index_dvd.mp (zpowers_le.mpr hN)
    rwa [index_generated_power hg (by rw [hq]; exact dvd_mul_right _ _)] at this
  have hodd : Odd d := by
    by_contra he
    obtain ⟨m,hm⟩ := Nat.not_odd_iff_even.mp he
    have hall : Function.Surjective (fun b : (ZMod p)ˣ => b^2) := by
      intro x; obtain ⟨y,hy⟩ := heisComplement_det_surjective H hc hR x
      have hmem : y.val ∈ zpowers (F g ^ d) := hG ▸ y.prop
      obtain ⟨n,hn⟩ := hmem
      refine ⟨(((F g).det)^m)^n,?_⟩
      change y.val.det = x at hy
      change ((((F g).det)^m)^n)^2 = x
      rw [← hy,← hn,map_zpow,map_pow,hm,pow_add,mul_zpow,pow_two]
    have hi := (Finite.injective_iff_surjective (f := fun u : (ZMod p)ˣ => u^2)).mpr hall
    have h1 : -(1 : ZMod p) = 1 := congrArg Units.val (hi (by simp : (-1 : (ZMod p)ˣ)^2 = 1^2))
    exact two_nonzero (p := p) (by omega) (by linear_combination -h1)
  refine Or.inr ⟨hp,g,hg,Or.inl ⟨d,hodd,hd,1,?_⟩⟩
  have hi : (MulAut.conj (1 : GL (Fin 2) (ZMod p))).toMonoidHom = MonoidHom.id _ := by ext x : 1; simp
  rw [hi,Subgroup.map_id]; exact hG

private def planeGL (F : Type*) [Field F] :
    GL (Fin 2) F ≃* ((Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

private lemma planeGL_apply {F : Type*} [Field F] (g : GL (Fin 2) F) (x : Fin 2 → F) :
    planeGL F g x = g.val *ᵥ x := Matrix.toLin'_apply _ _

private lemma traceless_sq {F : Type*} [Field F] (T : Matrix (Fin 2) (Fin 2) F)
    (ht : T.trace = 0) : T^2 = (-T.det) • 1 := by
  have h : T 1 1 = -T 0 0 := by simp [Matrix.trace,Fin.sum_univ_two] at ht; linear_combination ht
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two,h,smul_eq_mul] <;> ring

private lemma split_matrix_power {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (A : GL (Fin 2) (ZMod p))
    (a : ZMod p) (T : Matrix (Fin 2) (Fin 2) (ZMod p)) (he : A.val = a • 1 + T)
    (ht : T.trace = 0) (hd : T.det ≠ 0) (hs : IsSquare (-T.det)) : A^(p-1) = 1 := by
  obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  obtain ⟨s,hs⟩ := hs
  have hn : s ≠ 0 := by intro h; exact hd (neg_eq_zero.mp (by simpa [h] using hs))
  have hsc : (-T.det)^m = 1 := by
    calc _ = (s^2)^m := by rw [hs,pow_two]
         _ = s^(p-1) := by rw [← pow_mul,show 2*m = p-1 by omega]
         _ = 1 := ZMod.pow_card_sub_one_eq_one hn
  have heT : T^p = T := by
    calc _ = T^(2*m+1) := congrArg (fun n : ℕ => T^n) hm
         _ = T := by rw [pow_succ,pow_mul,traceless_sq T ht,smul_pow,one_pow,hsc,one_smul,one_mul]
  have hpow : A^p = A := by
    apply Units.ext
    change A.val^p = _
    rw [he,add_pow_char_of_commute p (show Commute (a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) T by
      change _*_ = _*_; simp),heT,smul_pow,one_pow,ZMod.pow_card]
  apply mul_right_cancel (b := A)
  rw [one_mul,← pow_succ,show p-1+1 = p by have := (Fact.out : p.Prime).two_le; omega,hpow]

/-- For a nonsquare discriminant, the companion basis identifies the matrix with
multiplication by a unit of the canonical field of order p squared. -/
private lemma nonsplit_matrix_conjugate {p : ℕ} [Fact p.Prime] (A : GL (Fin 2) (ZMod p))
    (a : ZMod p) (T : Matrix (Fin 2) (Fin 2) (ZMod p)) (he : A.val = a • 1 + T)
    (ht : T.trace = 0) (hn : ¬ IsSquare (-T.det)) :
    ∃ q : GL (Fin 2) (ZMod p), ∃ u : (GaloisField p 2)ˣ, q*A*q⁻¹ = nonsplitTorusHom p u := by
  let F := ZMod p
  let t := -T.det
  let L := QuadraticAlgebra F t 0
  have : Fact (¬ IsSquare t) := ⟨hn⟩
  let alg := GaloisField.algEquivGaloisField p 2 (K := L) (by
    rw [Nat.card_congr (QuadraticAlgebra.equivProd t 0),Nat.card_prod,Nat.card_zmod,pow_two])
  let coord := QuadraticAlgebra.linearEquivTuple t 0
  let e := coord.symm.trans (alg.toLinearEquiv.trans (galoisSqBasis p).equivFun)
  let D := (planeGL F).symm e
  have hcoord (v : Fin 2 → F) : D.val *ᵥ v = (galoisSqBasis p).equivFun (alg (coord.symm v)) :=
    (planeGL_apply D v).symm.trans (congrArg (fun f : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) => f v) ((planeGL F).apply_symm_apply e))
  have htr : T 1 1 = -T 0 0 := by simp [Matrix.trace,Fin.sum_univ_two] at ht; linear_combination ht
  have hnorm : t = T 0 0 ^ 2 + T 0 1 * T 1 0 := by simp [t,det_fin_two,htr]; ring
  have h10 : T 1 0 ≠ 0 := by
    intro h; apply hn; refine ⟨T 0 0,?_⟩; simpa [h,pow_two] using hnorm
  let M := GeneralLinearGroup.mkOfDetNeZero !![(1:F),T 0 0;0,T 1 0] (by simpa [det_fin_two] using h10)
  let J : Matrix (Fin 2) (Fin 2) F := !![a,t;1,a]
  have hAM : A.val*M.val = M.val*J := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M,J,he,Matrix.mul_apply,Fin.sum_univ_two,htr,hnorm,Matrix.one_apply,smul_eq_mul] <;> ring
  let v : L := ⟨a,1⟩
  have hv : v ≠ 0 := fun h => one_ne_zero (congrArg QuadraticAlgebra.im h)
  let u := Units.mk0 (alg v) (fun hh => hv (alg.injective (hh.trans alg.map_zero.symm)))
  have hact (w : Fin 2 → F) : coord.symm (J *ᵥ w) = v * coord.symm w := by
    apply QuadraticAlgebra.ext
    · change (J *ᵥ w) 0 = a*w 0+t*1*w 1
      simp [J,mulVec,dotProduct,Fin.sum_univ_two]
    · change (J *ᵥ w) 1 = a*w 1+1*w 0+0*1*w 1
      simp [J,mulVec,dotProduct,Fin.sum_univ_two,add_comm]
  have hJD : D.val * J = (nonsplitTorusHom p u).val * D.val := by
    apply Matrix.ext_of_mulVec_single; intro i
    simp only [← mulVec_mulVec,hcoord,hact,map_mul]
    exact (torus_on_vectors p u (alg (coord.symm (Pi.single i 1)))).symm
  refine ⟨D*M⁻¹,u,(mul_inv_eq_iff_eq_mul).mpr ?_⟩
  apply mul_right_cancel (b := M)
  apply Units.ext
  change (D.val*(M⁻¹).val*A.val)*M.val = ((nonsplitTorusHom p u).val*(D.val*(M⁻¹).val))*M.val
  rw [Matrix.mul_assoc, hAM, ← Matrix.mul_assoc, Matrix.mul_assoc D.val,Units.inv_mul,mul_one]
  simpa only [Matrix.mul_assoc,Units.inv_mul,mul_one] using hJD

/-- Every passing cyclic complement in dimension two belongs to the odd-divisor
nonsplit family at p at least five. -/
theorem heis_cyclic_complement_necessary (h5 : 5 ≤ p) (hc : ¬p ∣ Nat.card H)
    (hR : HasPropertyR (HeisExt p H)) [IsCyclic H] : IsAllowedHeisComplement p H := by
  obtain ⟨v,hv⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic H)
  have hvH : zpowers v.val = H := by
    have he := congrArg (Subgroup.map H.subtype) hv
    change zpowers (H.subtype v) = H
    simpa only [MonoidHom.map_zpowers,Subgroup.map_top,H.range_subtype] using he
  obtain ⟨N,_,_,hn⟩ := heis_normal_abelian_nonscalar H hc (by omega) hR
  obtain ⟨u,_,hu⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  have hne : v.val ∉ center _ := by
    intro h
    have hle : H ≤ center (GL (Fin 2) (ZMod p)) := hvH ▸ (zpowers_le.mpr h)
    exact hu (hle u.prop)
  let a := v.val.val.trace/2
  let T := v.val.val-a • 1
  have he : v.val.val = a • 1+T := by simp [T]
  have hcop : ¬p ∣ orderOf v.val := fun h => hc (h.trans (Subgroup.orderOf_dvd_natCard H v.prop))
  obtain ⟨ht,hd⟩ := regular_traceless (by omega) v.val hne hcop
  by_cases hs : IsSquare (-T.det)
  · exfalso
    let s := GeneralLinearGroup.scalar (Fin 2) (R := ZMod p)
    have hi : Function.Injective s := fun u v h => Units.ext (by simpa [s,GeneralLinearGroup.coe_scalar] using congrArg (fun m : GL (Fin 2) (ZMod p) => m.val 0 0) h)
    have hle : s.range ≤ H := by rintro _ ⟨k,rfl⟩; exact heis_abelian_scalars H hc (by omega) hR inferInstance k
    have hcard : Nat.card s.range = p-1 := (Nat.card_congr (MonoidHom.ofInjective hi).symm.toEquiv).trans (by simp [Nat.totient_prime (Fact.out : p.Prime)])
    have hHcard : Nat.card H ≤ p-1 := by
      rw [← hvH,Nat.card_zpowers]
      exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one (split_matrix_power (by omega) v.val a T he ht hd hs))
    have hEq := Subgroup.eq_of_le_of_card_ge hle (hcard ▸ hHcard)
    exact hne (by rw [GeneralLinearGroup.center_eq_range_scalar]; exact hEq.ge v.prop)
  · obtain ⟨q,w,hw⟩ := nonsplit_matrix_conjugate v.val a T he ht hs
    let J := H.map (MulAut.conj q).toMonoidHom
    let e : H ≃* J := (MulAut.conj q).subgroupMap H
    have hJ : J ≤ (nonsplitTorusHom p).range := by
      change H.map _ ≤ _
      rw [← hvH,MonoidHom.map_zpowers]
      apply zpowers_le.mpr; exact ⟨w,hw.symm⟩
    have h := heis_inside_nonsplit J h5 (fun hd => hc ((Nat.card_congr e.toEquiv).symm ▸ hd))
      (hasPropertyR_of_mulEquiv (heisConjugate H q rfl).symm hR) hJ
    rcases h with ⟨hp,_⟩|⟨h5,g,hg,h⟩
    · omega
    refine Or.inr ⟨h5,g,hg,?_⟩
    have trans (Y : Subgroup (GL (Fin 2) (ZMod p))) : SubgroupConjugate J Y → SubgroupConjugate H Y := by
      rintro ⟨b,hb⟩; refine ⟨b*q,?_⟩
      change (H.map _).map _ = _ at hb
      rw [Subgroup.map_map] at hb
      have comp : (MulAut.conj (b*q)).toMonoidHom = (MulAut.conj b).toMonoidHom.comp (MulAut.conj q).toMonoidHom := by
        ext x : 1; change (b*q)*x*(b*q)⁻¹ = b*(q*x*q⁻¹)*b⁻¹; group
      rwa [comp]
    rcases h with ⟨d,ho,hd,h⟩|⟨hm,d,he,hd,hlt,h⟩
    · exact Or.inl ⟨d,ho,hd,trans _ h⟩
    · exact Or.inr ⟨hm,d,he,hd,hlt,trans _ h⟩


end ComplementTorus


section Monomial
variable {F : Type*} [Field F]

private def splitDiag : Fˣ × Fˣ →* GL (Fin 2) F where
  toFun u := GeneralLinearGroup.mkOfDetNeZero !![(u.1:F),0;0,(u.2:F)] (by simp [det_fin_two])
  map_one' := by apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' u v := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply,Fin.sum_univ_two]

private def splitSwap (F : Type*) [Field F] : GL (Fin 2) F :=
  ⟨!![0,1;1,0],!![0,1;1,0],by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply,Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply,Fin.sum_univ_two]⟩

private lemma swap_self : splitSwap F * splitSwap F = 1 := Units.ext (splitSwap F).mul_inv
private lemma swap_diag (v : Fˣ × Fˣ) : splitSwap F * splitDiag v = splitDiag v.swap * splitSwap F := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [splitSwap,splitDiag,mul_apply,Fin.sum_univ_two]

private lemma splitDiag_same (k : Fˣ) : splitDiag (k,k) = GeneralLinearGroup.scalar (Fin 2) k := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [splitDiag,GeneralLinearGroup.coe_scalar]

private lemma splitDiag_injective : Function.Injective (splitDiag (F := F)) := by
  intro a b h
  exact Prod.ext (Units.ext (congrArg (fun m : GL (Fin 2) F => m.val 0 0) h))
    (Units.ext (congrArg (fun m : GL (Fin 2) F => m.val 1 1) h))

private def splitLine (H : Subgroup (GL (Fin 2) F)) : Prop :=
  ∀ x ∈ H, ∃ v : Fˣ × Fˣ, x = splitDiag v ∨ x = splitDiag v * splitSwap F

private lemma splitDiag_det (v : Fˣ × Fˣ) : (splitDiag v).det = v.1*v.2 := by
  apply Units.ext; simp [splitDiag,det_fin_two]

private lemma split_form_rows (v : Fˣ × Fˣ) (z : Fˣ) :
    ![1,(z:F)] ᵥ* (splitDiag v).val = ![(v.1:F),(z:F)*(v.2:F)] ∧
    ![1,(z:F)] ᵥ* (splitDiag v*splitSwap F).val = ![(z:F)*(v.2:F),(v.1:F)] := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [splitDiag,splitSwap,vecMul,dotProduct,Matrix.mul_apply,Fin.sum_univ_two]

private def pairScalar : Fˣ →* Fˣ × Fˣ := (MonoidHom.id _).prod (MonoidHom.id _)
private def pairNormOne : Fˣ →* Fˣ × Fˣ := (MonoidHom.id _).prod (invMonoidHom : Fˣ →* Fˣ)

private lemma coset_difference (v w : Fˣ × Fˣ) :
    (splitDiag v*splitSwap F)*(splitDiag w*splitSwap F)⁻¹ = splitDiag (v*w⁻¹) := by
  rw [map_mul,map_inv]; group

private lemma coset_square (v : Fˣ × Fˣ) :
    (splitDiag v*splitSwap F)^2 = splitDiag (v*v.swap) := by
  calc (splitDiag v*splitSwap F)^2 = splitDiag v*(splitSwap F*splitDiag v)*splitSwap F := by rw [pow_two]; group
       _ = splitDiag (v*v.swap) := by rw [swap_diag,map_mul]; simp [mul_assoc,swap_self]

variable {p : ℕ} [Fact p.Prime]
private theorem split_passing_cyclic (H : Subgroup (GL (Fin 2) (ZMod p))) (h5 : 5 ≤ p)
    (hc : ¬ p ∣ Nat.card H) (hR : HasPropertyR (HeisExt p H)) (hshape : splitLine H) : IsCyclic H := by
  let F := ZMod p
  let B := H.comap (splitDiag (F := F))
  let j : B →* H := (splitDiag (F := F)).subgroupComap H
  have : IsZGroup H := heisComplement_ZGroup_of_five_le H hc h5 hR
  have : IsZGroup B := IsZGroup.of_injective ((splitDiag (F := F)).subgroupComap_injective H splitDiag_injective)
  have : IsCyclic B := inferInstance
  have hcard : Nat.card Fˣ = p-1 := by simp [F,Nat.totient_prime (Fact.out : p.Prime)]
  have hbound : Nat.card B ≤ Nat.card Fˣ := by
    rw [← IsCyclic.exponent_eq_card]
    apply Nat.le_of_dvd Nat.card_pos
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro b; apply Subtype.ext; apply Prod.ext <;> exact pow_card_eq_one'
  have hmax (l : Fˣ →* Fˣ × Fˣ) (hi : Function.Injective l) (hm : ∀ z, l z ∈ B) :
      l.range = B := Subgroup.eq_of_le_of_card_ge (by rintro _ ⟨z,rfl⟩; exact hm z) ((Nat.card_congr (MonoidHom.ofInjective hi).toEquiv) ▸ hbound)
  by_cases hsc : ∀ u : Fˣ, pairScalar u ∈ B
  · have hB := hmax pairScalar (fun _ _ he => congrArg Prod.fst he) hsc
    have hcen (v : Fˣ × Fˣ) (hv : splitDiag v ∈ H) : splitDiag v ∈ center (GL (Fin 2) F) := by
      obtain ⟨k,hk⟩ := hB.ge (show v ∈ B from hv)
      change (k,k) = v at hk
      rw [← hk,splitDiag_same,GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨k,rfl⟩
    have hcomm : IsMulCommutative H := by
      refine ⟨⟨fun x y => Subtype.ext ?_⟩⟩
      obtain ⟨v,hv|hv⟩ := hshape x.val x.prop
      · exact (Subgroup.mem_center_iff.mp (hv ▸ hcen v (hv ▸ x.prop)) y.val).symm
      obtain ⟨w,hw|hw⟩ := hshape y.val y.prop
      · exact Subgroup.mem_center_iff.mp (hw ▸ hcen w (hw ▸ y.prop)) x.val
      have hxy : x.val*y.val⁻¹ = splitDiag (v*w⁻¹) := hv ▸ hw ▸ coset_difference v w
      have hh := Subgroup.mem_center_iff.mp (hcen _ (hxy ▸ H.mul_mem x.prop (H.inv_mem y.prop))) y.val
      rw [← hxy] at hh
      have := congrArg (fun g : GL (Fin 2) F => g*y.val) hh
      simpa [mul_assoc] using this.symm
    let _ : CommGroup H := { H.toGroup with mul_comm := fun a b => mul_comm' a b }
    infer_instance
  · push Not at hsc
    obtain ⟨m,hm⟩ := hsc
    have hex (z : Fˣ) : splitDiag (m*z,m/z)*splitSwap F ∈ H := by
      obtain ⟨x,hx⟩ := heisComplement_row_scalings H hc (by omega) hR ![1,(z:F)] m
      have he : ![1,(z:F)] ᵥ* x.val.val = (m:F) • ![1,(z:F)] := by
        ext i; have hh := hx (Pi.single i 1)
        rw [mulVec_single_one,dotProduct_single_one] at hh; exact hh
      obtain ⟨v,hv|hv⟩ := hshape x.val x.prop
      · rw [hv,(split_form_rows v z).1] at he
        have h0 : (v.1:F) = m := by simpa using congrFun he 0
        have h1 : (v.2:F) = m := mul_left_cancel₀ z.ne_zero (by simpa [mul_comm] using congrFun he 1)
        have hh : v = (m,m) := Prod.ext (Units.ext h0) (Units.ext h1)
        exact False.elim (hm (show splitDiag (m,m) ∈ H from hh ▸ hv ▸ x.prop))
      · rw [hv,(split_form_rows v z).2] at he
        have h0 : (v.1:F) = (m*z:Fˣ) := by simpa using congrFun he 1
        have hvz : (z:F)*(v.2:F) = (m:F) := by simpa using congrFun he 0
        have h1 : (v.2:F) = (m/z:Fˣ) := by
          rw [Units.val_div_eq_div_val]; exact (eq_div_iff z.ne_zero).mpr ((mul_comm ..).trans hvz)
        have hh : v = (m*z,m/z) := Prod.ext (Units.ext h0) (Units.ext h1)
        exact hh ▸ hv ▸ x.prop
    have h1 : splitDiag (m,m)*splitSwap F ∈ H := by simpa using hex 1
    have hall (z : Fˣ) : pairNormOne z ∈ B := by
      have hh := H.mul_mem (hex z) (H.inv_mem h1)
      rw [coset_difference] at hh
      change splitDiag (z,z⁻¹) ∈ H
      have he : (m*z,m/z)*(m,m)⁻¹ = (z,z⁻¹) := by apply Prod.ext <;> change _ * _ = _ <;> simp [div_eq_mul_inv,mul_right_comm]
      exact he ▸ hh
    have hB := hmax pairNormOne (fun _ _ he => congrArg Prod.fst he) hall
    have hdet (v : Fˣ × Fˣ) (hv : splitDiag v ∈ H) : (splitDiag v).det = 1 := by
      obtain ⟨k,hk⟩ := hB.ge (show v ∈ B from hv)
      change (k,k⁻¹) = v at hk
      rw [← hk,splitDiag_det]; simp
    obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
    obtain ⟨x,hx⟩ := heisComplement_det_surjective H hc hR u
    have he : u^2 = 1 := by
      obtain ⟨v,h|h⟩ := hshape x.val x.prop
      · change x.val.det = u at hx
        rw [← hx,h,hdet v (h ▸ x.prop),one_pow]
      · have hsq : x.val^2 = splitDiag (v*v.swap) := h ▸ coset_square v
        change x.val.det = u at hx
        rw [← hx,← map_pow,hsq,hdet _ (hsq ▸ H.pow_mem x.prop 2)]
    have hb := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_of_pow_eq_one he)
    rw [hu,hcard] at hb; omega
end Monomial

section HeisNormalizer
private def matrixLine {F : Type*} [Field F] (H : Subgroup (GL (Fin 2) F)) (T : GL (Fin 2) F) : Prop :=
  ∀ x ∈ H, MulAut.conj x T = T ∨ MulAut.conj x T = GeneralLinearGroup.scalar (Fin 2) (-1) * T

private lemma matrixLine_conj {F : Type*} [Field F] {H : Subgroup (GL (Fin 2) F)} {T U : GL (Fin 2) F}
    (M : GL (Fin 2) F) (hm : MulAut.conj M T = U) (h : matrixLine H T) :
    matrixLine (H.map (MulAut.conj M).toMonoidHom) U := by
  rintro _ ⟨x,hx,rfl⟩
  let c := MulAut.conj M
  have hc : MulAut.conj (c x) U = c (MulAut.conj x T) := by
    rw [← hm]; change c x * c T * (c x)⁻¹ = c (x*T*x⁻¹); simp
  change MulAut.conj (c x) U = U ∨ MulAut.conj (c x) U = _
  rw [hc]; rcases h x hx with he|he
  · exact Or.inl ((congrArg c he).trans hm)
  · right
    have hs : c (GeneralLinearGroup.scalar (Fin 2) (-1)) = GeneralLinearGroup.scalar (Fin 2) (-1) := by
      apply (mul_inv_eq_iff_eq_mul).mpr
      exact (GeneralLinearGroup.scalar_commute (-1) M).symm
    rw [he,map_mul,hs,show c T = U from hm]

private def companionUnit {F : Type*} [Field F] (t : Fˣ) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![0,(t:F);1,0] (by simp [det_fin_two])

private lemma heis_companion_line {p : ℕ} [Fact p.Prime] (H : Subgroup (GL (Fin 2) (ZMod p)))
    (hp : p ≠ 2) (hc : ¬ p ∣ Nat.card H) (hR : HasPropertyR (HeisExt p H)) :
    ∃ (M : GL (Fin 2) (ZMod p)) (t : (ZMod p)ˣ),
      matrixLine (H.map (MulAut.conj M).toMonoidHom) (companionUnit t) := by
  obtain ⟨N,hn,hcomm,hns⟩ := heis_normal_abelian_nonscalar H hc hp hR
  obtain ⟨a,ha,hne⟩ := IsConcreteLE.not_le_iff_exists.mp hns
  change a.val ∉ center _ at hne
  have hop : ¬p ∣ orderOf a.val := fun h => hc (h.trans (Subgroup.orderOf_dvd_natCard H a.prop))
  let s := a.val.val.trace/2
  let T := a.val.val - s • 1
  obtain ⟨ht,hd⟩ := regular_traceless hp a.val hne hop
  let V := GeneralLinearGroup.mkOfDetNeZero T hd
  let t : (ZMod p)ˣ := Units.mk0 (-T.det) (neg_ne_zero.mpr hd)
  have hL : matrixLine H V := by
    intro x hx
    let y : H := ⟨x,hx⟩
    have he : Commute a.val (x*a.val*x⁻¹) := congrArg (fun z : N => z.val.val)
      (mul_comm' (⟨a,ha⟩ : N) (⟨y*a*y⁻¹,hn.conj_mem a ha y⟩ : N))
    obtain ⟨k,hk,h⟩ := traceless_conjugation_coeff hp a.val x hne hop he
    rcases sq_eq_one_iff.mp hk with hk|hk
    · left; apply Units.ext; change x.val*T*(x⁻¹).val = T
      simpa only [hk,one_smul] using h
    · right; apply Units.ext
      change x.val*T*(x⁻¹).val = (GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod p)ˣ)).val*T
      rw [h,hk,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,Matrix.smul_mul,one_mul]; rfl
  have hvns : V ∉ center _ := by
    intro hv
    obtain ⟨k,hk⟩ := GeneralLinearGroup.center_eq_range_scalar (n := Fin 2) (R := ZMod p) ▸ hv
    have he : T = (k : ZMod p) • 1 := by
      change V.val = _; rw [← hk,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.smul_one_eq_diagonal]
    apply hne; apply matrix_scalar_central (k := s+(k:ZMod p))
    rw [add_smul,← he]; simp [T]
  obtain ⟨u,hu⟩ := cyclic_test_row V hvns
  let w := u ᵥ* T
  let R := rowPair w u
  have hdet : R.det ≠ 0 := by
    have hh : R.det = -(rowPair u w).det := by simp [R,rowPair,det_fin_two]; ring
    exact hh ▸ neg_ne_zero.mpr hu
  let M := GeneralLinearGroup.mkOfDetNeZero R hdet
  refine ⟨M,t,matrixLine_conj M (T := V) ?_ hL⟩
  apply (mul_inv_eq_iff_eq_mul).mpr; apply Units.ext
  change R*T = !![0,(t:ZMod p);1,0]*R
  have hw : w ᵥ* T = (t : ZMod p) • u := by
    rw [show w = u ᵥ* T from rfl,vecMul_vecMul,← pow_two,traceless_sq T ht,vecMul_smul,vecMul_one]; rfl
  rw [show R*T = rowPair (w ᵥ* T) w from rowPair_mul w u T,hw]
  ext i j; fin_cases i <;> simp [R,rowPair,mul_apply,Fin.sum_univ_two,smul_eq_mul]

end HeisNormalizer

section CoordinatesNormalizers

private lemma line_mul {F : Type*} [Field F] {H : Subgroup (GL (Fin 2) F)} {T : GL (Fin 2) F}
    (h : matrixLine H T) {x : GL (Fin 2) F} (hx : x ∈ H) :
    x.val*T.val = T.val*x.val ∨ x.val*T.val = -(T.val*x.val) := by
  rcases h x hx with he|he
  · exact Or.inl (congrArg Units.val ((mul_inv_eq_iff_eq_mul).mp he))
  · right
    have hh := congrArg Units.val ((mul_inv_eq_iff_eq_mul).mp he)
    change x.val*T.val = ((GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ)).val*T.val)*x.val at hh
    have hs : (GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ)).val = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.coe_scalar]
    simpa only [hs,neg_one_mul,neg_mul,one_mul] using hh

private lemma split_companion {p : ℕ} [Fact p.Prime] {H : Subgroup (GL (Fin 2) (ZMod p))}
    {t : (ZMod p)ˣ} (hp : p ≠ 2) (hs : IsSquare t.val) (h : matrixLine H (companionUnit t)) :
    ∃ M : GL (Fin 2) (ZMod p), splitLine (H.map (MulAut.conj M).toMonoidHom) := by
  obtain ⟨s,hs⟩ := hs
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  let u := Units.mk0 s hs0
  let E := GeneralLinearGroup.mkOfDetNeZero !![s,-s;1,1] (by
    simpa [det_fin_two,two_mul] using mul_ne_zero (two_nonzero hp) hs0)
  let D := splitDiag (u,-u)
  have he : MulAut.conj E⁻¹ (companionUnit t) = D := by
    have key : companionUnit t * E = E*D := by
      apply Units.ext
      change !![0,(t:ZMod p);1,0]*!![s,-s;1,1] = !![s,-s;1,1]*!![s,0;0,-s]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hs]
    change E⁻¹*companionUnit t*(E⁻¹)⁻¹ = D
    rw [inv_inv,mul_assoc,key,← mul_assoc,inv_mul_cancel,one_mul]
  refine ⟨E⁻¹,fun x hx => ?_⟩
  rcases line_mul (matrixLine_conj E⁻¹ he h) hx with hd|hswap
  · change x.val*!![s,0;0,-s] = !![s,0;0,-s]*x.val at hd
    have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod p) => A 0 1) hd
    have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod p) => A 1 0) hd
    simp [Matrix.mul_apply,Fin.sum_univ_two] at h01 h10
    have cn := mul_ne_zero (two_nonzero hp) hs0
    have z1 : x.val 0 1 = 0 := (mul_eq_zero.mp (show (2*s)*x.val 0 1 = 0 by linear_combination -h01)).resolve_left cn
    have z2 : x.val 1 0 = 0 := (mul_eq_zero.mp (show (2*s)*x.val 1 0 = 0 by linear_combination h10)).resolve_left cn
    have hdet := x.det_ne_zero; simp only [det_fin_two,z1,zero_mul,sub_zero] at hdet
    refine ⟨(Units.mk0 _ (left_ne_zero_of_mul hdet),Units.mk0 _ (right_ne_zero_of_mul hdet)),Or.inl (Units.ext ?_)⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [splitDiag,z1,z2]
  · change x.val*!![s,0;0,-s] = -(!![s,0;0,-s]*x.val) at hswap
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod p) => A 0 0) hswap
    have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod p) => A 1 1) hswap
    simp [Matrix.mul_apply,vecMul,dotProduct,Fin.sum_univ_two] at h00 h11
    have cn := mul_ne_zero (two_nonzero hp) hs0
    have z1 : x.val 0 0 = 0 := (mul_eq_zero.mp (show (2*s)*x.val 0 0 = 0 by linear_combination h00)).resolve_left cn
    have z2 : x.val 1 1 = 0 := (mul_eq_zero.mp (show (2*s)*x.val 1 1 = 0 by first | linear_combination h11 | linear_combination -h11)).resolve_left cn
    have hdet := x.det_ne_zero; simp only [det_fin_two,z1,zero_mul,zero_sub,neg_ne_zero] at hdet
    refine ⟨(Units.mk0 _ (left_ne_zero_of_mul hdet),Units.mk0 _ (right_ne_zero_of_mul hdet)),Or.inr (Units.ext ?_)⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [splitDiag,splitSwap,Matrix.mul_apply,Fin.sum_univ_two,z1,z2]

private lemma frob_quadratic {p : ℕ} [Fact p.Prime] {t : ZMod p} [ht : Fact (¬ IsSquare t)]
    (hp : p ≠ 2) (t0 : t ≠ 0) (x y : ZMod p) :
    (⟨x,y⟩ : QuadraticAlgebra (ZMod p) t 0)^p = ⟨x,-y⟩ := by
  let L := QuadraticAlgebra (ZMod p) t 0
  let : CharP (QuadraticAlgebra (ZMod p) t 0) p := charP_of_injective_algebraMap' (ZMod p) p
  let w : L := QuadraticAlgebra.omega
  have hw : w^2 = algebraMap (ZMod p) L t := by simp [w,L,pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  have hs := (ZMod.pow_div_two_eq_neg_one_or_one p t0).resolve_left (fun he => ht.out ((ZMod.euler_criterion p t0).mpr he))
  obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  have hwp : w^p = -w := by
    calc _ = w^(2*(p/2)+1) := congrArg (fun n : ℕ => w^n) (by omega)
         _ = -w := by rw [pow_succ,pow_mul,hw,← map_pow,hs,map_neg,map_one,neg_one_mul]
  rw [QuadraticAlgebra.mk_eq_add_smul_omega x y,Algebra.smul_def,add_pow_char,mul_pow,← map_pow,← map_pow,
    ZMod.pow_card,ZMod.pow_card,show (QuadraticAlgebra.omega : L)^p = -w from hwp]
  rw [QuadraticAlgebra.mk_eq_add_smul_omega,Algebra.smul_def,map_neg]; ring

private def inTorusNormalizer (p : ℕ) [Fact p.Prime] (H : Subgroup (GL (Fin 2) (ZMod p))) : Prop :=
  ∀ h ∈ H, ∃ z : (GaloisField p 2)ˣ, h = nonsplitTorusHom p z ∨ h = nonsplitTorusHom p z*nonsplitFrobMat p

private lemma nonsplit_companion {p : ℕ} [Fact p.Prime] {H : Subgroup (GL (Fin 2) (ZMod p))}
    {t : (ZMod p)ˣ} (hp : p ≠ 2) (hn : ¬ IsSquare t.val) (h : matrixLine H (companionUnit t)) :
    ∃ D : GL (Fin 2) (ZMod p), inTorusNormalizer p (H.map (MulAut.conj D).toMonoidHom) := by
  let F := ZMod p
  let L := QuadraticAlgebra F t.val 0
  have : Fact (¬ IsSquare t.val) := ⟨hn⟩
  let alg := GaloisField.algEquivGaloisField p 2 (K := L) (by
    rw [Nat.card_congr (QuadraticAlgebra.equivProd t.val 0),Nat.card_prod,Nat.card_zmod,pow_two])
  let coord := QuadraticAlgebra.linearEquivTuple t.val 0
  let e := coord.symm.trans (alg.toLinearEquiv.trans (galoisSqBasis p).equivFun)
  let D := (planeGL F).symm e
  have hcoord (v : Fin 2 → F) : D.val *ᵥ v = (galoisSqBasis p).equivFun (alg (coord.symm v)) :=
    (planeGL_apply D v).symm.trans (congrArg (fun f : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) => f v) ((planeGL F).apply_symm_apply e))
  refine ⟨D,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  let v : L := ⟨x.val 0 0,x.val 1 0⟩
  have hv : v ≠ 0 := by
    intro h; have h0 := congrArg QuadraticAlgebra.re h; have h1 := congrArg QuadraticAlgebra.im h
    change x.val 0 0 = 0 at h0; change x.val 1 0 = 0 at h1
    exact x.det_ne_zero (by simp [det_fin_two,h0,h1])
  let u := Units.mk0 (alg v) (fun he => hv (alg.injective (he.trans alg.map_zero.symm)))
  refine ⟨u,?_⟩
  rcases line_mul h hx with hplus|hminus
  · left; apply (mul_inv_eq_iff_eq_mul).mpr; apply Units.ext
    change D.val*x.val = (nonsplitTorusHom p u).val*D.val
    change x.val*!![0,t.val;1,0] = !![0,t.val;1,0]*x.val at hplus
    have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) F => A 0 0) hplus
    have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) F => A 1 0) hplus
    simp only [Matrix.mul_apply,Fin.sum_univ_two] at h01 h11
    simp at h01 h11
    apply Matrix.ext_of_mulVec_single; intro i
    rw [← mulVec_mulVec,← mulVec_mulVec,hcoord,hcoord,torus_on_vectors]
    apply congrArg (galoisSqBasis p).equivFun
    change alg _ = alg v * alg _
    rw [← map_mul]; apply congrArg alg; apply QuadraticAlgebra.ext
    · change (x.val *ᵥ _) 0 = x.val 0 0 * _ + t.val*x.val 1 0*_
      simp [coord,QuadraticAlgebra.linearEquivTuple_symm_apply,mulVec,dotProduct,Fin.sum_univ_two,h01]
    · change (x.val *ᵥ _) 1 = x.val 0 0 * _ + x.val 1 0 * _ + 0*x.val 1 0*_
      simp [coord,QuadraticAlgebra.linearEquivTuple_symm_apply,mulVec,dotProduct,Fin.sum_univ_two,h11,add_comm]
  · right; apply (mul_inv_eq_iff_eq_mul).mpr; apply Units.ext
    change D.val*x.val = ((nonsplitTorusHom p u).val*(nonsplitFrobMat p).val)*D.val
    change x.val*!![0,t.val;1,0] = -(!![0,t.val;1,0]*x.val) at hminus
    have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) F => A 0 0) hminus
    have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) F => A 1 0) hminus
    simp [Matrix.mul_apply,vecMul,dotProduct,Fin.sum_univ_two] at h01 h11
    apply Matrix.ext_of_mulVec_single; intro i
    simp only [← mulVec_mulVec,hcoord]
    rw [frob_vectors,torus_on_vectors]
    apply congrArg (galoisSqBasis p).equivFun
    change alg _ = alg v * (alg (coord.symm (Pi.single i 1)))^p
    rw [← map_pow,← map_mul]; apply congrArg alg
    change coord.symm _ = v * ((⟨_,_⟩ : L)^p)
    rw [frob_quadratic hp t.ne_zero]; apply QuadraticAlgebra.ext
    · change (x.val *ᵥ _) 0 = x.val 0 0 * _ + t.val*x.val 1 0*(-_)
      simp [mulVec,dotProduct,Fin.sum_univ_two,h01]
    · change (x.val *ᵥ _) 1 = x.val 0 0 * (-_) + x.val 1 0 * _ + 0*x.val 1 0*(-_)
      simp [mulVec,dotProduct,Fin.sum_univ_two,h11]; ring

end CoordinatesNormalizers


section MixedComplements
variable (p : ℕ) [Fact p.Prime]
private abbrev ScalarUnits := (Units.map (algebraMap (ZMod p) (GaloisField p 2)).toMonoidHom).range
private abbrev TorusPart (H : Subgroup (GL (Fin 2) (ZMod p))) := H.comap (nonsplitTorusHom p)
private abbrev torusIn (H : Subgroup (GL (Fin 2) (ZMod p))) := (nonsplitTorusHom p).range.comap H.subtype

private lemma scalarUnits_index : (ScalarUnits p).index = p+1 := by
  let m := Units.map (algebraMap (ZMod p) (GaloisField p 2)).toMonoidHom
  have hi : Function.Injective m := fun _ _ he => Units.ext ((algebraMap (ZMod p) _).injective (congrArg Units.val he))
  have hc : Nat.card (ScalarUnits p) = p-1 := (Nat.card_congr (MonoidHom.ofInjective hi).symm.toEquiv).trans
    (by simp [Nat.totient_prime (Fact.out : p.Prime)])
  have h := (ScalarUnits p).index_mul_card
  rw [hc,Nat.card_units,GaloisField.card p 2 (by decide)] at h
  have hp := (Fact.out : p.Prime).two_le
  apply Nat.eq_of_mul_eq_mul_right (show 0 < p-1 by omega)
  rw [h]; cases p with | zero => omega | succ p => simp [pow_two,Nat.succ_mul,Nat.mul_succ]

private lemma fixed_torus_unit {z : (GaloisField p 2)ˣ} (h : z^p = z) : z ∈ ScalarUnits p := by
  have hp := (Fact.out : p.Prime).two_le
  have he : z^(p-1) = 1 := by
    apply mul_right_cancel (b := z); rw [← pow_succ,show p-1+1 = p by omega,h,one_mul]
  let m := Units.map (algebraMap (ZMod p) (GaloisField p 2)).toMonoidHom
  have hi : Function.Injective m := fun _ _ hh => Units.ext ((algebraMap (ZMod p) _).injective (congrArg Units.val hh))
  have hc : Nat.card (ScalarUnits p) = p-1 := (Nat.card_congr (MonoidHom.ofInjective hi).symm.toEquiv).trans
    (by simp [Nat.totient_prime (Fact.out : p.Prime)])
  exact (IsCyclic.subgroup_le_iff_card_dvd.mpr (show Nat.card (zpowers z) ∣ Nat.card (ScalarUnits p) by
    rw [Nat.card_zpowers,hc]; exact orderOf_dvd_of_pow_eq_one he)) (mem_zpowers z)

private lemma twisted_product (u v : (GaloisField p 2)ˣ) :
    (nonsplitTorusHom p u*nonsplitFrobMat p)*(nonsplitTorusHom p v*nonsplitFrobMat p) =
      nonsplitTorusHom p (u*v^p) := by
  let F := nonsplitTorusHom p
  let σ := nonsplitFrobMat p
  have h : σ*F v = F (v^p)*σ := (mul_inv_eq_iff_eq_mul).mp (frob_conjugates p v)
  have hs : σ*σ = 1 := (pow_two σ).symm.trans (frob_square p)
  calc (F u*σ)*(F v*σ) = F u*((σ*F v)*σ) := by group
       _ = _ := by rw [h,mul_assoc,hs,mul_one,map_mul]

private lemma mixed_index (H : Subgroup (GL (Fin 2) (ZMod p))) (hshape : inTorusNormalizer p H)
    (hn : ¬ H ≤ (nonsplitTorusHom p).range) : (torusIn p H).index = 2 := by
  obtain ⟨x,hx,hxn⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  apply (torusIn p H).index_eq_two_iff_exists_notMem_and.mpr
  refine ⟨⟨x,hx⟩,hxn,fun y => ?_⟩
  by_cases hy : y ∈ torusIn p H
  · exact Or.inr hy
  obtain ⟨u,hu⟩ := hshape y.val y.prop; obtain ⟨v,hv⟩ := hshape x hx
  have hu' := hu.resolve_left fun h => hy ⟨u,h.symm⟩
  have hv' := hv.resolve_left fun h => hxn ⟨v,h.symm⟩
  exact Or.inl ⟨_,(twisted_product p u v).symm.trans (by rw [← hu',← hv']; rfl)⟩

private lemma mixed_two_generator (H : Subgroup (GL (Fin 2) (ZMod p))) [IsZGroup H]
    (hshape : inTorusNormalizer p H) (hn : ¬ H ≤ (nonsplitTorusHom p).range) (P : Sylow 2 H) :
    ∃ y : P, zpowers y = ⊤ ∧ y.val ∉ torusIn p H := by
  obtain ⟨y,hy⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic P)
  refine ⟨y,hy,fun hm => ?_⟩
  have hle : (P : Subgroup H) ≤ torusIn p H := by
    intro x hx; obtain ⟨n,hh⟩ : (⟨x,hx⟩ : P) ∈ zpowers y := hy ▸ mem_top _
    have he : y.val^n = x := congrArg Subtype.val hh
    exact he ▸ (torusIn p H).zpow_mem hm n
  have hdiv := Subgroup.index_dvd_of_le hle
  rw [mixed_index p H hshape hn] at hdiv
  exact P.not_dvd_index hdiv

private lemma mixed_two_scalar (H : Subgroup (GL (Fin 2) (ZMod p))) [IsZGroup H]
    (hshape : inTorusNormalizer p H) (hn : ¬ H ≤ (nonsplitTorusHom p).range)
    {z : (GaloisField p 2)ˣ} (hz : z ∈ TorusPart p H) {n : ℕ} (h2 : z^(2^n) = 1) : z ∈ ScalarUnits p := by
  let F := nonsplitTorusHom p
  let c : H := ⟨F z,hz⟩
  have conjug (g : H) : MulAut.conj g c ∈ zpowers c := by
    obtain ⟨v,hv|hv⟩ := hshape _ g.prop
    · refine ⟨1,Subtype.ext ?_⟩
      change (c^(1:ℤ)).val = g.val*(F z)*g.val⁻¹
      rw [zpow_one,hv]; change F z = F v * F z * (F v)⁻¹
      rw [← map_inv,← map_mul,← map_mul,mul_right_comm,mul_inv_cancel,one_mul]
    · refine ⟨p,Subtype.ext ?_⟩
      change (c^(p:ℤ)).val = g.val*(F z)*g.val⁻¹
      rw [zpow_natCast]; change (F z)^p = g.val*(F z)*g.val⁻¹
      rw [hv]
      calc _ = F v * (F (z^p)) * (F v)⁻¹ := by rw [← map_pow,← map_inv,← map_mul,← map_mul,mul_right_comm,mul_inv_cancel,one_mul]
           _ = _ := by change nonsplitTorusHom p v*nonsplitTorusHom p (z^p)*(nonsplitTorusHom p v)⁻¹ = _; rw [← frob_conjugates]; dsimp only [F]; group
  have norm : (zpowers c).Normal := by
    constructor; rintro _ ⟨i,rfl⟩ g
    change MulAut.conj g (c^i) ∈ zpowers c
    rw [map_zpow]; exact (zpowers c).zpow_mem (conjug g) i
  let P : Sylow 2 H := default
  have ch : c^(2^n) = 1 := Subtype.ext (by change (F z)^(2^n) = 1; rw [← map_pow,h2,map_one])
  have hp : IsPGroup 2 (zpowers c) := IsPGroup.of_card_dvd_pow (n := n) (by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one ch)
  have hc : c ∈ P := hp.le_sylow_of_normal P (mem_zpowers c)
  obtain ⟨y,_,hy⟩ := mixed_two_generator p H hshape hn P
  obtain ⟨v,hyv⟩ := hshape y.val.val y.val.prop
  have hv := hyv.resolve_left fun he => hy ⟨v,he.symm⟩
  have : IsCyclic P := IsZGroup.isZGroup 2 Nat.prime_two P
  have hcomm : y.val.val * F z = F z * y.val.val := congrArg (fun a : P => a.val.val) (mul_comm' y (⟨c,hc⟩ : P))
  rw [hv] at hcomm
  have hh := (mul_inv_eq_iff_eq_mul).mp (frob_conjugates p z)
  change nonsplitFrobMat p * F z = F (z^p) * nonsplitFrobMat p at hh
  rw [mul_assoc,hh,← mul_assoc,← mul_assoc] at hcomm
  have hr := mul_right_cancel hcomm
  rw [← map_mul,← map_mul] at hr
  exact fixed_torus_unit p (mul_left_cancel ((torus_injective p hr).trans (mul_comm z v)))

private lemma mixed_even_index (H : Subgroup (GL (Fin 2) (ZMod p))) [IsZGroup H] (hp : p ≠ 2)
    (hshape : inTorusNormalizer p H) (hn : ¬ H ≤ (nonsplitTorusHom p).range) : 2 ∣ (TorusPart p H).index := by
  let B := TorusPart p H
  by_contra h
  let S : Sylow 2 B := default
  let Q := (S : Subgroup B).map B.subtype
  have hle : Q ≤ ScalarUnits p := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨n,hn'⟩ := S.isPGroup' (⟨x,hx⟩ : S)
    exact mixed_two_scalar p H hshape hn x.prop (congrArg (fun y : S => y.val.val) hn')
  have hi : ¬2 ∣ Q.index := by rw [Subgroup.index_map_subtype]; exact Nat.prime_two.not_dvd_mul S.not_dvd_index h
  apply hi
  apply dvd_trans _ (Subgroup.index_dvd_of_le hle)
  rw [scalarUnits_index]
  obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  omega


private lemma torus_frob_sq (x : GaloisField p 2) : (x^p)^p = x := by
  let := Fintype.ofFinite (GaloisField p 2)
  have h : Fintype.card (GaloisField p 2) = p^2 := Nat.card_eq_fintype_card.symm.trans (GaloisField.card p 2 (by decide))
  rw [← pow_mul,← pow_two,← h,FiniteField.pow_card]

private lemma trace_frob (x : GaloisField p 2) :
    Algebra.trace (ZMod p) _ (x^p) = Algebra.trace (ZMod p) _ x := by
  let a := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p 2)
  simpa [a,FiniteField.coe_frobeniusAlgEquivOfAlgebraic] using Algebra.trace_eq_of_algEquiv a x

private lemma equal_trace_coeffs {a b : GaloisField p 2} (h : ∀ x, Algebra.trace (ZMod p) _ (a*x) =
    Algebra.trace (ZMod p) _ (b*x)) : a = b := by
  apply sub_eq_zero.mp
  apply (traceForm_nondegenerate (ZMod p) (GaloisField p 2)).1
  intro y; simp [Algebra.traceForm_apply,h]

private lemma missing_scalar_witness (H : Subgroup (GL (Fin 2) (ZMod p))) (hp : p ≠ 2)
    (hc : ¬p ∣ Nat.card H) (hR : HasPropertyR (HeisExt p H)) (hshape : inTorusNormalizer p H)
    (k : (ZMod p)ˣ) (hk : GeneralLinearGroup.scalar (Fin 2) k ∉ H) (z : (GaloisField p 2)ˣ) :
    nonsplitTorusHom p ((Units.map (algebraMap (ZMod p) (GaloisField p 2)) k)*z^(p-1))*nonsplitFrobMat p ∈ H := by
  let K := GaloisField p 2
  let β := galoisSqBasis p
  let Tr := Algebra.trace (ZMod p) K
  let u : Fin 2 → ZMod p := fun i => Tr (z.val*β i)
  have dot (x : K) : u ⬝ᵥ β.equivFun x = Tr (z.val*x) := by
    have h := congrArg (fun y : K => Tr (z.val*y)) (β.sum_equivFun x)
    simpa only [u,dotProduct,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,mul_comm (β.equivFun x _)] using h
  obtain ⟨g,hg⟩ := heisComplement_row_scalings H hc hp hR u k
  obtain ⟨v,hv|hv⟩ := hshape g.val g.prop
  · have hval : z.val*v.val = algebraMap (ZMod p) K k.val*z.val := by
      apply equal_trace_coeffs p; intro x
      have he := hg (β.equivFun x)
      rw [hv,torus_on_vectors,dot,dot] at he
      simpa only [mul_assoc,← Algebra.smul_def,smul_mul_assoc,map_smul,smul_eq_mul] using he
    have h : v = Units.map (algebraMap (ZMod p) K) k := Units.ext (mul_right_cancel₀ z.ne_zero ((mul_comm ..).trans hval))
    exact False.elim (hk (by rw [← torus_scalar,← h,← hv]; exact g.prop))
  · have hval : z.val*v.val = algebraMap (ZMod p) K k.val*z.val^p := by
      apply equal_trace_coeffs p; intro x
      have he := hg (β.equivFun (x^p))
      rw [hv,Units.val_mul,← mulVec_mulVec,frob_vectors,torus_frob_sq,torus_on_vectors,dot,dot] at he
      have htr : Tr (z.val*x^p) = Tr (z.val^p*x) := by
        rw [← trace_frob p (z.val*x^p),mul_pow,torus_frob_sq]
      simpa only [mul_assoc,← Algebra.smul_def,smul_mul_assoc,map_smul,smul_eq_mul,htr] using he
    have h : v = Units.map (algebraMap (ZMod p) K) k*z^(p-1) := by
      apply Units.ext
      apply mul_right_cancel₀ z.ne_zero
      rw [Units.val_mul,Units.val_pow_eq_pow_val,mul_assoc,← pow_succ,show p-1+1 = p by have := (Fact.out : p.Prime).two_le; omega]
      exact (mul_comm ..).trans hval
    exact h ▸ hv ▸ g.prop

private lemma mixed_neg_scalar (H : Subgroup (GL (Fin 2) (ZMod p))) (hp : p ≠ 2)
    (hc : ¬p ∣ Nat.card H) (hR : HasPropertyR (HeisExt p H)) (hshape : inTorusNormalizer p H) :
    GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod p)ˣ) ∈ H := by
  by_contra hn
  let K := GaloisField p 2
  let F := nonsplitTorusHom p
  let μ := Units.map (algebraMap (ZMod p) K).toMonoidHom
  have he : ∃ x : K, x^p ≠ x := by
    by_contra! h
    apply frob_not_in_torus p
    refine ⟨1,?_⟩; rw [map_one]; apply gl2_eq_on_vectors p; intro x
    rw [Units.val_one,one_mulVec,frob_vectors,h]
  obtain ⟨x,hx⟩ := he
  let z := Units.mk0 (x^p-x) (sub_ne_zero.mpr hx)
  have hz : z^(p-1) = μ (-1) := by
    apply Units.ext; apply mul_right_cancel₀ z.ne_zero
    rw [Units.val_pow_eq_pow_val,← pow_succ,show p-1+1 = p by have := (Fact.out : p.Prime).two_le; omega]
    change (x^p-x)^p = algebraMap (ZMod p) K (-1)*(x^p-x)
    rw [sub_pow_char,torus_frob_sq,map_neg,map_one]; ring
  have a := missing_scalar_witness p H hp hc hR hshape (-1) hn z
  have b := missing_scalar_witness p H hp hc hR hshape (-1) hn 1
  change F (μ (-1)*z^(p-1))*nonsplitFrobMat p ∈ H at a
  change F (μ (-1)*1^(p-1))*nonsplitFrobMat p ∈ H at b
  rw [one_pow,mul_one] at b
  rw [hz,← map_mul,neg_one_mul,neg_neg,map_one,map_one,one_mul] at a
  apply hn
  rw [← torus_scalar]
  exact (H.mul_mem_cancel_right a).mp b

private lemma mixed_det_outside (H : Subgroup (GL (Fin 2) (ZMod p))) (h5 : 5 ≤ p)
    (hc : ¬p ∣ Nat.card H) (hR : HasPropertyR (HeisExt p H)) (hshape : inTorusNormalizer p H)
    (hn : ¬ H ≤ (nonsplitTorusHom p).range) (v : (GaloisField p 2)ˣ)
    (hv : nonsplitTorusHom p v*nonsplitFrobMat p ∈ H) : ¬IsSquare ((nonsplitTorusHom p v*nonsplitFrobMat p).det) := by
  have : IsZGroup H := heisComplement_ZGroup_of_five_le H hc h5 hR
  let K := GaloisField p 2
  let F := nonsplitTorusHom p
  let B := TorusPart p H
  let Q := (powMonoidHom (α := (ZMod p)ˣ) 2).range
  have he := mixed_even_index p H (by omega) hshape hn
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Kˣ)
  have hB : B = zpowers (g^B.index) := IsCyclic.subgroup_eq_iff_index_eq.mpr (index_generated_power hg B.index_dvd_card).symm
  have pure (x : Kˣ) (hx : x ∈ B) : (F x).det ∈ Q := by
    obtain ⟨a,ha⟩ := hB ▸ hx
    obtain ⟨m,hm⟩ := he
    change B.index = 2*m at hm
    refine ⟨(((F g).det)^m)^a,?_⟩
    change ((((F g).det)^m)^a)^2 = (F x).det
    rw [← ha,map_zpow,map_pow,map_zpow,map_pow,show B.index = m+m by omega,pow_add,mul_zpow,pow_two]
  rintro ⟨b,hb⟩
  have hq : (F v*nonsplitFrobMat p).det ∈ Q := ⟨b,by change b^2 = _; simpa only [pow_two] using hb.symm⟩
  have all (h : H) : h.val.det ∈ Q := by
    obtain ⟨w,hw|hw⟩ := hshape h.val h.prop
    · rw [hw]; exact pure w (show F w ∈ H from hw ▸ h.prop)
    · have hmem : F (w/v) ∈ H := by
        have he : F (w/v) = (F w*nonsplitFrobMat p)*(F v*nonsplitFrobMat p)⁻¹ := by rw [map_div,div_eq_mul_inv]; group
        rw [he,← hw]; exact H.mul_mem h.prop (H.inv_mem hv)
      have he : h.val = F (w/v)*(F v*nonsplitFrobMat p) := by rw [hw,map_div,div_eq_mul_inv]; dsimp only [F]; group
      rw [he,map_mul]; exact Q.mul_mem (pure _ hmem) hq
  have sur : Function.Surjective (fun b : (ZMod p)ˣ => b^2) := by
    intro x; obtain ⟨v,hv⟩ := heisComplement_det_surjective H hc hR x
    exact hv ▸ all v
  have hi := (Finite.injective_iff_surjective (f := fun b : (ZMod p)ˣ => b^2)).mpr sur
  have h1 : -(1 : ZMod p) = 1 := congrArg Units.val (hi (by simp : (-1 : (ZMod p)ˣ)^2 = 1^2))
  exact two_nonzero (p := p) (by omega) (by linear_combination -h1)

private lemma mixed_mod_four (H : Subgroup (GL (Fin 2) (ZMod p))) (h5 : 5 ≤ p)
    (hc : ¬p ∣ Nat.card H) (hR : HasPropertyR (HeisExt p H)) (hshape : inTorusNormalizer p H)
    (hn : ¬H ≤ (nonsplitTorusHom p).range) : p%4 = 1 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
  by_contra hnot
  have : IsZGroup H := heisComplement_ZGroup_of_five_le H hc h5 hR
  let P : Sylow 2 H := default
  obtain ⟨y,hy,hout⟩ := mixed_two_generator p H hshape hn P
  obtain ⟨v,hv⟩ := hshape y.val.val y.val.prop
  have hys := hv.resolve_left fun hh => hout ⟨v,hh.symm⟩
  let δ := (GeneralLinearGroup.det : GL (Fin 2) (ZMod p) →* (ZMod p)ˣ).comp (H.subtype.comp (P : Subgroup H).subtype)
  have hns : ¬ IsSquare (δ y) := by
    change ¬ IsSquare y.val.val.det
    rw [hys]; exact mixed_det_outside p H h5 hc hR hshape hn v (hys ▸ y.val.prop)
  obtain ⟨n,hPow⟩ := P.isPGroup' y
  have hd2 : orderOf (δ y) ∣ 2^n := orderOf_dvd_of_pow_eq_one (by rw [← map_pow,hPow,map_one])
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
  have hq : Nat.card (ZMod p)ˣ = p-1 := by simp [Nat.totient_prime hp]
  have hd := _root_.orderOf_dvd_natCard (δ y); rw [ha,hq] at hd
  have hsmall : a < 2 := by
    by_contra! hh
    have := (pow_dvd_pow 2 hh).trans hd; omega
  have hysq : (δ y)^2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [ha]; interval_cases a <;> decide)
  have hneg : δ y = -1 := by
    have hsq : ((δ y : (ZMod p)ˣ) : ZMod p)^2 = 1 := (Units.val_pow_eq_pow_val ..).symm.trans (congrArg Units.val hysq)
    rcases sq_eq_one_iff.mp hsq with hh|hh
    · have he : δ y = 1 := Units.ext hh; exact False.elim (hns (he ▸ IsSquare.one))
    · exact Units.ext hh
  have hvdet : Units.map (Algebra.norm (ZMod p) (S := GaloisField p 2)) v = 1 := by
    change y.val.val.det = -1 at hneg
    rw [hys,map_mul,frob_det,torus_det] at hneg
    exact mul_right_cancel (hneg.trans (one_mul _).symm)
  have hy2 : y^2 = 1 := Subtype.ext (Subtype.ext (by
    change y.val.val^2 = 1; rw [hys,twisted_square,hvdet,map_one]))
  have hPc : Nat.card P ∣ 2 := by
    have he : orderOf y = Nat.card P := orderOf_eq_card_of_zpowers_eq_top hy
    exact he ▸ orderOf_dvd_of_pow_eq_one hy2
  let C := torusIn p H
  let k := (-1 : (ZMod p)ˣ)
  let s := GeneralLinearGroup.scalar (Fin 2) (R := ZMod p)
  let z : H := ⟨s k,mixed_neg_scalar p H (by omega) hc hR hshape⟩
  let b : C := ⟨z,⟨_,torus_scalar p k⟩⟩
  have hb : orderOf b = 2 := by
    apply orderOf_eq_prime
    · apply Subtype.ext; apply Subtype.ext; change (s k)^2 = 1; rw [← map_pow]; simp [k]
    · intro he; have hh := congrArg (fun x : C => x.val.val.val 0 0) he
      have h1 : -(1 : ZMod p) = 1 := by simpa [b,z,s,k,GeneralLinearGroup.coe_scalar] using hh
      exact two_nonzero (p := p) (by omega) (by linear_combination -h1)
  have h4 : 4 ∣ Nat.card H := by
    have hz := _root_.orderOf_dvd_natCard b
    rw [hb] at hz
    rw [← C.card_mul_index,show C.index = 2 from mixed_index p H hshape hn]
    exact mul_dvd_mul hz (dvd_refl 2)
  have hodd := P.not_dvd_index
  rw [← (P : Subgroup H).card_mul_index] at h4
  rcases (Nat.dvd_prime Nat.prime_two).mp hPc with h|h <;> rw [h] at h4 <;> omega

private lemma neg_one_unit_square (hp : p%4 = 1) : IsSquare (-1 : (ZMod p)ˣ) := by
  obtain ⟨b,hb⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hne : b ≠ 0 := by intro he; simp [he] at hb
  exact ⟨Units.mk0 b hne,Units.ext hb⟩

private lemma mixed_all_scalars (H : Subgroup (GL (Fin 2) (ZMod p))) (h5 : 5 ≤ p)
    (hc : ¬p ∣ Nat.card H) (hR : HasPropertyR (HeisExt p H)) (hshape : inTorusNormalizer p H)
    (hn : ¬H ≤ (nonsplitTorusHom p).range) (k : (ZMod p)ˣ) : GeneralLinearGroup.scalar (Fin 2) k ∈ H := by
  by_contra hk
  let μ := Units.map (algebraMap (ZMod p) (GaloisField p 2)).toMonoidHom
  have h : nonsplitTorusHom p (μ k)*nonsplitFrobMat p ∈ H := by
    simpa only [μ,one_pow,mul_one] using! missing_scalar_witness p H (by omega) hc hR hshape k hk 1
  apply mixed_det_outside p H h5 hc hR hshape hn _ h
  rw [map_mul,show nonsplitTorusHom p (μ k) = GeneralLinearGroup.scalar (Fin 2) k from torus_scalar p k,
    frob_det]
  simpa using (IsSquare.sq k).mul (neg_one_unit_square p (mixed_mod_four p H h5 hc hR hshape hn))

private lemma mixed_scalar_index_lt (H : Subgroup (GL (Fin 2) (ZMod p))) (h5 : 5 ≤ p)
    (hc : ¬p ∣ Nat.card H) (hR : HasPropertyR (HeisExt p H)) (hshape : inTorusNormalizer p H)
    (hn : ¬H ≤ (nonsplitTorusHom p).range) (hnc : ¬IsCyclic H) :
    (TorusPart p H).index ∣ p+1 ∧ (TorusPart p H).index < p+1 := by
  let B := TorusPart p H
  let C := torusIn p H
  have hle : ScalarUnits p ≤ B := by
    rintro _ ⟨k,rfl⟩; change nonsplitTorusHom p _ ∈ H
    exact (torus_scalar p k).symm ▸ mixed_all_scalars p H h5 hc hR hshape hn k
  have hd : B.index ∣ p+1 := scalarUnits_index p ▸ IsCyclic.subgroup_le_iff_index_dvd.mp hle
  refine ⟨hd,lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) ?_⟩
  intro he
  have hSC : B = ScalarUnits p := IsCyclic.subgroup_eq_iff_index_eq.mpr (he.trans (scalarUnits_index p).symm)
  have hz : C ≤ center H := by
    intro x hx; obtain ⟨z,hz⟩ := hx
    have hzB : z ∈ B := show nonsplitTorusHom p z ∈ H from hz ▸ x.prop
    obtain ⟨k,hk⟩ := hSC ▸ hzB
    have hxs : x.val = GeneralLinearGroup.scalar (Fin 2) k := hz.symm.trans (hk ▸ torus_scalar p k)
    apply Subgroup.mem_center_iff.mpr; intro y; apply Subtype.ext
    change y.val*x.val = x.val*y.val; rw [hxs]; exact (GeneralLinearGroup.scalar_commute k y.val).symm
  have hi : C.index = 2 := mixed_index p H hshape hn
  have : C.Normal := Subgroup.normal_of_index_eq_two hi
  have : IsCyclic (H ⧸ C) := isCyclic_of_prime_card (p := 2) hi
  let π := QuotientGroup.mk' C
  have hker : π.ker ≤ center H := by rw [QuotientGroup.ker_mk']; exact hz
  let _ := commGroupOfCyclicCenterQuotient π hker
  have : IsZGroup H := heisComplement_ZGroup_of_five_le H hc h5 hR
  exact hnc inferInstance


private lemma mixed_generated (H : Subgroup (GL (Fin 2) (ZMod p))) (hshape : inTorusNormalizer p H)
    {g v : (GaloisField p 2)ˣ} {d : ℕ} (hB : TorusPart p H = zpowers (g^d))
    (hv : nonsplitTorusHom p v*nonsplitFrobMat p ∈ H) :
    H = closure {nonsplitTorusHom p g^d,nonsplitTorusHom p v*nonsplitFrobMat p} := by
  let F := nonsplitTorusHom p
  let y := F v*nonsplitFrobMat p
  let J := closure {F g^d,y}
  have h1 : F g^d ∈ J := subset_closure (Set.mem_insert ..)
  have h2 : y ∈ J := subset_closure (Set.mem_insert_of_mem _ rfl)
  have pure (b : (GaloisField p 2)ˣ) (hb : F b ∈ H) : F b ∈ J := by
    obtain ⟨n,hn⟩ := hB ▸ (show b ∈ TorusPart p H from hb)
    rw [← hn,map_zpow,map_pow]; exact J.zpow_mem h1 n
  apply le_antisymm
  · intro x hx; obtain ⟨b,he|he⟩ := hshape x hx
    · rw [he]; exact pure b (he ▸ hx)
    · have hy : x*y⁻¹ = F (b/v) := by rw [he,map_div,div_eq_mul_inv]; dsimp only [F,y]; group
      have hm := pure _ (hy ▸ H.mul_mem hx (H.inv_mem hv))
      exact (J.mul_mem_cancel_right (J.inv_mem h2)).mp (hy ▸ hm)
  · rw [Subgroup.closure_le]
    rintro x (he|he)
    · rw [he,← map_pow]; exact show g^d ∈ TorusPart p H from hB ▸ mem_zpowers _
    · exact he ▸ hv

private lemma exponent_shift {d : ℕ} (hp : p ≠ 2) (hd : d ∣ p+1) (hd2 : 2 ∣ d) {e : ℤ} (he : Odd e) :
    ∃ s m : ℤ, s+e-s*(p:ℤ) = 1+(d:ℤ)*m := by
  have hp' := (Fact.out : p.Prime).two_le
  obtain ⟨v,hv⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  have hg : Nat.gcd d (p-1) = 2 := by
    apply Nat.dvd_antisymm
    · have h := Nat.dvd_sub ((Nat.gcd_dvd_left d (p-1)).trans hd) (Nat.gcd_dvd_right d (p-1))
      simpa only [show p+1-(p-1) = 2 by omega] using h
    · exact Nat.dvd_gcd hd2 (by omega)
  have bez := Nat.gcd_eq_gcd_ab d (p-1)
  rw [hg,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at bez
  obtain ⟨j,hj⟩ := he
  exact ⟨j*Nat.gcdB d (p-1),j*Nat.gcdA d (p-1),by push_cast at bez; linear_combination j*bez + hj⟩

private lemma closure_shift {G : Type*} [Group G] (a b : G) (n : ℤ) :
    closure {a,a^n*b} = closure {a,b} := by
  let H := closure {a,b}
  let J := closure {a,a^n*b}
  have ha : a ∈ H := subset_closure (Set.mem_insert ..)
  have hb : b ∈ H := subset_closure (Set.mem_insert_of_mem _ rfl)
  have ha' : a ∈ J := subset_closure (Set.mem_insert ..)
  have hb' : a^n*b ∈ J := subset_closure (Set.mem_insert_of_mem _ rfl)
  apply le_antisymm <;> rw [Subgroup.closure_le]
  · intro x hx; rcases Set.mem_insert_iff.mp hx with h|h
    · exact h.symm ▸ ha
    · exact (show x = a^n*b from h).symm ▸ H.mul_mem (H.zpow_mem ha n) hb
  · intro x hx; rcases Set.mem_insert_iff.mp hx with h|h
    · exact h.symm ▸ ha'
    · exact (show x = b from h).symm ▸ (J.mul_mem_cancel_left (J.zpow_mem ha' n)).mp hb'

private lemma conjugate_shift (g : (GaloisField p 2)ˣ) (s e : ℤ) :
    MulAut.conj (nonsplitTorusHom p (g^s)) (nonsplitTorusHom p (g^e)*nonsplitFrobMat p) =
      nonsplitTorusHom p (g^(s+e-s*(p:ℤ)))*nonsplitFrobMat p := by
  let F := nonsplitTorusHom p
  let σ := nonsplitFrobMat p
  have key : σ*F ((g^s)⁻¹) = F (((g^s)⁻¹)^p)*σ := (mul_inv_eq_iff_eq_mul).mp (frob_conjugates p _)
  change F (g^s)*(F (g^e)*σ)*(F (g^s))⁻¹ = _
  calc _ = (F (g^s)*F (g^e))*(σ*F ((g^s)⁻¹)) := by rw [map_inv]; group
       _ = F (g^(s+e-s*(p:ℤ)))*σ := by
         rw [key,← mul_assoc,← map_mul,← map_mul]
         congr 2
         rw [← zpow_neg,← zpow_natCast _ p,← zpow_mul,← zpow_add,← zpow_add]; congr 1; ring

private lemma mixed_allowed (H : Subgroup (GL (Fin 2) (ZMod p))) (h5 : 5 ≤ p)
    (hc : ¬p ∣ Nat.card H) (hR : HasPropertyR (HeisExt p H)) (hshape : inTorusNormalizer p H)
    (hn : ¬H ≤ (nonsplitTorusHom p).range) (hnc : ¬IsCyclic H) : IsAllowedHeisComplement p H := by
  let F := nonsplitTorusHom p
  let σ := nonsplitFrobMat p
  let B := TorusPart p H
  let d := B.index
  have : IsZGroup H := heisComplement_ZGroup_of_five_le H hc h5 hR
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (GaloisField p 2)ˣ)
  have hB : B = zpowers (g^d) := IsCyclic.subgroup_eq_iff_index_eq.mpr (index_generated_power hg B.index_dvd_card).symm
  obtain ⟨x,hx,ho⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  obtain ⟨v,hv⟩ := hshape x hx
  have hxv := hv.resolve_left fun h => ho ⟨_,h.symm⟩
  obtain ⟨e,he⟩ : v ∈ zpowers g := hg ▸ mem_top _
  have hvH : F (g^e)*σ ∈ H := by change g^e = v at he; rw [he]; exact hxv ▸ hx
  have h4 := mixed_mod_four p H h5 hc hR hshape hn
  have hodd : Odd e := by
    by_contra heven
    obtain ⟨m,hm⟩ := Int.not_odd_iff_even.mp heven
    apply mixed_det_outside p H h5 hc hR hshape hn (g^e) hvH
    rw [map_mul,map_zpow,map_zpow,hm,zpow_add,← pow_two,frob_det]
    exact (IsSquare.sq _).mul (neg_one_unit_square p h4)
  obtain ⟨hd,hlt⟩ := mixed_scalar_index_lt p H h5 hc hR hshape hn hnc
  have h2 := mixed_even_index p H (by omega) hshape hn
  obtain ⟨s,m,hsm⟩ := exponent_shift p (by omega) hd h2 hodd
  refine Or.inr ⟨h5,g,hg,Or.inr ⟨h4,d,even_iff_two_dvd.mpr h2,hd,hlt, F (g^s),?_⟩⟩
  rw [mixed_generated p H hshape hB hvH,MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton]
  have ha : MulAut.conj (F (g^s)) (F g^d) = F g^d := by
    change F (g^s)*F g^d*(F (g^s))⁻¹ = F g^d
    rw [← map_pow,← map_inv,← map_mul,← map_mul,mul_right_comm,mul_inv_cancel,one_mul]
  have hb : MulAut.conj (F (g^s)) (F (g^e)*σ) = (F g^d)^m*(F g*σ) := by
    rw [conjugate_shift,hsm,add_comm,zpow_add,zpow_one,zpow_mul,zpow_natCast,map_mul,map_zpow,map_pow,mul_assoc]
  change closure {MulAut.conj (F (g^s)) (F g^d),MulAut.conj (F (g^s)) (F (g^e)*σ)} = _
  rw [ha,hb,closure_shift]

end MixedComplements

private lemma heisClass_of_change {p : ℕ} [Fact p.Prime] {H J : Subgroup (GL (Fin 2) (ZMod p))}
    (h5 : 5 ≤ p) (a : GL (Fin 2) (ZMod p)) (ha : H.map (MulAut.conj a).toMonoidHom = J)
    (h : IsAllowedHeisComplement p J) : IsAllowedHeisComplement p H := by
  have tr (Y : Subgroup (GL (Fin 2) (ZMod p))) : SubgroupConjugate J Y → SubgroupConjugate H Y := by
    rintro ⟨b,hb⟩
    refine ⟨b*a,?_⟩
    have he : (MulAut.conj (b*a)).toMonoidHom = (MulAut.conj b).toMonoidHom.comp (MulAut.conj a).toMonoidHom := by
      ext x : 1; change (b*a)*x*(b*a)⁻¹ = b*(a*x*a⁻¹)*b⁻¹; group
    rw [he,← Subgroup.map_map,ha,hb]
  rcases h with ⟨ht,_⟩|⟨_,g,hg,h⟩
  · omega
  refine Or.inr ⟨h5,g,hg,?_⟩
  rcases h with ⟨d,ho,hd,h⟩|⟨hm,d,he,hd,hs,h⟩
  · exact Or.inl ⟨d,ho,hd,tr _ h⟩
  · exact Or.inr ⟨hm,d,he,hd,hs,tr _ h⟩

/-- Theorem 3.6, including all conjugacy classes at three, the cyclic nonsplit
family, and the mixed torus normalizers at primes congruent to one modulo four. -/
theorem thm_3_6_heisenberg_proved (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)))
    (_hSolv : Group.IsSolvable H) (hCop : ¬ p ∣ Nat.card H) :
    HasPropertyR (Heis3 p ⋊[(gl2ActionHeis3 p).comp H.subtype] H) ↔ IsAllowedHeisComplement p H := by
  by_cases hp3 : p = 3
  · subst p; exact heis_three_iff H hCop
  have h5 : 5 ≤ p := by
    have h := (Fact.out : p.Prime).two_le
    have hn := (Fact.out : p.Prime).odd_of_ne_two hodd
    obtain ⟨m,hm⟩ := hn; omega
  refine ⟨fun hR => ?_,allowed_heis_five_and_up p H hCop h5⟩
  by_cases hcy : IsCyclic H
  · exact heis_cyclic_complement_necessary H h5 hCop hR
  obtain ⟨M,t,hline⟩ := heis_companion_line H hodd hCop hR
  let J := H.map (MulAut.conj M).toMonoidHom
  let e : H ≃* J := (MulAut.conj M).subgroupMap H
  have hcJ : ¬p ∣ Nat.card J := (show Nat.card H = Nat.card J from Nat.card_congr e.toEquiv) ▸ hCop
  have hRJ : HasPropertyR (HeisExt p J) := hasPropertyR_of_mulEquiv (heisConjugate H M rfl).symm hR
  have hnJ : ¬IsCyclic J := fun _ => hcy (isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective)
  apply heisClass_of_change h5 M (rfl : H.map (MulAut.conj M).toMonoidHom = J)
  by_cases ht : IsSquare t.val
  · obtain ⟨D,hs⟩ := split_companion hodd ht hline
    let U := J.map (MulAut.conj D).toMonoidHom
    let eqU : J ≃* U := (MulAut.conj D).subgroupMap J
    have hcU : ¬p ∣ Nat.card U := (show Nat.card J = Nat.card U from Nat.card_congr eqU.toEquiv) ▸ hcJ
    have hRU := hasPropertyR_of_mulEquiv (heisConjugate J D rfl).symm hRJ
    have : IsCyclic U := split_passing_cyclic U h5 hcU hRU hs
    exact False.elim (hnJ (isCyclic_of_surjective eqU.symm.toMonoidHom eqU.symm.surjective))
  · obtain ⟨D,hs⟩ := nonsplit_companion hodd ht hline
    let U := J.map (MulAut.conj D).toMonoidHom
    let eqU : J ≃* U := (MulAut.conj D).subgroupMap J
    have hcU : ¬p ∣ Nat.card U := (show Nat.card J = Nat.card U from Nat.card_congr eqU.toEquiv) ▸ hcJ
    have hRU := hasPropertyR_of_mulEquiv (heisConjugate J D rfl).symm hRJ
    apply heisClass_of_change h5 D (rfl : J.map (MulAut.conj D).toMonoidHom = U)
    by_cases pure : U ≤ (nonsplitTorusHom p).range
    · exact heis_inside_nonsplit U h5 hcU hRU pure
    · exact mixed_allowed p U h5 hcU hRU hs pure (fun _ => hnJ (isCyclic_of_surjective eqU.symm.toMonoidHom eqU.symm.surjective))

end Rukolaine.Proofs
