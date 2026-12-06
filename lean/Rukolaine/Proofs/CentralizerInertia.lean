/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module
public import Rukolaine.Proofs.Theorem11
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.DoubleCosetRank
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Subgroup Finset
namespace Rukolaine.Proofs

private abbrev orderSet (G : Type*) [Group G] (p : ℕ) (x : G) : Set ℕ :=
  {n | ∃ (C : Subgroup G) (g : G), IsPGroup p C ∧ IsCyclic C ∧ g*x*g⁻¹ ∈ C ∧ Nat.card C = n}

private lemma orderSet_bounded {G : Type*} [Group G] [Finite G] (p : ℕ) (x : G) :
    BddAbove (orderSet G p x) := by
  refine ⟨Nat.card G,?_⟩
  rintro _ ⟨C,_,_,_,_,rfl⟩
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

theorem exists_max_cyclic {G : Type*} [Group G] [Finite G] {p : ℕ} (x : G) (hx : IsPElement p x) :
    ∃ C : Subgroup G, IsPGroup p C ∧ IsCyclic C ∧ x ∈ C ∧ Nat.card C = maxCyclicOrder G p x := by
  obtain ⟨k,hk⟩ := hx
  have hZ : IsPGroup p (zpowers x) := IsPGroup.of_card ((Nat.card_zpowers _).trans hk)
  have hne : (orderSet G p x).Nonempty := ⟨_,zpowers x,1,hZ,inferInstance,by simp, rfl⟩
  obtain ⟨C,g,hC,hcy,hxC,hcard⟩ := Nat.sSup_mem hne (orderSet_bounded p x)
  let e := MulAut.conj g⁻¹
  let D := C.map e.toMonoidHom
  let E : C ≃* D := C.equivMapOfInjective _ e.injective
  refine ⟨D,hC.map _,E.isCyclic.mp hcy,?_,(Nat.card_congr E.toEquiv).symm.trans hcard⟩
  exact ⟨g*x*g⁻¹,hxC,by simp [e,mul_assoc]⟩

theorem maxCyclicOrder_le_exponent {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (x : G) (hx : IsPElement p x) : maxCyclicOrder G p x ≤ Monoid.exponent P := by
  obtain ⟨C,hC,hcy,_,hc⟩ := exists_max_cyclic x hx
  obtain ⟨Q,hQ⟩ := hC.exists_le_sylow
  let e := (Q.equiv P).toMonoidHom.comp (Subgroup.inclusion hQ)
  rw [← hc,← IsCyclic.exponent_eq_card]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite) (Monoid.exponent_dvd_of_monoidHom e
    ((Q.equiv P).injective.comp (Subgroup.inclusion_injective hQ)))

theorem pPart_card_bound {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {D H : Subgroup G} (hD : IsPGroup p D) (h : D ≤ H) : Nat.card D ≤ pPart p (Nat.card H) := by
  obtain ⟨k,hk⟩ := hD.exists_card_eq
  rw [hk]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (((Fact.out : p.Prime).pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (hk ▸ card_dvd_of_le h))

theorem centralizer_normal_abelian_bound {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (R : Subgroup G) [R.Normal] (hR : IsPGroup p R) (hab : IsMulCommutative R)
    (x : G) (hx : x ∈ R) :
    Nat.card R * maxCyclicOrder G p x ≤ Monoid.exponent R * pPart p (Nat.card (centralizer ({x} : Set G))) := by
  have he : IsPElement p x := by
    obtain ⟨k,h⟩ := hR.exists_orderOf_eq_pow ⟨x,hx⟩
    exact ⟨k,(orderOf_injective R.subtype Subtype.val_injective ⟨x,hx⟩).trans h⟩
  obtain ⟨C,hC,hcy,hxC,hcard⟩ := exists_max_cyclic x he
  let D := R ⊔ C
  have hDc : D ≤ centralizer ({x} : Set G) := by
    apply sup_le
    · exact fun y hy => mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (hab.is_comm.comm (⟨y,hy⟩ : R) ⟨x,hx⟩))
    · exact fun y hy => mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (hcy.isMulCommutative.is_comm.comm (⟨y,hy⟩ : C) ⟨x,hxC⟩))
  have hbound := pPart_card_bound (hR.to_sup_of_normal_left hC) hDc
  have hRC : IsCyclic (R ⊓ C : Subgroup G) := Subgroup.isCyclic_of_le (inf_le_right (a := R) (b := C))
  have hinter : Nat.card (R ⊓ C : Subgroup G) ≤ Monoid.exponent R := by
    rw [← IsCyclic.exponent_eq_card]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite)
      (Monoid.exponent_dvd_of_monoidHom (Subgroup.inclusion (inf_le_left : R ⊓ C ≤ R))
        (Subgroup.inclusion_injective _))
  have hrel := R.relIndex_mul_card C
  have hrel' := R.relIndex_mul_card D
  rw [inf_eq_left.mpr (show R ≤ D from le_sup_left)] at hrel'
  change R.relIndex (R ⊔ C) * _ = _ at hrel'
  rw [Subgroup.relIndex_sup_left] at hrel'
  rw [← hcard,← hrel]
  calc
    _ = Nat.card (R ⊓ C : Subgroup G) * Nat.card D := by rw [← hrel']; ac_rfl
    _ ≤ _ := Nat.mul_le_mul hinter hbound


private def highClass (G : Type*) [Group G] [Finite G] (p : ℕ) (c : ConjClasses G) : Prop :=
  ∀ x ∈ c.carrier, IsPElement p x ∧ (maxCyclicOrder G p x)^2 < pPart p (Nat.card (centralizer ({x} : Set G)))

private theorem maxCyclicOrder_conj {G : Type*} [Group G] [Finite G] (p : ℕ) {x y : G} (h : IsConj x y) :
    maxCyclicOrder G p x = maxCyclicOrder G p y := by
  have mono (x y : G) (h : IsConj x y) : orderSet G p x ⊆ orderSet G p y := by
    obtain ⟨t,ht⟩ := isConj_iff.mp h
    rintro n ⟨C,g,hC,hcy,hmem,hcard⟩
    exact ⟨C,g*t⁻¹,hC,hcy,by rwa [← ht,show g*t⁻¹*(t*x*t⁻¹)*(g*t⁻¹)⁻¹ = g*x*g⁻¹ by group],hcard⟩
  exact congrArg sSup (Set.Subset.antisymm (mono x y h) (mono y x h.symm))

private theorem centralizer_card_conj {G : Type*} [Group G] {x y : G} (h : IsConj x y) :
    Nat.card (centralizer ({x} : Set G)) = Nat.card (centralizer ({y} : Set G)) := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  let t := MulAut.conj g
  let A := centralizer ({x} : Set G)
  let B := centralizer ({g*x*g⁻¹} : Set G)
  have e : A.map t.toMonoidHom = B := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact mem_centralizer_singleton_iff.mpr ((show Commute a x from mem_centralizer_singleton_iff.mp ha).map t.toMonoidHom).eq
    · intro hz
      refine ⟨t.symm z,?_,t.apply_symm_apply z⟩
      apply mem_centralizer_singleton_iff.mpr
      apply t.injective
      rw [map_mul,map_mul,t.apply_symm_apply]
      exact mem_centralizer_singleton_iff.mp hz
  exact Nat.card_congr ((A.equivMapOfInjective _ t.injective).trans (MulEquiv.subgroupCongr e)).toEquiv

private theorem highClass_mk {G : Type*} [Group G] [Finite G] {p : ℕ} {x : G} (hp : IsPElement p x)
    (hc : (maxCyclicOrder G p x)^2 < pPart p (Nat.card (centralizer ({x} : Set G)))) :
    highClass G p (ConjClasses.mk x) := by
  intro y hy
  have h := ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hy)
  rw [maxCyclicOrder_conj p h,centralizer_card_conj h]
  refine ⟨?_,hc⟩
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  have ho : orderOf x = orderOf y := by rw [← hg]; exact (MulAut.conj g).orderOf_eq y
  simpa [IsPElement,ho] using hp

private theorem fuse_high {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hcard : Nat.card {c // highClass G p c} ≤ 2) (h₁ : highClass G p (ConjClasses.mk (1:G)))
    {x y : G} (hx : x ≠ 1) (hy : y ≠ 1)
    (hx' : highClass G p (ConjClasses.mk x)) (hy' : highClass G p (ConjClasses.mk y)) :
    IsConj x y := by
  classical
  by_contra hn
  let E := {c // highClass G p c}
  let := Fintype.ofFinite E
  let a : E := ⟨_,h₁⟩
  let b : E := ⟨_,hx'⟩
  let c : E := ⟨_,hy'⟩
  have hbx : a ≠ b := by
    intro he
    have hh := ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val he : ConjClasses.mk (1:G) = ConjClasses.mk x)
    obtain ⟨g,hg⟩ := isConj_iff.mp hh; exact hx (by simpa using hg.symm)
  have hcy : a ≠ c := by
    intro he
    have hh := ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val he : ConjClasses.mk (1:G) = ConjClasses.mk y)
    obtain ⟨g,hg⟩ := isConj_iff.mp hh; exact hy (by simpa using hg.symm)
  have hbc : b ≠ c := fun he => hn (ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val he))
  have hle := Finset.card_le_univ ({a,b,c} : Finset E)
  have he : Fintype.card E ≤ 2 := by simpa [E,Nat.card_eq_fintype_card] using hcard
  simp [hbx,hcy,hbc] at hle
  omega

private theorem centralizer_corollaries {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (_hnc : ¬ IsCyclic P) (hc : Nat.card {c // highClass G p c} ≤ 2) :
    ((Monoid.exponent P)^2 < Nat.card P →
      (∀ z : P, z ∈ center P → z^p = 1) ∧
      ∀ z₁ z₂ : P, z₁ ∈ center P → z₂ ∈ center P → z₁ ≠ 1 → z₂ ≠ 1 →
        ∃ g : G, g*z₁.val*g⁻¹ = z₂.val) ∧
    (∀ (R : Subgroup G), R.Normal → IsPGroup p R → IsMulCommutative R →
      let e₀ := Monoid.exponent R
      (∀ x : G, x ∈ R → Nat.card R * maxCyclicOrder G p x ≤
        e₀ * pPart p (Nat.card (centralizer ({x} : Set G)))) ∧
      (e₀ * Monoid.exponent P < Nat.card R →
        (∀ x : R, x^p = 1) ∧ ∀ x y : G, x ∈ R → y ∈ R → x ≠ 1 → y ≠ 1 →
          ∃ g : G, g*x*g⁻¹ = y) ∧
      ((∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ K < R) → Nat.card R ≤ e₀ * Monoid.exponent P)) := by
  classical
  have pelt (A : Subgroup G) (hA : IsPGroup p A) (z : A) : IsPElement p (z:G) := by
    obtain ⟨k,hk⟩ := hA.exists_orderOf_eq_pow z
    exact ⟨k,(orderOf_injective A.subtype A.subtype_injective z).trans hk⟩
  have exponent_of_fusion (R : Subgroup G) (hR : IsPGroup p R)
      (hconj : ∀ x y : R, x ≠ 1 → y ≠ 1 → IsConj (x:G) (y:G)) :
      ∀ x : R, x^p = 1 := by
    intro x
    by_cases h : x = 1
    · simp [h]
    have ht : Nontrivial R := ⟨⟨x,1,h⟩⟩
    have hd := hR.card_eq_or_dvd.resolve_left (Nat.ne_of_gt (Finite.one_lt_card (α := R)))
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' p hd
    obtain ⟨g,hg⟩ := isConj_iff.mp (hconj u x (fun h => (Fact.out : p.Prime).ne_one (by simpa [h] using hu.symm)) h)
    apply Subtype.ext
    change (x:G)^p = 1
    rw [← hg,conj_pow,← Subgroup.coe_pow,← hu,pow_orderOf_eq_one]
    simp
  constructor
  · intro hlarge
    have high (z : P) (hz : z ∈ center P) : highClass G p (ConjClasses.mk (z:G)) := by
      have hd : (P : Subgroup G) ≤ centralizer ({(z:G)} : Set G) :=
        fun y hy => mem_centralizer_singleton_iff.mpr (congrArg Subtype.val (mem_center_iff.mp hz (⟨y,hy⟩ : P)))
      exact highClass_mk (pelt _ P.isPGroup' z) ((Nat.pow_le_pow_left (maxCyclicOrder_le_exponent P _ (pelt _ P.isPGroup' z)) 2).trans_lt
        (hlarge.trans_le (pPart_card_bound P.isPGroup' hd)))
    have uf (z₁ z₂ : P) (h₁ : z₁ ∈ center P) (h₂ : z₂ ∈ center P) (hx : z₁ ≠ 1) (hy : z₂ ≠ 1) :
        IsConj (z₁:G) (z₂:G) :=
      fuse_high hc (high 1 (Subgroup.one_mem _)) (fun h => hx (Subtype.ext h)) (fun h => hy (Subtype.ext h)) (high _ h₁) (high _ h₂)
    refine ⟨?_,fun x y h₁ h₂ hx hy => isConj_iff.mp (uf x y h₁ h₂ hx hy)⟩
    intro z hz
    by_cases h : z = 1
    · simp [h]
    let V := center P
    have hu : Nontrivial V := ⟨⟨⟨z,hz⟩,1,fun he => h (congrArg Subtype.val he)⟩⟩
    have hdiv := (P.isPGroup'.to_subgroup V).card_eq_or_dvd.resolve_left (Nat.ne_of_gt (Finite.one_lt_card (α := V)))
    obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' p hdiv
    obtain ⟨g,hg⟩ := isConj_iff.mp (uf v.val z v.prop hz (fun he =>
      (Fact.out : p.Prime).ne_one (by simpa [show v = 1 from Subtype.ext he] using hv.symm)) h)
    apply Subtype.ext
    change (z:G)^p = 1
    rw [← hg,conj_pow,← Subgroup.coe_pow,← Subgroup.coe_pow,show v^p = 1 from (by simpa only [hv] using pow_orderOf_eq_one v)]
    simp
  · intro R hRn hR hab
    dsimp only
    have hbound := centralizer_normal_abelian_bound R hR hab
    refine ⟨hbound,?_⟩
    have fuse (hl : Monoid.exponent R * Monoid.exponent P < Nat.card R) :
        ∀ x y : R, x ≠ 1 → y ≠ 1 → IsConj (x:G) (y:G) := by
      have high (z : R) : highClass G p (ConjClasses.mk (z:G)) := by
        let m := maxCyclicOrder G p (z:G)
        have hpos : 0 < m := by obtain ⟨C,_,_,_,h⟩ := exists_max_cyclic _ (pelt R hR z); change 0 < maxCyclicOrder G p (z:G); rw [← h]; exact Nat.card_pos
        have hle : m ≤ Monoid.exponent P := maxCyclicOrder_le_exponent P _ (pelt R hR z)
        have hepos := (Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := R)))
        have hh := hbound _ z.prop
        have hl' := (Nat.mul_le_mul_left (Monoid.exponent R) hle).trans_lt hl
        have := (Nat.mul_lt_mul_of_pos_right hl' hpos).trans_le hh
        apply highClass_mk (pelt R hR z)
        change m^2 < _
        rw [mul_assoc] at this
        exact Nat.lt_of_mul_lt_mul_left (by simpa [pow_two] using this)
      intro x y hx hy
      exact fuse_high hc (high 1) (fun h => hx (Subtype.ext h)) (fun h => hy (Subtype.ext h)) (high x) (high y)
    constructor
    · intro hl
      have h := fuse hl
      exact ⟨exponent_of_fusion R hR h,fun x y hx hy hx' hy' =>
        isConj_iff.mp (h ⟨x,hx⟩ ⟨y,hy⟩ (fun he => hx' (congrArg Subtype.val he)) (fun he => hy' (congrArg Subtype.val he)))⟩
    · rintro ⟨K,hK,hKne,hKR⟩
      by_contra! hl
      obtain ⟨z,hz⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hKne
      let x : G := z.val
      have hx : x ∈ K := z.prop
      have hx' : x ≠ 1 := fun h => hz (Subtype.ext h)
      obtain ⟨y,hy,hy'⟩ := IsConcreteLE.exists_of_lt hKR
      obtain ⟨g,hg⟩ := isConj_iff.mp (fuse hl ⟨x,hKR.le hx⟩ ⟨y,hy⟩
        (fun h => hx' (congrArg Subtype.val h)) (fun h => hy' (by rw [show y = 1 from congrArg Subtype.val h]; exact K.one_mem)))
      change g*x*g⁻¹ = y at hg
      exact hy' (hg ▸ hK.conj_mem x hx g)


section Specialization
open Matrix
private abbrev AlgInt := integralClosure ℤ ℂ

/-- Removing a multiple of p with algebraic-integer entries followed by
reduction cannot increase rank relative to the complex remainder. -/
private theorem rank_remove_integral_multiple {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    (M : Matrix ι ι ℤ) (B : Matrix ι ι ℂ) (hB : ∀ i j, IsIntegral ℤ (B i j)) :
    (M.map (Int.castRingHom (ZMod p))).rank ≤
      ((M.map (Int.castRingHom ℂ)) - (p:ℂ) • B).rank := by
  classical
  let r := integralClosure ℤ ℂ
  let I : Ideal AlgInt := Ideal.span {(p : AlgInt)}
  have hn : I ≠ ⊤ := by
    intro h
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_top.mp h
    have h₁ : (1:ℂ) = (p:ℂ) * ((((u⁻¹ : AlgIntˣ) : AlgInt) : ℂ)) := by
      have he := congrArg (fun z : AlgInt => (z:ℂ)) u.mul_inv
      simpa [hu] using he.symm
    have hdiv := int_dvd_of_mul_isIntegral (Fact.out : p.Prime)
      (n := 1) (((u⁻¹ : AlgIntˣ) : AlgInt).prop) (by simpa using h₁)
    exact (Fact.out : p.Prime).not_dvd_one (by exact_mod_cast hdiv)
  obtain ⟨J,hJ,hIJ⟩ := Ideal.exists_le_maximal I hn
  let K := AlgInt ⧸ J
  let : Field K := Ideal.Quotient.field J
  let π := Ideal.Quotient.mk J
  have hπ : π (p:AlgInt) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ (Ideal.subset_span (by simp)))
  have hp0 : (p:K) = 0 := by simpa [π] using hπ
  let : CharP K p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp0
  let inc : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  let L : Matrix ι ι AlgInt := fun i j => (M i j : AlgInt) - (p:AlgInt)*⟨B i j, hB i j⟩
  have hred : L.map π = (M.map (Int.castRingHom (ZMod p))).map inc := by
    ext i j
    change π (_ - _ * _) = _
    simp [inc,hπ]
  have hcomplex : L.map (integralClosure ℤ ℂ).val.toRingHom = M.map (Int.castRingHom ℂ) - (p:ℂ) • B := by
    ext; rfl
  have h₁ := rank_specialization_le (R := ZMod p) (K := ZMod p) (L := K) (RingHom.id _) inc inc.injective
    (M.map (Int.castRingHom (ZMod p)))
  have h₂ := rank_specialization_le (K := K) (L := ℂ) π (integralClosure ℤ ℂ).val Subtype.val_injective L
  change (L.map π).rank ≤ (L.map (integralClosure ℤ ℂ).val.toRingHom).rank at h₂
  rw [hred,hcomplex] at h₂
  exact h₁.trans h₂

private def classSum {G : Type*} [Group G] [Finite G] (C : Subgroup G) (μ : LinearChar C) (x : G) : ℂ :=
  letI := Fintype.ofFinite C
  ∑ y : C, if IsConj x (y:G) then μ.toFunC y else 0

private theorem classSum_integral {G : Type*} [Group G] [Finite G] (C : Subgroup G) (μ : LinearChar C) (x : G) :
    IsIntegral ℤ (classSum C μ x) := by
  unfold classSum
  apply IsIntegral.sum
  intro y _
  split_ifs
  · exact charRing_isIntegral (linearChar_mem_charRing μ) _
  · exact isIntegral_zero

private theorem induced_at_class {G : Type*} [Group G] [Finite G] (C : Subgroup G)
    (μ : LinearChar C) (x : G) :
    indChar C μ.toFunC x = (Nat.card (centralizer ({x} : Set G)) : ℂ) / Nat.card C * classSum C μ x := by
  classical
  let := Fintype.ofFinite G
  let h (g : G) := g⁻¹*x*g
  let Z := centralizer ({x} : Set G)
  let f (y : G) := if hy : y ∈ C then μ.toFunC ⟨y,hy⟩ else 0
  have size (y : G) (hm : IsConj x y) : Nat.card {t // h t = y} = Nat.card Z := by
    obtain ⟨k,hk⟩ := isConj_iff.mp hm
    let e : {t // h t = y} ≃ Z := {
      toFun := fun t => ⟨t.val*k,mem_centralizer_singleton_iff.mpr (by
        have ht : t.val⁻¹*x*t.val = k*x*k⁻¹ := t.prop.trans hk.symm
        calc (t.val*k)*x = t.val*(k*x*k⁻¹)*k := by group
             _ = _ := by rw [← ht]; group)⟩
      invFun := fun z => ⟨z.val*k⁻¹,by
        change (z.val*k⁻¹)⁻¹*x*(z.val*k⁻¹) = y
        rw [← hk]
        have hc := mem_centralizer_singleton_iff.mp z.prop
        calc _ = k*(z.val⁻¹*(x*z.val))*k⁻¹ := by group
             _ = _ := by rw [← hc]; group⟩
      left_inv := fun t => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp) }
    exact Nat.card_congr e
  have s₁ (y : G) : (∑ _ : {t // h t = y}, f y) =
      if IsConj x y then (Nat.card Z : ℂ) * f y else 0 := by
    simp only [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
    split_ifs with hy
    · rw [size y hy]
    · have : IsEmpty {t // h t = y} := ⟨fun t => hy (isConj_iff.mpr ⟨t.val⁻¹,by simpa [h] using t.prop⟩)⟩
      simp
  have hs : (∑ t : G, f (h t)) = (Nat.card Z : ℂ) * classSum C μ x := by
    rw [← Fintype.sum_fiberwise' h f]
    simp_rw [s₁]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ C)]
    have hzero (y : {y : G // y ∉ C}) : f y.val = 0 := by simp [f,y.prop]
    simp only [hzero,mul_zero,ite_self,sum_const_zero,add_zero,classSum,Finset.mul_sum]
    conv_rhs => rw [show Fintype.ofFinite C = (inferInstance : Fintype C) from Subsingleton.elim _ _]
    apply sum_congr rfl
    intro y _
    by_cases hy : IsConj x (y:G) <;> simp [f, *]
  unfold indChar
  change (Nat.card C : ℂ)⁻¹ * ∑ t : G, f (h t) = _
  rw [hs]; ring

private theorem classPair_formula {G : Type*} [Group G] [Finite G] [Fintype (ConjClasses G)] {f g : G → ℂ}
    (hf : f ∈ charRing G) (hg : g ∈ charRing G) :
    charInner f g = ∑ c : ConjClasses G, ((Nat.card (centralizer ({c.out} : Set G)) : ℂ)⁻¹ *
      f c.out * g c.out⁻¹) := by
  classical
  let := Fintype.ofFinite G
  unfold charInner
  rw [← Fintype.sum_fiberwise ConjClasses.mk]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro c _
  let D := {x : G // ConjClasses.mk x = c}
  have same (t : D) : f t.val * g t.val⁻¹ = f c.out * g c.out⁻¹ := by
    obtain ⟨a,ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (t.prop.trans (Quotient.out_eq c).symm))
    rw [← ha,charRing_conj hf, show (a*t.val*a⁻¹)⁻¹ = a*t.val⁻¹*a⁻¹ by group,charRing_conj hg]
  simp_rw [same]
  have size : Nat.card D * Nat.card (centralizer ({c.out} : Set G)) = Nat.card G := by
    have e : D ≃ MulAction.orbit (ConjAct G) c.out := Equiv.subtypeEquivRight fun x => by
      rw [ConjAct.orbit_eq_carrier_conjClasses,ConjClasses.mem_carrier_iff_mk_eq]
      rw [show ConjClasses.mk c.out = c from Quotient.out_eq _]
    have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) c.out)
    rw [Nat.card_prod,← Nat.card_congr e] at h
    have hs : Nat.card (MulAction.stabilizer (ConjAct G) c.out) = Nat.card (centralizer ({c.out} : Set G)) := by
      let e := (MulAction.stabilizer (ConjAct G) c.out).equivMapOfInjective ConjAct.toConjAct.symm.toMonoidHom ConjAct.toConjAct.symm.injective
      have hmap : (MulAction.stabilizer (ConjAct G) c.out).map ConjAct.toConjAct.symm.toMonoidHom = centralizer ({c.out} : Set G) := by
        rw [Subgroup.centralizer_eq_comap_stabilizer]
        exact (Subgroup.comap_equiv_eq_map_symm (ConjAct.toConjAct : G ≃* ConjAct G) (MulAction.stabilizer (ConjAct G) c.out)).symm
      exact Nat.card_congr (e.trans (MulEquiv.subgroupCongr hmap)).toEquiv
    rw [hs] at h
    exact h
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,← size]
  have hc : (Nat.card D : ℂ) ≠ 0 := by
    have : Nonempty D := ⟨⟨c.out,Quotient.out_eq c⟩⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  change (↑(Nat.card D * Nat.card (centralizer ({c.out} : Set G))) : ℂ)⁻¹ * (↑(Nat.card D) * (f c.out * g c.out⁻¹)) = _
  push_cast; field_simp

end Specialization


open Matrix
section HighClasses
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

private theorem classSum_witness {C : Subgroup G} {μ : LinearChar C} {x : G} (h : classSum C μ x ≠ 0) :
    ∃ y : C, IsConj x (y:G) := by
  by_contra! hn
  apply h
  unfold classSum
  exact Finset.sum_eq_zero fun y _ => ite_eq_right (hn y)

private theorem high_term_integral {x : G}
    (hhigh : (maxCyclicOrder G p x)^2 < pPart p (Nat.card (centralizer ({x}:Set G))))
    {C D : Subgroup G} (hC : IsPGroup p C) (hD : IsPGroup p D) (hcC : IsCyclic C) (hcD : IsCyclic D)
    (μ : LinearChar C) (ν : LinearChar D) :
    IsIntegral ℤ (((Nat.card (centralizer ({x}:Set G)) : ℂ)⁻¹ * indChar C μ.toFunC x *
      indChar D ν.toFunC x⁻¹) / (p:ℂ)) := by
  classical
  let Z := centralizer ({x} : Set G)
  have hZ : centralizer ({x⁻¹}:Set G) = Z := by
    ext y; change _ ↔ y ∈ centralizer ({x}:Set G)
    simp only [mem_centralizer_singleton_iff]
    exact ⟨fun h => by simpa using (show Commute y x⁻¹ from h).inv_right.eq,
      fun h => (show Commute y x from h).inv_right.eq⟩
  rw [induced_at_class C μ,induced_at_class D ν,hZ]
  by_cases h₁ : classSum C μ x = 0
  · simpa only [h₁,mul_zero,zero_mul,zero_div] using (isIntegral_zero : IsIntegral ℤ (0:ℂ))
  by_cases h₂ : classSum D ν x⁻¹ = 0
  · simpa only [h₂,mul_zero,zero_mul,zero_div] using (isIntegral_zero : IsIntegral ℤ (0:ℂ))
  obtain ⟨a,ha⟩ := classSum_witness h₁
  obtain ⟨b,hb⟩ := classSum_witness h₂
  obtain ⟨s,hs⟩ := isConj_iff.mp ha
  obtain ⟨t,ht⟩ := isConj_iff.mp hb
  let m := maxCyclicOrder G p x
  have hC' : Nat.card C ≤ m := le_csSup (orderSet_bounded p x) ⟨C,s,hC,hcC,hs ▸ a.prop,rfl⟩
  have hD' : Nat.card D ≤ m := by
    apply le_csSup (orderSet_bounded p x)
    refine ⟨D,t,hD,hcD,?_,rfl⟩
    have hh := D.inv_mem (ht ▸ b.prop : t*x⁻¹*t⁻¹ ∈ D)
    simpa [mul_assoc] using hh
  obtain ⟨i,hi⟩ := hC.exists_card_eq
  obtain ⟨j,hj⟩ := hD.exists_card_eq
  have hpow : p^(i+j) < p^(Nat.card Z).factorization p := by
    rw [pow_add,←hi,←hj]
    exact (Nat.mul_le_mul hC' hD').trans_lt (by simpa [m,Z,pPart,pow_two] using hhigh)
  have hdiv : p * Nat.card C * Nat.card D ∣ Nat.card Z := by
    have hless := (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp hpow
    have h := ((Fact.out : p.Prime).pow_dvd_iff_le_factorization (n := Nat.card Z) Nat.card_pos.ne').mpr (show i+j+1 ≤ _ by omega)
    simpa [pow_add,hi,hj,mul_comm,mul_left_comm,mul_assoc] using h
  obtain ⟨k,hk⟩ := hdiv
  have hZ₀ : (Nat.card Z : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hC₀ : (Nat.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hD₀ : (Nat.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hp₀ : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  convert ((isIntegral_natCast (R := ℤ) k).mul (classSum_integral C μ x)).mul (classSum_integral D ν x⁻¹) using 1
  change (Nat.card Z : ℂ)⁻¹ * (_ / _ * _) * (_ / _ * _) / _ = _
  field_simp
  have hkc : (Nat.card Z : ℂ) = p * (Nat.card C : ℂ) * (Nat.card D : ℂ) * k := by exact_mod_cast hk
  rw [hkc]; ring

private def withoutSylow (P : Sylow p G) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Monoid.exponent P)) :
    DoubleCosetIdx P → G → ℂ
  | .sylow => 0
  | .cyclic c u => indexedChar P hζ (.cyclic c u)

private def zeroSylowGram (P : Sylow p G) : Matrix (DoubleCosetIdx P) (DoubleCosetIdx P) ℤ :=
  fun i j => if i = .sylow ∨ j = .sylow then 0 else doubleCosetMatrix P i j

private theorem rank_border {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (i : n) :
    A.rank ≤ (Matrix.of (fun j k => if j = i ∨ k = i then 0 else A j k)).rank + 2 := by
  let B : Matrix n n K := fun j k => if j = i ∨ k = i then 0 else A j k
  let r : Matrix n n K := Matrix.vecMulVec (Pi.single i 1) (fun j => A i j)
  let c : Matrix n n K := Matrix.vecMulVec (fun j => if j = i then 0 else A j i) (Pi.single i 1)
  have h : A = B + r + c := by
    ext j k
    change A j k = B j k + r j k + c j k
    by_cases hj : j=i <;> by_cases hk : k=i <;>
      simp [B,r,c,Matrix.vecMulVec,Matrix.of_apply,Pi.single_apply,hj,hk]
  have hadd (M N : Matrix n n K) : (M+N).rank ≤ M.rank + N.rank := by
    rw [Matrix.rank,Matrix.rank,Matrix.rank,Matrix.mulVecLin_add]
    refine (Submodule.finrank_mono (show LinearMap.range (M.mulVecLin + N.mulVecLin) ≤
      LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin from ?_)).trans
      (Submodule.finrank_add_le_finrank_add_finrank ..)
    rintro _ ⟨x,rfl⟩; exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩
  have hr : r.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hc : c.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have ha := hadd B r
  have hb := hadd (B+r) c
  change A.rank ≤ B.rank+2
  rw [h]; omega

private theorem high_class_bound {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hnc : ¬ IsCyclic P) (hloc : HasLocalPropertyR G p) :
    Nat.card {c // highClass G p c} ≤ 2 := by
  classical
  let := Fintype.ofFinite (ConjClasses G)
  let ζ := Complex.exp (2*Real.pi*Complex.I / Monoid.exponent P)
  have hζ : IsPrimitiveRoot ζ (Monoid.exponent P) := Complex.isPrimitiveRoot_exp _ Monoid.exponent_ne_zero_of_finite
  let χ := withoutSylow P hζ
  let Cl := ConjClasses G
  let Good := {c : Cl // (∀ x ∈ c.carrier, IsPElement p x) ∧ ¬ highClass G p c}
  let Bad := {c : Cl // highClass G p c}
  let PC := {c : Cl // ∀ x ∈ c.carrier, IsPElement p x}
  let term (c : Cl) (i j : DoubleCosetIdx P) : ℂ :=
    (Nat.card (centralizer ({c.out}:Set G)) : ℂ)⁻¹ * χ i c.out * χ j c.out⁻¹
  let B : Matrix (DoubleCosetIdx P) (DoubleCosetIdx P) ℂ := fun i j => ∑ c : Bad, term c i j / (p:ℂ)
  let A := zeroSylowGram P
  have hχ (i : DoubleCosetIdx P) : χ i ∈ charRing G := by
    cases i with
    | sylow => exact zero_mem _
    | cyclic c u => exact indexedChar_mem P hζ _
  have hm (i j : DoubleCosetIdx P) : (A i j:ℂ) = charInner (χ i) (χ j) := by
    cases i <;> cases j <;> simp [A,zeroSylowGram,χ,withoutSylow,charInner, indexedChar,
      ← doubleCosetMatrix_eq_charInner P hζ]
  have hh (c : Bad) (i j : DoubleCosetIdx P) : IsIntegral ℤ (term c i j / (p:ℂ)) := by
    have hc := (c.prop c.val.out (ConjClasses.mem_carrier_iff_mk_eq.mpr (Quotient.out_eq _))).2
    cases i with
    | sylow => simpa [term,χ,withoutSylow] using (isIntegral_zero : IsIntegral ℤ (0:ℂ))
    | cyclic c₁ u₁ =>
      cases j with
      | sylow => simpa [term,χ,withoutSylow] using (isIntegral_zero : IsIntegral ℤ (0:ℂ))
      | cyclic c₂ u₂ =>
        exact high_term_integral hc
          (P.isPGroup'.of_injective (inclusion c₁.out.prop.1) (inclusion_injective _))
          (P.isPGroup'.of_injective (inclusion c₂.out.prop.1) (inclusion_injective _))
          c₁.out.prop.2.1 c₂.out.prop.2.1 _ _
  let U : Matrix (DoubleCosetIdx P) Good ℂ := fun i c => (Nat.card (centralizer ({c.val.out}:Set G)) : ℂ)⁻¹ * χ i c.val.out
  let V : Matrix Good (DoubleCosetIdx P) ℂ := fun c j => χ j c.val.out⁻¹
  have hpt (c : Cl) : IsPElement p c.out → ∀ x ∈ c.carrier, IsPElement p x := by
    intro hc x hx
    obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp ((ConjClasses.mem_carrier_iff_mk_eq.mp hx).trans (Quotient.out_eq c).symm))
    have he : orderOf c.out = orderOf x := hg ▸ (MulAut.conj g).orderOf_eq x
    simpa only [IsPElement,he] using hc
  have eqM : A.map (Int.castRingHom ℂ) - (p:ℂ) • B = U*V := by
    ext i j
    change (A i j:ℂ) - (p:ℂ) * (∑ c : Bad, term c i j / p) = _
    rw [hm,classPair_formula (hχ i) (hχ j)]
    change (∑ c : Cl, term c i j) - _ = ∑ c : Good, term c i j
    have hp₀ : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    simp_rw [Finset.mul_sum, show ∀ z : ℂ, (p:ℂ)*(z/p)=z from fun z => by field_simp]
    rw [← Fintype.sum_subtype_add_sum_subtype (highClass G p)]
    rw [add_sub_cancel_left]
    let nPC := {c : Cl // ¬ highClass G p c}
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun c : nPC => ∀ x ∈ c.val.carrier, IsPElement p x)
      (fun c : nPC => term c i j)
    rw [← hsplit]
    have hzero (c : {c : nPC // ¬ ∀ x ∈ c.val.carrier, IsPElement p x}) : term c.val.val i j = 0 := by
      have hn := mt (hpt _) c.prop
      cases i with
      | sylow => simp [term,χ,withoutSylow]
      | cyclic c' u => simp [term,χ,withoutSylow,indexedChar_zero_off P hζ _ hn]
    simp only [hzero,sum_const_zero,add_zero]
    exact Fintype.sum_equiv
      (show {c : nPC // ∀ x ∈ c.val.carrier, IsPElement p x} ≃ Good from
        ⟨fun c => ⟨c.val.val,c.prop,c.val.prop⟩,fun c => ⟨⟨c.val,c.prop.2⟩,c.prop.1⟩,fun _ => rfl,fun _ => rfl⟩)
      _ _ (fun _ => rfl)
  have hmrank := rank_remove_integral_multiple (p := p) A B (fun i j => IsIntegral.sum _ (fun c _ => hh c i j))
  rw [eqM] at hmrank
  have hgood := (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width
  have hborder := rank_border ((doubleCosetMatrix P).map (Int.castRingHom (ZMod p))) DoubleCosetIdx.sylow
  have hb : (Matrix.of fun j k => if j = DoubleCosetIdx.sylow ∨ k = DoubleCosetIdx.sylow then 0 else ((doubleCosetMatrix P) j k : ZMod p)) = A.map (Int.castRingHom (ZMod p)) := by
    ext i j; by_cases h : i = .sylow ∨ j = .sylow <;> simp [A,zeroSylowGram,h]
  change ((doubleCosetMatrix P).map (Int.castRingHom (ZMod p))).rank ≤ _ at hborder
  have hborder' : ((doubleCosetMatrix P).map (Int.castRingHom (ZMod p))).rank ≤ (A.map (Int.castRingHom (ZMod p))).rank + 2 := hborder.trans_eq (congrArg (fun M : Matrix (DoubleCosetIdx P) (DoubleCosetIdx P) (ZMod p) => M.rank + 2) hb)
  have hF := hasLocalConditionF_of_hasLocalPropertyR (Fact.out : p.Prime) hloc
  have hr := (local_iff_rank P hnc hF).mp hloc
  change ((doubleCosetMatrix P).map (Int.castRingHom (ZMod p))).rank = Nat.card PC at hr
  have hcount : Nat.card PC = Nat.card Bad + Nat.card Good := by
    let e : PC ≃ Bad ⊕ Good := {
      toFun := fun c => if h : highClass G p c.val then .inl ⟨c.val,h⟩ else .inr ⟨c.val,c.prop,h⟩
      invFun := fun s => match s with
        | .inl c => ⟨c.val,fun x hx => (c.prop x hx).1⟩
        | .inr c => ⟨c.val,c.prop.1⟩
      left_inv := fun c => by by_cases h : highClass G p c.val <;> simp [h]
      right_inv := fun s => by cases s with
                               | inl c => simp [c.prop]
                               | inr c => simp [c.prop.2] }
    rw [Nat.card_congr e,Nat.card_sum]
  change Nat.card Bad ≤ 2
  rw [← Nat.card_eq_fintype_card] at hgood
  omega
end HighClasses

theorem lem_2_3_centralizer_proved {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (P : Sylow p G) (hnc : ¬ IsCyclic P) (hloc : HasLocalPropertyR G p) :
    (Nat.card {c : ConjClasses G // ∀ x ∈ c.carrier, IsPElement p x ∧
      (maxCyclicOrder G p x)^2 < pPart p (Nat.card (centralizer ({x} : Set G)))} ≤ 2) ∧
    ((Monoid.exponent P)^2 < Nat.card P →
      (∀ z : P, z ∈ center P → z^p = 1) ∧
      ∀ z₁ z₂ : P, z₁ ∈ center P → z₂ ∈ center P → z₁ ≠ 1 → z₂ ≠ 1 →
        ∃ g : G, g*z₁.val*g⁻¹ = z₂.val) ∧
    (∀ (R : Subgroup G), R.Normal → IsPGroup p R → IsMulCommutative R →
      let e₀ := Monoid.exponent R
      (∀ x : G, x ∈ R → Nat.card R * maxCyclicOrder G p x ≤
        e₀ * pPart p (Nat.card (centralizer ({x} : Set G)))) ∧
      (e₀ * Monoid.exponent P < Nat.card R →
        (∀ x : R, x^p = 1) ∧ ∀ x y : G, x ∈ R → y ∈ R → x ≠ 1 → y ≠ 1 →
          ∃ g : G, g*x*g⁻¹ = y) ∧
      ((∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ K < R) → Nat.card R ≤ e₀ * Monoid.exponent P)) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := high_class_bound P hnc hloc
  exact ⟨h,centralizer_corollaries P hnc h⟩


section Inertia

private theorem irred_mem_ring {A : Type*} [Group A] {θ : A → ℂ} (hθ : IsIrredChar A θ) :
    θ ∈ charRing A := by
  obtain ⟨n,ρ,_,h⟩ := hθ; exact AddSubgroup.subset_closure ⟨n,ρ,h⟩

private theorem irred_comp_equiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    {θ : B → ℂ} (hθ : IsIrredChar B θ) : IsIrredChar A (θ ∘ e) := by
  obtain ⟨n,ρ,hi,rfl⟩ := hθ
  let σ : Representation ℂ A (Fin n → ℂ) := ρ.comp e.toMonoidHom
  let j : Subrepresentation ρ ≃o Subrepresentation σ := {
    toFun U := ⟨U.toSubmodule, fun a => U.apply_mem_toSubmodule (e a)⟩
    invFun U := ⟨U.toSubmodule, fun b => by obtain ⟨a,rfl⟩ := e.surjective b; exact U.apply_mem_toSubmodule a⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl }
  exact ⟨n,σ,j.isSimpleOrder_iff.mp hi,rfl⟩

private theorem linear_irred {A : Type*} [Group A] (μ : LinearChar A) : IsIrredChar A μ.toFunC := by
  let ρ : Representation ℂ A ℂ := {
    toFun g := (μ g : ℂ) • LinearMap.id
    map_one' := by ext; simp
    map_mul' x y := by ext; simp [mul_comm] }
  have hi : Representation.IsIrreducible ρ := {
    exists_pair_ne := ⟨⊥,⊤,fun h => bot_ne_top (α := Submodule ℂ ℂ) (congrArg Subrepresentation.toSubmodule h)⟩
    eq_bot_or_eq_top U := (eq_bot_or_eq_top U.toSubmodule).imp
      (fun h => Subrepresentation.toSubmodule_injective (a₂ := ⊥) h)
      (fun h => Subrepresentation.toSubmodule_injective (a₂ := ⊤) h) }
  have : μ.toFunC = ρ.character := by ext; simp [ρ,LinearChar.toFunC,Representation.character]
  rw [this]; exact isIrredChar_of_rep ρ

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (θ : N → ℂ)

private def backwardConj (g : G) : N ≃* N where
  toFun x := ⟨g⁻¹*x.val*g,(inferInstance : N.Normal).conj_mem' _ x.prop g⟩
  invFun x := ⟨g*x.val*g⁻¹,(inferInstance : N.Normal).conj_mem _ x.prop g⟩
  left_inv x := by ext; simp [mul_assoc]
  right_inv x := by ext; simp [mul_assoc]
  map_mul' x y := by ext; simp [mul_assoc]

private def inertiaGroup : Subgroup G where
  carrier := {g : G | ∀ x : N, θ ⟨g⁻¹*x.val*g, (inferInstance : N.Normal).conj_mem' _ x.prop g⟩ = θ x}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro a b ha hb x
    have h := hb ⟨a⁻¹*x.val*a,(inferInstance : N.Normal).conj_mem' _ x.prop a⟩
    simpa [mul_assoc] using h.trans (ha x)
  inv_mem' := by
    intro a ha x
    have h := ha ⟨a*x.val*a⁻¹,(inferInstance : N.Normal).conj_mem _ x.prop a⟩
    simpa [mul_assoc] using h.symm

omit [Finite G] in
private theorem le_inertia (hr : θ ∈ charRing N) : N ≤ inertiaGroup N θ := by
  intro g hg x
  let y : N := ⟨g,hg⟩
  change θ (y⁻¹*x*y) = θ x
  simpa only [inv_inv] using charRing_conj hr x y⁻¹

private theorem inertia_norm (hi : IsIrredChar N θ) :
    charInner (indChar N θ) (indChar N θ) = ((N.subgroupOf (inertiaGroup N θ)).index : ℂ) := by
  classical
  let := Fintype.ofFinite G
  let J := inertiaGroup N θ
  let := Fintype.ofFinite J
  let := Fintype.ofFinite N
  let φ (g : G) := θ ∘ (backwardConj N g)
  have hres : resChar N (indChar N θ) = (Nat.card N : ℂ)⁻¹ • ∑ g : G, φ g := by
    ext x
    change (Nat.card N : ℂ)⁻¹ * _ = (Nat.card N : ℂ)⁻¹ * _
    congr 1
    rw [Finset.sum_apply]
    apply sum_congr rfl; intro g _
    rw [dite_eq_left ((inferInstance : N.Normal).conj_mem' _ x.prop g)]
    rfl
  have he (g : G) : φ g = θ ↔ g ∈ J := by
    constructor
    · intro h x; exact congrFun h x
    · intro h; funext x; exact h x
  have hterm (g : G) : charInner (φ g) θ = if g ∈ J then (1 : ℂ) else 0 := by
    rw [charInner_isIrredChar (irred_comp_equiv _ hi) hi,he]
  rw [charInner_indChar_left _ _ (charRing_conj (indChar_mem_charRing N (irred_mem_ring hi))),
    hres,charInner_swap θ,charInner_smul_left,charInner_sum_left]
  simp_rw [hterm]
  rw [sum_boole,← Fintype.card_subtype,← Nat.card_eq_fintype_card]
  have hc : (N.subgroupOf J).index * Nat.card N = Nat.card J := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_inertia N θ (irred_mem_ring hi))).toEquiv]
    exact (N.subgroupOf J).index_mul_card
  have hn : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  change (Nat.card N : ℂ)⁻¹ * (Nat.card J : ℂ) = _
  rw [← hc,Nat.cast_mul]; field_simp; rfl

omit [N.Normal] in
private theorem inertia_trivial (hi : IsIrredChar N θ) (hn : θ ≠ trivChar N) :
    charInner (indChar N θ) (trivChar G) = 0 := by
  rw [charInner_indChar_left _ _ (charRing_conj (trivChar_mem_charRing G))]
  change charInner θ (trivChar N) = 0
  have ht : IsIrredChar N (trivChar N) := linear_irred (1 : LinearChar N)
  rw [charInner_isIrredChar hi ht,ite_eq_right hn]

/-- Inducing an invariant function from a normal subgroup gives its index times extension by zero. -/
private theorem ind_normal_invariant (hs : ∀ g x, θ ((backwardConj N g) x) = θ x)
    (g : G) : indChar N θ g = if h : g ∈ N then (N.index : ℂ)*θ ⟨g,h⟩ else 0 := by
  classical
  let := Fintype.ofFinite G
  unfold indChar
  by_cases hg : g ∈ N
  · rw [dite_eq_left hg]
    have hh (x : G) : (if h : x⁻¹*g*x ∈ N then θ ⟨_,h⟩ else 0) = θ ⟨g,hg⟩ := by
      rw [dite_eq_left ((inferInstance : N.Normal).conj_mem' _ hg x)]
      exact hs x ⟨g,hg⟩
    simp_rw [hh]
    rw [sum_const,card_univ,← Nat.card_eq_fintype_card,nsmul_eq_mul,← N.index_mul_card,Nat.cast_mul]
    have hn : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    field_simp
  · rw [dite_eq_right hg]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro x _
    apply dite_eq_right
    intro h; apply hg; simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem _ h x


private theorem invariant_cyclic_pair (hs : ∀ g x, θ ((backwardConj N g) x) = θ x)
    (hr : θ ∈ charRing N) (C : Subgroup G) (μ : LinearChar C) :
    ∃ z : ℤ, charInner (indChar N θ) (indChar C μ.toFunC) =
      ((C.map (QuotientGroup.mk' N)).index : ℂ) * z := by
  classical
  let := Fintype.ofFinite C
  let M := N.subgroupOf C
  let := Fintype.ofFinite M
  let f : M →* N := { toFun x := ⟨x.val.val,x.prop⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let q := QuotientGroup.mk' N
  let L := C.map q
  let t := θ ∘ f
  let η := resChar M μ.toFunC
  have ht : t ∈ charRing M := comp_mem_charRing f hr
  have hη : η ∈ charRing M := resChar_mem_charRing M (linearChar_mem_charRing μ)
  let := Fintype.ofFinite (IrChar M)
  let z := ∑ i : IrChar M, coeffZ t i * coeffZ η i
  have hz : charInner t η = (z:ℂ) := pair_dot_coords characterTableLaws ht hη
  refine ⟨z,?_⟩
  rw [charInner_swap,charInner_indChar_left _ _ (charRing_conj (indChar_mem_charRing N hr)),charInner_swap,← hz]
  have hsum : (∑ x : C, indChar N θ x.val * μ.toFunC x⁻¹) =
      (N.index : ℂ) * ∑ x : M, t x * η x⁻¹ := by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ M)]
    have hout (x : {x : C // x ∉ M}) : indChar N θ x.val.val * μ.toFunC x.val⁻¹ = 0 := by
      rw [ind_normal_invariant N θ hs,dite_eq_right (show x.val.val ∉ N from x.prop),zero_mul]
    simp_rw [hout]
    rw [sum_const_zero,add_zero,Finset.mul_sum]
    apply Finset.sum_congr (by ext x; simp); intro x _
    rw [ind_normal_invariant N θ hs,dite_eq_left (show x.val.val ∈ N from x.prop),mul_assoc]
    rfl
  have hc : M.index = Nat.card L := by
    change N.relIndex C = Nat.card (C.map q)
    simpa [q] using Subgroup.relIndex_ker C q
  have hidx : L.index * M.index = N.index := by rw [hc,L.index_mul_card]; rfl
  have hm := M.index_mul_card
  have hM : (Nat.card M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hC : (Nat.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  change (Nat.card C : ℂ)⁻¹ * (∑ x : C, indChar N θ x.val * μ.toFunC x⁻¹) =
    (L.index : ℂ) * ((Nat.card M : ℂ)⁻¹ * ∑ x : M, t x * η x⁻¹)
  rw [hsum,← hidx,Nat.cast_mul]
  field_simp
  have hmc : (M.index:ℂ) * (Nat.card M:ℂ) = Nat.card C := by exact_mod_cast hm
  linear_combination (L.index : ℂ) * (∑ x : M, t x * η x⁻¹) * hmc

private theorem cyclic_index_pow {Q : Type*} [Group Q] [Finite Q] {p : ℕ} [Fact p.Prime]
    (S : Sylow p Q) {b : ℕ} (hb : Monoid.exponent S = p^b) (L : Subgroup Q) [IsCyclic L] :
    p^((Nat.card Q).factorization p - b) ∣ L.index := by
  let T : Sylow p L := default
  let H := (T : Subgroup L).map L.subtype
  have hp := (Fact.out : p.Prime)
  obtain ⟨U,hU⟩ := (T.isPGroup'.map L.subtype).exists_le_sylow
  let e := (T : Subgroup L).equivMapOfInjective L.subtype L.subtype_injective
  let j := (U.equiv S).toMonoidHom.comp ((Subgroup.inclusion hU).comp e.toMonoidHom)
  have hd : Nat.card T ∣ p^b := by
    rw [← hb,← IsCyclic.exponent_eq_card]
    exact Monoid.exponent_dvd_of_monoidHom j ((U.equiv S).injective.comp
      ((Subgroup.inclusion_injective hU).comp e.injective))
  rw [T.card_eq_multiplicity] at hd
  have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd
  apply (hp.pow_dvd_iff_le_factorization L.index_ne_zero_of_finite).mpr
  rw [← L.index_mul_card,Nat.factorization_mul L.index_ne_zero_of_finite Nat.card_pos.ne',Finsupp.add_apply]
  omega

private theorem induced_cyclic_content {p : ℕ} [Fact p.Prime]
    (hi : IsIrredChar N θ) (S : Sylow p ((inertiaGroup N θ) ⧸ N.subgroupOf (inertiaGroup N θ)))
    {b : ℕ} (hb : Monoid.exponent S = p^b) {α : G → ℂ} (ha : α ∈ cyclicIndSubgroup G) :
    ∃ z : ℤ, charInner (indChar N θ) α =
      (p:ℂ)^((Nat.card ((inertiaGroup N θ) ⧸ N.subgroupOf (inertiaGroup N θ))).factorization p-b) * z := by
  classical
  let J := inertiaGroup N θ
  let M := N.subgroupOf J
  let e := Subgroup.subgroupOfEquivOfLe (le_inertia N θ (irred_mem_ring hi))
  let t := θ ∘ e
  let k := (Nat.card (J ⧸ M)).factorization p-b
  let E := indChar M t
  have hs (g : J) (x : M) : t ((backwardConj M g) x) = t x := by
    exact g.prop (e x)
  have hr : t ∈ charRing M := comp_mem_charRing e.toMonoidHom (irred_mem_ring hi)
  rw [← indChar_trans (le_inertia N θ (irred_mem_ring hi)) θ,
    charInner_indChar_left _ _ (charRing_conj (cyclicIndSubgroup_le_charRing G ha))]
  have h (β : J → ℂ) (hβ : β ∈ cyclicIndSubgroup J) : ∃ z : ℤ, charInner β E = (p:ℂ)^k*z := by
    induction hβ using AddSubgroup.closure_induction with
    | mem _ h =>
      obtain ⟨C,hC,μ,rfl⟩ := h
      let q := QuotientGroup.mk' M
      let L := C.map q
      have : IsCyclic L := isCyclic_of_surjective (q.subgroupMap C) (q.subgroupMap_surjective C)
      obtain ⟨z,hz⟩ := invariant_cyclic_pair M t hs hr C μ
      obtain ⟨a,ha'⟩ := cyclic_index_pow S hb L
      refine ⟨(a:ℤ)*z,?_⟩
      rw [charInner_swap]
      change charInner (indChar M t) (indChar C μ.toFunC) = _
      rw [hz,show (C.map (QuotientGroup.mk' M)).index = p^k*a from ha']
      push_cast; ring
    | zero => exact ⟨0,by simp [charInner_zero_left]⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,hu⟩ := hx; obtain ⟨v,hv⟩ := hy
      exact ⟨u+v,by rw [charInner_add_left,hu,hv,Int.cast_add,mul_add]⟩
    | neg x _ hx =>
      obtain ⟨u,hu⟩ := hx
      exact ⟨-u,by rw [charInner_neg_left,hu,Int.cast_neg,mul_neg]⟩
  rw [charInner_swap]
  exact h _ (resChar_mem_cyclicIndSubgroup J ha)


private theorem local_pair_content {p k : ℕ} (hl : HasLocalPropertyR G p)
    {D : G → ℂ} (hD : D ∈ charRing G) (ht : charInner D (trivChar G) = 0)
    (hk : ∀ α ∈ cyclicIndSubgroup G, ∃ z : ℤ, charInner D α = (p:ℂ)^k*z) :
    ∀ χ ∈ charRing G, ∃ z : ℤ, charInner D χ = (p:ℂ)^k*z := by
  classical
  let := Fintype.ofFinite (IrChar G)
  have h (n : ℕ) (hn : n ≤ k) : ∀ χ ∈ charRing G, ∃ z : ℤ, charInner D χ = (p:ℂ)^n*z := by
    induction n with
    | zero =>
      intro χ hχ
      exact ⟨_,by simpa only [pow_zero,one_mul] using pair_dot_coords characterTableLaws hD hχ⟩
    | succ n ih =>
      intro χ hχ
      obtain ⟨c,α,hα,β,hβ,he⟩ := hl χ hχ
      obtain ⟨u,hu⟩ := hk α hα
      obtain ⟨v,hv⟩ := ih (by omega) β hβ
      refine ⟨(p:ℤ)^(k-(n+1))*u+v,?_⟩
      change innerBilin G D χ = _
      rw [he,map_add,map_add,map_smul,map_smul]
      change (c:ℂ)*charInner D (trivChar G) + charInner D α + (p:ℂ)*charInner D β = _
      rw [ht,hu,hv,show (p:ℂ)^k = (p:ℂ)^(k-(n+1))*p^(n+1) by rw [← pow_add,Nat.sub_add_cancel hn]]
      push_cast; ring
  exact h k le_rfl

private theorem content_square_dvd {p k m : ℕ} {D : G → ℂ} (hD : D ∈ charRing G)
    (hn : charInner D D = (m:ℂ))
    (hk : ∀ χ ∈ charRing G, ∃ z : ℤ, charInner D χ = (p:ℂ)^k*z) : p^(k+k) ∣ m := by
  classical
  let := Fintype.ofFinite (IrChar G)
  choose z hz using fun i : IrChar G => hk i.val (irred_mem_ring i.prop)
  have he (i : IrChar G) : coeffZ D i = (p:ℤ)^k*z i := by
    exact_mod_cast (coeffZ_spec characterTableLaws hD i).trans (hz i)
  have hsum := pair_dot_coords characterTableLaws hD hD
  rw [hn] at hsum
  have hi : (m:ℤ) = ∑ i : IrChar G, coeffZ D i * coeffZ D i := by exact_mod_cast hsum
  have hdiv : (p:ℤ)^(k+k) ∣ (m:ℤ) := by
    rw [hi]; apply Finset.dvd_sum; intro i _
    rw [he,pow_add]
    exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)
  exact_mod_cast hdiv

private theorem cyclic_pgroup_of_exponent {A : Type*} [Group A] [Finite A] {p : ℕ} [Fact p.Prime]
    (hA : IsPGroup p A) (he : Monoid.exponent A = Nat.card A) : IsCyclic A := by
  classical
  obtain ⟨a,ha⟩ := hA.exists_card_eq
  rcases a with _ | a
  · exact isCyclic_of_card_dvd_prime (p := p) (by simp [ha])
  by_contra hn
  have hdiv : Monoid.exponent A ∣ p^a := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    obtain ⟨b,hb,heq⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp (ha ▸ orderOf_dvd_natCard x)
    have hne : b ≠ a+1 := fun h => hn (isCyclic_of_orderOf_eq_card x (by rw [heq,h,ha]))
    exact orderOf_dvd_iff_pow_eq_one.mp (heq ▸ pow_dvd_pow p (by omega))
  rw [he,ha] at hdiv
  have h := (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp hdiv
  omega

private theorem inertia_one_sylow {p : ℕ} [Fact p.Prime] (hl : HasLocalPropertyR G p)
    (hi : IsIrredChar N θ) (hne : θ ≠ trivChar N)
    (S : Sylow p ((inertiaGroup N θ) ⧸ N.subgroupOf (inertiaGroup N θ))) :
    Nat.card S ≤ (Monoid.exponent S)^2 ∧
    ((∃ χ : G → ℂ, IsIrredChar G χ ∧ ∃ m : ℤ, ¬ (p:ℤ) ∣ m ∧ charInner (indChar N θ) χ = (m:ℂ)) →
      IsCyclic S) := by
  let Q := (inertiaGroup N θ) ⧸ N.subgroupOf (inertiaGroup N θ)
  let a := (Nat.card Q).factorization p
  have hp := (Fact.out : p.Prime)
  have hS : Nat.card S = p^a := S.card_eq_multiplicity
  have he : Monoid.exponent S ∣ p^a := hS ▸ Group.exponent_dvd_nat_card
  obtain ⟨b,hb,hE⟩ := (Nat.dvd_prime_pow hp).mp he
  let D := indChar N θ
  have hD : D ∈ charRing G := indChar_mem_charRing N (irred_mem_ring hi)
  have hpair := local_pair_content hl hD (inertia_trivial N θ hi hne)
    (k := a-b) (fun α hα => induced_cyclic_content N θ hi S hE hα)
  have hd := content_square_dvd hD (show charInner D D = (Nat.card Q : ℂ) from inertia_norm N θ hi) hpair
  have hle : a-b+(a-b) ≤ a := (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hd
  constructor
  · rw [hS,hE,← pow_mul]; exact Nat.pow_le_pow_right hp.pos (by omega)
  · rintro ⟨χ,hiχ,m,hm,hm'⟩
    obtain ⟨z,hz⟩ := hpair χ (irred_mem_ring hiχ)
    have hmi : m = (p:ℤ)^(a-b)*z := by exact_mod_cast hm'.symm.trans hz
    have hab : a = b := by
      by_contra h
      apply hm; rw [hmi]
      exact (dvd_pow_self (p:ℤ) (by omega : a-b ≠ 0)).trans (dvd_mul_right _ _)
    exact cyclic_pgroup_of_exponent S.isPGroup' (by rw [hE,hS,hab])

theorem lem_2_4_inertia_proved {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (hloc : HasLocalPropertyR G p)
    (N : Subgroup G) [N.Normal] (_hN : N ≠ ⊥)
    (θ : N → ℂ) (hθ_irr : IsIrredChar N θ) (hθ_ne : θ ≠ trivChar N) :
    let J : Subgroup G :=
      { carrier := {g : G | ∀ x : N,
          θ ⟨g⁻¹ * x.1 * g, by
            have := Subgroup.Normal.conj_mem' (inferInstance : N.Normal) x.1 x.2 g
            simpa [mul_assoc] using this⟩ = θ x}
        one_mem' := by intro x; simp
        mul_mem' := by
          intro a b ha hb x
          have h1 := ha x
          have h2 := hb ⟨a⁻¹ * x.1 * a, by
            have := Subgroup.Normal.conj_mem' (inferInstance : N.Normal) x.1 x.2 a
            simpa [mul_assoc] using this⟩
          simpa [mul_assoc] using h2.trans h1
        inv_mem' := by
          intro a ha x
          have h1 := ha ⟨a * x.1 * a⁻¹, Subgroup.Normal.conj_mem (inferInstance : N.Normal) x.1 x.2 a⟩
          simpa [mul_assoc] using h1.symm }
    let N_in_J : Subgroup J := N.subgroupOf J
    haveI : N_in_J.Normal := Subgroup.normal_subgroupOf
    -- (1) General inertia inequality |S| ≤ exp(S)^2
    (∀ S : Sylow p (J ⧸ N_in_J), Nat.card S ≤ (Monoid.exponent S) ^ 2) ∧
    -- (2) Multiplicity-one / extension refinement: if Ind_N^G(θ) has an irreducible constituent
    --     with multiplicity not divisible by p, then S is cyclic
    ((∃ χ : G → ℂ, IsIrredChar G χ ∧
        ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ charInner (indChar N θ) χ = (m : ℂ)) →
      ∀ S : Sylow p (J ⧸ N_in_J), IsCyclic S) := by
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨fun S => (inertia_one_sylow N θ hloc hθ_irr hθ_ne S).1, fun h S => (inertia_one_sylow N θ hloc hθ_irr hθ_ne S).2 h⟩


private theorem fixed_linear_character {p : ℕ} [Fact p.Prime] (hN : N ≠ ⊥) (hP : IsPGroup p N) (P : Sylow p G) :
    ∃ μ : LinearChar N, μ ≠ 1 ∧ (P : Subgroup G) ≤ inertiaGroup N μ.toFunC := by
  classical
  let A := Abelianization N
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hN
  have : Group.IsNilpotent N := hP.isNilpotent
  have hnt : _root_.commutator N ≠ ⊤ := (Group.IsSolvable.commutator_lt_top_of_nontrivial N).ne
  have hcard : 1 < Nat.card A := by
    change 1 < (_root_.commutator N).index
    exact Subgroup.one_lt_index_of_ne_top hnt
  have : Finite A := Finite.of_surjective (Abelianization.of : N →* A) QuotientGroup.mk_surjective
  have : NeZero ((Monoid.exponent A : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hdual : Nat.card (LinearChar N) = Nat.card A := (Nat.card_congr
    (Abelianization.lift : LinearChar N ≃ LinearChar A)).trans
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ)
  have hfinite : Finite (LinearChar N) := Nat.finite_of_card_ne_zero (by rw [hdual]; omega)
  let act : MulAction P (LinearChar N) := {
    smul g μ := μ.comp (backwardConj N g.val).toMonoidHom
    one_smul μ := by
      apply MonoidHom.ext; intro x
      change μ ((backwardConj N 1) x) = μ x
      congr 1; apply Subtype.ext; simp [backwardConj]
    mul_smul a b μ := by
      apply MonoidHom.ext; intro x
      change μ ((backwardConj N (a.val*b.val)) x) = μ ((backwardConj N b.val) ((backwardConj N a.val) x))
      congr 1; apply Subtype.ext; simp [backwardConj,mul_assoc] }
  have hd : p ∣ Nat.card (LinearChar N) := by
    obtain ⟨k,hk⟩ := (hP.to_quotient (_root_.commutator N)).exists_card_eq
    change Nat.card A = p^k at hk
    rw [hdual,hk]
    exact dvd_pow_self _ (by rintro rfl; simp [hk] at hcard)
  have ht : (1 : LinearChar N) ∈ MulAction.fixedPoints P (LinearChar N) := by intro g; rfl
  obtain ⟨μ,hμ,hn⟩ := P.isPGroup'.exists_fixed_point_of_prime_dvd_card_of_fixed_point (LinearChar N) hd ht
  refine ⟨μ,hn.symm,fun g hg x => ?_⟩
  have he := DFunLike.congr_fun (hμ (⟨g,hg⟩ : P)) x
  exact congrArg Units.val he

theorem lem_2_4_normal_pgroup_cor_proved {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (hloc : HasLocalPropertyR G p) (N : Subgroup G) [N.Normal] (hN_ne : N ≠ ⊥) (hN_p : IsPGroup p N)
    (P : Sylow p G) :
    let N_in_P : Subgroup P := N.subgroupOf (P : Subgroup G)
    haveI : N_in_P.Normal := Subgroup.normal_subgroupOf
    Nat.card (P ⧸ N_in_P) ≤ (Monoid.exponent (P ⧸ N_in_P))^2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨μ,hμ,hPJ⟩ := fixed_linear_character N hN_ne hN_p P
  let J := inertiaGroup N μ.toFunC
  let M := N.subgroupOf J
  let K := N.subgroupOf (P : Subgroup G)
  let T : Sylow p J := P.subtype hPJ
  let q := QuotientGroup.mk' M
  let S := T.mapSurjective (f := q) (QuotientGroup.mk'_surjective M)
  let f := q.comp (Subgroup.inclusion hPJ)
  have hker : K = f.ker := by
    ext x
    change x.val ∈ N ↔ QuotientGroup.mk (Subgroup.inclusion hPJ x) = (1 : J ⧸ M)
    exact (QuotientGroup.eq_one_iff (N := M) (Subgroup.inclusion hPJ x)).symm
  have hran : f.range = (S : Subgroup _) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨Subgroup.inclusion hPJ x,x.prop,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x.val,hx⟩,rfl⟩
  let e : (P ⧸ K) ≃* S := ((QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivRange f)).trans (MulEquiv.subgroupCongr hran)
  have hn : μ.toFunC ≠ trivChar N := fun h => hμ (MonoidHom.ext (fun x => Units.ext (congrFun h x)))
  have h := (inertia_one_sylow N μ.toFunC hloc (linear_irred μ) hn S).1
  change Nat.card (P ⧸ K) ≤ Monoid.exponent (P ⧸ K)^2
  rwa [Nat.card_congr e.toEquiv, Monoid.exponent_eq_of_mulEquiv e]

end Inertia

end Rukolaine.Proofs
