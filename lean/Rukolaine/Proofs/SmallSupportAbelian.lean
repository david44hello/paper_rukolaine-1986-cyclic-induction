/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module
public import Rukolaine.Proofs.Theorem11
public import Rukolaine.Proofs.ArtinBrauer
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Rukolaine.Proofs.PolyNonvanishing
public import Rukolaine.Defs.SolvableDefs

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Subgroup
namespace Rukolaine.Proofs

theorem abelian_controls_fusion {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) [IsMulCommutative P] (x y : P) (g : G)
    (h : g*x.val*g⁻¹ = y.val) :
    ∃ n : normalizer (P : Set G), n.val*x.val*n.val⁻¹ = y.val := by
  obtain ⟨n,hn,he⟩ := P.conj_eq_normalizer_conj_of_mem x.val g⁻¹ x.prop
    (show (g⁻¹)⁻¹ * x.val * g⁻¹ ∈ (P : Subgroup G) by simp [h])
  exact ⟨⟨n⁻¹,(normalizer (P : Set G)).inv_mem hn⟩,by simpa [h] using he.symm⟩

theorem fusion_of_normalizer_invariant {G : Type*} [Group G] [Finite G] {p : ℕ}
    (P : Sylow p G) (hc : ∀ x y : P, ∀ g : G, g*x.val*g⁻¹ = y.val →
      ∃ n : normalizer (P : Set G), n.val*x.val*n.val⁻¹ = y.val)
    {θ : P → ℂ} (hθ : θ ∈ charRing P)
    (hn : ∀ n x, θ (conjInSubgroup (P : Subgroup G) n x) = θ x) :
    θ ∈ fusionLattice P := by
  refine ⟨hθ, fun x y g h => ?_⟩
  obtain ⟨n,he⟩ := hc x y g h
  exact (hn n x).symm.trans (congrArg θ (Subtype.ext he))

/-- Induction on a finite abelian group is extension by zero times the index. -/
theorem ind_abelian_apply {A : Type*} [Group A] [Finite A] [IsMulCommutative A]
    (C : Subgroup A) (f : C → ℂ) (x : A) :
    indChar C f x = if h : x ∈ C then (C.index : ℂ) * f ⟨x,h⟩ else 0 := by
  classical
  let := Fintype.ofFinite A
  have hconj (t : A) : t⁻¹*x*t = x := by
    rw [(inferInstance : IsMulCommutative A).is_comm.comm t⁻¹ x,mul_assoc,inv_mul_cancel,mul_one]
  unfold indChar
  simp only [hconj]
  split_ifs with hx
  · change (Nat.card C : ℂ)⁻¹ * (∑ _ : A, f ⟨x,hx⟩) = _
    rw [Finset.sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,← C.card_mul_index,
      Nat.cast_mul,mul_assoc,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  · simp

theorem power_subgroup_le_frattini {A : Type*} [Group A] [Finite A] {p : ℕ} [Fact p.Prime]
    (hA : IsPGroup p A) : closure {y : A | ∃ x : A, y = x^p} ≤ frattini A := by
  have := hA.isNilpotent
  unfold frattini Order.radical
  apply le_iInf; intro K
  apply le_iInf; intro hK
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x,rfl⟩
  have hn := Group.normalizerCondition_of_isNilpotent.normal_of_coatom K hK
  rw [← hA.isCoatom_iff_index_eq_prime.mp hK]
  exact K.pow_index_mem x

theorem restrict_cyclic_ind_to_powers {A : Type*} [Group A] [Finite A] [IsMulCommutative A]
    {p : ℕ} [Fact p.Prime] (hA : IsPGroup p A) (hnc : ¬ IsCyclic A) :
    let U : Subgroup A := closure {y : A | ∃ x : A, y = x^p}
    ∀ α ∈ cyclicIndSubgroup A, ∃ β ∈ charRing U, resChar U α = (p:ℂ) • β := by
  classical
  let U : Subgroup A := closure {y : A | ∃ x : A, y = x^p}
  change ∀ α ∈ cyclicIndSubgroup A, ∃ β ∈ charRing U, resChar U α = (p:ℂ) • β
  intro α hα
  induction hα using AddSubgroup.closure_induction with
  | mem α h =>
    obtain ⟨C,hC,μ,rfl⟩ := h
    have hc : C ≠ ⊤ := fun h => hnc (Subgroup.topEquiv.isCyclic.mp (h ▸ hC))
    have hn : C ⊔ U ≠ ⊤ := fun h => hc (frattini_nongenerating
      (top_unique (h ▸ sup_le_sup_left (power_subgroup_le_frattini hA) C)))
    obtain ⟨k,hk⟩ := hA.index (C ⊔ U)
    have hd : p ∣ (C ⊔ U).index := by
      cases k with
      | zero => exact (hn (Subgroup.index_eq_one.mp (by simpa using hk))).elim
      | succ k => rw [hk,pow_succ]; exact dvd_mul_left _ _
    obtain ⟨l,hl⟩ := hd
    let L := C.subgroupOf U
    let φ : L →* C := {
      toFun := fun x => ⟨x.val.val,x.prop⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
    let ν := μ.comp φ
    let F := indChar L (LinearChar.toFunC ν)
    refine ⟨l • F, (charRing U).nsmul_mem (indChar_mem_charRing _ (linearChar_mem_charRing ν)) _, ?_⟩
    have he : L.index * (p*l) = C.index := by
      rw [← hl]
      change C.relIndex U * _ = _
      rw [← Subgroup.relIndex_sup_left U C]
      exact Subgroup.relIndex_mul_index le_sup_left
    ext u
    change indChar C μ.toFunC u.val = (p:ℂ) * (l • F u)
    rw [ind_abelian_apply]
    simp only [F,ind_abelian_apply,nsmul_eq_mul]
    by_cases hu : u.val ∈ C
    · have hL : u ∈ L := hu
      rw [dite_eq_left hu,dite_eq_left hL,← he]
      push_cast
      change _ = (p:ℂ) * ((l:ℂ) * ((L.index:ℂ) * (μ ⟨u.val,hu⟩:ℂ)))
      simp only [LinearChar.toFunC]; ring
    · have hL : u ∉ L := hu
      simp [hu,hL]
  | zero => exact ⟨0,zero_mem _,by ext; simp [resChar]⟩
  | add a b _ _ ha hb =>
    obtain ⟨f,hf,he⟩ := ha; obtain ⟨g,hg,hg'⟩ := hb
    exact ⟨f+g,add_mem hf hg, by rw [smul_add,← he,← hg']; rfl⟩
  | neg a _ ha =>
    obtain ⟨f,hf,he⟩ := ha
    exact ⟨-f,neg_mem hf,by rw [smul_neg,← he]; rfl⟩


section Deflation
variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]

private theorem deflate_mk_value [Fintype N] (χ : G → ℂ) (g : G) :
    deflateChar N χ (QuotientGroup.mk' N g) =
      (Nat.card N : ℂ)⁻¹ * ∑ n : N, χ (g*n.val) := by
  cases Subsingleton.elim (‹Fintype N›) (Fintype.ofFinite N)
  rfl

private theorem deflate_conjugation {f : G → ℂ} (hf : f ∈ charRing G) (g x : G ⧸ N) :
    deflateChar N f (x*g*x⁻¹) = deflateChar N f g := by
  let := Fintype.ofFinite N
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
  change deflateChar N f ((QuotientGroup.mk' N) (x*g*x⁻¹)) = deflateChar N f ((QuotientGroup.mk' N) g)
  simp only [deflate_mk_value]
  congr 1
  apply Fintype.sum_equiv ((MulAut.conjNormal x : MulAut N).symm.toEquiv)
  intro n
  change f _ = f (g*((MulAut.conjNormal x : MulAut N).symm n).val)
  rw [MulAut.conjNormal_symm_apply]
  rw [← charRing_conj hf (g*(x⁻¹*n.val*x)) x]
  congr 1
  group

theorem charInner_deflate {f : G → ℂ} (ψ : (G ⧸ N) → ℂ) :
    charInner (deflateChar N f) ψ = charInner f (ψ ∘ QuotientGroup.mk' N) := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite N
  let := Fintype.ofFinite (G ⧸ N)
  let E : (G ⧸ N) × N ≃ G := {
    toFun := fun x => x.1.out*x.2.val
    invFun := fun g => let q : G ⧸ N := QuotientGroup.mk g
                       (q,⟨q.out⁻¹*g,QuotientGroup.eq.mp (Quotient.out_eq _)⟩)
    left_inv := by
      rintro ⟨q,n⟩
      have h : (QuotientGroup.mk (q.out*n.val) : G ⧸ N) = q := by
        change QuotientGroup.mk' N (q.out*n.val) = q
        rw [map_mul,show (QuotientGroup.mk' N) n.val = 1 from (QuotientGroup.eq_one_iff _).mpr n.prop,mul_one]
        exact Quotient.out_eq q
      apply Prod.ext
      · exact h
      · apply Subtype.ext; change _⁻¹ * (q.out*n.val) = n.val; rw [h,inv_mul_cancel_left]
    right_inv := fun g => by dsimp; group }
  have hinner (q : G ⧸ N) : deflateChar N f q = (Nat.card N : ℂ)⁻¹ * ∑ n : N, f (q.out*n.val) := by
    simpa only [show QuotientGroup.mk' N q.out = q from Quotient.out_eq _] using deflate_mk_value N f q.out
  have hsum : (∑ g : G, f g * (ψ ∘ QuotientGroup.mk' N) g⁻¹) =
      ∑ q : G ⧸ N, ∑ n : N, f (q.out*n.val)*ψ q⁻¹ := by
    rw [← Equiv.sum_comp E, Fintype.sum_prod_type]
    apply sum_congr rfl; intro q _
    apply sum_congr rfl; intro n _
    change _ * ψ ((QuotientGroup.mk' N) (q.out*n.val)⁻¹) = _
    rw [map_inv,map_mul,show (QuotientGroup.mk' N) n.val = 1 from (QuotientGroup.eq_one_iff _).mpr n.prop,mul_one,
      show QuotientGroup.mk' N q.out = q from Quotient.out_eq _]
    rfl
  unfold charInner
  simp_rw [hinner,hsum,mul_assoc (Nat.card N : ℂ)⁻¹,Finset.sum_mul]
  rw [← Finset.mul_sum,← mul_assoc,← mul_inv,← Nat.cast_mul,← Subgroup.card_eq_card_quotient_mul_card_subgroup N]

theorem deflate_mem_charRing {f : G → ℂ} (hf : f ∈ charRing G) : deflateChar N f ∈ charRing (G ⧸ N) := by
  classical
  let := Fintype.ofFinite (IrChar G)
  let := Fintype.ofFinite (IrChar (G ⧸ N))
  let L : CharacterTableLaws G := characterTableLaws
  let c (i : IrChar (G ⧸ N)) := ∑ j : IrChar G, coeffZ f j *
    coeffZ (i.val ∘ QuotientGroup.mk' N) j
  have h : deflateChar N f = decodeZ c := by
    rw [classFunction_fourier_expansion (deflate_conjugation N hf)]
    apply Finset.sum_congr rfl; intro i _
    rw [charInner_deflate, pair_dot_coords L hf (comp_mem_charRing _ (show i.val ∈ charRing _ by
      rw [charRing_eq_closure_isIrredChar]; exact AddSubgroup.subset_closure i.prop))]
  exact h ▸ decodeZ_mem c

end Deflation


private theorem commutator_le_frattini {P : Type*} [Group P] [Finite P] {p : ℕ} [Fact p.Prime]
    (hP : IsPGroup p P) : _root_.commutator P ≤ frattini P := by
  have := hP.isNilpotent
  unfold frattini Order.radical
  apply le_iInf; intro K
  apply le_iInf; intro hK
  have hn := Group.normalizerCondition_of_isNilpotent.normal_of_coatom K hK
  have hc := isCyclic_of_prime_card (K.index_eq_card.symm.trans (hP.isCoatom_iff_index_eq_prime.mp hK))
  rw [← QuotientGroup.ker_mk' K]
  exact Abelianization.commutator_subset_ker (QuotientGroup.mk' K)

private theorem noncyclic_of_quot_frattini {P : Type*} [Group P] [Finite P] (hn : ¬ IsCyclic P)
    (K : Subgroup P) [K.Normal] (hle : K ≤ frattini P) : ¬ IsCyclic (P ⧸ K) := by
  intro h
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective g
  have hjoin : zpowers y ⊔ K = ⊤ := by
    have ha := congrArg (Subgroup.comap (QuotientGroup.mk' K)) hg
    rwa [show zpowers (QuotientGroup.mk y : P ⧸ K) = (zpowers y).map (QuotientGroup.mk' K) by
      rw [MonoidHom.map_zpowers]; rfl, Subgroup.comap_map_eq, QuotientGroup.ker_mk',comap_top] at ha
  exact hn (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨y,frattini_nongenerating
    (top_unique (hjoin ▸ sup_le_sup_left hle _))⟩)

private theorem linearChar_orth {T : Type*} [Group T] [Finite T] (μ ν : LinearChar T) :
    charInner μ.toFunC ν.toFunC = if μ = ν then 1 else 0 := by
  classical
  let := Fintype.ofFinite T
  let f := (Units.coeHom ℂ).comp (μ / ν)
  have he (t : T) : μ.toFunC t * ν.toFunC t⁻¹ = f t := by simp [f,LinearChar.toFunC,div_eq_mul_inv]
  have ht : f = 1 ↔ μ = ν := by
    constructor
    · intro H; ext x
      have := DFunLike.congr_fun H x
      change ↑(μ x / ν x) = (1:ℂ) at this
      exact Units.ext_iff.mp (div_eq_one.1 (Units.ext this))
    · rintro rfl; apply MonoidHom.ext; intro t; simp [f]
  unfold charInner
  simp only [he,sum_hom_units,ht,← Nat.card_eq_fintype_card]
  split_ifs <;> simp

private theorem primitive_linear_not_multiple {U : Type*} [Group U] [Finite U] [IsMulCommutative U]
    (p : ℕ) (hp : p.Prime) (μ : LinearChar U) (hμ : μ ≠ 1) :
    ¬ ∃ (c : ℤ) (f : U → ℂ), f ∈ charRing U ∧ μ.toFunC = (c:ℂ) • trivChar U + (p:ℂ) • f := by
  classical
  let := Fintype.ofFinite (IrChar U)
  rintro ⟨c,f,hf,he⟩
  have h1 : charInner (trivChar U) μ.toFunC = 0 := by
    change charInner (LinearChar.toFunC (1 : LinearChar U)) _ = _
    rw [linearChar_orth,ite_eq_right (Ne.symm hμ)]
  have h := congrArg (fun z => charInner z μ.toFunC) he
  rw [linearChar_orth,ite_eq_left rfl,charInner_add_left,charInner_smul_left,charInner_smul_left,h1,mul_zero,zero_add,
    pair_dot_coords characterTableLaws hf (linearChar_mem_charRing μ)] at h
  have hd : (p:ℤ) ∣ 1 := ⟨_,by exact_mod_cast h⟩
  exact hp.not_dvd_one (by exact_mod_cast hd)


section LocalQuotients
variable {G : Type*} [Group G] [Finite G] {p : ℕ}

private theorem res_deflate_local (hloc : HasLocalPropertyR G p) (H : Subgroup G) (N : Subgroup H) [N.Normal]
    {f : G → ℂ} (hf : f ∈ charRing G) {ψ : (H ⧸ N) → ℂ} (hψ : resChar H f = ψ ∘ QuotientGroup.mk' N) :
    ∃ (c : ℤ) (a b : (H ⧸ N) → ℂ), a ∈ cyclicIndSubgroup (H ⧸ N) ∧ b ∈ charRing (H ⧸ N) ∧
      ψ = (c:ℂ) • trivChar (H ⧸ N) + a + (p:ℂ) • b := by
  obtain ⟨c,a,ha,b,hb,h⟩ := hloc f hf
  let A := deflateChar N (resChar H a)
  let B := deflateChar N (resChar H b)
  refine ⟨c,A,B,deflateChar_mem_cyclicIndSubgroup N (resChar_mem_cyclicIndSubgroup H ha),
    deflate_mem_charRing N (resChar_mem_charRing H hb),?_⟩
  rw [← deflateChar_inflate N ψ,← hψ, h]
  change deflateChar N ((c:ℂ) • trivChar H + resChar H a + (p:ℂ) • resChar H b) = _
  rw [deflateChar_add,deflateChar_add,deflateChar_smul,deflateChar_smul]
  have hone : deflateChar N (trivChar H) = trivChar (H ⧸ N) := deflateChar_inflate N (trivChar (H ⧸ N))
  rw [hone]

theorem restricted_linear_order_lt {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (hnc : ¬ IsCyclic P) (hloc : HasLocalPropertyR G p) (μ : LinearChar G) :
    orderOf (μ.comp (P : Subgroup G).subtype) < p^2 := by
  let H := (P : Subgroup G)
  let N := _root_.commutator H
  let A := Abelianization H
  have : Finite A := Finite.of_surjective (QuotientGroup.mk' N) QuotientGroup.mk_surjective
  let ν := μ.comp H.subtype
  let χ : LinearChar A := Abelianization.lift ν
  let U : Subgroup A := closure {y : A | ∃ x : A, y = x^p}
  have hA : IsPGroup p A := P.isPGroup'.of_surjective (QuotientGroup.mk' N) QuotientGroup.mk_surjective
  have hncA : ¬ IsCyclic A := noncyclic_of_quot_frattini hnc N (commutator_le_frattini P.isPGroup')
  obtain ⟨c,a,b,ha,hb,he⟩ := res_deflate_local hloc H N (linearChar_mem_charRing μ)
    (ψ := χ.toFunC) rfl
  obtain ⟨u,hu,heu⟩ := restrict_cyclic_ind_to_powers hA hncA a ha
  let ξ := χ.comp U.subtype
  have hξ : ξ = 1 := by
    by_contra hn
    apply primitive_linear_not_multiple p (Fact.out : p.Prime) ξ hn
    refine ⟨c,u + resChar U b,add_mem hu (resChar_mem_charRing U hb),?_⟩
    change resChar U χ.toFunC = _
    rw [he]
    change (c:ℂ) • trivChar U + resChar U a + (p:ℂ) • resChar U b = _
    rw [heu,smul_add,add_assoc]
  have hpow : ν^p = 1 := by
    apply MonoidHom.ext; intro x
    change (ν x)^p = 1
    let v := Abelianization.of x
    have hv : v^p ∈ U := Subgroup.subset_closure ⟨v,rfl⟩
    have h' := DFunLike.congr_fun hξ ⟨v^p,hv⟩
    change χ (v^p) = 1 at h'
    rw [map_pow] at h'; exact h'
  have hle := Nat.le_of_dvd (Fact.out : p.Prime).pos (show orderOf ν ∣ p from orderOf_dvd_iff_pow_eq_one.mpr hpow)
  exact hle.trans_lt (by have := (Fact.out : p.Prime).two_le; nlinarith)

end LocalQuotients


section ElementaryCharacters
open Matrix MvPolynomial
private abbrev PlaneSpace (p d : ℕ) := Multiplicative (Fin d → ZMod p)

private theorem elementary_coordinates (A : Type*) [CommGroup A] [Finite A]
    {p : ℕ} [Fact p.Prime] (hpow : ∀ a : A, a^p = 1) :
    ∃ d : ℕ, Nonempty (A ≃* PlaneSpace p d) := by
  let vmod : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule (fun a =>
    show Additive.ofMul (a.toMul^p) = Additive.ofMul 1 from congrArg Additive.ofMul (hpow a.toMul))
  classical
  let I : Type _ := Module.Basis.ofVectorSpaceIndex (ZMod p) (Additive A)
  let B : Module.Basis I (ZMod p) (Additive A) := Module.Basis.ofVectorSpace (ZMod p) (Additive A)
  let finI : Fintype I := Fintype.ofFinite I
  let d := @Fintype.card I finI
  let v : I ≃ Fin d := @Fintype.equivFin I finI
  let l : Additive A ≃+ (Fin d → ZMod p) := (B.reindex v).equivFun.toAddEquiv
  exact ⟨d, ⟨(MulEquiv.multiplicativeAdditive (H := A)).symm.trans l.toMultiplicative⟩⟩

private def baseRoot (p : ℕ) [Fact p.Prime] : Multiplicative (ZMod p) →* ℂˣ :=
  rootEncoding (Fact.out : Nat.Prime p).ne_zero (Complex.isPrimitiveRoot_exp p (Fact.out : Nat.Prime p).ne_zero)

private lemma baseRoot_inj (p : ℕ) [Fact p.Prime] : Function.Injective (baseRoot p) :=
  Subtype.val_injective.comp
    ((Complex.isPrimitiveRoot_exp p (Fact.out : Nat.Prime p).ne_zero).isUnit_unit (Fact.out : p.Prime).ne_zero).zmodEquivZPowers.toMultiplicativeLeft.injective

private theorem baseRoot_covers (p : ℕ) [Fact p.Prime] (z : ℂˣ) (hz : z^p = 1) :
    ∃ b : ZMod p, baseRoot p (.ofAdd b) = z := by
  let H := Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero
  let u := (H.isUnit (Fact.out : p.Prime).ne_zero).unit
  let e := (H.isUnit_unit (Fact.out : p.Prime).ne_zero).zmodEquivZPowers.toMultiplicativeLeft
  obtain ⟨k,_,hk⟩ := H.eq_pow_of_pow_eq_one (show (z:ℂ)^p = 1 from (Units.val_pow_eq_pow_val ..).symm.trans (congrArg Units.val hz))
  have hm : z ∈ zpowers u := ⟨(k:ℤ),Units.ext (by simpa [u] using hk)⟩
  refine ⟨(e.symm ⟨z,hm⟩).toAdd, ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hm⟩)

private def dualChar {p d : ℕ} [Fact p.Prime] (v : Fin d → ZMod p) : LinearChar (PlaneSpace p d) where
  toFun x := baseRoot p (.ofAdd (v ⬝ᵥ x.toAdd))
  map_one' := by change baseRoot p (.ofAdd (v ⬝ᵥ 0)) = 1; simp
  map_mul' x y := by change baseRoot p (.ofAdd (v ⬝ᵥ (x.toAdd+y.toAdd))) = _; rw [dotProduct_add]; exact map_mul _ _ _

private def dualEquiv (p d : ℕ) [Fact p.Prime] : PlaneSpace p d ≃* LinearChar (PlaneSpace p d) := by
  let φ : PlaneSpace p d →* LinearChar (PlaneSpace p d) := {
    toFun := fun v => dualChar v.toAdd
    map_one' := by ext x; simp [dualChar,zero_dotProduct]
    map_mul' := by
      intro x y; apply MonoidHom.ext; intro z
      change baseRoot p (.ofAdd ((x.toAdd+y.toAdd) ⬝ᵥ z.toAdd)) = _
      rw [add_dotProduct]; exact map_mul _ _ _ }
  apply MulEquiv.ofBijective φ
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,(CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (PlaneSpace p d) ℂ).symm⟩
  intro v w he
  apply Multiplicative.toAdd.injective
  ext i
  have hh := DFunLike.congr_fun he (.ofAdd (Pi.single i 1))
  change baseRoot p (.ofAdd (v.toAdd ⬝ᵥ Pi.single i 1)) = baseRoot p (.ofAdd (w.toAdd ⬝ᵥ Pi.single i 1)) at hh
  simpa using congrArg Multiplicative.toAdd (baseRoot_inj p hh)

private def planeChar {A : Type*} [Group A] {p d : ℕ} [Fact p.Prime] (e : A ≃* PlaneSpace p d)
    (v : Fin d → ZMod p) : LinearChar A := (dualChar v).comp e.toMonoidHom

private def planeEquiv {A : Type*} [Group A] {p d : ℕ} [Fact p.Prime] (e : A ≃* PlaneSpace p d) :
    PlaneSpace p d ≃* LinearChar A :=
  (dualEquiv p d).trans e.symm.monoidHomCongrLeft

private theorem eval_cyclic_polynomial {A : Type*} [Group A] [Finite A] {p d : ℕ} [Fact p.Prime]
    (e : A ≃* PlaneSpace p d) {a : A → ℂ} (ha : a ∈ cyclicIndSubgroup A) :
    ∃ F : MvPolynomial (Fin d) (ZMod p), F.totalDegree ≤ p-1 ∧
      ∀ v, ∃ k : ℤ, charInner a (planeChar e v).toFunC = k ∧ (k:ZMod p) = eval v F := by
  classical
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨C,hC,μ,rfl⟩ := ha
    obtain ⟨c,hc⟩ := IsCyclic.exists_generator (α := C)
    let x := (e c.val).toAdd
    have hpow : c^p = 1 := by
      apply Subtype.ext; apply e.injective; change e ((c:A)^p) = e 1; rw [map_pow,map_one]
      apply Multiplicative.toAdd.injective
      ext i; simp [toAdd_pow]
    obtain ⟨b,hb⟩ := baseRoot_covers p (μ c) ((map_pow _ _ _).symm.trans ((congrArg μ hpow).trans μ.map_one))
    let l : MvPolynomial (Fin d) (ZMod p) := ∑ i, MvPolynomial.C (x i) * X i
    refine ⟨1-(l-MvPolynomial.C b)^(p-1),?_,fun v => ?_⟩
    · have hl : l.totalDegree ≤ 1 := (totalDegree_finsetSum ..).trans (Finset.sup_le (fun i _ => by
        grw [totalDegree_mul]; simp))
      grw [totalDegree_sub, totalDegree_pow, totalDegree_sub, hl]
      simp
    · have hf : charInner (indChar C μ.toFunC) (planeChar e v).toFunC =
          if μ = (planeChar e v).comp C.subtype then 1 else 0 := by
        rw [charInner_indChar_left _ _ (charRing_conj (linearChar_mem_charRing _))]
        exact linearChar_orth μ ((planeChar e v).comp C.subtype)
      have hiff : μ = (planeChar e v).comp C.subtype ↔ v ⬝ᵥ x = b := by
        rw [MonoidHom.eq_iff_eq_on_generator hc]
        change μ c = baseRoot p (.ofAdd (v ⬝ᵥ x)) ↔ _
        rw [← hb, (baseRoot_inj p).eq_iff]; exact eq_comm
      have hl : eval v l = v ⬝ᵥ x := by simp [l,dotProduct,mul_comm]
      by_cases h : v ⬝ᵥ x = b
      · exact ⟨1,by simp [hf,hiff,h],by simp [hl,h,ZMod.pow_card_sub_one]⟩
      · exact ⟨0,by simp [hf,hiff,h],by simp [hl,ZMod.pow_card_sub_one,sub_ne_zero.mpr h]⟩
  | zero => exact ⟨0,by simp,fun v => ⟨0,by simp [charInner_zero_left],by simp⟩⟩
  | add a b _ _ ha hb =>
    obtain ⟨F,hF,hFv⟩ := ha; obtain ⟨H,hH,hHv⟩ := hb
    refine ⟨F+H,(totalDegree_add _ _).trans (max_le hF hH),fun v => ?_⟩
    obtain ⟨x,hx,hx'⟩ := hFv v; obtain ⟨y,hy,hy'⟩ := hHv v
    exact ⟨x+y,by simp [charInner_add_left,hx,hy],by simp [hx',hy']⟩
  | neg a _ ha =>
    obtain ⟨F,hF,hFv⟩ := ha
    refine ⟨-F,by simpa using hF,fun v => ?_⟩
    obtain ⟨x,hx,hx'⟩ := hFv v; exact ⟨-x,by simp [charInner_neg_left,hx],by simp [hx']⟩

private theorem elementary_card {A : Type*} [Group A] {p d : ℕ} [Fact p.Prime]
    (e : A ≃* PlaneSpace p d) : Nat.card A = p^d := by
  rw [Nat.card_congr e.toEquiv]
  change Nat.card (Fin d → ZMod p) = _; simp

private theorem plane_orth {A : Type*} [Group A] [Finite A] {p d : ℕ} [Fact p.Prime]
    (e : A ≃* PlaneSpace p d) (u v : Fin d → ZMod p) :
    charInner (planeChar e u).toFunC (planeChar e v).toFunC = if u = v then 1 else 0 := by
  rw [linearChar_orth]
  change (if planeEquiv e (.ofAdd u) = planeEquiv e (.ofAdd v) then _ else _) = _
  rw [(planeEquiv e).injective.eq_iff]; simp

private theorem rep_of_local {A : Type*} [Group A] [Finite A] {p d : ℕ} [Fact p.Prime]
    (e : A ≃* PlaneSpace p d) {θ : A → ℂ}
    (hl : ∃ (c : ℤ) (a b : A → ℂ), a ∈ cyclicIndSubgroup A ∧ b ∈ charRing A ∧
          θ = (c:ℂ) • trivChar A + a + (p:ℂ) • b) :
    ∃ (c : ℤ) (F : MvPolynomial (Fin d) (ZMod p)), F.totalDegree ≤ p-1 ∧
      ∀ v, ∃ k : ℤ, charInner θ (planeChar e v).toFunC = k ∧
        (k : ZMod p) = (if v = 0 then (c : ZMod p) else 0) + eval v F := by
  classical
  let := Fintype.ofFinite (IrChar A)
  obtain ⟨c,a,b,ha,hb,hθ⟩ := hl
  obtain ⟨F,hF,hFv⟩ := eval_cyclic_polynomial e ha
  refine ⟨c,F,hF,fun v => ?_⟩
  obtain ⟨l,hl,hm⟩ := hFv v
  let t := ∑ i : IrChar A, coeffZ b i * coeffZ (planeChar e v).toFunC i
  have ht : charInner b (planeChar e v).toFunC = (t:ℂ) :=
    pair_dot_coords characterTableLaws hb (linearChar_mem_charRing _)
  have h₁ : charInner (trivChar A) (planeChar e v).toFunC = if v = 0 then 1 else 0 := by
    have hzero : planeChar e 0 = 1 := by apply MonoidHom.ext; intro x; simp [planeChar,dualChar]
    have h := plane_orth e 0 v
    rw [hzero] at h
    change charInner (LinearChar.toFunC (1 : LinearChar A)) _ = _
    simpa only [eq_comm (a := 0) (b := v)] using h
  refine ⟨(if v = 0 then c else 0) + l + p*t,?_,?_⟩
  · rw [hθ,charInner_add_left,charInner_add_left,charInner_smul_left,charInner_smul_left,h₁,hl,ht]
    split_ifs <;> push_cast <;> ring
  · split_ifs <;> simp [hm]

private theorem small_linear_on_elementary {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (hnc : ¬ IsCyclic P) (hloc : HasLocalPropertyR G p)
    (φ : G →* Multiplicative (ZMod p)) (hφ : Function.Surjective φ) :
    p = 2 ∧ genRank 2 P = 2 := by
  classical
  let H := (P : Subgroup G)
  let N := frattini H
  let V := H ⧸ N
  have hNC : ¬ IsCyclic V := noncyclic_of_quot_frattini hnc N le_rfl
  have : IsMulCommutative V := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (commutator_le_frattini P.isPGroup')
  have hp := (Fact.out : p.Prime)
  have hpow (v : V) : v^p = 1 := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective v
    change (QuotientGroup.mk' N x)^p = 1
    rw [← map_pow,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
    exact power_subgroup_le_frattini P.isPGroup' (Subgroup.subset_closure ⟨x,rfl⟩)
  let : CommGroup V := { (inferInstance : Group V) with mul_comm := (inferInstance : IsMulCommutative V).is_comm.comm }
  obtain ⟨d,⟨e⟩⟩ := elementary_coordinates V hpow
  have hc := elementary_card e
  have hd : 2 ≤ d := by
    by_contra! he
    apply hNC
    apply isCyclic_of_card_dvd_prime (p := p)
    rw [hc]; interval_cases d <;> simp
  let π := φ.comp H.subtype
  have hπ : Function.Surjective π := by
    have hpall : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by change Nat.card (ZMod p) = _; simp)
    have hh := (P.mapSurjective hφ).is_maximal' (hpall.to_subgroup ⊤) le_top
    intro x
    have hmem : x ∈ (P.mapSurjective hφ : Subgroup _) := hh ▸ Subgroup.mem_top x
    obtain ⟨y,hy,he⟩ := hmem
    exact ⟨⟨y,hy⟩,he⟩
  have hmax : IsCoatom π.ker := Subgroup.isCoatom_of_index_prime (by
    have he := Subgroup.index_ker π; rw [π.range_eq_top.mpr hπ,Subgroup.card_top] at he
    simpa [he,show Nat.card (Multiplicative (ZMod p)) = p from Nat.card_zmod p] using hp)
  let lam : V →* Multiplicative (ZMod p) := QuotientGroup.lift N π (frattini_le_coatom hmax)
  let μ := (baseRoot p).comp lam
  have hμ : μ ≠ 1 := by
    intro he
    obtain ⟨y,hy⟩ := hπ (.ofAdd 1)
    have hj := DFunLike.congr_fun he ((QuotientGroup.mk' N) y)
    change baseRoot p (π y) = 1 at hj
    rw [hy] at hj
    have hbad : (1 : ZMod p) = 0 := congrArg (fun x : Multiplicative (ZMod p) => x.toAdd) (baseRoot_inj p (hj.trans (baseRoot p).map_one.symm))
    exact one_ne_zero hbad
  obtain ⟨w,hw⟩ := (planeEquiv e).surjective μ
  let v₀ := w.toAdd
  have hw' : planeChar e v₀ = μ := hw
  have hv : v₀ ≠ 0 := fun hh => hμ (hw.symm.trans (show planeEquiv e w = 1 by
    rw [show w = 1 from Multiplicative.toAdd.injective hh,map_one]))
  have hlocal := res_deflate_local hloc H N (linearChar_mem_charRing ((baseRoot p).comp φ)) (ψ := LinearChar.toFunC μ) rfl
  obtain ⟨c,F,hF,hrep⟩ := rep_of_local e hlocal
  have evals (v : Fin d → ZMod p) :
      eval v F = (if v = v₀ then 1 else 0) - (if v = 0 then (c:ZMod p) else 0) := by
    obtain ⟨k,hk,hv'⟩ := hrep v
    rw [← hw',plane_orth] at hk
    by_cases he : v = v₀
    · have h1 : k = 1 := by exact_mod_cast (by simpa [he] using hk.symm : (k:ℂ) = 1)
      simpa [he,h1,hv] using hv'.symm
    · have h0 : k = 0 := by exact_mod_cast (by simpa [Ne.symm he] using hk.symm : (k:ℂ) = 0)
      rw [h0,Int.cast_zero] at hv'
      rw [ite_eq_right he]; linear_combination -hv'
  have hne : F ≠ 0 := by intro h; have := evals v₀; simp [h,hv] at this
  have hsmall : Nat.card {v // eval v F ≠ 0} ≤ 2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    calc
      _ ≤ #({0,v₀} : Finset (Fin d → ZMod p)) := Finset.card_le_card (by
        intro v hvv; by_contra! h; have he := (Finset.mem_filter.mp hvv).2
        simp only [mem_insert,mem_singleton,not_or] at h
        simp [evals,h.1,h.2] at he)
      _ ≤ 2 := Finset.card_le_two
  obtain ⟨rfl,hd'⟩ := small_support_dimension hd _ hsmall F hne hF (fun _ => rfl)
  refine ⟨rfl,?_⟩
  change (Nat.card V).factorization 2 = 2
  rw [hc,hd',Nat.factorization_pow,Nat.prime_two.factorization]; simp

theorem lem_2_5_small_support_proved {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (P : Sylow p G) (hnc : ¬ IsCyclic P) (hloc : HasLocalPropertyR G p) :
    (∀ (A : Subgroup G), IsPGroup p A → IsMulCommutative A → ¬ IsCyclic A →
      let U : Subgroup A := Subgroup.closure {y : A | ∃ x : A, y = x ^ p}
      ∀ α ∈ cyclicIndSubgroup A, ∃ β ∈ charRing U, resChar U α = (p : ℂ) • β) ∧
    (∀ μ : LinearChar G, orderOf (μ.comp (P : Subgroup G).subtype) < p ^ 2) ∧
    ((∃ φ : G →* Multiplicative (ZMod p), Function.Surjective φ) → p = 2 ∧ genRank 2 P = 2) := by
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨fun A hA hcomm hn => restrict_cyclic_ind_to_powers hA hn,
    restricted_linear_order_lt P hnc hloc, fun ⟨φ,hφ⟩ => small_linear_on_elementary P hnc hloc φ hφ⟩

end ElementaryCharacters


section NormalizerOrbits
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)

private def dualAction : normalizer (P : Set G) →* MulAut (LinearChar P) where
  toFun n := (normalizerConjAction (P : Subgroup G) n).monoidHomCongrLeft
  map_one' := by ext μ x; simp [normalizerConjAction,conjInSubgroup]
  map_mul' n m := by ext μ x; simp [MulEquiv.monoidHomCongrLeft,normalizerConjAction,conjInSubgroup,mul_assoc]

private abbrev W := (dualAction P).range
private instance dualEval : MulAction (W P) (LinearChar P) where
  smul w x := w.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private instance finiteW : Finite (W P) := Finite.of_surjective _ (dualAction P).rangeRestrict_surjective

private abbrev orbitOf (μ : LinearChar P) := MulAction.orbit (W P) μ

private instance finiteOrbit (μ : LinearChar P) : Finite (orbitOf P μ) :=
  Set.finite_coe_iff.mpr (Finite.finite_mulAction_orbit (M := W P) μ)

private theorem normalizer_orbit_unit (μ : LinearChar P) : ¬ p ∣ Nat.card (orbitOf P μ) := by
  let N := normalizer (P : Set G)
  let H := (P : Subgroup G).subgroupOf N
  have hker : H ≤ (dualAction P).ker := by
    intro n hn
    apply MulEquiv.ext; intro ξ; apply MonoidHom.ext; intro x
    let u : P := ⟨n.val,hn⟩
    change ξ _ = ξ x
    have h : (normalizerConjAction (P : Subgroup G) n).symm x = u⁻¹*x*u := by apply Subtype.ext; simp [normalizerConjAction,conjInSubgroup,u]
    change ξ ((normalizerConjAction (P : Subgroup G) n).symm x) = ξ x
    rw [h]; simp [mul_comm,mul_assoc]
  have hw : Nat.card (W P) ∣ P.index := by
    rw [← Subgroup.index_ker]
    exact (Subgroup.index_dvd_of_le hker).trans (Subgroup.relIndex_dvd_index_of_le Subgroup.le_normalizer)
  have ho : Nat.card (orbitOf P μ) ∣ Nat.card (W P) := by
    have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (W P) μ)
    rw [Nat.card_prod] at h
    exact ⟨_,h.symm⟩
  exact fun h => P.not_dvd_index (h.trans (ho.trans hw))

private def orbitSum (μ : LinearChar P) : P → ℂ :=
  letI : Finite (W P) := Finite.of_surjective _ (dualAction P).rangeRestrict_surjective
  letI : Fintype (orbitOf P μ) := Fintype.ofFinite _
  ∑ τ : orbitOf P μ, τ.val.toFunC

private theorem orbitSum_in_fusion [IsMulCommutative P] (μ : LinearChar P) : orbitSum P μ ∈ fusionLattice P := by
  classical
  have : Finite (W P) := Finite.of_surjective _ (dualAction P).rangeRestrict_surjective
  let := Fintype.ofFinite (orbitOf P μ)
  apply fusion_of_normalizer_invariant P (abelian_controls_fusion P)
  · exact sum_mem (fun τ _ => linearChar_mem_charRing τ.val)
  · intro n x
    let w : W P := (dualAction P).rangeRestrict n
    change (∑ τ : orbitOf P μ, τ.val.toFunC) _ = (∑ τ : orbitOf P μ, τ.val.toFunC) _
    simp only [Finset.sum_apply]
    exact Fintype.sum_equiv (MulAction.toPerm (β := orbitOf P μ) w⁻¹) _ _ (fun τ => by
      change (τ.val (conjInSubgroup _ n x) : ℂ) = (((dualAction P n)⁻¹ τ.val) x : ℂ)
      rw [← map_inv]
      change (τ.val (conjInSubgroup _ n x) : ℂ) = (τ.val ((normalizerConjAction _ n⁻¹).symm x) : ℂ)
      have he : (normalizerConjAction _ n⁻¹).symm x = conjInSubgroup _ n x := by
        apply Subtype.ext; simp [normalizerConjAction,conjInSubgroup]
      rw [he])

omit [Fact p.Prime] in
private theorem orbitSum_coeff (μ ν : LinearChar P) :
    charInner (orbitSum P μ) ν.toFunC = if ν ∈ orbitOf P μ then Nat.cast (R := ℂ) 1 else 0 := by
  classical
  have : Finite (W P) := Finite.of_surjective _ (dualAction P).rangeRestrict_surjective
  let := Fintype.ofFinite (orbitOf P μ)
  rw [orbitSum,charInner_sum_left]
  simp only [linearChar_orth,Nat.cast_one]
  by_cases h : ν ∈ orbitOf P μ
  · rw [ite_eq_left h,Finset.sum_eq_single (⟨ν,h⟩ : orbitOf P μ)]
    · simp
    · intro b _ hb; exact ite_eq_right fun he => hb (Subtype.ext he)
    · simp
  · rw [ite_eq_right h]; exact sum_eq_zero fun b _ => ite_eq_right fun he => h (by rw [← he]; exact b.prop)

private theorem elementary_of_local_abelian [IsMulCommutative P] (hn : ¬ IsCyclic P)
    (hf : HasLocalConditionF G p) (hloc : HasLocalPropertyR G p) : ∀ x : P, x^p = 1 := by
  classical
  let : CommGroup P := { (inferInstance : Group P) with mul_comm := (inferInstance : IsMulCommutative P).is_comm.comm }
  have : NeZero ((Monoid.exponent P : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have : Finite (W P) := Finite.of_surjective _ (dualAction P).rangeRestrict_surjective
  intro x
  by_contra hx
  obtain ⟨μ,hμ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity P ℂ hx
  let O := orbitOf P μ
  let := Fintype.ofFinite O
  let U : Subgroup P := closure {z : P | ∃ t : P, z = t^p}
  have hne (τ : O) : τ.val.comp U.subtype ≠ 1 := by
    obtain ⟨w,hw⟩ := τ.prop
    obtain ⟨n,hn'⟩ := w.prop
    let y := (normalizerConjAction (P : Subgroup G) n) x
    have hy : y^p ∈ U := Subgroup.subset_closure ⟨y,rfl⟩
    intro he
    have h := DFunLike.congr_fun he (⟨y^p,hy⟩ : U)
    change τ.val (y^p) = 1 at h
    rw [← hw] at h
    change (w.val μ) (y^p) = 1 at h
    rw [← hn'] at h
    change μ ((normalizerConjAction _ n).symm (y^p)) = 1 at h
    exact hμ (by simpa [y] using h)
  obtain ⟨c,a,ha,b,hb,he⟩ := (local_iff_fusion P hf).mp hloc _ (orbitSum_in_fusion P μ)
  obtain ⟨v,hv,hv'⟩ := restrict_cyclic_ind_to_powers P.isPGroup' hn a ha
  let s := orbitSum P μ
  let δ := v + resChar U b
  have hδ : δ ∈ charRing U := add_mem hv (resChar_mem_charRing U hb)
  have heq : resChar U s = (c:ℂ) • trivChar U + (p:ℂ) • δ := by
    dsimp only [s]; rw [he]
    change (c:ℂ) • trivChar U + resChar U a + (p:ℂ) • resChar U b = _
    change resChar U a = (p:ℂ) • v at hv'
    rw [hv',smul_add,add_assoc]
  have hpair : charInner (resChar U s) (trivChar U) = 0 := by
    have hs : resChar U s = ∑ τ : O, LinearChar.toFunC (τ.val.comp U.subtype) := by ext; simp [s,orbitSum,resChar,LinearChar.toFunC]; congr 2
    rw [hs,charInner_sum_left]
    apply Finset.sum_eq_zero
    intro τ _
    change charInner _ (LinearChar.toFunC (1 : LinearChar U)) = _
    rw [linearChar_orth,ite_eq_right (hne τ)]
  let := Fintype.ofFinite (IrChar U)
  let k := ∑ i : IrChar U, coeffZ δ i * coeffZ (trivChar U) i
  have hk : charInner δ (trivChar U) = (k:ℂ) := pair_dot_coords characterTableLaws hδ (trivChar_mem_charRing _)
  have hunit : charInner (trivChar U) (trivChar U) = 1 := by
    change charInner (LinearChar.toFunC (1 : LinearChar U)) (LinearChar.toFunC (1 : LinearChar U)) = _
    simpa using linearChar_orth (1 : LinearChar U) 1
  rw [heq,charInner_add_left,charInner_smul_left,charInner_smul_left,hunit,hk,mul_one] at hpair
  have hdeg : ∃ t : ℤ, δ 1 = (t:ℂ) := by
    let F (f : U → ℂ) (hf : f ∈ charRing U) : ∃ t : ℤ, f 1 = (t:ℂ) := by
      rw [charRing_eq_closure_linearChar_of_comm] at hf
      induction hf using AddSubgroup.closure_induction with
      | mem _ h => obtain ⟨ξ,rfl⟩ := h; exact ⟨1,by simp [LinearChar.toFunC]⟩
      | zero => exact ⟨0,by simp⟩
      | add a b _ _ ha hb => obtain ⟨u,hu⟩ := ha; obtain ⟨v,hv⟩ := hb; exact ⟨u+v,by simp [hu,hv]⟩
      | neg a _ ha => obtain ⟨u,hu⟩ := ha; exact ⟨-u,by simp [hu]⟩
  
    exact F δ hδ
  obtain ⟨t,ht⟩ := hdeg
  have h0 := congrFun heq 1
  change s 1 = (c:ℂ)*1 + (p:ℂ)*δ 1 at h0
  have hs : s 1 = (Nat.card O:ℂ) := by simp [s,orbitSum,LinearChar.toFunC,Nat.card_eq_fintype_card,O]
  rw [hs,ht,mul_one] at h0
  apply normalizer_orbit_unit P μ
  exact_mod_cast (show (p:ℤ) ∣ (Nat.card O:ℤ) from ⟨t-k,by exact_mod_cast (by linear_combination h0 + hpair :
    (Nat.card O:ℂ) = p*((t:ℂ)-k))⟩)

open MvPolynomial

private def gridEquiv {d : ℕ} (e : P ≃* PlaneSpace p d) : (Fin d → ZMod p) ≃ LinearChar P :=
  Multiplicative.ofAdd.trans (planeEquiv e).toEquiv

private abbrev gridIndicator {d : ℕ} (e : P ≃* PlaneSpace p d) (μ : LinearChar P)
    (v : Fin d → ZMod p) : ZMod p := if gridEquiv P e v ∈ orbitOf P μ then 1 else 0

omit [Finite G] in
private theorem gridIndicator_zero {d : ℕ} (e : P ≃* PlaneSpace p d) {μ : LinearChar P}
    (hμ : μ ≠ 1) : gridIndicator P e μ 0 = 0 := by
  apply ite_eq_right
  rintro ⟨w,hw⟩
  apply hμ
  apply w.val.injective
  change w.val μ = planeEquiv e 1 at hw
  simpa using hw

private theorem gridIndicator_mass {d : ℕ} (e : P ≃* PlaneSpace p d) (μ : LinearChar P) :
    (∑ v, gridIndicator P e μ v) = (Nat.card (orbitOf P μ) : ZMod p) := by
  classical
  let := Fintype.ofEquiv _ (gridEquiv P e)
  let := Fintype.ofFinite (orbitOf P μ)
  calc
    _ = ∑ ν : LinearChar P, (if ν ∈ orbitOf P μ then 1 else 0 : ZMod p) :=
      Fintype.sum_equiv (gridEquiv P e) _ _ (fun _ => rfl)
    _ = _ := by rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem orbit_polynomial [IsMulCommutative P] {d : ℕ} (e : P ≃* PlaneSpace p d)
    (hf : HasLocalConditionF G p) (hloc : HasLocalPropertyR G p) (μ : LinearChar P) :
    ∃ F : MvPolynomial (Fin d) (ZMod p), F.totalDegree ≤ p-1 ∧
      ∀ v, v ≠ 0 → eval v F = gridIndicator P e μ v := by
  obtain ⟨c,a,ha,b,hb,he⟩ := (local_iff_fusion P hf).mp hloc _ (orbitSum_in_fusion P μ)
  obtain ⟨t,F,hF,hv⟩ := rep_of_local e ⟨c,a,b,ha,hb,he⟩
  refine ⟨F,hF,fun v hn => ?_⟩
  obtain ⟨k,hk,he'⟩ := hv v
  rw [ite_eq_right hn,zero_add] at he'
  rw [orbitSum_coeff] at hk
  rw [← he']
  change (k : ZMod p) = if planeChar e v ∈ orbitOf P μ then 1 else 0
  split_ifs at hk ⊢ with h
  · have : k = 1 := by exact_mod_cast hk.symm
    simp [this]
  · have : k = 0 := by exact_mod_cast hk.symm
    simp [this]

private theorem orbit_square_at_zero {d : ℕ} (hd : 3 ≤ d) (e : P ≃* PlaneSpace p d)
    {μ : LinearChar P} (hμ : μ ≠ 1) {F : MvPolynomial (Fin d) (ZMod p)}
    (hF : F.totalDegree ≤ p-1) (hr : ∀ v, v ≠ 0 → eval v F = gridIndicator P e μ v) :
    eval 0 F ≠ 0 := by
  classical
  intro hz
  have h (v : Fin d → ZMod p) : eval v F * eval v F = gridIndicator P e μ v := by
    by_cases h : v = 0
    · subst v; rw [hz,gridIndicator_zero P e hμ,zero_mul]
    · rw [hr v h]; unfold gridIndicator; split <;> simp
  have hs := sum_eval_mul_eq_zero hd F F hF hF
  simp_rw [h] at hs
  rw [gridIndicator_mass] at hs
  exact normalizer_orbit_unit P μ ((ZMod.natCast_eq_zero_iff _ _).mp hs)

omit [Finite G] [Fact p.Prime] in
private theorem orbit_to_action {μ ν : LinearChar P} (h : ν ∈ orbitOf P μ) :
    ∃ n : normalizer (P : Set G), (fun x => μ (normalizerConjAction (P : Subgroup G) n x)) = ν := by
  obtain ⟨w,rfl⟩ := h
  obtain ⟨n,hn⟩ := w.prop
  refine ⟨n⁻¹,?_⟩
  change _ = ⇑(w.val μ)
  rw [← hn]
  rfl

private theorem high_rank_orbit [IsMulCommutative P] {d : ℕ} (hd : 3 ≤ d) (e : P ≃* PlaneSpace p d)
    (hf : HasLocalConditionF G p) (hloc : HasLocalPropertyR G p) :
    ActionTransitiveOnPuncturedDual (normalizerConjAction (P : Subgroup G)) := by
  classical
  intro μ ν hμ hν
  apply orbit_to_action
  by_contra hn
  obtain ⟨F,hF,hr⟩ := orbit_polynomial P e hf hloc μ
  obtain ⟨H,hH,hs⟩ := orbit_polynomial P e hf hloc ν
  have hsum := sum_eval_mul_eq_zero hd F H hF hH
  rw [Finset.sum_eq_single (0 : Fin d → ZMod p)] at hsum
  · exact (mul_ne_zero (orbit_square_at_zero P hd e hμ hF hr) (orbit_square_at_zero P hd e hν hH hs)) hsum
  · intro v _ hv
    rw [hr v hv,hs v hv]
    unfold gridIndicator
    split_ifs with h₁ h₂ <;> simp_all only [mul_zero,mul_one]
    exact False.elim (hn ((MulAction.orbit_eq_iff.mp ((MulAction.orbit_eq_iff.mpr h₂).symm.trans
      (MulAction.orbit_eq_iff.mpr h₁)))))
  · simp

private theorem scalar_difference {d : ℕ} (a : (ZMod p)ˣ) (F : MvPolynomial (Fin d) (ZMod p))
    (hF : F.totalDegree ≤ p-1) :
    ∃ D : MvPolynomial (Fin d) (ZMod p), D.totalDegree < p-1 ∧
      ∀ v, eval v D = eval (fun i => (a : ZMod p)*v i) F - eval v F := by
  classical
  let m (s : Fin d →₀ ℕ) := monomial s (((a : ZMod p)^s.degree-1)*F.coeff s)
  have hp := (Fact.out : p.Prime).two_le
  refine ⟨∑ s ∈ F.support, m s,?_,?_⟩
  · have h : (∑ s ∈ F.support, m s).totalDegree ≤ p-2 := by
      apply totalDegree_finsetSum_le
      intro s hs
      have ht : s.degree ≤ p-1 := (le_totalDegree hs).trans hF
      by_cases he : s.degree = p-1
      · simp [m, he, ZMod.pow_card_sub_one_eq_one a.ne_zero]
      · exact (totalDegree_monomial_le _ _).trans (by change s.degree ≤ p-2; omega)
    omega
  · intro v
    conv_rhs => rw [F.as_sum]
    simp only [map_sum,← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    simp only [m,eval_monomial,Finsupp.prod,mul_pow,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum,Finsupp.degree_apply]
    ring

omit [Finite G] in
private theorem gridEquiv_scale {d : ℕ} (e : P ≃* PlaneSpace p d) (a : (ZMod p)ˣ) (v : Fin d → ZMod p) :
    gridEquiv P e (fun i => (a : ZMod p)*v i) = (gridEquiv P e v)^a.val.val := by
  have h : (fun i => (a : ZMod p)*v i) = a.val.val • v := by ext i; simp [nsmul_eq_mul]
  rw [h]; exact (congrArg (planeEquiv e) (ofAdd_nsmul _ v)).trans (map_pow (planeEquiv e) _ _)

private theorem plane_orbit [IsMulCommutative P] (e : P ≃* PlaneSpace p 2)
    (hf : HasLocalConditionF G p) (hloc : HasLocalPropertyR G p) :
    ActionPuncturedLineStable p (normalizerConjAction (P : Subgroup G)) := by
  classical
  intro μ hμ a
  apply orbit_to_action (ν := μ^a.val.val)
  by_contra hn
  obtain ⟨F,hF,hr⟩ := orbit_polynomial P e hf hloc μ
  obtain ⟨D,hD,hv⟩ := scalar_difference a F hF
  have hsum := sum_eval_eq_zero_of_totalDegree_lt (D*F) (by
    have ht := totalDegree_mul D F
    omega)
  have hx (v : Fin 2 → ZMod p) : eval v (D*F) = -gridIndicator P e μ v := by
    rw [map_mul,hv]
    by_cases hz : v = 0
    · subst v; simp [gridIndicator_zero P e hμ]
    have hz' : (fun i => (a : ZMod p)*v i) ≠ 0 := by
      intro he; apply hz; ext i
      exact (mul_eq_zero.mp (congrFun he i)).resolve_left a.ne_zero
    rw [hr _ hz',hr v hz]
    unfold gridIndicator
    rw [gridEquiv_scale]
    by_cases h : gridEquiv P e v ∈ orbitOf P μ
    · have h' : (gridEquiv P e v)^a.val.val ∉ orbitOf P μ := by
        obtain ⟨w,hw⟩ := h
        rintro ⟨u,hu⟩
        apply hn
        refine ⟨w⁻¹*u,?_⟩
        change (w.val)⁻¹ (u.val μ) = _
        change u.val μ = _ at hu
        rw [hu,← hw]
        change w.val.symm ((w.val μ)^_) = _
        exact (congrArg w.val.symm (map_pow w.val μ a.val.val).symm).trans (w.val.symm_apply_apply _)
      simp [h,h']
    · simp [h]
  simp_rw [hx] at hsum
  rw [sum_neg_distrib,neg_eq_zero,gridIndicator_mass] at hsum
  exact normalizer_orbit_unit P μ ((ZMod.natCast_eq_zero_iff _ _).mp hsum)

private def linearMultiplicity {A : Type*} [Group A] [Finite A] (θ : A → ℂ) (μ : LinearChar A) : ℤ :=
  let := Fintype.ofFinite (IrChar A)
  ∑ i : IrChar A, coeffZ θ i * coeffZ μ.toFunC i

private theorem linearMultiplicity_spec {A : Type*} [Group A] [Finite A] {θ : A → ℂ} (hθ : θ ∈ charRing A)
    (μ : LinearChar A) : charInner θ μ.toFunC = (linearMultiplicity θ μ : ℂ) := by
  let := Fintype.ofFinite (IrChar A)
  exact pair_dot_coords characterTableLaws hθ (linearChar_mem_charRing _)

omit [Fact p.Prime] in
private theorem fusion_mult_eq {θ : P → ℂ} (ht : θ ∈ fusionLattice P) {μ ν : LinearChar P}
    (hn : ∃ n : normalizer (P : Set G), (fun x => μ (normalizerConjAction (P : Subgroup G) n x)) = ν) :
    linearMultiplicity θ μ = linearMultiplicity θ ν := by
  classical
  let := Fintype.ofFinite P
  obtain ⟨n,he⟩ := hn
  let j := normalizerConjAction (P : Subgroup G) n
  have hinv (x : P) : θ (j x) = θ x := (ht.2 x (j x) n.val rfl).symm
  have hsum := Fintype.sum_equiv j.toEquiv (fun x : P => θ x * ν.toFunC x⁻¹)
    (fun x => θ x * μ.toFunC x⁻¹) (fun x => by
      change θ x * (ν x⁻¹ : ℂ) = θ (j x) * (μ ((j x)⁻¹) : ℂ)
      rw [hinv,← j.map_inv,← congrFun he x⁻¹])
  have h : charInner θ μ.toFunC = charInner θ ν.toFunC := congrArg ((Nat.card P : ℂ)⁻¹ * ·) hsum.symm
  rw [linearMultiplicity_spec ht.1,linearMultiplicity_spec ht.1] at h
  exact_mod_cast h

private theorem perm_coeff {A : Type*} [Group A] [Finite A] (K : Subgroup A) (ν : LinearChar A) :
    charInner (indChar K (trivChar K)) ν.toFunC = if K ≤ ν.ker then 1 else 0 := by
  rw [charInner_indChar_left _ _ (charRing_conj (linearChar_mem_charRing _))]
  change charInner (LinearChar.toFunC (1 : LinearChar K)) (LinearChar.toFunC (ν.comp K.subtype)) = _
  rw [linearChar_orth]
  congr 1
  apply propext
  constructor
  · intro h x hx; exact (DFunLike.congr_fun h (⟨x,hx⟩ : K)).symm
  · intro h; exact MonoidHom.ext (fun x => (h x.prop).symm)

private theorem int_smul_cast {A : Type*} (b : ℤ) (f : A → ℂ) : b • f = (b : ℂ) • f := by
  ext; simp [zsmul_eq_mul]

private theorem adjust_principal {A : Type*} [Group A] [Finite A] [IsMulCommutative A]
    {θ α : A → ℂ} (ht : θ ∈ charRing A) (ha : α ∈ cyclicIndSubgroup A)
    (h : ∀ ν : LinearChar A, ν ≠ 1 → charInner θ ν.toFunC = charInner α ν.toFunC) :
    ∃ c : ℤ, θ = (c:ℂ) • trivChar A + α := by
  let δ := θ-α
  have hd : δ ∈ charRing A := sub_mem ht (cyclicIndSubgroup_le_charRing A ha)
  let c := linearMultiplicity δ 1
  let ψ := (c:ℂ) • trivChar A
  have hψ : ψ ∈ charRing A := by
    change (c:ℂ) • trivChar A ∈ _
    rw [← int_smul_cast]; exact (charRing A).zsmul_mem (trivChar_mem_charRing A) c
  have he : δ = ψ := by
    rw [classFunction_fourier_expansion (charRing_conj hd),classFunction_fourier_expansion (charRing_conj hψ)]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨ν,hν⟩ := isIrredChar_eq_linearChar_of_comm i.prop
    rw [hν]
    congr 1
    change charInner δ ν.toFunC = charInner ((c:ℂ) • LinearChar.toFunC (1 : LinearChar A)) ν.toFunC
    rw [charInner_smul_left,linearChar_orth]
    by_cases hn : ν = 1
    · subst ν; simpa [c] using linearMultiplicity_spec hd (1 : LinearChar A)
    · change charInner (θ-α) _ = _
      rw [charInner_sub_left,h _ hn,sub_self,ite_eq_right (Ne.symm hn),mul_zero]
  exact ⟨c,sub_eq_iff_eq_add.mp he⟩

omit [Fact p.Prime] in
private theorem transitive_fusion [IsMulCommutative P]
    (ha : ActionTransitiveOnPuncturedDual (normalizerConjAction (P : Subgroup G))) : HasFusionCondition P := by
  classical
  intro θ ht
  let K : Subgroup P := ⊥
  let b : ℤ := if h : ∃ μ : LinearChar P, μ ≠ 1 then linearMultiplicity θ h.choose else 0
  let α := b • indChar K (trivChar K)
  have hm : indChar K (trivChar K) ∈ cyclicIndSubgroup P :=
    AddSubgroup.subset_closure ⟨K,inferInstance,(1 : LinearChar K),rfl⟩
  have ha' : α ∈ cyclicIndSubgroup P := (cyclicIndSubgroup P).zsmul_mem hm b
  obtain ⟨c,hc⟩ := adjust_principal ht.1 ha' (fun ν hν => by
    have hex : ∃ μ : LinearChar P, μ ≠ 1 := ⟨ν,hν⟩
    have hb : b = linearMultiplicity θ ν := by
      rw [show b = linearMultiplicity θ hex.choose from dite_eq_left hex]
      exact fusion_mult_eq P ht (ha _ _ hex.choose_spec hν)
    change charInner θ ν.toFunC = charInner (b • _) _
    rw [int_smul_cast,charInner_smul_left,perm_coeff,ite_eq_left (bot_le : K ≤ ν.ker),
      mul_one,hb,linearMultiplicity_spec ht.1])
  exact ⟨c,α,ha',0,zero_mem _,by simpa using hc⟩

private theorem plane_kernel_index {A : Type*} [CommGroup A] [Finite A] {p : ℕ} [Fact p.Prime]
    (hpow : ∀ x : A, x^p = 1) {μ : LinearChar A} (hμ : μ ≠ 1) : μ.ker.index = p := by
  let : Finite μ.range := Finite.of_surjective μ.rangeRestrict μ.rangeRestrict_surjective
  let : IsCyclic μ.range := isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp μ.range.subtype)
    (Units.val_injective.comp Subtype.val_injective)
  have hd : μ.ker.index ∣ p := by
    rw [Subgroup.index_ker,← IsCyclic.exponent_eq_card]
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext; change (μ x)^p = 1
    rw [← map_pow,hpow,map_one]
  exact ((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left fun h =>
    hμ (MonoidHom.ker_eq_top_iff.mp ((Subgroup.index_eq_one).mp h))

private theorem same_kernel_power {A : Type*} [CommGroup A] [Finite A] {p : ℕ} [Fact p.Prime]
    (hpow : ∀ x : A, x^p = 1) {μ ν : LinearChar A} (hμ : μ ≠ 1) (hν : ν ≠ 1)
    (he : μ.ker = ν.ker) : ∃ a : (ZMod p)ˣ, μ^a.val.val = ν := by
  classical
  let Q := A ⧸ μ.ker
  let f : LinearChar Q := QuotientGroup.lift μ.ker μ le_rfl
  let g : LinearChar Q := QuotientGroup.lift μ.ker ν he.le
  have hf : f ≠ 1 := fun h => hμ (MonoidHom.ext (fun x => DFunLike.congr_fun h (QuotientGroup.mk x)))
  have hg : g ≠ 1 := fun h => hν (MonoidHom.ext (fun x => DFunLike.congr_fun h (QuotientGroup.mk x)))
  have : NeZero ((Monoid.exponent Q : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hcard : Nat.card (LinearChar Q) = p :=
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q ℂ).trans (plane_kernel_index hpow hμ)
  obtain ⟨k,hk⟩ := mem_powers_of_prime_card (g' := g) hcard hf
  have hk' : f^(k % p) = g := by
    rw [← hcard]; exact (pow_mod_natCard f k).trans hk
  have hn : (k : ZMod p) ≠ 0 := by
    intro hz; have he := congrArg ZMod.val hz
    simp only [ZMod.val_natCast,ZMod.val_zero] at he
    exact hg (hk'.symm.trans ((congrArg (fun t : ℕ => f^t) he).trans (pow_zero f)))
  refine ⟨Units.mk0 (k : ZMod p) hn,MonoidHom.ext (fun x => ?_)⟩
  change (μ x)^(k : ZMod p).val = ν x
  rw [ZMod.val_natCast]
  exact DFunLike.congr_fun hk' (QuotientGroup.mk x)

private theorem plane_fusion [IsMulCommutative P] (e : P ≃* PlaneSpace p 2)
    (hs : ActionPuncturedLineStable p (normalizerConjAction (P : Subgroup G))) : HasFusionCondition P := by
  classical
  let : CommGroup P := { (inferInstance : Group P) with mul_comm := (inferInstance : IsMulCommutative P).is_comm.comm }
  have hp := (Fact.out : p.Prime)
  have hpow (x : P) : x^p = 1 := by
    apply e.injective; rw [map_pow,map_one]
    apply Multiplicative.toAdd.injective
    change p • (e x).toAdd = 0
    ext i; simp [nsmul_eq_mul]
  have hc {μ : LinearChar P} (hn : μ ≠ 1) : Nat.card μ.ker = p := by
    have h := μ.ker.index_mul_card
    rw [plane_kernel_index hpow hn, elementary_card e,pow_two] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  let L := {K : Subgroup P // ∃ μ : LinearChar P, μ ≠ 1 ∧ μ.ker = K}
  let := Fintype.ofFinite L
  let mu (l : L) : LinearChar P := l.property.choose
  have hmu (l : L) : mu l ≠ 1 ∧ (mu l).ker = l.val := l.property.choose_spec
  intro θ ht
  let b (l : L) := linearMultiplicity θ (mu l)
  let t (l : L) := b l • indChar l.val (trivChar l.val)
  let α := ∑ l : L, t l
  have ha : α ∈ cyclicIndSubgroup P := by
    apply sum_mem; intro l _
    apply (cyclicIndSubgroup P).zsmul_mem
    apply AddSubgroup.subset_closure
    have hcyc : IsCyclic l.val := isCyclic_of_prime_card (p := p) (by rw [← (hmu l).2]; exact hc (hmu l).1)
    exact ⟨l.val,hcyc,(1 : LinearChar l.val),rfl⟩
  obtain ⟨c,hc'⟩ := adjust_principal ht.1 ha (fun ν hn => by
    let m : L := ⟨ν.ker,ν,hn,rfl⟩
    have hinner (l : L) : charInner (t l) ν.toFunC = if l = m then (b l : ℂ) else 0 := by
      have hle : l.val ≤ ν.ker ↔ l = m := by
        refine ⟨fun h => Subtype.ext (Subgroup.eq_of_le_of_card_ge h ?_),fun he => he ▸ le_rfl⟩
        rw [hc hn,← (hmu l).2,hc (hmu l).1]
      change charInner (b l • indChar l.val (trivChar l.val)) ν.toFunC = _
      rw [int_smul_cast,charInner_smul_left,perm_coeff,hle]
      split <;> simp
    change charInner θ ν.toFunC = charInner (∑ l : L, t l) ν.toFunC
    rw [charInner_sum_left]
    simp_rw [hinner]
    rw [Finset.sum_eq_single m (fun l _ hl => ite_eq_right hl) (by simp),ite_eq_left rfl]
    rw [linearMultiplicity_spec ht.1]
    congr 1
    obtain ⟨a,ha⟩ := same_kernel_power hpow (hmu m).1 hn (hmu m).2
    obtain ⟨n,he⟩ := hs (mu m) (hmu m).1 a
    exact (fusion_mult_eq P ht ⟨n,he.trans (congrArg DFunLike.coe ha)⟩).symm)
  exact ⟨c,α,ha,0,zero_mem _,by simpa using hc'⟩

theorem lem_2_6_abelian_proved {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (P : Sylow p G) :
    (IsMulCommutative P →
      ∀ (x y : P) (g : G), g * x.1 * g⁻¹ = y.1 →
        ∃ n : Subgroup.normalizer (P : Set G), n.1 * x.1 * n.1⁻¹ = y.1) ∧
    ((∀ (x y : P) (g : G), g * x.1 * g⁻¹ = y.1 →
        ∃ n : Subgroup.normalizer (P : Set G), n.1 * x.1 * n.1⁻¹ = y.1) →
      ∀ θ ∈ charRing P,
        (∀ (n : Subgroup.normalizer (P : Set G)) (x : P),
          θ (conjInSubgroup (P : Subgroup G) n x) = θ x) →
        θ ∈ fusionLattice P) ∧
    (IsMulCommutative P → HasLocalConditionF G p →
      (HasLocalPropertyR G p ↔
        IsCyclic P ∨
        (Nonempty (P ≃* Multiplicative (Fin 2 → ZMod p)) ∧
          ActionPuncturedLineStable p (normalizerConjAction (P : Subgroup G))) ∨
        (∃ f : ℕ, 3 ≤ f ∧ Nonempty (P ≃* Multiplicative (Fin f → ZMod p)) ∧
          ActionTransitiveOnPuncturedDual (normalizerConjAction (P : Subgroup G))))) := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨fun _ => abelian_controls_fusion P,fun h θ ht => fusion_of_normalizer_invariant P h ht,?_⟩
  intro hab hf
  let : CommGroup P := { (inferInstance : Group P) with mul_comm := hab.is_comm.comm }
  constructor
  · intro hl
    by_cases hn : IsCyclic P
    · exact Or.inl hn
    obtain ⟨d,⟨e⟩⟩ := elementary_coordinates P (elementary_of_local_abelian P hn hf hl)
    have hd : 2 ≤ d := by
      by_contra! h
      apply hn
      apply isCyclic_of_card_dvd_prime (p := p)
      rw [elementary_card e]; interval_cases d <;> simp
    by_cases h2 : d = 2
    · subst d; exact Or.inr (Or.inl ⟨⟨e⟩,plane_orbit P e hf hl⟩)
    · exact Or.inr (Or.inr ⟨d,by omega,⟨e⟩,high_rank_orbit P (by omega) e hf hl⟩)
  · rintro (h | ⟨⟨e⟩,hs⟩ | ⟨_,_,_,hs⟩)
    · intro χ hχ
      obtain ⟨α,ha,β,hβ,he⟩ := hasLocalFullCyclicInd_of_isCyclic_sylow hp P h χ hχ
      exact ⟨0,α,ha,β,hβ,by simpa using he⟩
    · exact (local_iff_fusion P hf).mpr (plane_fusion P e hs)
    · exact (local_iff_fusion P hf).mpr (transitive_fusion P hs)

end NormalizerOrbits

end Rukolaine.Proofs
