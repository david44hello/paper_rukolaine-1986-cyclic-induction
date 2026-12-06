/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.ConditionF
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.Perm.Centralizer
public import Rukolaine.Proofs.TausskyTheorem

@[expose] public section
noncomputable section
open scoped Classical MatrixGroups
open Equiv Subgroup
namespace Rukolaine.Proofs

private lemma necessary_F {G : Type*} [Group G] [Finite G] (h : HasPropertyR G) : HasConditionF G :=
  hasConditionF_iff_local.mpr fun p hp hd => hasLocalConditionF_of_hasLocalPropertyR hp
    (lem_2_1_basics_proved.2.2.mp h p hp hd)

/-- On disjoint blocks, even permutations give even permutations of the union. -/
private def altSum (A B : Type*) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    alternatingGroup A × alternatingGroup B →* alternatingGroup (A ⊕ B) :=
  let h := (Perm.sumCongrHom A B).comp ((alternatingGroup A).subtype.prodMap (alternatingGroup B).subtype)
  h.codRestrict _ (fun x => by change Perm.sign (x.1.val.sumCongr x.2.val) = 1
                               rw [Perm.sign_sumCongr,x.1.prop,x.2.prop,one_mul])
private lemma altSum_inj (A B : Type*) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    Function.Injective (altSum A B) := by
  intro x y he
  have hh := Perm.sumCongrHom_injective (congrArg Subtype.val he)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))

private abbrev Klein := alternatingGroup.kleinFour (Fin 4)
private abbrev Three := alternatingGroup (Fin 3)
private def mixedIntoSeven : Klein × Three →* alternatingGroup (Fin 7) :=
  finSumFinEquiv.altCongrHom.toMonoidHom.comp <|
    (altSum (Fin 4) (Fin 3)).comp (Klein.subtype.prodMap (MonoidHom.id Three))

private lemma mixedIntoSeven_inj : Function.Injective mixedIntoSeven := by
  apply finSumFinEquiv.altCongrHom.injective.comp
  apply (altSum_inj (Fin 4) (Fin 3)).comp
  intro x y h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (show x.2 = y.2 from congrArg (fun z : alternatingGroup (Fin 4) × Three => z.2) h)

private def altInclude (n : ℕ) (h : 7 ≤ n) : alternatingGroup (Fin 7) →* alternatingGroup (Fin n) :=
  let e : Fin 7 ⊕ Fin (n-7) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  e.altCongrHom.toMonoidHom.comp <| (altSum _ _).comp (MonoidHom.inl _ _)

private lemma altInclude_inj (n : ℕ) (h : 7 ≤ n) : Function.Injective (altInclude n h) := by
  let e : Fin 7 ⊕ Fin (n-7) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  exact e.altCongrHom.injective.comp ((altSum_inj _ _).comp (fun _ _ he => congrArg Prod.fst he))

private theorem mixed_excludes_R {G : Type*} [Group G] [Finite G]
    (f : Klein × Three →* G) (hf : Function.Injective f) : ¬ HasPropertyR G := by
  intro h
  have : IsKleinFour Klein := alternatingGroup.kleinFour_isKleinFour (by simp)
  have h3 : Nat.card Three = 3 := by rw [show Nat.card Three = (Nat.card (Fin 3)).factorial / 2 from nat_card_alternatingGroup,Nat.card_fin]; decide
  have h2 : IsPGroup 2 Klein := IsPGroup.of_card (n := 2) (by simp)
  have h3' : IsPGroup 3 Three := IsPGroup.of_card (n := 1) (by simpa using h3)
  have := h2.isNilpotent
  have := h3'.isNilpotent
  let e := MonoidHom.ofInjective hf
  have hr : Nat.card f.range = 12 := by rw [← Nat.card_congr e.toEquiv,Nat.card_prod,h3,IsKleinFour.card_four]
  have hc := necessary_F h f.range (Group.nilpotent_of_surjective e.toMonoidHom e.surjective)
    ⟨2,3,Nat.prime_two,Nat.prime_three,by decide,by rw [hr]; decide,by rw [hr]; decide⟩
  have : IsCyclic (Klein × Three) := isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  have : IsCyclic Klein := isCyclic_of_surjective (MonoidHom.fst Klein Three) Prod.fst_surjective
  exact IsKleinFour.not_isCyclic this

theorem alternating_symmetric_exclusion {n : ℕ} (h : 7 ≤ n) :
    ¬ HasPropertyR (alternatingGroup (Fin n)) ∧ ¬ HasPropertyR (Perm (Fin n)) := by
  let f := (altInclude n h).comp mixedIntoSeven
  have hf : Function.Injective f := (altInclude_inj n h).comp mixedIntoSeven_inj
  exact ⟨mixed_excludes_R f hf,mixed_excludes_R ((alternatingGroup _).subtype.comp f)
    (Subtype.val_injective.comp hf)⟩

/-- In odd characteristic the degree-two projective special linear group has strictly
smaller order than the projective general linear group. -/
theorem psl2_card_lt_pgl2 (K : Type*) [Field K] [Finite K] (hne : (-1 : K) ≠ 1) :
    Nat.card (PSL(2,K)) < Nat.card (PGL(2,K)) := by
  classical
  let φ := Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)
  have hi : Function.Injective φ := Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  have hm := Nat.card_le_card_of_injective φ hi
  by_contra! hc
  have hb := (Nat.bijective_iff_injective_and_card φ).mpr ⟨hi,le_antisymm hm hc⟩
  have hs := Matrix.ProjectiveSpecialLinearGroup.toPGL_surj_iff.mp hb.surjective
  let sq : Kˣ → Kˣ := fun x => x^2
  have hsq : Function.Surjective sq := fun r => by simpa [sq] using hs r
  have hinj := (Finite.injective_iff_surjective (f := sq)).mpr hsq
  have he : (-1 : Kˣ) = 1 := hinj (show (-1 : Kˣ)^2 = 1^2 by simp)
  exact hne (congrArg Units.val he)

private abbrev pslSub (p f : ℕ) [Fact p.Prime] [NeZero f] : Subgroup (PGammaL2 p f (NeZero.ne f)) :=
  (SemidirectProduct.inl.comp Matrix.ProjectiveSpecialLinearGroup.toPGL).range
private abbrev pglSub (p f : ℕ) [Fact p.Prime] [NeZero f] : Subgroup (PGammaL2 p f (NeZero.ne f)) :=
  SemidirectProduct.inl.range

private def pslSubEquiv (p f : ℕ) [Fact p.Prime] [NeZero f] :
    PSL(2,GaloisField p f) ≃* pslSub p f :=
  MonoidHom.ofInjective (SemidirectProduct.inl_injective.comp Matrix.ProjectiveSpecialLinearGroup.toPGL_injective)
private def pglSubEquiv (p f : ℕ) [Fact p.Prime] [NeZero f] :
    PGL(2,GaloisField p f) ≃* pglSub p f := MonoidHom.ofInjective SemidirectProduct.inl_injective


private theorem even_image_of_simple {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {n : ℕ} (h : 2 < Nat.card G) (f : G →* Perm (Fin n)) :
    ∀ x : G, f x ∈ alternatingGroup (Fin n) := by
  let σ := Perm.sign.comp f
  have hh : σ.ker = ⊤ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal σ.ker).resolve_left fun hk => by
    have ht := Nat.card_le_card_of_injective σ ((MonoidHom.ker_eq_bot_iff σ).mp hk)
    have hu : Nat.card ℤˣ = 2 := by simp [Nat.card_eq_fintype_card]
    omega
  exact fun x => hh.ge (Subgroup.mem_top x)

private theorem simple_of_faithful_degree {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {n : ℕ} (h : 2 < Nat.card G) (hc : Nat.card G = Nat.card (alternatingGroup (Fin n)))
    (f : G →* Perm (Fin n)) (hf : Function.Injective f) : Nonempty (alternatingGroup (Fin n) ≃* G) := by
  let φ := f.codRestrict (alternatingGroup (Fin n)) (even_image_of_simple h f)
  have hi : Function.Injective φ := fun _ _ he => hf (congrArg Subtype.val he)
  exact ⟨(MulEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card φ).mpr ⟨hi,hc⟩)).symm⟩

private theorem psl2_card_times_roots (K : Type*) [Field K] [Finite K] :
    Nat.card (PSL(2,K)) * Nat.card (rootsOfUnity 2 K) =
    ((Nat.card K^2 - 1) * (Nat.card K^2-Nat.card K))/(Nat.card K-1) := by
  let := Fintype.ofFinite K
  let Z := center SL(2,K)
  have hc : Nat.card Z = Nat.card (rootsOfUnity 2 K) := by
    simpa using Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (R := K) (0 : Fin 2)).toEquiv
  rw [← hc]
  change Z.index * Nat.card Z = _
  rw [Z.index_mul_card, Matrix.card_SL_field]
  simp [Fin.prod_univ_two,Nat.card_eq_fintype_card]

private theorem roots_two_char_two (K : Type*) [Field K] [CharP K 2] :
    Nat.card (rootsOfUnity 2 K) = 1 := by
  have h : Subsingleton (rootsOfUnity 2 K) := by
    apply subsingleton_of_forall_eq 1
    intro x
    apply Subtype.ext; apply Units.ext
    have hh : (x.val.val)^2 = 1 := by
      exact (Units.val_pow_eq_pow_val ..).symm.trans (congrArg Units.val ((mem_rootsOfUnity _ _).mp x.prop))
    rcases sq_eq_one_iff.mp hh with z | z
    · exact z
    · exact z.trans (show (-1:K) = 1 from CharTwo.neg_one_eq_one)
  exact Nat.card_eq_one_iff_unique.mpr ⟨h,inferInstance⟩

theorem alternatingFive_psl_four : Nonempty (alternatingGroup (Fin 5) ≃* PSL(2,GaloisField 2 2)) := by
  let K := GaloisField 2 2
  have hq : Nat.card K = 4 := GaloisField.card 2 2 (by decide)
  have hc : Nat.card (PSL(2,K)) = 60 := by
    have h := psl2_card_times_roots K
    rw [roots_two_char_two,mul_one,hq] at h; exact h
  have : IsSimpleGroup (PSL(2,K)) := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by omega)
  let X := Projectivization K (Fin 2 → K)
  let e : X ≃ Fin 5 := Finite.equivFinOfCardEq (by
    rw [show Nat.card X = Nat.card K + 1 from Projectivization.card_of_finrank_two _ _ (by simp),hq])
  let f := e.permCongrHom.toMonoidHom.comp (Projectivization.PSLAction.toPermHom (K := K) (ι := Fin 2))
  apply simple_of_faithful_degree (by omega : 2 < Nat.card (PSL(2,K))) _ f
    (e.permCongrHom.injective.comp Matrix.ProjectiveSpecialLinearGroup.toPermHom_injective)
  rw [hc,nat_card_alternatingGroup,Nat.card_fin]; decide


private theorem example_27_of_criterion
    (h : ∀ (G : Subgroup (PGammaL2 3 3 (by decide))),
      (∀ x : PSL(2,GaloisField 3 3), SemidirectProduct.inl (Matrix.ProjectiveSpecialLinearGroup.toPGL x) ∈ G) →
      (HasPropertyR G ↔ Nonempty (G ≃* PGL(2,GaloisField 3 3)))) :
    HasPropertyR (PGL(2,GaloisField 3 3)) ∧ ¬ HasPropertyR (PSL(2,GaloisField 3 3)) := by
  let K := GaloisField 3 3
  let e := pglSubEquiv 3 3
  let j := pslSubEquiv 3 3
  have hgl := (h _ (fun x => ⟨_,rfl⟩) : HasPropertyR (pglSub 3 3) ↔ _)
  have hsl := (h _ (fun x => ⟨x,rfl⟩) : HasPropertyR (pslSub 3 3) ↔ _)
  refine ⟨hasPropertyR_of_mulEquiv e (hgl.mpr ⟨e.symm⟩),fun hl => ?_⟩
  obtain ⟨v⟩ := hsl.mp (hasPropertyR_of_mulEquiv j.symm hl)
  have hc := Nat.card_congr (j.trans v).toEquiv
  have hn : (-1 : K) ≠ 1 := by
    intro he
    apply (by decide : (-1 : ZMod 3) ≠ 1)
    apply (algebraMap (ZMod 3) K).injective
    simpa using he
  exact (psl2_card_lt_pgl2 K hn).ne hc


private abbrev Bit := Multiplicative (ZMod 2)
private abbrev D := DihedralGroup 4
private def squarePerm : D →* Perm (ZMod 4) where
  toFun a := match a with
    | .r i => Equiv.addLeft i
    | .sr i => (Equiv.addLeft i).trans (Equiv.neg _)
  map_one' := by ext x; change 0+x = x; simp
  map_mul' := by
    rintro (a|a) (b|b) <;> ext x <;> simp [Equiv.Perm.mul_apply] <;> abel

private theorem squarePerm_inj : Function.Injective squarePerm := by
  apply (injective_iff_map_eq_one squarePerm).mpr
  rintro (i|i) h
  · have hh := Equiv.congr_fun h 0; change i+0 = 0 at hh
    rw [add_zero] at hh; subst i; rfl
  · have hh := Equiv.congr_fun h 0; change -(i+0) = 0 at hh
    simp only [add_zero,neg_eq_zero] at hh
    subst i; have h1 := Equiv.congr_fun h 1
    change -(0+1 : ZMod 4) = 1 at h1
    exact False.elim ((by decide : -(0+1 : ZMod 4) ≠ 1) h1)

private def sylSixModel : D × Bit →* Perm (Fin 6) :=
  let e : ZMod 4 ⊕ Bit ≃ Fin 6 := Finite.equivFinOfCardEq (by change Nat.card (ZMod 4 ⊕ ZMod 2) = 6; simp)
  e.permCongrHom.toMonoidHom.comp ((Perm.sumCongrHom _ _).comp (squarePerm.prodMap (MulAction.toPermHom Bit Bit)))

private theorem sylSixModel_inj : Function.Injective sylSixModel := by
  let e : ZMod 4 ⊕ Bit ≃ Fin 6 := Finite.equivFinOfCardEq (by change Nat.card (ZMod 4 ⊕ ZMod 2) = 6; simp)
  apply e.permCongrHom.injective.comp
  apply Perm.sumCongrHom_injective.comp
  intro x y h
  apply Prod.ext
  · exact squarePerm_inj (congrArg Prod.fst h)
  · exact (MulAction.toPerm_injective (β := Bit)) (congrArg (fun t : Perm (ZMod 4) × Perm Bit => t.2) h)

private def squareDeflate : D →* Bit × Bit where
  toFun a := match a with
    | .r i => (.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i),1)
    | .sr i => (.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i),.ofAdd 1)
  map_one' := rfl
  map_mul' := by
    rintro (a|a) (b|b) <;> apply Prod.ext <;> apply Multiplicative.toAdd.injective <;>
      simp [CharTwo.sub_eq_add,add_comm]; decide

private theorem squareDeflate_surj : Function.Surjective squareDeflate := by
  rintro ⟨a,b⟩
  have hb : b = 1 ∨ b = Multiplicative.ofAdd 1 := by
    have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    exact (h b.toAdd).imp (congrArg Multiplicative.ofAdd) (congrArg Multiplicative.ofAdd)
  let i : ZMod 4 := (a.toAdd.val : ℕ)
  have hi : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i = a.toAdd := by
    simp [i]
  rcases hb with rfl | rfl
  · exact ⟨.r i,Prod.ext (congrArg Multiplicative.ofAdd hi) rfl⟩
  · exact ⟨.sr i,Prod.ext (congrArg Multiplicative.ofAdd hi) rfl⟩

private abbrev E8 := (Bit × Bit) × Bit

private theorem frattini_cube {A : Type*} [Group A] [Finite A] (f : A →* E8) (hf : Function.Surjective f) :
    8 ∣ Nat.card (A ⧸ frattini A) := by
  let a := MonoidHom.fst Bit Bit
  let b := MonoidHom.snd Bit Bit
  let c := MonoidHom.fst (Bit × Bit) Bit
  let d := MonoidHom.snd (Bit × Bit) Bit
  have hK (g : A →* Bit) (hg : Function.Surjective g) : frattini A ≤ g.ker := by
    apply frattini_le_coatom; apply Subgroup.isCoatom_of_index_prime
    rw [Subgroup.index_ker,g.range_eq_top.mpr hg,Subgroup.card_top]
    change Nat.Prime (Nat.card (ZMod 2)); rw [Nat.card_zmod]; decide
  have hle : frattini A ≤ f.ker := by
    intro x hx
    apply Prod.ext
    · apply Prod.ext
      · exact hK ((a.comp c).comp f) (Prod.fst_surjective.comp (Prod.fst_surjective.comp hf)) hx
      · exact hK ((b.comp c).comp f) (Prod.snd_surjective.comp (Prod.fst_surjective.comp hf)) hx
    · exact hK (d.comp f) (Prod.snd_surjective.comp hf) hx
  have hi := Subgroup.index_dvd_of_le hle
  rw [Subgroup.index_ker,f.range_eq_top.mpr hf,Subgroup.card_top] at hi
  have he : Nat.card E8 = 8 := by simp [E8,Bit]
  exact he ▸ hi

theorem symmetric_six_exclusion : ¬ HasPropertyR (Perm (Fin 6)) := by
  classical
  let M := sylSixModel.range
  let e := MonoidHom.ofInjective sylSixModel_inj
  have hc : Nat.card M = 2^4 := by
    rw [← Nat.card_congr e.toEquiv,Nat.card_prod]
    norm_num [D,Bit,Nat.card_eq_fintype_card,DihedralGroup.card]
  have hi : M.index = 45 := by
    rw [M.index_eq_card_div,hc,Nat.card_perm,Nat.card_fin]; decide
  let P : Sylow 2 (Perm (Fin 6)) := (IsPGroup.of_card hc).toSylow (by rw [hi]; decide)
  let f : P →* E8 := (squareDeflate.prodMap (MonoidHom.id Bit)).comp e.symm.toMonoidHom
  have hf : Function.Surjective f := (Prod.map_surjective.mpr ⟨squareDeflate_surj,Function.surjective_id⟩).comp e.symm.surjective
  have hnc : ¬ IsCyclic P := by
    intro hc'
    have : IsCyclic E8 := isCyclic_of_surjective f hf
    have : IsCyclic (Bit × Bit) := isCyclic_of_surjective (MonoidHom.fst (Bit × Bit) Bit) Prod.fst_surjective
    have hi := IsCyclic.exponent_eq_card (α := Bit × Bit)
    norm_num [Bit,Monoid.exponent_prod,Monoid.exponent_multiplicative,Nat.card_prod] at hi
  intro hR
  have hl := lem_2_1_basics_proved.2.2.mp hR 2 Nat.prime_two (by rw [Nat.card_perm,Nat.card_fin]; decide)
  let s : ℤˣ ≃* Bit := mulEquivOfPrimeCardEq (p := 2) (by simp [Nat.card_eq_fintype_card]) (by simp [Bit])
  have hr := ((lem_2_5_small_support_proved 2 Nat.prime_two P hnc hl).2.2
    ⟨s.toMonoidHom.comp Perm.sign,s.surjective.comp (Perm.sign_surjective _)⟩).2
  have hh : 3 ≤ (Nat.card (P ⧸ frattini P)).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (show 2^3 ∣ _ from frattini_cube f hf)
  change (Nat.card (P ⧸ frattini P)).factorization 2 = 2 at hr
  omega


private theorem small_prime_divisor {p : ℕ} (hp : p.Prime) (hd : p ∣ 720) : p = 2 ∨ p = 3 ∨ p = 5 := by
  rw [show 720 = 2*2*2*2*3*3*5 by decide] at hd
  simp only [hp.dvd_mul,Nat.dvd_prime Nat.prime_two,Nat.dvd_prime Nat.prime_three,
    Nat.dvd_prime (by decide : Nat.Prime 5),hp.ne_one,false_or] at hd
  tauto

private theorem factorValue {p n k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h : p^k ∣ n) (h' : ¬ p^(k+1) ∣ n) : n.factorization p = k := by
  rw [hp.pow_dvd_iff_le_factorization hn] at h h'; omega

private theorem permSix_no_mixed_square (g : Perm (Fin 6)) {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hord : orderOf g = q) (hpq : p ≠ q) (hpdiv : p ∣ 720) :
    ¬ p^2 ∣ Nat.card (centralizer ({g} : Set (Perm (Fin 6)))) := by
  obtain ⟨k,hk⟩ := g.cycleType_prime_order (hord ▸ hq)
  rw [hord] at hk
  have hsum := g.sum_cycleType_le
  simp only [hk,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin] at hsum
  have hq6 : q ≤ 6 := by nlinarith
  have hk3 : k < 3 := by have := hq.two_le; nlinarith
  have hP := small_prime_divisor hp hpdiv
  have hcard : Nat.card (centralizer ({g} : Set (Perm (Fin 6)))) =
      (6-(k+1)*q).factorial * q^(k+1) * (k+1).factorial := by
    rw [Perm.nat_card_centralizer,hk]
    interval_cases k <;> interval_cases q <;> decide
  rw [hcard]
  have calcCases : ∀ q : Fin 7, ∀ k : Fin 3, ∀ p : Fin 6, q.val.Prime → p.val.Prime → p.val ≠ q.val →
      (k.val+1)*q.val ≤ 6 → ¬ p.val^2 ∣ (6-(k.val+1)*q.val).factorial*q.val^(k.val+1)*(k.val+1).factorial := by decide
  exact calcCases ⟨q,by omega⟩ ⟨k,hk3⟩ ⟨p,by omega⟩ hq hp hpq hsum

private theorem six_letter_condition {G : Type*} [Group G] [Finite G]
    (f : G →* Perm (Fin 6)) (hf : Function.Injective f) : HasConditionF G := by
  apply hasConditionF_iff_local.mpr
  intro p hp hpdiv g hg hcop Q
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd ((orderOf_eq_one_iff).not.mpr hg)
  let u := g^(orderOf g / q)
  have hu : orderOf u = q := orderOf_pow_orderOf_div (orderOf_pos g).ne' hdiv
  have hfu : orderOf (f u) = q := (orderOf_injective f hf u).trans hu
  have hpq : p ≠ q := fun he => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (he ▸ hdiv) (dvd_refl p))
  have hd : p ∣ 720 := by
    have h := hpdiv.trans (Subgroup.card_dvd_of_injective f hf)
    rwa [Nat.card_perm,Nat.card_fin] at h
  let j := f.comp ((centralizer ({g}:Set G)).subtype.comp (Q : Subgroup _).subtype)
  let i := j.codRestrict (centralizer ({f u}:Set _)) (fun x => by
    apply mem_centralizer_singleton_iff.mpr
    exact ((show Commute x.val.val g from mem_centralizer_singleton_iff.mp x.val.prop).pow_right _).map f)
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (Subtype.ext (hf (congrArg Subtype.val h)))
  obtain ⟨k,hk⟩ := Q.isPGroup'.exists_card_eq
  apply isCyclic_of_card_dvd_prime (p := p)
  rw [hk]
  have hk2 : k < 2 := by
    by_contra! hle
    exact permSix_no_mixed_square (f u) hq hp hfu hpq hd ((pow_dvd_pow p hle).trans
      (hk ▸ Subgroup.card_dvd_of_injective i hi))
  interval_cases k <;> simp

private theorem fusion_of_sylow_R {G : Type*} [Group G] [Finite G] {p : ℕ} (P : Sylow p G)
    (hR : HasPropertyR P) : HasFusionCondition P := by
  intro θ ht
  obtain ⟨c,hc⟩ := hR θ ht.1
  exact ⟨c,_,hc,0,zero_mem _,by simp⟩


private def permInclude {m n : ℕ} (h : m ≤ n) : Perm (Fin m) →* Perm (Fin n) :=
  let e := finSumFinEquiv (m := m) (n := n-m) |>.trans (finCongr (by omega : m+(n-m)=n))
  e.permCongrHom.toMonoidHom.comp <| (Perm.sumCongrHom _ _).comp (MonoidHom.inl _ _)

private theorem permInclude_inj {m n : ℕ} (h : m ≤ n) : Function.Injective (permInclude h) := by
  let e : Fin m ⊕ Fin (n-m) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  exact e.permCongrHom.injective.comp (Perm.sumCongrHom_injective.comp (fun _ _ he => congrArg Prod.fst he))

private def altBlock {m n : ℕ} (h : m ≤ n) : alternatingGroup (Fin m) →* alternatingGroup (Fin n) :=
  let e : Fin m ⊕ Fin (n-m) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  e.altCongrHom.toMonoidHom.comp <| (altSum _ _).comp (MonoidHom.inl _ _)
private theorem altBlock_inj {m n : ℕ} (h : m ≤ n) : Function.Injective (altBlock h) := by
  let e : Fin m ⊕ Fin (n-m) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  exact e.altCongrHom.injective.comp ((altSum_inj _ _).comp (fun _ _ he => congrArg Prod.fst he))

private def smallSylowEquiv {G A : Type*} [Group G] [Finite G] [Group A] [Finite A]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (f : A →* G) (hi : Function.Injective f)
    (hc : Nat.card A = Nat.card P) : A ≃* P := by
  let e := MonoidHom.ofInjective hi
  have hr : Nat.card f.range = p^(Nat.card G).factorization p :=
    (Nat.card_congr e.symm.toEquiv).trans (hc.trans P.card_eq_multiplicity)
  choose Q hQ using (IsPGroup.of_card hr).exists_le_sylow
  have hEQ : f.range = (Q : Subgroup G) := Subgroup.eq_of_le_of_card_ge hQ (by rw [hr,Q.card_eq_multiplicity])
  exact (e.trans (MulEquiv.subgroupCongr hEQ)).trans (Q.equiv P)

private theorem property_within_five {G : Type*} [Group G] [Finite G] (f : G →* Perm (Fin 5))
    (hi : Function.Injective f) (h₂ : ∀ P : Sylow 2 G, HasPropertyR P) : HasPropertyR G := by
  have hF := six_letter_condition ((permInclude (by decide : 5 ≤ 6)).comp f)
    ((permInclude_inj (by decide : 5 ≤ 6)).comp hi)
  apply lem_2_1_basics_proved.2.2.mpr
  intro p hp hd
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have hf := hasConditionF_iff_local.mp hF p hp hd
  by_cases he : p = 2
  · subst p; exact (local_iff_fusion P hf).mpr (fusion_of_sylow_R P (h₂ P))
  have hd' : Nat.card G ∣ 120 := by
    have h := Subgroup.card_dvd_of_injective f hi; rwa [Nat.card_perm,Nat.card_fin] at h
  have hmem := small_prime_divisor hp (hd.trans (hd'.trans (by decide : 120 ∣ 720)))
  have hle := (Nat.factorization_le_iff_dvd Nat.card_pos.ne' (by decide : 120 ≠ 0)).mpr hd' p
  have hval : (Nat.card G).factorization p ≤ 1 := by
    rcases hmem with h | rfl | rfl
    · contradiction
    · exact hle.trans (le_of_eq (factorValue (by decide) (by decide) (by decide) (by decide)))
    · exact hle.trans (le_of_eq (factorValue (by decide) (by decide) (by decide) (by decide)))
  have hcy : IsCyclic P := isCyclic_of_card_dvd_prime (p := p) (by
    rw [P.card_eq_multiplicity]; simpa only [pow_one] using pow_dvd_pow p hval)
  intro χ hχ
  obtain ⟨a,ha,b,hb,hχ'⟩ := hasLocalFullCyclicInd_of_isCyclic_sylow hp P hcy χ hχ
  exact ⟨0,a,ha,b,hb,by simpa using hχ'⟩

private def squareIntoFour : D →* Perm (Fin 4) :=
  (Finite.equivFinOfCardEq (Nat.card_zmod 4)).permCongrHom.toMonoidHom.comp squarePerm
private theorem squareIntoFour_inj : Function.Injective squareIntoFour :=
  (Finite.equivFinOfCardEq (Nat.card_zmod 4)).permCongrHom.injective.comp squarePerm_inj

private theorem symmetric_four_five {n : ℕ} (hn : n = 4 ∨ n = 5) (hD : HasPropertyR D) :
    HasPropertyR (Perm (Fin n)) := by
  have hm : 4 ≤ n := by omega
  let f := (permInclude hm).comp squareIntoFour
  apply property_within_five (permInclude (by omega : n ≤ 5)) (permInclude_inj _)
  intro P
  apply hasPropertyR_of_mulEquiv (smallSylowEquiv P f ((permInclude_inj hm).comp squareIntoFour_inj) ?_).symm hD
  rcases hn with rfl | rfl <;> rw [P.card_eq_multiplicity,Nat.card_perm,Nat.card_fin]
    <;> norm_num [D,Nat.card_eq_fintype_card,DihedralGroup.card] <;>
      rw [factorValue (k := 3) Nat.prime_two (by decide) (by decide) (by decide)] <;> decide

private theorem alternating_four_five {n : ℕ} (hn : n = 4 ∨ n = 5) :
    HasPropertyR (alternatingGroup (Fin n)) := by
  have h5 : n ≤ 5 := by omega
  let K := alternatingGroup.kleinFour (Fin 4)
  have : IsKleinFour K := alternatingGroup.kleinFour_isKleinFour (by simp)
  have : IsKleinFour (Multiplicative (Fin 2 → ZMod 2)) := {
    card_four := by change Nat.card (Fin 2 → ZMod 2) = _; simp
    exponent_two := by rw [Monoid.exponent_multiplicative,AddMonoid.exponent_pi]; simp [Finset.univ_fin2] }
  have hK := hasPropertyR_of_mulEquiv (IsKleinFour.nonempty_mulEquiv (G₁ := K)
    (G₂ := Multiplicative (Fin 2 → ZMod 2))).some example_C2sq_hasPropertyR_proved.1
  apply property_within_five ((permInclude h5).comp (alternatingGroup _).subtype)
    ((permInclude_inj h5).comp Subtype.val_injective)
  intro P
  let h4 : 4 ≤ n := by omega
  let f := (altBlock h4).comp K.subtype
  apply hasPropertyR_of_mulEquiv (smallSylowEquiv P f ((altBlock_inj h4).comp Subtype.val_injective) ?_).symm hK
  rcases hn with rfl | rfl <;> rw [IsKleinFour.card_four,P.card_eq_multiplicity,nat_card_alternatingGroup,Nat.card_fin,
    factorValue (k := 2) Nat.prime_two (by decide) (by decide) (by decide)] <;> decide


private abbrev F3 := ZMod 3
private abbrev U3 := Multiplicative F3
private abbrev Plane3 := Multiplicative (Fin 2 → F3)

private def pair3 : Plane3 ≃* U3 × U3 where
  toFun v := (.ofAdd (v.toAdd 0),.ofAdd (v.toAdd 1))
  invFun t := .ofAdd ![t.1.toAdd,t.2.toAdd]
  left_inv v := by apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
  right_inv t := rfl
  map_mul' _ _ := rfl

private def translate : U3 →* Perm F3 where
  toFun u := Equiv.addLeft u.toAdd
  map_one' := by ext; simp
  map_mul' u v := by ext x; change (u.toAdd+v.toAdd)+x = u.toAdd+(v.toAdd+x); rw [add_assoc]

private theorem translate_inj : Function.Injective translate := by
  intro a b h
  exact Multiplicative.toAdd.injective (by simpa [translate] using Equiv.congr_fun h 0)

private abbrev threeBlocks := F3 ⊕ F3
private def letters3 : threeBlocks ≃ Fin 6 := Finite.equivFinOfCardEq (by change Nat.card (F3 ⊕ F3) = 6; simp [F3])
private def transPair : Plane3 →* Perm threeBlocks :=
  (Perm.sumCongrHom _ _).comp ((translate.prodMap translate).comp pair3.toMonoidHom)

private theorem transPair_inj : Function.Injective transPair := by
  apply Perm.sumCongrHom_injective.comp
  intro x y h; apply pair3.injective
  exact Prod.ext (translate_inj (congrArg Prod.fst h)) (translate_inj (congrArg Prod.snd h))

private lemma cube3 (v : Plane3) : v^3 = 1 := by
  apply Multiplicative.toAdd.injective
  change 3 • v.toAdd = 0
  ext i; change (3 : ℕ) • (v.toAdd i) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self,zero_mul]

private def altTrans : Plane3 →* alternatingGroup threeBlocks :=
  transPair.codRestrict _ (fun v => by
    change Perm.sign (transPair v) = 1
    have h : (Perm.sign (transPair v))^3 = 1 := by rw [← map_pow,← map_pow,cube3,map_one,map_one]
    rcases Int.units_eq_one_or (Perm.sign (transPair v)) with h1|h1
    · exact h1
    · rw [h1] at h; exact False.elim ((by decide : (-1 : ℤˣ)^3 ≠ 1) h))
private def altTrans6 := letters3.altCongrHom.toMonoidHom.comp altTrans

private lemma altTrans6_inj : Function.Injective altTrans6 :=
  letters3.altCongrHom.injective.comp fun _ _ h => transPair_inj (congrArg Subtype.val h)

private def rev3 : alternatingGroup threeBlocks :=
  ⟨(Equiv.neg F3).sumCongr (Equiv.neg F3),by
    change Perm.sign ((Equiv.neg F3).sumCongr (Equiv.neg F3)) = 1
    rw [Perm.sign_sumCongr]
    rcases Int.units_eq_one_or (Perm.sign (Equiv.neg F3)) with h|h <;> simp [h]⟩

private theorem rev3_conj (v : Plane3) :
    rev3 * altTrans v * rev3⁻¹ = altTrans v⁻¹ := by
  apply Subtype.ext; apply Equiv.ext; rintro (x|x)
  · change Sum.inl (-((v.toAdd 0)+ -x)) = Sum.inl ((-(v.toAdd 0))+x)
    congr 1; abel
  · change Sum.inr (-((v.toAdd 1)+ -x)) = Sum.inr ((-(v.toAdd 1))+x)
    congr 1; abel

private theorem alternating_six_at_three : HasLocalPropertyR (alternatingGroup (Fin 6)) 3 := by
  classical
  let A := alternatingGroup (Fin 6)
  let j := altTrans6
  let H := j.range
  let e := MonoidHom.ofInjective altTrans6_inj
  have hc : Nat.card H = 9 := by rw [← Nat.card_congr e.toEquiv]; change Nat.card (Fin 2 → ZMod 3) = 9; simp
  have hA : Nat.card A = 360 := by rw [show Nat.card A = _ from nat_card_alternatingGroup,Nat.card_fin]; decide
  have hi : H.index = 40 := by rw [H.index_eq_card_div,hc,hA]
  let P : Sylow 3 A := (IsPGroup.of_card (n := 2) hc).toSylow (by rw [hi]; decide)
  have hF := hasConditionF_iff_local.mp (six_letter_condition A.subtype Subtype.val_injective) 3 Nat.prime_three (by rw [hA]; decide)
  have hcomm : IsMulCommutative P := ⟨⟨fun x y => by
    obtain ⟨u,rfl⟩ := e.surjective x; obtain ⟨v,rfl⟩ := e.surjective y
    exact (map_mul e u v).symm.trans ((congrArg e (mul_comm u v)).trans (map_mul e v u))⟩⟩
  apply ((lem_2_6_abelian_proved 3 Nat.prime_three P).2.2 hcomm hF).mpr
  refine Or.inr (Or.inl ⟨⟨e.symm⟩,?_⟩)
  let s := letters3.altCongrHom rev3
  have hcon (v : Plane3) : s*j v*s⁻¹ = j v⁻¹ := by
    change letters3.altCongrHom rev3 * letters3.altCongrHom (altTrans v) * (letters3.altCongrHom rev3)⁻¹ =
      letters3.altCongrHom (altTrans v⁻¹)
    rw [← map_inv,← map_mul,← map_mul,rev3_conj]
  have hs : s ∈ normalizer (P : Set A) := by
    apply mem_normalizer_iff.mpr
    intro x
    constructor
    · rintro ⟨v,rfl⟩; exact ⟨v⁻¹,(hcon v).symm⟩
    · rintro ⟨v,hv⟩; refine ⟨v⁻¹,?_⟩
      have he := hcon v⁻¹
      rw [inv_inv,hv] at he
      exact (MulAut.conj s).injective he
  intro μ _ k
  have hk : k.val.val = 1 ∨ k.val.val = 2 := by
    have hb := ZMod.val_lt (k.val)
    have hne : k.val.val ≠ 0 := fun h => k.ne_zero (by simpa using congrArg (fun n : ℕ => (n : ZMod 3)) h)
    omega
  rcases hk with hk|hk
  · exact ⟨1,by simp [hk]⟩
  · refine ⟨⟨s,hs⟩,?_⟩
    funext x; obtain ⟨v,rfl⟩ := e.surjective x
    have he : normalizerConjAction (P : Subgroup A) ⟨s,hs⟩ (e v) = e (v⁻¹) := Subtype.ext (hcon v)
    have hp3 : v^2 = v⁻¹ := by apply eq_inv_of_mul_eq_one_left; exact (pow_succ v 2).symm.trans (cube3 v)
    rw [he,← hp3,hk]
    exact (congrArg (fun x : P => μ x) (map_pow e v 2)).trans (map_pow μ (e v : P) 2)

private def signPair : Perm (Fin 4) →* alternatingGroup (Fin 4 ⊕ Fin 2) :=
  let s := Perm.sign (α := Fin 2)
  let e := MulEquiv.ofBijective s ((Nat.bijective_iff_surjective_and_card s).mpr
    ⟨Perm.sign_surjective _,by rw [Nat.card_perm,Nat.card_fin]; simp [Nat.card_eq_fintype_card]⟩)
  let j := (Perm.sumCongrHom _ _).comp ((MonoidHom.id _).prod (e.symm.toMonoidHom.comp Perm.sign))
  j.codRestrict _ (fun x => by
    change Perm.sign (x.sumCongr (e.symm (Perm.sign x))) = 1
    rw [Perm.sign_sumCongr,show Perm.sign (e.symm (Perm.sign x)) = Perm.sign x from e.apply_symm_apply _]
    rcases Int.units_eq_one_or (Perm.sign x) with h|h <;> simp [h])

private theorem signPair_inj : Function.Injective signPair := by
  intro x y h; exact congrArg Prod.fst (Perm.sumCongrHom_injective (congrArg Subtype.val h))

private theorem alternating_six_R (hD : HasPropertyR D) : HasPropertyR (alternatingGroup (Fin 6)) := by
  let A := alternatingGroup (Fin 6)
  have hc : Nat.card A = 360 := by rw [show Nat.card A = _ from nat_card_alternatingGroup,Nat.card_fin]; decide
  have hF := six_letter_condition A.subtype Subtype.val_injective
  apply lem_2_1_basics_proved.2.2.mpr
  intro p hp hd
  let : Fact p.Prime := ⟨hp⟩
  have hd' : p ∣ 720 := (hc ▸ hd).trans (by decide : 360 ∣ 720)
  rcases small_prime_divisor hp hd' with rfl|rfl|rfl
  · let P : Sylow 2 A := default
    let e : (Fin 4 ⊕ Fin 2) ≃ Fin 6 := finSumFinEquiv
    let f := e.altCongrHom.toMonoidHom.comp (signPair.comp squareIntoFour)
    have hi : Function.Injective f := e.altCongrHom.injective.comp (signPair_inj.comp squareIntoFour_inj)
    have hsize : Nat.card D = Nat.card P := by
      rw [P.card_eq_multiplicity,hc,factorValue (k := 3) Nat.prime_two (by decide) (by decide) (by decide)]
      norm_num [D,Nat.card_eq_fintype_card,DihedralGroup.card]
    exact (local_iff_fusion P (hasConditionF_iff_local.mp hF _ hp hd)).mpr (fusion_of_sylow_R P
      (hasPropertyR_of_mulEquiv (smallSylowEquiv P f hi hsize).symm hD))
  · exact alternating_six_at_three
  · let P : Sylow 5 A := default
    have hsize : Nat.card P = 5 := by
      rw [P.card_eq_multiplicity,hc,factorValue (k := 1) hp (by decide) (by decide) (by decide),pow_one]
    intro χ hχ
    obtain ⟨a,ha,b,hb,hh⟩ := hasLocalFullCyclicInd_of_isCyclic_sylow hp P (isCyclic_of_prime_card hsize) χ hχ
    exact ⟨0,a,ha,b,hb,by simpa using hh⟩


private lemma cyclic_property {G : Type*} [Group G] [Finite G] [IsCyclic G] : HasPropertyR G := by
  apply lem_2_1_basics_proved.2.2.mpr
  intro p hp _ χ hχ
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  obtain ⟨a,ha,b,hb,hh⟩ := hasLocalFullCyclicInd_of_isCyclic_sylow hp P inferInstance χ hχ
  exact ⟨0,a,ha,b,hb,by simpa using hh⟩

private theorem thresholds_of_dihedral (hD : HasPropertyR D) (n : ℕ) :
    (HasPropertyR (Perm (Fin n)) ↔ n ≤ 5) ∧ (HasPropertyR (alternatingGroup (Fin n)) ↔ n ≤ 6) := by
  have small (k : ℕ) (hk : k ≤ 2) : IsCyclic (Perm (Fin k)) := by
    apply isCyclic_of_card_dvd_prime (p := 2)
    rw [Nat.card_perm,Nat.card_fin]; interval_cases k <;> decide
  constructor
  · constructor
    · intro h; by_contra! hn
      rcases eq_or_lt_of_le (show 6 ≤ n by omega) with he|he
      · subst n; exact symmetric_six_exclusion h
      · exact (alternating_symmetric_exclusion he).2 h
    · intro hn
      by_cases hk : n ≤ 2
      · have := small n hk; exact cyclic_property
      by_cases h3 : n = 3
      · subst n; exact example_S3_hasPropertyR_proved.1
      exact symmetric_four_five (by omega) hD
  · constructor
    · intro h; by_contra! hn; exact (alternating_symmetric_exclusion hn).1 h
    · intro hn; by_cases hk : n ≤ 2
      · have := small n hk; exact cyclic_property
      by_cases h3 : n = 3
      · subst n
        have := isCyclic_of_prime_card (p := 3) (α := alternatingGroup (Fin 3))
          (by rw [nat_card_alternatingGroup,Nat.card_fin]; decide)
        exact cyclic_property
      by_cases h6 : n = 6
      · subst n; exact alternating_six_R hD
      exact alternating_four_five (by omega)


theorem rem_1_4_sn_an_thresholds_proved (n : ℕ) :
    (HasPropertyR (Perm (Fin n)) ↔ n ≤ 5) ∧ (HasPropertyR (alternatingGroup (Fin n)) ↔ n ≤ 6) :=
  thresholds_of_dihedral (hasPropertyR_dihedral_two_pow 3 (by decide)) n


section Translations
open Matrix
variable (K : Type*) [Field K]

private def upperSL : Multiplicative K →* SL(2,K) where
  toFun t := ⟨!![1,t.toAdd;0,1],by simp [det_fin_two]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' t s := by
    apply Subtype.ext
    change !![1,t.toAdd+s.toAdd;0,1] = !![1,t.toAdd;0,1]*!![1,s.toAdd;0,1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,add_comm]

private def upperPSL : Multiplicative K →* PSL(2,K) :=
  (QuotientGroup.mk' _).comp (upperSL K)
private def upperPGL : Multiplicative K →* PGL(2,K) :=
  Matrix.ProjectiveSpecialLinearGroup.toPGL.comp (upperPSL K)

private theorem projective_equal {a b : SL(2,K)}
    (h : (QuotientGroup.mk a : PSL(2,K)) = QuotientGroup.mk b) :
    ∃ u : Kˣ, ∀ i j, a.val i j * (u:K) = b.val i j := by
  have he := congrArg Matrix.ProjectiveSpecialLinearGroup.toPGL h
  obtain ⟨u,hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
  refine ⟨u,fun i j => ?_⟩
  have h' := congrArg (fun m : GL (Fin 2) K => m.val i j) hu
  simpa [Matrix.GeneralLinearGroup.coe_scalar,Matrix.mul_diagonal] using h'

private theorem upperPSL_injective : Function.Injective (upperPSL K) := by
  intro x y h
  obtain ⟨u,hu⟩ := projective_equal K h
  have ha := hu 0 0
  change 1 * (u:K) = 1 at ha
  have hb := hu 0 1
  change x.toAdd*(u:K) = y.toAdd at hb
  apply Multiplicative.toAdd.injective
  simpa [show (u:K) = 1 by simpa using ha] using hb

private theorem lower_left_zero (B : SL(2,K)) (t : K)
    (h : (QuotientGroup.mk B : PSL(2,K)) * upperPSL K (.ofAdd (1 : K)) *
        (QuotientGroup.mk B : PSL(2,K))⁻¹ = upperPSL K (.ofAdd t)) :
    B.val 1 0 = 0 := by
  let U := upperSL K
  have he : (QuotientGroup.mk (B*U (.ofAdd 1)) : PSL(2,K)) =
        QuotientGroup.mk (U (.ofAdd t)*B) := (mul_inv_eq_iff_eq_mul.mp h)
  obtain ⟨u,hu⟩ := projective_equal K he
  have l := hu 1 0; have r := hu 1 1
  change (B.val * !![(1 : K),1;0,1]) 1 0 * (u:K) = (!![1,t;0,1]*B.val) 1 0 at l
  change (B.val * !![(1 : K),1;0,1]) 1 1 * (u:K) = (!![1,t;0,1]*B.val) 1 1 at r
  simp [Matrix.mul_apply,Fin.sum_univ_two] at l r
  by_contra hn
  have h1 : (u:K) = 1 := mul_left_cancel₀ hn (l.trans (mul_one _).symm)
  rw [h1,mul_one] at r; exact hn (by linear_combination r)

private theorem upper_conjugation (B : SL(2,K)) (hc : B.val 1 0 = 0) (t : K) :
    (QuotientGroup.mk B : PSL(2,K)) * upperPSL K (.ofAdd t) * (QuotientGroup.mk B : PSL(2,K))⁻¹ =
      upperPSL K (.ofAdd ((B.val 0 0)^2*t)) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  suffices hm : B*upperSL K (.ofAdd t) = upperSL K (.ofAdd ((B.val 0 0)^2*t))*B from
    congrArg (QuotientGroup.mk (s := center SL(2,K))) hm
  have hd := B.prop; rw [Matrix.det_fin_two,hc,mul_zero,sub_zero] at hd
  have hmat : B.val * !![1,t;0,1] = !![1,(B.val 0 0)^2*t;0,1]*B.val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hc]
    linear_combination -(B.val 0 0*t)*hd
  exact Subtype.ext hmat

private def dilate (a : K) : Multiplicative K →* Multiplicative K where
  toFun t := .ofAdd (a*t.toAdd)
  map_one' := by apply Multiplicative.toAdd.injective; exact mul_zero a
  map_mul' x y := congrArg Multiplicative.ofAdd (mul_add a x.toAdd y.toAdd)

private theorem distinct_dilates (μ : LinearChar (Multiplicative K)) (hμ : μ ≠ 1) {a b : K}
    (h : ∀ t, μ (.ofAdd (a*t)) = μ (.ofAdd (b*t))) : a = b := by
  by_contra hn
  apply hμ; apply MonoidHom.ext; intro x
  let t := x.toAdd/(a-b)
  have h0 : (a-b)*t = x.toAdd := by dsimp [t]; field_simp [sub_ne_zero.mpr hn]
  have h1 := div_eq_one.mpr (h t)
  rw [← map_div] at h1
  change μ (.ofAdd (a*t-b*t)) = _ at h1
  rwa [← sub_mul,h0] at h1

private theorem psl_translation_orbits [Finite K] {p : ℕ} [Fact p.Prime] (P : Sylow p (PSL(2,K)))
    (hP : (P : Subgroup _) = (upperPSL K).range)
    (ha : ActionTransitiveOnPuncturedDual (normalizerConjAction (P : Subgroup (PSL(2,K))))) :
    ∀ b : Kˣ, ∃ a : K, a^2 = b.val := by
  classical
  let A := Multiplicative K
  let e : A ≃* P := (MonoidHom.ofInjective (upperPSL_injective K)).trans (MulEquiv.subgroupCongr hP.symm)
  have : NeZero ((Monoid.exponent A : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨μ,hμ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ
    (show Multiplicative.ofAdd (1 : K) ≠ 1 from fun h => one_ne_zero (congrArg Multiplicative.toAdd h))
  have hμ' : μ ≠ 1 := fun h => hμ (DFunLike.congr_fun h _)
  intro b
  let χ := μ.comp e.symm.toMonoidHom
  let ψ := (μ.comp (dilate K b.val)).comp e.symm.toMonoidHom
  have hχ : χ ≠ 1 := fun h => hμ (by simpa [χ] using DFunLike.congr_fun h (e (.ofAdd (1:K))))
  have hψ : ψ ≠ 1 := fun h => hμ (by simpa [ψ,dilate] using DFunLike.congr_fun h (e (.ofAdd (b.val⁻¹))))
  obtain ⟨n,hn⟩ := ha χ ψ hχ hψ
  obtain ⟨B,hB⟩ : ∃ B : SL(2,K), QuotientGroup.mk B = n.val := QuotientGroup.mk_surjective n.val
  have he (t : K) : (e (.ofAdd t)).val = upperPSL K (.ofAdd t) := rfl
  have hmem := (Subgroup.mem_normalizer_iff.mp n.prop (e (.ofAdd (1 : K))).val).mp (e (.ofAdd (1:K))).prop
  obtain ⟨z,hz⟩ := hP.le hmem
  have hlow := lower_left_zero K B z.toAdd (by rw [hB,← he]; exact hz.symm)
  refine ⟨B.val 0 0,distinct_dilates K μ hμ' (fun t => ?_)⟩
  have hg : normalizerConjAction (P : Subgroup (PSL(2,K))) n (e (.ofAdd t)) = e (.ofAdd ((B.val 0 0)^2*t)) := by
    apply Subtype.ext
    change n.val * (e (.ofAdd t)).val * n.val⁻¹ = _
    rw [he,he,← hB,upper_conjugation K B hlow]
  have hh := congrFun hn (e (.ofAdd t))
  change χ (normalizerConjAction (P : Subgroup (PSL(2,K))) n (e (.ofAdd t))) = ψ (e (.ofAdd t)) at hh
  rw [hg] at hh; simpa [χ,ψ,dilate] using hh


private theorem translation_sylow_index {p f : ℕ} [Fact p.Prime] (hf : f ≠ 0) :
    ¬ p ∣ (upperPSL (GaloisField p f)).range.index := by
  let L := GaloisField p f
  have hp := (Fact.out : p.Prime)
  let q := p^f
  have hq : Nat.card L = q := GaloisField.card p f hf
  have hq2 : 1 < q := Nat.one_lt_pow hf hp.one_lt
  let U := (upperPSL L).range
  have hu : Nat.card U = q := (Nat.card_congr (MonoidHom.ofInjective (upperPSL_injective L)).symm.toEquiv).trans hq
  have hz := psl2_card_times_roots L
  rw [hq,← U.index_mul_card,hu] at hz
  have ht : q^2-q = q*(q-1) := by rw [pow_two,Nat.mul_sub,mul_one]
  rw [ht,← Nat.mul_assoc,Nat.mul_div_cancel _ (by omega : 0 < q-1)] at hz
  have hc : U.index * Nat.card (rootsOfUnity 2 L) = q^2-1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q by omega)
    calc
      q * (U.index * Nat.card (rootsOfUnity 2 L)) = U.index*q*Nat.card (rootsOfUnity 2 L) := by ring
      _ = (q^2-1)*q := hz
      _ = _ := Nat.mul_comm _ _
  intro hd
  have hd' : p ∣ q^2-1 := hc ▸ (hd.trans (dvd_mul_right _ _))
  have ht' : p ∣ q^2 := (dvd_pow_self p hf).trans (dvd_pow_self q (by decide))
  exact hp.not_dvd_one (by
    have he := Nat.dvd_sub ht' hd'
    have : 1 ≤ q^2 := Nat.one_le_pow _ _ (by omega)
    simpa only [Nat.sub_sub_self this] using he)

theorem psl2_odd_high_degree_exclusion {p f : ℕ} [Fact p.Prime] [NeZero f] (ho : p ≠ 2) (hf : 3 ≤ f) :
    ¬ HasPropertyR (PSL(2,GaloisField p f)) := by
  classical
  let L := GaloisField p f
  let U := (upperPSL L).range
  let e := MonoidHom.ofInjective (upperPSL_injective L)
  have hp := (Fact.out : p.Prime)
  have hq : Nat.card U = p^f := (Nat.card_congr e.symm.toEquiv).trans (GaloisField.card p f (by omega))
  let P : Sylow p (PSL(2,L)) := (IsPGroup.of_card hq).toSylow (translation_sylow_index (by omega))
  have hP : (P : Subgroup (PSL(2,L))) = U := rfl
  have heren : IsMulCommutative P := ⟨⟨fun x y => by
    obtain ⟨u,rfl⟩ := e.surjective x; obtain ⟨v,rfl⟩ := e.surjective y
    exact (map_mul e u v).symm.trans ((congrArg e (mul_comm u v)).trans (map_mul e v u))⟩⟩
  have hbig : p^2 < Nat.card P := hq ▸ Nat.pow_lt_pow_right hp.one_lt (by omega : 2 < f)
  have hnc : ¬ IsCyclic P := by
    intro h
    have hdiv : Monoid.exponent P ∣ p := by
      apply Monoid.exponent_dvd_of_forall_pow_eq_one
      intro x; obtain ⟨t,rfl⟩ := e.surjective x
      have he : t^p = 1 := by apply Multiplicative.toAdd.injective; change p • t.toAdd = 0; simp [nsmul_eq_mul]
      exact (map_pow e t p).symm.trans ((congrArg e he).trans (map_one e))
    rw [h.exponent_eq_card] at hdiv
    have hh := Nat.le_of_dvd hp.pos hdiv
    nlinarith [hp.two_le]
  intro hR
  have hloc : HasLocalPropertyR (PSL(2,L)) p := by
    intro χ hχ; obtain ⟨c,hc⟩ := hR χ hχ; exact ⟨c,_,hc,0,zero_mem _,by simp⟩
  have hF := hasLocalConditionF_of_hasLocalPropertyR hp hloc
  obtain h | ⟨⟨eqv⟩,_⟩ | ⟨_,_,_,ht⟩ := ((lem_2_6_abelian_proved p hp P).2.2 heren hF).mp hloc
  · exact hnc h
  · have hc := Nat.card_congr eqv.toEquiv
    change Nat.card P = Nat.card (Fin 2 → ZMod p) at hc
    simp only [Nat.card_fun,Nat.card_fin,Nat.card_zmod] at hc
    omega
  · have hsq := psl_translation_orbits L P hP ht
    have hs : Function.Surjective (fun a : Lˣ => a^2) := by
      intro b; obtain ⟨a,ha⟩ := hsq b
      have hne : a ≠ 0 := fun h => b.ne_zero (by simpa [h] using ha.symm)
      exact ⟨Units.mk0 a hne,Units.ext ha⟩
    have hinj := (Finite.injective_iff_surjective (f := fun a : Lˣ => a^2)).mpr hs
    have he := congrArg Units.val (hinj (show (-1 : Lˣ)^2 = 1^2 by simp))
    have h2 : (2 : L) = 0 := by change (-1 : L) = 1 at he; linear_combination -he
    have hd := (CharP.cast_eq_zero_iff L p 2).mp h2
    exact ho (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one)

end Translations


section ProjectiveCentralizers
open Matrix
open Matrix.ProjGenLinGroup
variable (K : Type*) [Field K]

private def diagLift : Kˣ →* GL (Fin 2) K where
  toFun u := GeneralLinearGroup.mkOfDetNeZero !![(u:K),0;0,1] (by simp [det_fin_two])
  map_one' := by apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' a b := by
    apply Units.ext; change !![↑(a*b),0;0,(1:K)] = !![(a:K),0;0,1]*!![(b:K),0;0,1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply,Fin.sum_univ_two]

private def diagProj : Kˣ →* PGL(2,K) := mk.comp (diagLift K)

private lemma equal_up_to_scalar {A B : GL (Fin 2) K} (h : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B) :
    ∃ u : Kˣ, ∀ i j, A.val i j * (u:K) = B.val i j := by
  obtain ⟨u,hu⟩ := mk_eq_mk_iff.mp h
  refine ⟨u,fun i j => ?_⟩
  simpa [GeneralLinearGroup.coe_scalar,Matrix.mul_diagonal] using congrArg (fun m : GL (Fin 2) K => m.val i j) hu

private lemma proj_eq_of_scale {A B : GL (Fin 2) K} (u : Kˣ)
    (h : ∀ i j, A.val i j * (u:K) = B.val i j) : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B := by
  apply mk_eq_mk_iff.mpr; refine ⟨u,Units.ext (Matrix.ext (fun i j => ?_))⟩
  simpa [GeneralLinearGroup.coe_scalar,Matrix.mul_diagonal] using h i j

private lemma diagProj_inj : Function.Injective (diagProj K) := by
  intro a b h
  obtain ⟨u,hu⟩ := equal_up_to_scalar K h
  have h1 := hu 1 1; change 1*(u:K) = 1 at h1
  rw [one_mul] at h1
  apply Units.ext
  have h0 := hu 0 0
  change (a:K)*(u:K) = (b:K) at h0
  simpa [h1] using h0

private lemma upperPGL_inj : Function.Injective (upperPGL K) :=
  Matrix.ProjectiveSpecialLinearGroup.toPGL_injective.comp (upperPSL_injective K)

private lemma proj_diag_mem (B : GL (Fin 2) K) (h01 : B.val 0 1 = 0) (h10 : B.val 1 0 = 0) :
    Matrix.ProjGenLinGroup.mk B ∈ (diagProj K).range := by
  have hd := B.det_ne_zero
  rw [det_fin_two,h01,zero_mul,sub_zero] at hd
  let u : Kˣ := Units.mk0 (B.val 0 0 / B.val 1 1) (div_ne_zero (left_ne_zero_of_mul hd) (right_ne_zero_of_mul hd))
  refine ⟨u,proj_eq_of_scale K (Units.mk0 (B.val 1 1) (right_ne_zero_of_mul hd)) (fun i j => ?_)⟩
  change !![(B.val 0 0 / B.val 1 1),0;0,1] i j * B.val 1 1 = _
  fin_cases i <;> fin_cases j <;> simp [h01,h10,right_ne_zero_of_mul hd]

private lemma proj_upper_mem (B : GL (Fin 2) K) (h10 : B.val 1 0 = 0) (hdiag : B.val 0 0 = B.val 1 1) :
    Matrix.ProjGenLinGroup.mk B ∈ (upperPGL K).range := by
  have hd := B.det_ne_zero
  rw [det_fin_two,h10,mul_zero,sub_zero] at hd
  have h11 := right_ne_zero_of_mul hd
  refine ⟨.ofAdd (B.val 0 1 / B.val 1 1),proj_eq_of_scale K (Units.mk0 (B.val 1 1) h11) (fun i j => ?_)⟩
  change !![1,B.val 0 1 / B.val 1 1;0,1] i j * B.val 1 1 = _
  fin_cases i <;> fin_cases j <;> simp [h10,hdiag,h11]

private lemma centralizes_translation {z : K} (hz : z ≠ 0) (y : PGL(2,K))
    (h : Commute y (upperPGL K (.ofAdd z))) : y ∈ (upperPGL K).range := by
  induction y using Matrix.ProjGenLinGroup.induction_on with | mk B =>
  let T := (upperSL K (.ofAdd z)).toGL
  have hh : Matrix.ProjGenLinGroup.mk (B*T) = Matrix.ProjGenLinGroup.mk (T*B) := h
  obtain ⟨u,hu⟩ := equal_up_to_scalar K hh
  have he (i j : Fin 2) := hu i j
  change ∀ i j : Fin 2, (B.val * !![1,z;0,1]) i j * (u:K) = (!![1,z;0,1]*B.val) i j at he
  have hc := he 1 0; have h11 := he 1 1; have h01 := he 0 1
  simp [mul_apply,Fin.sum_univ_two] at hc h11 h01
  have h10 : B.val 1 0 = 0 := by
    by_contra hn
    have he' : (u:K) = 1 := mul_left_cancel₀ hn (hc.trans (mul_one _).symm)
    rw [he',mul_one] at h11
    exact (mul_ne_zero hn hz) (by linear_combination h11)
  apply proj_upper_mem K B h10
  have hd := B.det_ne_zero; simp only [det_fin_two,h10,mul_zero,sub_zero] at hd
  rw [h10,zero_mul,zero_add] at h11
  have h1 : (u:K) = 1 := mul_left_cancel₀ (right_ne_zero_of_mul hd) (h11.trans (mul_one _).symm)
  rw [h1,mul_one] at h01
  apply mul_right_cancel₀ hz; linear_combination h01

private lemma centralizes_diagonal {s : Kˣ} (hs : s ≠ 1) (y : PGL(2,K))
    (h : Commute y (diagProj K s)) :
    y ∈ (diagProj K).range ∨ (diagProj K s)^2 = 1 ∧ y^2 = 1 ∧
      ∃ B : GL (Fin 2) K, Matrix.ProjGenLinGroup.mk B = y ∧ B.val 0 0 = 0 ∧ B.val 1 1 = 0 := by
  induction y using Matrix.ProjGenLinGroup.induction_on with | mk B =>
  let D := diagLift K s
  obtain ⟨u,hu⟩ := equal_up_to_scalar K (show Matrix.ProjGenLinGroup.mk (B*D) = Matrix.ProjGenLinGroup.mk (D*B) from h)
  have he (i j : Fin 2) := hu i j
  change ∀ i j : Fin 2, (B.val * !![(s:K),0;0,1]) i j * (u:K) = (!![(s:K),0;0,1]*B.val) i j at he
  have h00 := he 0 0; have h01 := he 0 1; have h10 := he 1 0; have h11 := he 1 1
  simp [mul_apply,Fin.sum_univ_two] at h00 h01 h10 h11
  have hs' : (s:K) ≠ 1 := fun he => hs (Units.ext he)
  by_cases h1 : (u:K) = 1
  · left
    rw [h1,mul_one] at h01 h10
    apply proj_diag_mem K B
    · by_contra hn; exact hs' (mul_right_cancel₀ hn (h01.symm.trans (one_mul _).symm))
    · by_contra hn; exact hs' (mul_left_cancel₀ hn (h10.trans (mul_one _).symm))
  · have h0 : B.val 0 0 = 0 := by
      by_contra hn; exact h1 (mul_left_cancel₀ (mul_ne_zero hn s.ne_zero)
        (h00.trans (by rw [mul_one,mul_comm])))
    have h1' : B.val 1 1 = 0 := by
      by_contra hn; exact h1 (mul_left_cancel₀ hn (h11.trans (mul_one _).symm))
    have hd := B.det_ne_zero; simp only [det_fin_two,h0,zero_mul,zero_sub,neg_ne_zero] at hd
    have hu' : (u:K) = (s:K) := mul_left_cancel₀ (left_ne_zero_of_mul hd) (h01.trans (mul_comm _ _))
    have hss : (s:K)*(s:K) = 1 := by
      apply mul_left_cancel₀ (right_ne_zero_of_mul hd)
      rw [hu'] at h10
      exact (mul_assoc _ _ _).symm.trans (h10.trans (mul_one _).symm)
    right
    refine ⟨?_,?_,B,rfl,h0,h1'⟩
    · rw [← map_pow,show s^2 = 1 from Units.ext (by simpa [pow_two] using hss),map_one]
    · rw [← map_pow]; change Matrix.ProjGenLinGroup.mk (B^2) = Matrix.ProjGenLinGroup.mk (1 : GL (Fin 2) K)
      symm
      apply proj_eq_of_scale K (Units.mk0 (B.val 0 1*B.val 1 0) hd)
      intro i j
      rw [pow_two]
      change (1 : Matrix (Fin 2) (Fin 2) K) i j * (B.val 0 1*B.val 1 0) = (B.val*B.val) i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply,Fin.sum_univ_two,h0,h1',mul_comm]


private theorem triangular_conjugate [IsAlgClosed K] (A : GL (Fin 2) K) :
    ∃ B : GL (Fin 2) K, (B⁻¹*A*B).val 1 0 = 0 := by
  obtain ⟨l,hl⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A.val)
  obtain ⟨v,hv⟩ := hl.exists_hasEigenvector
  have hev : A.val *ᵥ v = l • v := hv.apply_eq_smul
  have make (B : GL (Fin 2) K) (hB : B.val.col 0 = v) : (B⁻¹*A*B).val 1 0 = 0 := by
    let w : Fin 2 → K := Pi.single 0 1
    have hx : B.val *ᵥ w = v := (Matrix.mulVec_single_one _ _).trans hB
    have hc : (B⁻¹*A*B).val *ᵥ w = l • w := by
      apply Matrix.mulVec_injective_of_isUnit B.isUnit
      rw [Matrix.mulVec_mulVec,show B.val * (B⁻¹*A*B).val = (A*B).val from
        congrArg Units.val (show B*(B⁻¹*A*B) = A*B by group),Units.val_mul,← Matrix.mulVec_mulVec,
        hx,hev,Matrix.mulVec_smul,hx]
    change ((B⁻¹*A*B).val.col 0) 1 = 0
    rw [← Matrix.mulVec_single_one]; change ((B⁻¹*A*B).val *ᵥ w) 1 = 0
    rw [hc]; simp [w]
  by_cases h : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv.2 (by ext i; fin_cases i <;> simp [h,h1])
    let B := GeneralLinearGroup.mkOfDetNeZero !![v 0,1;v 1,0] (by simpa [det_fin_two] using h1)
    exact ⟨B,make B (by ext i; fin_cases i <;> rfl)⟩
  · let B := GeneralLinearGroup.mkOfDetNeZero !![v 0,0;v 1,1] (by simpa [det_fin_two] using h)
    exact ⟨B,make B (by ext i; fin_cases i <;> rfl)⟩

private theorem projective_normal_form [IsAlgClosed K] (x : PGL(2,K)) (hx : x ≠ 1) :
    ∃ g : PGL(2,K), (∃ s : Kˣ, s ≠ 1 ∧ (MulAut.conj g) x = diagProj K s) ∨
      ∃ t : K, t ≠ 0 ∧ (MulAut.conj g) x = upperPGL K (.ofAdd t) := by
  induction x using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  obtain ⟨B,hB⟩ := triangular_conjugate K A
  let Y := B⁻¹*A*B
  change Y.val 1 0 = 0 at hB
  have hy : (MulAut.conj (Matrix.ProjGenLinGroup.mk B⁻¹)) (Matrix.ProjGenLinGroup.mk A) = Matrix.ProjGenLinGroup.mk Y := by simp [Y]
  by_cases h : Y.val 0 0 = Y.val 1 1
  · obtain ⟨t,ht⟩ := proj_upper_mem K Y hB h
    refine ⟨Matrix.ProjGenLinGroup.mk B⁻¹,Or.inr ⟨t.toAdd,?_,hy.trans ht.symm⟩⟩
    intro hz; apply hx; apply (MulAut.conj (Matrix.ProjGenLinGroup.mk B⁻¹)).injective
    rw [hy,← ht,map_one,show t = 1 from Multiplicative.toAdd.injective hz,map_one]
  · let k := Y.val 0 1 / (Y.val 1 1 - Y.val 0 0)
    let W := (upperSL K (.ofAdd k)).toGL
    have hn : Y.val 1 1 - Y.val 0 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hd : Y.val.det ≠ 0 := Y.det_ne_zero
    simp only [det_fin_two,hB,mul_zero,sub_zero] at hd
    let D := GeneralLinearGroup.mkOfDetNeZero !![Y.val 0 0,0;0,Y.val 1 1] (by simpa [det_fin_two] using hd)
    have rel : Y*W = W*D := by
      apply Units.ext
      change Y.val * !![1,k;0,1] = !![1,k;0,1]*!![Y.val 0 0,0;0,Y.val 1 1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply,Fin.sum_univ_two,hB]
      dsimp [k]; field_simp; ring
    obtain ⟨s,hs⟩ := proj_diag_mem K D rfl rfl
    let g := (Matrix.ProjGenLinGroup.mk W)⁻¹*(Matrix.ProjGenLinGroup.mk B)⁻¹
    have hg : (MulAut.conj g) (Matrix.ProjGenLinGroup.mk A) = diagProj K s := by
      rw [hs]
      have hC : (W⁻¹*B⁻¹)*A*(W⁻¹*B⁻¹)⁻¹ = D := by
        calc
          _ = W⁻¹*(Y*W) := by dsimp [Y]; group
          _ = D := by rw [rel]; group
      change g * Matrix.ProjGenLinGroup.mk A * g⁻¹ = _
      simpa only [g,map_mul,map_inv] using congrArg (Matrix.ProjGenLinGroup.mk (n := Fin 2) (R := K)) hC
    refine ⟨g,Or.inl ⟨s,fun hs1 => hx ((MulAut.conj g).map_eq_one_iff.mp (by simpa [hs1] using hg)),hg⟩⟩

private theorem projective_map_injective {L : Type*} [Field L] (φ : K →+* L) :
    Function.Injective (Matrix.ProjGenLinGroup.map (n := Fin 2) φ) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  induction x using Matrix.ProjGenLinGroup.induction_on with | mk B =>
  obtain ⟨u,hu⟩ := equal_up_to_scalar L (show Matrix.ProjGenLinGroup.mk (1 : GL (Fin 2) L) = Matrix.ProjGenLinGroup.mk (GeneralLinearGroup.map φ B) from hx.symm)
  have he (i j : Fin 2) : (1 : Matrix (Fin 2) (Fin 2) L) i j * (u:L) = φ (B.val i j) := hu i j
  have h0 (i j : Fin 2) (h : i ≠ j) : B.val i j = 0 :=
    φ.injective (by simpa [Matrix.one_apply,h] using (he i j).symm)
  have hd : B.val 0 0 = B.val 1 1 := φ.injective (by simpa using (he 0 0).symm.trans (he 1 1))
  have hn := B.det_ne_zero
  simp only [det_fin_two,h0 0 1 (by decide),zero_mul,sub_zero] at hn
  symm; change Matrix.ProjGenLinGroup.mk 1 = Matrix.ProjGenLinGroup.mk B
  apply proj_eq_of_scale K (Units.mk0 (B.val 0 0) (left_ne_zero_of_mul hn))
  intro i j; fin_cases i <;> fin_cases j <;> simp [h0 _ _ (by decide : (0:Fin 2) ≠ 1),h0 _ _ (by decide : (1:Fin 2) ≠ 0),hd]

private theorem projective_centralizer_cyclic [IsAlgClosed K] {r p : ℕ} [CharP K r] [Fact r.Prime] [Fact p.Prime]
    {T : Type*} [Group T] [Finite T] (hT : IsPGroup p T) (f : T →* PGL(2,K)) (hf : Function.Injective f)
    (x : PGL(2,K)) (hx : x ≠ 1) (hcop : (orderOf x).Coprime p) (hcomm : ∀ t, Commute (f t) x) :
    IsCyclic T := by
  obtain ⟨g,hg⟩ := projective_normal_form K x hx
  let c := MulAut.conj g
  let j := c.toMonoidHom.comp f
  have hj : Function.Injective j := c.injective.comp hf
  rcases hg with ⟨s,hs,he⟩ | ⟨a,ha,he⟩
  · have hmem (t : T) : j t ∈ (diagProj K).range := by
      have h := (hcomm t).map c.toMonoidHom
      change Commute (j t) (c x) at h; rw [he] at h
      rcases centralizes_diagonal K hs _ h with h|⟨h1,h2,_⟩
      · exact h
      by_cases ht : j t = 1
      · rw [ht]; exact one_mem _
      have htwo : orderOf (j t) = 2 := orderOf_eq_prime h2 ht
      obtain ⟨m,hm⟩ := hT t
      have hd : 2 ∣ p^m := htwo ▸ orderOf_dvd_of_pow_eq_one ((map_pow j t _).symm.trans ((congrArg j hm).trans (map_one j)))
      have hp2 : p = 2 := ((Nat.dvd_prime (Fact.out : p.Prime)).mp (Nat.prime_two.dvd_of_dvd_pow hd)).resolve_left (by decide) |>.symm
      have ho : orderOf x = 2 := by
        rw [← orderOf_injective c.toMonoidHom c.injective x]
        change orderOf (c x) = 2; rw [he]
        exact orderOf_eq_prime h1 (fun h => hs ((diagProj_inj K).eq_iff.mp (h.trans (map_one _).symm)))
      simp [hp2,ho] at hcop
    let e := MonoidHom.ofInjective (diagProj_inj K)
    let φ := e.symm.toMonoidHom.comp (j.codRestrict _ hmem)
    exact isCyclic_of_injective_ringHom ((Units.coeHom K).comp φ) (Units.val_injective.comp
      (e.symm.injective.comp (fun _ _ h => hj (congrArg Subtype.val h))))
  · have hpow (t : Multiplicative K) : t^r = 1 := by
      apply Multiplicative.toAdd.injective; change r • t.toAdd = 0; simp [nsmul_eq_mul]
    have hxp : orderOf x = r := by
      apply orderOf_eq_prime _ hx
      apply c.injective; rw [map_pow,map_one,he,← map_pow,hpow,map_one]
    have hpr : p ≠ r := by intro h; have := (Fact.out : r.Prime).ne_one; simp_all
    have hsub : Subsingleton T := by
      apply subsingleton_of_forall_eq 1; intro t
      have h := (hcomm t).map c.toMonoidHom
      change Commute (j t) (c x) at h; rw [he] at h
      obtain ⟨z,hz⟩ := centralizes_translation K ha _ h
      have hd : orderOf (j t) ∣ r := orderOf_dvd_of_pow_eq_one (by rw [← hz,← map_pow,hpow,map_one])
      obtain ⟨m,hm⟩ := hT t
      have hd' : orderOf (j t) ∣ p^m := orderOf_dvd_of_pow_eq_one ((map_pow j t _).symm.trans ((congrArg j hm).trans (map_one j)))
      have hh := Nat.dvd_gcd hd hd'
      rw [((Nat.coprime_primes (Fact.out : r.Prime) (Fact.out : p.Prime)).mpr hpr.symm |>.pow_right m).gcd_eq_one] at hh
      apply hj; rw [map_one]; exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hh)
    exact isCyclic_of_subsingleton

private theorem projective_condition {r : ℕ} [Fact r.Prime] [CharP K r] [Finite K]
    {G : Type*} [Group G] [Finite G] (f : G →* PGL(2,K)) (hf : Function.Injective f) : HasConditionF G := by
  let L := AlgebraicClosure K
  let i := (Matrix.ProjGenLinGroup.map (n := Fin 2) (algebraMap K L)).comp f
  have hi : Function.Injective i := (projective_map_injective K (algebraMap K L)).comp hf
  apply hasConditionF_iff_local.mpr
  intro p hp _ x hx hc Q
  let : Fact p.Prime := ⟨hp⟩
  let j := (centralizer ({x}:Set G)).subtype.comp (Q : Subgroup _).subtype
  apply projective_centralizer_cyclic L (r := r) Q.isPGroup' (i.comp j) (hi.comp
    (Subtype.val_injective.comp Subtype.val_injective)) (i x)
    (by intro h; exact hx (hi (h.trans (map_one i).symm))) (by rwa [orderOf_injective i hi])
  intro t; exact (show Commute (j t) x from mem_centralizer_singleton_iff.mp t.val.prop).map i


private theorem pgl_order [Finite K] :
    Nat.card (PGL(2,K)) = Nat.card K * (Nat.card K^2-1) := by
  let := Fintype.ofFinite K
  let q := Nat.card K
  let s := GeneralLinearGroup.scalar (Fin 2) (R := K)
  have hs : Function.Injective s := fun a b h => Units.ext (by
    have he := congrArg (fun A : GL (Fin 2) K => A.val 0 0) h
    simpa [s,GeneralLinearGroup.coe_scalar] using he)
  let Z := center (GL (Fin 2) K)
  have hz : Nat.card Z = q-1 := by
    rw [show Z = s.range from GeneralLinearGroup.center_eq_range_scalar,
      ← Nat.card_congr (MonoidHom.ofInjective hs).toEquiv,Nat.card_units]
  have h := Z.index_mul_card
  rw [hz,Matrix.card_GL_field] at h
  simp only [Fin.prod_univ_two,Fin.val_zero,Fin.val_one,pow_zero,pow_one,← Nat.card_eq_fintype_card] at h
  have hq : 1 < q := Finite.one_lt_card
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q-1 by omega)
  change Z.index*(q-1) = q*(q^2-1)*(q-1)
  rw [h,show (Nat.card K)^2-Nat.card K = q*(q-1) by rw [Nat.mul_sub,mul_one,pow_two]]
  ring

private theorem pgl_action_injective :
    Function.Injective (MulAction.toPermHom (PGL(2,K)) (Projectivization K (Fin 2 → K))) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x h
  induction x using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  let f := Matrix.toLin' A.val
  obtain ⟨a,ha⟩ := f.exists_eq_smul_id_of_forall_notLinearIndependent fun v => by
    by_cases hv : v = 0
    · simp [hv,linearIndependent_fin2]
    · have he := Equiv.congr_fun h (.mk K v hv)
      change (Matrix.ProjGenLinGroup.mk A) • (Projectivization.mk K v hv) = _ at he
      rw [Projectivization.PGL.mk_smul_mk] at he
      simpa [LinearIndependent.pair_iff' hv,Projectivization.mk_eq_mk_iff',f,Matrix.toLin'_apply] using! he
  have hmat : A.val = Matrix.scalar (Fin 2) a := by
    calc
      _ = LinearMap.toMatrix' f := (LinearMap.toMatrix'_toLin' A.val).symm
      _ = _ := (congrArg LinearMap.toMatrix' ha).trans (LinearMap.toMatrix'_algebraMap a)
  have hne : a ≠ 0 := by intro he; have hd := A.det_ne_zero; simp [hmat,he] at hd
  rw [Matrix.ProjGenLinGroup.mk_eq_one,GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨Units.mk0 a hne, Units.ext hmat.symm⟩

private def pglThreeEquiv : PGL(2,ZMod 3) ≃* Perm (Fin 4) := by
  let X := Projectivization (ZMod 3) (Fin 2 → ZMod 3)
  let e : X ≃ Fin 4 := Finite.equivFinOfCardEq (by
    rw [show Nat.card X = Nat.card (ZMod 3)+1 from Projectivization.card_of_finrank_two _ _ (by simp),Nat.card_zmod])
  let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (PGL(2,ZMod 3)) X)
  apply MulEquiv.ofBijective f
  apply (Nat.bijective_iff_injective_and_card f).mpr
  exact ⟨e.permCongrHom.injective.comp (pgl_action_injective _),by rw [pgl_order,Nat.card_perm,Nat.card_zmod,Nat.card_fin]; decide⟩

private lemma diag_upper_conj (u : Kˣ) (t : K) :
    diagProj K u * upperPGL K (.ofAdd t) * (diagProj K u)⁻¹ = upperPGL K (.ofAdd ((u:K)*t)) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  suffices h : diagLift K u * (upperSL K (.ofAdd t)).toGL =
      (upperSL K (.ofAdd ((u:K)*t))).toGL * diagLift K u from congrArg Matrix.ProjGenLinGroup.mk h
  apply Units.ext
  change !![(u:K),0;0,1]*!![1,t;0,1] = !![1,(u:K)*t;0,1]*!![(u:K),0;0,1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

private theorem all_dilates [Finite K] (μ ν : LinearChar (Multiplicative K)) (hμ : μ ≠ 1) (hν : ν ≠ 1) :
    ∃ b : Kˣ, ∀ t : K, μ (.ofAdd ((b:K)*t)) = ν (.ofAdd t) := by
  have : NeZero ((Monoid.exponent (Multiplicative K) : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  let F (a : K) := μ.comp (dilate K a)
  have hcard : Nat.card K = Nat.card (LinearChar (Multiplicative K)) :=
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative K) ℂ).symm
  have : Finite (LinearChar (Multiplicative K)) := Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
  obtain ⟨b,hb⟩ := ((Nat.bijective_iff_injective_and_card F).mpr ⟨(fun a b h => distinct_dilates K μ hμ
    (fun t => DFunLike.congr_fun h (.ofAdd t))),hcard⟩).surjective ν
  have hne : b ≠ 0 := fun h => hν (by rw [← hb,h]; ext; simp [F,dilate])
  exact ⟨Units.mk0 b hne,fun t => DFunLike.congr_fun hb (.ofAdd t)⟩

private theorem pgl_translation_transitive [Finite K] {p : ℕ} [Fact p.Prime] (P : Sylow p (PGL(2,K)))
    (hP : (P : Subgroup (PGL(2,K))) = (upperPGL K).range) :
    ActionTransitiveOnPuncturedDual (normalizerConjAction (P : Subgroup (PGL(2,K)))) := by
  let e : Multiplicative K ≃* P := (MonoidHom.ofInjective (upperPGL_inj K)).trans (MulEquiv.subgroupCongr hP.symm)
  have he (t : K) : (e (.ofAdd t)).val = upperPGL K (.ofAdd t) := rfl
  intro μ ν hμ hν
  have hn (ξ : LinearChar P) (h : ξ ≠ 1) : ξ.comp e.toMonoidHom ≠ 1 := fun hf => h (MonoidHom.ext
    (fun x => by obtain ⟨t,rfl⟩ := e.surjective x; exact DFunLike.congr_fun hf t))
  obtain ⟨b,hb⟩ := all_dilates K _ _ (hn μ hμ) (hn ν hν)
  let g := diagProj K b
  have hnorm : g ∈ normalizer (P : Set (PGL(2,K))) := by
    apply mem_normalizer_iff.mpr
    intro x
    rw [hP]
    constructor
    · rintro ⟨t,rfl⟩; exact ⟨_,(diag_upper_conj K b t.toAdd).symm⟩
    · rintro ⟨t,ht⟩
      refine ⟨.ofAdd ((↑b⁻¹:K)*t.toAdd),?_⟩
      apply (MulAut.conj g).injective
      rw [MulAut.conj_apply,MulAut.conj_apply,← ht]
      change diagProj K b * upperPGL K (.ofAdd ((↑b⁻¹:K)*t.toAdd)) * (diagProj K b)⁻¹ = upperPGL K t
      rw [diag_upper_conj]; simp
  refine ⟨⟨g,hnorm⟩,funext (fun x => ?_)⟩
  obtain ⟨t,rfl⟩ := e.surjective x
  have hh : normalizerConjAction (P : Subgroup (PGL(2,K))) ⟨g,hnorm⟩ (e t) = e (.ofAdd ((b:K)*t.toAdd)) :=
    Subtype.ext (diag_upper_conj K b t.toAdd)
  rw [hh]; exact hb t.toAdd



private lemma prime_power_lines {p : ℕ} [Fact p.Prime] {A N : Type*} [Group A] [Finite A] [Group N]
    (φ : N →* MulAut A) (hpA : ∀ x : A, x^p = 1) (ht : ActionTransitiveOnPuncturedDual φ) :
    ActionPuncturedLineStable p φ := by
  intro μ hμ k
  have hpow : μ^p = 1 := MonoidHom.ext (fun x => by change (μ x)^p = 1; rw [← map_pow,hpA,map_one])
  have hne : μ^k.val.val ≠ 1 := by
    intro h; apply hμ; apply MonoidHom.ext; intro x
    have h1 : (μ x)^p = 1 := DFunLike.congr_fun hpow x
    have h2 : (μ x)^k.val.val = 1 := DFunLike.congr_fun h x
    apply (orderOf_eq_one_iff (x := μ x)).mp
    have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
    have hk : p.Coprime k.val.val := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h => k.ne_zero
      (by rw [← ZMod.natCast_zmod_val k.val]; exact (ZMod.natCast_eq_zero_iff _ _).mpr h)
    exact Nat.dvd_one.mp (hk.gcd_eq_one ▸ hd)
  exact ht μ (μ^k.val.val) hμ hne


private theorem pgl_at_defining_prime {p f : ℕ} [Fact p.Prime] [NeZero f] :
    HasLocalPropertyR (PGL(2,GaloisField p f)) p := by
  let L := GaloisField p f
  let G := PGL(2,L)
  have hf := NeZero.ne f
  let U := (upperPGL L).range
  let e := MonoidHom.ofInjective (upperPGL_inj L)
  have hp := (Fact.out : p.Prime)
  have hq : Nat.card L = p^f := GaloisField.card p f (by omega)
  have hc : Nat.card U = p^f := (Nat.card_congr e.symm.toEquiv).trans hq
  have hi : U.index = (p^f)^2-1 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos f)
    rw [← hc, U.card_mul_index, pgl_order, hq,hc]
  have hn : ¬ p ∣ U.index := by
    rw [hi]; intro h
    have hd : p ∣ (p^f)^2 := (dvd_pow_self p (by omega : f ≠ 0)).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    have h1 : 1 ≤ (p^f)^2 := Nat.one_le_pow _ _ (pow_pos hp.pos f)
    exact hp.not_dvd_one (by simpa only [Nat.sub_sub_self h1] using Nat.dvd_sub hd h)
  let P : Sylow p G := (IsPGroup.of_card hc).toSylow hn
  have hP : (P : Subgroup G) = U := rfl
  have hab : IsMulCommutative P := ⟨⟨fun x y => by
    obtain ⟨a,rfl⟩ := e.surjective x; obtain ⟨b,rfl⟩ := e.surjective y
    exact (map_mul e a b).symm.trans ((congrArg e (mul_comm a b)).trans (map_mul e b a))⟩⟩
  let B := (Module.finBasis (ZMod p) L).reindex (finCongr (GaloisField.finrank p (by omega : f ≠ 0)))
  let v : P ≃* Multiplicative (Fin f → ZMod p) := e.symm.trans B.equivFun.toAddEquiv.toMultiplicative
  have hF := projective_condition L (r := p) (MonoidHom.id G) Function.injective_id
  have hloc : HasLocalConditionF G p := hasConditionF_iff_local.mp hF p hp
    ((dvd_pow_self p (by omega : f ≠ 0)).trans (hc ▸ U.card_subgroup_dvd_card))
  apply ((lem_2_6_abelian_proved p hp P).2.2 hab hloc).mpr
  have ht := pgl_translation_transitive L P hP
  by_cases h1 : f = 1
  · left; exact isCyclic_of_prime_card (p := p) (show Nat.card U = p by simpa [h1] using hc)
  by_cases h2 : f = 2
  · subst f
    refine Or.inr (Or.inl ⟨⟨v⟩,prime_power_lines _ (fun x => ?_) ht⟩)
    obtain ⟨t,rfl⟩ := e.surjective x
    have hh : t^p = 1 := by apply Multiplicative.toAdd.injective; change p • t.toAdd = 0; simp [nsmul_eq_mul]
    exact (map_pow e t p).symm.trans ((congrArg e hh).trans (map_one e))
  · exact Or.inr (Or.inr ⟨f,by omega,⟨v⟩,ht⟩)

theorem example_PGL2_27_vs_PSL2_27_proved :
    HasPropertyR (PGL(2,GaloisField 3 3)) ∧ ¬ HasPropertyR (PSL(2,GaloisField 3 3)) := by
  refine ⟨?_,psl2_odd_high_degree_exclusion (by decide) (by decide)⟩
  let L := GaloisField 3 3
  let G := PGL(2,L)
  have hc : Nat.card G = 19656 := by
    rw [show Nat.card G = _ from pgl_order L,show Nat.card L = 27 from GaloisField.card 3 3 (by decide)]
    decide
  have hf := projective_condition L (r := 3) (MonoidHom.id G) Function.injective_id
  apply lem_2_1_basics_proved.2.2.mpr
  intro q hq hd
  let : Fact q.Prime := ⟨hq⟩
  let P : Sylow q G := default
  have hdiv : q ∣ 2*2*2*3*3*3*7*13 := by change q ∣ Nat.card G at hd; rwa [hc] at hd
  simp only [hq.dvd_mul, Nat.dvd_prime Nat.prime_two,Nat.dvd_prime Nat.prime_three,
    Nat.dvd_prime (by decide : Nat.Prime 7),Nat.dvd_prime (by decide : Nat.Prime 13),hq.ne_one,false_or] at hdiv
  have hcases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 13 := by tauto
  rcases hcases with rfl | rfl | hodd
  · let j := (Matrix.ProjGenLinGroup.map (n := Fin 2) (algebraMap (ZMod 3) L)).comp
      ((pglThreeEquiv.symm.toMonoidHom).comp squareIntoFour)
    have hj : Function.Injective j := (projective_map_injective (ZMod 3) _).comp
      (pglThreeEquiv.symm.injective.comp squareIntoFour_inj)
    have hsize : Nat.card D = Nat.card P := by
      rw [P.card_eq_multiplicity,hc,factorValue (k := 3) Nat.prime_two (by decide) (by decide) (by decide)]
      norm_num [D,Nat.card_eq_fintype_card,DihedralGroup.card]
    exact (local_iff_fusion P (hasConditionF_iff_local.mp hf _ hq hd)).mpr <|
      fusion_of_sylow_R P (hasPropertyR_of_mulEquiv (smallSylowEquiv P j hj hsize).symm
        (hasPropertyR_dihedral_two_pow 3 (by decide)))
  · exact pgl_at_defining_prime
  · have hsize : Nat.card P = q := by
      rcases hodd with rfl | rfl <;>
        rw [P.card_eq_multiplicity,hc,factorValue (k := 1) hq (by decide) (by decide) (by decide),pow_one]
    intro χ hχ
    obtain ⟨a,ha,b,hb,h'⟩ := hasLocalFullCyclicInd_of_isCyclic_sylow hq P (isCyclic_of_prime_card hsize) χ hχ
    exact ⟨0,a,ha,b,hb,by simpa using h'⟩


private theorem cyclic_mod_commutator {T : Type*} [Group T] [Finite T] (hT : IsPGroup 2 T)
    (h : IsCyclic (Abelianization T)) : IsCyclic T := by
  obtain ⟨a,ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h
  obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective (s := commutator T) a
  let π := QuotientGroup.mk' (commutator T)
  have hmap : (zpowers t).map π = ⊤ := by rw [MonoidHom.map_zpowers]; exact ha
  have hjoin := congrArg (Subgroup.comap π) hmap
  rw [Subgroup.comap_map_eq,comap_top,show π.ker = commutator T from QuotientGroup.ker_mk' _] at hjoin
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨t,eq_top_of_sup_commutator_eq_top Nat.prime_two hT hjoin⟩

private lemma cyclic_index_two_involutions {T : Type*} [Group T] [Finite T] (hT : IsPGroup 2 T)
    (hn : ¬ IsCyclic T) (B : Subgroup T) [IsCyclic B] (hi : B.index = 2)
    (hp : ∀ y : T, y ∉ B → y^2 = 1) : HasPropertyR T := by
  let A := Abelianization T
  let π := (Abelianization.of : T →* A)
  obtain ⟨a,ha,_⟩ := B.index_eq_two_iff_exists_notMem_and.mp hi
  have he (y : A) : y^2 = 1 := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective (s := commutator T) y
    change (π x)^2 = 1
    by_cases hx : x ∈ B
    · have hxa : x*a ∉ B := fun h => ha (by simpa using B.mul_mem (B.inv_mem hx) h)
      have h1 := congrArg π (hp (x*a) hxa)
      simpa only [map_pow,map_mul,map_one,mul_pow,← map_pow π a,hp a ha,map_one,mul_one] using h1
    · rw [← map_pow,hp x hx,map_one]
  let C := B.map π
  have : IsCyclic C := isCyclic_of_surjective (π.subgroupMap B) (π.subgroupMap_surjective B)
  have hc : Nat.card C ∣ 2 := by
    rw [← IsCyclic.exponent_eq_card]; apply Monoid.exponent_dvd_of_forall_pow_eq_one
    exact fun c => Subtype.ext (he c.val)
  have hIdx := B.index_map_dvd (f := π) (show Function.Surjective π from QuotientGroup.mk_surjective)
  rw [hi] at hIdx
  have hd : Nat.card A ∣ 4 := by
    rw [← C.card_mul_index]
    exact mul_dvd_mul hc hIdx
  have hab : Nat.card A = 4 := by
    by_contra h4
    have hh : Nat.card A ∣ 2 := by
      have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
      generalize Nat.card A = n at hd h4 hle ⊢; interval_cases n <;> norm_num at *
    exact hn (cyclic_mod_commutator hT (isCyclic_of_card_dvd_prime (p := 2) hh))
  exact hasPropertyR_of_index_two_cyclic_and_abelianization_four B hi inferInstance hab he

private theorem nondiagonal_product {y z : PGL(2,K)}
    (hy : ∃ B : GL (Fin 2) K, Matrix.ProjGenLinGroup.mk B = y ∧ B.val 0 0 = 0 ∧ B.val 1 1 = 0)
    (hz : ∃ B : GL (Fin 2) K, Matrix.ProjGenLinGroup.mk B = z ∧ B.val 0 0 = 0 ∧ B.val 1 1 = 0) :
    y*z ∈ (diagProj K).range := by
  obtain ⟨B,rfl,hB,hB'⟩ := hy; obtain ⟨C,rfl,hC,hC'⟩ := hz
  rw [← map_mul]; apply proj_diag_mem <;> simp [Units.val_mul,mul_apply,Fin.sum_univ_two,hB,hB',hC,hC']

private lemma projective_nondef_subgroup_info [IsAlgClosed K] {p r : ℕ} [Fact p.Prime] [Fact r.Prime] [CharP K r]
    (hpr : p ≠ r) {T : Type*} [Group T] [Finite T] (hT : IsPGroup p T)
    (f : T →* PGL(2,K)) (hf : Function.Injective f) : HasPropertyR T ∧ (p ≠ 2 → IsCyclic T) := by
  classical
  by_cases ht : IsCyclic T
  · exact ⟨cyclic_property,fun _ => ht⟩
  have : Nontrivial T := not_subsingleton_iff_nontrivial.mp fun h => ht (@isCyclic_of_subsingleton _ _ h)
  have := hT.center_nontrivial
  obtain ⟨a,ha⟩ := exists_ne (1 : center T)
  have hx : f a.val ≠ 1 := fun h => ha (Subtype.ext (hf (h.trans (map_one f).symm)))
  obtain ⟨g,hnorm⟩ := projective_normal_form K (f a.val) hx
  let j := (MulAut.conj g).toMonoidHom.comp f
  have hj : Function.Injective j := (MulAut.conj g).injective.comp hf
  have hcomm (t : T) : Commute (j t) (j a.val) := (show Commute t a.val from mem_center_iff.mp a.prop t).map j
  rcases hnorm with ⟨s,hs,hg⟩ | ⟨u,hu,hg⟩
  · change j a.val = diagProj K s at hg
    let B := (diagProj K).range.comap j
    let i := (MonoidHom.ofInjective (diagProj_inj K)).symm.toMonoidHom.comp (j.subgroupComap (diagProj K).range)
    have hi : Function.Injective i := (MonoidHom.ofInjective (diagProj_inj K)).symm.injective.comp
      (j.subgroupComap_injective _ hj)
    have : IsCyclic B := isCyclic_of_injective_ringHom ((Units.coeHom K).comp i) (Units.val_injective.comp hi)
    have hnB : B ≠ ⊤ := fun h => ht (isCyclic_of_surjective ((MulEquiv.subgroupCongr h).trans Subgroup.topEquiv).toMonoidHom
      ((MulEquiv.subgroupCongr h).trans Subgroup.topEquiv).surjective)
    obtain ⟨b,hb⟩ := SetLike.exists_notMem_of_ne_top B hnB rfl
    have hshape (t : T) (hn : t ∉ B) := (centralizes_diagonal K hs (j t) (hg ▸ hcomm t)).resolve_left hn
    have hsq (t : T) (hn : t ∉ B) : t^2 = 1 := hj (by rw [map_pow,map_one]; exact (hshape t hn).2.1)
    have hidx : B.index = 2 := by
      apply B.index_eq_two_iff_exists_notMem_and.mpr; refine ⟨b,hb,fun t => ?_⟩
      by_cases h : t ∈ B
      · exact Or.inr h
      · left; change j (t*b) ∈ (diagProj K).range; rw [map_mul]
        exact nondiagonal_product K (hshape t h).2.2 (hshape b hb).2.2
    have hb1 : b ≠ 1 := fun h => hb (h ▸ B.one_mem)
    have hord : orderOf b = 2 := orderOf_eq_prime (hsq b hb) hb1
    obtain ⟨m,hm⟩ := hT b
    have hd := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ p^m by rw [← hord]; exact orderOf_dvd_of_pow_eq_one hm)
    have he : p = 2 := (((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left (by decide)).symm
    subst p; exact ⟨cyclic_index_two_involutions hT ht B hidx hsq,fun h => False.elim (h rfl)⟩
  · change j a.val = upperPGL K (.ofAdd u) at hg
    have hpow : (Multiplicative.ofAdd u)^r = 1 := by apply Multiplicative.toAdd.injective; change r • u = 0; simp [nsmul_eq_mul]
    have hr : orderOf a.val ∣ r := orderOf_dvd_of_pow_eq_one (hj (by rw [map_pow,map_one,hg,← map_pow,hpow,map_one]))
    obtain ⟨m,hm⟩ := hT a.val
    have h := Nat.dvd_gcd hr (orderOf_dvd_of_pow_eq_one hm)
    rw [((Nat.coprime_primes (Fact.out : r.Prime) (Fact.out : p.Prime)).mpr hpr.symm |>.pow_right m).gcd_eq_one] at h
    exact False.elim (ha (Subtype.ext (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h))))

private lemma projective_nondef_subgroup [IsAlgClosed K] {p r : ℕ} [Fact p.Prime] [Fact r.Prime] [CharP K r]
    (hpr : p ≠ r) {T : Type*} [Group T] [Finite T] (hT : IsPGroup p T)
    (f : T →* PGL(2,K)) (hf : Function.Injective f) : HasPropertyR T := (projective_nondef_subgroup_info K hpr hT f hf).1

private theorem nondefining_local {r p : ℕ} [Fact r.Prime] [Fact p.Prime] [CharP K r] [Finite K]
    {G : Type*} [Group G] [Finite G] (f : G →* PGL(2,K)) (hf : Function.Injective f)
    (hd : p ∣ Nat.card G) (hne : p ≠ r) : HasLocalPropertyR G p := by
  let P : Sylow p G := default
  let L := AlgebraicClosure K
  let m := (Matrix.ProjGenLinGroup.map (n := Fin 2) (algebraMap K L)).comp (f.comp (P : Subgroup G).subtype)
  have hi : Function.Injective m := (projective_map_injective K (algebraMap K L)).comp (hf.comp Subtype.val_injective)
  have hF := hasConditionF_iff_local.mp (projective_condition K (r := r) f hf) p (Fact.out : p.Prime) hd
  exact (local_iff_fusion P hF).mpr (fusion_of_sylow_R P (projective_nondef_subgroup L hne P.isPGroup' m hi))

private lemma quadratic_scalar_square {p : ℕ} [Fact p.Prime] (ho : p ≠ 2) (k : (ZMod p)ˣ) :
    ∃ a : (GaloisField p 2)ˣ, a^2 = Units.map (algebraMap (ZMod p) (GaloisField p 2)) k := by
  let L := GaloisField p 2
  obtain ⟨u,hu⟩ := FiniteField.unitsMap_norm_surjective (ZMod p) L k
  have hnorm := FiniteField.algebraMap_norm_eq_pow (K := ZMod p) (x := (u:L))
  have hex : p^2-1 = (p+1)*(p-1) := by
    have hp := (Fact.out : p.Prime).two_le
    cases p with | zero => omega | succ p => simp [pow_two,Nat.succ_mul,Nat.mul_succ]
  rw [GaloisField.card p 2 (by decide),Nat.card_zmod,hex,Nat.mul_div_cancel _ (by have := (Fact.out : p.Prime).two_le; omega)] at hnorm
  obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two ho
  refine ⟨u^(m+1),Units.ext ?_⟩
  have he : (m+1)*2 = p+1 := by omega
  rw [← pow_mul,he,← hu]; exact (Units.val_pow_eq_pow_val ..).trans hnorm.symm

private lemma psl_quadratic_local {p : ℕ} [Fact p.Prime] (ho : p ≠ 2) :
    HasLocalPropertyR (PSL(2,GaloisField p 2)) p := by
  let L := GaloisField p 2
  let G := PSL(2,L)
  let U := (upperPSL L).range
  let e := MonoidHom.ofInjective (upperPSL_injective L)
  have hp := (Fact.out : p.Prime)
  have hc : Nat.card U = p^2 := (Nat.card_congr e.symm.toEquiv).trans (GaloisField.card p 2 (by decide))
  let P : Sylow p G := (IsPGroup.of_card hc).toSylow (translation_sylow_index (by decide : 2 ≠ 0))
  have hP : (P : Subgroup G) = U := rfl
  have hF := projective_condition L (r := p) Matrix.ProjectiveSpecialLinearGroup.toPGL Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  have hloc : HasLocalConditionF G p := hasConditionF_iff_local.mp hF p hp
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (hc ▸ U.card_subgroup_dvd_card))
  have hab : IsMulCommutative P := ⟨⟨fun x y => by
    obtain ⟨a,rfl⟩ := e.surjective x; obtain ⟨b,rfl⟩ := e.surjective y
    exact (map_mul e a b).symm.trans ((congrArg e (mul_comm a b)).trans (map_mul e b a))⟩⟩
  let basis := (Module.finBasis (ZMod p) L).reindex (finCongr (GaloisField.finrank p (by decide : 2 ≠ 0)))
  apply ((lem_2_6_abelian_proved p hp P).2.2 hab hloc).mpr
  refine Or.inr (Or.inl ⟨⟨e.symm.trans basis.equivFun.toAddEquiv.toMultiplicative⟩,?_⟩)
  intro μ _ k
  obtain ⟨a,ha⟩ := quadratic_scalar_square ho k
  let B : SL(2,L) := ⟨!![(a:L),0;0,↑a⁻¹],by simp [det_fin_two]⟩
  let g : G := QuotientGroup.mk B
  have hcon (t : L) : g*upperPSL L (.ofAdd t)*g⁻¹ = upperPSL L ((Multiplicative.ofAdd t)^k.val.val) := by
    rw [upper_conjugation L B (by rfl)]
    apply congrArg (upperPSL L); apply Multiplicative.toAdd.injective
    change (a:L)^2*t = k.val.val • t
    have ham : (a:L)^2 = algebraMap (ZMod p) L k.val := (Units.val_pow_eq_pow_val ..).symm.trans (congrArg Units.val ha)
    rw [ham,nsmul_eq_mul]; congr 1
    exact (congrArg (algebraMap (ZMod p) L) (ZMod.natCast_zmod_val k.val)).symm.trans (map_natCast _ _)
  have hnorm : g ∈ normalizer (P : Set G) := by
    apply mem_normalizer_iff.mpr
    intro x
    rw [hP]
    constructor
    · rintro ⟨t,rfl⟩; exact ⟨_,(hcon t.toAdd).symm⟩
    · rintro ⟨t,ht⟩
      let b := (algebraMap (ZMod p) L k.val)
      have hb : b ≠ 0 := (map_ne_zero (algebraMap (ZMod p) L)).mpr k.ne_zero
      let y := Multiplicative.ofAdd (t.toAdd/b)
      have hy : y^k.val.val = t := by
        apply Multiplicative.toAdd.injective
        change k.val.val • (t.toAdd/b) = t.toAdd
        have he : (k.val.val : L) = b := (map_natCast (algebraMap (ZMod p) L) k.val.val).symm.trans (congrArg (algebraMap (ZMod p) L) (ZMod.natCast_zmod_val k.val))
        rw [nsmul_eq_mul,he]; exact mul_div_cancel₀ _ hb
      exact ⟨y,(MulAut.conj g).injective (show g*upperPSL L y*g⁻¹ = g*x*g⁻¹ by rw [hcon,hy,ht])⟩
  refine ⟨⟨g,hnorm⟩,funext fun x => ?_⟩
  obtain ⟨t,rfl⟩ := e.surjective x
  have he : normalizerConjAction (P : Subgroup G) ⟨g,hnorm⟩ (e t) = (e t : P)^k.val.val := by
    apply Subtype.ext
    change g*upperPSL L t*g⁻¹ = (upperPSL L t)^k.val.val
    exact (hcon t.toAdd).trans (map_pow (upperPSL L) t k.val.val)
  rw [he]; exact map_pow μ _ _

theorem pgl2_propertyR (p f : ℕ) [Fact p.Prime] [NeZero f] : HasPropertyR (PGL(2,GaloisField p f)) := by
  apply lem_2_1_basics_proved.2.2.mpr
  intro l hl hd
  let : Fact l.Prime := ⟨hl⟩
  by_cases he : l = p
  · subst l; exact pgl_at_defining_prime (p := p) (f := f)
  · exact nondefining_local _ (r := p) (MonoidHom.id _) Function.injective_id hd he

theorem psl2_propertyR_iff (p f : ℕ) [Fact p.Prime] [NeZero f] :
    HasPropertyR (PSL(2,GaloisField p f)) ↔ p = 2 ∨ f ≤ 2 := by
  constructor
  · intro h; by_contra! hfalse
    exact psl2_odd_high_degree_exclusion hfalse.1 hfalse.2 h
  · rintro (rfl | hsmall)
    · let L := GaloisField 2 f
      have hi : Function.Injective (fun u : Lˣ => u^2) := by
        intro u v h; rcases Units.sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
        · exact h
        · simpa [Units.ext_iff,CharTwo.neg_eq] using h
      let e := MulEquiv.ofBijective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := L))
        ⟨Matrix.ProjectiveSpecialLinearGroup.toPGL_injective, Matrix.ProjectiveSpecialLinearGroup.toPGL_surj_of_roots
          (fun r => by simpa only [Fintype.card_fin] using (Finite.injective_iff_surjective (f := fun u : Lˣ => u^2)).mp hi r)⟩
      exact hasPropertyR_of_mulEquiv e (pgl2_propertyR 2 f)
    · apply lem_2_1_basics_proved.2.2.mpr
      intro l hl hd
      let : Fact l.Prime := ⟨hl⟩
      by_cases he : l = p
      · subst l
        have hf := NeZero.ne f
        rcases (show f = 1 ∨ f = 2 by omega) with rfl|rfl
        · let L := GaloisField p 1
          let U := (upperPSL L).range
          have hc : Nat.card U = p^1 := (Nat.card_congr (MonoidHom.ofInjective (upperPSL_injective L)).symm.toEquiv).trans
            (GaloisField.card p 1 (by decide))
          let P := (IsPGroup.of_card hc).toSylow (translation_sylow_index (by decide : 1 ≠ 0))
          have hcy : IsCyclic P := isCyclic_of_prime_card (p := p) (show Nat.card U = p by simpa using hc)
          intro χ hχ
          obtain ⟨a,ha,b,hb,h'⟩ := hasLocalFullCyclicInd_of_isCyclic_sylow hl P hcy χ hχ
          exact ⟨0,a,ha,b,hb,by simpa using h'⟩
        · by_cases h2 : p = 2
          · subst p
            have hR := pgl2_propertyR 2 2
            let L := GaloisField 2 2
            have hs : Function.Surjective (fun a : Lˣ => a^2) :=
              (Finite.injective_iff_surjective (f := fun a : Lˣ => a^2)).mp fun a b hab =>
                (Units.sq_eq_sq_iff_eq_or_eq_neg.mp hab).elim id (fun h => by simpa [Units.ext_iff,CharTwo.neg_eq] using h)
            let e := MulEquiv.ofBijective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := L))
              ⟨Matrix.ProjectiveSpecialLinearGroup.toPGL_injective,Matrix.ProjectiveSpecialLinearGroup.toPGL_surj_of_roots (fun r => by simpa only [Fintype.card_fin] using hs r)⟩
            exact lem_2_1_basics_proved.2.2.mp (hasPropertyR_of_mulEquiv e hR) 2 hl hd
          · exact psl_quadratic_local h2
      · exact nondefining_local _ (r := p) Matrix.ProjectiveSpecialLinearGroup.toPGL Matrix.ProjectiveSpecialLinearGroup.toPGL_injective hd he

end ProjectiveCentralizers


section FiveLetters
open Matrix
variable (K : Type*) [Field K]

private def pointVector : Option K → (Fin 2 → K)
  | none => ![1,0]
  | some x => ![x,1]
private def pointOf (v : Fin 2 → K) : Option K := if v 1 = 0 then none else some (v 0/v 1)

private lemma pointVector_ne (x : Option K) : pointVector K x ≠ 0 := by
  cases x with
  | none => exact fun h => one_ne_zero (congrFun h 0)
  | some a => exact fun h => one_ne_zero (congrFun h 1)

private lemma pointOf_vector (x : Option K) : pointOf K (pointVector K x) = x := by
  cases x <;> simp [pointOf,pointVector]

private lemma vector_normalized {v : Fin 2 → K} (hv : v ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ v = a • pointVector K (pointOf K v) := by
  by_cases h : v 1 = 0
  · refine ⟨v 0,fun h0 => hv (by ext i; fin_cases i <;> simp [h,h0]),?_⟩
    ext i; fin_cases i <;> simp [pointOf,pointVector,h]
  · refine ⟨v 1,h,?_⟩
    ext i; fin_cases i <;> simp [pointOf,pointVector,h]; field_simp

private lemma pointOf_scale (a : K) (ha : a ≠ 0) (v : Fin 2 → K) : pointOf K (a • v) = pointOf K v := by
  by_cases h : v 1 = 0 <;> simp [pointOf,h,ha]; field_simp

private def mobVal (B : GL (Fin 2) K) (x : Option K) := pointOf K (B.val *ᵥ pointVector K x)

private lemma mobVal_one (x : Option K) : mobVal K 1 x = x := by simpa [mobVal] using pointOf_vector K x
private lemma mobVal_mul (B C : GL (Fin 2) K) (x : Option K) :
    mobVal K (B*C) x = mobVal K B (mobVal K C x) := by
  have hv : C.val *ᵥ pointVector K x ≠ 0 := fun h => pointVector_ne K x
    (Matrix.mulVec_injective_of_isUnit C.isUnit (h.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨a,ha,he⟩ := vector_normalized K hv
  unfold mobVal
  rw [Units.val_mul,← mulVec_mulVec]
  conv_lhs => rw [he,mulVec_smul,pointOf_scale K a ha]

private def mobGL : GL (Fin 2) K →* Perm (Option K) where
  toFun B := {
    toFun := mobVal K B
    invFun := mobVal K B⁻¹
    left_inv x := by rw [← mobVal_mul,inv_mul_cancel,mobVal_one]
    right_inv x := by rw [← mobVal_mul,mul_inv_cancel,mobVal_one] }
  map_one' := Equiv.ext (mobVal_one K)
  map_mul' B C := Equiv.ext (mobVal_mul K B C)

private def mobPGL : PGL(2,K) →* Perm (Option K) :=
  Matrix.ProjGenLinGroup.lift (mobGL K) (MonoidHom.ext fun u => Equiv.ext fun x => by
    change pointOf K ((GeneralLinearGroup.scalar (Fin 2) u).val *ᵥ pointVector K x) = x
    simpa [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply] using (pointOf_scale K (u:K) u.ne_zero (pointVector K x)).trans (pointOf_vector K x))

private def swapGL : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero !![(0:K),1;1,0] (by simp [det_fin_two])

private lemma pgl_generated (S : Subgroup (PGL(2,K)))
    (hu : ∀ t : K, upperPGL K (.ofAdd t) ∈ S) (hd : ∀ a : Kˣ, diagProj K a ∈ S)
    (hw : Matrix.ProjGenLinGroup.mk (swapGL K) ∈ S) : S = ⊤ := by
  apply top_unique; intro x _
  induction x using Matrix.ProjGenLinGroup.induction_on with | mk B =>
  let a := B.val 0 0; let b := B.val 0 1; let c := B.val 1 0; let d := B.val 1 1
  have hmat : B.val = !![a,b;c,d] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdet : a*d-b*c ≠ 0 := by simpa [det_fin_two,a,b,c,d] using B.det_ne_zero
  by_cases hc : c = 0
  · have hprod : a*d ≠ 0 := by simpa [hc] using hdet
    let u := Units.mk0 (a/d) (div_ne_zero (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod))
    have h : upperPGL K (.ofAdd (b/d))*diagProj K u = Matrix.ProjGenLinGroup.mk B := by
      apply proj_eq_of_scale K (A := (upperSL K (.ofAdd (b/d))).toGL * diagLift K u)
        (Units.mk0 d (right_ne_zero_of_mul hprod))
      intro i j
      change (!![1,b/d;0,1] * !![a/d,0;0,1]) i j * d = B.val i j
      fin_cases i <;> fin_cases j <;> simp only [hmat] <;> simp [mul_apply,Fin.sum_univ_two,right_ne_zero_of_mul hprod,hc]
    exact h ▸ S.mul_mem (hu _) (hd _)
  · let s := b/c - (a/c)*(d/c)
    have hs : s ≠ 0 := by dsimp [s]; intro h; apply hdet; field_simp at h; linear_combination -h
    let u := Units.mk0 s hs
    have h : upperPGL K (.ofAdd (a/c))*diagProj K u*Matrix.ProjGenLinGroup.mk (swapGL K)*upperPGL K (.ofAdd (d/c)) =
        Matrix.ProjGenLinGroup.mk B := by
      apply proj_eq_of_scale K (A := (upperSL K (.ofAdd (a/c))).toGL * diagLift K u * swapGL K * (upperSL K (.ofAdd (d/c))).toGL)
        (Units.mk0 c hc)
      intro i j
      change (!![1,a/c;0,1]*!![s,0;0,1]*!![(0:K),1;1,0]*!![1,d/c;0,1]) i j * c = B.val i j
      fin_cases i <;> fin_cases j <;> simp only [hmat] <;> simp [mul_apply,Fin.sum_univ_two,s,hc]
    exact h ▸ S.mul_mem (S.mul_mem (S.mul_mem (hu _) (hd _)) hw) (hu _)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev F5 := ZMod 5
private def matching (b : F5) : Option F5 → Option F5
  | none => some b
  | some x => if x = b then none else some (2*b-x)

private lemma matching_unique {b c : F5} (h : matching b = matching c) : b = c :=
  Option.some.inj (congrFun h none)

private def preserves (g : Perm (Option F5)) : Prop :=
  ∀ b, ∃ c, ∀ x, g (matching b x) = matching c (g x)

private lemma label_unique (g : Perm (Option F5)) (b c d : F5)
    (hc : ∀ x, g (matching b x) = matching c (g x))
    (hd : ∀ x, g (matching b x) = matching d (g x)) : c = d :=
  matching_unique (funext fun x => by obtain ⟨y,rfl⟩ := g.surjective x; exact (hc y).symm.trans (hd y))

private def label (g : Perm (Option F5)) (h : preserves g) (b : F5) := (h b).choose

private lemma label_injective (g : Perm (Option F5)) (h : preserves g) : Function.Injective (label g h) := by
  intro b c he
  apply matching_unique; funext x; apply g.injective
  exact ((h b).choose_spec x).trans ((congrArg (fun i => matching i (g x)) he).trans ((h c).choose_spec x).symm)

private def preserveGroup : Subgroup (Perm (Option F5)) where
  carrier := {g | preserves g}
  one_mem' b := ⟨b,fun _ => rfl⟩
  mul_mem' := by
    intro g h hg hh b; obtain ⟨c,hc⟩ := hh b; obtain ⟨d,hd⟩ := hg c
    exact ⟨d,fun x => (congrArg g (hc x)).trans (hd _)⟩
  inv_mem' := by
    intro g hg b
    obtain ⟨c,hc⟩ := (Finite.injective_iff_surjective (f := label g hg)).mp (label_injective g hg) b
    refine ⟨c,fun x => ?_⟩
    apply g.injective
    change g (g.symm _) = g (matching c (g.symm x))
    rw [g.apply_symm_apply,(hg c).choose_spec,g.apply_symm_apply]
    exact congrArg (fun i => matching i x) hc.symm


private theorem mob_translate (t : K) (x : Option K) :
    mobVal K (upperSL K (.ofAdd t)).toGL x = x.map (t+·) := by
  cases x with
  | none =>
    change pointOf K (!![1,t;0,1] *ᵥ ![1,0]) = none
    simp [pointOf,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  | some a =>
    change pointOf K (!![1,t;0,1] *ᵥ ![a,1]) = some (t+a)
    simp [pointOf,Matrix.mulVec,dotProduct,Fin.sum_univ_two,add_comm]

private theorem mob_scale (a : Kˣ) (x : Option K) :
    mobVal K (diagLift K a) x = x.map ((a:K)*·) := by
  cases x with
  | none =>
    change pointOf K (!![(a:K),0;0,1] *ᵥ ![1,0]) = none; simp [pointOf,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  | some z =>
    change pointOf K (!![(a:K),0;0,1] *ᵥ ![z,1]) = some ((a:K)*z); simp [pointOf,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private def invPoint : Option K → Option K
  | none => some 0
  | some a => if a = 0 then none else some a⁻¹

private theorem mob_swap (x : Option K) : mobVal K (swapGL K) x = invPoint K x := by
  cases x with
  | none => simp [mobVal,pointVector,pointOf,swapGL,Matrix.mulVec,dotProduct,Fin.sum_univ_two,invPoint]
  | some a => simp [mobVal,pointVector,pointOf,swapGL,Matrix.mulVec,dotProduct,Fin.sum_univ_two,invPoint]

private lemma preserve_translate (t : F5) : preserves ((mobGL F5) (upperSL F5 (.ofAdd t)).toGL) := by
  intro b; refine ⟨t+b,fun x => ?_⟩
  change mobVal _ _ _ = matching _ (mobVal _ _ _)
  rw [mob_translate,mob_translate]
  cases x with
  | none => rfl
  | some z => by_cases he : z = b <;> simp [matching,he]; ring

private lemma preserve_diag (a : F5ˣ) : preserves ((mobGL F5) (diagLift F5 a)) := by
  intro b; refine ⟨(a:F5)*b,fun x => ?_⟩
  change mobVal _ _ _ = matching _ (mobVal _ _ _); rw [mob_scale,mob_scale]
  cases x with
  | none => rfl
  | some z => by_cases he : z = b <;> simp [matching,he,a.ne_zero]; ring

private lemma preserve_swap : preserves ((mobGL F5) (swapGL F5)) := by
  let invP : Option F5 → Option F5 := fun x => match x with
    | none => some 0
    | some a => if a = 0 then none else some (a^3)
  have hh (x : Option F5) : mobVal F5 (swapGL F5) x = invP x := by
    rw [mob_swap]
    cases x with
    | none => rfl
    | some a =>
      by_cases ha : a = 0 <;> simp [invPoint,invP,ha]
      have hp : a^4 = 1 := ZMod.pow_card_sub_one_eq_one ha
      exact inv_eq_of_mul_eq_one_right (by simpa [pow_succ'] using hp)
  have htable : ∀ b : F5, ∃ c : F5, ∀ x : Option F5, invP (matching b x) = matching c (invP x) := by decide
  intro b; obtain ⟨c,hc⟩ := htable b
  exact ⟨c,fun x => (hh _).trans ((hc x).trans (congrArg (matching c) (hh x).symm))⟩

private lemma preserves_all_five (x : PGL(2,F5)) : preserves (mobPGL F5 x) := by
  let S := preserveGroup.comap (mobPGL F5)
  have h := pgl_generated F5 S preserve_translate preserve_diag preserve_swap
  exact h.ge (mem_top x)

@[instance_reducible] private def fiveAction : MulAction (PGL(2,F5)) F5 where
  smul g b := label _ (preserves_all_five g) b
  one_smul b := label_unique _ b _ _ ((preserves_all_five 1 b).choose_spec) (fun x => by simp)
  mul_smul g h b := label_unique _ b _ _ ((preserves_all_five (g*h) b).choose_spec) (fun x => by
    rw [map_mul]; change (mobPGL F5 g) ((mobPGL F5 h) _) = _
    rw [(preserves_all_five h b).choose_spec,(preserves_all_five g _).choose_spec]; rfl)


private theorem mobPGL_injective : Function.Injective (mobPGL K) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk B =>
  have h (x : Option K) : mobVal K B x = x := Equiv.congr_fun hg x
  have hc := h none
  simp [mobVal,pointOf,pointVector,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at hc
  have hdet := B.det_ne_zero
  simp only [det_fin_two,hc,mul_zero,sub_zero] at hdet
  have hd := right_ne_zero_of_mul hdet
  have hb := h (some 0)
  simp [mobVal,pointOf,pointVector,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hc,hd] at hb
  have ha := h (some 1)
  simp [mobVal,pointOf,pointVector,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hc,hd,hb,div_eq_one_iff_eq hd] at ha
  symm
  apply proj_eq_of_scale K (A := 1) (Units.mk0 (B.val 1 1) hd)
  intro i j; fin_cases i <;> fin_cases j <;> simp [hc,hb,ha]

/-- The five matchings of the six points of the projective line give the exceptional
degree-five permutation action. A permutation fixing every matching fixes infinity
and hence the unique partner of infinity in each matching. -/
private theorem matching_faithful (s : Perm (Option F5))
    (h : ∀ b x, s (matching b x) = matching b (s x)) : s = 1 := by
  let v := s none
  have hv (x : F5) : s (some x) = matching x v := h x none
  let τ (u y : Option F5) : Option F5 := y.elim u (fun b => matching b u)
  have he (x : Option F5) : s x = τ v x := by cases x with | none => rfl | some a => exact hv a
  have ht : ∀ u : Option F5, (∀ b x, τ u (matching b x) = matching b (τ u x)) → u = none := by decide
  have hnone := ht v (fun b x => (he _).symm.trans ((h b x).trans (congrArg (matching b) (he x))))
  apply Equiv.ext; intro x
  rw [he,hnone]; cases x <;> rfl

theorem pgl_five_symmetric : Nonempty (PGL(2,ZMod 5) ≃* Perm (Fin 5)) := by
  let inst := fiveAction
  let f := MulAction.toPermHom (PGL(2,F5)) F5
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_one _).mpr; intro g h
    apply mobPGL_injective F5
    rw [map_one]
    apply matching_faithful; intro b x
    have hh : label _ (preserves_all_five g) b = b := Equiv.congr_fun h b
    exact ((preserves_all_five g b).choose_spec x).trans (congrArg (fun i => matching i (mobPGL F5 g x)) hh)
  let e := (Finite.equivFinOfCardEq (Nat.card_zmod 5)).permCongrHom
  refine ⟨(MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf,?_⟩)).trans e⟩
  rw [pgl_order,Nat.card_perm,Nat.card_zmod]; decide

theorem alternatingFive_psl_five : Nonempty (alternatingGroup (Fin 5) ≃* PSL(2,ZMod 5)) := by
  let L := ZMod 5
  have : IsSimpleGroup (PSL(2,L)) := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by change 4 ≤ Nat.card (ZMod 5); simp)
  have hroots : Nat.card (rootsOfUnity 2 L) = 2 := by
    apply IsPrimitiveRoot.card_rootsOfUnity (ζ := (-1 : L)); exact IsPrimitiveRoot.neg_one 5 (by decide)
  have hcard := psl2_card_times_roots L
  rw [hroots,show Nat.card L = 5 from Nat.card_zmod 5] at hcard
  have hc : Nat.card (PSL(2,L)) = 60 := by omega
  let e := pgl_five_symmetric.some
  let f := e.toMonoidHom.comp Matrix.ProjectiveSpecialLinearGroup.toPGL
  change Nat.card (PSL(2,ZMod 5)) = 60 at hc
  refine simple_of_faithful_degree (by omega) ?_ f (e.injective.comp Matrix.ProjectiveSpecialLinearGroup.toPGL_injective)
  rw [hc,nat_card_alternatingGroup,Nat.card_fin]; decide


private def frobPoint (p f : ℕ) [Fact p.Prime] : Perm (Option (GaloisField p f)) :=
  (galoisFrobEquiv p f).toEquiv.optionCongr

private lemma mob_none (B : GL (Fin 2) K) : mobVal K B none =
    if B.val 1 0 = 0 then none else some (B.val 0 0/B.val 1 0) := by
  simp [mobVal,pointOf,pointVector,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private lemma mob_some (B : GL (Fin 2) K) (t : K) : mobVal K B (some t) =
    if B.val 1 0*t + B.val 1 1 = 0 then none else some ((B.val 0 0*t+B.val 0 1)/(B.val 1 0*t+B.val 1 1)) := by
  simp [mobVal,pointOf,pointVector,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private abbrev mobSL (K : Type*) [Field K] :=
  (mobPGL K).comp (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K))

private theorem frob_mobSL {p f : ℕ} [Fact p.Prime] (t : PSL(2,GaloisField p f)) :
    mobSL (GaloisField p f) (frobAutoPSL2 p f t) =
      (MulAut.conj (frobPoint p f)) (mobSL (GaloisField p f) t) := by
  let L := GaloisField p f
  let ρ := galoisFrobEquiv p f
  obtain ⟨B,rfl⟩ := QuotientGroup.mk_surjective t
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply Equiv.ext; intro x
  change mobVal L (frobAutoSL2 p f B).toGL (x.map ρ) = (mobVal L B.toGL x).map ρ
  have hB (i j : Fin 2) : (frobAutoSL2 p f B).toGL.val i j = ρ (B.toGL.val i j) := rfl
  cases x with
  | none => simp only [Option.map_none,mob_none,hB]; split_ifs with h h' h' <;> simp_all
  | some u =>
    simp only [Option.map_some,mob_some,hB,← ρ.map_mul,← ρ.map_add]
    split_ifs with h h' h' <;> simp_all
    · exact h' (ρ.injective (by simpa only [map_add,map_mul,map_zero] using h))
    · exact h (by simpa only [map_add,map_mul,map_zero] using congrArg ρ h')

private lemma mob_fixes_three (z : PGL(2,K)) (h0 : mobPGL K z none = none)
    (h1 : mobPGL K z (some 0) = some 0) (h2 : mobPGL K z (some 1) = some 1) : z = 1 := by
  induction z using Matrix.ProjGenLinGroup.induction_on with | mk B =>
  change mobVal K B none = _ at h0; rw [mob_none] at h0
  have hc : B.val 1 0 = 0 := by split at h0 <;> simp_all
  have hdet := B.det_ne_zero; simp only [det_fin_two,hc,mul_zero,sub_zero] at hdet
  have hd := right_ne_zero_of_mul hdet
  change mobVal K B (some 0) = _ at h1; simp [mob_some,hc,hd] at h1
  change mobVal K B (some 1) = _ at h2; simp [mob_some,hc,hd,h1,div_eq_one_iff_eq hd] at h2
  symm; apply proj_eq_of_scale K (A := 1) (Units.mk0 (B.val 1 1) hd)
  intro i j; fin_cases i <;> fin_cases j <;> simp [hc,h1,h2]

theorem symmetric_five_field_extension : Nonempty (Perm (Fin 5) ≃* PSL2FieldExt 2) := by
  let L := GaloisField 2 2
  let F := frobPoint 2 2
  let s := mobSL L
  have hF : F^2 = 1 := by
    apply Equiv.ext; rintro (_|a)
    · rfl
    · change some (((galoisFrobEquiv 2 2)^2) a) = some a
      rw [galoisFrobEquiv_pow_eq_one 2 2 (by decide)]; rfl
  let φ : Multiplicative (ZMod 2) →* Perm (Option L) := {
    toFun i := F^i.toAdd.val
    map_one' := by simp
    map_mul' i j := by
      simp only [toAdd_mul,ZMod.val_add,← pow_add]
      have he := Nat.div_add_mod (i.toAdd.val+j.toAdd.val) 2
      conv_rhs => rw [← he,pow_add,pow_mul,hF,one_pow,one_mul] }
  let ρ := zmodAutAction 2 (by decide) (frobAutoPSL2 2 2) (frobAutoPSL2_pow_eq_one 2 2 (by decide))
  have compat (g : Multiplicative (ZMod 2)) : s.comp (ρ g).toMonoidHom = (MulAut.conj (φ g)).toMonoidHom.comp s := by
    apply MonoidHom.ext; intro t
    change s (((frobAutoPSL2 2 2)^g.toAdd.val) t) = (MulAut.conj (F^g.toAdd.val)) (s t)
    have hk := ZMod.val_lt g.toAdd
    rcases (show g.toAdd.val = 0 ∨ g.toAdd.val = 1 by omega) with h|h
    · simp [h]
    · simpa [h,s,F] using frob_mobSL t
  let j : PSL2FieldExt 2 →* Perm (Option L) := SemidirectProduct.lift s φ compat
  have hq : Nat.card L = 4 := GaloisField.card 2 2 (by decide)
  have hne : F ≠ 1 := by
    intro he
    obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
    have hh := Equiv.congr_fun he (some (u:L))
    change some ((u:L)^2) = some (u:L) at hh
    have h1 : (u:L) = 1 := mul_left_cancel₀ u.ne_zero (by simpa [pow_two] using (Option.some.inj hh).trans (mul_one _).symm)
    rw [show u = 1 from Units.ext h1,orderOf_one,Nat.card_units,hq] at hu; contradiction
  have hnot (a : PSL(2,L)) : s a ≠ F := by
    intro ha
    let x := Matrix.ProjectiveSpecialLinearGroup.toPGL a
    have hl : mobPGL L x = F := ha
    have he := mob_fixes_three L x (by rw [hl]; rfl)
      (by rw [hl]; change some ((0:L)^2) = some 0; simp)
      (by rw [hl]; change some ((1:L)^2) = some 1; simp)
    exact hne (hl.symm.trans (he ▸ map_one _))
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_one j).mpr; rintro ⟨a,r⟩ h
    change s a * F^r.toAdd.val = 1 at h
    have hr := ZMod.val_lt r.toAdd
    rcases (show r.toAdd.val = 0 ∨ r.toAdd.val = 1 by omega) with h0|h1
    · simp [h0] at h
      have ha := (mobPGL_injective L).comp Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
      apply SemidirectProduct.ext
      · exact ha (h.trans (map_one s).symm)
      · exact Multiplicative.toAdd.injective (by simpa using congrArg (fun i : ℕ => (i:ZMod 2)) h0)
    · rw [h1,pow_one] at h
      exact False.elim ((hnot a) ((eq_inv_of_mul_eq_one_left h).trans ((inv_eq_of_mul_eq_one_left (pow_two F ▸ hF)))))
  let e : Option L ≃ Fin 5 := Finite.equivFinOfCardEq (by simp [hq])
  have hs : Nat.card (PSL(2,L)) = 60 := by
    have h := psl2_card_times_roots L
    rw [roots_two_char_two,mul_one,hq] at h; exact h
  have hsize : Nat.card (PSL2FieldExt 2) = Nat.card (Perm (Option L)) := by
    rw [SemidirectProduct.card,hs,Nat.card_perm]; change 60*Nat.card (ZMod 2) = _
    simp [hq,Nat.factorial]
  exact ⟨((MulEquiv.ofBijective j ((Nat.bijective_iff_injective_and_card j).mpr ⟨hj,hsize⟩)).trans e.permCongrHom).symm⟩


private def weylSL : SL(2,K) := ⟨!![0,-(1:K);1,0],by simp [det_fin_two]⟩

private theorem psl_generated (S : Subgroup (PSL(2,K))) (hu : ∀ t : K, upperPSL K (.ofAdd t) ∈ S)
    (hw : QuotientGroup.mk (weylSL K) ∈ S) : S = ⊤ := by
  apply top_unique
  rintro x _
  obtain ⟨M,rfl⟩ := QuotientGroup.mk_surjective x
  apply Matrix.SL2.transvection_induction (fun M => (QuotientGroup.mk M : PSL(2,K)) ∈ S) _ (fun _ _ => S.mul_mem) M
  intro i j hij t
  fin_cases i <;> fin_cases j <;> try contradiction
  · have he : SpecialLinearGroup.transvection hij t = upperSL K (.ofAdd t) := by
      apply Subtype.ext
      change 1 + Matrix.single (0 : Fin 2) 1 t = !![1,t;0,1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single]
    rw [he]; exact hu t
  · have he : SpecialLinearGroup.transvection hij t * weylSL K = weylSL K * upperSL K (.ofAdd (-t)) := by
      apply Subtype.ext
      change (1+Matrix.single (1 : Fin 2) 0 t)*!![0,-(1:K);1,0] = !![0,-(1:K);1,0]*!![1,-t;0,1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two]
    let φ := QuotientGroup.mk' (center SL(2,K))
    have he' := congrArg φ he
    rw [map_mul,map_mul] at he'
    change φ (SpecialLinearGroup.transvection hij t) ∈ S
    rw [eq_mul_inv_iff_mul_eq.mpr he']
    exact S.mul_mem (S.mul_mem hw (hu (-t))) (S.inv_mem hw)

end FiveLetters

section Fano
open Matrix

private def weylPoint (K : Type*) [Field K] [DecidableEq K] (x : Option K) : Option K :=
  match x with | none => some 0 | some t => if t = 0 then none else some (-t⁻¹)
private lemma mob_weyl (K : Type*) [Field K] [DecidableEq K] (x : Option K) :
    mobVal K (weylSL K).toGL x = weylPoint K x := by
  cases x with
  | none => change pointOf K (!![0,-(1:K);1,0] *ᵥ ![1,0]) = some 0; simp [pointOf,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  | some a => change pointOf K (!![0,-(1:K);1,0] *ᵥ ![a,1]) = _; simp [pointOf,Matrix.mulVec,dotProduct,Fin.sum_univ_two,weylPoint,div_eq_mul_inv]

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F7 := ZMod 7
private abbrev V8 := Fin 3 → ZMod 2
private def binaryPoint : Option F7 → V8
  | none => 0
  | some z => ![![1,0,0],![0,1,0],![0,0,1],![1,1,0],![0,1,1],![1,1,1],![1,0,1]] ⟨z.val,ZMod.val_lt z⟩

private def binaryEquiv : Option F7 ≃ V8 := Equiv.ofBijective binaryPoint
  ((Nat.bijective_iff_injective_and_card _).mpr ⟨(by decide : ∀ x y, binaryPoint x = binaryPoint y → x = y),by simp [F7,V8]⟩)

private def affPerm : (V8 ≃ᵃ[ZMod 2] V8) →* Perm V8 where
  toFun a := a.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl
private theorem affPerm_inj : Function.Injective affPerm := fun _ _ h => AffineEquiv.ext (Equiv.congr_fun h)

private def glBinary : GL (Fin 3) (ZMod 2) ≃* (V8 ≃ₗ[ZMod 2] V8) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

private def shiftMatrix : GL (Fin 3) (ZMod 2) :=
  GeneralLinearGroup.mkOfDetNeZero !![0,0,1;1,0,1;0,1,0] (by decide)
private def flipMatrix : GL (Fin 3) (ZMod 2) :=
  GeneralLinearGroup.mkOfDetNeZero !![1,0,0;0,0,1;0,1,0] (by decide)

private theorem glBinary_apply (B : GL (Fin 3) (ZMod 2)) (x : V8) : glBinary B x = B.val *ᵥ x :=
  Matrix.toLin'_apply B.val x

private def binaryAction : PSL(2,F7) →* Perm V8 :=
  binaryEquiv.permCongrHom.toMonoidHom.comp (mobSL F7)
private def binaryShift := (glBinary shiftMatrix).toAffineEquiv
private def binaryFlip := (glBinary flipMatrix).toAffineEquiv.trans (AffineEquiv.constVAdd (ZMod 2) V8 ![1,0,0])

private theorem binaryShift_image :
    binaryAction (upperPSL F7 (.ofAdd 1)) = affPerm binaryShift := by
  apply Equiv.ext; intro v; obtain ⟨x,rfl⟩ := binaryEquiv.surjective v
  change binaryEquiv (mobVal F7 (upperSL F7 (.ofAdd 1)).toGL (binaryEquiv.symm (binaryEquiv x))) =
    glBinary shiftMatrix (binaryPoint x)
  rw [Equiv.symm_apply_apply,mob_translate,glBinary_apply]
  have ht : ∀ x : Option F7, binaryPoint (x.map (1+·)) = shiftMatrix.val *ᵥ binaryPoint x := by decide
  exact ht x

private theorem binaryFlip_image :
    binaryAction (QuotientGroup.mk (weylSL F7)) = affPerm binaryFlip := by
  apply Equiv.ext; intro v; obtain ⟨x,rfl⟩ := binaryEquiv.surjective v
  change binaryEquiv (mobVal F7 (weylSL F7).toGL (binaryEquiv.symm (binaryEquiv x))) =
    ![1,0,0]+glBinary flipMatrix (binaryPoint x)
  rw [Equiv.symm_apply_apply,mob_weyl,glBinary_apply]
  let inv7 (x : Option F7) : Option F7 := x.elim (some 0) (fun a => if a=0 then none else some (-a^5))
  have h7 : weylPoint F7 x = inv7 x := by
    cases x with
    | none => rfl
    | some a =>
      by_cases h : a=0 <;> simp [weylPoint,inv7,h]
      exact inv_eq_of_mul_eq_one_right (by simpa [pow_succ'] using ZMod.pow_card_sub_one_eq_one h)
  rw [h7]
  have ht : ∀ x : Option F7, binaryPoint (inv7 x) = ![1,0,0]+flipMatrix.val *ᵥ binaryPoint x := by decide
  exact ht x

private def fanoRepresentation : PSL(2,F7) →* GL (Fin 3) (ZMod 2) := by
  let B := affPerm.range.comap binaryAction
  have htop : B = ⊤ := psl_generated F7 B (fun t => ?_) ⟨binaryFlip,binaryFlip_image.symm⟩
  · let τ := ((MonoidHom.ofInjective affPerm_inj).symm.toMonoidHom).comp
      (binaryAction.codRestrict affPerm.range (fun g => htop.ge (mem_top g)))
    exact glBinary.symm.toMonoidHom.comp (AffineEquiv.linearHom.comp τ)
  · have h1 : upperPSL F7 (.ofAdd 1) ∈ B := ⟨binaryShift,binaryShift_image.symm⟩
    have he : Multiplicative.ofAdd t = (Multiplicative.ofAdd (1 : F7))^t.val := by
      apply Multiplicative.toAdd.injective; change t = t.val • (1 : F7); simp [nsmul_eq_mul]
    rw [he,map_pow]; exact B.pow_mem h1 _

private lemma fano_shift : fanoRepresentation (upperPSL F7 (.ofAdd 1)) = shiftMatrix := by
  let g := upperPSL F7 (.ofAdd 1)
  let a := (MonoidHom.ofInjective affPerm_inj).symm ⟨binaryAction g, ⟨binaryShift,binaryShift_image.symm⟩⟩
  have ha : a = binaryShift := by
    apply affPerm_inj
    exact (congrArg Subtype.val ((MonoidHom.ofInjective affPerm_inj).apply_symm_apply _)).trans binaryShift_image
  change glBinary.symm a.linear = shiftMatrix
  rw [ha]; exact glBinary.symm_apply_apply _

theorem psl_three_two_seven : Nonempty (PSL(3,ZMod 2) ≃* PSL(2,ZMod 7)) := by
  have : IsSimpleGroup PSL(2,F7) := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by change 4 ≤ Nat.card (ZMod 7); simp)
  have hk : fanoRepresentation.ker = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right fun ht => by
    have h1 := congrArg (fun f : PSL(2,F7) →* GL (Fin 3) (ZMod 2) => f (upperPSL F7 (.ofAdd 1))) (MonoidHom.ker_eq_top_iff.mp ht)
    rw [fano_shift] at h1
    exact (by decide : (0:ZMod 2) ≠ 1) (congrArg (fun M : GL (Fin 3) (ZMod 2) => M.val 0 0) h1)
  have hcard := psl2_card_times_roots F7
  have hr : Nat.card (rootsOfUnity 2 F7) = 2 := (IsPrimitiveRoot.neg_one 7 (by decide) : IsPrimitiveRoot (-1:F7) 2).card_rootsOfUnity
  rw [hr,Nat.card_zmod] at hcard
  have hgl : Nat.card (GL (Fin 3) (ZMod 2)) = 168 := by rw [Matrix.card_GL_field]; decide
  let f := MulEquiv.ofBijective fanoRepresentation ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨(MonoidHom.ker_eq_bot_iff _).mp hk,by omega⟩)
  have : Subsingleton (ZMod 2)ˣ := Nat.card_eq_one_iff_unique.mp (by simp) |>.1
  let e := MulEquiv.ofBijective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 3) (R := ZMod 2))
    ⟨Matrix.ProjectiveSpecialLinearGroup.toPGL_injective,Matrix.ProjectiveSpecialLinearGroup.toPGL_surj_of_roots
      (fun _ => ⟨1,Subsingleton.elim _ _⟩)⟩
  have hker : (Matrix.ProjGenLinGroup.mk (n := Fin 3) (R := ZMod 2)).ker = ⊥ := by
    rw [Matrix.ProjGenLinGroup.ker_mk,GeneralLinearGroup.center_eq_range_scalar]
    exact MonoidHom.range_eq_bot_iff.mpr (MonoidHom.ext fun x => by rw [Subsingleton.elim x 1,map_one]; rfl)
  let j := MulEquiv.ofBijective (Matrix.ProjGenLinGroup.mk (n := Fin 3) (R := ZMod 2))
    ⟨(MonoidHom.ker_eq_bot_iff _).mp hker,Matrix.ProjGenLinGroup.mk_surjective⟩
  exact ⟨(e.trans j.symm).trans f.symm⟩
end Fano



section SixLetters
open Matrix
private abbrev E9 := QuadraticAlgebra (ZMod 3) (-1) 0
local instance : Fact (∀ r : ZMod 3, r^2 ≠ -1+0*r) := ⟨by decide⟩
private instance fintypeE9 : Fintype E9 := Fintype.ofEquiv (ZMod 3 × ZMod 3) (QuadraticAlgebra.equivProd (-1) 0).symm
private def imag9 : E9 := ⟨0,1⟩

/-- Representatives, containing letter zero, of the ten unordered partitions of
six letters into triples. The two field coordinates index the nine finite points. -/
private def block9 (x : Option E9) (i : Fin 6) : Bool :=
  let mask : ℕ := match x with
    | none => 7
    | some t => ![11,49,13,19,41,21,35,25,37] ⟨t.re.val+3*t.im.val,by have := ZMod.val_lt t.re; have := ZMod.val_lt t.im; omega⟩
  mask.testBit i.val

private lemma block_separates : ∀ x y : Option E9,
    (∃ b : Bool, ∀ i, block9 y i = (block9 x i ^^ b)) → x = y := by decide

private def respectsBlocks (a : Perm (Fin 6)) (f : Option E9 → Option E9) : Prop :=
  ∀ x, ∃ b : Bool, ∀ i, block9 (f x) (a i) = (block9 x i ^^ b)

private def sixGraph : Subgroup (alternatingGroup (Fin 6) × PSL(2,E9)) where
  carrier := {w | respectsBlocks w.1.val (mobSL E9 w.2)}
  one_mem' := fun x => ⟨false,fun i => by simp⟩
  mul_mem' := by
    rintro ⟨a,g⟩ ⟨c,h⟩ ha hc x
    obtain ⟨b,hb⟩ := hc x
    obtain ⟨d,hd⟩ := ha (mobSL E9 h x)
    refine ⟨b ^^ d,fun i => ?_⟩
    change block9 (mobSL E9 (g*h) x) (a.val (c.val i)) = _
    rw [map_mul,Perm.mul_apply,hd,hb,Bool.xor_assoc]
  inv_mem' := by
    rintro ⟨a,g⟩ ha x
    obtain ⟨b,hb⟩ := ha ((mobSL E9 g).symm x)
    refine ⟨b,fun i => ?_⟩
    have h := hb (a.val.symm i)
    change block9 (mobSL E9 g⁻¹ x) (a.val.symm i) = _
    rw [map_inv]
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
    rw [h]; cases b <;> simp

private def evenTriple (a b c : Fin 6) (h1 : a ≠ b) (h2 : b ≠ c) : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap a b * Equiv.swap b c,by change Perm.sign _ = 1; simp [h1,h2]⟩

private def twoSwaps : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3,by change Perm.sign _ = 1; simp⟩

private lemma block_translate_one : respectsBlocks (evenTriple 0 1 2 (by decide) (by decide)).val
    (fun x => x.map ((1:E9)+·)) := by unfold respectsBlocks; decide
private lemma block_translate_imag : respectsBlocks (evenTriple 3 4 5 (by decide) (by decide)).val
    (fun x => x.map (imag9+·)) := by unfold respectsBlocks; decide
private lemma block_weyl : respectsBlocks twoSwaps.val (weylPoint E9) := by
  let w (x : Option E9) := x.elim (some 0) (fun b => if b=0 then none else some (-b^7))
  have hw (x : Option E9) : weylPoint E9 x = w x := by
    cases x with
    | none => rfl
    | some a =>
      by_cases h : a=0 <;> simp [w,weylPoint,h]
      have hc : Fintype.card E9 = 9 := by change Fintype.card (ZMod 3 × ZMod 3) = _; decide
      have hp := FiniteField.pow_card_sub_one_eq_one a h
      rw [hc] at hp
      exact inv_eq_of_mul_eq_one_right (by simpa [pow_succ'] using hp)
  have hT : respectsBlocks twoSwaps.val w := by unfold respectsBlocks; decide
  simpa only [funext hw] using hT

private def sixLeft := (MonoidHom.fst (alternatingGroup (Fin 6)) (PSL(2,E9))).comp sixGraph.subtype
private def sixRight := (MonoidHom.snd (alternatingGroup (Fin 6)) (PSL(2,E9))).comp sixGraph.subtype

private theorem sixLeft_inj : Function.Injective sixLeft := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨⟨a,g⟩,h⟩ he
  change a = 1 at he; subst a
  have hg : mobSL E9 g = 1 := Equiv.ext (fun x => (block_separates x _ (h x)).symm)
  have hi := (mobPGL_injective E9).comp Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  have h1 : g = 1 := hi (hg.trans (map_one (mobSL E9)).symm)
  subst g; rfl

private theorem sixRight_surj : Function.Surjective sixRight := by
  let S := sixRight.range
  apply sixRight.range_eq_top.mp
  have htrans {t : E9} (a : alternatingGroup (Fin 6)) (ha : respectsBlocks a.val (fun x => x.map (t+·))) :
      upperPSL E9 (.ofAdd t) ∈ S := by
    refine ⟨⟨⟨a,upperPSL E9 (.ofAdd t)⟩,fun x => ?_⟩,rfl⟩
    change ∃ b, ∀ i, block9 (mobVal E9 (upperSL E9 (.ofAdd t)).toGL x) (a.val i) = _
    rw [mob_translate]; exact ha x
  apply psl_generated
  · intro t
    have hdecomp : Multiplicative.ofAdd t = (Multiplicative.ofAdd (1:E9))^t.re.val * (Multiplicative.ofAdd imag9)^t.im.val := by
      apply Multiplicative.toAdd.injective
      change t = t.re.val • (1:E9) + t.im.val • imag9
      have hh : ∀ z : E9, z = z.re.val • (1:E9) + z.im.val • imag9 := by decide
      exact hh t
    rw [hdecomp,map_mul,map_pow,map_pow]
    exact S.mul_mem (S.pow_mem (htrans _ block_translate_one) _) (S.pow_mem (htrans _ block_translate_imag) _)
  · refine ⟨⟨⟨twoSwaps,QuotientGroup.mk (weylSL E9)⟩,fun x => ?_⟩,rfl⟩
    change ∃ b, ∀ i, block9 (mobVal E9 (weylSL E9).toGL x) (twoSwaps.val i) = _
    rw [mob_weyl]; exact block_weyl x

private def pslFieldCongr {K L : Type*} [Field K] [Field L] (e : K ≃+* L) : PSL(2,K) ≃* PSL(2,L) := by
  let h : SL(2,K) ≃* SL(2,L) := {
    toFun := Matrix.SpecialLinearGroup.map e.toRingHom
    invFun := Matrix.SpecialLinearGroup.map e.symm.toRingHom
    left_inv A := by ext i j; exact e.symm_apply_apply _
    right_inv A := by ext i j; exact e.apply_symm_apply _
    map_mul' := map_mul _ }
  exact QuotientGroup.congr _ _ h (Subgroup.map_center_eq h)

theorem alternatingSix_psl_nine : Nonempty (alternatingGroup (Fin 6) ≃* PSL(2,GaloisField 3 2)) := by
  let K := GaloisField 3 2
  have h9 : Nat.card E9 = 9 := (Nat.card_congr (QuadraticAlgebra.equivProd (-1) 0)).trans (by simp)
  let e : PSL(2,E9) ≃* PSL(2,K) := pslFieldCongr (GaloisField.algEquivGaloisField 3 2 h9).toRingEquiv
  have hroots : Nat.card (rootsOfUnity 2 K) = 2 := (IsPrimitiveRoot.neg_one 3 (by decide) : IsPrimitiveRoot (-1:K) 2).card_rootsOfUnity
  have hcard := psl2_card_times_roots K
  rw [hroots,show Nat.card K = 9 from GaloisField.card 3 2 (by decide)] at hcard
  have hs : Nat.card (PSL(2,E9)) = 360 := (Nat.card_congr e.toEquiv).trans (by omega)
  have ha : Nat.card (alternatingGroup (Fin 6)) = 360 := by rw [nat_card_alternatingGroup,Nat.card_fin]; decide
  have hle := Nat.card_le_card_of_injective sixLeft sixLeft_inj
  have hge := Nat.card_le_card_of_surjective sixRight sixRight_surj
  have he : Nat.card sixGraph = 360 := by omega
  let a := MulEquiv.ofBijective sixLeft ((Nat.bijective_iff_injective_and_card sixLeft).mpr ⟨sixLeft_inj,he.trans ha.symm⟩)
  let b := MulEquiv.ofBijective sixRight ((Nat.bijective_iff_surjective_and_card sixRight).mpr ⟨sixRight_surj,he.trans hs.symm⟩)
  exact ⟨(a.symm.trans b).trans e⟩
end SixLetters

theorem rem_1_4_classical_isoms_proved :
    Nonempty (alternatingGroup (Fin 5) ≃* PSL(2, GaloisField 2 2)) ∧
    Nonempty (alternatingGroup (Fin 5) ≃* PSL(2, ZMod 5)) ∧
    Nonempty (alternatingGroup (Fin 6) ≃* PSL(2, GaloisField 3 2)) ∧
    Nonempty (PSL(3, ZMod 2) ≃* PSL(2, ZMod 7)) ∧
    Nonempty (PGL(2, ZMod 5) ≃* Equiv.Perm (Fin 5)) ∧
    Nonempty (Equiv.Perm (Fin 5) ≃* PSL2FieldExt 2) :=
  ⟨alternatingFive_psl_four,alternatingFive_psl_five,alternatingSix_psl_nine,psl_three_two_seven,
   pgl_five_symmetric,symmetric_five_field_extension⟩


section OuterCoordinates
open Matrix SemidirectProduct

private abbrev squareUnits (K : Type*) [Field K] : Subgroup Kˣ := (powMonoidHom (α := Kˣ) 2).range
private abbrev squareClass (K : Type*) [Field K] := Kˣ ⧸ squareUnits K

private theorem squareClass_sq (K : Type*) [Field K] (x : squareClass K) : x^2 = 1 := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (squareUnits K) x
  rw [← map_pow,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  exact ⟨u,rfl⟩

private theorem squareClass_card (K : Type*) [Field K] [Finite K] : Nat.card (squareClass K) ∣ 2 := by
  have : IsCyclic (squareClass K) := isCyclic_of_surjective (QuotientGroup.mk' (squareUnits K))
    (QuotientGroup.mk'_surjective _)
  rw [← IsCyclic.exponent_eq_card]
  exact Monoid.exponent_dvd_of_forall_pow_eq_one (squareClass_sq K)

private def determinantClass (K : Type*) [Field K] : PGL(2,K) →* squareClass K :=
  QuotientGroup.lift (center _) ((QuotientGroup.mk' (squareUnits K)).comp GeneralLinearGroup.det) (by
    intro x hx
    obtain ⟨u,rfl⟩ := GeneralLinearGroup.center_eq_range_scalar (n := Fin 2) (R := K) ▸ hx
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨u,by simp⟩)

private lemma determinantClass_surjective (K : Type*) [Field K] : Function.Surjective (determinantClass K) := by
  intro x; obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (squareUnits K) x
  obtain ⟨A,hA⟩ := GeneralLinearGroup.det_surjective (n := Fin 2) u
  exact ⟨Matrix.ProjGenLinGroup.mk A,congrArg (QuotientGroup.mk' _) hA⟩

private lemma determinantClass_kernel (K : Type*) [Field K] :
    (determinantClass K).ker = (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)).range := by
  apply le_antisymm
  · intro x; induction x using Matrix.ProjGenLinGroup.induction_on with | mk A =>
    intro h
    obtain ⟨u,hu⟩ := (QuotientGroup.eq_one_iff A.det).mp h
    change u^2 = A.det at hu
    let B := A * GeneralLinearGroup.scalar (Fin 2) u⁻¹
    have hB : B.det = 1 := by simp [B,← hu]
    let b : SL(2,K) := ⟨B.val,congrArg Units.val hB⟩
    refine ⟨QuotientGroup.mk b,?_⟩
    rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,show b.toGL = B from Units.ext rfl]
    simp [B]
  · rintro _ ⟨x,rfl⟩
    induction x using QuotientGroup.induction_on with | H A =>
    change QuotientGroup.mk' (squareUnits K) A.toGL.det = 1
    simp

private lemma squareClass_two (f : ℕ) [NeZero f] (x : squareClass (GaloisField 2 f)) : x = 1 := by
  let K := GaloisField 2 f
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (squareUnits K) x
  apply (QuotientGroup.eq_one_iff _).mpr
  let v := Units.map (galoisFrobEquiv 2 f).symm.toMonoidHom u
  exact ⟨v,Units.ext (show galoisFrobEquiv 2 f ((galoisFrobEquiv 2 f).symm (u : K)) = u.val from
    (galoisFrobEquiv 2 f).apply_symm_apply u.val)⟩

private lemma determinantClass_frob (p f : ℕ) [Fact p.Prime] [NeZero f] (x : PGL(2,GaloisField p f)) :
    determinantClass _ (frobAutoPGL2 p f x) = determinantClass _ x := by
  by_cases hp : p = 2
  · subst p; exact (squareClass_two f _).trans (squareClass_two f _).symm
  induction x using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  let K := GaloisField p f
  have hdet : (frobAutoGL2 p f A).det = A.det^p := by
    apply Units.ext
    change ((galoisFrobEquiv p f).toRingHom.mapMatrix A.val).det = A.val.det^p
    rw [← RingHom.map_det]; rfl
  change QuotientGroup.mk' (squareUnits K) (frobAutoGL2 p f A).det = QuotientGroup.mk' _ A.det
  obtain ⟨n,hn⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  rw [hdet,map_pow]
  let w := QuotientGroup.mk' (squareUnits K) A.det
  calc w^p = w^(2*n+1) := congrArg (fun t : ℕ => w^t) hn
       _ = w := by rw [pow_add,pow_mul,squareClass_sq,one_pow,pow_one,one_mul]

private def outerCoordinates (p f : ℕ) [Fact p.Prime] [NeZero f] :
    PGammaL2 p f (NeZero.ne f) →* squareClass (GaloisField p f) × Multiplicative (ZMod f) where
  toFun x := (determinantClass _ x.left,x.right)
  map_one' := Prod.ext (map_one _) rfl
  map_mul' x y := by
    refine Prod.ext ?_ rfl
    change determinantClass _ (x.left * ((frobAutoPGL2 p f)^x.right.toAdd.val) y.left) = _
    rw [map_mul]
    have h (n : ℕ) : determinantClass _ (((frobAutoPGL2 p f)^n) y.left) = determinantClass _ y.left := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ',MulAut.mul_apply,determinantClass_frob,ih]
    rw [h]; rfl

private lemma outer_surjective (p f : ℕ) [Fact p.Prime] [NeZero f] : Function.Surjective (outerCoordinates p f) := by
  rintro ⟨d,k⟩; obtain ⟨x,hx⟩ := determinantClass_surjective (GaloisField p f) d
  exact ⟨⟨x,k⟩,Prod.ext hx rfl⟩

private lemma outer_kernel (p f : ℕ) [Fact p.Prime] [NeZero f] :
    (outerCoordinates p f).ker = pslSub p f := by
  ext x; constructor
  · intro h
    have hd : (determinantClass _ x.left,x.right) = (1,1) := h
    have hm : x.left ∈ (determinantClass (GaloisField p f)).ker := congrArg Prod.fst hd
    rw [determinantClass_kernel] at hm
    obtain ⟨u,hu⟩ := hm
    exact ⟨u,SemidirectProduct.ext hu (congrArg Prod.snd hd).symm⟩
  · rintro ⟨u,rfl⟩
    change (determinantClass _ (Matrix.ProjectiveSpecialLinearGroup.toPGL u), (1 : Multiplicative (ZMod f))) = (1,1)
    refine Prod.ext ?_ rfl
    change Matrix.ProjectiveSpecialLinearGroup.toPGL u ∈ (determinantClass _).ker
    rw [determinantClass_kernel]; exact ⟨u,rfl⟩

private lemma overgroup_membership {p f : ℕ} [Fact p.Prime] [NeZero f]
    (G : Subgroup (PGammaL2 p f (NeZero.ne f))) (hG : pslSub p f ≤ G) (x : PGammaL2 p f (NeZero.ne f)) :
    x ∈ G ↔ outerCoordinates p f x ∈ G.map (outerCoordinates p f) := by
  have hk : (outerCoordinates p f).ker ≤ G := (outer_kernel p f).le.trans hG
  have he : (G.map (outerCoordinates p f)).comap (outerCoordinates p f) = G := by rw [Subgroup.comap_map_eq,sup_eq_left.mpr hk]
  exact (congrArg (fun U : Subgroup _ => x ∈ U) he).to_iff.symm


private lemma overgroup_pure_field {p f : ℕ} [Fact p.Prime] [NeZero f]
    (G : Subgroup (PGammaL2 p f (NeZero.ne f))) (hG : pslSub p f ≤ G)
    (h : G ≤ pglSub p f) : G = pslSub p f ∨ G = pglSub p f := by
  let K := GaloisField p f
  let D := squareClass K
  let J := G.comap (SemidirectProduct.inl : PGL(2,K) →* PGammaL2 p f (NeZero.ne f))
  let δ := determinantClass K
  have hj : δ.ker ≤ J := by
    intro x hx; obtain ⟨u,hu⟩ := (determinantClass_kernel K) ▸ hx
    exact hG ⟨u,congrArg SemidirectProduct.inl hu⟩
  have hJ : (J.map δ).comap δ = J := by rw [Subgroup.comap_map_eq,sup_eq_left.mpr hj]
  have hclass : J.map δ = ⊥ ∨ J.map δ = ⊤ := by
    have hd := (Nat.dvd_prime Nat.prime_two).mp (squareClass_card K)
    rcases hd with ht|ht
    · left; apply (J.map δ).eq_bot_iff_card.mpr
      exact Nat.dvd_one.mp (ht ▸ (J.map δ).card_subgroup_dvd_card)
    · let : Fact (Nat.card D).Prime := ⟨ht ▸ Nat.prime_two⟩
      exact (J.map δ).eq_bot_or_eq_top_of_prime_card
  rcases hclass with h0|ht
  · left; apply le_antisymm _ hG
    intro x hx; obtain ⟨z,rfl⟩ := h hx
    have hz : z ∈ J := hx
    rw [← hJ,h0,MonoidHom.comap_bot,determinantClass_kernel K] at hz
    obtain ⟨y,hy⟩ := hz; exact ⟨y,congrArg SemidirectProduct.inl hy⟩
  · right; apply le_antisymm h; rintro _ ⟨z,rfl⟩
    change z ∈ J; rw [← hJ,ht,Subgroup.comap_top]; trivial

/-- Every odd-order field coordinate occurring in an overgroup of PSL occurs as a pure
field element. Squaring removes the determinant square class and is invertible on
the cyclic group of odd order. -/
private lemma odd_field_lift {p f : ℕ} [Fact p.Prime] [NeZero f]
    (G : Subgroup (PGammaL2 p f (NeZero.ne f))) (hG : pslSub p f ≤ G)
    (u : Multiplicative (ZMod f)) (hu : Odd (orderOf u))
    (hm : u ∈ G.map SemidirectProduct.rightHom) : SemidirectProduct.inr u ∈ G := by
  obtain ⟨x,hx,hxu⟩ := hm
  obtain ⟨m,hm⟩ := hu
  apply (overgroup_membership G hG _).mpr
  refine ⟨x^(2*(m+1)),G.pow_mem hx _,?_⟩
  rw [map_pow]; apply Prod.ext
  · change (determinantClass _ x.left)^(2*(m+1)) = determinantClass _ 1
    rw [pow_mul,squareClass_sq,one_pow,map_one]
  · change x.right^(2*(m+1)) = u
    change x.right = u at hxu
    rw [hxu,show 2*(m+1) = orderOf u + 1 by omega,pow_succ,pow_orderOf_eq_one,one_mul]


private lemma no_centralizing_four {G : Type*} [Group G] [Finite G] (g : G) (hg : g ≠ 1)
    (ho : (orderOf g).Coprime 2) (x y : G) (hx : x ≠ 1) (hy : y ≠ 1)
    (hne : x ≠ y) (hx2 : x^2 = 1) (hy2 : y^2 = 1)
    (hxg : Commute x g) (hyg : Commute y g) (hxy : Commute x y) : ¬HasPropertyR G := by
  intro hR
  let C := centralizer ({g} : Set G)
  let a : C := ⟨x,mem_centralizer_singleton_iff.mpr hxg.eq⟩
  let b : C := ⟨y,mem_centralizer_singleton_iff.mpr hyg.eq⟩
  have ha : orderOf a = 2 := orderOf_eq_prime (Subtype.ext hx2) (fun h => hx (congrArg Subtype.val h))
  have hb : orderOf b = 2 := orderOf_eq_prime (Subtype.ext hy2) (fun h => hy (congrArg Subtype.val h))
  let A := zpowers a
  let B := zpowers b
  have hpA := IsPGroup.of_card (p := 2) (n := 1) (G := A) (Nat.card_zpowers a |>.trans ha)
  have hpB := IsPGroup.of_card (p := 2) (n := 1) (G := B) (Nat.card_zpowers b |>.trans hb)
  have hAB : A ≤ normalizer (B : Set C) := by
    apply zpowers_le.mpr; apply centralizer_le_normalizer
    intro z hz; obtain ⟨i,rfl⟩ := hz
    exact ((show Commute a b from Subtype.ext hxy.eq).zpow_right i).symm.eq
  obtain ⟨Q,hQ⟩ := (hpA.to_sup_of_normal_right' hpB hAB).exists_le_sylow
  have hL := lem_2_1_basics_proved.2.2.mp hR
  have hcard : 2 ∣ Nat.card G := (orderOf_eq_prime hx2 hx) ▸ _root_.orderOf_dvd_natCard x
  have : IsCyclic Q := hasLocalConditionF_of_hasLocalPropertyR Nat.prime_two (hL 2 Nat.prime_two hcard) g hg ho Q
  let u : Q := ⟨a,hQ ((le_sup_left : A ≤ A ⊔ B) (mem_zpowers a))⟩
  let v : Q := ⟨b,hQ ((le_sup_right : B ≤ A ⊔ B) (mem_zpowers b))⟩
  have hu : orderOf u = 2 := (orderOf_injective (Q : Subgroup C).subtype Subtype.val_injective u).symm.trans ha
  have hv : orderOf v = 2 := (orderOf_injective (Q : Subgroup C).subtype Subtype.val_injective v).symm.trans hb
  have he : zpowers u = zpowers v := IsCyclic.subgroup_eq_iff_card_eq.mpr (by simp [Nat.card_zpowers,hu,hv])
  have hvu : v ∈ zpowers u := he ▸ mem_zpowers v
  obtain ⟨n,hn,hpow⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hvu)
  have hlt : n < 2 := by simpa [hu] using Finset.mem_range.mp hn
  interval_cases n
  · exact hy (congrArg (fun z : Q => z.val.val) ((by simpa using hpow : (1 : Q) = v).symm))
  · exact hne (congrArg (fun z : Q => z.val.val) (by simpa using hpow : u = v))

private lemma prime_matrix_frob {p f : ℕ} [Fact p.Prime] (A : SL(2,ZMod p)) :
    let B := Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) (GaloisField p f)) A
    frobAutoPGL2 p f (Matrix.ProjGenLinGroup.mk B.toGL) = Matrix.ProjGenLinGroup.mk B.toGL := by
  dsimp only
  apply congrArg Matrix.ProjGenLinGroup.mk
  apply Units.ext; ext i j
  change (algebraMap (ZMod p) (GaloisField p f) (A.val i j))^p = _
  rw [← map_pow,ZMod.pow_card]; rfl

private lemma fixed_prime_commutes_field {p f : ℕ} [Fact p.Prime] [NeZero f] (A : SL(2,ZMod p))
    (s : Multiplicative (ZMod f)) :
    let B := Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) (GaloisField p f)) A
    Commute (SemidirectProduct.inl (Matrix.ProjGenLinGroup.mk B.toGL) : PGammaL2 p f (NeZero.ne f))
      (SemidirectProduct.inr s) := by
  dsimp only
  let B := Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) (GaloisField p f)) A
  let z := Matrix.ProjGenLinGroup.mk B.toGL
  have h (n : ℕ) : ((frobAutoPGL2 p f)^n) z = z := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',MulAut.mul_apply,ih]; exact prime_matrix_frob A
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left,SemidirectProduct.left_inl,SemidirectProduct.right_inl,
      SemidirectProduct.left_inr,SemidirectProduct.right_inr,map_one,mul_one,one_mul]
    exact (h s.toAdd.val).symm
  · simp

private def primePSLMap (p f : ℕ) [Fact p.Prime] [NeZero f] :
    SL(2,ZMod p) →* PGammaL2 p f (NeZero.ne f) :=
  SemidirectProduct.inl.comp (Matrix.SpecialLinearGroup.toPGL.comp
    (Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) (GaloisField p f))))

private lemma primePSLMap_mem {p f : ℕ} [Fact p.Prime] [NeZero f] (G : Subgroup (PGammaL2 p f (NeZero.ne f)))
    (hG : pslSub p f ≤ G) (A : SL(2,ZMod p)) : primePSLMap p f A ∈ G :=
  hG ⟨QuotientGroup.mk (Matrix.SpecialLinearGroup.map (algebraMap _ _) A),rfl⟩

private lemma primePSLMap_eq_iff {p f : ℕ} [Fact p.Prime] [NeZero f] (A B : SL(2,ZMod p)) :
    primePSLMap p f A = primePSLMap p f B ↔ Matrix.ProjGenLinGroup.mk A.toGL = Matrix.ProjGenLinGroup.mk B.toGL := by
  let K := GaloisField p f
  let q := Matrix.ProjGenLinGroup.map (n := Fin 2) (algebraMap (ZMod p) K)
  have hq (X : SL(2,ZMod p)) : primePSLMap p f X =
      (SemidirectProduct.inl (q (Matrix.ProjGenLinGroup.mk X.toGL)) : PGammaL2 p f (NeZero.ne f)) := by
    apply congrArg SemidirectProduct.inl
    change Matrix.ProjGenLinGroup.mk ((SpecialLinearGroup.map (algebraMap (ZMod p) K) X).toGL) =
      Matrix.ProjGenLinGroup.mk (GeneralLinearGroup.map (algebraMap (ZMod p) K) X.toGL)
    apply congrArg Matrix.ProjGenLinGroup.mk; apply Units.ext; rfl
  rw [hq,hq]
  constructor
  · intro he; exact (projective_map_injective (ZMod p) (algebraMap (ZMod p) K)) (SemidirectProduct.inl_injective he)
  · intro he; rw [he]

private lemma odd_characteristic_field_obstruction {p f : ℕ} [Fact p.Prime] [NeZero f] (hp : p ≠ 2)
    (G : Subgroup (PGammaL2 p f (NeZero.ne f))) (hG : pslSub p f ≤ G)
    (s : Multiplicative (ZMod f)) (hs : s ≠ 1) (ho : (orderOf s).Coprime 2)
    (hmem : SemidirectProduct.inr s ∈ G) : ¬HasPropertyR G := by
  let F := ZMod p
  have htwo : (2 : F) ≠ 0 := by
    intro h; exact hp (((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h)).resolve_left
      (Fact.out : p.Prime).ne_one)
  obtain ⟨a,b,hv⟩ := ZMod.sq_add_sq p (-1)
  let I : SL(2,F) := ⟨!![0,1;-1,0],by simp [det_fin_two]⟩
  let J : SL(2,F) := ⟨!![a,b;b,-a],by simp [det_fin_two]; linear_combination -hv⟩
  let π := primePSLMap p f
  let j := Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := F)
  have hj (X Y : SL(2,F)) : π X = π Y ↔ j X = j Y := primePSLMap_eq_iff X Y
  have neg (X : SL(2,F)) : j (-X) = j X := by
    apply (Matrix.ProjGenLinGroup.mk_eq_mk_iff).mpr
    refine ⟨-1,Units.ext ?_⟩
    change (-X).val * (GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ)).val = X.val
    ext i j; simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.mul_diagonal]; ring
  have hI : I^2 = -1 := by
    apply Subtype.ext; change I.val^2 = -(1 : Matrix (Fin 2) (Fin 2) F)
    ext i j; fin_cases i <;> fin_cases j <;> simp [I,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
  have hJ : J^2 = -1 := by
    apply Subtype.ext; change J.val^2 = -(1 : Matrix (Fin 2) (Fin 2) F)
    ext i j; fin_cases i <;> fin_cases j <;> simp [J,pow_two,Matrix.mul_apply,Fin.sum_univ_two] <;> first | ring1 | linear_combination hv
  have hij : I*J = -(J*I) := by
    apply Subtype.ext; change I.val*J.val = -(J.val*I.val)
    ext i j; fin_cases i <;> fin_cases j <;> simp [I,J,mul_apply,Fin.sum_univ_two] <;> ring
  have dne (X : SL(2,F)) (he : π X = 1) : ∃ k : Fˣ, X.val = (GeneralLinearGroup.scalar (Fin 2) k).val := by
    have h := (hj X 1).mp (he.trans π.map_one.symm)
    rw [map_one] at h
    obtain ⟨k,hk⟩ := GeneralLinearGroup.center_eq_range_scalar (n := Fin 2) (R := F) ▸ (Matrix.ProjGenLinGroup.mk_eq_one.mp h)
    exact ⟨k,(congrArg Units.val hk).symm⟩
  let x : G := ⟨π I,primePSLMap_mem G hG I⟩
  let y : G := ⟨π J,primePSLMap_mem G hG J⟩
  let z : G := ⟨SemidirectProduct.inr s,hmem⟩
  refine no_centralizing_four z (fun h => hs (SemidirectProduct.inr_injective (congrArg Subtype.val h))) ?_ x y ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change (orderOf z).Coprime 2
    rwa [← orderOf_injective G.subtype G.subtype_injective z,show G.subtype z = SemidirectProduct.inr s from rfl,
      orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
  · intro hx; obtain ⟨k,hk⟩ := dne I (congrArg Subtype.val hx)
    exact (one_ne_zero : (1:F) ≠ 0) (by simpa [I,GeneralLinearGroup.coe_scalar] using congrArg (fun m : Matrix (Fin 2) (Fin 2) F => m 0 1) hk)
  · intro hy; obtain ⟨k,hk⟩ := dne J (congrArg Subtype.val hy)
    have h0 := congrArg (fun m : Matrix (Fin 2) (Fin 2) F => m 0 0) hk
    have h1 := congrArg (fun m : Matrix (Fin 2) (Fin 2) F => m 1 1) hk
    simp [J,GeneralLinearGroup.coe_scalar] at h0 h1
    exact (mul_ne_zero htwo k.ne_zero) (by linear_combination -h0 - h1)
  · intro he; obtain ⟨k,hk⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp ((hj I J).mp (congrArg Subtype.val he))
    have h0 := congrArg (fun m : GL (Fin 2) F => m.val 0 1) hk
    have h1 := congrArg (fun m : GL (Fin 2) F => m.val 1 0) hk
    simp [I,J,GeneralLinearGroup.coe_scalar,Matrix.mul_diagonal,Matrix.scalar_apply] at h0 h1
    change 1*(k:F) = b at h0; change (-1:F)*(k:F) = b at h1
    exact (mul_ne_zero htwo k.ne_zero) (by linear_combination h0 - h1)
  · apply Subtype.ext; change (π I)^2 = 1
    rw [← map_pow,hI,← map_one π]; exact (hj _ _).mpr (neg 1)
  · apply Subtype.ext; change (π J)^2 = 1
    rw [← map_pow,hJ,← map_one π]; exact (hj _ _).mpr (neg 1)
  · exact Subtype.ext (fixed_prime_commutes_field I s).eq
  · exact Subtype.ext (fixed_prime_commutes_field J s).eq
  · apply Subtype.ext; change π I*π J = π J*π I
    rw [← map_mul,← map_mul,hij]; exact (hj _ _).mpr (neg _)


private lemma frob_upper {p f : ℕ} [Fact p.Prime] (k : ℕ) (t : GaloisField p f) :
    ((frobAutoPGL2 p f)^k) (upperPGL (GaloisField p f) (.ofAdd t)) =
      upperPGL (GaloisField p f) (.ofAdd (t^(p^k))) := by
  have step (a : GaloisField p f) : frobAutoPGL2 p f (upperPGL _ (.ofAdd a)) = upperPGL _ (.ofAdd (a^p)) := by
    apply congrArg Matrix.ProjGenLinGroup.mk
    apply Units.ext
    change (galoisFrobEquiv p f).toRingHom.mapMatrix !![1,a;0,1] = !![1,a^p;0,1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply,galoisFrobEquiv]; rfl
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',MulAut.mul_apply,ih,step,← pow_mul,pow_succ]

private lemma subfield_translation_exclusion {f k : ℕ} [NeZero f] (hk : 2 ≤ k) (hd : k ∣ f)
    (G : Subgroup (PGammaL2 2 f (NeZero.ne f))) (hG : pslSub 2 f ≤ G)
    (s : Multiplicative (ZMod f)) (hs : s ≠ 1) (ho : (orderOf s).Coprime 2) (hsk : s.toAdd.val = k)
    (hm : SemidirectProduct.inr s ∈ G) : ¬HasPropertyR G := by
  intro hR
  let L := GaloisField 2 k
  let K := GaloisField 2 f
  obtain ⟨i⟩ : Nonempty (L →ₐ[ZMod 2] K) := FiniteField.nonempty_algHom_of_finrank_dvd (by
    change Module.finrank (ZMod 2) (GaloisField 2 k) ∣ Module.finrank (ZMod 2) (GaloisField 2 f)
    rw [GaloisField.finrank 2 (by omega : k ≠ 0),GaloisField.finrank 2 (NeZero.ne f)]; exact hd)
  let z : G := ⟨SemidirectProduct.inr s,hm⟩
  have hz : z ≠ 1 := fun h => hs (SemidirectProduct.inr_injective (congrArg Subtype.val h))
  have hord : orderOf z = orderOf s := by
    rw [← orderOf_injective G.subtype G.subtype_injective z]
    exact orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective s
  let u := i.toLinearMap.toAddMonoidHom.toMultiplicative
  let t : Multiplicative L →* G := (SemidirectProduct.inl.comp ((upperPGL K).comp u)).codRestrict G (fun x =>
    hG ⟨upperPSL K (u x),rfl⟩)
  have ht : Function.Injective t := by intro a b he; exact i.injective (upperPGL_inj K (SemidirectProduct.inl_injective (congrArg Subtype.val he)))
  let C := centralizer ({z} : Set G)
  have hcent (x : Multiplicative L) : t x ∈ C := by
    apply mem_centralizer_singleton_iff.mpr; apply Subtype.ext
    apply SemidirectProduct.ext
    · change (SemidirectProduct.inl (upperPGL K (u x)) * (SemidirectProduct.inr s : PGammaL2 2 f (NeZero.ne f))).left =
        (SemidirectProduct.inr s * (SemidirectProduct.inl (upperPGL K (u x)) : PGammaL2 2 f (NeZero.ne f))).left
      simp only [SemidirectProduct.mul_left,SemidirectProduct.left_inl,SemidirectProduct.left_inr,SemidirectProduct.right_inl,
        SemidirectProduct.right_inr,map_one,mul_one,one_mul]
      change upperPGL K (.ofAdd (i x.toAdd)) = ((frobAutoPGL2 2 f)^s.toAdd.val) (upperPGL K (.ofAdd (i x.toAdd)))
      rw [hsk,frob_upper,← map_pow]
      have := Fintype.ofFinite L
      have hcard : Fintype.card L = 2^k := (Nat.card_eq_fintype_card).symm.trans (GaloisField.card 2 k (by omega))
      rw [← hcard,FiniteField.pow_card]
    · simp [t,z]
  let v := t.codRestrict C hcent
  have hv : Function.Injective v := fun _ _ he => ht (congrArg Subtype.val he)
  have hsize : Nat.card (Multiplicative L) = 2^k := GaloisField.card 2 k (by omega)
  have hp := IsPGroup.of_card hsize
  obtain ⟨T,hT⟩ := (hp.of_surjective v.rangeRestrict v.rangeRestrict_surjective).exists_le_sylow
  have hloc : HasLocalPropertyR G 2 := by
    intro χ hχ; obtain ⟨a,ha⟩ := hR χ hχ; exact ⟨a,_,ha,0,zero_mem _,by simp⟩
  have : IsCyclic T := hasLocalConditionF_of_hasLocalPropertyR Nat.prime_two hloc z hz (hord ▸ ho) T
  have : IsCyclic v.range := Subgroup.isCyclic_of_le hT
  have : IsCyclic (Multiplicative L) := isCyclic_of_injective v.rangeRestrict (fun _ _ he => hv (congrArg Subtype.val he))
  have hdiv : Nat.card (Multiplicative L) ∣ 2 := by
    rw [← IsCyclic.exponent_eq_card]; apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x; apply Multiplicative.toAdd.injective; change 2 • x.toAdd = 0; rw [nsmul_eq_mul,show (↑(2:ℕ) : L) = 0 from CharP.cast_eq_zero _ 2,zero_mul]
  rw [hsize] at hdiv
  have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  omega

private def fieldPart {p f : ℕ} [Fact p.Prime] [NeZero f] (G : Subgroup (PGammaL2 p f (NeZero.ne f))) :=
  G.map (SemidirectProduct.rightHom : PGammaL2 p f (NeZero.ne f) →* Multiplicative (ZMod f))

/-- An odd prime dividing the degree of the field action forces characteristic two
and equals the full extension degree. -/
theorem psl2_odd_field_prime_degree {p f r : ℕ} [Fact p.Prime] [NeZero f]
    (G : Subgroup (PGammaL2 p f (NeZero.ne f))) (hG : ∀ x : PSL(2,GaloisField p f),
      SemidirectProduct.inl (Matrix.ProjectiveSpecialLinearGroup.toPGL x) ∈ G)
    (hR : HasPropertyR G) (hr : r.Prime) (hodd : r ≠ 2)
    (hrG : r ∣ Nat.card (G.map SemidirectProduct.rightHom)) : p = 2 ∧ f = r := by
  let D := fieldPart G
  have hle : pslSub p f ≤ G := by rintro _ ⟨x,rfl⟩; exact hG x
  have hrF : r ∣ f := (hrG.trans D.card_subgroup_dvd_card : r ∣ Nat.card (Multiplicative (ZMod f))) |>.trans (Nat.card_zmod f).dvd
  let k := f/r
  have hf := NeZero.ne f
  have he : k*r = f := Nat.div_mul_cancel hrF
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd (by omega) hrF) hr.pos
  have hlt : k < f := Nat.div_lt_self (by omega) hr.one_lt
  let s : Multiplicative (ZMod f) := .ofAdd (k : ZMod f)
  have hsk : s.toAdd.val = k := ZMod.val_natCast_of_lt hlt
  have hs : s ≠ 1 := by
    intro h; have hh := congrArg (fun u : Multiplicative (ZMod f) => u.toAdd.val) h
    rw [toAdd_one,ZMod.val_zero,hsk] at hh; omega
  let : Fact r.Prime := ⟨hr⟩
  have ho : orderOf s = r := by
    apply orderOf_eq_prime (p := r) _ hs
    apply Multiplicative.toAdd.injective
    change r • (k : ZMod f) = 0
    rw [nsmul_eq_mul,← Nat.cast_mul,mul_comm r k,he,ZMod.natCast_self]
  have hm : s ∈ D := (IsCyclic.subgroup_le_iff_card_dvd.mpr (show Nat.card (zpowers s) ∣ Nat.card D by
    rw [Nat.card_zpowers,ho]; exact hrG)) (mem_zpowers s)
  have hmem := odd_field_lift G hle s (ho ▸ hr.odd_of_ne_two hodd) hm
  have hcop : (orderOf s).Coprime 2 := ho ▸ (Nat.coprime_primes hr Nat.prime_two).mpr hodd
  have hp : p = 2 := by by_contra h; exact odd_characteristic_field_obstruction h G hle s hs hcop hmem hR
  refine ⟨hp,?_⟩; subst p
  by_contra hne
  have hk2 : 2 ≤ k := by
    by_contra! h; have : k = 1 := by omega
    rw [this,one_mul] at he; exact hne he.symm
  exact subfield_translation_exclusion hk2 (he ▸ dvd_mul_right k r) G hle s hs hcop hsk hmem hR


private lemma even_base_iff (f : ℕ) [NeZero f] : Function.Bijective
    (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := GaloisField 2 f)) := by
  refine ⟨Matrix.ProjectiveSpecialLinearGroup.toPGL_injective,Matrix.ProjectiveSpecialLinearGroup.toPGL_surj_of_roots ?_⟩
  intro k
  obtain ⟨u,hu⟩ := (QuotientGroup.eq_one_iff k).mp (squareClass_two f (QuotientGroup.mk k))
  exact ⟨u,by simpa using hu⟩

private lemma even_full_field {f : ℕ} [NeZero f] (G : Subgroup (PGammaL2 2 f (NeZero.ne f)))
    (hG : pslSub 2 f ≤ G) (hf : fieldPart G = ⊤) : G = ⊤ := by
  apply eq_top_iff.mpr; intro x _
  have hx : x.right ∈ fieldPart G := hf ▸ mem_top _
  obtain ⟨y,hy,hxy⟩ := hx
  apply (overgroup_membership G hG _).mpr
  exact ⟨y,hy,Prod.ext ((squareClass_two f _).trans (squareClass_two f _).symm) hxy⟩

private def even_semilinear_equiv (f : ℕ) [Fact f.Prime] :
    PSL2FieldExt f ≃* PGammaL2 2 f (Fact.out : f.Prime).ne_zero := by
  let : NeZero f := ⟨(Fact.out : f.Prime).ne_zero⟩
  let L := GaloisField 2 f
  let e := MulEquiv.ofBijective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := L)) (even_base_iff f)
  have step (x : PSL(2,L)) : e (frobAutoPSL2 2 f x) = frobAutoPGL2 2 f (e x) := by
    induction x using QuotientGroup.induction_on with | H A =>
    apply congrArg Matrix.ProjGenLinGroup.mk; apply Units.ext; rfl
  apply SemidirectProduct.congr e (MulEquiv.refl _)
  intro g; ext x : 1
  change e (((frobAutoPSL2 2 f)^g.toAdd.val) x) = ((frobAutoPGL2 2 f)^g.toAdd.val) (e x)
  induction g.toAdd.val with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',MulAut.mul_apply,MulAut.mul_apply,step,ih]

private lemma prime_projection_obstruction {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (π : G →* Multiplicative (ZMod p)) (hs : Function.Surjective π)
    (x y : G) (hx : orderOf x = p) (hy : orderOf y = p) (hxy : Commute x y)
    (h1 : π x = 1) (h2 : π y ≠ 1) : ¬HasPropertyR G := by
  intro hR; let : Fact p.Prime := ⟨hp⟩
  let A := zpowers x; let B := zpowers y
  have hA := IsPGroup.of_card (p := p) (n := 1) (G := A) ((Nat.card_zpowers x).trans (hx.trans (pow_one p).symm))
  have hB := IsPGroup.of_card (p := p) (n := 1) (G := B) ((Nat.card_zpowers y).trans (hy.trans (pow_one p).symm))
  have hAB : A ≤ normalizer (B : Set G) := by
    apply zpowers_le.mpr; apply centralizer_le_normalizer
    rintro _ ⟨i,rfl⟩; exact (hxy.zpow_right i).symm.eq
  obtain ⟨Q,hQ⟩ := (hA.to_sup_of_normal_right' hB hAB).exists_le_sylow
  have hL : HasLocalPropertyR G p := by
    intro χ hχ; obtain ⟨a,ha⟩ := hR χ hχ; exact ⟨a,_,ha,0,zero_mem _,by simp⟩
  have : IsCyclic Q := by
    by_contra h; exact ho (((lem_2_5_small_support_proved p hp Q h hL).2.2 ⟨π,hs⟩).1)
  let u : Q := ⟨x,hQ ((le_sup_left : A ≤ A⊔B) (mem_zpowers x))⟩
  let v : Q := ⟨y,hQ ((le_sup_right : B ≤ A⊔B) (mem_zpowers y))⟩
  have he : zpowers u = zpowers v := IsCyclic.subgroup_eq_iff_card_eq.mpr (by
    simp only [Nat.card_zpowers]
    exact (orderOf_injective (Q : Subgroup G).subtype Subtype.val_injective u).symm.trans
      (hx.trans (hy.symm.trans (orderOf_injective (Q : Subgroup G).subtype Subtype.val_injective v))))
  obtain ⟨n,hn⟩ : v ∈ zpowers u := he ▸ mem_zpowers v
  apply h2
  have h : π (x^n) = π y := congrArg (fun q : Q => π q.val) hn
  simpa [h1] using h.symm

private lemma eight_full_excluded : ¬ HasPropertyR (PGammaL2 2 3 (by decide)) := by
  let G := PGammaL2 2 3 (by decide)
  let A : SL(2,ZMod 2) := ⟨!![0,1;1,1],by decide⟩
  let s : Multiplicative (ZMod 3) := .ofAdd 1
  let x := primePSLMap 2 3 A
  let y : G := SemidirectProduct.inr s
  have ha : A^3 = 1 := Subtype.ext (by decide : (!![0,1;1,1] : Matrix (Fin 2) (Fin 2) (ZMod 2))^3 = 1)
  have hx : x ≠ 1 := by
    intro hh
    have he := (primePSLMap_eq_iff (p := 2) (f := 3) A 1).mp (hh.trans (map_one (primePSLMap 2 3)).symm)
    rw [map_one,map_one] at he
    obtain ⟨u,hu⟩ := GeneralLinearGroup.center_eq_range_scalar (n := Fin 2) (R := ZMod 2) ▸ Matrix.ProjGenLinGroup.mk_eq_one.mp he
    have h := congrArg (fun B : GL (Fin 2) (ZMod 2) => B.val 0 1) hu
    have h0 : (0 : ZMod 2) = A.val 0 1 := by simpa [GeneralLinearGroup.coe_scalar] using! h
    exact (zero_ne_one : (0:ZMod 2) ≠ 1) h0
  have hs : s ≠ 1 := by decide
  have hs3 : s^3 = 1 := by decide
  apply prime_projection_obstruction Nat.prime_three (by decide) (SemidirectProduct.rightHom : G →* _) SemidirectProduct.rightHom_surjective x y
  · apply orderOf_eq_prime _ hx; change (primePSLMap 2 3 A)^3 = 1; rw [← map_pow,ha,map_one]
  · exact (orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective s).trans (orderOf_eq_prime hs3 hs)
  · exact fixed_prime_commutes_field A s
  · rfl
  · exact hs

theorem psl2_odd_field_necessary {p f r : ℕ} [Fact p.Prime] [NeZero f]
    (G : Subgroup (PGammaL2 p f (NeZero.ne f))) (hG : ∀ x : PSL(2,GaloisField p f),
      SemidirectProduct.inl (Matrix.ProjectiveSpecialLinearGroup.toPGL x) ∈ G)
    (hR : HasPropertyR G) (hr : r.Prime) (hodd : r ≠ 2)
    (hrG : r ∣ Nat.card (G.map SemidirectProduct.rightHom)) :
    p = 2 ∧ f.Prime ∧ 5 ≤ f ∧ ∃ _ : Fact f.Prime, Nonempty (G ≃* PSL2FieldExt f) := by
  obtain ⟨hpp,hff⟩ := psl2_odd_field_prime_degree G hG hR hr hodd hrG
  subst p; subst r
  let : Fact f.Prime := ⟨hr⟩
  have hle : pslSub 2 f ≤ G := by rintro _ ⟨x,rfl⟩; exact hG x
  have ht : fieldPart G = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    change Nat.card (fieldPart G) = Nat.card (ZMod f)
    rw [Nat.card_zmod]
    have hd := (fieldPart G).card_subgroup_dvd_card
    change Nat.card (fieldPart G) ∣ Nat.card (ZMod f) at hd
    rw [Nat.card_zmod] at hd; exact Nat.dvd_antisymm hd hrG
  have htop := even_full_field G hle ht
  let e := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
  have h3 : f ≠ 3 := by
    intro hf; subst f; exact eight_full_excluded (hasPropertyR_of_mulEquiv e.symm hR)
  obtain ⟨n,hn⟩ := hr.odd_of_ne_two hodd
  exact ⟨rfl,hr,by have := hr.two_le; omega,inferInstance,⟨e.trans (even_semilinear_equiv f).symm⟩⟩

section PrimeExtensions
private abbrev Semi2 (r : ℕ) [Fact r.Prime] := PGammaL2 2 r (Fact.out : r.Prime).ne_zero
private abbrev Base2 (r : ℕ) := PGL(2,GaloisField 2 r)

private lemma fieldPrime_not_dvd (r : ℕ) [Fact r.Prime] (hr : 5 ≤ r) : ¬r ∣ Nat.card (Base2 r) := by
  let K := GaloisField 2 r
  have hq := GaloisField.card 2 r (Fact.out : r.Prime).ne_zero
  have h := pgl_order K
  change Nat.card (Base2 r) = _ at h
  rw [hq] at h
  intro hd; rw [h] at hd
  have hc := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hx : (1 : ℕ) ≤ (2^r)^2 := Nat.one_le_pow _ _ (by positivity)
  push_cast [Nat.cast_sub hx] at hc
  rw [ZMod.pow_card] at hc
  have hz : ((6:ℕ) : ZMod r) = 0 := by linear_combination hc
  have hd6 := (ZMod.natCast_eq_zero_iff 6 r).mp hz
  rcases (Fact.out : r.Prime).dvd_mul.mp (show r ∣ 2*3 from hd6) with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h; omega

private def primeBaseEmbedding {r q : ℕ} [Fact r.Prime] [Fact q.Prime] {T : Type*} [Group T]
    (hT : IsPGroup q T) (hq : q ≠ r) (j : T →* Semi2 r) : T →* Base2 r := by
  let π := (SemidirectProduct.rightHom : Semi2 r →* Multiplicative (ZMod r)).comp j
  have hid (t : T) : π t = 1 := by
    obtain ⟨n,hn⟩ := hT t
    have h1 : orderOf (π t) ∣ r := (_root_.orderOf_dvd_natCard (π t)).trans (Nat.card_zmod r).dvd
    have h2 : orderOf (π t) ∣ q^n := orderOf_dvd_of_pow_eq_one (by rw [← map_pow,hn,map_one])
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (((Nat.coprime_primes (Fact.out : r.Prime) (Fact.out : q.Prime)).mpr hq.symm).pow_right n) h1 h2)
  exact { toFun t := (j t).left
          map_one' := by rw [map_one]; rfl
          map_mul' t s := by
            rw [map_mul,SemidirectProduct.mul_left,show (j t).right = 1 from hid t,map_one,MulAut.one_apply] }

private lemma primeBaseEmbedding_inl {r q : ℕ} [Fact r.Prime] [Fact q.Prime] {T : Type*} [Group T]
    (hT : IsPGroup q T) (hq : q ≠ r) (j : T →* Semi2 r) (t : T) :
    SemidirectProduct.inl (primeBaseEmbedding hT hq j t) = j t := by
  refine SemidirectProduct.ext (by rfl) ?_
  obtain ⟨n,hn⟩ := hT t
  let π := (SemidirectProduct.rightHom : Semi2 r →* Multiplicative (ZMod r)).comp j
  have h1 : orderOf (π t) ∣ r := (_root_.orderOf_dvd_natCard (π t)).trans (Nat.card_zmod r).dvd
  have h2 : orderOf (π t) ∣ q^n := orderOf_dvd_of_pow_eq_one (by rw [← map_pow,hn,map_one])
  exact (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (((Nat.coprime_primes (Fact.out : r.Prime) (Fact.out : q.Prime)).mpr hq.symm).pow_right n) h1 h2)).symm

private lemma primeBaseEmbedding_injective {r q : ℕ} [Fact r.Prime] [Fact q.Prime] {T : Type*} [Group T]
    (hT : IsPGroup q T) (hq : q ≠ r) {j : T →* Semi2 r} (hi : Function.Injective j) :
    Function.Injective (primeBaseEmbedding hT hq j) := by
  intro x y h; apply hi
  rw [← primeBaseEmbedding_inl hT hq j x,← primeBaseEmbedding_inl hT hq j y,h]

private lemma prime_nondef_cyclic {r q : ℕ} [Fact r.Prime] [Fact q.Prime] (hr : 5 ≤ r) (hq : q ≠ 2)
    (T : Sylow q (Semi2 r)) : IsCyclic T := by
  let G := Semi2 r
  let K := GaloisField 2 r
  by_cases h : q = r
  · subst q
    let f := (SemidirectProduct.rightHom : G →* Multiplicative (ZMod r)).comp (T : Subgroup G).subtype
    apply isCyclic_of_injective f ((injective_iff_map_eq_one f).mpr ?_)
    intro x hx; apply Subtype.ext
    have hh : x.val = SemidirectProduct.inl x.val.left := SemidirectProduct.ext rfl hx
    obtain ⟨n,hn⟩ := T.isPGroup' x
    have he : x.val.left^(r^n) = 1 := SemidirectProduct.inl_injective (by
      rw [map_pow,← hh]; exact congrArg Subtype.val hn)
    have hcard := _root_.orderOf_dvd_natCard x.val.left
    have hd := orderOf_dvd_of_pow_eq_one he
    have h1 := Nat.eq_one_of_dvd_coprimes (((Fact.out : r.Prime).coprime_iff_not_dvd.mpr (fieldPrime_not_dvd r hr)).pow_left n) hd hcard
    rw [hh,orderOf_eq_one_iff.mp h1,map_one]; rfl
  · let f := primeBaseEmbedding T.isPGroup' h (T : Subgroup G).subtype
    let L := AlgebraicClosure K
    let j := (Matrix.ProjGenLinGroup.map (n := Fin 2) (algebraMap K L)).comp f
    have hj := (projective_map_injective K (algebraMap K L)).comp (primeBaseEmbedding_injective T.isPGroup' h (T : Subgroup G).subtype_injective)
    exact (projective_nondef_subgroup_info L (r := 2) hq T.isPGroup' j hj).2 hq

private def primeGL2map (r : ℕ) : GL (Fin 2) (ZMod 2) →* Base2 r :=
  Matrix.ProjGenLinGroup.mk.comp (GeneralLinearGroup.map (algebraMap (ZMod 2) (GaloisField 2 r)))

private lemma primeFrob_fixed {r : ℕ} [Fact r.Prime] (x : Base2 r) (hx : frobAutoPGL2 2 r x = x) :
    x ∈ (primeGL2map r).range := by
  let K := GaloisField 2 r
  let : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  obtain ⟨b,rfl⟩ := (even_base_iff r).surjective x
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective b
  let B := A.toGL
  obtain ⟨k,hk⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp
    (show Matrix.ProjGenLinGroup.mk (frobAutoGL2 2 r B) = Matrix.ProjGenLinGroup.mk B from hx)
  have hdet : (frobAutoGL2 2 r B).det = 1 := by
    apply Units.ext
    change ((galoisFrobEquiv 2 r).toRingHom.mapMatrix A.val).det = 1
    rw [← RingHom.map_det,A.prop,map_one]
  have hk2 : k^2 = 1 := by
    have hh := congrArg GeneralLinearGroup.det hk
    simpa [B,hdet] using hh
  have hk1 : k = 1 := Units.ext (by
    rcases sq_eq_one_iff.mp (show k.val^2 = 1 from (Units.val_pow_eq_pow_val ..).symm.trans (congrArg Units.val hk2)) with h|h
    · exact h
    · simpa [CharTwo.neg_eq] using h)
  rw [hk1,map_one,mul_one] at hk
  have hfix (i j : Fin 2) : A.val i j = 0 ∨ A.val i j = 1 := by
    have h : (A.val i j)^2 = A.val i j := congrArg (fun g : GL (Fin 2) K => g.val i j) hk
    rcases mul_eq_zero.mp (show (A.val i j)*(A.val i j-1) = 0 by linear_combination h) with h|h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  let C : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of (fun i j => if A.val i j = 0 then 0 else 1)
  let φ := algebraMap (ZMod 2) K
  have hC : φ.mapMatrix C = A.val := by
    ext i j; rcases hfix i j with h|h <;> simp [C,φ,RingHom.mapMatrix_apply,h]
  have hCd : C.det ≠ 0 := by
    intro h
    have he := congrArg Matrix.det hC
    rw [← RingHom.map_det,h,map_zero,A.prop] at he; exact zero_ne_one he
  refine ⟨GeneralLinearGroup.mkOfDetNeZero C hCd,?_⟩
  apply congrArg Matrix.ProjGenLinGroup.mk; apply Units.ext; exact hC

private lemma local_via_subgroup {q : ℕ} [Fact q.Prime] {A G : Type*} [Group A] [Group G] [Finite A] [Finite G]
    (j : A →* G) (hj : Function.Injective j) (Q : Sylow q A) (P : Sylow q G)
    (hm : (Q : Subgroup A).map j = (P : Subgroup G)) (hR : HasPropertyR A) (hF : HasLocalConditionF G q) :
    HasLocalPropertyR G q := by
  let e : Q ≃* P := ((Q : Subgroup A).equivMapOfInjective j hj).trans (MulEquiv.subgroupCongr hm)
  have hQ : HasLocalPropertyR A q := by
    intro χ hχ; obtain ⟨a,ha⟩ := hR χ hχ; exact ⟨a,_,ha,0,zero_mem _,by simp⟩
  have hFQ := hasLocalConditionF_of_hasLocalPropertyR (Fact.out : q.Prime) hQ
  apply (local_iff_fusion P hF).mpr
  intro θ hθ
  have ht : θ ∘ e ∈ fusionLattice Q := by
    refine ⟨comp_mem_charRing e.toMonoidHom hθ.1,fun x y g h => ?_⟩
    apply hθ.2 (e x) (e y) (j g)
    change j g*j x.val*(j g)⁻¹ = j y.val
    rw [← map_inv,← map_mul,← map_mul,h]
  obtain ⟨c,α,hα,β,hβ,he⟩ := (local_iff_fusion Q hFQ).mp hQ _ ht
  refine ⟨c,α ∘ e.symm,comp_mem_cyclicIndSubgroup_of_mulEquiv e.symm hα,
    β ∘ e.symm,comp_mem_charRing e.symm.toMonoidHom hβ,?_⟩
  ext x; simpa [trivChar] using congrFun he (e.symm x)


private lemma fixed_two_subgroup {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) {T : Type*} [Group T] [Finite T]
    (hT : IsPGroup 2 T) (j : T →* Semi2 r) (hj : Function.Injective j)
    (hfix : ∀ t : T, Commute (j t) (SemidirectProduct.inr (.ofAdd (1 : ZMod r)))) : IsCyclic T := by
  have hne : 2 ≠ r := by omega
  let b := primeBaseEmbedding hT hne j
  let L := (primeGL2map r).range
  have hm (t : T) : b t ∈ L := by
    apply primeFrob_fixed
    have he := congrArg SemidirectProduct.left (hfix t).eq
    rw [← primeBaseEmbedding_inl hT hne j t] at he
    simp only [SemidirectProduct.mul_left,SemidirectProduct.left_inl,SemidirectProduct.left_inr,SemidirectProduct.right_inl,
      SemidirectProduct.right_inr,map_one,mul_one,one_mul] at he
    change b t = ((frobAutoPGL2 2 r)^(1 : ZMod r).val) (b t) at he
    have : Fact (1 < r) := ⟨by omega⟩
    simpa only [ZMod.val_one,pow_one] using he.symm
  have hd := (Subgroup.card_dvd_of_injective (b.codRestrict L hm) (fun _ _ he =>
    primeBaseEmbedding_injective hT hne hj (congrArg Subtype.val he))).trans (Subgroup.card_range_dvd (primeGL2map r))
  have hcard : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by rw [Matrix.card_GL_field]; decide
  obtain ⟨n,hn⟩ := hT.exists_card_eq
  rw [hcard,hn] at hd
  have hsmall : n < 2 := by by_contra! h; exact (by decide : ¬4 ∣ 6) ((pow_dvd_pow 2 h).trans hd)
  apply isCyclic_of_card_dvd_prime (p := 2)
  rw [hn]; interval_cases n <;> decide

private lemma field_sylow {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) :
    ∃ T : Sylow r (Semi2 r), (T : Subgroup _) = (SemidirectProduct.inr : Multiplicative (ZMod r) →* Semi2 r).range := by
  let F := Multiplicative (ZMod r)
  let i : F →* Semi2 r := SemidirectProduct.inr
  have hc : Nat.card F = r := Nat.card_zmod r
  have hidx := i.range.card_mul_index
  rw [← Nat.card_congr (MonoidHom.ofInjective (f := i) SemidirectProduct.inr_injective).toEquiv,
    SemidirectProduct.card,Nat.mul_comm (Nat.card (Base2 r))] at hidx
  have hi := Nat.eq_of_mul_eq_mul_left Nat.card_pos hidx
  exact ⟨((IsPGroup.of_card (p := r) (n := 1) (hc.trans (pow_one r).symm)).of_surjective
    i.rangeRestrict i.rangeRestrict_surjective).toSylow (hi ▸ fieldPrime_not_dvd r hr),rfl⟩

private lemma prime_field_local_F {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) : HasLocalConditionF (Semi2 r) 2 := by
  let G := Semi2 r
  let K := GaloisField 2 r
  have h2r : 2 ≠ r := by omega
  let : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  intro x hx hcop Q
  let j := (centralizer ({x} : Set G)).subtype.comp (Q : Subgroup _).subtype
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  have commute (u : Q) : Commute (j u) x := mem_centralizer_singleton_iff.mp u.val.prop
  by_cases hπ : x.right = 1
  · have he : x = SemidirectProduct.inl x.left := SemidirectProduct.ext rfl hπ
    have hl : x.left ≠ 1 := fun h => hx (he.trans (by rw [h,map_one]))
    have hord : orderOf x = orderOf x.left := (congrArg orderOf he).trans (orderOf_injective _ SemidirectProduct.inl_injective _)
    let b := primeBaseEmbedding Q.isPGroup' h2r j
    let C := centralizer ({x.left} : Set (Base2 r))
    have hm (t : Q) : b t ∈ C := by
      apply mem_centralizer_singleton_iff.mpr
      apply (SemidirectProduct.inl_injective (φ := zmodAutAction r (Fact.out : r.Prime).ne_zero _ (frobAutoPGL2_pow_eq_one 2 r (Fact.out : r.Prime).ne_zero)))
      rw [map_mul,map_mul,primeBaseEmbedding_inl,← he]; exact (commute t).eq
    let b' := b.codRestrict C hm
    obtain ⟨T,hT⟩ := (Q.isPGroup'.of_surjective b'.rangeRestrict b'.rangeRestrict_surjective).exists_le_sylow
    have hR := pgl2_propertyR 2 r
    have hL : HasLocalPropertyR (Base2 r) 2 := by
      intro χ hχ; obtain ⟨a,ha⟩ := hR χ hχ; exact ⟨a,_,ha,0,zero_mem _,by simp⟩
    have : IsCyclic T := hasLocalConditionF_of_hasLocalPropertyR Nat.prime_two hL _ hl (hord ▸ hcop) T
    have : IsCyclic b'.range := Subgroup.isCyclic_of_le hT
    exact isCyclic_of_injective b'.rangeRestrict (fun _ _ hh =>
      primeBaseEmbedding_injective Q.isPGroup' h2r hj (congrArg (fun w : b'.range => w.val.val) hh))
  · have hxr : orderOf x.right = r := orderOf_eq_prime (show x.right^r = 1 by
      have he := pow_card_eq_one' (x := x.right); change x.right^Nat.card (ZMod r) = 1 at he; rwa [Nat.card_zmod] at he) hπ
    have hd := orderOf_map_dvd (SemidirectProduct.rightHom : G →* Multiplicative (ZMod r)) x
    change orderOf x.right ∣ orderOf x at hd; rw [hxr] at hd
    let z := x^(orderOf x/r)
    have hz : orderOf z = r := orderOf_pow_orderOf_div (orderOf_pos x).ne' hd
    have hpg := IsPGroup.of_card (p := r) (n := 1) (G := zpowers z) ((Nat.card_zpowers z).trans (hz.trans (pow_one _).symm))
    obtain ⟨T,hT⟩ := hpg.exists_le_sylow
    obtain ⟨S,hS⟩ := field_sylow hr
    obtain ⟨a,ha⟩ := MulAction.exists_smul_eq G T S
    have hm : MulAut.conj a z ∈ (SemidirectProduct.inr : Multiplicative (ZMod r) →* G).range := by
      rw [← hS,← ha]; exact ⟨z,hT (mem_zpowers z),rfl⟩
    obtain ⟨s,hs⟩ := hm
    have hs1 : s ≠ 1 := by
      intro h; rw [h,map_one] at hs
      have h1 := (MulAut.conj a).map_eq_one_iff.mp hs.symm
      rw [h1,orderOf_one] at hz; omega
    have hgen := zpowers_eq_top_of_prime_card (p := r) (show Nat.card (Multiplicative (ZMod r)) = r from Nat.card_zmod r) hs1
    obtain ⟨m,hm⟩ : Multiplicative.ofAdd (1 : ZMod r) ∈ zpowers s := hgen ▸ mem_top _
    let i := (MulAut.conj a).toMonoidHom.comp j
    apply fixed_two_subgroup hr Q.isPGroup' i ((MulAut.conj a).injective.comp hj)
    intro t
    have hc := ((commute t).pow_right (orderOf x/r)).map (MulAut.conj a).toMonoidHom
    change Commute (i t) (MulAut.conj a z) at hc
    rw [← hs] at hc
    change s^m = .ofAdd (1 : ZMod r) at hm
    rw [← hm,map_zpow]; exact hc.zpow_right m

private lemma semilinear_prime_R {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r) : HasPropertyR (Semi2 r) := by
  let A := Base2 r
  let G := Semi2 r
  let i : A →* G := SemidirectProduct.inl
  let : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  apply lem_2_1_basics_proved.2.2.mpr; intro q hq hd; let : Fact q.Prime := ⟨hq⟩
  by_cases h : q = 2
  · subst q
    let Q : Sylow 2 A := default
    let C := (Q : Subgroup A).map i
    have hr2 : ¬2 ∣ r := ((Fact.out : r.Prime).odd_of_ne_two (by omega)).not_two_dvd_nat
    have hidx : ¬2 ∣ C.index := by
      change ¬2 ∣ ((Q : Subgroup A).map i).index
      rw [(Q : Subgroup A).index_map_of_injective (f := i) SemidirectProduct.inl_injective,
        show i.range = (SemidirectProduct.rightHom : G →* Multiplicative (ZMod r)).ker from SemidirectProduct.range_inl_eq_ker_rightHom,
        index_ker,MonoidHom.range_eq_top.mpr SemidirectProduct.rightHom_surjective,card_top]
      exact Nat.prime_two.not_dvd_mul Q.not_dvd_index (show ¬2 ∣ Nat.card (ZMod r) by rwa [Nat.card_zmod])
    let P := (Q.isPGroup'.map i).toSylow hidx
    exact local_via_subgroup i SemidirectProduct.inl_injective Q P rfl (pgl2_propertyR 2 r) (prime_field_local_F hr)
  · let P : Sylow q G := default
    intro χ hχ
    obtain ⟨a,ha,b,hb,he⟩ := hasLocalFullCyclicInd_of_isCyclic_sylow hq P (prime_nondef_cyclic hr h P) χ hχ
    exact ⟨0,a,ha,b,hb,by simpa using he⟩

theorem psl2_prime_field_extension_R (r : ℕ) [Fact r.Prime] (hr : 5 ≤ r) : HasPropertyR (PSL2FieldExt r) :=
  hasPropertyR_of_mulEquiv (even_semilinear_equiv r) (semilinear_prime_R hr)

/-- The odd-order field-projection branch of Proposition 4.4 in both directions. -/
theorem psl2_odd_field_iff {p f r : ℕ} [Fact p.Prime] [NeZero f]
    (G : Subgroup (PGammaL2 p f (NeZero.ne f))) (hG : ∀ x : PSL(2,GaloisField p f),
      SemidirectProduct.inl (Matrix.ProjectiveSpecialLinearGroup.toPGL x) ∈ G)
    (hr : r.Prime) (hodd : r ≠ 2) (hrG : r ∣ Nat.card (G.map SemidirectProduct.rightHom)) :
    HasPropertyR G ↔ (p = 2 ∧ f.Prime ∧ 5 ≤ f ∧ ∃ _ : Fact f.Prime, Nonempty (G ≃* PSL2FieldExt f)) := by
  refine ⟨fun h => psl2_odd_field_necessary G hG h hr hodd hrG,?_⟩
  rintro ⟨_,_,hf,hf',⟨e⟩⟩
  exact hasPropertyR_of_mulEquiv e (psl2_prime_field_extension_R f hf)
end PrimeExtensions

end OuterCoordinates

open Matrix SemidirectProduct

section SemilinearTori
open Matrix.ProjGenLinGroup
private abbrev gammaDiag (p f : ℕ) [Fact p.Prime] [NeZero f] : (GaloisField p f)ˣ →* PGammaL2 p f (NeZero.ne f) :=
  SemidirectProduct.inl.comp (diagProj (GaloisField p f))
private abbrev gammaSwap (p f : ℕ) [Fact p.Prime] [NeZero f] : PGammaL2 p f (NeZero.ne f) :=
  SemidirectProduct.inl (Matrix.ProjGenLinGroup.mk (swapGL (GaloisField p f)))

private lemma gammaSwap_sq (p f : ℕ) [Fact p.Prime] [NeZero f] : gammaSwap p f^2 = 1 := by
  let K := GaloisField p f
  have hs : (swapGL K)^2 = 1 := by
    apply Units.ext; change (swapGL K).val^2 = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [swapGL,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
  change ((SemidirectProduct.inl.comp mk) (swapGL K))^2 = _
  rw [← map_pow,hs,map_one]

private lemma gammaSwap_diag (p f : ℕ) [Fact p.Prime] [NeZero f] (v : (GaloisField p f)ˣ) :
    gammaSwap p f * gammaDiag p f v = gammaDiag p f v⁻¹ * gammaSwap p f := by
  let K := GaloisField p f
  change SemidirectProduct.inl (Matrix.ProjGenLinGroup.mk (swapGL K))*SemidirectProduct.inl (diagProj K v) =
    (SemidirectProduct.inl (diagProj K v⁻¹)*SemidirectProduct.inl (Matrix.ProjGenLinGroup.mk (swapGL K)) : PGammaL2 p f (NeZero.ne f))
  rw [← map_mul,← map_mul]; apply congrArg SemidirectProduct.inl
  change Matrix.ProjGenLinGroup.mk (swapGL K * diagLift K v) = Matrix.ProjGenLinGroup.mk (diagLift K v⁻¹ * swapGL K)
  apply proj_eq_of_scale K v⁻¹
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [swapGL,diagLift,Matrix.mul_apply,Fin.sum_univ_two]

private lemma frob_on_diag {p f : ℕ} [Fact p.Prime] (v : (GaloisField p f)ˣ) (n : ℕ) :
    ((frobAutoPGL2 p f)^n) (diagProj (GaloisField p f) v) = diagProj _ (v^(p^n)) := by
  let K := GaloisField p f
  have step (z : Kˣ) : frobAutoPGL2 p f (diagProj K z) = diagProj K (z^p) := by
    apply congrArg Matrix.ProjGenLinGroup.mk; apply Units.ext
    change (galoisFrobEquiv p f).toRingHom.mapMatrix !![(z:K),0;0,1] = !![((z^p:Kˣ):K),0;0,1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply,galoisFrobEquiv]; rfl
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',MulAut.mul_apply,ih,step,← pow_mul,pow_succ]

private lemma gammaField_diag {p f : ℕ} [Fact p.Prime] [NeZero f] (s : Multiplicative (ZMod f)) (v : (GaloisField p f)ˣ) :
    (SemidirectProduct.inr s : PGammaL2 p f (NeZero.ne f)) * gammaDiag p f v =
    gammaDiag p f (v^(p^s.toAdd.val)) * SemidirectProduct.inr s := by
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left,SemidirectProduct.left_inr,SemidirectProduct.right_inr,
      gammaDiag,MonoidHom.comp_apply,SemidirectProduct.left_inl,SemidirectProduct.right_inl,map_one,mul_one,one_mul]
    exact frob_on_diag v _
  · change s*1 = 1*s; simp

private lemma gammaField_swap {p f : ℕ} [Fact p.Prime] [NeZero f] (s : Multiplicative (ZMod f)) :
    Commute (SemidirectProduct.inr s : PGammaL2 p f (NeZero.ne f)) (gammaSwap p f) := by
  let K := GaloisField p f
  let z := Matrix.ProjGenLinGroup.mk (swapGL K)
  have step : frobAutoPGL2 p f z = z := by
    apply congrArg Matrix.ProjGenLinGroup.mk; apply Units.ext
    change (galoisFrobEquiv p f).toRingHom.mapMatrix !![(0:K),1;1,0] = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [swapGL,RingHom.mapMatrix_apply]
  have h (n : ℕ) : ((frobAutoPGL2 p f)^n) z = z := by
    induction n with | zero => simp | succ n ih => rw [pow_succ',MulAut.mul_apply,ih,step]
  apply SemidirectProduct.ext
  · simp only [gammaSwap,SemidirectProduct.mul_left,SemidirectProduct.left_inr,SemidirectProduct.right_inr,
      SemidirectProduct.left_inl,SemidirectProduct.right_inl,map_one,mul_one,one_mul]
    exact h _
  · simp [gammaSwap]

private lemma diagonal_square_mem {p f : ℕ} [Fact p.Prime] [NeZero f] (G : Subgroup (PGammaL2 p f (NeZero.ne f)))
    (hG : pslSub p f ≤ G) {v : (GaloisField p f)ˣ} (hv : IsSquare v) : gammaDiag p f v ∈ G := by
  apply hG; rw [← outer_kernel]
  change (determinantClass _ (diagProj _ v), (1 : Multiplicative (ZMod f))) = (1,1)
  refine Prod.ext ?_ rfl
  apply (QuotientGroup.eq_one_iff _).mpr
  obtain ⟨b,hb⟩ := hv
  exact ⟨b,Units.ext (by change (b:GaloisField p f)^2 = (diagLift _ v).val.det; simp [diagLift,det_fin_two,hb,pow_two])⟩

private lemma swap_square_mem {p f : ℕ} [Fact p.Prime] [NeZero f] (G : Subgroup (PGammaL2 p f (NeZero.ne f)))
    (hG : pslSub p f ≤ G) (hv : IsSquare (-1 : (GaloisField p f)ˣ)) : gammaSwap p f ∈ G := by
  apply hG; rw [← outer_kernel]
  change (determinantClass _ (Matrix.ProjGenLinGroup.mk (swapGL _)), (1 : Multiplicative (ZMod f))) = (1,1)
  refine Prod.ext ?_ rfl
  apply (QuotientGroup.eq_one_iff _).mpr
  obtain ⟨b,hb⟩ := hv
  refine ⟨b,Units.ext ?_⟩
  change (b:GaloisField p f)^2 = (swapGL _).val.det
  simpa [swapGL,det_fin_two,pow_two] using (congrArg Units.val hb).symm

private lemma semilinear_two_lift {p f : ℕ} [Fact p.Prime] [NeZero f] (G : Subgroup (PGammaL2 p f (NeZero.ne f)))
    (hG : pslSub p f ≤ G) (s : Multiplicative (ZMod f)) (hs : s ∈ G.map SemidirectProduct.rightHom) :
    ∃ (b : (GaloisField p f)ˣ) (n : ℕ), b^(2^n) = 1 ∧ gammaDiag p f b*SemidirectProduct.inr s ∈ G := by
  let K := GaloisField p f
  let π := QuotientGroup.mk' (squareUnits K)
  let S : Sylow 2 Kˣ := default
  let T := S.mapSurjective (f := π) (QuotientGroup.mk'_surjective _)
  have hTD : IsPGroup 2 (squareClass K) := IsPGroup.of_card_dvd_pow (n := 1) (squareClass_card K)
  have htop := T.is_maximal' (hTD.to_subgroup ⊤) le_top
  obtain ⟨x,hx,hxs⟩ := hs
  have hm : determinantClass K x.left ∈ T := htop.le (mem_top _)
  obtain ⟨b,hb,he⟩ := hm
  obtain ⟨n,hn⟩ := S.isPGroup' (⟨b,hb⟩ : S)
  refine ⟨b,n,congrArg Subtype.val hn,?_⟩
  have hpair : gammaDiag p f b*SemidirectProduct.inr s = (⟨diagProj K b,s⟩ : PGammaL2 p f (NeZero.ne f)) := by
    apply SemidirectProduct.ext <;> simp [K,gammaDiag,SemidirectProduct.mul_left,SemidirectProduct.mul_right]
  rw [hpair]; apply (overgroup_membership G hG _).mpr; refine ⟨x,hx,Prod.ext ?_ ?_⟩
  ·
    change determinantClass K x.left = π (diagLift K b).det
    have hd : (diagLift K b).det = b := Units.ext (by simp [diagLift,det_fin_two])
    rw [hd]; exact he.symm
  · exact hxs

private lemma inverting_two_excludes {G : Type*} [Group G] [Finite G] (x c w : G)
    (hx : x ≠ 1) (ho : (orderOf x).Coprime 2) (hc4 : orderOf c = 4) {n : ℕ} (hw : w^(2^n) = 1)
    (hcx : Commute c x) (hwx : Commute w x) (hinv : w*c*w⁻¹ = c⁻¹) : ¬HasPropertyR G := by
  intro hR
  let C := centralizer ({x} : Set G)
  let a : C := ⟨c,mem_centralizer_singleton_iff.mpr hcx.eq⟩
  let b : C := ⟨w,mem_centralizer_singleton_iff.mpr hwx.eq⟩
  have hi : MulAut.conj b a = a⁻¹ := Subtype.ext hinv
  have hA := IsPGroup.of_card (p := 2) (n := 2) (G := zpowers a) ((Nat.card_zpowers a).trans
    ((orderOf_injective C.subtype C.subtype_injective a).symm.trans hc4))
  have hB := IsPGroup.of_card_dvd_pow (p := 2) (n := n) (G := zpowers b) (by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one (Subtype.ext hw))
  have hn : zpowers b ≤ normalizer (zpowers a : Set C) := by
    apply zpowers_le.mpr; rw [Subgroup.mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
    change zpowers (MulAut.conj b a) = _; rw [hi,zpowers_inv]
  obtain ⟨T,hT⟩ := (hB.to_sup_of_normal_right' hA hn).exists_le_sylow
  have hloc : HasLocalPropertyR G 2 := by intro χ ht; obtain ⟨u,hu⟩ := hR χ ht; exact ⟨u,_,hu,0,zero_mem _,by simp⟩
  have : IsCyclic T := hasLocalConditionF_of_hasLocalPropertyR Nat.prime_two hloc x hx ho T
  let u : T := ⟨a,hT ((le_sup_right : zpowers a ≤ zpowers b ⊔ zpowers a) (mem_zpowers a))⟩
  let v : T := ⟨b,hT ((le_sup_left : zpowers b ≤ zpowers b ⊔ zpowers a) (mem_zpowers b))⟩
  have comm : w*c = c*w := congrArg (fun z : T => z.val.val) (mul_comm' v u)
  have he : c = c⁻¹ := by simpa [comm,mul_assoc] using hinv
  have hd := orderOf_dvd_of_pow_eq_one (show c^2 = 1 by rw [pow_two,← mul_inv_cancel c]; exact congrArg (c*·) he)
  rw [hc4] at hd; exact (by decide : ¬4 ∣ 2) hd


private lemma large_subfield_witness {p f : ℕ} [Fact p.Prime] [NeZero f]
    (G : Subgroup (PGammaL2 p f (NeZero.ne f))) (hG : pslSub p f ≤ G)
    (a c b : (GaloisField p f)ˣ) (j : ℤ) (τ : PGammaL2 p f (NeZero.ne f)) (hτ : τ^2 = 1)
    (hact : ∀ z, τ*gammaDiag p f z = gammaDiag p f (z^j)*τ)
    (wmem : gammaDiag p f b*τ ∈ G) {n : ℕ} (hb : b^(2^n) = 1)
    (hca : IsSquare c) (ha : IsSquare a) (hc : orderOf c = 4) (han : a ≠ 1)
    (haodd : (orderOf a).Coprime 2) (haf : a^j = a) (hcf : c^j = c⁻¹) : ¬HasPropertyR G := by
  let D := gammaDiag p f
  have hi : Function.Injective D := SemidirectProduct.inl_injective.comp (diagProj_inj _)
  let x : G := ⟨D a,diagonal_square_mem G hG ha⟩
  let t : G := ⟨D c,diagonal_square_mem G hG hca⟩
  let w : G := ⟨D b*τ,wmem⟩
  have hox : orderOf x = orderOf a :=
    (orderOf_injective G.subtype G.subtype_injective x).symm.trans (orderOf_injective D hi a)
  have hot : orderOf t = 4 :=
    (orderOf_injective G.subtype G.subtype_injective t).symm.trans ((orderOf_injective D hi c).trans hc)
  have hpow : (D b*τ)^2 = D (b*b^j) := by
    calc _ = D b*((τ*D b)*τ) := by rw [pow_two]; group
         _ = _ := by rw [hact,map_mul,mul_assoc,show τ*τ = 1 from (pow_two τ).symm.trans hτ,mul_one]
  have hw : w^(2^(n+1)) = 1 := by
    apply Subtype.ext; change (D b*τ)^(2^(n+1)) = 1
    rw [pow_succ',pow_mul,hpow]
    rw [← map_pow,mul_pow,hb,one_mul,← zpow_natCast _ (2^n),← zpow_mul,mul_comm j,zpow_mul,zpow_natCast,hb,one_zpow,map_one]
  apply inverting_two_excludes x t w (fun he => han (hi ((congrArg Subtype.val he).trans (map_one D).symm)))
    (hox ▸ haodd) hot hw
  · apply Subtype.ext; change D c*D a = D a*D c; rw [← map_mul,← map_mul,mul_comm]
  · apply Subtype.ext
    change (D b*τ)*D a = D a*(D b*τ)
    rw [mul_assoc,hact,haf,← mul_assoc,← mul_assoc,← map_mul,← map_mul,mul_comm b a]
  · apply Subtype.ext; change (D b*τ)*D c*(D b*τ)⁻¹ = (D c)⁻¹
    apply (mul_inv_eq_iff_eq_mul).mpr
    rw [mul_assoc,hact,hcf,← map_inv,← mul_assoc,← mul_assoc,← map_mul,← map_mul,mul_comm b c⁻¹]

private lemma even_field_large_odd {p f : ℕ} [Fact p.Prime] [NeZero f]
    (hp : p ≠ 2) (G : Subgroup (PGammaL2 p f (NeZero.ne f))) (hG : pslSub p f ≤ G)
    {k : ℕ} (hf : f = 2*k) (hu : 3 < p^k) (hs : Multiplicative.ofAdd (k : ZMod f) ∈ G.map SemidirectProduct.rightHom) :
    ¬ HasPropertyR G := by
  let K := GaloisField p f
  let D := gammaDiag p f
  let u := p^k
  change 3 < u at hu
  have hodd : Odd u := ((Fact.out : p.Prime).odd_of_ne_two hp).pow
  have hk : 0 < k := by have := NeZero.ne f; omega
  let s : Multiplicative (ZMod f) := .ofAdd (k:ZMod f)
  let t : PGammaL2 p f (NeZero.ne f) := SemidirectProduct.inr s
  have hsk : s.toAdd.val = k := ZMod.val_natCast_of_lt (by omega)
  have ht2 : t^2 = 1 := by
    suffices he : s^2 = 1 by change (SemidirectProduct.inr s)^2 = _; rw [← map_pow,he,map_one]
    apply Multiplicative.toAdd.injective
    change 2 • (k:ZMod f) = 0
    rw [two_nsmul,← Nat.cast_add,show k+k = f by omega,ZMod.natCast_self]
  have ht (z : Kˣ) : t*D z = D (z^u)*t := by simpa only [hsk] using gammaField_diag s z
  let S := gammaSwap p f
  have hS : S^2 = 1 := gammaSwap_sq p f
  have hscomm : Commute t S := gammaField_swap s
  obtain ⟨b,n,hb,hw⟩ := semilinear_two_lift G hG s hs
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  let N := Nat.card Kˣ
  have hN : N = (u-1)*(u+1) := by
    change Nat.card (GaloisField p f)ˣ = _; rw [Nat.card_units,GaloisField.card p f (NeZero.ne f),hf,mul_comm 2 k,pow_mul]
    change u^2-1 = _; obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0); rw [hv]; simp [pow_two,Nat.succ_mul,Nat.mul_succ]
  have h8 : 8 ∣ N := by
    rw [hN]; by_cases h : u%4 = 1
    · exact mul_dvd_mul (by omega : 4 ∣ u-1) (by obtain ⟨v,hv⟩ := hodd; omega : 2 ∣ u+1)
    · exact mul_dvd_mul (by obtain ⟨v,hv⟩ := hodd; omega : 2 ∣ u-1) (by obtain ⟨v,hv⟩ := hodd; omega : 4 ∣ u+1)
  let c := g^(N/4)
  have hc : orderOf c = 4 := by
    change orderOf (g^(N/4)) = 4
    rw [← show orderOf g = N from hg]; exact orderOf_pow_orderOf_div (orderOf_pos _).ne' (hg ▸ (by omega : 4 ∣ N))
  have hcs : IsSquare c := ⟨g^(N/8),by change g^(N/4) = _; rw [← pow_add]; congr 1; omega⟩
  have hminus : IsSquare (-1 : Kˣ) := by
    have h4 : c^4 = 1 := hc ▸ pow_orderOf_eq_one c
    have h2 : (c^2)^2 = 1 := by rw [← pow_mul]; exact h4
    have hn : c^2 ≠ 1 := fun h => (by decide : ¬4 ∣ 2) (hc ▸ orderOf_dvd_of_pow_eq_one h)
    have : c^2 = -1 := Units.ext ((sq_eq_one_iff.mp (show ((c^2:Kˣ):K)^2 = 1 from
      (Units.val_pow_eq_pow_val ..).symm.trans (congrArg Units.val h2))).resolve_left (fun hh => hn (Units.ext hh)))
    exact this ▸ IsSquare.sq c
  have witness (m : ℕ) (j : ℤ) (τ : PGammaL2 p f (NeZero.ne f)) (hm : m ∣ N) (hm2 : 1 < m)
      (ho : Odd m) (hτ : τ^2 = 1) (hτz : ∀ z, τ*D z = D (z^j)*τ) (hτG : D b*τ ∈ G)
      (hj : j ≡ 1 [ZMOD (m:ℤ)]) (hj4 : j ≡ -1 [ZMOD 4]) : ¬HasPropertyR G := by
    let a := g^(N/m)
    have ha : orderOf a = m := by
      change orderOf (g^(N/m)) = m
      rw [← show orderOf g = N from hg]; exact orderOf_pow_orderOf_div (orderOf_pos _).ne' (hg ▸ hm)
    have hsq : IsSquare a := by
      obtain ⟨v,hv⟩ := ho
      refine ⟨a^(v+1),?_⟩
      rw [← pow_add,show v+1+(v+1) = orderOf a+1 by omega,pow_succ,pow_orderOf_eq_one,one_mul]
    have hx : a ≠ 1 := by intro he; rw [he,orderOf_one] at ha; omega
    have hfix : a^j = a := by nth_rw 2 [← zpow_one a]; apply zpow_eq_zpow_iff_modEq.mpr; rwa [ha]
    have hinv : c^j = c⁻¹ := by rw [← zpow_neg_one c]; apply zpow_eq_zpow_iff_modEq.mpr; rwa [hc]
    exact large_subfield_witness G hG a c b j τ hτ hτz hτG hb hcs hsq hc hx (ha ▸ Nat.coprime_two_right.mpr ho) hfix hinv
  by_cases h : u%4 = 3
  · let m := (u-1)/2
    have hm : m*2 = u-1 := by dsimp [m]; omega
    refine witness m u t ((hm ▸ dvd_mul_right m 2).trans (hN ▸ dvd_mul_right (u-1) (u+1))) (by omega)
      ⟨m/2,by omega⟩ ht2 (fun z => by simpa using ht z) hw ?_ ?_
    · rw [Int.modEq_iff_dvd]; exact ⟨-2,by omega⟩
    · rw [Int.modEq_iff_dvd]; omega
  · let m := (u+1)/2
    have hu1 : u%4 = 1 := by obtain ⟨v,hv⟩ := hodd; omega
    have hm : m*2 = u+1 := by dsimp [m]; omega
    have hsG := swap_square_mem G hG hminus
    refine witness m (-(u:ℤ)) (t*S) ((hm ▸ dvd_mul_right m 2).trans (hN ▸ dvd_mul_left _ _)) (by omega)
      ⟨m/2,by omega⟩ (by rw [hscomm.mul_pow,ht2,hS,one_mul]) ?_ (by rw [← mul_assoc]; exact G.mul_mem hw hsG) ?_ ?_
    · intro z; rw [mul_assoc,gammaSwap_diag,← mul_assoc,ht,mul_assoc,zpow_neg,zpow_natCast,inv_pow]
    · rw [Int.modEq_iff_dvd]; exact ⟨2,by omega⟩
    · rw [Int.modEq_iff_dvd]; omega

end SemilinearTori

private theorem cyclic_two_sylow_of_quotient_four_psl {A : Type*} [Group A] [Finite A]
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
  have hbound := (lem_2_5_small_support_proved 2 Nat.prime_two T hn ((fun χ hχ => by obtain ⟨a,ha⟩ := hR χ hχ; exact ⟨a,_,ha,0,zero_mem _,by simp⟩))).2.1 (l.comp π)
  let φ := (l.comp π).comp (T : Subgroup A).subtype
  have hd : orderOf (φ x) ∣ orderOf φ := orderOf_dvd_of_pow_eq_one (DFunLike.congr_fun (pow_orderOf_eq_one φ) x)
  have he : orderOf (φ x) = 4 := by
    change orderOf (l (j x)) = 4; rw [hx,orderOf_injective l hi,hu,hU]
  rw [he] at hd
  exact (not_lt_of_ge (Nat.le_of_dvd (orderOf_pos φ) hd)) hbound


private lemma field_quotient {p f n : ℕ} [Fact p.Prime] [NeZero f] [NeZero n]
    (G : Subgroup (PGammaL2 p f (NeZero.ne f))) (hn : n ∣ Nat.card (fieldPart G)) :
    ∃ π : G →* Multiplicative (ZMod n), Function.Surjective π := by
  let D := fieldPart G
  let m := Nat.card D
  let : NeZero m := ⟨Nat.card_pos.ne'⟩
  let e : D ≃* Multiplicative (ZMod m) := mulEquivOfCyclicCardEq (by change m = Nat.card (ZMod m); simp)
  let l : G →* D := (SemidirectProduct.rightHom : PGammaL2 p f (NeZero.ne f) →* _).subgroupMap G
  let c := (ZMod.castHom hn (ZMod n)).toAddMonoidHom.toMultiplicative
  exact ⟨c.comp (e.toMonoidHom.comp l),(show Function.Surjective c from ZMod.castHom_surjective hn).comp
    (e.surjective.comp (MonoidHom.subgroupMap_surjective _ _))⟩

private lemma bit_cube_excludes {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    (π : G →* Bit) (hp : Function.Surjective π) (q : P →* E8) (hq : Function.Surjective q) :
    ¬ HasPropertyR G := by
  have hn : ¬IsCyclic P := by
    intro h; have : IsCyclic E8 := isCyclic_of_surjective q hq
    have : IsCyclic (Bit × Bit) := isCyclic_of_surjective (MonoidHom.fst (Bit × Bit) Bit) Prod.fst_surjective
    have hh := IsCyclic.exponent_eq_card (α := Bit × Bit)
    norm_num [Bit,Monoid.exponent_prod,Monoid.exponent_multiplicative,Nat.card_prod] at hh
  intro hR
  have hl : HasLocalPropertyR G 2 := by
    intro χ hχ; obtain ⟨a,ha⟩ := hR χ hχ; exact ⟨a,_,ha,0,zero_mem _,by simp⟩
  have hr := ((lem_2_5_small_support_proved 2 Nat.prime_two P hn hl).2.2 ⟨π,hp⟩).2
  have h := Nat.prime_two.pow_dvd_iff_le_factorization Nat.card_pos.ne' |>.mp (show 2^3 ∣ _ from frattini_cube q hq)
  change (Nat.card (P ⧸ frattini P)).factorization 2 = 2 at hr
  omega

private lemma no_four_quotient_with_translations {f : ℕ} [NeZero f] (hf : 2 ≤ f)
    (G : Subgroup (PGammaL2 2 f (NeZero.ne f))) (hG : pslSub 2 f ≤ G)
    (hd : 4 ∣ Nat.card (fieldPart G)) : ¬HasPropertyR G := by
  intro hR
  let K := GaloisField 2 f
  let i : Multiplicative K →* G := (SemidirectProduct.inl.comp (upperPGL K)).codRestrict G
    (fun x => hG ⟨upperPSL K x,rfl⟩)
  have hi : Function.Injective i := fun _ _ h => upperPGL_inj K (SemidirectProduct.inl_injective (congrArg Subtype.val h))
  have hcard : Nat.card (Multiplicative K) = 2^f := GaloisField.card 2 f (NeZero.ne f)
  obtain ⟨Q,hQ⟩ := ((IsPGroup.of_card hcard).of_surjective i.rangeRestrict i.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨π,hπ⟩ := field_quotient G hd
  have hcy := cyclic_two_sylow_of_quotient_four_psl hR π hπ Q
  have : IsCyclic i.range := Subgroup.isCyclic_of_le hQ
  have : IsCyclic (Multiplicative K) := isCyclic_of_surjective (MonoidHom.ofInjective hi).symm.toMonoidHom (MonoidHom.ofInjective hi).symm.surjective
  have hc : Nat.card (Multiplicative K) ∣ 2 := by
    rw [← IsCyclic.exponent_eq_card]; apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x; apply Multiplicative.toAdd.injective; change 2 • x.toAdd = 0
    rw [nsmul_eq_mul,show (↑(2:ℕ) : K) = 0 from CharP.cast_eq_zero _ 2,zero_mul]
  rw [hcard] at hc
  have := Nat.le_of_dvd (by decide : 0 < 2) hc
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hf
  omega

private def torsionZMod {A : Type*} [Group A] (n : ℕ) [NeZero n] (a : A) (ha : a^n = 1) : Multiplicative (ZMod n) →* A where
  toFun x := a^x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul,ZMod.val_add,← pow_add]
    have h := Nat.div_add_mod (x.toAdd.val+y.toAdd.val) n
    conv_rhs => rw [← h,pow_add,pow_mul,ha,one_pow,one_mul]

private lemma even_projection_mem {f : ℕ} [NeZero f] (G : Subgroup (PGammaL2 2 f (NeZero.ne f))) (hle : pslSub 2 f ≤ G)
    (x : PGammaL2 2 f (NeZero.ne f)) (hx : x.right ∈ fieldPart G) : x ∈ G := by
  obtain ⟨y,hy,he⟩ := hx
  exact (overgroup_membership G hle _).mpr ⟨y,hy,Prod.ext ((squareClass_two f _).trans (squareClass_two f _).symm) he⟩

private lemma even_overgroup_card {f : ℕ} [NeZero f] (G : Subgroup (PGammaL2 2 f (NeZero.ne f))) (hle : pslSub 2 f ≤ G) :
    Nat.card G = Nat.card (Base2 f)*Nat.card (fieldPart G) := by
  let π := (SemidirectProduct.rightHom : PGammaL2 2 f (NeZero.ne f) →* _).comp G.subtype
  let j := (SemidirectProduct.inl : Base2 f →* PGammaL2 2 f (NeZero.ne f)).codRestrict G (fun _ =>
    even_projection_mem G hle _ (fieldPart G).one_mem)
  have hK : j.range = π.ker := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩; rfl
    · intro x hx; refine ⟨x.val.left,Subtype.ext ?_⟩; exact SemidirectProduct.ext rfl hx.symm
  have hj : Function.Injective j := fun _ _ he => SemidirectProduct.inl_injective (congrArg Subtype.val he)
  have hπ : π.range = fieldPart G := (SemidirectProduct.rightHom : PGammaL2 2 f (NeZero.ne f) →* _).range_comp G.subtype |>.trans (by simp [fieldPart])
  rw [← π.ker.card_mul_index,index_ker,hπ,← hK,← Nat.card_congr (MonoidHom.ofInjective hj).toEquiv]

private lemma even_half_rank {f k : ℕ} [NeZero f] (hf : f = 2*k) (hk : 2 ≤ k)
    (G : Subgroup (PGammaL2 2 f (NeZero.ne f))) (hle : pslSub 2 f ≤ G) (hcard : Nat.card (fieldPart G) = 2) :
    ¬HasPropertyR G := by
  let L := GaloisField 2 k
  let K := GaloisField 2 f
  let D := fieldPart G
  obtain ⟨ι⟩ : Nonempty (L →ₐ[ZMod 2] K) := FiniteField.nonempty_algHom_of_finrank_dvd (by
    change Module.finrank (ZMod 2) (GaloisField 2 k) ∣ Module.finrank (ZMod 2) (GaloisField 2 f)
    rw [GaloisField.finrank 2 (by omega : k ≠ 0),GaloisField.finrank 2 (NeZero.ne f),hf]; exact dvd_mul_left _ _)
  let _ : Algebra L K := ι.toRingHom.toAlgebra
  let := Fintype.ofFinite L
  let := Fintype.ofFinite K
  have hL : Fintype.card L = 2^k := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 k (by omega))
  have hK : Fintype.card K = 2^f := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 f (NeZero.ne f))
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic L K
  have hφ (x : K) : φ x = x^(2^k) := by
    change x^(Fintype.card L) = _; rw [hL]
  let α := φ.toAddEquiv.toMultiplicative
  have ha : α^2 = 1 := by
    ext x : 1; apply Multiplicative.toAdd.injective
    change φ (φ x.toAdd) = x.toAdd
    rw [hφ,hφ,← pow_mul,← pow_add,show k+k = f by omega,← hK,FiniteField.pow_card]
  let θ := zmodAutAction 2 (by decide) α ha
  let X := Multiplicative K ⋊[θ] Bit
  let s : Multiplicative (ZMod f) := .ofAdd (k:ZMod f)
  have hsk : s.toAdd.val = k := ZMod.val_natCast_of_lt (by omega)
  have hs1 : s ≠ 1 := by
    intro h; have hv := congrArg (fun x : Multiplicative (ZMod f) => x.toAdd.val) h
    rw [hsk,toAdd_one,ZMod.val_zero] at hv; omega
  have hs2 : s^2 = 1 := by
    apply Multiplicative.toAdd.injective; change 2 • (k:ZMod f) = 0
    rw [two_nsmul,← Nat.cast_add,show k+k = f by omega,ZMod.natCast_self]
  have hsD : s ∈ D := (IsCyclic.subgroup_le_iff_card_dvd.mpr (show Nat.card (zpowers s) ∣ Nat.card D by
    rw [Nat.card_zpowers,orderOf_eq_prime hs2 hs1,hcard])) (mem_zpowers s)
  let t := torsionZMod 2 s hs2
  have bits : ∀ x : Bit, x = 1 ∨ x = .ofAdd 1 := by decide
  have ht : Function.Injective t := by
    apply (injective_iff_map_eq_one t).mpr; intro x hx
    rcases bits x with h|h; exact h
    rw [h] at hx; change s^(1:ZMod 2).val = 1 at hx; rw [show (1:ZMod 2).val=1 by decide,pow_one] at hx; exact False.elim (hs1 hx)
  let A := PGammaL2 2 f (NeZero.ne f)
  let φA := zmodAutAction f (NeZero.ne f) (frobAutoPGL2 2 f) (frobAutoPGL2_pow_eq_one 2 f (NeZero.ne f))
  have hcomp (b : Bit) : (upperPGL K).comp (θ b).toMonoidHom = (φA (t b)).toMonoidHom.comp (upperPGL K) := by
    apply MonoidHom.ext; intro x
    rcases bits b with rfl|rfl
    · simp only [map_one,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.one_apply]
    · change upperPGL K (((α^(1:ZMod 2).val) x)) = ((frobAutoPGL2 2 f)^(t (.ofAdd 1)).toAdd.val) (upperPGL K x)
      rw [show t (.ofAdd 1) = s by change s^(1:ZMod 2).val = s; rw [show (1:ZMod 2).val=1 by decide,pow_one],hsk,show (1:ZMod 2).val = 1 from rfl,pow_one]
      exact (congrArg (upperPGL K) (congrArg Multiplicative.ofAdd (hφ x.toAdd))).trans ((frob_upper (p := 2) (f := f) k x.toAdd).symm)
  let J : X →* A := SemidirectProduct.map (upperPGL K) t hcomp
  have hjG (x : X) : J x ∈ G := even_projection_mem G hle _ (D.pow_mem hsD x.right.toAdd.val)
  let j := J.codRestrict G hjG
  have hj : Function.Injective j := by
    intro x y h; have he : J x = J y := congrArg Subtype.val h
    exact SemidirectProduct.ext (upperPGL_inj K (congrArg SemidirectProduct.left he)) (ht (congrArg SemidirectProduct.right he))
  have hc : Nat.card j.range = 2^(f+1) := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hj).toEquiv,SemidirectProduct.card,pow_succ]
    exact congrArg₂ (·*·) (GaloisField.card 2 f (NeZero.ne f)) (Nat.card_zmod 2)
  have hi : j.range.index = (2^f)^2-1 := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(f+1))
    rw [← hc,j.range.card_mul_index,even_overgroup_card G hle,hcard,pgl_order,GaloisField.card 2 f (NeZero.ne f),hc,pow_succ]
    ring
  let P : Sylow 2 G := (IsPGroup.of_card hc).toSylow (by
    rw [hi]
    have h := dvd_pow_self 2 (NeZero.ne f)
    have h' := h.trans (dvd_pow_self (2^f) (by decide : 2 ≠ 0))
    have hp : 0 < (2^f)^2 := by positivity
    omega)
  let e : X ≃* P := MonoidHom.ofInjective hj
  let β := (Module.finBasis (ZMod 2) L).reindex (finCongr (GaloisField.finrank 2 (by omega : k ≠ 0)))
  let i₀ : Fin k := ⟨0,by omega⟩
  let i₁ : Fin k := ⟨1,by omega⟩
  let l : Multiplicative L →* Bit × Bit :=
    ((Pi.evalAddMonoidHom (fun _ : Fin k => ZMod 2) i₀).comp β.equivFun.toAddMonoidHom).toMultiplicative.prod
    (((Pi.evalAddMonoidHom (fun _ : Fin k => ZMod 2) i₁).comp β.equivFun.toAddMonoidHom).toMultiplicative)
  have hl : Function.Surjective l := by
    rintro ⟨b,c⟩
    refine ⟨.ofAdd (β.equivFun.symm (fun i => if i.val = 0 then b.toAdd else c.toAdd)),?_⟩
    apply Prod.ext <;> apply Multiplicative.toAdd.injective <;> change β.equivFun (β.equivFun.symm _) _ = _
    all_goals rw [LinearEquiv.apply_symm_apply]; simp [i₀,i₁]
  let Tr := Algebra.trace L K
  let out : X →* E8 := {
    toFun x := (l (.ofAdd (Tr x.left.toAdd)),x.right)
    map_one' := by simp [Tr]
    map_mul' x y := by
      refine Prod.ext ?_ rfl
      change l (.ofAdd (Tr (x.left.toAdd + ((θ x.right) y.left).toAdd))) = _ * _
      have fix : Tr (((θ x.right) y.left).toAdd) = Tr y.left.toAdd := by
        rcases bits x.right with h|h
        · rw [h,map_one,MulAut.one_apply]
        · rw [h]; change Tr (((α^(1:ZMod 2).val) y.left).toAdd) = _
          rw [show (1:ZMod 2).val = 1 from rfl,pow_one]; exact Algebra.trace_eq_of_algEquiv φ y.left.toAdd
      rw [map_add,fix,ofAdd_add,map_mul] }
  have hout : Function.Surjective out := by
    rintro ⟨q,b⟩; obtain ⟨v,hv⟩ := hl q
    obtain ⟨u,hu⟩ := Algebra.trace_surjective L K v.toAdd
    exact ⟨⟨.ofAdd u,b⟩,Prod.ext ((congrArg (fun w : L => l (.ofAdd w)) hu).trans hv) rfl⟩
  obtain ⟨π,hπ⟩ := field_quotient G (show 2 ∣ _ by rw [hcard])
  exact bit_cube_excludes P π hπ (out.comp e.symm.toMonoidHom) (hout.comp e.symm.surjective)

section FieldProjectionCases
private lemma half_field_present {p f : ℕ} [Fact p.Prime] [NeZero f]
    (G : Subgroup (PGammaL2 p f (NeZero.ne f))) (hd : 2 ∣ Nat.card (fieldPart G)) :
    ∃ k : ℕ, 0 < k ∧ f = 2*k ∧ Multiplicative.ofAdd (k:ZMod f) ∈ fieldPart G := by
  let D := fieldPart G
  have hdf : 2 ∣ f := (hd.trans D.card_subgroup_dvd_card).trans (Nat.card_zmod f).dvd
  obtain ⟨k,hk⟩ := hdf
  have hf := NeZero.ne f
  have hpos : 0 < k := by omega
  let s : Multiplicative (ZMod f) := .ofAdd (k:ZMod f)
  have hval : s.toAdd.val = k := ZMod.val_natCast_of_lt (by omega)
  have hs : s ≠ 1 := by
    intro h; have hv := congrArg (fun a : Multiplicative (ZMod f) => a.toAdd.val) h
    rw [hval,toAdd_one,ZMod.val_zero] at hv; omega
  have hs2 : s^2 = 1 := by
    apply Multiplicative.toAdd.injective; change 2 • (k:ZMod f) = 0
    rw [two_nsmul,← Nat.cast_add,show k+k = f by omega,ZMod.natCast_self]
  exact ⟨k,hpos,hk,(IsCyclic.subgroup_le_iff_card_dvd.mpr (show Nat.card (zpowers s) ∣ Nat.card D by
    rw [Nat.card_zpowers,orderOf_eq_prime hs2 hs]; exact hd)) (mem_zpowers s)⟩

private theorem even_field_candidates {p f : ℕ} [Fact p.Prime] [NeZero f]
    (G : Subgroup (PGammaL2 p f (NeZero.ne f))) (hG : ∀ x : PSL(2,GaloisField p f),
      SemidirectProduct.inl (Matrix.ProjectiveSpecialLinearGroup.toPGL x) ∈ G)
    (hd : 2 ∣ Nat.card (fieldPart G)) (hR : HasPropertyR G) :
    (p = 2 ∧ f = 2 ∧ Nonempty (G ≃* Perm (Fin 5))) ∨ (p = 3 ∧ f = 2) := by
  have hle : pslSub p f ≤ G := by rintro _ ⟨x,rfl⟩; exact hG x
  obtain ⟨k,hk,hf,hmem⟩ := half_field_present G hd
  by_cases hp : p = 2
  · subst p
    have h4 : ¬4 ∣ Nat.card (fieldPart G) := fun h => no_four_quotient_with_translations (by omega) G hle h hR
    obtain ⟨d,hD⟩ := hd
    have hd1 : d = 1 := by
      by_contra h
      obtain ⟨r,hr,hdiv⟩ := Nat.exists_prime_and_dvd h
      have hr2 : r ≠ 2 := by
        intro he; subst r; apply h4; rw [hD]; exact mul_dvd_mul_left 2 hdiv
      have hrf := (psl2_odd_field_prime_degree G hG hR hr hr2 (hdiv.trans (hD ▸ dvd_mul_left d 2))).2
      exact hr2 (((Nat.dvd_prime hr).mp (show 2 ∣ r from hrf ▸ ⟨k,hf⟩)).resolve_left (by decide)).symm
    have hcard : Nat.card (fieldPart G) = 2 := by omega
    have hk1 : k = 1 := by by_contra! h; exact even_half_rank hf (by omega) G hle hcard hR
    have hf2 : f = 2 := by omega
    clear hf; subst f
    have full := even_full_field G hle ((fieldPart G).eq_top_of_card_eq (by change _ = Nat.card (ZMod 2); rwa [Nat.card_zmod]))
    obtain ⟨e⟩ := symmetric_five_field_extension
    exact Or.inl ⟨rfl,rfl,⟨((MulEquiv.subgroupCongr full).trans Subgroup.topEquiv).trans ((even_semilinear_equiv 2).symm.trans e.symm)⟩⟩
  · have hu : p^k ≤ 3 := le_of_not_gt fun h => even_field_large_odd hp G hle hf h hmem hR
    have hp2 := (Fact.out : p.Prime).two_le
    have hpk : p ≤ p^k := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < p) hk
    have hp3 : p = 3 := by omega
    have hk1 : k = 1 := by
      by_contra! h; have hh := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 2 ≤ k)
      rw [hp3] at hh hu; omega
    exact Or.inr ⟨hp3,by omega⟩
end FieldProjectionCases


section MathieuTen
private abbrev K9 := GaloisField 3 2
private abbrev Gamma9 := PGammaL2 3 2 (by decide)
private lemma nine_card : Nat.card K9 = 9 := GaloisField.card 3 2 (by decide)
private lemma nine_unit_card : Nat.card K9ˣ = 8 := by rw [Nat.card_units,nine_card]
private lemma nine_neg_ne : (-1 : K9ˣ) ≠ 1 := by
  intro h; have he : -(1 : K9) = 1 := congrArg Units.val h
  have hz : (2 : K9) = 0 := by linear_combination -he
  have hd := (CharP.cast_eq_zero_iff K9 3 2).mp hz
  exact (by decide : ¬3 ∣ 2) hd

private lemma quartic_ker : detQuarticPGL2_9.ker = Matrix.ProjectiveSpecialLinearGroup.toPGL.range := by
  rw [← determinantClass_kernel K9]; ext x
  induction x using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  change A.det^4 = 1 ↔ QuotientGroup.mk' (squareUnits K9) A.det = 1
  rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  let := Fintype.ofFinite K9
  have hF : Fintype.card K9 = 9 := Nat.card_eq_fintype_card.symm.trans nine_card
  have he : ringChar K9 ≠ 2 := by rw [ringChar.eq K9 3]; decide
  have hsq : IsSquare A.det ↔ A.det^4 = 1 := by simpa only [hF,show 9/2=4 by decide] using FiniteField.unit_isSquare_iff he A.det
  rw [← hsq]; constructor
  · rintro ⟨b,hb⟩; exact ⟨b,(pow_two b).trans hb.symm⟩
  · rintro ⟨b,hb⟩; exact ⟨b,hb.symm.trans (pow_two b)⟩

private lemma quartic_values (x : PGL(2,K9)) : detQuarticPGL2_9 x = 1 ∨ detQuarticPGL2_9 x = -1 := by
  induction x using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  change A.det^4 = 1 ∨ A.det^4 = -1
  have he : (A.det^4)^2 = 1 := by rw [← pow_mul,show 4*2 = Nat.card K9ˣ from nine_unit_card.symm]; exact pow_card_eq_one'
  exact (sq_eq_one_iff.mp (show ((A.det^4:K9ˣ):K9)^2 = 1 from
    (Units.val_pow_eq_pow_val ..).symm.trans (congrArg Units.val he))).imp Units.ext Units.ext

private lemma m10_card : Nat.card M10Group = 720 := by
  let s := m10SignHom
  have h1 : zpowers (-1 : K9ˣ) ≤ s.range := by
    apply zpowers_le.mpr
    refine ⟨SemidirectProduct.inr (.ofAdd (1:ZMod 2)),?_⟩
    change detQuarticPGL2_9 1*(-1)^(1:ZMod 2).val = -1
    rw [map_one,show (1:ZMod 2).val=1 by decide,one_mul,pow_one]
  have he : s.range = zpowers (-1 : K9ˣ) := by
    apply le_antisymm _ h1; rintro _ ⟨x,rfl⟩
    change detQuarticPGL2_9 x.left*(-1)^x.right.toAdd.val ∈ _
    apply Subgroup.mul_mem _ _ (npow_mem_zpowers ..)
    rcases quartic_values x.left with h|h <;> rw [h]; exact one_mem _; exact mem_zpowers _
  have hc := s.ker.card_mul_index
  rw [index_ker,he,Nat.card_zpowers,orderOf_eq_prime (by simp : (-1 : K9ˣ)^2 = 1) nine_neg_ne,
    SemidirectProduct.card,pgl_order,nine_card] at hc
  change Nat.card M10Group * 2 = 9*(9^2-1)*Nat.card (ZMod 2) at hc
  rw [Nat.card_zmod] at hc; omega

private lemma m10_contains_psl : pslSub 3 2 ≤ M10Group := by
  rintro _ ⟨z,rfl⟩
  change detQuarticPGL2_9 (Matrix.ProjectiveSpecialLinearGroup.toPGL z) * (-1) ^ (0:ZMod 2).val = 1
  simp only [ZMod.val_zero,pow_zero,mul_one]
  change Matrix.ProjectiveSpecialLinearGroup.toPGL z ∈ detQuarticPGL2_9.ker
  rw [quartic_ker]; exact ⟨z,rfl⟩

private lemma m10_involutions_inner (x : M10Group) (hx : x^2 = 1) : x.val.right = 1 := by
  by_contra hne
  let φ := frobAutoGL2 3 2
  let s := GeneralLinearGroup.scalar (Fin 2) (R := K9)
  have hbit : x.val.right = .ofAdd (1 : ZMod 2) := ((by decide : ∀ b : Bit, b = 1 ∨ b = .ofAdd 1) x.val.right).resolve_left hne
  obtain ⟨A,hA⟩ := Matrix.ProjGenLinGroup.mk_surjective x.val.left
  have hsign := x.prop
  change detQuarticPGL2_9 x.val.left * (-1 : K9ˣ)^x.val.right.toAdd.val = 1 at hsign
  rw [← hA,hbit,show (Multiplicative.ofAdd (1:ZMod 2)).toAdd.val = 1 by decide,pow_one] at hsign
  rw [pow_two] at hx
  have hprod := congrArg (fun a : M10Group => a.val.left) hx
  change x.val.left * ((frobAutoPGL2 3 2)^x.val.right.toAdd.val) x.val.left = 1 at hprod
  rw [← hA,hbit,show (Multiplicative.ofAdd (1:ZMod 2)).toAdd.val = 1 by decide,pow_one] at hprod
  change Matrix.ProjGenLinGroup.mk (A*φ A) = 1 at hprod
  have hcent := Matrix.ProjGenLinGroup.mk_eq_one.mp hprod
  obtain ⟨u,hu⟩ := GeneralLinearGroup.center_eq_range_scalar (n := Fin 2) (R := K9) ▸ hcent
  change s u = A*φ A at hu
  have hcomm : φ A * A = A * φ A := by
    apply mul_left_cancel (a := A)
    rw [← mul_assoc,← hu,GeneralLinearGroup.scalar_commute,hu]
  have hφφ : φ (φ A) = A := by
    change (φ*φ) A = A
    rw [← pow_two,show φ^2 = 1 from frobAutoGL2_pow_eq_one 3 2 (by decide)]; rfl
  have hscalar : φ (s u) = s (u^3) := by
    apply Units.ext
    change (galoisFrobEquiv 3 2).toRingHom.mapMatrix (Matrix.scalar (Fin 2) u.val) =
      Matrix.scalar (Fin 2) ((u^3:K9ˣ):K9)
    ext i j; fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply,Matrix.scalar_apply] <;> rfl
  have h3 : u^3 = u := by
    have he := congrArg φ hu
    rw [hscalar,map_mul,hφφ,hcomm,← hu] at he
    have hs : Function.Injective s := fun a b h => Units.ext (by simpa [s,GeneralLinearGroup.coe_scalar] using congrArg (fun B : GL (Fin 2) K9 => B.val 0 0) h)
    exact hs he
  have hu2 : u^2 = 1 := mul_right_cancel (b := u) (by rw [← pow_succ,one_mul]; exact h3)
  have hdφ : (φ A).det = A.det^3 := by
    apply Units.ext
    change ((galoisFrobEquiv 3 2).toRingHom.mapMatrix A.val).det = A.val.det^3
    rw [← RingHom.map_det]; rfl
  have he := congrArg GeneralLinearGroup.det hu
  have hd : A.det^4 = 1 := by
    rw [map_mul,hdφ,← pow_succ'] at he
    simpa [s,hu2] using he.symm
  change A.det^4*(-1) = 1 at hsign
  exact nine_neg_ne (by simpa [hd] using hsign)

private def mCoeff (b : Bit × Bit) : ZMod 8 :=
  (if b.1 = 1 then 1 else -1) * (if b.2 = 1 then 1 else 3)

private def mAction : Bit × Bit →* MulAut (Multiplicative (ZMod 8)) := by
  have invs : ∀ b, mCoeff b*mCoeff b = 1 := by decide
  have muls : ∀ b c, mCoeff (b*c) = mCoeff b*mCoeff c := by decide
  let f (b : Bit × Bit) : MulAut (Multiplicative (ZMod 8)) := {
    toFun x := .ofAdd (mCoeff b*x.toAdd)
    invFun x := .ofAdd (mCoeff b*x.toAdd)
    left_inv x := by simp [← mul_assoc,invs]
    right_inv x := by simp [← mul_assoc,invs]
    map_mul' x y := by simp [mul_add] }
  exact { toFun := f
          map_one' := by ext x : 1; change Multiplicative.ofAdd (mCoeff 1*x.toAdd) = x; rw [show mCoeff 1 = 1 by decide,one_mul]; rfl
          map_mul' b c := by ext x : 1; change Multiplicative.ofAdd (mCoeff (b*c)*x.toAdd) = Multiplicative.ofAdd (mCoeff b*(mCoeff c*x.toAdd))
                             rw [muls,mul_assoc] }

private abbrev Torus32 := Multiplicative (ZMod 8) ⋊[mAction] (Bit × Bit)
private def mParity : Multiplicative (ZMod 8) →* Bit :=
  (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)).toAddMonoidHom.toMultiplicative

private def pure16 : Subgroup Torus32 where
  carrier := {x | mParity x.left = 1}
  one_mem' := by decide
  mul_mem' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ha hc
    exact (by decide : ∀ (a c : Multiplicative (ZMod 8)) (b : Bit × Bit), mParity a = 1 → mParity c = 1 →
      mParity (a*(mAction b c)) = 1) a c b ha hc
  inv_mem' := by
    rintro ⟨a,b⟩ ha
    exact (by decide : ∀ (a : Multiplicative (ZMod 8)) (b : Bit × Bit), mParity a = 1 →
      mParity (((⟨a,b⟩ : Torus32)⁻¹).left) = 1) a b ha

private def mixed16 : Subgroup Torus32 where
  carrier := {x | mParity x.left = x.right.2}
  one_mem' := by decide
  mul_mem' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ha hc
    exact (by decide : ∀ (a c : Multiplicative (ZMod 8)) (b d : Bit × Bit),
      mParity a = b.2 → mParity c = d.2 → mParity (a*(mAction b c)) = (b*d).2) a c b d ha hc
  inv_mem' := by
    rintro ⟨a,b⟩ ha
    exact (by decide : ∀ (a : Multiplicative (ZMod 8)) (b : Bit × Bit), mParity a = b.2 →
      mParity (((⟨a,b⟩ : Torus32)⁻¹).left) = (b⁻¹).2) a b ha

private def cube32 : Torus32 →* E8 where
  toFun x := ((mParity x.left,x.right.1),x.right.2)
  map_one' := by decide
  map_mul' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    refine Prod.ext ?_ rfl
    exact Prod.ext ((by decide : ∀ (a c : Multiplicative (ZMod 8)) (b : Bit × Bit),
      mParity (a*(mAction b c)) = mParity a*mParity c) a c b) rfl

private def halfBit (x : Multiplicative (ZMod 8)) : Bit := .ofAdd ((x.toAdd.val/2 : ℕ) : ZMod 2)
private def cube16 : pure16 →* E8 where
  toFun x := ((halfBit x.val.left,x.val.right.1),x.val.right.2)
  map_one' := by decide
  map_mul' := by
    rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,d⟩,hc⟩
    refine Prod.ext ?_ rfl
    exact Prod.ext ((by decide : ∀ (a c : Multiplicative (ZMod 8)) (b : Bit × Bit), mParity a = 1 → mParity c = 1 →
      halfBit (a*(mAction b c)) = halfBit a*halfBit c) a c b ha hc) rfl

private lemma cube32_surjective : Function.Surjective cube32 := by
  rintro ⟨⟨a,b⟩,c⟩
  obtain ⟨i,hi⟩ := (by decide : ∀ x : Bit, ∃ i : Multiplicative (ZMod 8), mParity i = x) a
  exact ⟨⟨i,(b,c)⟩,Prod.ext (Prod.ext hi rfl) rfl⟩

private lemma cube16_surjective : Function.Surjective cube16 := by
  rintro ⟨⟨a,b⟩,c⟩
  obtain ⟨i,hi,hi'⟩ := (by decide : ∀ x : Bit, ∃ i : Multiplicative (ZMod 8), mParity i = 1 ∧ halfBit i = x) a
  exact ⟨⟨⟨i,(b,c)⟩,hi⟩,Prod.ext (Prod.ext hi' rfl) rfl⟩

private def modelA : Torus32 := ⟨.ofAdd 1,(.ofAdd 1,.ofAdd 1)⟩
private def modelS : Torus32 := ⟨1,(.ofAdd 1,1)⟩
private def sdWord (x : SemidihedralGroup 4 (by decide)) : Torus32 :=
  modelA^x.left.toAdd.val * modelS^x.right.toAdd.val

private def sdToMixed : SemidihedralGroup 4 (by decide) →* mixed16 := {
  toFun x := ⟨sdWord x,(by decide : ∀ (a : Multiplicative (ZMod 8)) (b : Bit),
    mParity (sdWord ⟨a,b⟩).left = (sdWord ⟨a,b⟩).right.2) x.left x.right⟩
  map_one' := Subtype.ext (by decide : sdWord 1 = 1)
  map_mul' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    exact Subtype.ext ((by decide : ∀ (a c : Multiplicative (ZMod 8)) (b d : Bit),
      sdWord (⟨a,b⟩*⟨c,d⟩) = sdWord ⟨a,b⟩*sdWord ⟨c,d⟩) a c b d) }

private def mixedEquiv : SemidihedralGroup 4 (by decide) ≃* mixed16 := by
  apply MulEquiv.ofBijective sdToMixed
  constructor
  · apply (injective_iff_map_eq_one _).mpr; rintro ⟨a,b⟩ h
    exact (by decide : ∀ (a : Multiplicative (ZMod 8)) (b : Bit), sdWord ⟨a,b⟩ = 1 → (⟨a,b⟩ : SemidihedralGroup 4 (by decide)) = 1)
      a b (congrArg Subtype.val h)
  · rintro ⟨⟨a,b⟩,h⟩
    obtain ⟨i,j,he⟩ := (by decide : ∀ (a : Multiplicative (ZMod 8)) (b : Bit × Bit), mParity a = b.2 →
      ∃ (i : Multiplicative (ZMod 8)) (j : Bit), sdWord ⟨i,j⟩ = ⟨a,b⟩) a b h
    exact ⟨⟨i,j⟩,Subtype.ext he⟩

private lemma card_torus32 : Nat.card Torus32 = 32 := by simp [Torus32,Bit,SemidirectProduct.card]
private lemma card_mixed16 : Nat.card mixed16 = 16 := by
  rw [← Nat.card_congr mixedEquiv.toEquiv,SemidihedralGroup,SemidirectProduct.card]; change Nat.card (ZMod 8)*Nat.card (ZMod 2) = 16; simp
private lemma card_pure16 : Nat.card pure16 = 16 := by
  let e : pure16 ≃ ({a : Multiplicative (ZMod 8) // mParity a=1} × (Bit × Bit)) := {
    toFun x := (⟨x.val.left,x.prop⟩,x.val.right)
    invFun x := ⟨⟨x.1.val,x.2⟩,x.1.prop⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_prod]
  have h : Nat.card {a : Multiplicative (ZMod 8) // mParity a=1} = 4 := by rw [Nat.card_eq_fintype_card]; decide
  rw [h]; change 4*(Nat.card (ZMod 2)*Nat.card (ZMod 2)) = 16; simp

private abbrev g9R (g : K9ˣ) : Gamma9 := gammaDiag 3 2 g
private abbrev g9S : Gamma9 := gammaSwap 3 2
private abbrev g9F : Gamma9 := SemidirectProduct.inr (.ofAdd (1:ZMod 2))
private lemma g9F_sq : g9F^2 = 1 := by
  change (SemidirectProduct.inr (.ofAdd (1:ZMod 2)) : Gamma9)^2 = _
  rw [← map_pow,show (Multiplicative.ofAdd (1:ZMod 2))^2 = 1 by decide,map_one]

private def planeBits : Bit × Bit →* Gamma9 := by
  let s := torsionZMod 2 g9S (gammaSwap_sq 3 2)
  let f := torsionZMod 2 g9F g9F_sq
  have comm (x y : Bit) : Commute (f x) (s y) := ((gammaField_swap (p := 3) (f := 2) (.ofAdd (1:ZMod 2))).pow_left x.toAdd.val).pow_right y.toAdd.val
  exact { toFun b := s b.1 * f b.2
          map_one' := by simp
          map_mul' b c := by
            change s (b.1*c.1)*f (b.2*c.2) = _
            rw [map_mul,map_mul]
            calc s b.1*s c.1*(f b.2*f c.2) = s b.1*(s c.1*f b.2)*f c.2 := by group
                 _ = _ := by rw [← (comm b.2 c.1).eq]; group }

private lemma g9R_order {g : K9ˣ} (hg : orderOf g = 8) : orderOf (g9R g) = 8 :=
  (orderOf_injective (gammaDiag 3 2) (SemidirectProduct.inl_injective.comp (diagProj_inj K9)) g).trans hg

private lemma planeBits_conj (g : K9ˣ) (hg : orderOf g = 8) (b : Bit × Bit) :
    MulAut.conj (planeBits b) (g9R g) = (g9R g)^(mCoeff b).val := by
  let R := g9R g
  have hS : MulAut.conj g9S R = R⁻¹ := by
    apply (mul_inv_eq_iff_eq_mul).mpr; rw [← map_inv]; exact gammaSwap_diag 3 2 g
  have hF : MulAut.conj g9F R = R^3 := by
    apply (mul_inv_eq_iff_eq_mul).mpr; rw [← map_pow]
    exact gammaField_diag (.ofAdd (1:ZMod 2)) g
  have hS7 : R⁻¹ = R^7 := by
    rw [← zpow_neg_one R,← zpow_natCast R 7,zpow_eq_zpow_iff_modEq,show orderOf R=8 from g9R_order hg]; decide
  have hS5 : (R⁻¹)^3 = R^5 := by
    rw [hS7,← pow_mul,pow_eq_pow_iff_modEq,show orderOf R=8 from g9R_order hg]; decide
  have bits : ∀ z : Bit, z = 1 ∨ z = .ofAdd 1 := by decide
  have val (b : Bit × Bit) : planeBits b = g9S^b.1.toAdd.val*g9F^b.2.toAdd.val := rfl
  change MulAut.conj (planeBits b) R = R^(mCoeff b).val
  obtain ⟨s,f⟩ := b
  rcases bits s with rfl|rfl <;> rcases bits f with rfl|rfl
  · rw [show (mCoeff (1,1)).val = 1 by decide,val]
    simp
  · rw [show (mCoeff (1,.ofAdd 1)).val = 3 by decide,val]
    simpa only [toAdd_one,ZMod.val_zero,pow_zero,one_mul,toAdd_ofAdd,show (1:ZMod 2).val=1 by decide,pow_one] using hF
  · rw [show (mCoeff (.ofAdd 1,1)).val = 7 by decide,val]
    simpa only [toAdd_one,ZMod.val_zero,pow_zero,mul_one,toAdd_ofAdd,show (1:ZMod 2).val=1 by decide,pow_one] using hS.trans hS7
  · rw [show (mCoeff (.ofAdd 1,.ofAdd 1)).val = 5 by decide,val]
    simp only [toAdd_ofAdd,show (1:ZMod 2).val=1 by decide,pow_one,map_mul,MulAut.mul_apply,hF,map_pow,hS,hS5]

private def nineSylowModel (g : K9ˣ) (hg : orderOf g = 8) : Torus32 →* Gamma9 := by
  let R := g9R g
  let i := torsionZMod 8 R ((g9R_order hg) ▸ pow_orderOf_eq_one R)
  apply SemidirectProduct.lift i planeBits
  intro b; apply MonoidHom.ext; intro a
  change R^(mCoeff b*a.toAdd).val = MulAut.conj (planeBits b) (R^a.toAdd.val)
  rw [map_pow,planeBits_conj g hg,← pow_mul,ZMod.val_mul]
  let n := (mCoeff b).val*a.toAdd.val
  change R^(n%8) = R^n
  exact (congrArg (fun m : ℕ => R^(n%m)) (g9R_order hg).symm).trans (pow_mod_orderOf R n)

private lemma nineSylowModel_apply (g : K9ˣ) (hg : orderOf g = 8) (x : Torus32) :
    nineSylowModel g hg x = g9R g ^x.left.toAdd.val * (g9S^x.right.1.toAdd.val * g9F^x.right.2.toAdd.val) := rfl

private lemma swap_not_diag9 : Matrix.ProjGenLinGroup.mk (swapGL K9) ∉ (diagProj K9).range := by
  rintro ⟨u,hu⟩
  obtain ⟨v,hv⟩ := equal_up_to_scalar K9 hu
  have h := hv 0 1
  simp [diagLift,swapGL] at h

private lemma nineSylowModel_inj (g : K9ˣ) (hg : orderOf g = 8) : Function.Injective (nineSylowModel g hg) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨a,s,t⟩ h
  rw [nineSylowModel_apply] at h
  change g9R g^a.toAdd.val * (g9S^s.toAdd.val * g9F^t.toAdd.val) = 1 at h
  let π := (SemidirectProduct.rightHom : Gamma9 →* Bit)
  have hr := congrArg π h
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,show π (g9R g) = 1 from rfl,
    show π g9S = 1 from rfl,show π g9F = .ofAdd 1 from rfl,one_pow,one_pow,one_mul,one_mul,π.map_one] at hr
  have bits : ∀ b : Bit, b = 1 ∨ b = .ofAdd 1 := by decide
  have ht : t = 1 := (bits t).resolve_right fun ht => by subst t; exact (by decide : ¬(Multiplicative.ofAdd (1:ZMod 2))^(1:ZMod 2).val = 1) hr
  subst t
  rw [toAdd_one,ZMod.val_zero,pow_zero,mul_one] at h
  have hs : s = 1 := (bits s).resolve_right fun hs => by
    subst s
    rw [show (Multiplicative.ofAdd (1:ZMod 2)).toAdd.val = 1 by decide,pow_one] at h
    have he : g9S = gammaDiag 3 2 ((g^a.toAdd.val)⁻¹) := by
      rw [map_inv,map_pow]; exact (mul_eq_one_iff_inv_eq.mp h).symm
    exact swap_not_diag9 ⟨_,(SemidirectProduct.inl_injective he).symm⟩
  subst s
  rw [toAdd_one,ZMod.val_zero,pow_zero,mul_one] at h
  have hd := orderOf_dvd_of_pow_eq_one h
  rw [g9R_order hg] at hd
  have hv := a.toAdd.val_lt
  have ha : a = 1 := Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp (by omega))
  subst a; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma six_alt_order_bound (g : alternatingGroup (Fin 6)) : orderOf g ≤ 5 := by
  let t := g.val.cycleType
  let pool : Multiset ℕ := {2,2,2,3,3,4,5,6}
  have hsum : t.sum ≤ 6 := g.val.sum_cycleType_le
  have ht : t ≤ pool := by
    apply Multiset.le_iff_count.mpr; intro n
    by_cases hm : n ∈ t
    · have hmin := Perm.two_le_of_mem_cycleType hm
      have hcnt := Multiset.count_pos.mpr hm
      obtain ⟨s,hs⟩ := exists_add_of_le (Multiset.le_count_iff_replicate_le.mp (le_refl (t.count n)))
      have h : t.count n * n ≤ 6 := by
        have hsum' := hsum
        rw [hs,Multiset.sum_add,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id] at hsum'
        omega
      have hn : n ≤ 6 := by nlinarith
      interval_cases n <;> norm_num [pool] <;> omega
    · simp [Multiset.count_eq_zero.mpr hm]
  have hcheck : ∀ s ∈ pool.powerset, s.sum ≤ 6 → (-1 : ℤˣ)^(s.sum+s.card) = 1 → s.lcm ≤ 5 := by decide
  have hsg : (-1 : ℤˣ)^(t.sum+t.card) = 1 := g.val.sign_of_cycleType.symm.trans g.prop
  rw [← orderOf_injective (alternatingGroup (Fin 6)).subtype Subtype.val_injective g,← Perm.lcm_cycleType]
  exact hcheck t (Multiset.mem_powerset.mpr ht) hsum hsg

private def mBase : PSL(2,K9) →* M10Group := (SemidirectProduct.inl.comp Matrix.ProjectiveSpecialLinearGroup.toPGL).codRestrict _
  (fun x => m10_contains_psl ⟨x,rfl⟩)
private lemma mBase_inj : Function.Injective mBase := fun _ _ he => Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  (SemidirectProduct.inl_injective (congrArg Subtype.val he))

private def mField : M10Group →* Bit := SemidirectProduct.rightHom.comp M10Group.subtype
private lemma mBase_range : mBase.range = mField.ker := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩; rfl
  · intro x hx
    change x.val.right = 1 at hx
    have hs := x.prop
    change detQuarticPGL2_9 x.val.left * (-1)^x.val.right.toAdd.val = 1 at hs
    rw [hx,toAdd_one,ZMod.val_zero,pow_zero,mul_one] at hs
    change x.val.left ∈ detQuarticPGL2_9.ker at hs
    rw [quartic_ker] at hs
    obtain ⟨a,ha⟩ := hs
    exact ⟨a,Subtype.ext (SemidirectProduct.ext ha hx.symm)⟩

private lemma m10_odd_right (x : M10Group) (h : (orderOf x).Coprime 2) : x ∈ mField.ker := by
  have hd := orderOf_map_dvd mField x
  have h2 : orderOf (mField x) ∣ 2 := (_root_.orderOf_dvd_natCard (mField x)).trans (Nat.card_zmod 2).dvd
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h hd h2)

private lemma m10_F_two : HasLocalConditionF M10Group 2 := by
  intro x hx hcop Q
  obtain ⟨b,hb⟩ := mBase_range.symm ▸ m10_odd_right x hcop
  have hbo : orderOf b = orderOf x := (orderOf_injective _ mBase_inj b).symm.trans (congrArg orderOf hb)
  let C := centralizer ({x} : Set M10Group)
  let j := C.subtype.comp (Q : Subgroup C).subtype
  let f := mField.comp j
  apply isCyclic_of_injective f ((injective_iff_map_eq_one f).mpr ?_)
  intro t ht; by_contra hn
  have hd := Q.isPGroup'.dvd_orderOf hn
  let u := t^(orderOf t/2)
  have hu : orderOf u = 2 := orderOf_pow_orderOf_div (orderOf_pos _).ne' hd
  have h0 : j u ∈ mField.ker := by
    change f (t^(orderOf t/2)) = 1; rw [map_pow,ht,one_pow]
  obtain ⟨v,hv⟩ := mBase_range.symm ▸ h0
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  have hvo : orderOf v = 2 := (orderOf_injective _ mBase_inj v).symm.trans ((congrArg orderOf hv).trans ((orderOf_injective j hj u).trans hu))
  have hcomm : Commute v b := by
    apply mBase_inj; rw [map_mul,map_mul,hv,hb]; exact mem_centralizer_singleton_iff.mp u.val.prop
  obtain ⟨e⟩ := alternatingSix_psl_nine
  have hle := six_alt_order_bound (e.symm (v*b))
  change orderOf (e.symm.toMonoidHom (v*b)) ≤ 5 at hle
  rw [orderOf_injective e.symm.toMonoidHom e.symm.injective,
    hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hvo,hbo]; exact hcop.symm),hvo,hbo] at hle
  have h1 := (orderOf_eq_one_iff (x := x)).not.mpr hx
  have hpos := orderOf_pos x; have hodd := Nat.coprime_two_right.mp hcop
  obtain ⟨m,hm⟩ := hodd; omega

private lemma m10_F_three : HasLocalConditionF M10Group 3 := by
  intro x hx hcop Q
  let C := centralizer ({x} : Set M10Group)
  let j := C.subtype.comp (Q : Subgroup C).subtype
  let f := mField.comp j
  have hback (t : Q) : j t ∈ mBase.range := by
    rw [mBase_range]; change f t = 1
    obtain ⟨n,hn⟩ := Q.isPGroup' t
    have hd : orderOf (f t) ∣ 3^n := orderOf_dvd_of_pow_eq_one (by rw [← map_pow,hn,map_one])
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 3 2).pow_left n)
      hd ((_root_.orderOf_dvd_natCard (f t)).trans (Nat.card_zmod 2).dvd))
  let e := MonoidHom.ofInjective mBase_inj
  let j' := e.symm.toMonoidHom.comp (j.codRestrict _ hback)
  have hj (t : Q) : mBase (j' t) = j t := congrArg Subtype.val (e.apply_symm_apply ⟨j t,hback t⟩)
  have hi : Function.Injective j' := fun a b he => Subtype.ext (Subtype.ext ((hj a).symm.trans ((congrArg mBase he).trans (hj b))))
  have comm (t : Q) : Commute (j t) x := mem_centralizer_singleton_iff.mp t.val.prop
  have witness : ∃ b : PSL(2,K9), b ≠ 1 ∧ (orderOf b).Coprime 3 ∧ ∀ t : Q, Commute (j' t) b := by
    obtain ⟨z,hz,hzo,hzcomm⟩ : ∃ z : M10Group, z ∈ mBase.range ∧ z ≠ 1 ∧ (orderOf z).Coprime 3 ∧ ∀ t : Q, Commute (j t) z := by
      by_cases hb : x ∈ mBase.range
      · exact ⟨x,hb,hx,hcop,comm⟩
      · have hd : 2 ∣ orderOf x := by
          by_contra h
          exact hb (mBase_range.symm ▸ m10_odd_right x (Nat.prime_two.coprime_iff_not_dvd.mpr h).symm)
        let z := x^(orderOf x/2)
        have ho : orderOf z = 2 := orderOf_pow_orderOf_div (orderOf_pos x).ne' hd
        have hmem : z ∈ mField.ker := m10_involutions_inner z (by simpa only [ho] using pow_orderOf_eq_one z)
        exact ⟨z,mBase_range.symm ▸ hmem,fun h => by rw [h,orderOf_one] at ho; omega,
          (by rw [ho]; decide),fun t => (comm t).pow_right _⟩
    obtain ⟨a,ha⟩ := hz
    have he : orderOf a = orderOf z := (orderOf_injective _ mBase_inj a).symm.trans (congrArg orderOf ha)
    exact ⟨a,fun h => hzo (ha.symm.trans (h ▸ map_one mBase)),he ▸ hzcomm.1,fun t => by
      apply mBase_inj; rw [map_mul,map_mul,hj,ha]; exact (hzcomm.2 t).eq⟩
  obtain ⟨b,hb,hbo,hcomm⟩ := witness
  let D := centralizer ({b} : Set (PSL(2,K9)))
  let u := j'.codRestrict D (fun t => mem_centralizer_singleton_iff.mpr (hcomm t).eq)
  obtain ⟨T,hT⟩ := (Q.isPGroup'.of_surjective u.rangeRestrict u.rangeRestrict_surjective).exists_le_sylow
  have hR := (psl2_propertyR_iff 3 2).mpr (Or.inr le_rfl)
  have hl : HasLocalPropertyR (PSL(2,K9)) 3 := by intro χ ht; obtain ⟨a,ha⟩ := hR χ ht; exact ⟨a,_,ha,0,zero_mem _,by simp⟩
  have : IsCyclic T := hasLocalConditionF_of_hasLocalPropertyR Nat.prime_three hl _ hb hbo T
  have : IsCyclic u.range := Subgroup.isCyclic_of_le hT
  exact isCyclic_of_injective u.rangeRestrict (fun _ _ he => hi (congrArg (fun z : u.range => z.val.val) he))

private lemma gamma9_card : Nat.card Gamma9 = 1440 := by rw [SemidirectProduct.card,pgl_order,nine_card]; change 9*(9^2-1)*Nat.card (ZMod 2) = 1440; simp
private lemma psl9_card : Nat.card (PSL(2,K9)) = 360 := by
  obtain ⟨e⟩ := alternatingSix_psl_nine
  rw [← Nat.card_congr e.toEquiv,nat_card_alternatingGroup,Nat.card_fin]; decide

private lemma nine_unit_fourth {g : K9ˣ} (hg : orderOf g = 8) : g^4 = -1 := by
  have h : (g^4)^2 = 1 := by rw [← pow_mul,show 4*2 = orderOf g from hg.symm,pow_orderOf_eq_one]
  have h1 : g^4 ≠ 1 := fun h => (by decide : ¬8 ∣ 4) (hg ▸ orderOf_dvd_of_pow_eq_one h)
  exact Units.ext ((sq_eq_one_iff.mp (show ((g^4 : K9ˣ):K9)^2 = 1 from (Units.val_pow_eq_pow_val ..).symm.trans (congrArg Units.val h))).resolve_left (fun hh => h1 (Units.ext hh)))

private lemma sign_R9 {g : K9ˣ} (hg : orderOf g = 8) : m10SignHom (g9R g) = -1 := by
  change (diagLift K9 g).det^4 * (-1)^(0:ZMod 2).val = -1
  rw [show (diagLift K9 g).det = g from Units.ext (by simp [diagLift,det_fin_two]),ZMod.val_zero,pow_zero,mul_one,nine_unit_fourth hg]

private lemma sign_S9 : m10SignHom g9S = 1 := by
  change (swapGL K9).det^4 * (-1)^(0:ZMod 2).val = 1
  rw [show (swapGL K9).det = -1 from Units.ext (by simp [swapGL,det_fin_two]),ZMod.val_zero,pow_zero,mul_one]; exact (by decide : Even 4).neg_one_pow
private lemma sign_F9 : m10SignHom g9F = -1 := by
  change detQuarticPGL2_9 1*(-1)^(1:ZMod 2).val = -1
  rw [map_one,show (1:ZMod 2).val = 1 by decide,pow_one,one_mul]

private def m10SylHom (g : K9ˣ) (hg : orderOf g = 8) : mixed16 →* M10Group :=
  ((nineSylowModel g hg).comp mixed16.subtype).codRestrict _ (by
    intro x; change m10SignHom (nineSylowModel g hg x.val) = 1
    rw [nineSylowModel_apply,map_mul,map_mul,map_pow,map_pow,map_pow,sign_R9 hg,sign_S9,sign_F9,one_pow,one_mul,← pow_add]
    have h := (by decide : ∀ a : Multiplicative (ZMod 8), ∀ b : Bit, mParity a = b →
      (a.toAdd.val + b.toAdd.val)%2 = 0) x.val.left x.val.right.2 x.prop
    rw [← pow_mod_orderOf,orderOf_eq_prime (by simp : (-1:K9ˣ)^2 = 1) nine_neg_ne,h,pow_zero])

private theorem m10_property_R : HasPropertyR M10Group := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K9ˣ)
  rw [nine_unit_card] at hg
  let j := m10SylHom g hg
  have hj : Function.Injective j := fun _ _ he => Subtype.ext (nineSylowModel_inj g hg (congrArg Subtype.val he))
  let e := MonoidHom.ofInjective hj
  have hc : Nat.card j.range = 16 := (Nat.card_congr e.symm.toEquiv).trans card_mixed16
  let S : Sylow 2 M10Group := (IsPGroup.of_card (n := 4) hc).toSylow (by rw [Subgroup.index_eq_card_div,hc,m10_card]; decide)
  apply lem_2_1_basics_proved.2.2.mpr; intro q hq hdiv
  rw [m10_card] at hdiv
  rcases small_prime_divisor hq hdiv with rfl | rfl | rfl
  · apply (local_iff_fusion S m10_F_two).mpr
    exact fusion_of_sylow_R S (hasPropertyR_of_mulEquiv (e.symm.trans mixedEquiv.symm) (hasPropertyR_semidihedral 4 (by decide)))
  · let Q : Sylow 3 (PSL(2,K9)) := default
    have hcBase : Nat.card mBase.range = 360 := (Nat.card_congr (MonoidHom.ofInjective mBase_inj).symm.toEquiv).trans psl9_card
    have hidx : mBase.range.index = 2 := by rw [Subgroup.index_eq_card_div,hcBase,m10_card]
    let P := (Q.isPGroup'.map mBase).toSylow (by
      rw [(Q : Subgroup _).index_map_of_injective (f := mBase) mBase_inj,hidx]
      exact Nat.prime_three.not_dvd_mul Q.not_dvd_index (by decide))
    exact local_via_subgroup mBase mBase_inj Q P rfl ((psl2_propertyR_iff 3 2).mpr (Or.inr le_rfl)) m10_F_three
  · let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let P : Sylow 5 M10Group := default
    have hcP : Nat.card P = 5 := by rw [P.card_eq_multiplicity,m10_card,factorValue (k := 1) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide),pow_one]
    intro χ hχ
    obtain ⟨a,ha,b,hb,he⟩ := hasLocalFullCyclicInd_of_isCyclic_sylow hq P (isCyclic_of_prime_card hcP) χ hχ
    exact ⟨0,a,ha,b,hb,by simpa using he⟩

private lemma nine_field_top (G : Subgroup Gamma9) (hd : 2 ∣ Nat.card (fieldPart G)) : fieldPart G = ⊤ := by
  apply Subgroup.eq_top_of_card_eq
  change Nat.card (fieldPart G) = Nat.card (ZMod 2)
  rw [Nat.card_zmod]
  have h := (fieldPart G).card_subgroup_dvd_card
  change Nat.card (fieldPart G) ∣ Nat.card (ZMod 2) at h; rw [Nat.card_zmod] at h
  exact Nat.dvd_antisymm h hd

private lemma nine_card_div (G : Subgroup Gamma9) (hle : pslSub 3 2 ≤ G) (hfield : fieldPart G = ⊤) :
    720 ∣ Nat.card G := by
  let π := (SemidirectProduct.rightHom : Gamma9 →* Bit).comp G.subtype
  let i := (SemidirectProduct.inl.comp Matrix.ProjectiveSpecialLinearGroup.toPGL : PSL(2,K9) →* Gamma9).codRestrict G
    (fun x => hle ⟨x,rfl⟩)
  have hi : Function.Injective i := fun _ _ he => Matrix.ProjectiveSpecialLinearGroup.toPGL_injective (SemidirectProduct.inl_injective (congrArg Subtype.val he))
  have hr : π.range = fieldPart G := (SemidirectProduct.rightHom : Gamma9 →* Bit).range_comp G.subtype |>.trans (by simp [fieldPart])
  have hK : i.range ≤ π.ker := by rintro _ ⟨x,rfl⟩; rfl
  have h360 : Nat.card i.range = 360 := (Nat.card_congr (MonoidHom.ofInjective hi).symm.toEquiv).trans psl9_card
  have h2 : π.ker.index = 2 := by rw [index_ker,hr,hfield,card_top]; exact Nat.card_zmod 2
  rw [← π.ker.card_mul_index,h2]
  exact mul_dvd_mul (h360 ▸ Subgroup.card_dvd_of_le hK) (dvd_refl 2)

private lemma nine_proper_card (G : Subgroup Gamma9) (hle : pslSub 3 2 ≤ G) (hfield : fieldPart G = ⊤)
    (hn : G ≠ ⊤) : Nat.card G = 720 := by
  have hd := nine_card_div G hle hfield
  have hne : Nat.card G ≠ 1440 := fun h => hn (G.eq_top_of_card_eq (h.trans gamma9_card.symm))
  have hsize := G.card_subgroup_dvd_card
  rw [gamma9_card] at hsize
  have hpos := Nat.card_pos (α := G)
  have := Nat.le_of_dvd (by decide : 0<1440) hsize; omega

private lemma nine_pure_absent (G : Subgroup Gamma9) (hle : pslSub 3 2 ≤ G) (hfield : fieldPart G = ⊤)
    (hn : g9F ∉ G) : G = M10Group := by
  have bits : ∀ s : Bit, s = 1 ∨ s = .ofAdd 1 := by decide
  have noouter (x : Gamma9) (hx : x ∈ G) (hs : x.right = .ofAdd 1) : detQuarticPGL2_9 x.left = -1 := by
    rcases quartic_values x.left with h|h
    · exfalso; apply hn
      change x.left ∈ detQuarticPGL2_9.ker at h; rw [quartic_ker] at h
      obtain ⟨a,ha⟩ := h
      have hh : SemidirectProduct.inl x.left ∈ G := hle ⟨a,congrArg SemidirectProduct.inl ha⟩
      apply (G.mul_mem_cancel_left hh).mp
      rw [show g9F = SemidirectProduct.inr x.right by rw [hs],SemidirectProduct.inl_left_mul_inr_right]; exact hx
    · exact h
  have hs : (.ofAdd (1:ZMod 2) : Bit) ∈ fieldPart G := hfield ▸ mem_top _
  obtain ⟨z,hz,hzr⟩ := hs
  change z.right = _ at hzr
  have hzχ := noouter z hz hzr
  have hG : G ≤ M10Group := by
    intro x hx; change detQuarticPGL2_9 x.left * (-1)^x.right.toAdd.val = 1
    rcases bits x.right with hr|hr
    · rw [hr,toAdd_one,ZMod.val_zero,pow_zero,mul_one]
      have hh := noouter (x*z) (G.mul_mem hx hz) (by simp [hr,hzr])
      simp only [SemidirectProduct.mul_left,hr,map_one,MulAut.one_apply,map_mul,hzχ] at hh
      exact mul_right_cancel (hh.trans (one_mul _).symm)
    · rw [noouter x hx hr,hr,show (Multiplicative.ofAdd (1:ZMod 2)).toAdd.val = 1 by decide,pow_one]; simp
  apply Subgroup.eq_of_le_of_card_ge hG
  rw [m10_card]; exact Nat.le_of_dvd Nat.card_pos (nine_card_div G hle hfield)

private lemma nine_pure_forbidden (G : Subgroup Gamma9) (hle : pslSub 3 2 ≤ G) (hfield : fieldPart G = ⊤)
    (hσ : g9F ∈ G) : ¬ HasPropertyR G := by
  let π := (SemidirectProduct.rightHom : Gamma9 →* Bit).comp G.subtype
  have hr : π.range = fieldPart G := (SemidirectProduct.rightHom : Gamma9 →* Bit).range_comp G.subtype |>.trans (by simp [fieldPart])
  have hp : Function.Surjective π := MonoidHom.range_eq_top.mp (hr.trans hfield)
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K9ˣ)
  rw [nine_unit_card] at hg
  let j := nineSylowModel g hg
  by_cases ht : G = ⊤
  · let i := j.codRestrict G (fun x => ht ▸ mem_top _)
    have hi : Function.Injective i := fun _ _ he => nineSylowModel_inj g hg (congrArg Subtype.val he)
    let e := MonoidHom.ofInjective hi
    have hc : Nat.card i.range = 32 := (Nat.card_congr e.symm.toEquiv).trans card_torus32
    have hG : Nat.card G = 1440 := (G.card_eq_iff_eq_top.mpr ht).trans gamma9_card
    let P : Sylow 2 G := (IsPGroup.of_card (n := 5) hc).toSylow (by rw [Subgroup.index_eq_card_div,hc,hG]; decide)
    exact bit_cube_excludes P π hp (cube32.comp e.symm.toMonoidHom) (cube32_surjective.comp e.symm.surjective)
  · have hs : g9S ∈ G := swap_square_mem G hle ⟨g^2,(nine_unit_fourth hg).symm.trans (by rw [← pow_two,← pow_mul])⟩
    have hm (x : pure16) : j x.val ∈ G := by
      rw [show j x.val = _ from nineSylowModel_apply g hg x.val]
      apply G.mul_mem _ (G.mul_mem (G.pow_mem hs _) (G.pow_mem hσ _))
      have evenI := (by decide : ∀ i : Multiplicative (ZMod 8), mParity i = 1 → i.toAdd.val % 2 = 0) x.val.left x.prop
      change gammaDiag 3 2 g ^ _ ∈ G
      rw [← map_pow]; apply diagonal_square_mem G hle
      exact ⟨g^(x.val.left.toAdd.val/2),by rw [← pow_add]; congr 1; omega⟩
    let i := (j.comp pure16.subtype).codRestrict G hm
    have hi : Function.Injective i := fun _ _ he => Subtype.ext (nineSylowModel_inj g hg (congrArg Subtype.val he))
    let e := MonoidHom.ofInjective hi
    have hc : Nat.card i.range = 16 := (Nat.card_congr e.symm.toEquiv).trans card_pure16
    let P : Sylow 2 G := (IsPGroup.of_card (n := 4) hc).toSylow (by
      rw [Subgroup.index_eq_card_div,hc,nine_proper_card G hle hfield ht]; decide)
    exact bit_cube_excludes P π hp (cube16.comp e.symm.toMonoidHom) (cube16_surjective.comp e.symm.surjective)

end MathieuTen

/-- Proposition 4.4. The five isomorphism cases give both necessity and sufficiency
for the property R of an overgroup of the projective special linear group. -/
theorem prop_4_4_psl2_proved (p f : ℕ) [Fact p.Prime] [NeZero f] (_hq : 4 ≤ p ^ f)
    (G : Subgroup (PGammaL2 p f (NeZero.ne f)))
    (hContainsPSL : ∀ x : PSL(2, GaloisField p f),
      SemidirectProduct.inl (Matrix.ProjectiveSpecialLinearGroup.toPGL x) ∈ G) :
    HasPropertyR G ↔
      ((Nonempty (G ≃* PSL(2, GaloisField p f)) ∧ (p = 2 ∨ (p ≠ 2 ∧ f ≤ 2))) ∨
       (p ≠ 2 ∧ Nonempty (G ≃* PGL(2, GaloisField p f))) ∨
       (p = 2 ∧ f = 2 ∧ Nonempty (G ≃* Perm (Fin 5))) ∨
       (p = 2 ∧ f.Prime ∧ 5 ≤ f ∧ ∃ _ : Fact f.Prime, Nonempty (G ≃* PSL2FieldExt f)) ∨
       (p = 3 ∧ f = 2 ∧ Nonempty (G ≃* M10Group))) := by
  have hle : pslSub p f ≤ G := by rintro _ ⟨x,rfl⟩; exact hContainsPSL x
  constructor
  · intro hR
    by_cases h1 : Nat.card (fieldPart G) = 1
    · have hd := (fieldPart G).eq_bot_iff_card.mpr h1
      have pure : G ≤ pglSub p f := by
        intro x hx
        have h : x.right ∈ fieldPart G := ⟨x,hx,rfl⟩
        rw [hd] at h
        exact ⟨x.left,SemidirectProduct.ext rfl (Subgroup.mem_bot.mp h).symm⟩
      rcases overgroup_pure_field G hle pure with h|h
      · let e := (MulEquiv.subgroupCongr h).trans (pslSubEquiv p f).symm
        have hp := (psl2_propertyR_iff p f).mp (hasPropertyR_of_mulEquiv e.symm hR)
        refine Or.inl ⟨⟨e⟩,?_⟩
        by_cases h2 : p = 2; exact Or.inl h2; exact Or.inr ⟨h2,hp.resolve_left h2⟩
      · let e := (MulEquiv.subgroupCongr h).trans (pglSubEquiv p f).symm
        by_cases h2 : p = 2
        · subst p; exact Or.inl ⟨⟨e.trans (MulEquiv.ofBijective Matrix.ProjectiveSpecialLinearGroup.toPGL (even_base_iff f)).symm⟩,Or.inl rfl⟩
        · exact Or.inr (Or.inl ⟨h2,⟨e⟩⟩)
    · obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd h1
      by_cases h2 : r = 2
      · subst r
        rcases even_field_candidates G hContainsPSL hd hR with h|⟨hp,hf⟩
        · exact Or.inr (Or.inr (Or.inl h))
        · subst p; subst f
          have ht := nine_field_top G hd
          have hn : g9F ∉ G := fun h => nine_pure_forbidden G hle ht h hR
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,⟨MulEquiv.subgroupCongr (nine_pure_absent G hle ht hn)⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (psl2_odd_field_necessary G hContainsPSL hR hr h2 hd))))
  · rintro (⟨⟨e⟩,hp⟩ | ⟨_,⟨e⟩⟩ | ⟨_,_,⟨e⟩⟩ | ⟨_,_,hr,hf,⟨e⟩⟩ | ⟨_,_,⟨e⟩⟩)
    · exact hasPropertyR_of_mulEquiv e ((psl2_propertyR_iff p f).mpr (hp.imp_right And.right))
    · exact hasPropertyR_of_mulEquiv e (pgl2_propertyR p f)
    · exact hasPropertyR_of_mulEquiv e ((rem_1_4_sn_an_thresholds_proved 5).1.mpr le_rfl)
    · exact hasPropertyR_of_mulEquiv e (psl2_prime_field_extension_R f hr)
    · exact hasPropertyR_of_mulEquiv e m10_property_R

end Rukolaine.Proofs
