/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module
public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.NonsolvableDefs
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.IntervalCases

/-!
# Mixed-prime nilpotent subgroups and their normalizers

Two elementary arguments are used throughout. For an action of a plane of order
`q^2` on an abelian group of order coprime to `q`, the fixed subgroups of its
`q+1` lines generate the group. For a noncyclic finite `p`-group, a minimal
noncyclic subgroup contains an elementary abelian plane or a quaternion group
of order eight. Both arguments below work directly with finite groups.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace Rukolaine.Proofs
open Subgroup

/-- Commuting nilpotent subgroups generate a nilpotent image of their direct product. -/
private theorem mixed_commuting_cyclic {G : Type*} [Group G] [Finite G]
    (hF : HasConditionF G) {A B : Subgroup G} [Group.IsNilpotent A] [Group.IsNilpotent B]
    (hc : ∀ a : A, ∀ b : B, Commute (a:G) (b:G)) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (ha : p ∣ Nat.card A) (hb : q ∣ Nat.card B) :
    IsCyclic A := by
  let φ := A.subtype.noncommCoprod B.subtype hc
  have hA : A ≤ φ.range := fun a ha => ⟨(⟨a,ha⟩,1), by change a*1 = a; simp⟩
  have hB : B ≤ φ.range := fun b hb => ⟨(1,⟨b,hb⟩), by change 1*b = b; simp⟩
  have hn := Group.nilpotent_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have := hF φ.range hn ⟨p,q,hp,hq,hpq,ha.trans (card_dvd_of_le hA), hb.trans (card_dvd_of_le hB)⟩
  exact Subgroup.isCyclic_of_le hA

theorem centralizer_noncyclic_pgroup {G : Type*} [Group G] [Finite G]
    (hF : HasConditionF G) {p : ℕ} (hp : p.Prime) {A : Subgroup G}
    (hA : IsPGroup p A) (hnc : ¬ IsCyclic A) : IsPGroup p (centralizer (A : Set G)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have := hA.isNilpotent
  have hdiv := hA.card_eq_or_dvd.resolve_left fun he =>
    hnc (@isCyclic_of_subsingleton _ _ (Nat.card_eq_one_iff_unique.mp he).1)
  rw [isPGroup_iff_primeFactors_card_subset hp.ne_zero]
  intro q hq
  obtain ⟨hqP,hqdvd,_⟩ := Nat.mem_primeFactors.mp hq
  by_contra hnot
  have hpq : p ≠ q := by rintro rfl; exact hnot (Nat.mem_primeFactors.mpr ⟨hp,dvd_refl _,hp.ne_zero⟩)
  let : Fact q.Prime := ⟨hqP⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' q hqdvd
  let B := zpowers (x:G)
  have hcard : Nat.card B = q := by simpa [B, Nat.card_zpowers] using hx
  have hc : B ≤ centralizer (A : Set G) := zpowers_le.mpr x.prop
  exact hnc (mixed_commuting_cyclic hF (fun a b => Subgroup.mem_centralizer_iff.mp
    (hc b.prop) a a.prop) hp hqP hpq hdiv (hcard ▸ dvd_refl _))

theorem lem_5_1_rad_basics_3_proved {G : Type*} [Group G] [Finite G] (hF : HasConditionF G)
    (r : ℕ) (hr : r.Prime) (V : Subgroup G)
    (_hV : IsMinimalNormal V) (hVp : IsPGroup r V) (_hVab : IsMulCommutative V)
    (hVnc : ¬ IsCyclic V) :
    IsPGroup r (Subgroup.centralizer (V : Set G)) :=
  centralizer_noncyclic_pgroup hF hr hVp hVnc


private theorem cyclic_from_local {G T : Type*} [Group G] [Finite G] [Group T]
    {p : ℕ} (hl : HasLocalConditionF G p) (hT : IsPGroup p T) (f : T →* G)
    (hf : Function.Injective f) (g : G) (hg : g ≠ 1) (hord : Nat.Coprime (orderOf g) p)
    (hcomm : ∀ t, f t * g = g * f t) : IsCyclic T := by
  let φ := f.codRestrict (centralizer ({g} : Set G)) (fun t => mem_centralizer_singleton_iff.mpr (hcomm t))
  have him := hT.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  obtain ⟨Q,hQ⟩ := him.exists_le_sylow
  have := hl g hg hord Q
  have : IsCyclic φ.range := Subgroup.isCyclic_of_le hQ
  exact isCyclic_of_injective φ.rangeRestrict (fun _ _ h => hf (congrArg (fun z : φ.range => (z.val.val : G)) h))

theorem hasConditionF_iff_local {G : Type*} [Group G] [Finite G] :
    HasConditionF G ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → HasLocalConditionF G p := by
  constructor
  · intro hF p hp _ g hg hcop Q
    let : Fact p.Prime := ⟨hp⟩
    let f := (centralizer ({g} : Set G)).subtype.comp (Q : Subgroup _).subtype
    have hinj : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
    by_contra hn
    have hn' : ¬ IsCyclic f.range := fun h => hn (isCyclic_of_injective f.rangeRestrict
      (fun _ _ he => hinj (congrArg (fun z : f.range => z.val) he)))
    have hc := centralizer_noncyclic_pgroup hF hp
      (Q.isPGroup'.of_surjective f.rangeRestrict f.rangeRestrict_surjective) hn'
    have hgC : g ∈ centralizer (f.range : Set G) := by
      intro y hy
      obtain ⟨t,rfl⟩ := hy
      exact mem_centralizer_singleton_iff.mp t.val.prop
    obtain ⟨n,hn⟩ := hc.exists_orderOf_eq_pow ⟨g,hgC⟩
    have hgpow : orderOf g = p^n := by exact (orderOf_injective (centralizer (f.range : Set G)).subtype Subtype.val_injective (⟨g,hgC⟩ : centralizer (f.range : Set G))).trans hn
    exact hg (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (hcop.pow_right n) (dvd_refl _) hgpow.dvd))
  · intro h H hnil ⟨p,q,hp,hq,hpq,hpH,hqH⟩
    have := hnil
    have hcyc (r : ℕ) (hr : r.Prime) (P : Sylow r H) {s : ℕ} (hs : s.Prime)
        (hrs : s ≠ r) (hsH : s ∣ Nat.card H) : IsCyclic P := by
      let : Fact s.Prime := ⟨hs⟩
      obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' s (Group.IsNilpotent.prime_dvd_card_center hsH)
      by_cases hrG : r ∣ Nat.card G
      · have hgo : orderOf (g.val.val : G) = s := by
          exact (orderOf_injective H.subtype Subtype.val_injective g.val).trans ((orderOf_injective (center H).subtype Subtype.val_injective g).trans hg)
        apply cyclic_from_local (h r hr hrG) P.isPGroup'
          (H.subtype.comp (P : Subgroup H).subtype) (Subtype.val_injective.comp Subtype.val_injective)
          g.val.val (fun he => hs.ne_one (by simpa [he] using hgo.symm))
          (hgo ▸ hs.coprime_iff_not_dvd.mpr (fun hd => hrs ((Nat.prime_dvd_prime_iff_eq hs hr).mp hd)))
        intro t
        exact congrArg Subtype.val (Subgroup.mem_center_iff.mp g.prop t.val)
      · have hP := P.isPGroup'.card_eq_or_dvd (p := r) (hp := ⟨hr⟩)
        have hn : Nat.card P = 1 := hP.resolve_right fun hd => hrG
          ((hd.trans (Subgroup.card_subgroup_dvd_card (P : Subgroup H))).trans (Subgroup.card_subgroup_dvd_card H))
        exact @isCyclic_of_subsingleton _ _ (Nat.card_eq_one_iff_unique.mp hn).1
    have : IsZGroup H := ⟨fun r hr P => by
      by_cases hpr : p = r
      · exact hcyc r hr P hq (by omega) hqH
      · exact hcyc r hr P hp hpr hpH⟩
    infer_instance


theorem fixed_card_of_coprime_quotient {Y : Type*} [Group Y] [Finite Y]
    (hF : HasConditionF Y) {p : ℕ} (hp : p.Prime) (V : Subgroup Y) [V.Normal]
    (hVp : IsPGroup p V) (hVab : IsMulCommutative V) (hVexp : ∀ v : V, v^p = 1)
    (y : Y) (hn : ¬ ∀ v : V, y*v.val*y⁻¹ = v.val)
    (hcop : Nat.Coprime (orderOf (QuotientGroup.mk y : Y ⧸ V)) p) :
    Nat.card {v : V // y*v.val*y⁻¹ = v.val} ≤ p := by
  let A : Subgroup Y := V ⊓ centralizer ({y} : Set Y)
  have e : {v : V // y*v.val*y⁻¹ = v.val} ≃ A :=
    { toFun := fun v => ⟨v.val.val, v.val.prop, mem_centralizer_singleton_iff.mpr
        ((mul_inv_eq_iff_eq_mul.mp v.prop).symm)⟩
      invFun := fun a => ⟨⟨a.val,a.prop.1⟩, mul_inv_eq_iff_eq_mul.mpr
        (mem_centralizer_singleton_iff.mp a.prop.2).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  have hAV : A ≤ V := inf_le_left
  have hAp := hVp.of_injective (inclusion hAV) (inclusion_injective _)
  have : IsCyclic A := by
    by_contra hnc
    have hc := centralizer_noncyclic_pgroup hF hp hAp hnc
    have hy : y ∈ centralizer (A : Set Y) := fun a ha => mem_centralizer_singleton_iff.mp ha.2
    obtain ⟨n,he⟩ := hc ⟨y,hy⟩
    have hpow : y^(p^n) = 1 := congrArg Subtype.val he
    have hm : (QuotientGroup.mk y : Y ⧸ V)^(p^n) = 1 :=
      (map_pow (QuotientGroup.mk' V) y _).symm.trans ((congrArg (QuotientGroup.mk' V) hpow).trans (map_one _))
    have hmem := (QuotientGroup.eq_one_iff y).mp (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (hcop.pow_right n) (dvd_refl _) (orderOf_dvd_iff_pow_eq_one.mpr hm)))
    apply hn
    intro v
    apply mul_inv_eq_iff_eq_mul.mpr
    exact congrArg Subtype.val (hVab.is_comm.comm (⟨y,hmem⟩ : V) v)
  rw [← IsCyclic.exponent_eq_card]
  exact Nat.le_of_dvd hp.pos (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
    (fun x : A => Subtype.ext (congrArg (fun v : V => (v:Y)) (hVexp ⟨x,hAV x.prop⟩))))


section Plane
open Finset
variable {q : ℕ} [Fact q.Prime] {U : Type*} [CommGroup U] [Finite U]
private abbrev K (q : ℕ) := ZMod q
private abbrev PlaneAut (q : ℕ) (U : Type*) [Group U] :=
  Multiplicative (Fin 2 → ZMod q) →* MulAut U

private def vec (a b : K q) : Multiplicative (Fin 2 → K q) := Multiplicative.ofAdd ![a,b]

private theorem vec_add (a b c d : K q) :
    vec (a+c) (b+d) = vec a b * vec c d := by
  apply Multiplicative.toAdd.injective
  ext i
  fin_cases i <;> rfl

private def lineVec (t : Option (K q)) (s : K q) : Multiplicative (Fin 2 → K q) :=
  match t with
  | none => vec 0 s
  | some a => vec s (a*s)

private lemma lineVec_add (t : Option (K q)) (s z : K q) :
    lineVec t (s+z) = lineVec t s * lineVec t z := by
  cases t <;> simp [lineVec, mul_add, ← vec_add]

private lemma lineVec_ne_one (t : Option (K q)) : lineVec t 1 ≠ 1 := by
  cases t with
  | none => intro h; exact one_ne_zero (congrFun (congrArg Multiplicative.toAdd h) 1)
  | some a => intro h; exact one_ne_zero (congrFun (congrArg Multiplicative.toAdd h) 0)

private def fixLine (ρ : PlaneAut q U) (t : Option (K q)) : Subgroup U :=
  (ρ (lineVec t 1)).toMonoidHom.eqLocus (MonoidHom.id U)

omit [Finite U] in
private theorem norm_on_line (ρ : PlaneAut q U) (t : Option (K q)) (v : U) :
    (∏ s : K q, ρ (lineVec t s) v) ∈ fixLine ρ t := by
  classical
  change ρ _ (∏ _, _) = _
  rw [map_prod]
  simp_rw [← MulAut.mul_apply, ← map_mul, ← lineVec_add]
  exact Equiv.prod_comp (Equiv.addLeft (1 : K q)) (fun s : K q => ρ (lineVec t s) v)

omit [Finite U] in
private theorem norm_all_vertical (ρ : PlaneAut q U) (v : U) :
    (∏ s : K q, ∏ t : K q, ρ (vec s t) v) ∈ fixLine ρ none := by
  classical
  change ρ (vec 0 1) _ = _
  rw [map_prod]
  apply prod_congr rfl
  intro s _
  rw [map_prod]
  simp_rw [← MulAut.mul_apply, ← map_mul, ← vec_add, zero_add]
  exact Equiv.prod_comp (Equiv.addLeft (1 : K q)) (fun t : K q => ρ (vec s t) v)

omit [Finite U] in
/-- The finite slopes count each pair with nonzero first coordinate once. The
origin contributes once per slope. The vertical and full products cancel the other terms. -/
private theorem plane_norm_identity (f : K q → K q → U) :
    (∏ t : K q, f 0 t) / (∏ s : K q, ∏ t : K q, f s t) *
      (∏ t : K q, ∏ s : K q, f s (t*s)) = (f 0 0)^q := by
  classical
  rw [Finset.prod_comm (f := fun t s : K q => f s (t*s))]
  rw [← Finset.mul_prod_erase _ (fun s : K q => ∏ t, f s t) (mem_univ (0 : K q)),
    ← Finset.mul_prod_erase _ (fun s : K q => ∏ t, f s (t*s)) (mem_univ 0)]
  have he (s : K q) (hs : s ∈ univ.erase 0) : (∏ t, f s (t*s)) = ∏ t, f s t :=
    Equiv.prod_comp (Equiv.mulRight₀ s (mem_erase.mp hs).1) (f s)
  rw [prod_congr rfl he]
  simp only [mul_zero, prod_const, card_univ, ZMod.card]
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

omit [Finite U] in
private theorem fixed_line_product_surj {p : ℕ} (hU : IsPGroup p U) (hc : p.Coprime q)
    (ρ : PlaneAut q U) :
    Function.Surjective (fun a : (t : Option (K q)) → fixLine ρ t => ∏ t, (a t : U)) := by
  classical
  intro v
  obtain ⟨w,hw⟩ := (hU.powEquiv hc).surjective v
  change w^q = v at hw
  let f := fun s t : K q => ρ (vec s t) w
  let factors : (t : Option (K q)) → fixLine ρ t
    | none => ⟨(∏ t, f 0 t) / (∏ s, ∏ t, f s t),
        (fixLine ρ none).div_mem (norm_on_line ρ none w) (norm_all_vertical ρ w)⟩
    | some t => ⟨∏ s, f s (t*s), norm_on_line ρ (some t) w⟩
  refine ⟨factors, ?_⟩
  change (∏ t, (factors t : U)) = v
  rw [Fintype.prod_option]
  change _ / _ * _ = _
  rw [plane_norm_identity f]
  have h0 : vec (0 : K q) 0 = 1 := by
    apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
  simpa [f,h0] using hw

private theorem planePow (e : Multiplicative (Fin 2 → K q)) : e^q = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  ext i
  simp

private def fixLineAut (ρ : PlaneAut q U) (t : Option (K q)) :
    Multiplicative (Fin 2 → K q) →* MulAut (fixLine ρ t) := by
  have stable (e : Multiplicative (Fin 2 → K q)) (x : fixLine ρ t) :
      ρ e x.val ∈ fixLine ρ t := by
    change ρ _ (ρ e x.val) = ρ e x.val
    have hx : ρ (lineVec t 1) x.val = x.val := x.prop
    rw [← MulAut.mul_apply, ← map_mul, mul_comm, map_mul, MulAut.mul_apply, hx]
  exact {
    toFun := fun e => {
      toFun := fun x => ⟨ρ e x.val,stable e x⟩
      invFun := fun x => ⟨ρ e⁻¹ x.val,stable e⁻¹ x⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (map_mul (ρ e) x.val y.val) }
    map_one' := by ext x; simp
    map_mul' := by intro a b; ext x; simp }

private theorem plane_fixed_bounds {p : ℕ} (hp : p.Prime) (hc : p.Coprime q)
    (hU : IsPGroup p U) (ρ : PlaneAut q U)
    (hcards : ∀ t, Nat.card (fixLine ρ t) ∣ p) :
    Nat.card U ≤ p^(q+1) ∧ (¬ q ∣ p-1 → ∀ e, ρ e = 1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hsur := fixed_line_product_surj hU hc ρ
  constructor
  · apply (Nat.card_le_card_of_surjective _ hsur).trans
    rw [Nat.card_pi]
    calc
      _ ≤ ∏ _ : Option (K q), p := Finset.prod_le_prod (fun t _ => Nat.le_of_dvd hp.pos (hcards t))
      _ = _ := by simp [K]
  · intro hnd e
    have he (t : Option (K q)) : fixLineAut ρ t e = 1 := by
      have := isCyclic_of_card_dvd_prime (hcards t)
      apply orderOf_eq_one_iff.mp
      have ha : orderOf (fixLineAut ρ t e) ∣ q := orderOf_dvd_iff_pow_eq_one.mpr
        (by rw [← map_pow, planePow, map_one])
      rcases (Nat.dvd_prime (Fact.out : q.Prime)).mp ha with he | he
      · exact he
      have hdiv := orderOf_dvd_natCard (fixLineAut ρ t e)
      rw [he, IsCyclic.card_mulAut] at hdiv
      rcases (Nat.dvd_prime hp).mp (hcards t) with ht | ht
      · rw [ht,Nat.totient_one] at hdiv
        exact False.elim ((Fact.out : q.Prime).not_dvd_one hdiv)
      · exact False.elim (hnd (by simpa [ht,Nat.totient_prime hp] using hdiv))
    ext v
    obtain ⟨xs,rfl⟩ := hsur v
    change ρ e (∏ t, (xs t : U)) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro t _
    exact congrArg Subtype.val (DFunLike.congr_fun (he t) (xs t))

end Plane


theorem lem_3_2_prime_field_proved {Y : Type*} [Group Y] [Finite Y]
    (hF : HasConditionF Y) (p : ℕ) (hp : p.Prime)
    (V : Subgroup Y) [V.Normal] (hVp : IsPGroup p V) (hVab : IsMulCommutative V)
    (hVexp : ∀ v : V, v ^ p = 1) (d : ℕ) (hVcard : Nat.card V = p ^ d) :
    (∀ y : Y, ¬ (∀ v : V, y * v.1 * y⁻¹ = v.1) → Nat.Coprime (orderOf (QuotientGroup.mk y : Y ⧸ V)) p →
      Nat.card {v : V // y * v.1 * y⁻¹ = v.1} ≤ p) ∧
    (∀ (q : ℕ) (_ : q.Prime), q ≠ p →
      ∀ E : Subgroup (Y ⧸ V), Nonempty (E ≃* Multiplicative (Fin 2 → ZMod q)) →
        (∀ y : Y, (QuotientGroup.mk y : Y ⧸ V) ∈ E →
          (∀ v : V, y * v.1 * y⁻¹ = v.1) → y ∈ V) →
        q ∣ (p - 1) ∧ d ≤ q + 1) := by
  classical
  have hfix := fixed_card_of_coprime_quotient hF hp V hVp hVab hVexp
  refine ⟨hfix, ?_⟩
  intro q hq hqp E ⟨e⟩ hfaith
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : CommGroup V := { (inferInstance : Group V) with mul_comm := hVab.is_comm.comm }
  let c : Y →* MulAut V := MulAut.conjNormal
  have hk : V ≤ c.ker := by
    intro y hy
    apply MulEquiv.ext
    intro v
    apply Subtype.ext
    change y * (v:Y) * y⁻¹ = v
    exact mul_inv_eq_iff_eq_mul.mpr (congrArg (fun z : V => z.val) (mul_comm (⟨y,hy⟩ : V) v))
  let a := QuotientGroup.lift V c hk
  let i := E.subtype.comp e.symm.toMonoidHom
  let ρ := a.comp i
  have hi : Function.Injective i := Subtype.val_injective.comp e.symm.injective
  have hact (z : Multiplicative (Fin 2 → ZMod q)) (y : Y)
      (hy : (QuotientGroup.mk y : Y ⧸ V) = i z) (v : V) :
      ((ρ z v : V) : Y) = y * (v:Y) * y⁻¹ := by
    change ((a (i z) v : V) : Y) = _
    rw [← hy]
    rfl
  have faithful (z : Multiplicative (Fin 2 → ZMod q)) (hz : ρ z = 1) : z = 1 := by
    obtain ⟨y,hy⟩ := QuotientGroup.mk_surjective (i z)
    have h₁ : (QuotientGroup.mk y : Y ⧸ V) = 1 :=
      (QuotientGroup.eq_one_iff y).mpr (hfaith y (hy ▸ (e.symm z).prop)
        (fun v => by rw [← hact z y hy v,hz]; rfl))
    exact hi ((hy.symm.trans h₁).trans i.map_one.symm)
  have hb (t : Option (K q)) : Nat.card (fixLine ρ t) ∣ p := by
    let z := lineVec t 1
    obtain ⟨y,hy⟩ := QuotientGroup.mk_surjective (i z)
    have hn : ¬ ∀ v : V, y * (v:Y) * y⁻¹ = v := by
      intro h
      apply lineVec_ne_one t
      apply faithful z
      exact MulEquiv.ext (fun v => Subtype.ext ((hact z y hy v).trans (h v)))
    have hc : Nat.Coprime (orderOf (QuotientGroup.mk y : Y ⧸ V)) p := by
      rw [hy]
      have hdiv : orderOf (i z) ∣ q := orderOf_dvd_iff_pow_eq_one.mpr
        (by rw [← map_pow, planePow, map_one])
      exact (hq.coprime_iff_not_dvd.mpr (fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd))).coprime_dvd_left hdiv
    have he : fixLine ρ t ≃ {v : V // y * v.1 * y⁻¹ = v.1} :=
      Equiv.subtypeEquivRight (fun v => by
        change ρ z v = v ↔ _
        rw [Subtype.ext_iff,hact z y hy])
    have hle := (Nat.card_congr he).le.trans (hfix y hn hc)
    rcases (hVp.to_subgroup (fixLine ρ t)).card_eq_or_dvd with h | h
    · simp [h]
    · exact (Nat.le_antisymm hle (Nat.le_of_dvd Nat.card_pos h)).dvd
  have hc := hp.coprime_iff_not_dvd.mpr (fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd).symm)
  obtain ⟨hdim, htriv⟩ := plane_fixed_bounds hp hc hVp ρ hb
  refine ⟨?_, (Nat.pow_le_pow_iff_right hp.one_lt).mp (hVcard ▸ hdim)⟩
  by_contra h
  exact lineVec_ne_one (q := q) none (faithful _ (htriv h _))


private abbrev Embeds (T G : Type*) [Group T] [Group G] :=
  ∃ φ : T →* G, Function.Injective φ

private def planeProd (p : ℕ) :
    Multiplicative (Fin 2 → ZMod p) ≃* (Multiplicative (ZMod p) × Multiplicative (ZMod p)) where
  toFun v := (Multiplicative.ofAdd (v.toAdd 0),Multiplicative.ofAdd (v.toAdd 1))
  invFun v := Multiplicative.ofAdd ![v.1.toAdd,v.2.toAdd]
  left_inv v := by apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem cyclic_embedding {G : Type*} [Group G] {x : G} {n : ℕ} (hx : orderOf x = n) :
    Nonempty (Multiplicative (ZMod n) ≃* zpowers x) := by
  rw [← hx, ← Nat.card_zpowers]
  exact ⟨zmodCyclicMulEquiv inferInstance⟩

private theorem plane_embedding {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {x y : G} (hx : orderOf x = p) (hy : orderOf y = p) (hcomm : Commute x y)
    (hne : y ∉ zpowers x) : Embeds (Multiplicative (Fin 2 → ZMod p)) G := by
  classical
  let A := zpowers x
  let B := zpowers y
  have hb : Nat.card B = p := (Nat.card_zpowers _).trans hy
  have hc (a : A) (b : B) : Commute (a:G) (b:G) := by
    obtain ⟨i,hi⟩ := a.prop
    obtain ⟨j,hj⟩ := b.prop
    rw [← hi,← hj]
    exact (hcomm.zpow_left i).zpow_right j
  have hd : Disjoint A B := by
    rw [disjoint_iff]
    rcases (Nat.dvd_prime hp).mp ((card_dvd_of_le (inf_le_right : A ⊓ B ≤ B)).trans hb.dvd) with h | h
    · exact (eq_bot_iff_card _).mpr h
    · have he := eq_of_le_of_card_ge (inf_le_right : A ⊓ B ≤ B) (by rw [hb,h])
      exact (hne ((show y ∈ A ⊓ B by rw [he]; exact mem_zpowers y).1)).elim
  let φ := A.subtype.noncommCoprod B.subtype hc
  have hφ : Function.Injective φ := (MonoidHom.noncommCoprod_injective _ _ _).mpr
    ⟨Subtype.val_injective, Subtype.val_injective, by simpa using hd⟩
  obtain ⟨e₁⟩ := cyclic_embedding hx
  obtain ⟨e₂⟩ := cyclic_embedding hy
  let e := (planeProd p).trans (e₁.prodCongr e₂)
  exact ⟨φ.comp e.toMonoidHom, hφ.comp e.injective⟩

private theorem quaternion_embedding {G : Type*} [Group G] {a b : G} (ha : orderOf a = 4)
    (hb : b^2 = a^2) (hs : a*b = b*a⁻¹) (hout : b ∉ zpowers a) :
    Embeds (QuaternionGroup 2) G := by
  classical
  let a' : zpowers a := ⟨a, mem_zpowers a⟩
  have hgen (x : zpowers a) : x ∈ zpowers a' := by
    obtain ⟨i,hi⟩ := x.prop
    exact ⟨i,Subtype.ext hi⟩
  let e := zmodMulEquivOfGenerator hgen ((Nat.card_zpowers a).trans ha)
  let u (i : ZMod 4) := ((e (Multiplicative.ofAdd i) : zpowers a) : G)
  have hu (i j : ZMod 4) : u (i+j) = u i * u j := congrArg Subtype.val (e.map_mul _ _)
  have hzero : u 0 = 1 := congrArg Subtype.val e.map_one
  have hone : u 1 = a := congrArg Subtype.val (zmodMulEquivOfGenerator_apply_ofAdd_one ..)
  have htwo : u 2 = b*b := by rw [show (2 : ZMod 4) = 1+1 by decide,hu,hone,← sq,← sq,hb]
  have hneg (i : ZMod 4) : u (-i) = (u i)⁻¹ := congrArg Subtype.val (map_inv e _)
  have hmov (i : ZMod 4) : u i * b = b * u (-i) := by
    have hi : (i.val : ZMod 4) = i := ZMod.natCast_zmod_val i
    have hx (n : ℕ) : u (n : ZMod 4) = a^n := by
      induction n with
      | zero => simpa using hzero
      | succ n ih => simp [Nat.cast_succ,hu,ih,hone,pow_succ]
    rw [hneg, ← hi, hx]
    have he : b⁻¹ * a * b = a⁻¹ := by rw [mul_assoc,hs,inv_mul_cancel_left]
    have he' := congrArg (· ^ i.val) he
    have hpow : (b⁻¹*a*b)^i.val = b⁻¹*a^i.val*b := by simpa using (conj_pow (a := b⁻¹) (b := a) (i := i.val))
    rw [hpow] at he'
    calc
      a ^ i.val * b = b * (b⁻¹ * a^i.val * b) := by group
      _ = _ := by rw [he', inv_pow]
  let f : QuaternionGroup 2 → G
    | .a i => u i
    | .xa i => b * u i
  let φ : QuaternionGroup 2 →* G := {
    toFun := f
    map_one' := hzero
    map_mul' := by
      intro x y
      cases x with
      | a i =>
        cases y with
        | a j => exact hu i j
        | xa j =>
          simp [f,QuaternionGroup.a_mul_xa, sub_eq_neg_add, hu, ← mul_assoc, hmov]
      | xa i =>
        cases y with
        | a j => simp [f,QuaternionGroup.xa_mul_a, hu, mul_assoc]
        | xa j =>
          simp only [f,QuaternionGroup.xa_mul_xa]
          change u ((2 : ZMod 4) + j - i) = b * u i * (b * u j)
          rw [show (2 : ZMod 4) + j - i = 2 + (-i+j) by abel,hu,hu,htwo]
          rw [show b*u i*(b*u j) = b*(u i*b)*u j by group,hmov]
          group }
  refine ⟨φ,(injective_iff_map_eq_one _).mpr ?_⟩
  intro x hx
  cases x with
  | a i =>
    change u i = 1 at hx
    have hh : e (Multiplicative.ofAdd i) = e 1 := Subtype.ext (hx.trans hzero.symm)
    have hi : i = 0 := congrArg Multiplicative.toAdd (e.injective hh)
    simp [hi]
  | xa i =>
    change b * u i = 1 at hx
    exact (hout ((eq_inv_of_mul_eq_one_left hx) ▸ (zpowers a).inv_mem (e (Multiplicative.ofAdd i)).prop)).elim


open scoped commutatorElement

private theorem collect_central_powers {G : Type*} [Group G] (a b : G)
    (hc : ⁅b,a⁆ ∈ center G) (n : ℕ) :
    (a*b)^n = ⁅b,a⁆^(n.choose 2) * a^n * b^n := by
  let c := ⁅b,a⁆
  have hc' (x : G) : Commute x c := mem_center_iff.mp hc x
  have hs (k : ℕ) : b^k * a = c^k * a * b^k := by
    have he := (hc' b).commutatorElement_pow_left k
    calc
      b^k * a = ⁅b^k,a⁆ * a * b^k := by simp [commutatorElement_def, mul_assoc]
      _ = _ := by rw [← he]
  change _ = c^_ * _ * _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a*b), ih, Nat.choose_succ_succ n 1, Nat.choose_one_right, pow_add,
      pow_succ a, pow_succ b]
    calc
      c ^ n.choose 2 * a ^ n * b ^ n * (a*b) =
          (c ^ n.choose 2 * a ^ n) * (b ^ n * a) * b := by group
      _ = (c ^ n.choose 2 * a ^ n) * (c ^ n * a * b ^ n) * b := by rw [hs]
      _ = _ := by
        have hcomm := ((hc' (c ^ n.choose 2 * a ^ n)).pow_right n).eq
        rw [show (c ^ n.choose 2 * a ^ n) * (c ^ n * a * b ^ n) * b =
          ((c ^ n.choose 2 * a ^ n) * c ^ n) * a * b ^ n * b by group,hcomm]
        group

private theorem inter_central {G : Type*} [Group G] {A B : Subgroup G}
    (hA : IsCyclic A) (hB : IsCyclic B) (ht : A ⊔ B = ⊤) :
    A ⊓ B ≤ center G := by
  intro x hx
  have hxA := le_centralizer_iff_isMulCommutative.mpr hA.isMulCommutative
  have hxB := le_centralizer_iff_isMulCommutative.mpr hB.isMulCommutative
  have hle : A ⊔ B ≤ centralizer ({x} : Set G) :=
    sup_le (fun y hy => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (hxA hx.1) y hy))
      (fun y hy => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (hxB hx.2) y hy))
  apply mem_center_iff.mpr
  intro y
  exact mem_centralizer_singleton_iff.mp (hle (ht ▸ mem_top y))

private theorem comm_mem_prime_index {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (A : Subgroup G) [A.Normal] (hi : A.index = p) (b a : G) : ⁅b,a⁆ ∈ A := by
  have := isCyclic_of_prime_card (A.index_eq_card.symm.trans hi)
  exact (QuotientGroup.eq_one_iff _).mp (by change (QuotientGroup.mk' A) ⁅b,a⁆ = 1
                                            rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
                                            exact (inferInstance : IsCyclic (G ⧸ A)).isMulCommutative.is_comm.comm _ _)

private theorem minimal_pair_data {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (hnc : ¬ IsCyclic G)
    (hmin : ∀ H : Subgroup G, H ≠ ⊤ → IsCyclic H) :
    ∃ (A B : Subgroup G) (a b : G), A.Normal ∧ B.Normal ∧ A.index = p ∧ B.index = p ∧
      b ∉ A ∧ zpowers a = A ∧ zpowers b = B ∧ A ⊓ B ≤ center G ∧
      zpowers (a ^ p) = A ⊓ B ∧ zpowers (b ^ p) = A ⊓ B ∧
      Nat.card A = Nat.card (A ⊓ B : Subgroup G) * p := by
  have hp := (Fact.out : p.Prime)
  have := hG.isNilpotent
  obtain ⟨A,B,hne,hA,hB⟩ := hG.not_isCyclic_iff_exists_ne_index_eq_prime.mp hnc
  have hAm := hG.isCoatom_iff_index_eq_prime.mpr hA
  have hBm := hG.isCoatom_iff_index_eq_prime.mpr hB
  have hAc := hmin A hAm.ne_top
  have hBc := hmin B hBm.ne_top
  obtain ⟨a,ha⟩ := A.isCyclic_iff_exists_zpowers_eq_top.mp hAc
  obtain ⟨b,hb⟩ := B.isCyclic_iff_exists_zpowers_eq_top.mp hBc
  have hBA : ¬ B ≤ A := fun h => hne.symm (h.eq_of_not_lt fun hh => hAm.ne_top (hBm.2 _ hh))
  have hbA : b ∉ A := fun h => hBA (hb ▸ zpowers_le.mpr h)
  have ht : A ⊔ B = ⊤ := hAm.2 _ (lt_of_le_of_ne le_sup_left (fun he => hBA (he ▸ le_sup_right)))
  have hAn := Group.normalizerCondition_of_isNilpotent.normal_of_coatom A hAm
  have hBn := Group.normalizerCondition_of_isNilpotent.normal_of_coatom B hBm
  have hcA : Nat.card (A ⊓ B : Subgroup G) * p = Nat.card A := by
    have hr := B.relIndex_mul_card A
    rw [← relIndex_sup_right A B,ht,relIndex_top_right,hB,inf_comm,mul_comm] at hr
    exact hr
  have hcB : Nat.card (A ⊓ B : Subgroup G) * p = Nat.card B := by
    have hr := A.relIndex_mul_card B
    rw [← relIndex_sup_left B A,ht,relIndex_top_right,hA,mul_comm] at hr
    exact hr
  have hpow (x : G) (X : Subgroup G) (hx : zpowers x = X)
      (hn : Nat.card (A ⊓ B : Subgroup G) * p = Nat.card X) : zpowers (x^p) = A ⊓ B := by
    have hxp : x^p ∈ A ⊓ B := ⟨hA ▸ A.pow_index_mem x, hB ▸ B.pow_index_mem x⟩
    apply eq_of_le_of_card_ge (zpowers_le.mpr hxp)
    have horder : orderOf x = Nat.card (A ⊓ B : Subgroup G) * p :=
      (Nat.card_zpowers x).symm.trans (hx ▸ hn.symm)
    rw [Nat.card_zpowers,orderOf_pow_of_dvd hp.ne_zero (horder ▸ dvd_mul_left p _),
      horder,Nat.mul_div_cancel _ hp.pos]
  exact ⟨A,B,a,b,hAn,hBn,hA,hB,hbA,ha,hb,inter_central hAc hBc ht,hpow a A ha hcA,
    hpow b B hb hcB,hcA.symm⟩


private abbrev SmallWitness (p : ℕ) (G : Type*) [Group G] :=
  Embeds (Multiplicative (Fin 2 → ZMod p)) G ∨ (p = 2 ∧ Embeds (QuaternionGroup 2) G)

/-- Two cyclic maximal subgroups generate the minimal group. Their intersection
is central and consists of the p-th powers from either subgroup. Matching these
powers gives an element outside the first subgroup whose order detects the plane
or quaternion subgroup. -/
private theorem small_witness_minimal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (hnc : ¬ IsCyclic G)
    (hmin : ∀ H : Subgroup G, H ≠ ⊤ → IsCyclic H) : SmallWitness p G := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨A,B,a,b,hAn,hBn,hA,hB,hbA,ha,hb,hcen,haC,hbC,hm⟩ := minimal_pair_data hG hnc hmin
  let D := A ⊓ B
  have hDa : orderOf (a^p) = Nat.card D := (Nat.card_zpowers _).symm.trans (congrArg (fun H : Subgroup G => Nat.card H) haC)
  have haA : a ∈ A := ha ▸ mem_zpowers a
  have hbB : b ∈ B := hb ▸ mem_zpowers b
  have hordA : orderOf a = Nat.card D * p :=
    (Nat.card_zpowers _).symm.trans ((congrArg (fun H : Subgroup G => Nat.card H) ha).trans hm)
  have comD (x y : G) : ⁅x,y⁆ ∈ D :=
    ⟨comm_mem_prime_index A hA x y,comm_mem_prime_index B hB x y⟩
  by_cases hD : Nat.card D = 1
  · have hbot : D = ⊥ := (eq_bot_iff_card D).mpr hD
    have comm : Commute a b := commutatorElement_eq_one_iff_commute.mp (show ⁅a,b⁆ ∈ (⊥ : Subgroup G) by rw [← hbot]; exact comD a b)
    have hbcard : Nat.card B = Nat.card A := Nat.eq_of_mul_eq_mul_left hp.pos
      (by rw [← hB, B.index_mul_card,hB,← hA, A.index_mul_card])
    exact Or.inl (plane_embedding hp (by simpa [hD] using hordA)
      (by rw [← Nat.card_zpowers b,hb,hbcard,hm]; change Nat.card D * p = p; simp [hD])
      comm (ha ▸ hbA))
  have hdiv : p ∣ Nat.card D := (hG.to_subgroup D).card_eq_or_dvd.resolve_left hD
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' p hdiv
  have hv' : orderOf (v:G) = p := (orderOf_injective D.subtype Subtype.val_injective v).trans hv
  have plane {s : G} (hs : s ∉ A) (hsp : s^p = 1) : SmallWitness p G := by
    have hnon : s ≠ 1 := fun h => hs (h ▸ A.one_mem)
    exact Or.inl (plane_embedding hp hv' (orderOf_eq_prime hsp hnon)
      ((mem_center_iff.mp (hcen v.prop) s).symm) (fun h => hs (zpowers_le.mpr v.prop.1 h)))
  have hap : a^p ∈ D := by change a^p ∈ A ⊓ B; rw [← haC]; exact mem_zpowers _
  obtain ⟨k,hk⟩ := mem_powers_iff_mem_zpowers.mpr (show a^p ∈ zpowers (b^p) from hbC ▸ hap)
  let y := b^k
  have hy : y^p = a^p := by simpa [y, ← pow_mul, Nat.mul_comm] using hk
  have hyB : y ∈ B := B.pow_mem hbB _
  have hyA : y ∉ A := by
    intro he
    let u : D := ⟨y,he,hyB⟩
    have hord : orderOf y ∣ Nat.card D :=
      (orderOf_injective D.subtype Subtype.val_injective u) ▸ orderOf_dvd_natCard u
    obtain ⟨n,hn⟩ := hG.exists_orderOf_eq_pow y
    have hpy : p ∣ orderOf y := by
      cases n with
      | zero =>
        have h1 := orderOf_eq_one_iff.mp (by simpa using hn)
        exact (hD (by rw [← hDa,← hy,h1,one_pow,orderOf_one])).elim
      | succ n => rw [hn,pow_succ]; exact dvd_mul_left _ _
    have hh := Nat.div_lt_self (orderOf_pos y) hp.one_lt
    rw [← orderOf_pow_of_dvd hp.ne_zero hpy,hy,hDa] at hh
    exact (not_lt_of_ge (Nat.le_of_dvd Nat.card_pos hord)) hh
  let z := a*y⁻¹
  have hz : z ∉ A := fun he => hyA (A.inv_mem_iff.mp ((A.mul_mem_cancel_left haA).mp he))
  let c := ⁅y⁻¹,a⁆
  have hcD : c ∈ D := comD _ _
  have hcZ := hcen hcD
  have hcp : c^p = 1 := by
    rw [show c^p = ⁅y⁻¹,a^p⁆ from (show Commute a c from mem_center_iff.mp hcZ a).commutatorElement_pow_right p]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp (hcen hap) y⁻¹)
  have cz : z^p = c^(p.choose 2) := by
    rw [show z^p = _ from collect_central_powers a y⁻¹ hcZ p, inv_pow, hy]
    change c ^ (p.choose 2) * a^p * (a^p)⁻¹ = _
    rw [mul_inv_cancel_right]
  by_cases hp2 : p = 2
  · subst hp2
    have hzs : z^2 = c := by simpa using cz
    by_cases hc1 : c = 1
    · exact plane hz (hzs.trans hc1)
    have hpow : orderOf c = 2 := orderOf_eq_prime hcp hc1
    by_cases h2 : Nat.card D = 2
    · have hac : a^2 = c := by
        have hnon : a^2 ≠ 1 := fun h => by simp [h,h2] at hDa
        have hall : ∀ u : D, u = 1 ∨ u = ⟨c,hcD⟩ := by
          intro u
          by_contra! h
          have hpair : (3 : ℕ) ≤ Nat.card D := by
            let := Fintype.ofFinite D
            have hdif : (⟨c,hcD⟩ : D) ≠ 1 := fun he => hc1 (congrArg Subtype.val he)
            have hcard := Finset.card_le_univ ({1, ⟨c,hcD⟩, u} : Finset D)
            simpa [Nat.card_eq_fintype_card, Ne.symm hdif, Ne.symm h.1, Ne.symm h.2, hdif, h.1, h.2] using hcard
          omega
        exact congrArg Subtype.val ((hall ⟨a^2,hap⟩).resolve_left (fun he => hnon (congrArg Subtype.val he)))
      have hya : a*y = y*a⁻¹ := by
        have hc' : y⁻¹*a*y*a⁻¹ = a^2 := by simpa [c,commutatorElement_def] using hac.symm
        have hfour := pow_orderOf_eq_one a
        rw [hordA,h2] at hfour
        have h3 : a^2*a = a⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          simpa [pow_succ, mul_assoc] using hfour
        have hh : y⁻¹*a*y = a⁻¹ := (mul_inv_eq_iff_eq_mul.mp hc').trans h3
        calc a*y = y*(y⁻¹*a*y) := by group
             _ = _ := by rw [hh]
      exact Or.inr ⟨rfl,quaternion_embedding (by simpa [h2] using hordA) hy hya (ha ▸ hyA)⟩
    · obtain ⟨n,hn⟩ := (hG.to_subgroup D).exists_card_eq
      have h4 : 4 ∣ Nat.card D := by
        rw [hn]
        change 2^2 ∣ 2^n
        apply pow_dvd_pow
        by_contra! hh
        interval_cases n <;> simp_all
      obtain ⟨j,hj⟩ := mem_powers_iff_mem_zpowers.mpr (show c ∈ zpowers (a^2) by rw [haC]; exact hcD)
      change (a^2)^j = c at hj
      have hdj : 4 ∣ j*2 := h4.trans (hDa ▸ (orderOf_dvd_iff_pow_eq_one.mpr (show (a^2)^(j*2) = 1 by rw [pow_mul,hj,hcp])))
      obtain ⟨s,hs⟩ : 2 ∣ j := by omega
      let d := (a^2)^s
      have hd : d^2 = c := by simpa [d,← pow_mul,hs,Nat.mul_comm] using hj
      have hdD : d ∈ D := D.pow_mem hap _
      have hz' : z*d⁻¹ ∉ A := fun he => hz ((A.mul_mem_cancel_right (A.inv_mem hdD.1)).mp he)
      apply plane hz'
      rw [((show Commute z d from mem_center_iff.mp (hcen hdD) z).inv_right).mul_pow, inv_pow,hzs,hd,mul_inv_cancel]
  · have hgt : 2 < p := by have := hp.two_le; omega
    obtain ⟨k,hk⟩ := hp.dvd_choose_self (by decide : 2 ≠ 0) hgt
    exact plane hz (by rw [cz,hk,pow_mul,hcp,one_pow])


private theorem small_witness {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (hn : ¬ IsCyclic G) : SmallWitness p G := by
  classical
  obtain ⟨A,ha,hmin⟩ := exists_minimal_of_wellFoundedLT (fun H : Subgroup G => ¬ IsCyclic H)
    ⟨⊤,fun h => hn (Subgroup.topEquiv.isCyclic.mp h)⟩
  have hm (K : Subgroup A) (hK : K ≠ ⊤) : IsCyclic K := by
    by_contra h
    have he := K.equivMapOfInjective A.subtype Subtype.val_injective
    have hle := hmin (fun h' => h (he.isCyclic.mpr h')) (map_subtype_le K)
    have heq := (map_subtype_le K).antisymm hle
    apply hK
    apply Subgroup.map_subtype_inj.mp
    rw [Subgroup.map_top,Subgroup.range_subtype]; exact heq
  rcases small_witness_minimal (hG.to_subgroup A) ha hm with ⟨f,hf⟩ | ⟨hp,f,hf⟩
  · exact Or.inl ⟨A.subtype.comp f,Subtype.val_injective.comp hf⟩
  · exact Or.inr ⟨hp,A.subtype.comp f,Subtype.val_injective.comp hf⟩

private def tripleEncoding (p q : ℕ) :
    Multiplicative (ZMod q × ZMod p × ZMod p) ≃*
      Multiplicative (ZMod q) × Multiplicative (Fin 2 → ZMod p) :=
  (MulEquiv.prodMultiplicative (G := _) (H := _)).trans ((MulEquiv.refl _).prodCongr
    ((MulEquiv.prodMultiplicative (G := _) (H := _)).trans (planeProd p).symm))

private theorem plane_noncyclic (p : ℕ) (hp : p.Prime) : ¬ IsCyclic (Multiplicative (Fin 2 → ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  intro h
  have he := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (planePow (q := p))
  rw [IsCyclic.exponent_eq_card] at he
  have hcard : Nat.card (Multiplicative (Fin 2 → ZMod p)) = p^2 := by
    change Nat.card (Fin 2 → ZMod p) = _
    simp
  rw [hcard] at he
  have := Nat.le_of_dvd hp.pos he
  have := hp.two_le
  nlinarith

private theorem quaternion_noncyclic : ¬ IsCyclic (QuaternionGroup 2) := by
  intro h
  have he := h.exponent_eq_card
  norm_num [QuaternionGroup.exponent, Nat.card_eq_fintype_card, QuaternionGroup.card] at he

private theorem blocked_embedding {G T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    (hF : HasConditionF G) (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hT : IsPGroup p T) (hn : ¬ IsCyclic T) :
    ¬ Embeds (Multiplicative (ZMod q) × T) G := by
  rintro ⟨f,hf⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have := hT.isNilpotent
  have hl : IsCyclic (Multiplicative (ZMod q) × T) := by
    have hd := hT.card_eq_or_dvd.resolve_left (fun he =>
      hn (@isCyclic_of_subsingleton _ _ (Nat.card_eq_one_iff_unique.mp he).1))
    have hcard : Nat.card f.range = q * Nat.card T := by
      rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, Nat.card_prod]
      change Nat.card (ZMod q) * _ = _
      simp
    have := hF f.range (Group.nilpotent_of_surjective f.rangeRestrict f.rangeRestrict_surjective)
      ⟨p,q,hp,hq,hpq,hcard ▸ hd.trans (dvd_mul_left _ _), hcard ▸ dvd_mul_right _ _⟩
    exact (MonoidHom.ofInjective hf).isCyclic.mpr this
  exact hn (isCyclic_of_surjective (MonoidHom.snd (Multiplicative (ZMod q)) T) Prod.snd_surjective)

private theorem companion_embedding {G T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hT : IsPGroup p T)
    (g : G) (hg : orderOf g = q) (f : T →* G) (hf : Function.Injective f)
    (hc : ∀ t, Commute g (f t)) : Embeds (Multiplicative (ZMod q) × T) G := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨e⟩ := cyclic_embedding hg
  let A := zpowers g
  have hA : IsPGroup q A := IsPGroup.of_card (n := 1) (by simpa [A,Nat.card_zpowers] using hg)
  have hB := hT.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hdis := IsPGroup.disjoint_of_ne q p hpq.symm A f.range hA hB
  have comm (a : A) (b : T) : Commute a.val (f b) := by
    obtain ⟨i,hi⟩ := a.prop
    rw [← hi]; exact (hc b).zpow_left i
  let ψ := A.subtype.noncommCoprod f comm
  have hψ : Function.Injective ψ := (MonoidHom.noncommCoprod_injective _ _ _).mpr
    ⟨Subtype.val_injective,hf,by simpa using hdis⟩
  let E := e.prodCongr (MulEquiv.refl T)
  exact ⟨ψ.comp E.toMonoidHom,hψ.comp E.injective⟩

theorem hasConditionF_tfae_proved {G : Type*} [Group G] [Finite G] :
    (HasConditionF G ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → HasLocalConditionF G p) ∧
    (HasConditionF G ↔ NoForbiddenMixedSubgroup G) := by
  classical
  refine ⟨hasConditionF_iff_local, ?_⟩
  have hQ : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.of_card (n := 3)
    (by norm_num [Nat.card_eq_fintype_card,QuaternionGroup.card])
  have hPL (p : ℕ) (hp : p.Prime) : IsPGroup p (Multiplicative (Fin 2 → ZMod p)) := by
    let : Fact p.Prime := ⟨hp⟩
    exact fun e => ⟨1,by simpa using planePow e⟩
  constructor
  · intro hF
    constructor
    · rintro p q hp hq hpq ⟨H,⟨e⟩⟩
      let : Fact p.Prime := ⟨hp⟩
      let : Fact q.Prime := ⟨hq⟩
      let φ := ((tripleEncoding p q).symm.trans e.symm)
      exact blocked_embedding hF p q hp hq hpq (hPL p hp) (plane_noncyclic p hp)
        ⟨H.subtype.comp φ.toMonoidHom, Subtype.val_injective.comp φ.injective⟩
    · rintro q hq hq2 ⟨H,⟨e⟩⟩
      let : Fact q.Prime := ⟨hq⟩
      exact blocked_embedding hF 2 q Nat.prime_two hq hq2.symm hQ quaternion_noncyclic
        ⟨H.subtype.comp e.symm.toMonoidHom,Subtype.val_injective.comp e.symm.injective⟩
  · intro hno
    apply hasConditionF_iff_local.mpr
    intro p hp _ g hne hcop Q
    let : Fact p.Prime := ⟨hp⟩
    by_contra hn
    obtain ⟨q,hq,hdvd⟩ := Nat.exists_prime_and_dvd ((orderOf_eq_one_iff).not.mpr hne)
    have hpq : p ≠ q := by rintro rfl; exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_refl _))
    let u := g ^ (orderOf g / q)
    have hu : orderOf u = q := orderOf_pow_orderOf_div (orderOf_pos g).ne' hdvd
    let c := (centralizer ({g} : Set G)).subtype.comp (Q : Subgroup _).subtype
    have hcinj : Function.Injective c := Subtype.val_injective.comp Subtype.val_injective
    have hcomm (x : Q) : Commute u (c x) :=
      (show Commute g (c x) from (mem_centralizer_singleton_iff.mp x.val.prop).symm).pow_left _
    rcases small_witness Q.isPGroup' hn with ⟨f,hf⟩ | ⟨rfl,f,hf⟩
    · obtain ⟨φ,hφ⟩ := companion_embedding p q hp hq hpq (hPL p hp) u hu
        (c.comp f) (hcinj.comp hf) (fun t => hcomm (f t))
      exact hno.1 p q hp hq hpq ⟨φ.range, ⟨(MonoidHom.ofInjective hφ).symm.trans (tripleEncoding p q).symm⟩⟩
    · obtain ⟨φ,hφ⟩ := companion_embedding 2 q hp hq hpq hQ u hu
        (c.comp f) (hcinj.comp hf) (fun t => hcomm (f t))
      exact hno.2 q hq hpq.symm ⟨φ.range, ⟨(MonoidHom.ofInjective hφ).symm⟩⟩


theorem lem_4_1_thin_part2_proved {G : Type*} [Group G] [Finite G] (hF : HasConditionF G) :
    IsThinGroup G := by
  classical
  intro Q hQ hQne r hr hr2 R
  let : Fact r.Prime := ⟨hr⟩
  by_contra hn
  obtain ⟨f,hf⟩ : Embeds (Multiplicative (Fin 2 → ZMod r)) R :=
    (small_witness R.isPGroup' hn).resolve_right (fun h => hr2 h.1)
  let b := (R : Subgroup (normalizer (Q : Set G))).subtype.comp f
  let i := (normalizer (Q : Set G)).subtype.comp b
  have hi : Function.Injective i := Subtype.val_injective.comp (Subtype.val_injective.comp hf)
  let U := center Q
  let : CommGroup U := { U.toGroup with mul_comm := (inferInstance : IsMulCommutative (center Q)).is_comm.comm }
  let ρ : PlaneAut r U := (MulAut.characteristic U).comp (Q.normalizerMonoidHom.comp b)
  let inc := Q.subtype.comp (center Q).subtype
  have hinj : Function.Injective inc := Subtype.val_injective.comp Subtype.val_injective
  have hact (v : U) (e : Multiplicative (Fin 2 → ZMod r)) :
      inc (ρ e v) = i e * inc v * (i e)⁻¹ := rfl
  have hU : IsPGroup 2 U := hQ.to_subgroup U
  have : Nontrivial Q := Q.nontrivial_iff_ne_bot.mpr hQne
  have : Nontrivial U := hQ.center_nontrivial
  have hd2 := hQ.card_eq_or_dvd.resolve_left (Nat.ne_of_gt (Finite.one_lt_card (α := Q)))
  have hloc := hasConditionF_iff_local.mp hF 2 Nat.prime_two (hd2.trans (card_subgroup_dvd_card Q))
  have hcop : (2 : ℕ).Coprime r := (Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm
  have hcyc (t : Option (K r)) : IsCyclic (fixLine ρ t) := by
    let e := lineVec t 1
    have hg : i e ≠ 1 := fun h => lineVec_ne_one t (hi (h.trans i.map_one.symm))
    have ho : orderOf (i e) = r :=
      orderOf_eq_prime (by rw [← map_pow,planePow,map_one]) hg
    apply cyclic_from_local hloc (hU.to_subgroup _) (inc.comp (fixLine ρ t).subtype)
      (hinj.comp Subtype.val_injective) (i e) hg (by rw [ho]; exact hcop.symm)
    intro v
    have hh := congrArg inc (show ρ e v.val = v.val from v.prop)
    rw [hact] at hh
    exact (mul_inv_eq_iff_eq_mul.mp hh).symm
  have htriv (e : Multiplicative (Fin 2 → ZMod r)) (t : Option (K r)) :
      fixLineAut ρ t e = 1 := by
    have := hcyc t
    apply orderOf_eq_one_iff.mp
    rcases (Nat.dvd_prime hr).mp (orderOf_dvd_iff_pow_eq_one.mpr
      (show (fixLineAut ρ t e)^r = 1 by rw [← map_pow,planePow,map_one])) with h | h
    · exact h
    · have hd := orderOf_dvd_natCard (fixLineAut ρ t e)
      rw [h, IsCyclic.card_mulAut] at hd
      obtain ⟨n,he⟩ := (hU.to_subgroup (fixLine ρ t)).exists_card_eq
      rw [he] at hd
      cases n with
      | zero => simp_all
      | succ n =>
        rw [Nat.totient_prime_pow_succ Nat.prime_two] at hd
        exact (hr2 (Nat.prime_eq_prime_of_dvd_pow hr Nat.prime_two (by simpa using hd))).elim
  have hefix (e : Multiplicative (Fin 2 → ZMod r)) (x : U) : ρ e x = x := by
    obtain ⟨v,rfl⟩ := fixed_line_product_surj hU hcop ρ x
    change ρ e (∏ t, (v t : U)) = _
    rw [map_prod]
    exact Finset.prod_congr rfl (fun t _ => congrArg Subtype.val (DFunLike.congr_fun (htriv e t) (v t)))
  have hdivU := hU.card_eq_or_dvd.resolve_left (Nat.ne_of_gt (Finite.one_lt_card (α := U)))
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' 2 hdivU
  have horder : orderOf (inc v) = 2 := (orderOf_injective inc hinj v).trans hv
  have hrG : r ∣ Nat.card G := by
    let e := lineVec (none : Option (K r)) 1
    have he : orderOf (i e) = r := orderOf_eq_prime (by rw [← map_pow,planePow,map_one])
      (fun h => lineVec_ne_one _ (hi (h.trans i.map_one.symm)))
    exact he ▸ orderOf_dvd_natCard (i e)
  have hpl : IsPGroup r (Multiplicative (Fin 2 → ZMod r)) :=
    fun e => ⟨1,by simpa using planePow e⟩
  apply plane_noncyclic r hr
  apply cyclic_from_local (hasConditionF_iff_local.mp hF r hr hrG) hpl i hi (inc v)
    (fun h => by simp [h] at horder) (by rw [horder]; exact hcop)
  exact fun e => mul_inv_eq_iff_eq_mul.mp ((hact v e).symm.trans (congrArg inc (hefix e v)))

end Rukolaine.Proofs
