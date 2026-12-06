/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module
public import Rukolaine.Defs.CharacterRing
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section
noncomputable section
open scoped BigOperators Matrix Polynomial Classical
open Polynomial
namespace Rukolaine.Proofs

theorem rank_transpose_mul_invertible_mul {K m : Type*} [Field K] [Fintype m]
    {k : ℕ} (J : Matrix (Fin k) (Fin k) K) (hJ : IsUnit J) (T : Matrix (Fin k) m K) :
    (Tᵀ * J * T).rank = k ↔ T.rank = k := by
  have h₁ := Matrix.rank_mul_le_right (Tᵀ * J) T
  have h₂ := T.rank_le_card_height
  have h₃ := Matrix.rank_mul_ge Tᵀ J
  have h₄ := Matrix.rank_mul_ge (Tᵀ * J) T
  simp only [Fintype.card_fin, Matrix.rank_transpose, J.rank_of_isUnit hJ] at *
  omega

/-- For any finite list of unit values there is one polynomial giving the inverse
at every listed value. Apply over the integers localized at a prime. -/
theorem thm_1_1_step1_poly_inv {R : Type*} [CommRing R] {ι : Type*}
    (V : Finset Rˣ) (u : ι → R) (hu : ∀ x, ∃ v ∈ V, u x = ↑v) :
    ∃ b : R[X], ∀ x, u x * b.eval (u x) = 1 := by
  classical
  let q : R[X] := ∏ v ∈ V, (1 - C (↑v⁻¹ : R) * X)
  have hq : q.eval 0 = 1 := by simp [q, eval_prod]
  have hd : X ∣ (1 - q) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_one, hq, sub_self]
  obtain ⟨b, hb⟩ := hd
  refine ⟨b, fun x => ?_⟩
  obtain ⟨v, hv, he⟩ := hu x
  have hzero : q.eval (u x) = 0 := by
    simp only [q, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    apply Finset.prod_eq_zero hv
    simp [he]
  have h := congrArg (eval (u x)) hb
  simpa [hzero] using h.symm


section Counting
open Finset

/-- Stabilizer character sums count the orbits on which the stabilizer acts trivially. -/
private theorem weighted_orbit_sum {Γ X D : Type*} [Group Γ] [Fintype Γ]
    [Fintype X] [Fintype D] [MulAction Γ X] (π : X → D) (hsur : Function.Surjective π)
    (horb : ∀ x y, π x = π y ↔ y ∈ MulAction.orbit Γ x)
    (w : Γ →* ℂ) (good : D → Prop)
    (hgood : ∀ x, good (π x) ↔ ∀ h : MulAction.stabilizer Γ x, w h = 1) :
    (∑ x : X, ∑ h : MulAction.stabilizer Γ x, w h) =
      (Fintype.card Γ : ℂ) * Nat.card {d // good d} := by
  classical
  rw [← Fintype.sum_fiberwise π]
  have oneFiber (d : D) :
      (∑ x : {x // π x = d}, ∑ h : MulAction.stabilizer Γ x.val, w h) =
        if good d then (Fintype.card Γ : ℂ) else 0 := by
    obtain ⟨z, rfl⟩ := hsur d
    have count (x : {x // π x = π z}) :
        Fintype.card {y // π y = π z} * Fintype.card (MulAction.stabilizer Γ x.val) =
          Fintype.card Γ := by
      have he : {y | π y = π z} = MulAction.orbit Γ x.val := by
        ext y
        change π y = π z ↔ _
        exact (show π y = π z ↔ π x.val = π y from ⟨fun h => x.prop.trans h.symm, fun h => h.symm.trans x.prop⟩).trans (horb _ _)
      rw [show Fintype.card {y // π y = π z} = Fintype.card (MulAction.orbit Γ x.val) from
        Fintype.card_congr (Equiv.subtypeEquivRight fun y => Set.ext_iff.mp he y)]
      exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group Γ x.val
    by_cases hd : good (π z)
    · simp only [hd, ite_true]
      have htriv (x : {x // π x = π z}) (h : MulAction.stabilizer Γ x.val) : w h = 1 :=
        (hgood x.val).mp (x.prop.symm ▸ hd) h
      simp_rw [htriv, sum_const, card_univ, nsmul_eq_mul, mul_one]
      let z' : {x // π x = π z} := ⟨z, rfl⟩
      have hc : 0 < Fintype.card {y // π y = π z} := Fintype.card_pos_iff.mpr ⟨z'⟩
      have he (x : {x // π x = π z}) :
          Fintype.card (MulAction.stabilizer Γ x.val) = Fintype.card (MulAction.stabilizer Γ z) :=
        Nat.eq_of_mul_eq_mul_left hc ((count x).trans (count z').symm)
      simp_rw [he]
      simpa using (Nat.cast_inj (R := ℂ)).mpr (count z')
    · simp only [hd, ite_false]
      apply sum_eq_zero
      intro x _
      apply sum_hom_units_eq_zero (w.comp (MulAction.stabilizer Γ x.val).subtype)
      intro he
      apply hd
      rw [← x.prop, hgood]
      exact fun h => DFunLike.congr_fun he h
  simp_rw [oneFiber]
  rw [← Finset.sum_filter]
  simp [Fintype.card_subtype, Nat.card_eq_fintype_card, mul_comm]

@[instance_reducible] private def doubleAction {G : Type*} [Group G] (A B : Subgroup G) :
    MulAction (A × B) G where
  smul h x := h.1.val * x * h.2.val⁻¹
  one_smul x := by change (1:G) * x * (1:G)⁻¹ = x; simp
  mul_smul h k x := by change ((h.1:G) * k.1) * x * ((h.2:G) * k.2)⁻¹ = h.1 * (k.1 * x * (k.2:G)⁻¹) * (h.2:G)⁻¹; simp [mul_assoc]

private def pairWeight {G : Type*} [Group G] {A B : Subgroup G}
    (a : LinearChar A) (b : LinearChar B) : A × B →* ℂ where
  toFun h := (a h.1 : ℂ) * (b h.2 : ℂ)⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_comm, mul_left_comm, mul_assoc]

private def extendFun {G : Type*} [Group G] (A : Subgroup G) (a : A → ℂ) (x : G) : ℂ :=
  if h : x ∈ A then a ⟨x,h⟩ else 0

private theorem sum_extendFun {G : Type*} [Group G] [Fintype G] (A : Subgroup G)
    (a : A → ℂ) (f : G → ℂ) :
    ∑ x : G, extendFun A a x * f x = ∑ h : A, a h * f h := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ A)]
  simp only [extendFun, dite_eq_left (Subtype.property _)]
  have h (i : {x : G // x ∉ A}) : extendFun A a i = 0 := dite_eq_right i.prop
  change _ + (∑ i : {x : G // x ∉ A}, extendFun A a i * f i) = _
  simp [h]

private theorem ind_eq_sum {G : Type*} [Group G] [Fintype G] (A : Subgroup G)
    (a : A → ℂ) (x : G) :
    indChar A a x = (Nat.card A : ℂ)⁻¹ * ∑ t : G, extendFun A a (t⁻¹*x*t) := by
  unfold indChar
  rw [show Fintype.ofFinite G = ‹Fintype G› from Subsingleton.elim _ _]
  rfl

private theorem ind_conj {G : Type*} [Group G] [Fintype G] (A : Subgroup G)
    (a : A → ℂ) (k x : G) :
    indChar A a (k * x * k⁻¹) = indChar A a x := by
  classical
  rw [ind_eq_sum, ind_eq_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft k).symm
  intro y
  simp [mul_assoc]

private theorem inner_ind_left {G : Type*} [Group G] [Fintype G] (A : Subgroup G)
    (a : A → ℂ) (f : G → ℂ) (hf : ∀ t x, f (t*x*t⁻¹) = f x) :
    charInner (indChar A a) f = (Nat.card A : ℂ)⁻¹ * ∑ z : A, a z * f (z:G)⁻¹ := by
  classical
  unfold charInner
  rw [show Fintype.ofFinite G = ‹Fintype G› from Subsingleton.elim _ _]
  simp_rw [ind_eq_sum]
  simp_rw [mul_assoc (Nat.card A : ℂ)⁻¹, Finset.sum_mul]
  rw [← Finset.mul_sum, sum_comm]
  have he (t : G) : (∑ g : G, extendFun A a (t⁻¹*g*t) * f g⁻¹) = ∑ z : A, a z * f (z:G)⁻¹ := by
    rw [← sum_extendFun A a (fun g => f g⁻¹)]
    apply Fintype.sum_equiv (MulAut.conj t⁻¹).toEquiv
    intro g
    change _ * f g⁻¹ = extendFun A a (t⁻¹*g*(t⁻¹)⁻¹) * f (t⁻¹*g*(t⁻¹)⁻¹)⁻¹
    rw [inv_inv, show (t⁻¹*g*t)⁻¹ = t⁻¹*g⁻¹*t by group]
    rw [show f (t⁻¹*g⁻¹*t) = f g⁻¹ by simpa using hf t⁻¹ g⁻¹]
  simp_rw [he]
  rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  have hpos : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp

private theorem extend_inv_sum {G : Type*} [Group G] [Fintype G] (B : Subgroup G)
    (b : LinearChar B) (y : G) :
    extendFun B b.toFunC y⁻¹ =
      ∑ z : B, if y = (z : G) then (b z : ℂ)⁻¹ else 0 := by
  classical
  by_cases hy : y ∈ B
  · let z : B := ⟨y,hy⟩
    have h : ∀ w : B, y = (w:G) ↔ w = z := fun w => ⟨fun hw => Subtype.ext hw.symm, fun hw => hw ▸ rfl⟩
    simp_rw [h]
    simp only [extendFun, B.inv_mem hy, dite_true, Finset.sum_ite_eq', mem_univ, ite_true]
    change (b z⁻¹ : ℂ) = (b z : ℂ)⁻¹
    simp
  · have h : ∀ z : B, y ≠ (z:G) := fun z he => hy (he ▸ z.prop)
    simp [extendFun, hy, h]

private theorem inner_ind_pair {G : Type*} [Group G] [Fintype G] (A B : Subgroup G)
    (a : LinearChar A) (b : LinearChar B) :
    (Nat.card A : ℂ) * (Nat.card B : ℂ) *
        charInner (indChar A a.toFunC) (indChar B b.toFunC) =
      ∑ x : G, ∑ z : A × B, if (z.1:G) * x = x * (z.2:G) then pairWeight a b z else 0 := by
  classical
  rw [inner_ind_left _ _ _ (ind_conj B b.toFunC)]
  have h (s : A) : indChar B b.toFunC (s:G)⁻¹ =
      (Nat.card B : ℂ)⁻¹ * ∑ x : G, ∑ t : B,
        if (s:G)*x = x*(t:G) then (b t : ℂ)⁻¹ else 0 := by
    rw [ind_eq_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [show x⁻¹*(s:G)⁻¹*x = (x⁻¹*(s:G)*x)⁻¹ by group, extend_inv_sum]
    simp only [mul_assoc, inv_mul_eq_iff_eq_mul]
  simp_rw [h, ← mul_assoc, mul_comm (a.toFunC _) (Nat.card B : ℂ)⁻¹, mul_assoc, Finset.mul_sum]
  simp_rw [← Finset.mul_sum]
  have hA : (Nat.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hB : (Nat.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  simp [pairWeight, LinearChar.toFunC, div_eq_inv_mul]

private theorem stabilizer_trivial_transport {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (w : Γ →* ℂ) (x y : X) (hy : y ∈ MulAction.orbit Γ x)
    (hx : ∀ h : MulAction.stabilizer Γ x, w h = 1) :
    ∀ h : MulAction.stabilizer Γ y, w h = 1 := by
  obtain ⟨g,rfl⟩ := hy
  rintro ⟨h,hm⟩
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj] at hm
  obtain ⟨t,ht,he⟩ := hm
  have he' : (h : Γ) = g*t*g⁻¹ := he.symm
  change w h = 1
  rw [he', map_mul, map_mul, show w t = 1 from hx ⟨t,ht⟩, mul_one, ← map_mul, mul_inv_cancel, map_one]

/-- The injective character of the additive exponent group selected by a primitive root. -/
def rootEncoding {n : ℕ} (hn : n ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    Multiplicative (ZMod n) →* ℂˣ :=
  (Subgroup.zpowers (hζ.isUnit hn).unit).subtype.comp
    (hζ.isUnit_unit hn).zmodEquivZPowers.toMultiplicativeLeft.toMonoidHom

private theorem rootEncoding_injective {n : ℕ} (hn : n ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    Function.Injective (rootEncoding hn hζ) :=
  Subtype.val_injective.comp (hζ.isUnit_unit hn).zmodEquivZPowers.toMultiplicativeLeft.injective

/-- Mackey's inner product of two cyclic-source characters counts the compatible double cosets. -/
theorem doubleCosetMatrix_eq_charInner {G : Type*} [Group G] [Finite G] {p : ℕ}
    (P : Sylow p G) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Monoid.exponent P))
    (i j : DoubleCosetIdx P) :
    let enc := rootEncoding (Monoid.exponent_ne_zero_of_finite (G := P)) hζ
    charInner (indChar i.subgroup (LinearChar.toFunC (enc.comp i.hom)))
      (indChar j.subgroup (LinearChar.toFunC (enc.comp j.hom))) = (doubleCosetMatrix P i j : ℂ) := by
  classical
  let := Fintype.ofFinite G
  dsimp only
  let A := i.subgroup
  let B := j.subgroup
  let π := DoubleCoset.mk A B
  let enc := rootEncoding (Monoid.exponent_ne_zero_of_finite (G := P)) hζ
  let a := enc.comp i.hom
  let b := enc.comp j.hom
  let w := pairWeight a b
  let := doubleAction A B
  have act (h : A × B) (x : G) :
      h ∈ MulAction.stabilizer (A × B) x ↔ (h.1:G)*x = x*(h.2:G) := by
    change _ * _ * _⁻¹ = _ ↔ _
    exact mul_inv_eq_iff_eq_mul
  have horb (x y : G) : π x = π y ↔ y ∈ MulAction.orbit (A × B) x := by
    rw [DoubleCoset.eq, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨l,hl,r,hr,rfl⟩
      exact ⟨(⟨l,hl⟩, ⟨r⁻¹,B.inv_mem hr⟩), by change _ * _ * (r⁻¹)⁻¹ = _; rw [inv_inv]⟩
    · rintro ⟨⟨l,r⟩,rfl⟩
      exact ⟨l,l.prop,(r:G)⁻¹,B.inv_mem r.prop,rfl⟩
  have hw (l : A) (r : B) : w (l,r) = 1 ↔ i.hom l = j.hom r := by
    change (↑(enc (i.hom l)) : ℂ) * (↑(enc (j.hom r)) : ℂ)⁻¹ = 1 ↔ _
    rw [← div_eq_mul_inv, div_eq_one_iff_eq (Units.ne_zero _), Units.val_inj]
    exact (rootEncoding_injective _ hζ).eq_iff
  have hcompat (x : G) : DoubleCosetCompat i j x ↔
      ∀ h : MulAction.stabilizer (A × B) x, w h = 1 := by
    constructor
    · intro h ⟨⟨l,r⟩,hr⟩
      have he := (act (l,r) x).mp hr
      have hh : x⁻¹*(l:G)*x = (r:G) := by rw [mul_assoc, he, inv_mul_cancel_left]
      apply (hw l r).mpr
      exact (h l l.prop (hh ▸ r.prop)).trans (congrArg j.hom (Subtype.ext hh))
    · intro h l hl hr
      let r : B := ⟨x⁻¹*l*x,hr⟩
      let s : A := ⟨l,hl⟩
      have hh : (s,r) ∈ MulAction.stabilizer (A × B) x :=
        (act _ _).mpr (by change l*x = x*(x⁻¹*l*x); group)
      exact (hw s r).mp (h ⟨_,hh⟩)
  have hg (x : G) : DoubleCosetClassCompat i j (π x) ↔
      ∀ h : MulAction.stabilizer (A × B) x, w h = 1 := by
    constructor
    · rintro ⟨y,hy,h⟩
      exact stabilizer_trivial_transport w y x ((horb y x).mp hy) ((hcompat y).mp h)
    · intro h
      exact ⟨x,rfl,(hcompat x).mpr h⟩
  have : Finite (DoubleCoset.Quotient (A : Set G) (B : Set G)) := Quotient.finite _
  let := Fintype.ofFinite (DoubleCoset.Quotient (A : Set G) (B : Set G))
  have hc := weighted_orbit_sum π (fun d => ⟨d.out,DoubleCoset.out_eq' d⟩) horb w
    (DoubleCosetClassCompat i j) hg
  have ht := inner_ind_pair A B a b
  have hs (x : G) : (∑ z : A × B, if (z.1:G)*x = x*(z.2:G) then w z else 0) =
      ∑ h : MulAction.stabilizer (A × B) x, w h := by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ MulAction.stabilizer (A × B) x)]
    simp only [← act, Subtype.property, ite_true]
    exact add_eq_left.mpr (Finset.sum_eq_zero (fun z _ => ite_eq_right z.prop))
  change _ = ∑ x : G, ∑ z : A × B, if (z.1:G)*x = x*(z.2:G) then w z else 0 at ht
  simp_rw [hs] at ht
  have hAB : (Nat.card A : ℂ) * (Nat.card B : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply mul_left_cancel₀ hAB
  convert ht.trans hc using 1
  simp [doubleCosetMatrix, ← Nat.card_eq_fintype_card, A, B]

end Counting

end Rukolaine.Proofs
