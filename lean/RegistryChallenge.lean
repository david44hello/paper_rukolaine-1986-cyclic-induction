module

/-
Palomar Registry Standalone Challenge — Solution of Rukolaine's (1986) Cyclic Induction Problem

Standalone Mathlib-only statement module comparing 25 unconditional CFSG-free declarations
(Theorems 1.1, 1.2, and 3.6, Propositions 3.1 and 3.3–3.5, Lemmas 2.1–2.7, 3.2, 4.1(2), and
5.1(3), and Section 1 foundational claims). Theorem proofs are intentionally left open for
`lake comparator` against `RegistrySolution`.

Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Character

set_option backward.proofsInPublic true

@[expose] public section

noncomputable section

namespace RukolaineRegistry

open scoped MatrixGroups Classical Matrix

/-! ## Core Character Ring, Cyclic Induction, Property `(R)`, Condition `(F)`, and Local Criteria -/

def IsActualChar (G : Type*) [Group G] (χ : G → ℂ) : Prop :=
  ∃ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)), χ = ρ.character

def IsIrredChar (G : Type*) [Group G] (χ : G → ℂ) : Prop :=
  ∃ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)),
    Representation.IsIrreducible ρ ∧ χ = ρ.character

def charRing (G : Type*) [Group G] : AddSubgroup (G → ℂ) :=
  AddSubgroup.closure {χ | IsActualChar G χ}

abbrev trivChar (G : Type*) [Group G] : G → ℂ := (1 : G → ℂ)

def charInner {G : Type*} [Group G] [Finite G] (χ ψ : G → ℂ) : ℂ :=
  letI : Fintype G := Fintype.ofFinite G
  (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ g * ψ g⁻¹

def resChar {G : Type*} [Group G] (H : Subgroup G) (χ : G → ℂ) : H → ℂ :=
  fun h => χ h.1

def indChar {G : Type*} [Group G] [Finite G] (H : Subgroup G) (ψ : H → ℂ) (g : G) : ℂ :=
  letI : Fintype G := Fintype.ofFinite G
  (Nat.card H : ℂ)⁻¹ *
    ∑ x : G, if h : x⁻¹ * g * x ∈ H then ψ ⟨x⁻¹ * g * x, h⟩ else 0

abbrev LinearChar (H : Type*) [Group H] := H →* ℂˣ

def LinearChar.toFunC {H : Type*} [Group H] (μ : LinearChar H) : H → ℂ :=
  fun h => (μ h : ℂ)

def cyclicIndSubgroup (G : Type*) [Group G] [Finite G] : AddSubgroup (G → ℂ) :=
  AddSubgroup.closure
    {χ | ∃ (C : Subgroup G) (_ : IsCyclic C) (μ : LinearChar C),
      χ = indChar C μ.toFunC}

def HasPropertyR (G : Type*) [Group G] [Finite G] : Prop :=
  ∀ χ ∈ charRing G, ∃ c : ℤ, χ - (c : ℂ) • trivChar G ∈ cyclicIndSubgroup G

def HasLocalPropertyR (G : Type*) [Group G] [Finite G] (p : ℕ) : Prop :=
  ∀ χ ∈ charRing G, ∃ (c : ℤ) (α : G → ℂ), α ∈ cyclicIndSubgroup G ∧
    ∃ (β : G → ℂ), β ∈ charRing G ∧ χ = (c : ℂ) • trivChar G + α + (p : ℂ) • β

def HasLocalFullCyclicInd (G : Type*) [Group G] [Finite G] (p : ℕ) : Prop :=
  ∀ χ ∈ charRing G, ∃ (α : G → ℂ), α ∈ cyclicIndSubgroup G ∧
    ∃ (β : G → ℂ), β ∈ charRing G ∧ χ = α + (p : ℂ) • β

def HasConditionF (G : Type*) [Group G] [Finite G] : Prop :=
  ∀ H : Subgroup G, Group.IsNilpotent H →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Nat.card H ∧ q ∣ Nat.card H) →
    IsCyclic H

def HasLocalConditionF (G : Type*) [Group G] [Finite G] (p : ℕ) : Prop :=
  ∀ g : G, g ≠ 1 → Nat.Coprime (orderOf g) p →
    ∀ Q : Sylow p (Subgroup.centralizer ({g} : Set G)), IsCyclic Q

def NoForbiddenMixedSubgroup (G : Type*) [Group G] [Finite G] : Prop :=
  (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    ¬ ∃ H : Subgroup G, Nonempty (H ≃* Multiplicative (ZMod q × ZMod p × ZMod p))) ∧
  (∀ q : ℕ, q.Prime → q ≠ 2 →
    ¬ ∃ H : Subgroup G, Nonempty (H ≃* Multiplicative (ZMod q) × QuaternionGroup 2))

def IsThinGroup (G : Type*) [Group G] [Finite G] : Prop :=
  ∀ (Q : Subgroup G), IsPGroup 2 Q → Q ≠ ⊥ →
    ∀ (r : ℕ), r.Prime → r ≠ 2 →
      ∀ R : Sylow r (Subgroup.normalizer (Q : Set G)), IsCyclic R

def IsPElement {G : Type*} [Group G] (p : ℕ) (g : G) : Prop :=
  ∃ k : ℕ, orderOf g = p ^ k

def numPClasses (G : Type*) [Group G] [Finite G] (p : ℕ) : ℕ :=
  Nat.card {c : ConjClasses G // ∀ g ∈ c.carrier, IsPElement p g}

def fusionLattice {G : Type*} [Group G] [Finite G] {p : ℕ} (P : Sylow p G) :
    AddSubgroup (P → ℂ) where
  carrier := {θ ∈ charRing P | ∀ (x y : P) (g : G), g * x.1 * g⁻¹ = y.1 → θ x = θ y}
  add_mem' := by
    rintro a b ⟨ha, haC⟩ ⟨hb, hbC⟩
    exact ⟨add_mem ha hb, fun x y g h => by simp [haC x y g h, hbC x y g h]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ _ => rfl⟩
  neg_mem' := by
    rintro a ⟨ha, haC⟩
    exact ⟨neg_mem ha, fun x y g h => by simp [haC x y g h]⟩

def HasFusionCondition {G : Type*} [Group G] [Finite G] {p : ℕ} (P : Sylow p G) : Prop :=
  ∀ θ ∈ fusionLattice P, ∃ (c : ℤ) (α : P → ℂ), α ∈ cyclicIndSubgroup P ∧
    ∃ (β : P → ℂ), β ∈ charRing P ∧ θ = (c : ℂ) • trivChar P + α + (p : ℂ) • β

def MaxCyclicSubgroup {G : Type*} [Group G] [Finite G] {p : ℕ} (P : Sylow p G) : Type _ :=
  {C : Subgroup G // C ≤ P ∧ IsCyclic C ∧
    ∀ D : Subgroup G, C ≤ D → D ≤ P → IsCyclic D → C = D}

def maxCyclicConjSetoid {G : Type*} [Group G] [Finite G] {p : ℕ} (P : Sylow p G) :
    Setoid (MaxCyclicSubgroup P) where
  r A B := ∃ g : G, A.1.map (MulAut.conj g).toMonoidHom = B.1
  iseqv := ⟨
    fun A => ⟨1, by
      have h1 : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by ext x; simp
      rw [h1, Subgroup.map_id]⟩,
    by
      rintro A B ⟨g, h⟩
      refine ⟨g⁻¹, ?_⟩
      rw [← h, Subgroup.map_map]
      have hid : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
          MonoidHom.id G := by ext x; simp [MulAut.conj_apply, mul_assoc]
      rw [hid, Subgroup.map_id],
    by
      rintro A B C ⟨g₁, h₁⟩ ⟨g₂, h₂⟩
      refine ⟨g₂ * g₁, ?_⟩
      rw [← h₂, ← h₁, Subgroup.map_map]
      congr 1; ext x; simp [MulAut.conj_apply, mul_assoc]⟩

abbrev MaxCyclicConjClass {G : Type*} [Group G] [Finite G] {p : ℕ} (P : Sylow p G) : Type _ :=
  Quotient (maxCyclicConjSetoid P)

def MaxCyclicConjClass.rep {G : Type*} [Group G] [Finite G] {p : ℕ} {P : Sylow p G}
    (c : MaxCyclicConjClass P) : Subgroup G :=
  c.out.1

inductive DoubleCosetIdx {G : Type*} [Group G] [Finite G] {p : ℕ} (P : Sylow p G) : Type _
  | sylow : DoubleCosetIdx P
  | cyclic (c : MaxCyclicConjClass P)
      (u : (c.rep : Subgroup G) →* Multiplicative (ZMod (Monoid.exponent P))) :
      DoubleCosetIdx P

instance {G : Type*} [Group G] [Finite G] {p : ℕ} (P : Sylow p G) : Finite (DoubleCosetIdx P) := by
  have : NeZero (Monoid.exponent P) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : Finite (MaxCyclicSubgroup P) := Subtype.finite
  have : Finite (MaxCyclicConjClass P) := Quotient.finite _
  have : ∀ c : MaxCyclicConjClass P,
      Finite ((c.rep : Subgroup G) →* Multiplicative (ZMod (Monoid.exponent P))) := fun c =>
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let e : DoubleCosetIdx P ≃
      Unit ⊕ Σ c : MaxCyclicConjClass P,
        ((c.rep : Subgroup G) →* Multiplicative (ZMod (Monoid.exponent P))) :=
    { toFun := DoubleCosetIdx.rec (Sum.inl ()) (fun c u => Sum.inr ⟨c, u⟩)
      invFun := Sum.elim (fun _ => .sylow) (fun x => .cyclic x.1 x.2)
      left_inv := fun i => DoubleCosetIdx.casesOn i rfl (fun _ _ => rfl)
      right_inv := fun i => Sum.casesOn i (fun _ => rfl) (fun x => Sigma.casesOn x (fun _ _ => rfl)) }
  exact Finite.of_equiv _ e.symm

instance {G : Type*} [Group G] [Finite G] {p : ℕ} (P : Sylow p G) : Fintype (DoubleCosetIdx P) :=
  Fintype.ofFinite _

def DoubleCosetIdx.subgroup {G : Type*} [Group G] [Finite G] {p : ℕ} {P : Sylow p G} :
    DoubleCosetIdx P → Subgroup G
  | .sylow => (P : Subgroup G)
  | .cyclic c _ => c.rep

def DoubleCosetIdx.hom {G : Type*} [Group G] [Finite G] {p : ℕ} {P : Sylow p G} :
    (i : DoubleCosetIdx P) → i.subgroup →* Multiplicative (ZMod (Monoid.exponent P))
  | .sylow => 1
  | .cyclic _ u => u

def DoubleCosetCompat {G : Type*} [Group G] [Finite G] {p : ℕ} {P : Sylow p G}
    (i j : DoubleCosetIdx P) (x : G) : Prop :=
  ∀ h : G, (hA : h ∈ i.subgroup) → (hB : x⁻¹ * h * x ∈ j.subgroup) →
    i.hom ⟨h, hA⟩ = j.hom ⟨x⁻¹ * h * x, hB⟩

def DoubleCosetClassCompat {G : Type*} [Group G] [Finite G] {p : ℕ} {P : Sylow p G}
    (i j : DoubleCosetIdx P)
    (d : DoubleCoset.Quotient (i.subgroup : Set G) (j.subgroup : Set G)) : Prop :=
  ∃ x : G, DoubleCoset.mk i.subgroup j.subgroup x = d ∧ DoubleCosetCompat i j x

def doubleCosetMatrix {G : Type*} [Group G] [Finite G] {p : ℕ} (P : Sylow p G) :
    Matrix (DoubleCosetIdx P) (DoubleCosetIdx P) ℤ :=
  fun i j =>
    (Nat.card {d : DoubleCoset.Quotient (i.subgroup : Set G) (j.subgroup : Set G) //
      DoubleCosetClassCompat i j d} : ℤ)

def HasDoubleCosetRankCondition {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) : Prop :=
  (doubleCosetMatrix P |>.map (Int.cast : ℤ → ZMod p)).rank = numPClasses G p

def maxCyclicOrder (G : Type*) [Group G] [Finite G] (p : ℕ) (x : G) : ℕ :=
  sSup {n : ℕ | ∃ (C : Subgroup G) (g : G),
    IsPGroup p C ∧ IsCyclic C ∧ g * x * g⁻¹ ∈ C ∧ Nat.card C = n}

def pPart (p n : ℕ) : ℕ := p ^ (n.factorization p)

def genRank (p : ℕ) (P : Type*) [Group P] [Finite P] : ℕ :=
  (Nat.card (P ⧸ frattini P)).factorization p

/-! ## Concrete Solvable Models and Radical/Core Subgroups -/

instance instFiniteSemidirectProduct {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    [Finite N] [Finite G] : Finite (N ⋊[φ] G) :=
  Finite.of_equiv (N × G)
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun x => (x.left, x.right),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

def sdFactor (n : ℕ) : ZMod (2 ^ (n - 1)) :=
  ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) - 1

def sdAuto (n : ℕ) (hn : 4 ≤ n) : MulAut (Multiplicative (ZMod (2 ^ (n - 1)))) :=
  have hsq : sdFactor n * sdFactor n = 1 := by
    unfold sdFactor
    have h1 : (2 ^ (n - 2) : ℕ) * (2 ^ (n - 2) : ℕ) = 2 ^ (n - 1) * 2 ^ (n - 3) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h2 : 2 * (2 ^ (n - 2) : ℕ) = 2 ^ (n - 1) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    have hz1 : (((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) *
        ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1)))) = 0 := by
      rw [← Nat.cast_mul, h1, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hz2 : (2 : ZMod (2 ^ (n - 1))) * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) = 0 := by
      change ((2 : ℕ) : ZMod (2 ^ (n - 1))) * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) = 0
      rw [← Nat.cast_mul, h2, ZMod.natCast_self]
    calc (((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) - 1) *
          (((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) - 1)
        = ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) -
          2 * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) + 1 := by ring
      _ = 0 - 0 + 1 := by rw [hz1, hz2]
      _ = 1 := by ring
  { toFun := fun x => Multiplicative.ofAdd (sdFactor n * Multiplicative.toAdd x)
    invFun := fun x => Multiplicative.ofAdd (sdFactor n * Multiplicative.toAdd x)
    left_inv := fun x => by simp only [toAdd_ofAdd, ← mul_assoc, hsq, one_mul, ofAdd_toAdd]
    right_inv := fun x => by simp only [toAdd_ofAdd, ← mul_assoc, hsq, one_mul, ofAdd_toAdd]
    map_mul' := fun x y => by simp only [toAdd_mul, mul_add, ofAdd_add] }

def sdAction (n : ℕ) (hn : 4 ≤ n) :
    Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod (2 ^ (n - 1)))) where
  toFun g := (sdAuto n hn) ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' x y := by
    have hsq : sdAuto n hn ^ 2 = 1 := by
      rw [sq]; ext a
      exact (sdAuto n hn).left_inv a
    simp only [toAdd_mul, ZMod.val_add]
    rw [← pow_add]
    have hmod := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 2
    conv_rhs => rw [← hmod, pow_add, pow_mul, hsq, one_pow, one_mul]

abbrev SemidihedralGroup (n : ℕ) (hn : 4 ≤ n) : Type :=
  Multiplicative (ZMod (2 ^ (n - 1))) ⋊[sdAction n hn] Multiplicative (ZMod 2)

structure Heis3 (p : ℕ) where
  v : Fin 2 → ZMod p
  z : ZMod p

def sympForm {p : ℕ} (u v : Fin 2 → ZMod p) : ZMod p := u 0 * v 1 - u 1 * v 0

instance (p : ℕ) : Group (Heis3 p) where
  mul a b := ⟨a.v + b.v, a.z + b.z + (2 : ZMod p)⁻¹ * sympForm a.v b.v⟩
  one := ⟨0, 0⟩
  inv a := ⟨-a.v, -a.z⟩
  mul_assoc a b c := by
    change Heis3.mk (a.v + b.v + c.v)
        (a.z + b.z + (2 : ZMod p)⁻¹ * sympForm a.v b.v + c.z +
          (2 : ZMod p)⁻¹ * sympForm (a.v + b.v) c.v) =
      Heis3.mk (a.v + (b.v + c.v))
        (a.z + (b.z + c.z + (2 : ZMod p)⁻¹ * sympForm b.v c.v) +
          (2 : ZMod p)⁻¹ * sympForm a.v (b.v + c.v))
    congr 1
    · exact add_assoc a.v b.v c.v
    · simp only [Pi.add_apply, sympForm]; ring
  one_mul a := by
    cases a with | mk v z =>
    change Heis3.mk (0 + v) (0 + z + (2 : ZMod p)⁻¹ * sympForm 0 v) = Heis3.mk v z
    congr 1
    · exact zero_add v
    · simp only [Pi.zero_apply, sympForm, zero_mul, sub_self, mul_zero, zero_add, add_zero]
  mul_one a := by
    cases a with | mk v z =>
    change Heis3.mk (v + 0) (z + 0 + (2 : ZMod p)⁻¹ * sympForm v 0) = Heis3.mk v z
    congr 1
    · exact add_zero v
    · simp only [Pi.zero_apply, sympForm, mul_zero, sub_self, add_zero]
  inv_mul_cancel a := by
    cases a with | mk v z =>
    change Heis3.mk (-v + v) (-z + z + (2 : ZMod p)⁻¹ * sympForm (-v) v) = Heis3.mk 0 0
    congr 1
    · exact neg_add_cancel v
    · simp only [Pi.neg_apply, sympForm]; ring

instance (p : ℕ) [NeZero p] : Fintype (Heis3 p) :=
  Fintype.ofEquiv ((Fin 2 → ZMod p) × ZMod p)
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => (x.v, x.z),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

def gl2ActionHeis3 (p : ℕ) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod p) →* MulAut (Heis3 p) where
  toFun A :=
    { toFun := fun x => ⟨A.1.mulVec x.v, A.1.det * x.z⟩
      invFun := fun x => ⟨(A⁻¹).1.mulVec x.v, (A⁻¹).1.det * x.z⟩
      left_inv := fun x => by
        cases x with | mk v z =>
        have hdet : (A⁻¹).1.det * A.1.det = 1 := by
          rw [← Matrix.det_mul]; change (A⁻¹ * A).1.det = 1; rw [inv_mul_cancel]; exact Matrix.det_one
        change Heis3.mk ((A⁻¹).1.mulVec (A.1.mulVec v)) ((A⁻¹).1.det * (A.1.det * z)) = Heis3.mk v z
        congr 1
        · rw [Matrix.mulVec_mulVec]; change (A⁻¹ * A).1.mulVec v = v; rw [inv_mul_cancel]; exact Matrix.one_mulVec v
        · rw [← mul_assoc, hdet, one_mul]
      right_inv := fun x => by
        cases x with | mk v z =>
        have hdet : A.1.det * (A⁻¹).1.det = 1 := by
          rw [← Matrix.det_mul]; change (A * A⁻¹).1.det = 1; rw [mul_inv_cancel]; exact Matrix.det_one
        change Heis3.mk (A.1.mulVec ((A⁻¹).1.mulVec v)) (A.1.det * ((A⁻¹).1.det * z)) = Heis3.mk v z
        congr 1
        · rw [Matrix.mulVec_mulVec]; change (A * A⁻¹).1.mulVec v = v; rw [mul_inv_cancel]; exact Matrix.one_mulVec v
        · rw [← mul_assoc, hdet, one_mul]
      map_mul' := fun x y => by
        change Heis3.mk (A.1.mulVec (x.v + y.v))
          (A.1.det * (x.z + y.z + (2 : ZMod p)⁻¹ * sympForm x.v y.v)) =
          Heis3.mk (A.1.mulVec x.v + A.1.mulVec y.v)
          (A.1.det * x.z + A.1.det * y.z + (2 : ZMod p)⁻¹ * sympForm (A.1.mulVec x.v) (A.1.mulVec y.v))
        congr 1
        · exact Matrix.mulVec_add A.1 x.v y.v
        · have hsymp : sympForm (A.1.mulVec x.v) (A.1.mulVec y.v) = A.1.det * sympForm x.v y.v := by
            simp only [sympForm, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
          rw [hsymp]; ring }
  map_one' := MulEquiv.ext fun x => by
    cases x with | mk v z =>
    change Heis3.mk ((1 : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)
      ((1 : Matrix (Fin 2) (Fin 2) (ZMod p)).det * z) = Heis3.mk v z
    congr 1
    · exact Matrix.one_mulVec v
    · rw [Matrix.det_one, one_mul]
  map_mul' A B := MulEquiv.ext fun x => by
    cases x with | mk v z =>
    change Heis3.mk ((A.1 * B.1).mulVec v) ((A.1 * B.1).det * z) =
      Heis3.mk (A.1.mulVec (B.1.mulVec v)) (A.1.det * (B.1.det * z))
    congr 1
    · exact (Matrix.mulVec_mulVec v A.1 B.1).symm
    · rw [Matrix.det_mul, mul_assoc]

def gl2VecAction (p : ℕ) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod p) →* MulAut (Multiplicative (Fin 2 → ZMod p)) where
  toFun A :=
    { toFun := fun x => Multiplicative.ofAdd (A.1.mulVec (Multiplicative.toAdd x))
      invFun := fun x => Multiplicative.ofAdd ((A⁻¹).1.mulVec (Multiplicative.toAdd x))
      left_inv := fun x => by simp [Matrix.mulVec_mulVec]
      right_inv := fun x => by simp [Matrix.mulVec_mulVec]
      map_mul' := fun x y => by simp [Matrix.mulVec_add, ofAdd_add] }
  map_one' := by ext x i; simp
  map_mul' A B := by ext x i; simp [Matrix.mulVec_mulVec]

abbrev AGL2_3 : Type :=
  Multiplicative (Fin 2 → ZMod 3) ⋊[gl2VecAction 3] Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)

def gl2ToPGL2Sq (p : ℕ) [Fact p.Prime] :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod p) →* PGL(2, GaloisField p 2) :=
  Matrix.ProjGenLinGroup.mk.comp
    (Units.map (RingHom.mapMatrix (algebraMap (ZMod p) (GaloisField p 2))).toMonoidHom)

def TwoMinusPGL2 (p : ℕ) [Fact p.Prime] : Subgroup (SL(2, GaloisField p 2)) :=
  Subgroup.comap (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := GaloisField p 2))
    (Subgroup.map (gl2ToPGL2Sq p) ⊤)

def galoisFrobEquiv (p f : ℕ) [Fact p.Prime] : GaloisField p f ≃+* GaloisField p f :=
  RingEquiv.ofBijective (frobenius (GaloisField p f) p)
    ⟨(frobenius (GaloisField p f) p).injective,
     Finite.injective_iff_surjective.mp (frobenius (GaloisField p f) p).injective⟩

def fittingSubgroup (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}

def corePSubgroup (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ IsPGroup p N}

def corePPrimeSubgroup (G : Type*) [Group G] [Finite G] (p : ℕ) : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Nat.Coprime (Nat.card N) p}

instance corePSubgroup_normal (G : Type*) [Group G] (p : ℕ) : (corePSubgroup G p).Normal where
  conj_mem _x hx g :=
    (sSup_le fun _N hN y hy => le_sSup hN (hN.1.conj_mem y hy g) :
      corePSubgroup G p ≤ (corePSubgroup G p).comap (MulAut.conj g).toMonoidHom) hx

instance corePPrimeSubgroup_normal (G : Type*) [Group G] [Finite G] (p : ℕ) :
    (corePPrimeSubgroup G p).Normal where
  conj_mem _x hx g :=
    (sSup_le fun _N hN y hy => le_sSup hN (hN.1.conj_mem y hy g) :
      corePPrimeSubgroup G p ≤ (corePPrimeSubgroup G p).comap (MulAut.conj g).toMonoidHom) hx

def IsMinimalNormal {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N

/-! ## Solvable Classification Definitions (Theorem 1.2, Table 2, Theorem 3.6) -/

def conjInSubgroup {G : Type*} [Group G] (P : Subgroup G)
    (g : Subgroup.normalizer (P : Set G)) (x : P) : P :=
  ⟨g.1 * x.1 * g.1⁻¹, (Subgroup.mem_normalizer_iff.mp g.2 x.1).mp x.2⟩

def ActionPuncturedLineStable (p : ℕ) {A H : Type*} [Group A] [Group H]
    (φ : H →* MulAut A) : Prop :=
  ∀ (μ : LinearChar A), μ ≠ 1 → ∀ k : (ZMod p)ˣ,
    ∃ h : H, (fun x : A => μ (φ h x)) = fun x : A => (μ x) ^ k.val.val

def ActionTransitiveOnPuncturedDual {A H : Type*} [Group A] [Group H]
    (φ : H →* MulAut A) : Prop :=
  ∀ (μ₁ μ₂ : LinearChar A), μ₁ ≠ 1 → μ₂ ≠ 1 → ∃ h : H, (fun x : A => μ₁ (φ h x)) = μ₂

def normalizerConjAction {G : Type*} [Group G] (P : Subgroup G) :
    Subgroup.normalizer (P : Set G) →* MulAut P where
  toFun g :=
    { toFun := conjInSubgroup P g, invFun := conjInSubgroup P g⁻¹,
      left_inv := fun x => Subtype.ext (by
        simp only [conjInSubgroup, Subgroup.coe_inv, inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left])
      right_inv := fun x => Subtype.ext (by
        simp only [conjInSubgroup, Subgroup.coe_inv, inv_inv, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left])
      map_mul' := fun x y => Subtype.ext (by
        simp only [conjInSubgroup, Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left]) }
  map_one' := MulEquiv.ext fun x => Subtype.ext (by
    change (1 : G) * x.1 * (1 : G)⁻¹ = x.1
    simp only [inv_one, one_mul, mul_one])
  map_mul' g₁ g₂ := MulEquiv.ext fun x => Subtype.ext (by
    change (g₁.1 * g₂.1) * x.1 * (g₁.1 * g₂.1)⁻¹ = g₁.1 * (g₂.1 * x.1 * g₂.1⁻¹) * g₁.1⁻¹
    simp only [mul_inv_rev, mul_assoc])

def actionOnAbelianization {P H : Type*} [Group P] [Group H] (φ : H →* MulAut P) :
    H →* MulAut (Abelianization P) where
  toFun h :=
    { toFun := Abelianization.map (φ h).toMonoidHom
      invFun := Abelianization.map (φ h⁻¹).toMonoidHom
      left_inv := fun x => by
        have hcomp : (Abelianization.map (φ h⁻¹).toMonoidHom).comp
            (Abelianization.map (φ h).toMonoidHom) = MonoidHom.id _ := by
          apply Abelianization.hom_ext; ext a; simp
        exact congr_arg (fun f : Abelianization P →* Abelianization P => f x) hcomp
      right_inv := fun x => by
        have hcomp : (Abelianization.map (φ h).toMonoidHom).comp
            (Abelianization.map (φ h⁻¹).toMonoidHom) = MonoidHom.id _ := by
          apply Abelianization.hom_ext; ext a; simp
        exact congr_arg (fun f : Abelianization P →* Abelianization P => f x) hcomp
      map_mul' := fun x y => map_mul _ x y }
  map_one' := by
    ext x
    have : Abelianization.map (φ 1).toMonoidHom = MonoidHom.id _ := by
      apply Abelianization.hom_ext; ext a; simp
    exact congr_arg (fun f : Abelianization P →* Abelianization P => f x) this
  map_mul' h₁ h₂ := by
    ext x
    have : Abelianization.map (φ (h₁ * h₂)).toMonoidHom =
        (Abelianization.map (φ h₁).toMonoidHom).comp (Abelianization.map (φ h₂).toMonoidHom) := by
      apply Abelianization.hom_ext; ext a; simp
    exact congr_arg (fun f : Abelianization P →* Abelianization P => f x) this

def ActionDetSurjective (p : ℕ) {P H : Type*} [Group P] [Group H] (φ : H →* MulAut P) : Prop :=
  ∀ k : (ZMod p)ˣ, ∃ h : H, ∀ z : P, z ∈ Subgroup.center P → φ h z = z ^ k.val.val

def InTableForAction (p : ℕ) {P H : Type*} [Group P] [Finite P] [Group H]
    (φ : H →* MulAut P) : Prop :=
  IsCyclic P ∨
  (Nonempty (P ≃* Multiplicative (Fin 2 → ZMod p)) ∧ ActionPuncturedLineStable p φ) ∨
  (∃ f : ℕ, 3 ≤ f ∧ Nonempty (P ≃* Multiplicative (Fin f → ZMod p)) ∧
    ActionTransitiveOnPuncturedDual φ) ∨
  (p = 2 ∧
    ((∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* DihedralGroup (2 ^ (n - 1)))) ∨
     (∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
     (∃ (n : ℕ) (hn : 4 ≤ n), Nonempty (P ≃* SemidihedralGroup n hn)))) ∨
  (p.Prime ∧ p ≠ 2 ∧ Nonempty (P ≃* Heis3 p) ∧
    ActionPuncturedLineStable p (actionOnAbelianization φ) ∧
    ActionDetSurjective p φ)

def InSolvableSylowTable {G : Type*} [Group G] [Finite G] (p : ℕ) (P : Sylow p G) : Prop :=
  InTableForAction p (normalizerConjAction (P : Subgroup G))

def fixedSubgroup {P H : Type*} [Group P] [Group H] (φ : H →* MulAut P) (h : H) : Subgroup P where
  carrier := {x : P | φ h x = x}
  one_mem' := map_one (φ h)
  mul_mem' {a b} ha hb := by show φ h (a * b) = a * b; rw [map_mul, ha, hb]
  inv_mem' {a} ha := by show φ h a⁻¹ = a⁻¹; rw [map_inv, ha]

def stabilizerSubgroup {P H : Type*} [Group P] [Group H] (φ : H →* MulAut P) (x : P) : Subgroup H where
  carrier := {h : H | φ h x = x}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by show φ (a * b) x = x; rw [map_mul, MulAut.mul_apply, hb, ha]
  inv_mem' {a} ha := by
    show φ a⁻¹ x = x
    have := congr_arg (φ a⁻¹) ha.symm
    simpa [← MulAut.mul_apply, ← map_mul] using this

inductive SolvableRukolaineGen : ∀ (G : Type) [Group G] [Finite G], Prop
  | base_triv (G : Type) [Group G] [Finite G] : Nonempty (G ≃* Unit) → SolvableRukolaineGen G
  | base_S4 (G : Type) [Group G] [Finite G] : Nonempty (G ≃* Equiv.Perm (Fin 4)) → SolvableRukolaineGen G
  | base_GL2_3 (G : Type) [Group G] [Finite G] :
      Nonempty (G ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) → SolvableRukolaineGen G
  | base_2mS4 (G : Type) [Group G] [Finite G] : Nonempty (G ≃* TwoMinusPGL2 3) → SolvableRukolaineGen G
  | base_AGL2_3 (G : Type) [Group G] [Finite G] : Nonempty (G ≃* AGL2_3) → SolvableRukolaineGen G
  | semidirect {G P H : Type} [Group G] [Finite G] [Group P] [Finite P] [Group H] [Finite H]
      (p : ℕ) (hp : p.Prime) (φ : H →* MulAut P) (hIso : Nonempty (G ≃* P ⋊[φ] H))
      (hH : SolvableRukolaineGen H) (hCop : ¬ p ∣ Nat.card H)
      (hP_nt : Nontrivial P) (hP_pgroup : IsPGroup p P) (hi : InTableForAction p φ)
      (hii : ∀ h : H, h ≠ 1 → IsCyclic (fixedSubgroup φ h))
      (hiii : ∀ x : P, x ≠ 1 → ∀ q : ℕ, q.Prime →
        ∀ Q : Sylow q (stabilizerSubgroup φ x), IsCyclic Q) :
      SolvableRukolaineGen G

def heisComp3_V4 : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
  Subgroup.closure
    { ⟨Matrix.of ![![(-1 : ZMod 3), 0], ![0, 1]], Matrix.of ![![(-1 : ZMod 3), 0], ![0, 1]], by decide, by decide⟩,
      ⟨Matrix.of ![![(1 : ZMod 3), 0], ![0, -1]], Matrix.of ![![(1 : ZMod 3), 0], ![0, -1]], by decide, by decide⟩ }

def heisComp3_D8 : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
  Subgroup.closure
    { ⟨Matrix.of ![![(-1 : ZMod 3), 0], ![0, 1]], Matrix.of ![![(-1 : ZMod 3), 0], ![0, 1]], by decide, by decide⟩,
      ⟨Matrix.of ![![(0 : ZMod 3), 1], ![1, 0]], Matrix.of ![![(0 : ZMod 3), 1], ![1, 0]], by decide, by decide⟩ }

def heisComp3_C8 : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
  Subgroup.closure
    { ⟨Matrix.of ![![(0 : ZMod 3), 1], ![1, 1]], Matrix.of ![![(-1 : ZMod 3), 1], ![1, 0]], by decide, by decide⟩ }

def galoisSqBasis (p : ℕ) [Fact p.Prime] : Module.Basis (Fin 2) (ZMod p) (GaloisField p 2) :=
  letI : Fintype (GaloisField p 2) := Fintype.ofFinite _
  (Module.finBasis (ZMod p) (GaloisField p 2)).reindex
    (finCongr (by
      have hc : Fintype.card (GaloisField p 2) = p ^ 2 := by
        rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
      have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := GaloisField p 2)
      rw [ZMod.card, hc] at hcard
      exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hcard.symm))

def linearEquivToGL2 (p : ℕ) [Fact p.Prime] (e : GaloisField p 2 ≃ₗ[ZMod p] GaloisField p 2) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  ⟨LinearMap.toMatrix (galoisSqBasis p) (galoisSqBasis p) e.toLinearMap,
   LinearMap.toMatrix (galoisSqBasis p) (galoisSqBasis p) e.symm.toLinearMap,
   by rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id],
   by rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]⟩

def nonsplitTorusHom (p : ℕ) [Fact p.Prime] :
    (GaloisField p 2)ˣ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p) where
  toFun u := linearEquivToGL2 p
    { toFun := fun x => (u : GaloisField p 2) * x
      invFun := fun x => (↑u⁻¹ : GaloisField p 2) * x
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_add' := fun x y => mul_add _ x y
      map_smul' := fun c x => by simp only [Algebra.smul_def, RingHom.id_apply]; ring }
  map_one' := by
    apply Units.ext
    change LinearMap.toMatrix (galoisSqBasis p) (galoisSqBasis p) _ = 1
    rw [← LinearMap.toMatrix_id (v₁ := galoisSqBasis p)]; congr 1; ext x; simp
  map_mul' u v := by
    apply Units.ext
    change LinearMap.toMatrix (galoisSqBasis p) (galoisSqBasis p) _ =
      LinearMap.toMatrix (galoisSqBasis p) (galoisSqBasis p) _ *
      LinearMap.toMatrix (galoisSqBasis p) (galoisSqBasis p) _
    rw [← LinearMap.toMatrix_comp]; congr 1; ext x; simp [mul_assoc]

def nonsplitFrobMat (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  linearEquivToGL2 p
    { (galoisFrobEquiv p 2).toAddEquiv with
      map_smul' := fun c x => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        change galoisFrobEquiv p 2 (algebraMap (ZMod p) (GaloisField p 2) c * x) =
          algebraMap (ZMod p) (GaloisField p 2) c * galoisFrobEquiv p 2 x
        rw [map_mul]; congr 1
        change (algebraMap (ZMod p) (GaloisField p 2) c) ^ p =
          algebraMap (ZMod p) (GaloisField p 2) c
        rw [← map_pow, ZMod.pow_card] }

def SubgroupConjugate {G : Type*} [Group G] (H₁ H₂ : Subgroup G) : Prop :=
  ∃ g : G, H₁.map (MulAut.conj g).toMonoidHom = H₂

def IsAllowedHeisComplement (p : ℕ) [Fact p.Prime]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))) : Prop :=
  (∃ hp3 : p = 3,
    SubgroupConjugate (hp3 ▸ H) heisComp3_V4 ∨
    SubgroupConjugate (hp3 ▸ H) heisComp3_D8 ∨
    SubgroupConjugate (hp3 ▸ H) heisComp3_C8) ∨
  (5 ≤ p ∧ ∃ g : (GaloisField p 2)ˣ,
    Subgroup.zpowers g = ⊤ ∧
    ((∃ d : ℕ, Odd d ∧ d ∣ (p + 1) ∧
        SubgroupConjugate H (Subgroup.zpowers (nonsplitTorusHom p g ^ d))) ∨
     (p % 4 = 1 ∧ ∃ d : ℕ, Even d ∧ d ∣ (p + 1) ∧ d < p + 1 ∧
        SubgroupConjugate H
          (Subgroup.closure {nonsplitTorusHom p g ^ d,
            nonsplitTorusHom p g * nonsplitFrobMat p}))))

/-! ## Statement Helpers for Lemmas 2.4 and 3.2 -/

def inertiaSubgroup {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (θ : N → ℂ) :
    Subgroup G where
  carrier := {g : G | ∀ x : N,
    θ ⟨g⁻¹ * x.1 * g, by
      have := Subgroup.Normal.conj_mem' (inferInstance : N.Normal) x.1 x.2 g
      simpa only [mul_assoc] using this⟩ = θ x}
  one_mem' := fun x => by
    have hx : (⟨(1 : G)⁻¹ * x.1 * 1, by
      have := Subgroup.Normal.conj_mem' (inferInstance : N.Normal) x.1 x.2 1
      simpa only [mul_assoc] using this⟩ : N) = x := Subtype.ext (by simp only [inv_one, one_mul, mul_one])
    exact congrArg θ hx
  mul_mem' := fun {a b} ha hb x => by
    have h1 := ha x
    have h2 := hb ⟨a⁻¹ * x.1 * a, by
      have := Subgroup.Normal.conj_mem' (inferInstance : N.Normal) x.1 x.2 a
      simpa only [mul_assoc] using this⟩
    have hx : (⟨(a * b)⁻¹ * x.1 * (a * b), by
      have := Subgroup.Normal.conj_mem' (inferInstance : N.Normal) x.1 x.2 (a * b)
      simpa only [mul_assoc] using this⟩ : N) =
      ⟨b⁻¹ * (a⁻¹ * x.1 * a) * b, by
        have := Subgroup.Normal.conj_mem' (inferInstance : N.Normal) (a⁻¹ * x.1 * a)
          (by have := Subgroup.Normal.conj_mem' (inferInstance : N.Normal) x.1 x.2 a; simpa only [mul_assoc] using this) b
        simpa only [mul_assoc] using this⟩ := Subtype.ext (by simp only [mul_inv_rev, mul_assoc])
    exact (congrArg θ hx).trans (h2.trans h1)
  inv_mem' := fun {a} ha x => by
    have h1 := ha ⟨a * x.1 * a⁻¹, Subgroup.Normal.conj_mem (inferInstance : N.Normal) x.1 x.2 a⟩
    have hx : (⟨(a⁻¹)⁻¹ * x.1 * a⁻¹, by
      have := Subgroup.Normal.conj_mem' (inferInstance : N.Normal) x.1 x.2 a⁻¹
      simpa only [mul_assoc] using this⟩ : N) =
      ⟨a * x.1 * a⁻¹, Subgroup.Normal.conj_mem (inferInstance : N.Normal) x.1 x.2 a⟩ :=
      Subtype.ext (by simp only [inv_inv])
    have hx2 : (⟨a⁻¹ * (a * x.1 * a⁻¹) * a, by
      have := Subgroup.Normal.conj_mem' (inferInstance : N.Normal) (a * x.1 * a⁻¹)
        (Subgroup.Normal.conj_mem (inferInstance : N.Normal) x.1 x.2 a) a
      simpa only [mul_assoc] using this⟩ : N) = x :=
      Subtype.ext (by simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left])
    rw [hx, ← h1, hx2]

def frattiniCorePMap (X : Type*) [Group X] [Finite X] (p : ℕ) : Subgroup X :=
  (frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype

instance frattiniCorePMap_normal (X : Type*) [Group X] [Finite X] (p : ℕ) :
    (frattiniCorePMap X p).Normal := by
  constructor; intro x hx g; rcases hx with ⟨u, hu, rfl⟩
  let φ : MulAut (corePSubgroup X p) :=
    { toFun := fun n => ⟨g * n.1 * g⁻¹, (corePSubgroup_normal X p).conj_mem n.1 n.2 g⟩
      invFun := fun n => ⟨g⁻¹ * n.1 * g, by
        have := (corePSubgroup_normal X p).conj_mem' n.1 n.2 g; simpa only [mul_assoc] using this⟩
      left_inv := fun n => Subtype.ext (by simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left])
      right_inv := fun n => Subtype.ext (by simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left])
      map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left]) }
  have hchar : (frattini (corePSubgroup X p)).Characteristic := inferInstance
  exact ⟨φ u, (Subgroup.characteristic_iff_map_le.mp hchar) φ ⟨u, hu, rfl⟩, rfl⟩

def quotConjInCorePImage {X : Type*} [Group X] [Finite X] (p : ℕ)
    (g : X ⧸ frattiniCorePMap X p)
    (v : (corePSubgroup X p).map (QuotientGroup.mk' (frattiniCorePMap X p))) :
    (corePSubgroup X p).map (QuotientGroup.mk' (frattiniCorePMap X p)) :=
  ⟨g * v.1 * g⁻¹, by
    rcases v.2 with ⟨n, hn, hv⟩
    induction g using QuotientGroup.induction_on with
    | H x => exact ⟨x * n * x⁻¹, (corePSubgroup_normal X p).conj_mem n hn x, by rw [← hv]; rfl⟩⟩

/-! ## Unconditional CFSG-Free Compared Targets (25 Theorems) -/

theorem cyclicIndSubgroup_ideal {G : Type*} [Group G] [Finite G]
    {χ α : G → ℂ} (hχ : χ ∈ charRing G) (hα : α ∈ cyclicIndSubgroup G) :
    χ * α ∈ cyclicIndSubgroup G := sorry

theorem example_S3_hasPropertyR :
    HasPropertyR (Equiv.Perm (Fin 3)) ∧
    charRing (Equiv.Perm (Fin 3)) = cyclicIndSubgroup (Equiv.Perm (Fin 3)) := sorry

theorem example_C2sq_hasPropertyR :
    HasPropertyR (Multiplicative (Fin 2 → ZMod 2)) ∧
    trivChar (Multiplicative (Fin 2 → ZMod 2)) ∉
      cyclicIndSubgroup (Multiplicative (Fin 2 → ZMod 2)) := sorry

theorem hasConditionF_tfae {G : Type*} [Group G] [Finite G] :
    (HasConditionF G ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → HasLocalConditionF G p) ∧
    (HasConditionF G ↔ NoForbiddenMixedSubgroup G) := sorry

theorem thm_1_1_step1 {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (P : Sylow p G) :
    (∀ χ ∈ charRing G, resChar (P : Subgroup G) χ ∈ fusionLattice P) ∧
    (∀ θ ∈ fusionLattice P, ∃ (m : ℤ) (χ : G → ℂ),
      ¬ (p : ℤ) ∣ m ∧ χ ∈ charRing G ∧ resChar (P : Subgroup G) χ = (m : ℂ) • θ) := sorry

theorem thm_1_1_local {G : Type*} [Group G] [Finite G] :
    (HasPropertyR G ↔
      ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G → ∀ P : Sylow p G, ¬ IsCyclic P →
        HasLocalConditionF G p ∧ HasDoubleCosetRankCondition P) ∧
    (HasPropertyR G ↔
      ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G → ∀ P : Sylow p G, ¬ IsCyclic P →
        HasLocalConditionF G p ∧ HasFusionCondition P) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G → ∀ P : Sylow p G, ¬ IsCyclic P →
      HasLocalConditionF G p → (HasDoubleCosetRankCondition P ↔ HasFusionCondition P)) := sorry

theorem thm_1_2_solvable (G : Type) [Group G] [Finite G] :
    (Group.IsSolvable G →
      (HasPropertyR G ↔
        HasConditionF G ∧
        ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∀ P : Sylow p G, InSolvableSylowTable p P)) ∧
    ((Group.IsSolvable G ∧ HasPropertyR G) ↔ SolvableRukolaineGen G) := sorry

theorem lem_2_1_basics {G : Type*} [Group G] [Finite G] :
    (∀ (N : Subgroup G) [N.Normal], HasPropertyR G → HasPropertyR (G ⧸ N)) ∧
    (∀ (H : Subgroup G) (α : G → ℂ), α ∈ cyclicIndSubgroup G →
      resChar H α ∈ cyclicIndSubgroup H) ∧
    (HasPropertyR G ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → HasLocalPropertyR G p) := sorry

theorem lem_2_2_brauer {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (hdvd : p ∣ Nat.card G) (P : Sylow p G) :
    (IsCyclic P → HasLocalFullCyclicInd G p) ∧
    (HasLocalPropertyR G p → HasLocalConditionF G p) ∧
    (HasLocalConditionF G p →
      (HasLocalPropertyR G p ↔
        ∀ χ ∈ charRing G, ∃ (c : ℤ) (α : P → ℂ), α ∈ cyclicIndSubgroup P ∧
          ∃ (β : P → ℂ), β ∈ charRing P ∧
            resChar (P : Subgroup G) χ = (c : ℂ) • trivChar P + α + (p : ℂ) • β)) := sorry

theorem lem_2_3_centralizer {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (P : Sylow p G) (hnc : ¬ IsCyclic P) (hloc : HasLocalPropertyR G p) :
    (Nat.card {c : ConjClasses G //
        ∀ x ∈ c.carrier, IsPElement p x ∧
          (maxCyclicOrder G p x) ^ 2 < pPart p (Nat.card (Subgroup.centralizer ({x} : Set G)))} ≤ 2) ∧
    ((Monoid.exponent P) ^ 2 < Nat.card P →
      (∀ z : P, z ∈ Subgroup.center P → z ^ p = 1) ∧
      (∀ z₁ z₂ : P, z₁ ∈ Subgroup.center P → z₂ ∈ Subgroup.center P →
        z₁ ≠ 1 → z₂ ≠ 1 → ∃ g : G, g * z₁.1 * g⁻¹ = z₂.1)) ∧
    (∀ (R : Subgroup G), R.Normal → IsPGroup p R → IsMulCommutative R →
      let e₀ := Monoid.exponent R
      (∀ x : G, x ∈ R →
        Nat.card R * maxCyclicOrder G p x ≤ e₀ * pPart p (Nat.card (Subgroup.centralizer ({x} : Set G)))) ∧
      (e₀ * Monoid.exponent P < Nat.card R →
        (∀ x : R, x ^ p = 1) ∧
        ∀ x y : G, x ∈ R → y ∈ R → x ≠ 1 → y ≠ 1 → ∃ g : G, g * x * g⁻¹ = y) ∧
      ((∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ K < R) →
        Nat.card R ≤ e₀ * Monoid.exponent P)) := sorry

theorem lem_2_4_inertia {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (hloc : HasLocalPropertyR G p)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (θ : N → ℂ) (hθ_irr : IsIrredChar N θ) (hθ_ne : θ ≠ trivChar N) :
    let J : Subgroup G := inertiaSubgroup N θ
    let N_in_J : Subgroup J := N.subgroupOf J
    haveI : N_in_J.Normal := Subgroup.normal_subgroupOf
    (∀ S : Sylow p (J ⧸ N_in_J), Nat.card S ≤ (Monoid.exponent S) ^ 2) ∧
    ((∃ χ : G → ℂ, IsIrredChar G χ ∧
        ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ charInner (indChar N θ) χ = (m : ℂ)) →
      ∀ S : Sylow p (J ⧸ N_in_J), IsCyclic S) := sorry

theorem lem_2_4_normal_pgroup_cor {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (hloc : HasLocalPropertyR G p)
    (N : Subgroup G) [N.Normal] (hN_ne : N ≠ ⊥) (hN_p : IsPGroup p N)
    (P : Sylow p G) :
    let N_in_P : Subgroup P := N.subgroupOf (P : Subgroup G)
    haveI : N_in_P.Normal := Subgroup.normal_subgroupOf
    Nat.card (P ⧸ N_in_P) ≤ (Monoid.exponent (P ⧸ N_in_P)) ^ 2 := sorry

theorem lem_2_5_poly_nonvanishing (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d)
    (F : MvPolynomial (Fin d) (ZMod p)) (hF : F ≠ 0) (hdeg : F.totalDegree ≤ p - 1) :
    (p - F.totalDegree) * p ^ (d - 1) ≤
      Nat.card {x : Fin d → ZMod p // MvPolynomial.eval x F ≠ 0} := sorry

theorem lem_2_5_small_support {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (P : Sylow p G) (hnc : ¬ IsCyclic P) (hloc : HasLocalPropertyR G p) :
    (∀ (A : Subgroup G), IsPGroup p A → IsMulCommutative A → ¬ IsCyclic A →
      let U : Subgroup A := Subgroup.closure {y : A | ∃ x : A, y = x ^ p}
      ∀ α ∈ cyclicIndSubgroup A, ∃ β ∈ charRing U, resChar U α = (p : ℂ) • β) ∧
    (∀ μ : LinearChar G, orderOf (μ.comp (P : Subgroup G).subtype) < p ^ 2) ∧
    ((∃ φ : G →* Multiplicative (ZMod p), Function.Surjective φ) →
      p = 2 ∧ genRank 2 P = 2) := sorry

theorem lem_2_6_abelian {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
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
          ActionTransitiveOnPuncturedDual (normalizerConjAction (P : Subgroup G))))) := sorry

theorem lem_2_7_nilp_heis :
    (∀ (G : Type) [Group G] [Finite G], Group.IsNilpotent G →
      (HasPropertyR G ↔
        IsCyclic G ∨
        Nonempty (G ≃* Multiplicative (Fin 2 → ZMod 2)) ∨
        (∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃* DihedralGroup (2 ^ (n - 1)))) ∨
        (∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
        (∃ (n : ℕ) (hn : 4 ≤ n), Nonempty (G ≃* SemidihedralGroup n hn)))) ∧
    (∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → p ≠ 2 →
      ∀ P : Sylow p G, Nonempty (P ≃* Heis3 p) → HasLocalConditionF G p →
        (ActionPuncturedLineStable p (actionOnAbelianization (normalizerConjAction (P : Subgroup G))) ∧
          ActionDetSurjective p (normalizerConjAction (P : Subgroup G)) →
          HasLocalPropertyR G p) ∧
        ((∀ (x y : P) (g : G), g * x.1 * g⁻¹ = y.1 →
            ∃ n : Subgroup.normalizer (P : Set G), n.1 * x.1 * n.1⁻¹ = y.1) →
          (HasLocalPropertyR G p ↔
            ActionPuncturedLineStable p (actionOnAbelianization (normalizerConjAction (P : Subgroup G))) ∧
            ActionDetSurjective p (normalizerConjAction (P : Subgroup G))))) := sorry

theorem prop_3_1_normal_sylow {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (hR : HasPropertyR G) (P : Sylow p G) (hNorm : (P : Subgroup G).Normal) :
    InSolvableSylowTable p P := sorry

theorem lem_3_2_prime_field {Y : Type*} [Group Y] [Finite Y]
    (hF : HasConditionF Y) (p : ℕ) (hp : p.Prime)
    (V : Subgroup Y) [V.Normal] (hVp : IsPGroup p V) (hVab : IsMulCommutative V)
    (hVexp : ∀ v : V, v ^ p = 1) (d : ℕ) (hVcard : Nat.card V = p ^ d) :
    (∀ y : Y, ¬ (∀ v : V, y * v.1 * y⁻¹ = v.1) → Nat.Coprime (orderOf (QuotientGroup.mk y : Y ⧸ V)) p →
      Nat.card {v : V // y * v.1 * y⁻¹ = v.1} ≤ p) ∧
    (∀ (q : ℕ) (_ : q.Prime), q ≠ p →
      ∀ E : Subgroup (Y ⧸ V), Nonempty (E ≃* Multiplicative (Fin 2 → ZMod q)) →
        (∀ y : Y, (QuotientGroup.mk y : Y ⧸ V) ∈ E →
          (∀ v : V, y * v.1 * y⁻¹ = v.1) → y ∈ V) →
        q ∣ (p - 1) ∧ d ≤ q + 1) := sorry

theorem lem_3_2_coprime_reduction {G : Type*} [Group G] [Finite G]
    (hSolv : Group.IsSolvable G) (hR : HasPropertyR G) (p : ℕ) (hp : p.Prime)
    (hdvd : p ∣ Nat.card G) :
    let X := G ⧸ corePPrimeSubgroup G p
    let N := corePSubgroup X p
    let H := X ⧸ N
    let ΦN : Subgroup X := frattiniCorePMap X p
    haveI : ΦN.Normal := frattiniCorePMap_normal X p
    let Xbar := X ⧸ ΦN
    let V : Subgroup Xbar := N.map (QuotientGroup.mk' ΦN)
    let d := genRank p N
    HasPropertyR X ∧
    (∀ P : Sylow p G, ∀ PX : Sylow p X, InSolvableSylowTable p P ↔ InSolvableSylowTable p PX) ∧
    corePSubgroup H p = ⊥ ∧
    (∀ g : X, (∀ n : N, g * n.1 * g⁻¹ * n.1⁻¹ ∈ ΦN) → g ∈ N) ∧
    (IsCyclic N → ¬ p ∣ Nat.card H) ∧
    (∀ P : Sylow p X, ¬ (P : Subgroup X).Normal → p ∣ Nat.card H ∧ 2 ≤ d) ∧
    (∀ K : Subgroup H, K.Normal → K ≠ ⊥ → Nat.Coprime (Nat.card K) p →
      (∀ v : V, (∀ g : X, (QuotientGroup.mk g : H) ∈ K →
          (QuotientGroup.mk g : Xbar) * v.1 * (QuotientGroup.mk g : Xbar)⁻¹ = v.1) → v = 1) →
      (∃ L : Subgroup Xbar, V ⊓ L = ⊥ ∧ V ⊔ L = ⊤) ∧
      (∀ μ : LinearChar V, μ ≠ 1 →
        p ^ (d - 1) - 1 ≤
          Nat.card {μ' : LinearChar V // ∃ g : Xbar,
            (fun v : V => μ (quotConjInCorePImage p g v)) = μ'})) ∧
    (p ∣ Nat.card H → p ≠ 2 →
      ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ IsPGroup q (fittingSubgroup H) ∧ ¬ IsCyclic (fittingSubgroup H)) := sorry

theorem prop_3_3_p_ge_5 (G : Type) [Group G] [Finite G]
    (hSolv : Group.IsSolvable G) (hR : HasPropertyR G)
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hdvd : p ∣ Nat.card G) :
    ∀ P : Sylow p (G ⧸ corePPrimeSubgroup G p),
      (P : Subgroup (G ⧸ corePPrimeSubgroup G p)).Normal := sorry

theorem prop_3_4_p_eq_3 (G : Type) [Group G] [Finite G]
    (hSolv : Group.IsSolvable G) (hR : HasPropertyR G)
    (P : Sylow 3 (G ⧸ corePPrimeSubgroup G 3))
    (hnn : ¬ (P : Subgroup (G ⧸ corePPrimeSubgroup G 3)).Normal) :
    Nonempty ((G ⧸ corePPrimeSubgroup G 3) ≃* AGL2_3) ∧ HasPropertyR AGL2_3 := sorry

theorem prop_3_5_p_eq_2 (G : Type) [Group G] [Finite G]
    (hSolv : Group.IsSolvable G) (hR : HasPropertyR G)
    (P : Sylow 2 (G ⧸ corePPrimeSubgroup G 2))
    (hnn : ¬ (P : Subgroup (G ⧸ corePPrimeSubgroup G 2)).Normal) :
    (Nonempty ((G ⧸ corePPrimeSubgroup G 2) ≃* Equiv.Perm (Fin 4)) ∨
     Nonempty ((G ⧸ corePPrimeSubgroup G 2) ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) ∨
     Nonempty ((G ⧸ corePPrimeSubgroup G 2) ≃* TwoMinusPGL2 3)) ∧
    HasPropertyR (Equiv.Perm (Fin 4)) ∧
    HasPropertyR (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) ∧
    HasPropertyR (TwoMinusPGL2 3) := sorry

theorem thm_3_6_heisenberg (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)))
    (hSolv : Group.IsSolvable H) (hCop : ¬ p ∣ Nat.card H) :
    HasPropertyR (Heis3 p ⋊[(gl2ActionHeis3 p).comp H.subtype] H) ↔
      IsAllowedHeisComplement p H := sorry

theorem lem_4_1_thin_part2 {G : Type*} [Group G] [Finite G] (hF : HasConditionF G) :
    IsThinGroup G := sorry

theorem lem_5_1_rad_basics_3 {G : Type*} [Group G] [Finite G] (hF : HasConditionF G)
    (r : ℕ) (hr : r.Prime) (V : Subgroup G)
    (hV : IsMinimalNormal V) (hVp : IsPGroup r V) (hVab : IsMulCommutative V)
    (hVnc : ¬ IsCyclic V) :
    IsPGroup r (Subgroup.centralizer (V : Set G)) := sorry

end RukolaineRegistry
