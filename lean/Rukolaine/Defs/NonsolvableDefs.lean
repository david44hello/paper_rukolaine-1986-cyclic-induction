/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Subgroup.Simple
public import Rukolaine.Defs.SpecificGroups

/-!
# Nonsolvable Classification Definitions (Theorem 1.3 and Sections 4–5)

This file defines:
- `solvableRadical G` (`Sol(G)`, the largest normal solvable subgroup of `G`),
- `fittingSubgroup G` (`F(G)`, the largest normal nilpotent subgroup of `G`),
- `IsAlmostSimple G` (`∃ S, IsSimpleGroup S ∧ ¬ Group.IsSolvable S ∧ ...`),
- `InAschbacherThinList` (the 10 simple families of Aschbacher 1978),
- `InSimpleConditionFList` (the exact simple `(F)`-survivors of Proposition 4.2),
- `NonsolvableFamilyTag` and `InNonsolvableRukolaineList` (the exact pairwise non-isomorphic
  classification of Theorem 1.3(1)–(3)).
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical

namespace Rukolaine

section RadicalAndFitting

/-- The solvable radical `Sol(G)`: supremum of all normal solvable subgroups of `G`. -/
def solvableRadical (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsSolvable N}

/-- The Fitting subgroup `F(G)`: supremum of all normal nilpotent subgroups of `G`. -/
def fittingSubgroup (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}

/-- The largest normal `p`-subgroup `O_p(G)` of `G`. -/
def corePSubgroup (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ IsPGroup p N}

/-- The largest normal `p'`-subgroup `O_{p'}(G)` of `G`. -/
def corePPrimeSubgroup (G : Type*) [Group G] [Finite G] (p : ℕ) : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Nat.Coprime (Nat.card N) p}

private lemma normal_sSup_of_all_normal {G : Type*} [Group G] (S : Set (Subgroup G))
    (hS : ∀ N ∈ S, N.Normal) : (sSup S).Normal where
  conj_mem x hx g := by
    have hle : sSup S ≤ (sSup S).comap (MulAut.conj g).toMonoidHom := by
      refine sSup_le fun N hN => ?_
      have hNnorm := hS N hN
      intro y hy
      exact le_sSup hN (hNnorm.conj_mem y hy g)
    exact hle hx

instance solvableRadical_normal (G : Type*) [Group G] : (solvableRadical G).Normal :=
  normal_sSup_of_all_normal _ fun _ h => h.1

instance fittingSubgroup_normal (G : Type*) [Group G] : (fittingSubgroup G).Normal :=
  normal_sSup_of_all_normal _ fun _ h => h.1

instance corePSubgroup_normal (G : Type*) [Group G] (p : ℕ) : (corePSubgroup G p).Normal :=
  normal_sSup_of_all_normal _ fun _ h => h.1

instance corePPrimeSubgroup_normal (G : Type*) [Group G] [Finite G] (p : ℕ) :
    (corePPrimeSubgroup G p).Normal :=
  normal_sSup_of_all_normal _ fun _ h => h.1

/-- A finite group `G` is almost simple with nonabelian simple socle `S` if `S ◁ G` is a
nonabelian simple normal subgroup with trivial centralizer `C_G(S) = 1` (equivalently
`S ≤ G ≤ Aut(S)` via conjugation). -/
def IsAlmostSimpleWithSocle (G : Type*) [Group G] (S : Subgroup G) : Prop :=
  S.Normal ∧ IsSimpleGroup S ∧ ¬ Group.IsSolvable S ∧ Subgroup.centralizer (S : Set G) = ⊥

/-- A finite group `G` is almost simple if it has a nonabelian simple socle `S` with
`C_G(S) = 1`. -/
def IsAlmostSimple (G : Type*) [Group G] : Prop :=
  ∃ S : Subgroup G, IsAlmostSimpleWithSocle G S

/-- A subgroup `N ≤ G` is minimal normal if `N ≠ ⊥`, `N ◁ G`, and no normal subgroup lies
strictly between `⊥` and `N`. -/
def IsMinimalNormal {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N

end RadicalAndFitting

section AschbacherAndTheorem13

/-- Aschbacher's (1978) list of thin finite simple groups (Proposition 4.2). -/
def InAschbacherThinList (S : Type*) [Group S] [Finite S] : Prop :=
  (∃ (p f : ℕ) (_ : Fact p.Prime), 1 ≤ f ∧ 4 ≤ p ^ f ∧
    Nonempty (S ≃* PSL(2, GaloisField p f))) ∨
  (∃ (p a b : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧ b ≤ 1 ∧ p - 1 = 2 ^ a * 3 ^ b ∧
    Nonempty (S ≃* PSL(3, ZMod p))) ∨
  (∃ (p a b : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧ b ≤ 1 ∧ p + 1 = 2 ^ a * 3 ^ b ∧
    Nonempty (S ≃* PSU3 p 1)) ∨
  Nonempty (S ≃* PSL(3, GaloisField 2 2)) ∨
  (∃ f : ℕ, 2 ≤ f ∧ Nonempty (S ≃* PSU3 2 f)) ∨
  (∃ m : ℕ, 1 ≤ m ∧ Nonempty (S ≃* SuzukiGroup m)) ∨
  IsTitsGroup S ∨
  IsTrialityD4_2 S ∨
  Nonempty (S ≃* M11Group) ∨
  Nonempty (S ≃* J1Group)

/-- The exact list of nonabelian simple groups satisfying Condition `(F)` (Proposition 4.2). -/
def InSimpleConditionFList (S : Type*) [Group S] [Finite S] : Prop :=
  (∃ (p f : ℕ) (_ : Fact p.Prime), 1 ≤ f ∧ 4 ≤ p ^ f ∧
    Nonempty (S ≃* PSL(2, GaloisField p f))) ∨
  (∃ (p a : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧ p - 1 = 2 ^ a ∧
    Nonempty (S ≃* PSL(3, ZMod p))) ∨
  (∃ (p a : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧ p + 1 = 2 ^ a ∧
    Nonempty (S ≃* PSU3 p 1)) ∨
  Nonempty (S ≃* PSL(3, GaloisField 2 2)) ∨
  (∃ m : ℕ, 1 ≤ m ∧ Nonempty (S ≃* SuzukiGroup m)) ∨
  IsTitsGroup S ∨
  Nonempty (S ≃* M11Group) ∨
  Nonempty (S ≃* J1Group)

/-- Exact parameter type indexing the pairwise non-isomorphic nonsolvable Rukolaine groups of
Theorem 1.3(1)–(3). -/
inductive NonsolvableRukolaineTag : Type
  -- (1) Simple groups:
  | psl2_even (f : ℕ) (hf : 2 ≤ f)
  | psl2_odd_prime (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
  | psl2_odd_sq (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
  | psl3_3
  | m11
  | j1
  -- (2) Proper almost-simple groups:
  | pgl2_odd (p f : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hf : 1 ≤ f) (hq5 : 5 ≤ p ^ f)
  | m10
  | psl2_2r_semidirect (r : ℕ) (hr : r.Prime) (hr5 : 5 ≤ r)
  -- (3) Groups with nontrivial solvable radical:
  | sl2_prime (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
  | two_minus_pgl2_prime (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
  | f11sq_sl2_5

/-- Whether a finite group `G` realizes a given `NonsolvableRukolaineTag`. -/
def RealizesNonsolvableTag (G : Type*) [Group G] [Finite G] :
    NonsolvableRukolaineTag → Prop
  | .psl2_even f _ => Nonempty (G ≃* PSL(2, GaloisField 2 f))
  | .psl2_odd_prime p hp _ =>
      letI : Fact p.Prime := ⟨hp⟩
      Nonempty (G ≃* PSL(2, ZMod p))
  | .psl2_odd_sq p hp _ =>
      letI : Fact p.Prime := ⟨hp⟩
      Nonempty (G ≃* PSL(2, GaloisField p 2))
  | .psl3_3 => Nonempty (G ≃* PSL(3, ZMod 3))
  | .m11 => Nonempty (G ≃* M11Group)
  | .j1 => Nonempty (G ≃* J1Group)
  | .pgl2_odd p f hp _ _ _ =>
      letI : Fact p.Prime := ⟨hp⟩
      Nonempty (G ≃* PGL(2, GaloisField p f))
  | .m10 => Nonempty (G ≃* M10Group)
  | .psl2_2r_semidirect r hr _ =>
      letI : Fact r.Prime := ⟨hr⟩
      Nonempty (G ≃* PSL2FieldExt r)
  | .sl2_prime p hp _ =>
      letI : Fact p.Prime := ⟨hp⟩
      Nonempty (G ≃* SL(2, ZMod p))
  | .two_minus_pgl2_prime p hp _ =>
      letI : Fact p.Prime := ⟨hp⟩
      Nonempty (G ≃* TwoMinusPGL2 p)
  | .f11sq_sl2_5 => Nonempty (G ≃* F11SqSL2_5)

/-- Whether a tag belongs to part (1) Simple, (2) Proper almost-simple, or (3) Nontrivial radical. -/
def NonsolvableRukolaineTag.isSimplePart : NonsolvableRukolaineTag → Prop
  | .psl2_even _ _ | .psl2_odd_prime _ _ _ | .psl2_odd_sq _ _ _
  | .psl3_3 | .m11 | .j1 => True
  | _ => False

def NonsolvableRukolaineTag.isProperAlmostSimplePart : NonsolvableRukolaineTag → Prop
  | .pgl2_odd _ _ _ _ _ _ | .m10 | .psl2_2r_semidirect _ _ _ => True
  | _ => False

def NonsolvableRukolaineTag.isNontrivialRadicalPart : NonsolvableRukolaineTag → Prop
  | .sl2_prime _ _ _ | .two_minus_pgl2_prime _ _ _ | .f11sq_sl2_5 => True
  | _ => False

end AschbacherAndTheorem13

end Rukolaine
