/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SolvableDefs
public import Rukolaine.Defs.NonsolvableDefs

/-!
# Statement Helpers (Zero Inline `by`-Blocks in Public Theorem Signatures)

Form-only helper definitions extracted from `Rukolaine.Paper.lem_2_4_inertia` and
`Rukolaine.Paper.lem_3_2_coprime_reduction` so that every theorem signature in
`Rukolaine.Paper.Statements` (and `comparator/Challenge.lean`) contains zero inline `by`-blocks
(avoiding module-local `._proof_N` constants under `lake comparator`).

Every definition here is definitionally equal to the corresponding inline expression.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace Rukolaine.Paper

/-- Inertia subgroup `I_G(θ) = {g ∈ G | θ^g = θ}` of a function `θ : N → ℂ` on a normal subgroup
`N ◁ G`. -/
def inertiaSubgroup {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (θ : N → ℂ) :
    Subgroup G where
  carrier := {g : G | ∀ x : N,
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
    simpa [mul_assoc] using h1.symm

/-- Image `Φ(O_p(X)) ≤ X` of the Frattini subgroup of `O_p(X)`. -/
def frattiniCorePMap (X : Type*) [Group X] [Finite X] (p : ℕ) : Subgroup X :=
  (frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype

/-- `Φ(O_p(X))` is characteristic in `O_p(X) ◁ X`, hence normal in `X`. -/
instance frattiniCorePMap_normal (X : Type*) [Group X] [Finite X] (p : ℕ) :
    (frattiniCorePMap X p).Normal := by
  constructor
  intro x hx g
  rcases hx with ⟨u, hu, rfl⟩
  let φ : MulAut (corePSubgroup X p) :=
    { toFun := fun n => ⟨g * n.1 * g⁻¹, (corePSubgroup_normal X p).conj_mem n.1 n.2 g⟩
      invFun := fun n => ⟨g⁻¹ * n.1 * g, by
        have := (corePSubgroup_normal X p).conj_mem' n.1 n.2 g
        simpa [mul_assoc] using this⟩
      left_inv := fun n => by ext; simp [mul_assoc]
      right_inv := fun n => by ext; simp [mul_assoc]
      map_mul' := fun a b => by ext; simp [mul_assoc] }
  have hchar : (frattini (corePSubgroup X p)).Characteristic := inferInstance
  have hmem : φ u ∈ frattini (corePSubgroup X p) := by
    have := (Subgroup.characteristic_iff_map_le.mp hchar) φ
    exact this ⟨u, hu, rfl⟩
  exact ⟨φ u, hmem, rfl⟩

/-- Conjugation by `g ∈ X / Φ(O_p(X))` preserves `V = O_p(X) / Φ(O_p(X))`. -/
def quotConjInCorePImage {X : Type*} [Group X] [Finite X] (p : ℕ)
    (g : X ⧸ frattiniCorePMap X p)
    (v : (corePSubgroup X p).map (QuotientGroup.mk' (frattiniCorePMap X p))) :
    (corePSubgroup X p).map (QuotientGroup.mk' (frattiniCorePMap X p)) :=
  ⟨g * v.1 * g⁻¹, by
    rcases v.2 with ⟨n, hn, hv⟩
    induction g using QuotientGroup.induction_on with
    | H x =>
      refine ⟨x * n * x⁻¹, (corePSubgroup_normal X p).conj_mem n hn x, ?_⟩
      rw [← hv]; rfl⟩

end Rukolaine.Paper
