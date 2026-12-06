/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups

/-!
# Solvable Classification Definitions (Theorem 1.2, Table 2, Theorem 3.6)

This file defines:
- Conjugation action of `N_G(P)` on `P`, `P̂`, `P/P'`, and `Z(P)`,
- Punctured-line stability, transitivity on punctured dual, and `det(W_p) = 𝔽_p^×`,
- `InSolvableSylowTable` (Table 2 of the paper),
- `SolvableRukolaineGen` (the five-base recursive semidirect product construction of Theorem 1.2),
- `IsAllowedHeisComplement` (the exact `GL_2(p)`-conjugacy list of Theorem 3.6).
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace Rukolaine

section ActionConditions

/-- Conjugation of `x ∈ P` by `g ∈ N_G(P)`, returning an element of `P`. -/
def conjInSubgroup {G : Type*} [Group G] (P : Subgroup G)
    (g : Subgroup.normalizer (P : Set G)) (x : P) : P :=
  ⟨g.1 * x.1 * g.1⁻¹, (Subgroup.mem_normalizer_iff.mp g.2 x.1).mp x.2⟩

/-- Punctured-line stability for a group action `φ : H →* MulAut A` on an elementary abelian
`p`-group `A`: every `H`-orbit on `Â \ {1}` is a union of punctured `𝔽_p`-lines. -/
def ActionPuncturedLineStable (p : ℕ) {A H : Type*} [Group A] [Group H]
    (φ : H →* MulAut A) : Prop :=
  ∀ (μ : LinearChar A), μ ≠ 1 → ∀ k : (ZMod p)ˣ,
    ∃ h : H, (fun x : A => μ (φ h x)) = fun x : A => (μ x) ^ k.val.val

/-- Transitivity of a group action `φ : H →* MulAut A` on the punctured dual `Â \ {1}`. -/
def ActionTransitiveOnPuncturedDual {A H : Type*} [Group A] [Group H]
    (φ : H →* MulAut A) : Prop :=
  ∀ (μ₁ μ₂ : LinearChar A), μ₁ ≠ 1 → μ₂ ≠ 1 →
    ∃ h : H, (fun x : A => μ₁ (φ h x)) = μ₂

/-- Conjugation homomorphism `N_G(P) →* MulAut P`. -/
def normalizerConjAction {G : Type*} [Group G] (P : Subgroup G) :
    Subgroup.normalizer (P : Set G) →* MulAut P where
  toFun g :=
    { toFun := conjInSubgroup P g
      invFun := conjInSubgroup P g⁻¹
      left_inv := fun x => by ext; simp [conjInSubgroup, mul_assoc]
      right_inv := fun x => by ext; simp [conjInSubgroup, mul_assoc]
      map_mul' := fun x y => by ext; simp [conjInSubgroup, mul_assoc] }
  map_one' := by ext x; simp [conjInSubgroup]
  map_mul' g₁ g₂ := by ext x; simp [conjInSubgroup, mul_assoc]

/-- Induced action of `φ : H →* MulAut P` on the abelianization `P / P'`. -/
def actionOnAbelianization {P H : Type*} [Group P] [Group H] (φ : H →* MulAut P) :
    H →* MulAut (Abelianization P) where
  toFun h :=
    { toFun := Abelianization.map (φ h).toMonoidHom
      invFun := Abelianization.map (φ h⁻¹).toMonoidHom
      left_inv := fun x => by
        have hcomp : (Abelianization.map (φ h⁻¹).toMonoidHom).comp
            (Abelianization.map (φ h).toMonoidHom) = MonoidHom.id _ := by
          apply Abelianization.hom_ext
          ext a
          simp
        exact congr_arg (fun f : Abelianization P →* Abelianization P => f x) hcomp
      right_inv := fun x => by
        have hcomp : (Abelianization.map (φ h).toMonoidHom).comp
            (Abelianization.map (φ h⁻¹).toMonoidHom) = MonoidHom.id _ := by
          apply Abelianization.hom_ext
          ext a
          simp
        exact congr_arg (fun f : Abelianization P →* Abelianization P => f x) hcomp
      map_mul' := fun x y => map_mul _ x y }
  map_one' := by
    ext x
    have : Abelianization.map (φ 1).toMonoidHom = MonoidHom.id _ := by
      apply Abelianization.hom_ext
      ext a
      simp
    exact congr_arg (fun f : Abelianization P →* Abelianization P => f x) this
  map_mul' h₁ h₂ := by
    ext x
    have : Abelianization.map (φ (h₁ * h₂)).toMonoidHom =
        (Abelianization.map (φ h₁).toMonoidHom).comp (Abelianization.map (φ h₂).toMonoidHom) := by
      apply Abelianization.hom_ext
      ext a
      simp
    exact congr_arg (fun f : Abelianization P →* Abelianization P => f x) this

/-- Action of `φ : H →* MulAut P` satisfies `det(W_p) = 𝔽_p^×` via its equivalent action on
`Z(P) ≅ Λ^2(P/P')`: for every `k ∈ 𝔽_p^×`, some `h ∈ H` raises every element of `Z(P)` to the
`k`-th power. -/
def ActionDetSurjective (p : ℕ) {P H : Type*} [Group P] [Group H] (φ : H →* MulAut P) : Prop :=
  ∀ k : (ZMod p)ˣ, ∃ h : H, ∀ z : P, z ∈ Subgroup.center P → φ h z = z ^ k.val.val

/-- Table 2 condition for an action `φ : H →* MulAut P` on a `p`-group `P`. -/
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

/-- Table 2 condition for a Sylow `p`-subgroup `P ∈ Syl_p(G)` with its normalizer action
`W_p = N_G(P) / (P C_G(P))`. -/
def InSolvableSylowTable {G : Type*} [Group G] [Finite G] (p : ℕ) (P : Sylow p G) : Prop :=
  InTableForAction p (normalizerConjAction (P : Subgroup G))

/-- The fixed-point subgroup `C_P(h) = {x ∈ P | φ h x = x}` of an automorphism `φ h`. -/
def fixedSubgroup {P H : Type*} [Group P] [Group H] (φ : H →* MulAut P) (h : H) : Subgroup P where
  carrier := {x : P | φ h x = x}
  one_mem' := map_one (φ h)
  mul_mem' {a b} ha hb := by show φ h (a * b) = a * b; rw [map_mul, ha, hb]
  inv_mem' {a} ha := by show φ h a⁻¹ = a⁻¹; rw [map_inv, ha]

/-- The centralizer subgroup `C_H(x) = {h ∈ H | φ h x = x}` in `H` of `x ∈ P`. -/
def stabilizerSubgroup {P H : Type*} [Group P] [Group H] (φ : H →* MulAut P) (x : P) : Subgroup H where
  carrier := {h : H | φ h x = x}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by show φ (a * b) x = x; rw [map_mul, MulAut.mul_apply, hb, ha]
  inv_mem' {a} ha := by
    show φ a⁻¹ x = x
    have := congr_arg (φ a⁻¹) ha.symm
    simpa [← MulAut.mul_apply, ← map_mul] using this

end ActionConditions

section RecursiveConstruction

/-- The five-base recursive semidirect product construction of Theorem 1.2:
generated up to isomorphism from `{1, S_4, GL_2(3), 2^- · S_4, AGL_2(3)}` by repeatedly
forming semidirect products `P ⋊ H` meeting conditions (i)–(iii). -/
inductive SolvableRukolaineGen : ∀ (G : Type) [Group G] [Finite G], Prop
  | base_triv (G : Type) [Group G] [Finite G] :
      Nonempty (G ≃* Unit) → SolvableRukolaineGen G
  | base_S4 (G : Type) [Group G] [Finite G] :
      Nonempty (G ≃* Equiv.Perm (Fin 4)) → SolvableRukolaineGen G
  | base_GL2_3 (G : Type) [Group G] [Finite G] :
      Nonempty (G ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) → SolvableRukolaineGen G
  | base_2mS4 (G : Type) [Group G] [Finite G] :
      Nonempty (G ≃* TwoMinusPGL2 3) → SolvableRukolaineGen G
  | base_AGL2_3 (G : Type) [Group G] [Finite G] :
      Nonempty (G ≃* AGL2_3) → SolvableRukolaineGen G
  | semidirect {G P H : Type} [Group G] [Finite G] [Group P] [Finite P] [Group H] [Finite H]
      (p : ℕ) (hp : p.Prime)
      (φ : H →* MulAut P)
      (hIso : Nonempty (G ≃* P ⋊[φ] H))
      (hH : SolvableRukolaineGen H)
      (hCop : ¬ p ∣ Nat.card H)
      (hP_nt : Nontrivial P)
      (hP_pgroup : IsPGroup p P)
      (hi : InTableForAction p φ)
      (hii : ∀ h : H, h ≠ 1 → IsCyclic (fixedSubgroup φ h))
      (hiii : ∀ x : P, x ≠ 1 → ∀ q : ℕ, q.Prime →
        ∀ Q : Sylow q (stabilizerSubgroup φ x), IsCyclic Q) :
      SolvableRukolaineGen G

end RecursiveConstruction

section HeisenbergComplements

/-- At `p = 3`: diagonal `V_4 ≤ GL_2(3)`. -/
def heisComp3_V4 : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
  Subgroup.closure
    { ⟨Matrix.of ![![(-1 : ZMod 3), 0], ![0, 1]], Matrix.of ![![(-1 : ZMod 3), 0], ![0, 1]], by decide, by decide⟩,
      ⟨Matrix.of ![![(1 : ZMod 3), 0], ![0, -1]], Matrix.of ![![(1 : ZMod 3), 0], ![0, -1]], by decide, by decide⟩ }

/-- At `p = 3`: monomial `D_8 ≤ GL_2(3)`. -/
def heisComp3_D8 : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
  Subgroup.closure
    { ⟨Matrix.of ![![(-1 : ZMod 3), 0], ![0, 1]], Matrix.of ![![(-1 : ZMod 3), 0], ![0, 1]], by decide, by decide⟩,
      ⟨Matrix.of ![![(0 : ZMod 3), 1], ![1, 0]], Matrix.of ![![(0 : ZMod 3), 1], ![1, 0]], by decide, by decide⟩ }

/-- At `p = 3`: nonsplit cyclic torus `C_8 ≤ GL_2(3)`, generated by `[[0, 1], [1, 1]]`. -/
def heisComp3_C8 : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
  Subgroup.closure
    { ⟨Matrix.of ![![(0 : ZMod 3), 1], ![1, 1]], Matrix.of ![![(-1 : ZMod 3), 1], ![1, 0]], by decide, by decide⟩ }

/-- Canonical `𝔽_p`-basis of `GaloisField p 2` indexed by `Fin 2`. -/
def galoisSqBasis (p : ℕ) [Fact p.Prime] : Module.Basis (Fin 2) (ZMod p) (GaloisField p 2) :=
  letI : Fintype (GaloisField p 2) := Fintype.ofFinite _
  (Module.finBasis (ZMod p) (GaloisField p 2)).reindex
    (finCongr (by
      have hc : Fintype.card (GaloisField p 2) = p ^ 2 := by
        rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
      have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := GaloisField p 2)
      rw [ZMod.card, hc] at hcard
      exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hcard.symm))

/-- Helper: convert an `𝔽_p`-linear automorphism of `GaloisField p 2` into `GL_2(𝔽_p)`
via `galoisSqBasis p`. -/
def linearEquivToGL2 (p : ℕ) [Fact p.Prime] (e : GaloisField p 2 ≃ₗ[ZMod p] GaloisField p 2) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  ⟨LinearMap.toMatrix (galoisSqBasis p) (galoisSqBasis p) e.toLinearMap,
   LinearMap.toMatrix (galoisSqBasis p) (galoisSqBasis p) e.symm.toLinearMap,
   by rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id],
   by rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]⟩

/-- Regular embedding `𝔽_{p^2}^× ↪ GL_2(𝔽_p)` via `galoisSqBasis p`. -/
def nonsplitTorusHom (p : ℕ) [Fact p.Prime] :
    (GaloisField p 2)ˣ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p) where
  toFun u := linearEquivToGL2 p
    { toFun := fun x => (u : GaloisField p 2) * x
      invFun := fun x => (↑u⁻¹ : GaloisField p 2) * x
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_add' := fun x y => mul_add _ x y
      map_smul' := fun c x => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        ring }
  map_one' := by
    apply Units.ext
    change LinearMap.toMatrix (galoisSqBasis p) (galoisSqBasis p) _ = 1
    rw [← LinearMap.toMatrix_id (v₁ := galoisSqBasis p)]
    congr 1; ext x; simp
  map_mul' u v := by
    apply Units.ext
    change LinearMap.toMatrix (galoisSqBasis p) (galoisSqBasis p) _ =
      LinearMap.toMatrix (galoisSqBasis p) (galoisSqBasis p) _ *
      LinearMap.toMatrix (galoisSqBasis p) (galoisSqBasis p) _
    rw [← LinearMap.toMatrix_comp]
    congr 1; ext x; simp [mul_assoc]

/-- The Frobenius involution `σ : x ↦ x^p` realized in `GL_2(𝔽_p)` via `galoisSqBasis p`. -/
def nonsplitFrobMat (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  linearEquivToGL2 p
    { (galoisFrobEquiv p 2).toAddEquiv with
      map_smul' := fun c x => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        change galoisFrobEquiv p 2 (algebraMap (ZMod p) (GaloisField p 2) c * x) =
          algebraMap (ZMod p) (GaloisField p 2) c * galoisFrobEquiv p 2 x
        rw [map_mul]
        congr 1
        change (algebraMap (ZMod p) (GaloisField p 2) c) ^ p =
          algebraMap (ZMod p) (GaloisField p 2) c
        rw [← map_pow, ZMod.pow_card] }

/-- Two subgroups `H₁, H₂ ≤ G` are conjugate in `G`. -/
def SubgroupConjugate {G : Type*} [Group G] (H₁ H₂ : Subgroup G) : Prop :=
  ∃ g : G, H₁.map (MulAut.conj g).toMonoidHom = H₂

/-- Explicit list of `GL_2(p)`-conjugacy classes of faithful solvable Rukolaine complements
to `Heis_3(𝔽_p)` (Theorem 3.6). -/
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

end HeisenbergComplements

end Rukolaine
