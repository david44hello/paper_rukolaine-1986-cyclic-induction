/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Defs.SolvableDefs
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.PolyNonvanishing
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.Theorem11
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.TausskyTheorem
public import Rukolaine.Proofs.HeisenbergLocal
public import Rukolaine.Proofs.NormalSylow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Reduction to `O_{p'}(G) = 1` and Coprime Constraints (Lemma 3.2)

This module proves **Lemma 3.2** (parts (1), (2), (4), (5); part (3) is in `ConditionF.lean`
as `lem_3_2_prime_field_proved`), together with reusable group-theoretic tools:
- `inTableForAction_iff_of_equiv`: invariance of Table 2 under equivariant isomorphism,
- `burnside_coprime_aut_frattini`: a `p'`-automorphism of a finite `p`-group acting trivially
  on `N / Φ(N)` is the identity,
- `exists_conj_complement_of_abelian_coprime`: conjugacy of complements to an abelian normal
  Hall subgroup via 1-cocycle averaging,
- **`lem_3_2_coprime_reduction_proved`**: exact signature matching `Rukolaine.Paper.lem_3_2_coprime_reduction`.
-/

@[expose] public section

noncomputable section

open scoped Classical BigOperators commutatorElement

namespace Rukolaine.Proofs

/-! ## Section 1: Transport of Table-2 Conditions, Burnside Coprime Action, and Abelian Complement Conjugacy -/

section CoprimeHelpers

private lemma actionPuncturedLineStable_of_equiv {p : ℕ} {A₁ A₂ H₁ H₂ : Type*}
    [Group A₁] [Group A₂] [Group H₁] [Group H₂]
    {ψ₁ : H₁ →* MulAut A₁} {ψ₂ : H₂ →* MulAut A₂} (eA : A₁ ≃* A₂)
    (hsurj : ∀ h₁ : H₁, ∃ h₂ : H₂, ∀ x : A₁, eA (ψ₁ h₁ x) = ψ₂ h₂ (eA x))
    (hStab : ActionPuncturedLineStable p ψ₁) : ActionPuncturedLineStable p ψ₂ := by
  intro μ₂ hμ₂ k
  let μ₁ : LinearChar A₁ := μ₂.comp eA.toMonoidHom
  have hμ₁ : μ₁ ≠ 1 := fun h => hμ₂ (MonoidHom.ext fun y => by
    obtain ⟨x, rfl⟩ := eA.surjective y; exact congr_arg (fun f : LinearChar A₁ => f x) h)
  obtain ⟨h₁, hh₁⟩ := hStab μ₁ hμ₁ k
  obtain ⟨h₂, hh₂⟩ := hsurj h₁
  refine ⟨h₂, funext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := eA.surjective y
  rw [← hh₂ x]; exact congr_fun hh₁ x

private lemma actionTransitiveOnPuncturedDual_of_equiv {A₁ A₂ H₁ H₂ : Type*}
    [Group A₁] [Group A₂] [Group H₁] [Group H₂]
    {ψ₁ : H₁ →* MulAut A₁} {ψ₂ : H₂ →* MulAut A₂} (eA : A₁ ≃* A₂)
    (hsurj : ∀ h₁ : H₁, ∃ h₂ : H₂, ∀ x : A₁, eA (ψ₁ h₁ x) = ψ₂ h₂ (eA x))
    (hTr : ActionTransitiveOnPuncturedDual ψ₁) : ActionTransitiveOnPuncturedDual ψ₂ := by
  intro μ₂ ν₂ hμ₂ hν₂
  let μ₁ : LinearChar A₁ := μ₂.comp eA.toMonoidHom
  let ν₁ : LinearChar A₁ := ν₂.comp eA.toMonoidHom
  have hμ₁ : μ₁ ≠ 1 := fun h => hμ₂ (MonoidHom.ext fun y => by
    obtain ⟨x, rfl⟩ := eA.surjective y; exact congr_arg (fun f : LinearChar A₁ => f x) h)
  have hν₁ : ν₁ ≠ 1 := fun h => hν₂ (MonoidHom.ext fun y => by
    obtain ⟨x, rfl⟩ := eA.surjective y; exact congr_arg (fun f : LinearChar A₁ => f x) h)
  obtain ⟨h₁, hh₁⟩ := hTr μ₁ ν₁ hμ₁ hν₁
  obtain ⟨h₂, hh₂⟩ := hsurj h₁
  refine ⟨h₂, funext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := eA.surjective y
  rw [← hh₂ x]; exact congr_fun hh₁ x

private lemma actionDetSurjective_of_equiv {p : ℕ} {P₁ P₂ H₁ H₂ : Type*}
    [Group P₁] [Group P₂] [Group H₁] [Group H₂]
    {ψ₁ : H₁ →* MulAut P₁} {ψ₂ : H₂ →* MulAut P₂} (e : P₁ ≃* P₂)
    (hsurj : ∀ h₁ : H₁, ∃ h₂ : H₂, ∀ x : P₁, e (ψ₁ h₁ x) = ψ₂ h₂ (e x))
    (hD : ActionDetSurjective p ψ₁) : ActionDetSurjective p ψ₂ := by
  intro k
  obtain ⟨h₁, hh₁⟩ := hD k
  obtain ⟨h₂, hh₂⟩ := hsurj h₁
  refine ⟨h₂, fun z hz => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective z
  have hx : x ∈ Subgroup.center P₁ := Subgroup.mem_center_iff.mpr fun g =>
    e.injective (by rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.mp hz (e g))
  rw [← hh₂ x, hh₁ x hx, map_pow]

private def abelianizationEquiv {P₁ P₂ : Type*} [Group P₁] [Group P₂] (e : P₁ ≃* P₂) :
    Abelianization P₁ ≃* Abelianization P₂ where
  toFun := Abelianization.map e.toMonoidHom
  invFun := Abelianization.map e.symm.toMonoidHom
  left_inv q := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change Abelianization.of (e.symm (e x)) = Abelianization.of x; simp
  right_inv q := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change Abelianization.of (e (e.symm x)) = Abelianization.of x; simp
  map_mul' := map_mul _

private lemma actionOnAbelianization_intertwine {P₁ P₂ H₁ H₂ : Type*}
    [Group P₁] [Group P₂] [Group H₁] [Group H₂]
    {ψ₁ : H₁ →* MulAut P₁} {ψ₂ : H₂ →* MulAut P₂} (e : P₁ ≃* P₂)
    (hsurj : ∀ h₁ : H₁, ∃ h₂ : H₂, ∀ x : P₁, e (ψ₁ h₁ x) = ψ₂ h₂ (e x)) :
    ∀ h₁ : H₁, ∃ h₂ : H₂, ∀ q : Abelianization P₁,
      abelianizationEquiv e (actionOnAbelianization ψ₁ h₁ q) =
        actionOnAbelianization ψ₂ h₂ (abelianizationEquiv e q) := by
  intro h₁
  obtain ⟨h₂, hh₂⟩ := hsurj h₁
  refine ⟨h₂, fun q => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  change Abelianization.of (e (ψ₁ h₁ x)) = Abelianization.of (ψ₂ h₂ (e x))
  rw [hh₂ x]

/-- Transport `InTableForAction p` across an isomorphism `eP : P₁ ≃* P₂` whenever `H₁` and `H₂`
induce the same set of automorphisms via `eP`. -/
lemma inTableForAction_iff_of_equiv {p : ℕ} {P₁ P₂ H₁ H₂ : Type*}
    [Group P₁] [Finite P₁] [Group P₂] [Finite P₂] [Group H₁] [Group H₂]
    {φ₁ : H₁ →* MulAut P₁} {φ₂ : H₂ →* MulAut P₂}
    (eP : P₁ ≃* P₂)
    (h12 : ∀ h₁ : H₁, ∃ h₂ : H₂, ∀ x : P₁, eP (φ₁ h₁ x) = φ₂ h₂ (eP x))
    (h21 : ∀ h₂ : H₂, ∃ h₁ : H₁, ∀ x : P₁, eP (φ₁ h₁ x) = φ₂ h₂ (eP x)) :
    InTableForAction p φ₁ ↔ InTableForAction p φ₂ := by
  have h12' : ∀ h₂ : H₂, ∃ h₁ : H₁, ∀ y : P₂, eP.symm (φ₂ h₂ y) = φ₁ h₁ (eP.symm y) := fun h₂ => by
    obtain ⟨h₁, hh₁⟩ := h21 h₂
    refine ⟨h₁, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := eP.surjective y
    rw [eP.symm_apply_apply, ← hh₁ x, eP.symm_apply_apply]
  constructor
  · rintro (h | ⟨⟨e⟩, hL⟩ | ⟨f, hf, ⟨e⟩, hT⟩ | ⟨hp2, hM⟩ | ⟨hp, hp2, ⟨e⟩, hL, hD⟩)
    · exact Or.inl (eP.isCyclic.mp h)
    · exact Or.inr (Or.inl ⟨⟨eP.symm.trans e⟩, actionPuncturedLineStable_of_equiv eP h12 hL⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨f, hf, ⟨eP.symm.trans e⟩,
        actionTransitiveOnPuncturedDual_of_equiv eP h12 hT⟩))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2, ?_⟩)))
      rcases hM with ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩
      · exact Or.inl ⟨n, hn, ⟨eP.symm.trans e⟩⟩
      · exact Or.inr (Or.inl ⟨n, hn, ⟨eP.symm.trans e⟩⟩)
      · exact Or.inr (Or.inr ⟨n, hn, ⟨eP.symm.trans e⟩⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hp2, ⟨eP.symm.trans e⟩,
        actionPuncturedLineStable_of_equiv (abelianizationEquiv eP)
          (actionOnAbelianization_intertwine eP h12) hL,
        actionDetSurjective_of_equiv eP h12 hD⟩)))
  · rintro (h | ⟨⟨e⟩, hL⟩ | ⟨f, hf, ⟨e⟩, hT⟩ | ⟨hp2, hM⟩ | ⟨hp, hp2, ⟨e⟩, hL, hD⟩)
    · exact Or.inl (eP.isCyclic.mpr h)
    · exact Or.inr (Or.inl ⟨⟨eP.trans e⟩, actionPuncturedLineStable_of_equiv eP.symm h12' hL⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨f, hf, ⟨eP.trans e⟩,
        actionTransitiveOnPuncturedDual_of_equiv eP.symm h12' hT⟩))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2, ?_⟩)))
      rcases hM with ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩
      · exact Or.inl ⟨n, hn, ⟨eP.trans e⟩⟩
      · exact Or.inr (Or.inl ⟨n, hn, ⟨eP.trans e⟩⟩)
      · exact Or.inr (Or.inr ⟨n, hn, ⟨eP.trans e⟩⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hp2, ⟨eP.trans e⟩,
        actionPuncturedLineStable_of_equiv (abelianizationEquiv eP.symm)
          (actionOnAbelianization_intertwine eP.symm h12') hL,
        actionDetSurjective_of_equiv eP.symm h12' hD⟩)))

/-- **Burnside's coprime Frattini-action theorem**: if `N` is a finite `p`-group and `α : MulAut N`
has order dividing a prime `q ≠ p` and induces the identity on `N / Φ(N)`, then `α = 1`. -/
lemma burnside_coprime_aut_frattini {N : Type*} [Group N] [Finite N]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hqp : q ≠ p)
    (hNp : IsPGroup p N) (α : MulAut N) (hαq : α ^ q = 1)
    (hfrat : ∀ x : N, α x * x⁻¹ ∈ frattini N) : α = 1 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  let M : Subgroup N :=
    { carrier := {x : N | α x = x}
      one_mem' := map_one α
      mul_mem' {a b} ha hb := by show α (a * b) = a * b; rw [map_mul, ha, hb]
      inv_mem' {a} ha := by show α a⁻¹ = a⁻¹; rw [map_inv, ha] }
  have hsup : M ⊔ frattini N = ⊤ := by
    rw [eq_top_iff]; intro x _
    let S : Set N := {y : N | y * x⁻¹ ∈ frattini N}
    have hS_card : Nat.card S = Nat.card (frattini N) := by
      let e : S ≃ frattini N :=
        { toFun := fun y => ⟨y.1 * x⁻¹, y.2⟩
          invFun := fun f => ⟨f.1 * x, by show (f.1 * x) * x⁻¹ ∈ frattini N; simp [f.2]⟩
          left_inv := fun y => Subtype.ext (by group)
          right_inv := fun f => Subtype.ext (by group) }
      exact Nat.card_congr e
    have hS_not_dvd : ¬ q ∣ Nat.card S := by
      rw [hS_card]
      obtain ⟨k, hk⟩ := (hNp.of_injective (frattini N).subtype Subtype.val_injective).exists_card_eq
      rw [hk]
      intro hdvd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))
    have hα_S : ∀ y ∈ S, α y ∈ S := fun y hy => by
      show α y * x⁻¹ ∈ frattini N
      have hchar : (frattini N).Characteristic := inferInstance
      have h1 : α (y * x⁻¹) ∈ frattini N :=
        (Subgroup.characteristic_iff_le_comap.mp hchar α) hy
      have h2 : α y * x⁻¹ = α (y * x⁻¹) * (α x * x⁻¹) := by
        rw [map_mul, map_inv]; group
      rw [h2]
      exact mul_mem h1 (hfrat x)
    let Q := Multiplicative (ZMod q)
    have hQp : IsPGroup q Q :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_eq_fintype_card]; simp [Q, ZMod.card])
    let act : MulAction Q S :=
      { smul := fun g y => ⟨(α ^ (Multiplicative.toAdd g).val) y.1, by
          have hpow : ∀ n : ℕ, ∀ z ∈ S, (α ^ n) z ∈ S := fun n => by
            induction n with
            | zero => intro z hz; rw [pow_zero, MulAut.one_apply]; exact hz
            | succ n ih => intro z hz; rw [pow_succ', MulAut.mul_apply]; exact hα_S _ (ih z hz)
          exact hpow _ y.1 y.2⟩
        one_smul := fun y => Subtype.ext (by
          change (α ^ (Multiplicative.toAdd (1 : Q)).val) y.1 = y.1
          simp [toAdd_one])
        mul_smul := fun g₁ g₂ y => Subtype.ext (by
          change (α ^ ((Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val)) y.1 =
            (α ^ (Multiplicative.toAdd g₁).val) ((α ^ (Multiplicative.toAdd g₂).val) y.1)
          rw [← MulAut.mul_apply, ← pow_add, ZMod.val_add]
          have hmod := Nat.div_add_mod ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) q
          conv_rhs => rw [← hmod, pow_add, pow_mul, hαq, one_pow, one_mul]) }
    let : MulAction Q S := act
    have hmod := hQp.card_modEq_card_fixedPoints S
    have hfix_ne0 : Nat.card (MulAction.fixedPoints Q S) ≠ 0 := by
      intro h0
      rw [h0] at hmod
      exact hS_not_dvd (Nat.dvd_of_mod_eq_zero hmod)
    have hfix_ne : (MulAction.fixedPoints Q S).Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty] at hEmp
      apply hfix_ne0; rw [hEmp]; simp
    obtain ⟨⟨y, hyS⟩, hyFix⟩ := hfix_ne
    have hyM : y ∈ M := by
      have h1 := hyFix (Multiplicative.ofAdd (1 : ZMod q))
      have hval1 : (1 : ZMod q).val = 1 := by
        have : Fact (1 < q) := ⟨hq.one_lt⟩
        exact ZMod.val_one q
      have h2 : (α ^ (1 : ZMod q).val) y = y := congr_arg Subtype.val h1
      rwa [hval1, pow_one] at h2
    have hxy : y⁻¹ * x ∈ frattini N := by
      have hinv : (y * x⁻¹)⁻¹ ∈ frattini N := inv_mem hyS
      have hre : (y * x⁻¹)⁻¹ = x * y⁻¹ := by group
      have hnorm : (frattini N).Normal := inferInstance
      have hconj := hnorm.conj_mem' (x * y⁻¹) (hre ▸ hinv) y
      simpa [mul_assoc] using hconj
    have hx : x = y * (y⁻¹ * x) := by group
    rw [hx]
    exact mul_mem (Subgroup.mem_sup_left hyM) (Subgroup.mem_sup_right hxy)
  have hM_top : M = ⊤ := eq_top_iff.mpr (le_of_eq (frattini_nongenerating hsup).symm)
  ext x
  have hx : x ∈ M := hM_top ▸ Subgroup.mem_top x
  exact hx

/-- **Abelian Schur-Zassenhaus complement conjugacy**: if `V ◁ G` is an abelian normal Hall
subgroup (`Nat.Coprime (Nat.card V) V.index`) and `K₀, K₁ ≤ G` are both complements to `V`,
then `K₀` and `K₁` are conjugate by an element of `V`! -/
lemma exists_conj_complement_of_abelian_coprime {G : Type*} [Group G] [Finite G]
    (V : Subgroup G) [V.Normal] [hVab : IsMulCommutative V]
    (hcop : Nat.Coprime (Nat.card V) V.index)
    (K₀ K₁ : Subgroup G) (h0 : V.IsComplement' K₀) (h1 : V.IsComplement' K₁) :
    ∃ v : V, K₀.map (MulAut.conj v.1).toMonoidHom = K₁ := by
  have hbij0 := (Subgroup.isComplement_iff_bijective V K₀).mp (Subgroup.isComplement'_def.mp h0)
  have hbij1 := (Subgroup.isComplement_iff_bijective V K₁).mp (Subgroup.isComplement'_def.mp h1)
  have hcardK0 : Nat.card K₀ = V.index := by
    have ha := Subgroup.card_mul_index V
    have hb : Nat.card V * Nat.card K₀ = Nat.card G := by
      rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ hbij0)]
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hb.trans ha.symm)
  have hcardK1 : Nat.card K₁ = V.index := by
    have ha := Subgroup.card_mul_index V
    have hb : Nat.card V * Nat.card K₁ = Nat.card G := by
      rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ hbij1)]
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hb.trans ha.symm)
  let decomp : K₀ → V × K₁ := fun k => (Equiv.ofBijective _ hbij1).symm k.1
  let f : K₀ → V := fun k => (decomp k).1
  let φ : K₀ → K₁ := fun k => (decomp k).2
  have hdecomp : ∀ k : K₀, (f k).1 * (φ k).1 = k.1 := fun k =>
    (Equiv.ofBijective _ hbij1).apply_symm_apply k.1
  let conjV : K₀ →* MulAut V :=
    { toFun := fun k =>
        { toFun := fun v => ⟨k.1 * v.1 * k.1⁻¹, Subgroup.Normal.conj_mem inferInstance v.1 v.2 k.1⟩
          invFun := fun v => ⟨k.1⁻¹ * v.1 * k.1, by
            have := Subgroup.Normal.conj_mem' (inferInstance : V.Normal) v.1 v.2 k.1
            simpa [mul_assoc] using this⟩
          left_inv := fun v => Subtype.ext (by group)
          right_inv := fun v => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by
            change k.1 * (a.1 * b.1) * k.1⁻¹ = (k.1 * a.1 * k.1⁻¹) * (k.1 * b.1 * k.1⁻¹); group) }
      map_one' := MulEquiv.ext fun v => Subtype.ext (by simp)
      map_mul' := fun k₁ k₂ => MulEquiv.ext fun v => Subtype.ext (by
        change (k₁.1 * k₂.1) * v.1 * (k₁.1 * k₂.1)⁻¹ = k₁.1 * (k₂.1 * v.1 * k₂.1⁻¹) * k₁.1⁻¹; group) }
  have hcocycle : ∀ k₁ k₂ : K₀, f (k₁ * k₂) = f k₁ * conjV k₁ (f k₂) := fun k₁ k₂ => by
    have hconj_φ : (conjV k₁ (f k₂)).1 = (φ k₁).1 * (f k₂).1 * (φ k₁).1⁻¹ := by
      change k₁.1 * (f k₂).1 * k₁.1⁻¹ = _
      rw [← hdecomp k₁]
      have hcomm : (f k₁).1 * ((φ k₁).1 * (f k₂).1 * (φ k₁).1⁻¹) =
          ((φ k₁).1 * (f k₂).1 * (φ k₁).1⁻¹) * (f k₁).1 := by
        have hmem : (φ k₁).1 * (f k₂).1 * (φ k₁).1⁻¹ ∈ V :=
          Subgroup.Normal.conj_mem inferInstance (f k₂).1 (f k₂).2 (φ k₁).1
        exact congr_arg Subtype.val (hVab.is_comm.comm (f k₁) ⟨_, hmem⟩)
      calc ((f k₁).1 * (φ k₁).1) * (f k₂).1 * ((f k₁).1 * (φ k₁).1)⁻¹
          = (f k₁).1 * ((φ k₁).1 * (f k₂).1 * (φ k₁).1⁻¹) * (f k₁).1⁻¹ := by group
        _ = ((φ k₁).1 * (f k₂).1 * (φ k₁).1⁻¹) * (f k₁).1 * (f k₁).1⁻¹ := by rw [hcomm]
        _ = (φ k₁).1 * (f k₂).1 * (φ k₁).1⁻¹ := by group
    have hmul_eq : (f k₁ * conjV k₁ (f k₂)).1 * (φ k₁ * φ k₂).1 = (k₁ * k₂).1 := by
      change ((f k₁).1 * (conjV k₁ (f k₂)).1) * ((φ k₁).1 * (φ k₂).1) = k₁.1 * k₂.1
      rw [hconj_φ, ← hdecomp k₁, ← hdecomp k₂]; group
    have hpair : decomp (k₁ * k₂) = (f k₁ * conjV k₁ (f k₂), φ k₁ * φ k₂) :=
      (Equiv.ofBijective _ hbij1).symm_apply_eq.mpr hmul_eq.symm
    exact congr_arg Prod.fst hpair
  let : CommGroup V := { (inferInstance : Group V) with mul_comm := hVab.is_comm.comm }
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  let w : V := ∏ k : K₀, f k
  have hconj_w : ∀ x : K₀, conjV x w = (f x)⁻¹ ^ (Nat.card K₀) * w := fun x => by
    dsimp only [w]
    rw [map_prod]
    have hterm : ∀ k : K₀, conjV x (f k) = (f x)⁻¹ * f (x * k) := fun k => by
      rw [hcocycle x k]; group
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    congr 1
    exact Fintype.prod_equiv (Equiv.mulLeft x) _ _ (fun _ => rfl)
  have hcopK : Nat.Coprime (Nat.card K₀) (Nat.card V) := hcardK0 ▸ hcop.symm
  have : NeZero (Nat.card V) := ⟨Nat.card_pos.ne'⟩
  let u : (ZMod (Nat.card V))ˣ := ZMod.unitOfCoprime (Nat.card K₀) hcopK
  let m : ℕ := (u⁻¹ : (ZMod (Nat.card V))ˣ).val.val
  have hm_pow : ∀ y : V, y ^ (Nat.card K₀ * m) = y := fun y => by
    have hmod : Nat.card K₀ * m ≡ 1 [MOD Nat.card V] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      have hu : ((Nat.card K₀ : ℕ) : ZMod (Nat.card V)) = u.val := rfl
      have hm : (m : ZMod (Nat.card V)) = (u⁻¹ : (ZMod (Nat.card V))ˣ).val := ZMod.natCast_zmod_val _
      rw [hu, hm, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hdiv : orderOf y ∣ Nat.card V := by
      let _ : Fintype V := Fintype.ofFinite V
      rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    have hmod_ord : Nat.card K₀ * m ≡ 1 [MOD orderOf y] := hmod.of_dvd hdiv
    simpa [pow_one] using pow_eq_pow_iff_modEq.mpr hmod_ord
  let v : V := w ^ m
  refine ⟨v⁻¹, ?_⟩
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨x, hx, rfl⟩
    let k : K₀ := ⟨x, hx⟩
    have hconj_v : conjV k v = (f k)⁻¹ * v := by
      have h1 : conjV k v = (conjV k w) ^ m := map_pow (conjV k) w m
      rw [h1, hconj_w k, mul_pow, ← pow_mul, hm_pow (f k)⁻¹]
    have hval : (conjV k v).1 = (f k)⁻¹.1 * v.1 := congr_arg Subtype.val hconj_v
    change (v⁻¹ : V).1 * k.1 * (v⁻¹ : V).1⁻¹ ∈ K₁
    have hv_inv : (v⁻¹ : V).1 = v.1⁻¹ := rfl
    rw [hv_inv, inv_inv]
    have hcomm_fv : v.1⁻¹ * (f k)⁻¹.1 = (f k)⁻¹.1 * v.1⁻¹ :=
      congr_arg Subtype.val (mul_comm v⁻¹ (f k)⁻¹)
    have heq_φ : v.1⁻¹ * k.1 * v.1 = (φ k).1 := by
      have hkv : k.1 * v.1 * k.1⁻¹ = (f k)⁻¹.1 * v.1 := hval
      calc v.1⁻¹ * k.1 * v.1
          = v.1⁻¹ * (k.1 * v.1 * k.1⁻¹) * k.1 := by group
        _ = v.1⁻¹ * ((f k)⁻¹.1 * v.1) * k.1 := by rw [hkv]
        _ = (v.1⁻¹ * (f k)⁻¹.1) * v.1 * k.1 := by group
        _ = ((f k)⁻¹.1 * v.1⁻¹) * v.1 * k.1 := by rw [hcomm_fv]
        _ = (f k)⁻¹.1 * k.1 := by group
        _ = (f k)⁻¹.1 * ((f k).1 * (φ k).1) := by rw [hdecomp k]
        _ = (φ k).1 := by rw [Subgroup.coe_inv]; group
    rw [heq_φ]
    exact (φ k).2
  · rw [Nat.card_congr (K₀.equivMapOfInjective (MulAut.conj (v⁻¹ : V).1).toMonoidHom (MulAut.conj _).injective).toEquiv.symm,
      hcardK0, hcardK1]

/-- Elementary abelian `p`-group of order `p^d` is isomorphic to `Multiplicative (Fin d → ZMod p)`. -/
private lemma elemAb_iso_fin_of_card {V : Type*} [Group V] [Finite V]
    (p d : ℕ) [Fact p.Prime] (hVab : IsMulCommutative V) (hVexp : ∀ v : V, v ^ p = 1)
    (hVcard : Nat.card V = p ^ d) :
    Nonempty (V ≃* Multiplicative (Fin d → ZMod p)) := by
  have hp : p.Prime := Fact.out
  let : CommGroup V := { (inferInstance : Group V) with mul_comm := hVab.is_comm.comm }
  let _ : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule (fun a =>
    show Additive.ofMul (a.toMul ^ p) = Additive.ofMul 1 from congr_arg Additive.ofMul (hVexp a.toMul))
  let I : Type _ := Module.Basis.ofVectorSpaceIndex (ZMod p) (Additive V)
  let B : Module.Basis I (ZMod p) (Additive V) := Module.Basis.ofVectorSpace (ZMod p) (Additive V)
  let finI : Fintype I := Fintype.ofFinite I
  let r := @Fintype.card I finI
  let v : I ≃ Fin r := @Fintype.equivFin I finI
  let l : Additive V ≃+ (Fin r → ZMod p) := (B.reindex v).equivFun.toAddEquiv
  let e : V ≃* Multiplicative (Fin r → ZMod p) :=
    (MulEquiv.multiplicativeAdditive (H := V)).symm.trans l.toMultiplicative
  have hcard_r : Nat.card V = p ^ r := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; simp [ZMod.card]
  have hdr : r = d := Nat.pow_right_injective hp.one_lt (hcard_r.symm.trans hVcard)
  subst hdr
  exact ⟨e⟩

end CoprimeHelpers

/-! ## Section 2: Lemma 3.2 (Split Helper Lemmas & Main Theorem) -/

section Lemma32

private lemma sylow_mem_smul_iff {G : Type*} [Group G] {p : ℕ} (g : G) (P : Sylow p G) (z : G) :
    z ∈ ((g • P : Sylow p G) : Subgroup G) ↔ g⁻¹ * z * g ∈ (P : Subgroup G) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
  change z ∈ Subgroup.map (MulAut.conj g).toMonoidHom (P : Subgroup G) ↔ _
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa [MulAut.conj_apply, mul_assoc] using hx
  · intro hz; exact ⟨g⁻¹ * z * g, hz, by simp [MulAut.conj_apply, mul_assoc]⟩

private lemma lem32_part1b {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    ∀ P : Sylow p G, ∀ PX : Sylow p (G ⧸ corePPrimeSubgroup G p),
      InSolvableSylowTable p P ↔ InSolvableSylowTable p PX := by
  let O := corePPrimeSubgroup G p
  let X := G ⧸ O
  have hO_cop : Nat.Coprime (Nat.card O) p := coprime_card_corePPrimeSubgroup p
  intro P PX
  let π : G →* X := QuotientGroup.mk' O
  let P1 : Sylow p X := P.mapSurjective (QuotientGroup.mk'_surjective O)
  have hP_disj : (P : Subgroup G) ⊓ O = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    obtain ⟨k, hk⟩ := P.isPGroup'.exists_orderOf_eq_pow ⟨x, hx.1⟩
    have hord_p : orderOf x = p ^ k :=
      (orderOf_injective (P : Subgroup G).subtype Subtype.val_injective ⟨x, hx.1⟩).trans hk
    have hord_O : orderOf x ∣ Nat.card O := by
      let _ : Fintype O := Fintype.ofFinite O
      have heq : orderOf x = orderOf (⟨x, hx.2⟩ : O) :=
        orderOf_injective O.subtype Subtype.val_injective ⟨x, hx.2⟩
      rw [heq, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    have hcop_ord : Nat.Coprime (orderOf x) (Nat.card O) := by
      rw [hord_p]; exact hO_cop.symm.pow_left k
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop_ord (dvd_refl _) hord_O)
  let fP : P →* P1 :=
    { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
  have hfP_bij : Function.Bijective fP := by
    refine ⟨fun x y h => ?_, fun ⟨y, ⟨x, hx, hxy⟩⟩ => ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
    have h1 : π (x.1⁻¹ * y.1) = 1 := by
      have hxy : π x.1 = π y.1 := congr_arg Subtype.val h
      rw [map_mul, map_inv, hxy, inv_mul_cancel]
    have hmemO : x.1⁻¹ * y.1 ∈ O := (QuotientGroup.eq_one_iff _).mp h1
    have hmemP : x.1⁻¹ * y.1 ∈ (P : Subgroup G) := mul_mem (inv_mem x.2) y.2
    have h1' : x.1⁻¹ * y.1 = 1 := by
      have : x.1⁻¹ * y.1 ∈ (P : Subgroup G) ⊓ O := ⟨hmemP, hmemO⟩
      rwa [hP_disj, Subgroup.mem_bot] at this
    exact Subtype.ext (inv_mul_eq_one.mp h1')
  let eP : P ≃* P1 := MulEquiv.ofBijective fP hfP_bij
  have hLift : ∀ nbar : Subgroup.normalizer ((P1 : Subgroup X) : Set X),
      ∃ n : Subgroup.normalizer ((P : Subgroup G) : Set G), π n.1 = nbar.1 := by
    intro nbar
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective nbar.1
    let PO : Subgroup G := (P : Subgroup G) ⊔ O
    have hP_le : (P : Subgroup G) ≤ PO := le_sup_left
    let Pg : Subgroup G := (P : Subgroup G).map (MulAut.conj g).toMonoidHom
    have hPg_le : Pg ≤ PO := by
      rintro _ ⟨x, hx, rfl⟩
      have hπ : π (g * x * g⁻¹) ∈ (P1 : Subgroup X) := by
        have : π (g * x * g⁻¹) = nbar.1 * π x * nbar.1⁻¹ := by
          rw [← hg]
          change QuotientGroup.mk' O (g * x * g⁻¹) =
            QuotientGroup.mk' O g * QuotientGroup.mk' O x * (QuotientGroup.mk' O g)⁻¹
          simp [map_mul, map_inv]
        rw [this]
        exact (Subgroup.mem_normalizer_iff.mp nbar.2 (π x)).mp ⟨x, hx, rfl⟩
      rcases hπ with ⟨y, hy, hyx⟩
      have hdiff : y⁻¹ * (g * x * g⁻¹) ∈ O := (QuotientGroup.eq_one_iff _).mp (by
        change π (y⁻¹ * (g * x * g⁻¹)) = 1; rw [map_mul, map_inv, hyx, inv_mul_cancel])
      have heq : g * x * g⁻¹ = y * (y⁻¹ * (g * x * g⁻¹)) := by group
      change g * x * g⁻¹ ∈ PO
      rw [heq]
      exact mul_mem (Subgroup.mem_sup_left hy) (Subgroup.mem_sup_right hdiff)
    have hcard_PO : Nat.card PO = Nat.card P * Nat.card O := by
      have h2 := O.relIndex_mul_card PO
      rw [inf_eq_left.mpr (le_sup_right : O ≤ PO)] at h2
      change O.relIndex ((P : Subgroup G) ⊔ O) * Nat.card O = Nat.card PO at h2
      rw [sup_comm, Subgroup.relIndex_sup_left] at h2
      have h3 := O.relIndex_mul_card (P : Subgroup G)
      rw [inf_comm, hP_disj, Subgroup.card_bot, mul_one] at h3
      rw [← h2, h3]
    let P_in_PO : Sylow p PO :=
      { toSubgroup := (P : Subgroup G).subgroupOf PO
        isPGroup' := P.isPGroup'.of_injective
          { toFun := fun x => ⟨x.1.1, x.2⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
          (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun x : P => x.1) h)))
        is_maximal' := by
          intro Q hQp hle
          refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
          have hcard1 : Nat.card ((P : Subgroup G).subgroupOf PO) = Nat.card P :=
            Nat.card_congr
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun y => ⟨⟨y.1, hP_le y.2⟩, y.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          have hdvdQ : Nat.card Q ∣ Nat.card P * Nat.card O := hcard_PO ▸ Subgroup.card_subgroup_dvd_card Q
          obtain ⟨k, hk⟩ := hQp.exists_card_eq
          have hcopQ : Nat.Coprime (Nat.card Q) (Nat.card O) := by rw [hk]; exact hO_cop.symm.pow_left k
          rw [hcard1]; exact Nat.le_of_dvd Nat.card_pos (hcopQ.dvd_of_dvd_mul_right hdvdQ) }
    let Pg_in_PO : Sylow p PO :=
      { toSubgroup := Pg.subgroupOf PO
        isPGroup' := (P.isPGroup'.map (MulAut.conj g).toMonoidHom).of_injective
          { toFun := fun x => ⟨x.1.1, x.2⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
          (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun x : Pg => x.1) h)))
        is_maximal' := by
          intro Q hQp hle
          refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
          have hcard1 : Nat.card (Pg.subgroupOf PO) = Nat.card P := by
            have ha : Nat.card (Pg.subgroupOf PO) = Nat.card Pg :=
              Nat.card_congr
                { toFun := fun x => ⟨x.1.1, x.2⟩
                  invFun := fun y => ⟨⟨y.1, hPg_le y.2⟩, y.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [ha]
            exact (Nat.card_congr ((P : Subgroup G).equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).toEquiv).symm
          have hdvdQ : Nat.card Q ∣ Nat.card P * Nat.card O := hcard_PO ▸ Subgroup.card_subgroup_dvd_card Q
          obtain ⟨k, hk⟩ := hQp.exists_card_eq
          have hcopQ : Nat.Coprime (Nat.card Q) (Nat.card O) := by rw [hk]; exact hO_cop.symm.pow_left k
          rw [hcard1]; exact Nat.le_of_dvd Nat.card_pos (hcopQ.dvd_of_dvd_mul_right hdvdQ) }
    obtain ⟨⟨c, hc⟩, hconj⟩ := MulAction.exists_smul_eq PO Pg_in_PO P_in_PO
    have hc_decomp : ∃ a ∈ (P : Subgroup G), ∃ o ∈ O, c = a * o := by
      have hπc : π c ∈ (P1 : Subgroup X) := by
        have hle : PO ≤ (P1 : Subgroup X).comap π :=
          sup_le (fun a ha => ⟨a, ha, rfl⟩) (fun o ho => by
            change π o ∈ (P1 : Subgroup X)
            have : π o = 1 := (QuotientGroup.eq_one_iff o).mpr ho
            rw [this]; exact (P1 : Subgroup X).one_mem)
        exact hle hc
      rcases hπc with ⟨a, ha, hac⟩
      refine ⟨a, ha, a⁻¹ * c, (QuotientGroup.eq_one_iff _).mp (by
        change π (a⁻¹ * c) = 1; rw [map_mul, map_inv, hac, inv_mul_cancel]), by group⟩
    rcases hc_decomp with ⟨a, ha, o, ho, rfl⟩
    have hcg_norm : a * o * g ∈ Subgroup.normalizer ((P : Subgroup G) : Set G) := by
      rw [Subgroup.mem_normalizer_iff]; intro x
      constructor
      · intro hx
        have h1 : (⟨g * x * g⁻¹, hPg_le ⟨x, hx, rfl⟩⟩ : PO) ∈ (Pg_in_PO : Subgroup PO) := ⟨x, hx, rfl⟩
        have h2 : (⟨a * o, hc⟩ : PO) * ⟨g * x * g⁻¹, hPg_le ⟨x, hx, rfl⟩⟩ * (⟨a * o, hc⟩ : PO)⁻¹ ∈ (P_in_PO : Subgroup PO) := by
          rw [← hconj, sylow_mem_smul_iff]
          convert h1 using 1
          apply Subtype.ext
          change (a * o)⁻¹ * ((a * o) * (g * x * g⁻¹) * (a * o)⁻¹) * (a * o) = g * x * g⁻¹
          group
        have h3 : a * o * (g * x * g⁻¹) * (a * o)⁻¹ ∈ (P : Subgroup G) := h2
        simpa [mul_assoc] using h3
      · intro hx
        have h1 : (⟨(a * o * g) * x * (a * o * g)⁻¹, hP_le hx⟩ : PO) ∈ (P_in_PO : Subgroup PO) := hx
        rw [← hconj, sylow_mem_smul_iff] at h1
        rcases h1 with ⟨y, hy, hyx⟩
        have h3 : g * y * g⁻¹ = (a * o)⁻¹ * ((a * o * g) * x * (a * o * g)⁻¹) * (a * o) := hyx
        have hxy : y = x := by
          have h4 : g * y * g⁻¹ = g * x * g⁻¹ := by rw [h3]; group
          calc y = g⁻¹ * (g * y * g⁻¹) * g := by group
            _ = g⁻¹ * (g * x * g⁻¹) * g := by rw [h4]
            _ = x := by group
        exact hxy ▸ hy
    have hog_norm : o * g ∈ Subgroup.normalizer ((P : Subgroup G) : Set G) := by
      have h1 : a⁻¹ * (a * o * g) ∈ Subgroup.normalizer ((P : Subgroup G) : Set G) :=
        mul_mem (Subgroup.le_normalizer (inv_mem ha)) hcg_norm
      simpa [mul_assoc] using h1
    refine ⟨⟨o * g, hog_norm⟩, ?_⟩
    change QuotientGroup.mk' O (o * g) = nbar.1
    rw [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff o).mpr ho, one_mul,
      QuotientGroup.mk'_apply, hg]
  have hP_P1 : InSolvableSylowTable p P ↔ InSolvableSylowTable p P1 := by
    refine inTableForAction_iff_of_equiv eP ?_ ?_
    · intro n
      have hn1 : π n.1 ∈ Subgroup.normalizer ((P1 : Subgroup X) : Set X) := by
        rw [Subgroup.mem_normalizer_iff]; intro y
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨n.1 * x * n.1⁻¹, (Subgroup.mem_normalizer_iff.mp n.2 x).mp hx, ?_⟩
          change π (n.1 * x * n.1⁻¹) = π n.1 * π x * (π n.1)⁻¹
          simp [map_mul, map_inv]
        · intro hy
          rcases hy with ⟨x, hx, hxy⟩
          have hy' : y = π (n.1⁻¹ * x * n.1) := by
            rw [map_mul, map_mul, map_inv, hxy]; group
          rw [hy']
          have hmem : n.1⁻¹ * x * n.1 ∈ (P : Subgroup G) := by
            have h := (Subgroup.mem_normalizer_iff.mp (inv_mem n.2) x).mp hx
            simpa [mul_assoc] using h
          exact ⟨n.1⁻¹ * x * n.1, hmem, rfl⟩
      refine ⟨⟨π n.1, hn1⟩, fun x => Subtype.ext ?_⟩
      change π (n.1 * x.1 * n.1⁻¹) = π n.1 * π x.1 * (π n.1)⁻¹
      simp [map_mul, map_inv]
    · intro nbar
      obtain ⟨n, hn⟩ := hLift nbar
      refine ⟨n, fun x => Subtype.ext ?_⟩
      change π (n.1 * x.1 * n.1⁻¹) = nbar.1 * π x.1 * nbar.1⁻¹
      rw [← hn]; simp [map_mul, map_inv]
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X P1 PX
  have hy_iff : ∀ z : X, z ∈ (PX : Subgroup X) ↔ g⁻¹ * z * g ∈ (P1 : Subgroup X) := fun z => by
    rw [← hg, sylow_mem_smul_iff]
  let e1X : P1 ≃* PX :=
    { toFun := fun x => ⟨g * x.1 * g⁻¹, (hy_iff _).mpr (by simp [mul_assoc, x.2])⟩
      invFun := fun y => ⟨g⁻¹ * y.1 * g, (hy_iff y.1).mp y.2⟩
      left_inv := fun x => Subtype.ext (by group)
      right_inv := fun y => Subtype.ext (by group)
      map_mul' := fun x y => Subtype.ext (by
        change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group) }
  have hP1_PX : InSolvableSylowTable p P1 ↔ InSolvableSylowTable p PX := by
    refine inTableForAction_iff_of_equiv e1X ?_ ?_
    · intro n
      have hng : g * n.1 * g⁻¹ ∈ Subgroup.normalizer ((PX : Subgroup X) : Set X) := by
        rw [Subgroup.mem_normalizer_iff]; intro y
        rw [hy_iff, hy_iff]
        have h1 : g⁻¹ * ((g * n.1 * g⁻¹) * y * (g * n.1 * g⁻¹)⁻¹) * g = n.1 * (g⁻¹ * y * g) * n.1⁻¹ := by group
        rw [h1]
        exact Subgroup.mem_normalizer_iff.mp n.2 (g⁻¹ * y * g)
      refine ⟨⟨g * n.1 * g⁻¹, hng⟩, fun x => Subtype.ext ?_⟩
      change g * (n.1 * x.1 * n.1⁻¹) * g⁻¹ = (g * n.1 * g⁻¹) * (g * x.1 * g⁻¹) * (g * n.1 * g⁻¹)⁻¹
      group
    · intro n
      have hng : g⁻¹ * n.1 * g ∈ Subgroup.normalizer ((P1 : Subgroup X) : Set X) := by
        rw [Subgroup.mem_normalizer_iff]; intro x
        have h1 := Subgroup.mem_normalizer_iff.mp n.2 (g * x * g⁻¹)
        rw [hy_iff, hy_iff] at h1
        have ha : g⁻¹ * (g * x * g⁻¹) * g = x := by group
        have hb : g⁻¹ * (n.1 * (g * x * g⁻¹) * n.1⁻¹) * g = (g⁻¹ * n.1 * g) * x * (g⁻¹ * n.1 * g)⁻¹ := by group
        rwa [ha, hb] at h1
      refine ⟨⟨g⁻¹ * n.1 * g, hng⟩, fun x => Subtype.ext ?_⟩
      change g * ((g⁻¹ * n.1 * g) * x.1 * (g⁻¹ * n.1 * g)⁻¹) * g⁻¹ = n.1 * (g * x.1 * g⁻¹) * n.1⁻¹
      group
  exact hP_P1.trans hP1_PX

private lemma lem32_part2b {X : Type*} [Group X] [Finite X]
    (hX_solv : Group.IsSolvable X) (p : ℕ) [Fact p.Prime]
    (hN_eq_F : corePSubgroup X p = fittingSubgroup X) :
    let N := corePSubgroup X p
    let ΦN : Subgroup X := (frattini N).map N.subtype
    ∀ g : X, (∀ n : N, g * n.1 * g⁻¹ * n.1⁻¹ ∈ ΦN) → g ∈ N := by
  have hp : p.Prime := Fact.out
  let N := corePSubgroup X p
  let ΦN : Subgroup X := (frattini N).map N.subtype
  have hΦN_norm : ΦN.Normal := normal_map_subtype_of_characteristic N (frattini N) inferInstance
  have hNp : IsPGroup p N := isPGroup_corePSubgroup p
  let K : Subgroup X :=
    { carrier := {g : X | ∀ n : N, g * n.1 * g⁻¹ * n.1⁻¹ ∈ ΦN}
      one_mem' := fun n => by simp [ΦN]
      mul_mem' {a b} ha hb n := by
        have h1 : (a * b) * n.1 * (a * b)⁻¹ * n.1⁻¹ =
            (a * (b * n.1 * b⁻¹ * n.1⁻¹) * a⁻¹) * (a * n.1 * a⁻¹ * n.1⁻¹) := by group
        rw [h1]
        exact mul_mem (hΦN_norm.conj_mem _ (hb n) a) (ha n)
      inv_mem' {a} ha n := by
        let m : N := ⟨a⁻¹ * n.1 * a, by
          have := (corePSubgroup_normal X p).conj_mem' n.1 n.2 a; simpa [mul_assoc] using this⟩
        have h1 : a⁻¹ * n.1 * (a⁻¹)⁻¹ * n.1⁻¹ = (a * m.1 * a⁻¹ * m.1⁻¹)⁻¹ := by
          change a⁻¹ * n.1 * (a⁻¹)⁻¹ * n.1⁻¹ = (a * (a⁻¹ * n.1 * a) * a⁻¹ * (a⁻¹ * n.1 * a)⁻¹)⁻¹
          group
        show a⁻¹ * n.1 * (a⁻¹)⁻¹ * n.1⁻¹ ∈ ΦN
        rw [h1]
        exact inv_mem (ha m) }
  have hK_norm : K.Normal := ⟨fun k hk g n => by
    let m : N := ⟨g⁻¹ * n.1 * g, by
      have := (corePSubgroup_normal X p).conj_mem' n.1 n.2 g; simpa [mul_assoc] using this⟩
    have h1 : (g * k * g⁻¹) * n.1 * (g * k * g⁻¹)⁻¹ * n.1⁻¹ =
        g * (k * m.1 * k⁻¹ * m.1⁻¹) * g⁻¹ := by
      change (g * k * g⁻¹) * n.1 * (g * k * g⁻¹)⁻¹ * n.1⁻¹ =
        g * (k * (g⁻¹ * n.1 * g) * k⁻¹ * (g⁻¹ * n.1 * g)⁻¹) * g⁻¹
      group
    show (g * k * g⁻¹) * n.1 * (g * k * g⁻¹)⁻¹ * n.1⁻¹ ∈ ΦN
    rw [h1]
    exact hΦN_norm.conj_mem _ (hk m) g⟩
  have hKp : IsPGroup p K := by
    rw [isPGroup_iff_primeFactors_card_subset hp.ne_zero]
    intro q hq
    obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
    have hqp : q = p := by
      by_contra hqp
      have : Fact q.Prime := ⟨hq_prime⟩
      obtain ⟨⟨g, hgK⟩, hg_ord⟩ := exists_prime_orderOf_dvd_card' q hq_dvd
      have hg_ordX : orderOf g = q :=
        (orderOf_injective K.subtype Subtype.val_injective ⟨g, hgK⟩).trans hg_ord
      let α : MulAut N :=
        { toFun := fun n => ⟨g * n.1 * g⁻¹, (corePSubgroup_normal X p).conj_mem n.1 n.2 g⟩
          invFun := fun n => ⟨g⁻¹ * n.1 * g, by
            have := (corePSubgroup_normal X p).conj_mem' n.1 n.2 g; simpa [mul_assoc] using this⟩
          left_inv := fun n => Subtype.ext (by group)
          right_inv := fun n => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by
            change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
      have hαq : α ^ q = 1 := by
        apply MulEquiv.ext; intro n
        have hpow : ∀ k : ℕ, (α ^ k) n = ⟨g ^ k * n.1 * (g ^ k)⁻¹,
            (corePSubgroup_normal X p).conj_mem n.1 n.2 (g ^ k)⟩ := fun k => by
          induction k with
          | zero => apply Subtype.ext; simp
          | succ k ih =>
            rw [pow_succ', MulAut.mul_apply, ih]
            apply Subtype.ext
            change g * (g ^ k * n.1 * (g ^ k)⁻¹) * g⁻¹ = g ^ (k + 1) * n.1 * (g ^ (k + 1))⁻¹
            rw [pow_succ']; group
        rw [hpow q]
        apply Subtype.ext
        change g ^ q * n.1 * (g ^ q)⁻¹ = n.1
        rw [← hg_ordX, pow_orderOf_eq_one]; simp
      have hfrat : ∀ n : N, α n * n⁻¹ ∈ frattini N := fun n => by
        rcases hgK n with ⟨u, hu, hun⟩
        have hu_eq : u = α n * n⁻¹ := Subtype.ext hun
        rwa [← hu_eq]
      have hα1 : α = 1 := burnside_coprime_aut_frattini hqp hNp α hαq hfrat
      have hg_cent : g ∈ Subgroup.centralizer (N : Set X) := by
        rw [Subgroup.mem_centralizer_iff]; intro x hx
        have h1 : α ⟨x, hx⟩ = ⟨x, hx⟩ := by rw [hα1]; rfl
        have h2 : g * x * g⁻¹ = x := congr_arg Subtype.val h1
        calc x * g = (g * x * g⁻¹) * g := by rw [h2]
          _ = g * x := by group
      have hgN : g ∈ N := by
        have hEq : N = fittingSubgroup X := hN_eq_F
        rw [hEq]; exact centralizer_fittingSubgroup_le_of_isSolvable hX_solv (hEq ▸ hg_cent)
      obtain ⟨k, hk⟩ := hNp.exists_orderOf_eq_pow ⟨g, hgN⟩
      have hord_p : orderOf g = p ^ k :=
        (orderOf_injective N.subtype Subtype.val_injective ⟨g, hgN⟩).trans hk
      have hdvd_p : q ∣ p := hq_prime.dvd_of_dvd_pow (by rw [← hord_p, hg_ordX])
      exact hqp ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hdvd_p)
    rw [hqp]
    exact Nat.mem_primeFactors.mpr ⟨hp, dvd_refl p, hp.ne_zero⟩
  exact fun g hg => le_corePSubgroup hK_norm hKp hg

private lemma lem32_part2c {X : Type*} [Group X] [Finite X] (p : ℕ) [Fact p.Prime]
    (hN_ne_bot : corePSubgroup X p ≠ ⊥)
    (hPart2b : ∀ g : X, (∀ n : corePSubgroup X p, g * n.1 * g⁻¹ * n.1⁻¹ ∈
      (frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype) → g ∈ corePSubgroup X p) :
    IsCyclic (corePSubgroup X p) → ¬ p ∣ Nat.card (X ⧸ corePSubgroup X p) := by
  have hp : p.Prime := Fact.out
  let N := corePSubgroup X p
  let H := X ⧸ N
  have hNp : IsPGroup p N := isPGroup_corePSubgroup p
  intro hN_cyc
  have : IsCyclic N := hN_cyc
  let Q := N ⧸ frattini N
  let actQ : X →* MulAut Q :=
    { toFun := fun g =>
        let φg : MulAut N :=
          { toFun := fun n => ⟨g * n.1 * g⁻¹, (corePSubgroup_normal X p).conj_mem n.1 n.2 g⟩
            invFun := fun n => ⟨g⁻¹ * n.1 * g, by
              have := (corePSubgroup_normal X p).conj_mem' n.1 n.2 g; simpa [mul_assoc] using this⟩
            left_inv := fun n => Subtype.ext (by group)
            right_inv := fun n => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by
              change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
        QuotientGroup.congr (frattini N) (frattini N) φg
          ((Subgroup.characteristic_iff_map_eq.mp (inferInstance : (frattini N).Characteristic)) φg)
      map_one' := MulEquiv.ext fun q => by
        obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
        change QuotientGroup.mk (⟨1 * n.1 * 1⁻¹, _⟩ : N) = QuotientGroup.mk n
        simp
      map_mul' := fun g₁ g₂ => MulEquiv.ext fun q => by
        obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
        change QuotientGroup.mk (⟨(g₁ * g₂) * n.1 * (g₁ * g₂)⁻¹, _⟩ : N) =
          QuotientGroup.mk (⟨g₁ * (g₂ * n.1 * g₂⁻¹) * g₁⁻¹, _⟩ : N)
        congr 1; apply Subtype.ext; group }
  have hker_le : actQ.ker ≤ N := fun g hg => by
    apply hPart2b g; intro n
    have h1 : actQ g (QuotientGroup.mk n) = QuotientGroup.mk n := by rw [hg]; rfl
    have h2 : (⟨g * n.1 * g⁻¹, (corePSubgroup_normal X p).conj_mem n.1 n.2 g⟩ : N) * n⁻¹ ∈ frattini N := by
      have h3 : n⁻¹ * ⟨g * n.1 * g⁻¹, _⟩ ∈ frattini N := QuotientGroup.eq.mp h1.symm
      have hnorm : (frattini N).Normal := inferInstance
      have h4 := hnorm.conj_mem _ h3 n
      simpa [mul_assoc] using h4
    exact ⟨_, h2, rfl⟩
  have hN_le_ker : N ≤ actQ.ker := fun g hg => by
    apply MulEquiv.ext; intro q
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (⟨g * n.1 * g⁻¹, _⟩ : N) = QuotientGroup.mk n
    have hcomm : g * n.1 = n.1 * g := congr_arg Subtype.val (hN_cyc.isMulCommutative.is_comm.comm ⟨g, hg⟩ n)
    have heq : (⟨g * n.1 * g⁻¹, (corePSubgroup_normal X p).conj_mem n.1 n.2 g⟩ : N) = n :=
      Subtype.ext (by change g * n.1 * g⁻¹ = n.1; rw [hcomm]; group)
    rw [heq]
  have hker_eq : actQ.ker = N := le_antisymm hker_le hN_le_ker
  have hH_dvd_aut : Nat.card H ∣ Nat.card (MulAut Q) := by
    let eH : H ≃* actQ.range :=
      (QuotientGroup.quotientMulEquivOfEq hker_eq.symm).trans (QuotientGroup.quotientKerEquivRange actQ)
    rw [Nat.card_congr eH.toEquiv]
    exact Subgroup.card_subgroup_dvd_card actQ.range
  have hQ_cyc : IsCyclic Q := by
    obtain ⟨gN, hgN⟩ := hN_cyc
    exact ⟨QuotientGroup.mk gN, fun q => by
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨k, hk⟩ := hgN n
      have hk' : gN ^ k = n := hk
      exact ⟨k, by change (QuotientGroup.mk gN : Q) ^ k = QuotientGroup.mk n; rw [← QuotientGroup.mk_zpow, hk']⟩⟩
  have hQ_card : Nat.card Q = p := by
    have hQ_p : IsPGroup p Q := hNp.to_quotient (frattini N)
    have hQ_exp : ∀ q : Q, q ^ p = 1 := fun q => by
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
      change QuotientGroup.mk (n ^ p) = (1 : Q)
      rw [QuotientGroup.eq_one_iff]
      exact power_subgroup_le_frattini hNp (Subgroup.subset_closure ⟨n, rfl⟩)
    have hQ_le : Nat.card Q ≤ p := by
      rw [← IsCyclic.exponent_eq_card]
      exact Nat.le_of_dvd hp.pos (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hQ_exp)
    have hQ_ne1 : Nat.card Q ≠ 1 := by
      intro h1
      have hfrat_top : frattini N = ⊤ := by
        rw [← Subgroup.index_eq_one, Subgroup.index_eq_card]; exact h1
      have hbot_top : (⊥ : Subgroup N) = ⊤ := frattini_nongenerating (by rw [bot_sup_eq, hfrat_top])
      apply hN_ne_bot; rw [eq_bot_iff]; intro x hx
      have hmem : (⟨x, hx⟩ : N) ∈ (⊥ : Subgroup N) := hbot_top.symm ▸ Subgroup.mem_top _
      exact congr_arg Subtype.val hmem
    rcases hQ_p.card_eq_or_dvd with h1 | hdvd
    · exact absurd h1 hQ_ne1
    · exact le_antisymm hQ_le (Nat.le_of_dvd Nat.card_pos hdvd)
  have hAut_card : Nat.card (MulAut Q) ≤ p - 1 := by
    obtain ⟨gQ, hgQ⟩ := hQ_cyc
    let fInj : MulAut Q → {q : Q // q ≠ 1} := fun τ =>
      ⟨τ gQ, fun h0 => by
        have hg1 : gQ = 1 := τ.injective (h0.trans (map_one τ).symm)
        have hcard1 : Nat.card Q = 1 := by
          rw [Nat.card_eq_one_iff_unique]
          exact ⟨⟨fun x y => by
            obtain ⟨i, rfl⟩ := hgQ x; obtain ⟨j, rfl⟩ := hgQ y; simp [hg1]⟩, ⟨1⟩⟩
        have := hp.two_le; omega⟩
    have hfInj : Function.Injective fInj := fun τ₁ τ₂ h => by
      have hg_eq : τ₁ gQ = τ₂ gQ := congr_arg Subtype.val h
      apply MulEquiv.ext; intro y
      obtain ⟨k, rfl⟩ := hgQ y
      rw [map_zpow, map_zpow, hg_eq]
    have hle := Nat.card_le_card_of_injective fInj hfInj
    have hcard_ne1 : Nat.card {q : Q // q ≠ 1} = p - 1 := by
      let _ : Fintype Q := Fintype.ofFinite Q
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        ← Nat.card_eq_fintype_card, hQ_card]
    rwa [hcard_ne1] at hle
  intro hdvd_H
  have hdvd_Aut : p ∣ Nat.card (MulAut Q) := hdvd_H.trans hH_dvd_aut
  have hle : p ≤ Nat.card (MulAut Q) := Nat.le_of_dvd Nat.card_pos hdvd_Aut
  have := hp.two_le
  omega

private lemma lem32_part2d {X : Type*} [Group X] [Finite X] (p : ℕ) [Fact p.Prime]
    (hPart2c : IsCyclic (corePSubgroup X p) → ¬ p ∣ Nat.card (X ⧸ corePSubgroup X p)) :
    ∀ P : Sylow p X, ¬ (P : Subgroup X).Normal →
      p ∣ Nat.card (X ⧸ corePSubgroup X p) ∧ 2 ≤ genRank p (corePSubgroup X p) := by
  have hp : p.Prime := Fact.out
  let N := corePSubgroup X p
  let H := X ⧸ N
  let d := genRank p N
  have hNp : IsPGroup p N := isPGroup_corePSubgroup p
  intro P hP_nn
  have hN_le_P : N ≤ (P : Subgroup X) := hNp.le_sylow_of_normal P
  have hN_lt_P : N < (P : Subgroup X) := lt_of_le_of_ne hN_le_P (fun h => hP_nn (h ▸ corePSubgroup_normal X p))
  have hcard_lt : Nat.card N < Nat.card P := by
    let _ : Fintype X := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_lt_of_injective_not_surjective
      (fun x : N => (⟨x.1, hN_le_P x.2⟩ : P))
      (fun a b h => Subtype.ext (congr_arg (fun x : P => x.1) h)) ?_
    intro hsurj; apply hN_lt_P.ne; apply le_antisymm hN_le_P
    intro x hx; obtain ⟨⟨y, hy⟩, hyx⟩ := hsurj ⟨x, hx⟩
    have : y = x := congr_arg Subtype.val hyx; rwa [← this]
  have hp_dvd_H : p ∣ Nat.card H := by
    let N_in_P : Subgroup P := N.subgroupOf (P : Subgroup X)
    have hcard_NP : Nat.card N_in_P = Nat.card N :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hN_le_P y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hidx_gt1 : 1 < N_in_P.index := by
      have h1 := Subgroup.card_mul_index N_in_P
      rw [hcard_NP] at h1
      have hpos : 0 < Nat.card N := Nat.card_pos
      nlinarith
    obtain ⟨k, hk⟩ := P.isPGroup'.index N_in_P
    have hp_dvd_idx : p ∣ N_in_P.index := by
      cases k with
      | zero => simp [hk] at hidx_gt1
      | succ m => rw [hk, pow_succ]; exact dvd_mul_left p _
    have hidx_dvd : N_in_P.index ∣ N.index := by
      have h1 := Subgroup.card_mul_index N_in_P
      have h2 := Subgroup.card_mul_index N
      rw [hcard_NP] at h1
      have hPX : Nat.card P ∣ Nat.card X := Subgroup.card_subgroup_dvd_card (P : Subgroup X)
      rw [← h1, ← h2] at hPX
      exact (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp hPX
    rw [← Subgroup.index_eq_card]
    exact hp_dvd_idx.trans hidx_dvd
  have hN_nc : ¬ IsCyclic N := fun hcyc => hPart2c hcyc hp_dvd_H
  have hd_ge2 : 2 ≤ d := by
    obtain ⟨k, hk⟩ := (hNp.to_quotient (frattini N)).exists_card_eq
    have hd_eq : d = k := by
      dsimp only [d, genRank]
      rw [hk, hp.factorization_pow]; simp
    rw [hd_eq]
    by_contra hlt; push Not at hlt
    have hk_le1 : k ≤ 1 := by omega
    have hQ_cyc : IsCyclic (N ⧸ frattini N) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le1 with rfl | rfl
      · have h1 : Nat.card (N ⧸ frattini N) = 1 := by simpa using hk
        have : Subsingleton (N ⧸ frattini N) := (Nat.card_eq_one_iff_unique.mp h1).1
        infer_instance
      · exact isCyclic_of_prime_card (p := p) (by simpa using hk)
    obtain ⟨q, hq⟩ := hQ_cyc
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hsup : Subgroup.zpowers g ⊔ frattini N = ⊤ := by
      rw [eq_top_iff]; intro x _
      obtain ⟨m, hm⟩ := hq (QuotientGroup.mk x)
      have hdiff : x * (g ^ m)⁻¹ ∈ frattini N := by
        apply (QuotientGroup.eq_one_iff _).mp
        have h1 : (QuotientGroup.mk (x * (g ^ m)⁻¹) : N ⧸ frattini N) =
            QuotientGroup.mk x * (QuotientGroup.mk g ^ m)⁻¹ := rfl
        have hm' : (QuotientGroup.mk g : N ⧸ frattini N) ^ m = QuotientGroup.mk x := hm
        rw [h1, hm', mul_inv_cancel]
      have hx : x = (x * (g ^ m)⁻¹) * (g ^ m) := by group
      rw [hx]
      exact mul_mem (Subgroup.mem_sup_right hdiff) (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers g m))
    have htop : Subgroup.zpowers g = ⊤ := frattini_nongenerating hsup
    exact hN_nc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, htop⟩)
  exact ⟨hp_dvd_H, hd_ge2⟩

private lemma lem32_V_structure {X : Type*} [Group X] [Finite X] (p : ℕ) [Fact p.Prime] :
    let N := corePSubgroup X p
    let ΦN : Subgroup X := (frattini N).map N.subtype
    haveI : ΦN.Normal := normal_map_subtype_of_characteristic N (frattini N) inferInstance
    let Xbar := X ⧸ ΦN
    let V : Subgroup Xbar := N.map (QuotientGroup.mk' ΦN)
    V.Normal ∧ IsPGroup p V ∧ IsMulCommutative V ∧ (∀ v : V, v ^ p = 1) ∧ Nat.card V = p ^ genRank p N := by
  have hp : p.Prime := Fact.out
  let N := corePSubgroup X p
  let ΦN : Subgroup X := (frattini N).map N.subtype
  have hΦN_norm : ΦN.Normal := normal_map_subtype_of_characteristic N (frattini N) inferInstance
  let Xbar := X ⧸ ΦN
  let V : Subgroup Xbar := N.map (QuotientGroup.mk' ΦN)
  have hNp : IsPGroup p N := isPGroup_corePSubgroup p
  have hV_norm : V.Normal :=
    Subgroup.Normal.map (corePSubgroup_normal X p) (QuotientGroup.mk' ΦN) (QuotientGroup.mk'_surjective ΦN)
  let fNV : N →* V :=
    { toFun := fun n => ⟨(QuotientGroup.mk' ΦN) n.1, ⟨n.1, n.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
  have hfNV_surj : Function.Surjective fNV := fun ⟨y, ⟨n, hn, hny⟩⟩ => ⟨⟨n, hn⟩, Subtype.ext hny⟩
  have hfNV_ker : fNV.ker = frattini N := by
    ext n; rw [MonoidHom.mem_ker]
    change (⟨(QuotientGroup.mk' ΦN) n.1, _⟩ : V) = 1 ↔ n ∈ frattini N
    rw [Subtype.ext_iff]
    change (QuotientGroup.mk n.1 : Xbar) = 1 ↔ n ∈ frattini N
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨u, hu, hun⟩; have : u = n := Subtype.ext hun; rwa [← this]
    · intro hn; exact ⟨n, hn, rfl⟩
  let eNV : (N ⧸ frattini N) ≃* V :=
    (QuotientGroup.quotientMulEquivOfEq hfNV_ker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective fNV hfNV_surj)
  have hV_p : IsPGroup p V := (hNp.to_quotient (frattini N)).of_surjective eNV.toMonoidHom eNV.surjective
  have hV_ab : IsMulCommutative V := by
    have : Group.IsNilpotent N := hNp.isNilpotent
    have hcomm_le : commutator N ≤ frattini N := by
      unfold frattini Order.radical
      refine le_iInf fun M => le_iInf fun hM => ?_
      have hM_norm : M.Normal :=
        Subgroup.normalizer_eq_top_iff.mp (hM.2 _ (Group.normalizerCondition_of_isNilpotent M (lt_top_iff_ne_top.mpr hM.1)))
      have hM_idx : M.index = p := hNp.isCoatom_iff_index_eq_prime.mp hM
      have hQ_cyc : IsCyclic (N ⧸ M) := isCyclic_of_prime_card (p := p) (by rw [← Subgroup.index_eq_card, hM_idx])
      rw [← QuotientGroup.ker_mk' M]
      exact Abelianization.commutator_subset_ker (QuotientGroup.mk' M)
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨q₁, rfl⟩ := eNV.surjective a
    obtain ⟨q₂, rfl⟩ := eNV.surjective b
    obtain ⟨n₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨n₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    rw [← map_mul, ← map_mul]; congr 1
    apply QuotientGroup.eq.mpr
    have h1 : (n₁ * n₂)⁻¹ * (n₂ * n₁) = ⁅n₂⁻¹, n₁⁻¹⁆ := by simp [commutatorElement_def, mul_assoc]
    rw [h1]
    exact hcomm_le (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have hV_exp : ∀ v : V, v ^ p = 1 := fun v => by
    obtain ⟨q, rfl⟩ := eNV.surjective v
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← map_pow]
    have h1 : (QuotientGroup.mk n : N ⧸ frattini N) ^ p = 1 := by
      change QuotientGroup.mk (n ^ p) = (1 : N ⧸ frattini N)
      rw [QuotientGroup.eq_one_iff]
      exact power_subgroup_le_frattini hNp (Subgroup.subset_closure ⟨n, rfl⟩)
    rw [h1, map_one]
  have hV_card : Nat.card V = p ^ genRank p N := by
    obtain ⟨k, hk⟩ := (hNp.to_quotient (frattini N)).exists_card_eq
    have hd_eq : genRank p N = k := by dsimp only [genRank]; rw [hk, hp.factorization_pow]; simp
    rw [← Nat.card_congr eNV.toEquiv, hk, hd_eq]
  exact ⟨hV_norm, hV_p, hV_ab, hV_exp, hV_card⟩

private lemma lem32_part4_split {X : Type*} [Group X] [Finite X] (p : ℕ) [Fact p.Prime]
    (hΦN_norm : ((frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype).Normal) :
    ∀ K : Subgroup (X ⧸ corePSubgroup X p), K.Normal → K ≠ ⊥ → Nat.Coprime (Nat.card K) p →
      (∀ v : (corePSubgroup X p).map (QuotientGroup.mk' ((frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype)),
        (∀ g : X, (QuotientGroup.mk g : X ⧸ corePSubgroup X p) ∈ K →
          (QuotientGroup.mk g : X ⧸ ((frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype)) * v.1 *
            (QuotientGroup.mk g : X ⧸ ((frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype))⁻¹ = v.1) → v = 1) →
      ∃ L : Subgroup (X ⧸ ((frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype)),
        (corePSubgroup X p).map (QuotientGroup.mk' ((frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype)) ⊓ L = ⊥ ∧
        (corePSubgroup X p).map (QuotientGroup.mk' ((frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype)) ⊔ L = ⊤ := by
  let N := corePSubgroup X p
  let H := X ⧸ N
  let ΦN : Subgroup X := (frattini N).map N.subtype
  have : ΦN.Normal := hΦN_norm
  let Xbar := X ⧸ ΦN
  let V : Subgroup Xbar := N.map (QuotientGroup.mk' ΦN)
  obtain ⟨hV_norm, _, hV_ab, _, hV_card⟩ := lem32_V_structure (X := X) p
  intro K hK_norm _ hK_cop hCV_triv
  have hΦN_le_N : ΦN ≤ N := by rintro _ ⟨u, _, rfl⟩; exact u.2
  let qH : Xbar →* H :=
    QuotientGroup.lift ΦN (QuotientGroup.mk' N) (fun x hx => (QuotientGroup.eq_one_iff x).mpr (hΦN_le_N hx))
  have hqH_surj : Function.Surjective qH := fun h => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h; exact ⟨QuotientGroup.mk x, rfl⟩
  have hqH_ker : qH.ker = V := by
    ext y; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    change (QuotientGroup.mk x : H) = 1 ↔ (QuotientGroup.mk x : Xbar) ∈ V
    rw [QuotientGroup.eq_one_iff]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨n, hn, hnx⟩
      have hdiff : n⁻¹ * x ∈ ΦN := QuotientGroup.eq.mp hnx
      have hx : x = n * (n⁻¹ * x) := by group
      rw [hx]; exact mul_mem hn (hΦN_le_N hdiff)
  let Kbar : Subgroup Xbar := K.comap qH
  have hKbar_norm : Kbar.Normal := Subgroup.Normal.comap hK_norm qH
  have hV_le_Kbar : V ≤ Kbar := fun v hv => by
    change qH v ∈ K
    have hv1 : qH v = 1 := by rw [← MonoidHom.mem_ker, hqH_ker]; exact hv
    rw [hv1]; exact K.one_mem
  let V_in_Kbar : Subgroup Kbar := V.subgroupOf Kbar
  have hVK_norm : V_in_Kbar.Normal := Subgroup.normal_subgroupOf
  have hVK_ab : IsMulCommutative V_in_Kbar :=
    ⟨⟨fun a b => Subtype.ext (Subtype.ext (by
      exact congr_arg (fun x : V => x.1) (hV_ab.is_comm.comm ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩)))⟩⟩
  have hVK_card : Nat.card V_in_Kbar = Nat.card V :=
    Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hV_le_Kbar y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hVK_idx : V_in_Kbar.index = Nat.card K := by
    let fK : Kbar →* K :=
      { toFun := fun x => ⟨qH x.1, x.2⟩
        map_one' := Subtype.ext (map_one qH)
        map_mul' := fun a b => Subtype.ext (map_mul qH a.1 b.1) }
    have hfK_surj : Function.Surjective fK := fun ⟨k, hk⟩ => by
      obtain ⟨y, rfl⟩ := hqH_surj k; exact ⟨⟨y, hk⟩, rfl⟩
    have hfK_ker : fK.ker = V_in_Kbar := by
      ext x; rw [MonoidHom.mem_ker, Subtype.ext_iff]
      change qH x.1 = 1 ↔ x.1 ∈ V
      rw [← MonoidHom.mem_ker, hqH_ker]
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hfK_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective fK hfK_surj)).toEquiv
  have hVK_cop : Nat.Coprime (Nat.card V_in_Kbar) V_in_Kbar.index := by
    rw [hVK_card, hVK_idx, hV_card]
    exact hK_cop.symm.pow_left (genRank p N)
  obtain ⟨K0_in_Kbar, hK0_comp⟩ := Subgroup.exists_right_complement'_of_coprime hVK_cop
  let K0 : Subgroup Xbar := K0_in_Kbar.map Kbar.subtype
  let L : Subgroup Xbar := Subgroup.normalizer (K0 : Set Xbar)
  have hVL_sup : V ⊔ L = ⊤ := by
    rw [eq_top_iff]; intro g _
    let conjKbar : MulAut Kbar :=
      { toFun := fun x => ⟨g * x.1 * g⁻¹, hKbar_norm.conj_mem x.1 x.2 g⟩
        invFun := fun x => ⟨g⁻¹ * x.1 * g, by
          have := hKbar_norm.conj_mem' x.1 x.2 g; simpa [mul_assoc] using this⟩
        left_inv := fun x => Subtype.ext (by group)
        right_inv := fun x => Subtype.ext (by group)
        map_mul' := fun a b => Subtype.ext (by
          change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
    let K1_in_Kbar : Subgroup Kbar := K0_in_Kbar.map conjKbar.toMonoidHom
    have hK1_comp : V_in_Kbar.IsComplement' K1_in_Kbar := by
      rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
      have hbij0 := (Subgroup.isComplement_iff_bijective V_in_Kbar K0_in_Kbar).mp (Subgroup.isComplement'_def.mp hK0_comp)
      have hV_inv : ∀ v : V_in_Kbar, conjKbar v.1 ∈ V_in_Kbar := fun v =>
        hV_norm.conj_mem v.1.1 v.2 g
      have hV_inv' : ∀ v : V_in_Kbar, conjKbar.symm v.1 ∈ V_in_Kbar := fun v =>
        hV_norm.conj_mem' v.1.1 v.2 g
      refine ⟨fun ⟨v₁, k₁⟩ ⟨v₂, k₂⟩ hEq => ?_, fun y => ?_⟩
      · rcases k₁.2 with ⟨u₁, hu₁, hu₁_eq⟩
        rcases k₂.2 with ⟨u₂, hu₂, hu₂_eq⟩
        have h1 : conjKbar.symm v₁.1 * u₁ = conjKbar.symm v₂.1 * u₂ := by
          have := congr_arg conjKbar.symm hEq
          simp only [map_mul] at this
          rw [← hu₁_eq, ← hu₂_eq] at this
          simpa using this
        have hpair := hbij0.1 (a₁ := (⟨conjKbar.symm v₁.1, hV_inv' v₁⟩, ⟨u₁, hu₁⟩))
          (a₂ := (⟨conjKbar.symm v₂.1, hV_inv' v₂⟩, ⟨u₂, hu₂⟩)) h1
        have hv : v₁ = v₂ := Subtype.ext (conjKbar.symm.injective (congr_arg (fun p => p.1.1) hpair))
        have hu : u₁ = u₂ := congr_arg (fun p => p.2.1) hpair
        have hk : k₁ = k₂ := Subtype.ext (by rw [← hu₁_eq, ← hu₂_eq, hu])
        exact Prod.ext hv hk
      · obtain ⟨⟨v, u⟩, hvu⟩ := hbij0.2 (conjKbar.symm y)
        refine ⟨(⟨conjKbar v.1, hV_inv v⟩, ⟨conjKbar u.1, ⟨u.1, u.2, rfl⟩⟩), ?_⟩
        change conjKbar v.1 * conjKbar u.1 = y
        have hvu' : v.1 * u.1 = conjKbar.symm y := hvu
        rw [← map_mul, hvu', conjKbar.apply_symm_apply]
    obtain ⟨v, hv_conj⟩ := exists_conj_complement_of_abelian_coprime V_in_Kbar hVK_cop K0_in_Kbar K1_in_Kbar hK0_comp hK1_comp
    have hvL : v.1.1⁻¹ * g ∈ L := by
      rw [Subgroup.mem_normalizer_iff]; intro y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h1 : conjKbar x ∈ K1_in_Kbar := ⟨x, hx, rfl⟩
        rw [← hv_conj] at h1
        rcases h1 with ⟨u, hu, hux⟩
        have hu_eq : u.1 = v.1.1⁻¹ * (g * x.1 * g⁻¹) * v.1.1 := by
          have h2 : v.1.1 * u.1 * v.1.1⁻¹ = g * x.1 * g⁻¹ := congr_arg Subtype.val hux
          rw [← h2]; group
        refine ⟨u, hu, ?_⟩
        change u.1 = (v.1.1⁻¹ * g) * x.1 * (v.1.1⁻¹ * g)⁻¹
        rw [hu_eq]; group
      · intro hy
        rcases hy with ⟨u, hu, huy⟩
        have h1 : v.1 * u * v.1⁻¹ ∈ K1_in_Kbar := hv_conj ▸ ⟨u, hu, rfl⟩
        rcases h1 with ⟨x, hx, hxu⟩
        have hx_eq : x.1 = y := by
          have h2 : g * x.1 * g⁻¹ = v.1.1 * u.1 * v.1.1⁻¹ := congr_arg Subtype.val hxu
          have h3 : (v.1.1⁻¹ * g) * y * (v.1.1⁻¹ * g)⁻¹ = u.1 := huy.symm
          calc x.1 = g⁻¹ * (g * x.1 * g⁻¹) * g := by group
            _ = g⁻¹ * (v.1.1 * u.1 * v.1.1⁻¹) * g := by rw [h2]
            _ = g⁻¹ * (v.1.1 * ((v.1.1⁻¹ * g) * y * (v.1.1⁻¹ * g)⁻¹) * v.1.1⁻¹) * g := by rw [h3]
            _ = y := by group
        exact ⟨x, hx, hx_eq⟩
    have hg : g = v.1.1 * (v.1.1⁻¹ * g) := by group
    rw [hg]
    exact mul_mem (Subgroup.mem_sup_left v.2) (Subgroup.mem_sup_right hvL)
  have hVL_inf : V ⊓ L = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    have hv_eq1 : (⟨v, hv.1⟩ : V) = 1 := by
      apply hCV_triv ⟨v, hv.1⟩
      intro g hgK
      have hg_Kbar : (QuotientGroup.mk g : Xbar) ∈ Kbar := hgK
      have hbij0 := (Subgroup.isComplement_iff_bijective V_in_Kbar K0_in_Kbar).mp (Subgroup.isComplement'_def.mp hK0_comp)
      obtain ⟨⟨w, k⟩, hwk⟩ := hbij0.2 ⟨QuotientGroup.mk g, hg_Kbar⟩
      have hkv : k.1.1 * v * k.1.1⁻¹ = v := by
        have hcomm_V : k.1.1 * v * k.1.1⁻¹ * v⁻¹ ∈ V :=
          mul_mem (hV_norm.conj_mem v hv.1 k.1.1) (inv_mem hv.1)
        have hcomm_K0 : k.1.1 * v * k.1.1⁻¹ * v⁻¹ ∈ K0 := by
          have h1 : v * k.1.1⁻¹ * v⁻¹ ∈ K0 :=
            (Subgroup.mem_normalizer_iff.mp hv.2 k.1.1⁻¹).mp (inv_mem ⟨k.1, k.2, rfl⟩)
          have h2 : k.1.1 * (v * k.1.1⁻¹ * v⁻¹) ∈ K0 := mul_mem ⟨k.1, k.2, rfl⟩ h1
          simpa [mul_assoc] using h2
        rcases hcomm_K0 with ⟨u, hu, hu_eq⟩
        have hu_V : u ∈ V_in_Kbar := by
          change u.1 ∈ V
          have hu_eq' : u.1 = k.1.1 * v * k.1.1⁻¹ * v⁻¹ := hu_eq
          rw [hu_eq']; exact hcomm_V
        have hu1 : u = 1 := by
          have h1 : (fun p : V_in_Kbar × K0_in_Kbar => p.1.1 * p.2.1) (1, ⟨u, hu⟩) =
              (fun p : V_in_Kbar × K0_in_Kbar => p.1.1 * p.2.1) (⟨u, hu_V⟩, 1) := by simp
          exact congr_arg (fun p => p.2.1) (hbij0.1 h1)
        have h3 : k.1.1 * v * k.1.1⁻¹ * v⁻¹ = 1 := by rw [← hu_eq, hu1]; rfl
        exact mul_inv_eq_one.mp h3
      have hwv : w.1.1 * v * w.1.1⁻¹ = v := by
        have hcomm : w.1.1 * v = v * w.1.1 :=
          congr_arg Subtype.val (hV_ab.is_comm.comm ⟨w.1.1, w.2⟩ ⟨v, hv.1⟩)
        rw [hcomm]; group
      have hgk : (QuotientGroup.mk g : Xbar) = w.1.1 * k.1.1 := (congr_arg Subtype.val hwk).symm
      rw [hgk]
      calc (w.1.1 * k.1.1) * v * (w.1.1 * k.1.1)⁻¹
          = w.1.1 * (k.1.1 * v * k.1.1⁻¹) * w.1.1⁻¹ := by group
        _ = w.1.1 * v * w.1.1⁻¹ := by rw [hkv]
        _ = v := hwv
    exact congr_arg Subtype.val hv_eq1
  exact ⟨L, hVL_inf, hVL_sup⟩

private lemma lem32_part4_orbit {X : Type*} [Group X] [Finite X] (p : ℕ) [Fact p.Prime]
    (hR_X : HasPropertyR X)
    (hΦN_norm : ((frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype).Normal) :
    (∃ L : Subgroup (X ⧸ ((frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype)),
      (corePSubgroup X p).map (QuotientGroup.mk' ((frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype)) ⊓ L = ⊥ ∧
      (corePSubgroup X p).map (QuotientGroup.mk' ((frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype)) ⊔ L = ⊤) →
    ∀ μ : LinearChar ((corePSubgroup X p).map (QuotientGroup.mk' ((frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype))),
      μ ≠ 1 →
      p ^ (genRank p (corePSubgroup X p) - 1) - 1 ≤
        Nat.card {μ' : LinearChar ((corePSubgroup X p).map (QuotientGroup.mk' ((frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype))) //
          ∃ g : X ⧸ ((frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype),
          (fun v : (corePSubgroup X p).map (QuotientGroup.mk' ((frattini (corePSubgroup X p)).map (corePSubgroup X p).subtype)) =>
            μ ⟨g * v.1 * g⁻¹, by
              rcases v.2 with ⟨n, hn, hv⟩
              induction g using QuotientGroup.induction_on with
              | H x =>
                refine ⟨x * n * x⁻¹, (corePSubgroup_normal X p).conj_mem n hn x, ?_⟩
                rw [← hv]; rfl⟩) = μ'} := by
  have hp : p.Prime := Fact.out
  let N := corePSubgroup X p
  let ΦN : Subgroup X := (frattini N).map N.subtype
  have : ΦN.Normal := hΦN_norm
  let Xbar := X ⧸ ΦN
  let V : Subgroup Xbar := N.map (QuotientGroup.mk' ΦN)
  let d := genRank p N
  obtain ⟨hV_norm, _, hV_ab, hV_exp, hV_card⟩ := lem32_V_structure (X := X) p
  rintro ⟨L, hVL_inf, hVL_sup⟩ μ hμ
  have hVL_comp : V.IsComplement' L :=
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hVL_inf)
      (by
        rw [Set.eq_univ_iff_forall]; intro g
        have hle : V ⊔ L ≤ {x : Xbar | ∃ v ∈ V, ∃ l ∈ L, v * l = x} := by
          let M : Subgroup Xbar :=
            { carrier := {x : Xbar | ∃ v ∈ V, ∃ l ∈ L, v * l = x}
              one_mem' := ⟨1, V.one_mem, 1, L.one_mem, mul_one 1⟩
              mul_mem' {a b} ha hb := by
                rcases ha with ⟨v₁, hv₁, l₁, hl₁, rfl⟩
                rcases hb with ⟨v₂, hv₂, l₂, hl₂, rfl⟩
                refine ⟨v₁ * (l₁ * v₂ * l₁⁻¹), mul_mem hv₁ (hV_norm.conj_mem v₂ hv₂ l₁),
                  l₁ * l₂, mul_mem hl₁ hl₂, by group⟩
              inv_mem' {a} ha := by
                rcases ha with ⟨v, hv, l, hl, rfl⟩
                refine ⟨l⁻¹ * v⁻¹ * l, hV_norm.conj_mem' v⁻¹ (inv_mem hv) l,
                  l⁻¹, inv_mem hl, by group⟩ }
          have hsub : V ⊔ L ≤ M := sup_le (fun v hv => ⟨v, hv, 1, L.one_mem, mul_one v⟩)
            (fun l hl => ⟨1, V.one_mem, l, hl, one_mul l⟩)
          exact hsub
        have hg : g ∈ V ⊔ L := hVL_sup ▸ Subgroup.mem_top g
        rcases hle hg with ⟨v, hv, l, hl, rfl⟩
        exact ⟨v, hv, l, hl, rfl⟩)
  have hbijVL := (Subgroup.isComplement_iff_bijective V L).mp (Subgroup.isComplement'_def.mp hVL_comp)
  let conjV_act (g : Xbar) (v : V) : V :=
    ⟨g * v.1 * g⁻¹, hV_norm.conj_mem v.1 v.2 g⟩
  let actChar (g : Xbar) (ν : LinearChar V) : LinearChar V :=
    { toFun := fun v => ν (conjV_act g v)
      map_one' := by
        have h1 : conjV_act g 1 = 1 := Subtype.ext (by dsimp only [conjV_act]; simp)
        rw [h1, map_one]
      map_mul' := fun a b => by
        have : conjV_act g (a * b) = conjV_act g a * conjV_act g b :=
          Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group)
        rw [this, map_mul] }
  let Oset : Set (LinearChar V) := {μ' : LinearChar V | ∃ g : Xbar, (fun v : V => μ (conjV_act g v)) = μ'}
  let Lμ : Subgroup Xbar :=
    { carrier := {l : Xbar | l ∈ L ∧ ∀ v : V, μ (conjV_act l v) = μ v}
      one_mem' := ⟨L.one_mem, fun v => by
        have h1 : conjV_act 1 v = v := Subtype.ext (by dsimp only [conjV_act]; simp)
        rw [h1]⟩
      mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, fun v => by
        have h1 : conjV_act (a * b) v = conjV_act a (conjV_act b v) :=
          Subtype.ext (by dsimp only [conjV_act]; group)
        rw [h1, ha.2, hb.2]⟩
      inv_mem' {a} ha := ⟨inv_mem ha.1, fun v => by
        have h1 := ha.2 (conjV_act a⁻¹ v)
        have h2 : conjV_act a (conjV_act a⁻¹ v) = v :=
          Subtype.ext (by dsimp only [conjV_act]; group)
        rw [h2] at h1; exact h1.symm⟩ }
  let I : Subgroup Xbar := V ⊔ Lμ
  have hI_decomp : ∀ y : I, ∃! p : V × Lμ, p.1.1 * p.2.1 = y.1 := fun y => by
    obtain ⟨⟨v, l⟩, hvl⟩ := hbijVL.2 y.1
    have hl_Lμ : l.1 ∈ Lμ := by
      have hl_I : l.1 ∈ I := by
        have : l.1 = v.1⁻¹ * y.1 := by rw [← hvl]; group
        rw [this]; exact mul_mem (Subgroup.mem_sup_left (inv_mem v.2)) y.2
      have hI_eq : ∀ z ∈ I, ∃ w ∈ V, ∃ m ∈ Lμ, w * m = z := by
        let M : Subgroup Xbar :=
          { carrier := {z | ∃ w ∈ V, ∃ m ∈ Lμ, w * m = z}
            one_mem' := ⟨1, V.one_mem, 1, Lμ.one_mem, mul_one 1⟩
            mul_mem' {a b} ha hb := by
              rcases ha with ⟨w₁, hw₁, m₁, hm₁, rfl⟩
              rcases hb with ⟨w₂, hw₂, m₂, hm₂, rfl⟩
              exact ⟨w₁ * (m₁ * w₂ * m₁⁻¹), mul_mem hw₁ (hV_norm.conj_mem w₂ hw₂ m₁),
                m₁ * m₂, mul_mem hm₁ hm₂, by group⟩
            inv_mem' {a} ha := by
              rcases ha with ⟨w, hw, m, hm, rfl⟩
              exact ⟨m⁻¹ * w⁻¹ * m, hV_norm.conj_mem' w⁻¹ (inv_mem hw) m,
                m⁻¹, inv_mem hm, by group⟩ }
        have hle : I ≤ M := sup_le (fun w hw => ⟨w, hw, 1, Lμ.one_mem, mul_one w⟩)
          (fun m hm => ⟨1, V.one_mem, m, hm, one_mul m⟩)
        exact fun z hz => hle hz
      rcases hI_eq l.1 hl_I with ⟨w, hw, m, hm, hwm⟩
      have h1 : (fun p : V × L => p.1.1 * p.2.1) (⟨w, hw⟩, ⟨m, hm.1⟩) =
          (fun p : V × L => p.1.1 * p.2.1) (1, l) := by
        change w * m = (1 : Xbar) * l.1; rw [hwm, one_mul]
      have heq := hbijVL.1 h1
      have hml : m = l.1 := congr_arg (fun p => p.2.1) heq
      exact hml ▸ hm
    refine ⟨(v, ⟨l.1, hl_Lμ⟩), hvl, fun ⟨v', l'⟩ hvl' => ?_⟩
    have heq := hbijVL.1 (a₁ := (v', ⟨l'.1, l'.2.1⟩)) (a₂ := (v, l)) (hvl'.trans hvl.symm)
    have hv' : v' = v := congr_arg Prod.fst heq
    have hl' : l' = ⟨l.1, hl_Lμ⟩ := Subtype.ext (congr_arg (fun p => p.2.1) heq)
    exact Prod.ext hv' hl'
  let μtilde : LinearChar I :=
    { toFun := fun y => μ (Classical.choose (hI_decomp y)).1
      map_one' := by
        have h1 : Classical.choose (hI_decomp 1) = (1, 1) :=
          ((Classical.choose_spec (hI_decomp 1)).2 (1, 1) (mul_one 1)).symm
        rw [h1]; exact map_one μ
      map_mul' := fun y₁ y₂ => by
        set p₁ := Classical.choose (hI_decomp y₁)
        set p₂ := Classical.choose (hI_decomp y₂)
        have hp₁ : p₁.1.1 * p₁.2.1 = y₁.1 := (Classical.choose_spec (hI_decomp y₁)).1
        have hp₂ : p₂.1.1 * p₂.2.1 = y₂.1 := (Classical.choose_spec (hI_decomp y₂)).1
        have hprod : (p₁.1 * conjV_act p₁.2.1 p₂.1).1 * (p₁.2 * p₂.2).1 = (y₁ * y₂).1 := by
          change (p₁.1.1 * (p₁.2.1 * p₂.1.1 * p₁.2.1⁻¹)) * (p₁.2.1 * p₂.2.1) = y₁.1 * y₂.1
          rw [← hp₁, ← hp₂]; group
        have hch : Classical.choose (hI_decomp (y₁ * y₂)) = (p₁.1 * conjV_act p₁.2.1 p₂.1, p₁.2 * p₂.2) :=
          ((Classical.choose_spec (hI_decomp (y₁ * y₂))).2 _ hprod).symm
        rw [hch, map_mul, p₁.2.2.2 p₂.1] }
  have hμtilde_V : ∀ v : V, μtilde ⟨v.1, Subgroup.mem_sup_left v.2⟩ = μ v := fun v => by
    have h1 : Classical.choose (hI_decomp ⟨v.1, Subgroup.mem_sup_left v.2⟩) = (v, 1) :=
      ((Classical.choose_spec (hI_decomp ⟨v.1, Subgroup.mem_sup_left v.2⟩)).2 (v, 1) (mul_one v.1)).symm
    change μ (Classical.choose (hI_decomp ⟨v.1, Subgroup.mem_sup_left v.2⟩)).1 = μ v
    rw [h1]
  let χ : Xbar → ℂ := indChar I μtilde.toFunC
  have hχ_mem : χ ∈ charRing Xbar := indChar_mem_charRing I (linearChar_mem_charRing μtilde)
  have hR_Xbar : HasPropertyR Xbar := hasPropertyR_quotient_proved ΦN hR_X
  obtain ⟨c, hc_mem⟩ := hR_Xbar χ hχ_mem
  have hres_mem : resChar V (χ - (c : ℂ) • trivChar Xbar) ∈ cyclicIndSubgroup V :=
    resChar_mem_cyclicIndSubgroup V hc_mem
  have hinner_χ : ∀ ν : LinearChar V,
      charInner (resChar V χ) ν.toFunC = if ν ∈ Oset then 1 else 0 := by
    intro ν
    have hχ_eval : ∀ v : V, resChar V χ v =
        (Nat.card Lμ : ℂ)⁻¹ * (∑ l ∈ (@Finset.univ L (Fintype.ofFinite L)), (μ (conjV_act l.1⁻¹ v) : ℂ)) := fun v => by
      unfold resChar χ indChar
      have hI_card : Nat.card I = Nat.card V * Nat.card Lμ := by
        let eI : V × Lμ ≃ I :=
          { toFun := fun p => ⟨p.1.1 * p.2.1, mul_mem (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
            invFun := fun y => Classical.choose (hI_decomp y)
            left_inv := fun p => ((Classical.choose_spec (hI_decomp _)).2 p rfl).symm
            right_inv := fun y => Subtype.ext (Classical.choose_spec (hI_decomp y)).1 }
        rw [← Nat.card_prod, Nat.card_congr eI]
      rw [hI_card, Nat.cast_mul, mul_inv]
      let _ : Fintype Xbar := Fintype.ofFinite Xbar
      let _ : Fintype V := Fintype.ofFinite V
      let _ : Fintype L := Fintype.ofFinite L
      have hsum_VL : ∑ g : Xbar, (if h : g⁻¹ * v.1 * g ∈ I then μtilde.toFunC ⟨g⁻¹ * v.1 * g, h⟩ else 0) =
          ∑ w : V, ∑ l : L, (μ (conjV_act l.1⁻¹ v) : ℂ) := by
        rw [show (∑ w : V, ∑ l : L, (μ (conjV_act l.1⁻¹ v) : ℂ)) =
            ∑ p : V × L, (μ (conjV_act p.2.1⁻¹ v) : ℂ) from
              (Fintype.sum_prod_type (fun p : V × L => (μ (conjV_act p.2.1⁻¹ v) : ℂ))).symm]
        refine (Fintype.sum_equiv (Equiv.ofBijective _ hbijVL) _ _ fun ⟨w, l⟩ => ?_).symm
        change (μ (conjV_act l.1⁻¹ v) : ℂ) =
          if h : (w.1 * l.1)⁻¹ * v.1 * (w.1 * l.1) ∈ I then μtilde.toFunC ⟨(w.1 * l.1)⁻¹ * v.1 * (w.1 * l.1), h⟩ else 0
        have hmem : (w.1 * l.1)⁻¹ * v.1 * (w.1 * l.1) ∈ V := hV_norm.conj_mem' v.1 v.2 (w.1 * l.1)
        have hmemI : (w.1 * l.1)⁻¹ * v.1 * (w.1 * l.1) ∈ I := Subgroup.mem_sup_left hmem
        rw [dite_eq_left_of_eq_true (eq_true hmemI)]
        have heq_conj : (⟨(w.1 * l.1)⁻¹ * v.1 * (w.1 * l.1), hmem⟩ : V) = conjV_act l.1⁻¹ v := by
          apply Subtype.ext
          have hcomm : w.1⁻¹ * v.1 * w.1 = v.1 := by
            have hc : w.1 * v.1 = v.1 * w.1 := congr_arg Subtype.val (hV_ab.is_comm.comm w v)
            calc w.1⁻¹ * v.1 * w.1 = w.1⁻¹ * (v.1 * w.1) := by group
              _ = w.1⁻¹ * (w.1 * v.1) := by rw [hc]
              _ = v.1 := by group
          change (w.1 * l.1)⁻¹ * v.1 * (w.1 * l.1) = l.1⁻¹ * v.1 * (l.1⁻¹)⁻¹
          calc (w.1 * l.1)⁻¹ * v.1 * (w.1 * l.1)
              = l.1⁻¹ * (w.1⁻¹ * v.1 * w.1) * l.1 := by group
            _ = l.1⁻¹ * v.1 * (l.1⁻¹)⁻¹ := by rw [hcomm]; group
        change (μ (conjV_act l.1⁻¹ v) : ℂ) =
          (μtilde ⟨(⟨(w.1 * l.1)⁻¹ * v.1 * (w.1 * l.1), hmem⟩ : V).1, Subgroup.mem_sup_left hmem⟩ : ℂ)
        rw [hμtilde_V, heq_conj]
      rw [hsum_VL, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      have hV_ne : (Nat.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      field_simp [hV_ne]
    let _ : Fintype V := Fintype.ofFinite V
    let _ : Fintype L := Fintype.ofFinite L
    have hcalc : charInner (resChar V χ) ν.toFunC =
        (Nat.card Lμ : ℂ)⁻¹ * ∑ l : L, charInner (actChar l.1⁻¹ μ).toFunC ν.toFunC := by
      unfold charInner
      simp_rw [hχ_eval, mul_assoc, ← Finset.mul_sum]
      rw [← mul_assoc, mul_comm (Nat.card V : ℂ)⁻¹, mul_assoc]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      rfl
    rw [hcalc]
    have hdelta : ∀ l : L, charInner (actChar l.1⁻¹ μ).toFunC ν.toFunC =
        if actChar l.1⁻¹ μ = ν then 1 else 0 := fun l => by
      rw [charInner_isIrredChar (linearChar_isIrredChar _) (linearChar_isIrredChar _)]
      by_cases h : actChar l.1⁻¹ μ = ν
      · subst h; simp
      · have hne : (actChar l.1⁻¹ μ).toFunC ≠ ν.toFunC := fun heq =>
          h (MonoidHom.ext fun v => Units.ext (congr_fun heq v))
        simp [h, hne]
    simp_rw [hdelta]
    by_cases hνO : ν ∈ Oset
    · simp only [hνO, ↓reduceIte]
      rcases hνO with ⟨g0, hg0⟩
      obtain ⟨⟨v0, l0⟩, hvl0⟩ := hbijVL.2 g0
      have hl0_eq : actChar l0.1 μ = ν := by
        apply MonoidHom.ext; intro v
        have h1 : (fun w : V => μ (conjV_act g0 w)) v = ν v := congr_fun hg0 v
        have h2 : conjV_act g0 v = conjV_act l0.1 v := by
          apply Subtype.ext; change g0 * v.1 * g0⁻¹ = l0.1 * v.1 * l0.1⁻¹
          rw [← hvl0]
          have hmem : l0.1 * v.1 * l0.1⁻¹ ∈ V := hV_norm.conj_mem v.1 v.2 l0.1
          have hcomm : v0.1 * (l0.1 * v.1 * l0.1⁻¹) = (l0.1 * v.1 * l0.1⁻¹) * v0.1 :=
            congr_arg Subtype.val (hV_ab.is_comm.comm v0 ⟨_, hmem⟩)
          calc (v0.1 * l0.1) * v.1 * (v0.1 * l0.1)⁻¹
              = v0.1 * (l0.1 * v.1 * l0.1⁻¹) * v0.1⁻¹ := by group
            _ = (l0.1 * v.1 * l0.1⁻¹) * v0.1 * v0.1⁻¹ := by rw [hcomm]
            _ = l0.1 * v.1 * l0.1⁻¹ := by group
        exact (congr_arg μ h2).symm.trans h1
      have hfilt_card : (Finset.univ.filter (fun l : L => actChar l.1⁻¹ μ = ν)).card = Nat.card Lμ := by
        have hbi : ∀ l : L, actChar l.1⁻¹ μ = ν ↔ l.1⁻¹ * l0.1⁻¹ ∈ Lμ := fun l => by
          constructor
          · intro hl
            refine ⟨mul_mem (inv_mem l.2) (inv_mem l0.2), fun v => ?_⟩
            have h1 := congr_arg (fun f : LinearChar V => f (conjV_act l0.1⁻¹ v)) (hl.trans hl0_eq.symm)
            have h2 : conjV_act l.1⁻¹ (conjV_act l0.1⁻¹ v) = conjV_act (l.1⁻¹ * l0.1⁻¹) v :=
              Subtype.ext (by dsimp only [conjV_act]; group)
            have h3 : conjV_act l0.1 (conjV_act l0.1⁻¹ v) = v :=
              Subtype.ext (by dsimp only [conjV_act]; group)
            simpa [actChar, h2, h3] using h1
          · intro hm
            apply MonoidHom.ext; intro v
            have h1 := hm.2 (conjV_act l0.1 v)
            have h2 : conjV_act (l.1⁻¹ * l0.1⁻¹) (conjV_act l0.1 v) = conjV_act l.1⁻¹ v :=
              Subtype.ext (by dsimp only [conjV_act]; group)
            rw [h2] at h1
            exact h1.trans (congr_arg (fun f : LinearChar V => f v) hl0_eq)
        let eCos : {l : L // l ∈ Finset.univ.filter (fun l : L => actChar l.1⁻¹ μ = ν)} ≃ Lμ :=
          { toFun := fun x => ⟨x.1.1⁻¹ * l0.1⁻¹, (hbi x.1).mp (Finset.mem_filter.mp x.2).2⟩
            invFun := fun m => ⟨⟨l0.1⁻¹ * m.1⁻¹, mul_mem (inv_mem l0.2) (inv_mem m.2.1)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbi _).mpr (by
                have : (l0.1⁻¹ * m.1⁻¹)⁻¹ * l0.1⁻¹ = m.1 := by group
                rw [this]; exact m.2)⟩⟩
            left_inv := fun x => Subtype.ext (Subtype.ext (by
              change l0.1⁻¹ * (x.1.1⁻¹ * l0.1⁻¹)⁻¹ = x.1.1; group))
            right_inv := fun m => Subtype.ext (by
              change (l0.1⁻¹ * m.1⁻¹)⁻¹ * l0.1⁻¹ = m.1; group) }
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr eCos]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfilt_card]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    · simp only [hνO, ↓reduceIte]
      have hzero : ∀ l : L, actChar l.1⁻¹ μ ≠ ν := fun l h =>
        hνO ⟨l.1⁻¹, funext fun v => congr_arg (fun f : LinearChar V => f v) h⟩
      simp [hzero]
  obtain ⟨eV⟩ := elemAb_iso_fin_of_card p d hV_ab hV_exp hV_card
  have hd1 : 1 ≤ d := by
    by_contra hd0; push Not at hd0
    have hd_eq0 : d = 0 := by omega
    have hcard1 : Nat.card V = 1 := by rw [hV_card]; change p ^ d = 1; rw [hd_eq0, pow_zero]
    have hsub : Subsingleton V := (Nat.card_eq_one_iff_unique.mp hcard1).1
    exact hμ (MonoidHom.ext fun v => by rw [Subsingleton.elim v 1, map_one, map_one])
  have hζ := heisZeta_prim p
  let ζu : ℂˣ := Units.mk0 (heisZeta p) (hζ.ne_zero hp.ne_zero)
  have hζu_pow : ζu ^ p = 1 := Units.ext (by simpa [ζu] using hζ.pow_eq_one)
  let linV (u : Fin d → ZMod p) : LinearChar V :=
    { toFun := fun v => ζu ^ (∑ i : Fin d, u i * Multiplicative.toAdd (eV v) i).val
      map_one' := by simp
      map_mul' := fun a b => by
        have hadd : Multiplicative.toAdd (eV (a * b)) =
            Multiplicative.toAdd (eV a) + Multiplicative.toAdd (eV b) := by rw [map_mul]; rfl
        rw [hadd]
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ZMod.val_add, ← pow_add]
        have hmod := Nat.div_add_mod
          ((∑ i : Fin d, u i * Multiplicative.toAdd (eV a) i).val +
            (∑ i : Fin d, u i * Multiplicative.toAdd (eV b) i).val) p
        conv_rhs => rw [← hmod, pow_add, pow_mul, hζu_pow, one_pow, one_mul] }
  have hlinV_inj : Function.Injective linV := fun u₁ u₂ h => by
    ext i
    let vi : V := eV.symm (Multiplicative.ofAdd (Pi.single i 1))
    have h1 := congr_arg (fun f : LinearChar V => (f vi : ℂ)) h
    simp only [linV, ζu, MonoidHom.coe_mk, OneHom.coe_mk, vi, eV.apply_symm_apply, toAdd_ofAdd,
      Units.val_pow_eq_pow_val, Units.val_mk0] at h1
    have hsum : ∀ w : Fin d → ZMod p, ∑ j : Fin d, w j * (Pi.single i (1 : ZMod p) : Fin d → ZMod p) j = w i := fun w => by
      rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne]
    rw [hsum u₁, hsum u₂] at h1
    exact ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h1)
  have hpoly : ∀ α ∈ cyclicIndSubgroup V, ∃ F : MvPolynomial (Fin d) (ZMod p),
      F.totalDegree ≤ p - 1 ∧
      ∀ u : Fin d → ZMod p, ∃ k : ℤ, charInner α (linV u).toFunC = (k : ℂ) ∧ (k : ZMod p) = MvPolynomial.eval u F := by
    intro α hα
    induction hα using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨C, hC_cyc, ν, rfl⟩
      by_cases hC_bot : C = ⊥
      · refine ⟨1, by simp, fun u => ⟨1, ?_, by simp⟩⟩
        rw [charInner_indChar_left _ _ (fun g h => charRing_conj (linearChar_mem_charRing _) g h)]
        have hsub : Subsingleton C := by rw [hC_bot]; exact ⟨fun s t => Subtype.ext (by rw [s.2, t.2])⟩
        have heq : ν.toFunC = resChar C (linV u).toFunC := by
          ext y; rw [Subsingleton.elim y 1]; simp [LinearChar.toFunC, resChar]
        let μu : LinearChar C := (linV u).comp C.subtype
        have hres_eq : resChar C (linV u).toFunC = μu.toFunC := rfl
        rw [heq, hres_eq]
        simpa using charInner_isIrredChar (linearChar_isIrredChar μu) (linearChar_isIrredChar μu)
      · obtain ⟨⟨gC, hgC⟩, hgen⟩ := hC_cyc
        have hν_pow : (ν ⟨gC, hgC⟩ : ℂ) ^ p = 1 := by
          have h1 : (⟨gC, hgC⟩ : C) ^ p = 1 := Subtype.ext (hV_exp gC)
          have h2 : (ν ⟨gC, hgC⟩) ^ p = 1 := by rw [← map_pow, h1, map_one]
          simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val h2
        obtain ⟨a_nat, ha_lt, ha_eq⟩ := hζ.eq_pow_of_pow_eq_one hν_pow
        let a : ZMod p := (a_nat : ZMod p)
        let w : Fin d → ZMod p := Multiplicative.toAdd (eV gC)
        let Lpoly : MvPolynomial (Fin d) (ZMod p) :=
          (∑ i : Fin d, MvPolynomial.C (w i) * MvPolynomial.X i) - MvPolynomial.C a
        let F : MvPolynomial (Fin d) (ZMod p) := 1 - Lpoly ^ (p - 1)
        have hL_deg : Lpoly.totalDegree ≤ 1 := by
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
          refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
          rw [Finset.sup_le_iff]; intro i _
          exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
        have hF_deg : F.totalDegree ≤ p - 1 := by
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
          exact (MvPolynomial.totalDegree_pow Lpoly (p - 1)).trans (by nlinarith)
        refine ⟨F, hF_deg, fun u => ?_⟩
        rw [charInner_indChar_left _ _ (fun g h => charRing_conj (linearChar_mem_charRing _) g h)]
        let μu : LinearChar C := (linV u).comp C.subtype
        have hres_eq : resChar C (linV u).toFunC = μu.toFunC := rfl
        rw [hres_eq]
        have hdot_iff : ∑ i : Fin d, u i * w i = a ↔ ν.toFunC = μu.toFunC := by
          constructor
          · intro hdot; ext y
            obtain ⟨k, rfl⟩ := hgen y
            change (ν (⟨gC, hgC⟩ ^ k) : ℂ) = (linV u (gC ^ k) : ℂ)
            rw [map_zpow, map_zpow, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
            congr 1
            rw [← ha_eq]
            simp only [linV, ζu, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val, Units.val_mk0]
            change heisZeta p ^ a_nat = heisZeta p ^ (∑ i : Fin d, u i * w i).val
            rw [hdot]; dsimp only [a]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt]
          · intro hfun
            have hval := congr_fun hfun ⟨gC, hgC⟩
            simp only [LinearChar.toFunC, μu, MonoidHom.comp_apply, Subgroup.coe_subtype, linV, ζu,
              MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val, Units.val_mk0] at hval
            rw [← ha_eq] at hval
            have ha_val : a.val = a_nat := by dsimp only [a]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt]
            exact (ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (ha_val.symm ▸ hval).symm))
        have heval_L : MvPolynomial.eval u Lpoly = (∑ i : Fin d, u i * w i) - a := by
          simp only [Lpoly, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
          congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm (w i) (u i)
        by_cases hdot : ∑ i : Fin d, u i * w i = a
        · refine ⟨1, ?_, ?_⟩
          · rw [← hdot_iff.mp hdot]
            simpa using charInner_isIrredChar (linearChar_isIrredChar ν) (linearChar_isIrredChar ν)
          · simp only [F, map_sub, map_one, map_pow, heval_L, hdot, sub_self]
            rw [zero_pow (by have := hp.two_le; omega : p - 1 ≠ 0), sub_zero, Int.cast_one]
        · refine ⟨0, ?_, ?_⟩
          · have hne : ν.toFunC ≠ μu.toFunC := fun heq => hdot (hdot_iff.mpr heq)
            simpa [hne] using charInner_isIrredChar (linearChar_isIrredChar ν) (linearChar_isIrredChar μu)
          · simp only [F, map_sub, map_one, map_pow, heval_L]
            rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hdot), sub_self, Int.cast_zero]
    | zero => exact ⟨0, by simp, fun _ => ⟨0, by simp [charInner], by simp⟩⟩
    | add a b _ _ iha ihb =>
      rcases iha with ⟨Fa, hFa, ha⟩; rcases ihb with ⟨Fb, hFb, hb⟩
      refine ⟨Fa + Fb, (MvPolynomial.totalDegree_add Fa Fb).trans (max_le hFa hFb), fun u => ?_⟩
      rcases ha u with ⟨ka, hka, hFa_eq⟩; rcases hb u with ⟨kb, hkb, hFb_eq⟩
      refine ⟨ka + kb, ?_, by simp [hFa_eq, hFb_eq]⟩
      let _ : Fintype V := Fintype.ofFinite V
      have hadd : charInner (a + b) (linV u).toFunC = charInner a (linV u).toFunC + charInner b (linV u).toFunC := by
        simp [charInner, add_mul, Finset.sum_add_distrib, mul_add]
      rw [hadd, hka, hkb]; push_cast; rfl
    | neg a _ iha =>
      rcases iha with ⟨Fa, hFa, ha⟩
      refine ⟨-Fa, (MvPolynomial.totalDegree_neg Fa).le.trans hFa, fun u => ?_⟩
      rcases ha u with ⟨ka, hka, hFa_eq⟩
      refine ⟨-ka, ?_, by simp [hFa_eq]⟩
      let _ : Fintype V := Fintype.ofFinite V
      have hneg : charInner (-a) (linV u).toFunC = -charInner a (linV u).toFunC := by simp [charInner]
      rw [hneg, hka]; push_cast; rfl
  obtain ⟨F, hF_deg, hF_eval⟩ := hpoly _ hres_mem
  have hval_F : ∀ u : Fin d → ZMod p,
      MvPolynomial.eval u F = (if linV u ∈ Oset then (1 : ZMod p) else 0) - (if u = 0 then (c : ZMod p) else 0) := fun u => by
    rcases hF_eval u with ⟨k, hkC, hkZ⟩
    have htriv_eq : trivChar V = (linV 0).toFunC := by ext v; simp [trivChar, linV, LinearChar.toFunC]
    have hsub : charInner (resChar V (χ - (c : ℂ) • trivChar Xbar)) (linV u).toFunC =
        charInner (resChar V χ) (linV u).toFunC - (c : ℂ) * charInner (linV 0).toFunC (linV u).toFunC := by
      let _ : Fintype V := Fintype.ofFinite V
      have hres_sub : resChar V (χ - (c : ℂ) • trivChar Xbar) = resChar V χ - (c : ℂ) • trivChar V := by
        ext v; simp [resChar, trivChar]
      rw [hres_sub, htriv_eq]
      simp only [charInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, mul_sub, mul_assoc, ← Finset.mul_sum]; ring
    have hdelta0 : charInner (linV 0).toFunC (linV u).toFunC = if u = 0 then 1 else 0 := by
      rw [charInner_isIrredChar (linearChar_isIrredChar _) (linearChar_isIrredChar _)]
      by_cases hu : u = 0
      · subst hu; simp
      · have hne : (linV 0).toFunC ≠ (linV u).toFunC := fun heq =>
          hu (hlinV_inj (MonoidHom.ext fun v => Units.ext (congr_fun heq v))).symm
        simp [hu, hne]
    rw [hsub, hinner_χ (linV u), hdelta0] at hkC
    have hk_eq : k = (if linV u ∈ Oset then (1 : ℤ) else 0) - (if u = 0 then c else 0) := by
      have : ((k : ℤ) : ℂ) = (((if linV u ∈ Oset then (1 : ℤ) else 0) - (if u = 0 then c else 0) : ℤ) : ℂ) := by
        rw [← hkC]; split_ifs <;> simp
      exact_mod_cast this
    rw [← hkZ, hk_eq]; split_ifs <;> simp
  have hcard_lin : Nat.card (LinearChar V) = p ^ d := by
    let : CommGroup V := { (inferInstance : Group V) with mul_comm := hV_ab.is_comm.comm }
    have : NeZero ((Monoid.exponent V : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity V ℂ, hV_card]
  have hlinV_surj : Function.Surjective linV :=
    (bijective_of_injective_of_card_eq hlinV_inj (by rw [Nat.card_eq_fintype_card, hcard_lin]; simp [ZMod.card])).2
  obtain ⟨uμ, huμ⟩ := hlinV_surj μ
  have huμ_ne0 : uμ ≠ 0 := fun h0 => hμ (by rw [← huμ, h0]; ext v; simp [linV])
  have hμ_in_O : μ ∈ Oset := ⟨1, funext fun v => by
    have : conjV_act 1 v = v := Subtype.ext (by dsimp only [conjV_act]; simp)
    rw [this]⟩
  have hF_ne0 : F ≠ 0 := fun h0 => by
    have h1 := hval_F uμ
    rw [h0, map_zero, huμ] at h1
    simp only [hμ_in_O, huμ_ne0, ↓reduceIte, sub_zero] at h1
    exact zero_ne_one h1
  have hbound := lem_2_5_poly_nonvanishing_proved p d hd1 F hF_ne0 hF_deg
  have hge_pow : p ^ (d - 1) ≤ Nat.card {u : Fin d → ZMod p // MvPolynomial.eval u F ≠ 0} := by
    have h1 : 1 ≤ p - F.totalDegree := by have := hp.two_le; omega
    exact le_trans (by simpa using Nat.mul_le_mul_right (p ^ (d - 1)) h1) hbound
  have hcard_le : Nat.card {u : Fin d → ZMod p // MvPolynomial.eval u F ≠ 0} ≤
      Nat.card {μ' : LinearChar V // μ' ∈ Oset} + 1 := by
    let _ : Fintype (Fin d → ZMod p) := inferInstance
    let _ : Fintype (LinearChar V) := Fintype.ofFinite (LinearChar V)
    have hsub : (Finset.univ.filter fun u : Fin d → ZMod p => MvPolynomial.eval u F ≠ 0) ⊆
        insert (0 : Fin d → ZMod p) (Finset.univ.filter fun u : Fin d → ZMod p => linV u ∈ Oset) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_insert, Finset.mem_filter]
      by_cases hu0 : u = 0
      · exact Or.inl hu0
      · refine Or.inr ⟨Finset.mem_univ _, ?_⟩
        by_contra hnot
        apply hu.2; rw [hval_F u]; simp [hu0, hnot]
    have hle1 := Finset.card_le_card hsub
    have hle2 := hle1.trans (Finset.card_insert_le _ _)
    have hcard_O : (Finset.univ.filter fun u : Fin d → ZMod p => linV u ∈ Oset).card =
        Nat.card {μ' : LinearChar V // μ' ∈ Oset} := by
      let eLin : (Fin d → ZMod p) ≃ LinearChar V := Equiv.ofBijective linV ⟨hlinV_inj, hlinV_surj⟩
      let eO : {u : Fin d → ZMod p // linV u ∈ Oset} ≃ {μ' : LinearChar V // μ' ∈ Oset} :=
        { toFun := fun x => ⟨linV x.1, x.2⟩
          invFun := fun y => ⟨eLin.symm y.1, by
            have h1 : linV (eLin.symm y.1) = y.1 := eLin.apply_symm_apply y.1
            rw [h1]; exact y.2⟩
          left_inv := fun x => Subtype.ext (eLin.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (eLin.apply_symm_apply y.1) }
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr eO]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    omega
  have htarget : Nat.card {μ' : LinearChar V // μ' ∈ Oset} =
      Nat.card {μ' : LinearChar V // ∃ g : Xbar,
        (fun v : V => μ ⟨g * v.1 * g⁻¹, by
          rcases v.2 with ⟨n, hn, hv⟩
          induction g using QuotientGroup.induction_on with
          | H x =>
            refine ⟨x * n * x⁻¹, (corePSubgroup_normal X p).conj_mem n hn x, ?_⟩
            rw [← hv]; rfl⟩) = μ'} := rfl
  rw [← htarget]
  change p ^ (d - 1) - 1 ≤ _
  omega

private lemma lem32_part5 {X : Type*} [Group X] [Finite X] (p : ℕ) [Fact p.Prime]
    (hX_solv : Group.IsSolvable X) (hR_X : HasPropertyR X) (hX_dvd : p ∣ Nat.card X)
    (hPart2a : corePSubgroup (X ⧸ corePSubgroup X p) p = ⊥)
    (hPart2c : IsCyclic (corePSubgroup X p) → ¬ p ∣ Nat.card (X ⧸ corePSubgroup X p)) :
    p ∣ Nat.card (X ⧸ corePSubgroup X p) → p ≠ 2 →
      ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ IsPGroup q (fittingSubgroup (X ⧸ corePSubgroup X p)) ∧
        ¬ IsCyclic (fittingSubgroup (X ⧸ corePSubgroup X p)) := by
  have hp : p.Prime := Fact.out
  let N := corePSubgroup X p
  let H := X ⧸ N
  have hH_solv : Group.IsSolvable H := inferInstance
  have hNp : IsPGroup p N := isPGroup_corePSubgroup p
  intro hp_H hp2
  have hFH_norm : (fittingSubgroup H).Normal := fittingSubgroup_normal H
  have hFH_nilp : Group.IsNilpotent (fittingSubgroup H) := isNilpotent_fittingSubgroup
  have hFH_not_p : ¬ p ∣ Nat.card (fittingSubgroup H) := by
    intro hdvd_FH
    obtain ⟨PF⟩ := (inferInstance : Nonempty (Sylow p (fittingSubgroup H)))
    have hPF_norm : (PF : Subgroup (fittingSubgroup H)).Normal := inferInstance
    have hPF_char : (PF : Subgroup (fittingSubgroup H)).Characteristic := PF.characteristic_of_normal hPF_norm
    let PF_H : Subgroup H := (PF : Subgroup (fittingSubgroup H)).map (fittingSubgroup H).subtype
    have hPF_H_norm : PF_H.Normal := normal_map_subtype_of_characteristic _ _ hPF_char
    have hPF_H_p : IsPGroup p PF_H := PF.isPGroup'.map _
    have hPF_bot : PF_H = ⊥ := le_bot_iff.mp (hPart2a ▸ le_corePSubgroup hPF_H_norm hPF_H_p)
    have hPF_card1 : Nat.card PF = 1 := by
      have h1 : Nat.card PF_H = 1 := by rw [hPF_bot, Subgroup.card_bot]
      rwa [Nat.card_congr ((PF : Subgroup (fittingSubgroup H)).equivMapOfInjective (fittingSubgroup H).subtype Subtype.val_injective).toEquiv]
    have hndvd : ¬ p ∣ Nat.card (fittingSubgroup H) := by
      rw [← Subgroup.card_mul_index (PF : Subgroup (fittingSubgroup H)), hPF_card1, one_mul]
      exact PF.not_dvd_index
    exact hndvd hdvd_FH
  have hFH_nc : ¬ IsCyclic (fittingSubgroup H) := by
    intro hFH_cyc
    let conjFH : H →* MulAut (fittingSubgroup H) :=
      { toFun := fun h =>
          { toFun := fun f => ⟨h * f.1 * h⁻¹, hFH_norm.conj_mem f.1 f.2 h⟩
            invFun := fun f => ⟨h⁻¹ * f.1 * h, by
              have := hFH_norm.conj_mem' f.1 f.2 h; simpa [mul_assoc] using this⟩
            left_inv := fun f => Subtype.ext (by group)
            right_inv := fun f => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by
              change h * (a.1 * b.1) * h⁻¹ = (h * a.1 * h⁻¹) * (h * b.1 * h⁻¹); group) }
        map_one' := MulEquiv.ext fun f => Subtype.ext (by simp)
        map_mul' := fun h₁ h₂ => MulEquiv.ext fun f => Subtype.ext (by
          change (h₁ * h₂) * f.1 * (h₁ * h₂)⁻¹ = h₁ * (h₂ * f.1 * h₂⁻¹) * h₁⁻¹; group) }
    have hAut_comm : ∀ τ₁ τ₂ : MulAut (fittingSubgroup H), τ₁ * τ₂ = τ₂ * τ₁ := fun τ₁ τ₂ => by
      obtain ⟨g, hg⟩ := hFH_cyc
      obtain ⟨k₁, hk₁⟩ := hg (τ₁ g)
      obtain ⟨k₂, hk₂⟩ := hg (τ₂ g)
      apply MulEquiv.ext; intro x
      obtain ⟨m, rfl⟩ := hg x
      change τ₁ (τ₂ (g ^ m)) = τ₂ (τ₁ (g ^ m))
      have hk₁' : g ^ k₁ = τ₁ g := hk₁
      have hk₂' : g ^ k₂ = τ₂ g := hk₂
      rw [map_zpow, map_zpow, map_zpow, map_zpow, ← hk₁', ← hk₂', map_zpow, map_zpow, ← hk₁', ← hk₂',
        ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
      congr 1; ring
    have hcomm_le_FH : commutator H ≤ fittingSubgroup H := by
      rw [commutator, Subgroup.commutator_le]
      intro a _ b _
      have hker : ⁅a, b⁆ ∈ conjFH.ker := by
        rw [MonoidHom.mem_ker]
        simp only [commutatorElement_def, map_mul, map_inv]
        rw [hAut_comm (conjFH a) (conjFH b)]; group
      have hcent : ⁅a, b⁆ ∈ Subgroup.centralizer (fittingSubgroup H : Set H) := by
        rw [Subgroup.mem_centralizer_iff]; intro f hf
        have h1 : conjFH ⁅a, b⁆ ⟨f, hf⟩ = ⟨f, hf⟩ := by rw [hker]; rfl
        have h2 : ⁅a, b⁆ * f * ⁅a, b⁆⁻¹ = f := congr_arg Subtype.val h1
        calc f * ⁅a, b⁆ = (⁅a, b⁆ * f * ⁅a, b⁆⁻¹) * ⁅a, b⁆ := by rw [h2]
          _ = ⁅a, b⁆ * f := by group
      exact centralizer_fittingSubgroup_le_of_isSolvable hH_solv hcent
    have hp_dvd_abH : p ∣ Nat.card (Abelianization H) := by
      have h1 : Nat.card H = Nat.card (Abelianization H) * Nat.card (commutator H) :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator H)
      rw [h1] at hp_H
      have hcop_c : Nat.Coprime p (Nat.card (commutator H)) :=
        hp.coprime_iff_not_dvd.mpr fun hd => hFH_not_p (hd.trans (Subgroup.card_dvd_of_le hcomm_le_FH))
      exact hcop_c.dvd_of_dvd_mul_right hp_H
    have hex_surj_H : ∃ φ : H →* Multiplicative (ZMod p), Function.Surjective φ := by
      have : Finite (Abelianization H) := Quotient.finite _
      obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow p (Abelianization H)))
      have hS_dvd : p ∣ Nat.card S := by
        have h1 := Subgroup.card_mul_index (S : Subgroup (Abelianization H))
        have hcop_S : Nat.Coprime p (S : Subgroup (Abelianization H)).index :=
          hp.coprime_iff_not_dvd.mpr S.not_dvd_index
        exact hcop_S.dvd_of_dvd_mul_right (h1 ▸ hp_dvd_abH)
      obtain ⟨M, _, _, hM_idx, _, _⟩ := exists_maximal_normal_index_p hp S.isPGroup' (H := ⊥)
        (by
          intro hbot_top
          have h1 : Nat.card S = 1 := by
            have h2 := congr_arg (fun K : Subgroup S => Nat.card K) hbot_top
            rw [Subgroup.card_bot, Nat.card_congr Subgroup.topEquiv.toEquiv] at h2
            exact h2.symm
          rw [h1] at hS_dvd; exact hp.not_dvd_one hS_dvd)
      have hS_cop : Nat.Coprime (Nat.card (S : Subgroup (Abelianization H))) (S : Subgroup (Abelianization H)).index := by
        obtain ⟨k, hk⟩ := S.isPGroup'.exists_card_eq
        rw [hk]; exact (hp.coprime_iff_not_dvd.mpr S.not_dvd_index).pow_left k
      obtain ⟨T, hT_comp⟩ := Subgroup.exists_right_complement'_of_coprime hS_cop
      let K_ab : Subgroup (Abelianization H) := M.map (S : Subgroup (Abelianization H)).subtype ⊔ T
      have hKab_idx : K_ab.index = p := by
        have hbijST := (Subgroup.isComplement_iff_bijective (S : Subgroup (Abelianization H)) T).mp (Subgroup.isComplement'_def.mp hT_comp)
        have hcard_ab : Nat.card (Abelianization H) = Nat.card S * Nat.card T := by
          rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ hbijST)]
        let eK : M × T ≃ K_ab :=
          { toFun := fun x => ⟨x.1.1.1 * x.2.1, mul_mem (Subgroup.mem_sup_left ⟨x.1.1, x.1.2, rfl⟩) (Subgroup.mem_sup_right x.2.2)⟩
            invFun := fun y =>
              let z := (Equiv.ofBijective _ hbijST).symm y.1
              ⟨⟨z.1, by
                have hle : K_ab ≤ {w : Abelianization H | ∃ m ∈ M, ∃ t ∈ T, m.1 * t = w} := by
                  let W : Subgroup (Abelianization H) :=
                    { carrier := {w | ∃ m ∈ M, ∃ t ∈ T, m.1 * t = w}
                      one_mem' := ⟨1, M.one_mem, 1, T.one_mem, mul_one 1⟩
                      mul_mem' {a b} ha hb := by
                        rcases ha with ⟨m₁, hm₁, t₁, ht₁, rfl⟩
                        rcases hb with ⟨m₂, hm₂, t₂, ht₂, rfl⟩
                        exact ⟨m₁ * m₂, mul_mem hm₁ hm₂, t₁ * t₂, mul_mem ht₁ ht₂, by
                          change m₁.1 * m₂.1 * (t₁ * t₂) = m₁.1 * t₁ * (m₂.1 * t₂)
                          rw [mul_assoc m₁.1 m₂.1, ← mul_assoc m₂.1 t₁, mul_comm m₂.1 t₁]; group⟩
                      inv_mem' {a} ha := by
                        rcases ha with ⟨m, hm, t, ht, rfl⟩
                        exact ⟨m⁻¹, inv_mem hm, t⁻¹, inv_mem ht, by
                          change m.1⁻¹ * t⁻¹ = (m.1 * t)⁻¹
                          rw [mul_inv_rev, mul_comm]⟩ }
                  have hsub : K_ab ≤ W := sup_le
                    (fun _ hx => by rcases hx with ⟨m, hm, rfl⟩; exact ⟨m, hm, 1, T.one_mem, mul_one _⟩)
                    (fun t ht => ⟨1, M.one_mem, t, ht, one_mul t⟩)
                  exact hsub
                rcases hle y.2 with ⟨m, hm, t, ht, hmt⟩
                have heq := hbijST.1 (a₁ := (z.1, z.2)) (a₂ := (m, ⟨t, ht⟩))
                  (((Equiv.ofBijective _ hbijST).apply_symm_apply y.1).trans hmt.symm)
                have : z.1 = m := congr_arg Prod.fst heq
                rwa [this]⟩, z.2⟩
            left_inv := fun ⟨m, t⟩ => by
              have h1 : (Equiv.ofBijective _ hbijST).symm (m.1.1 * t.1) = (m.1, t) :=
                (Equiv.ofBijective _ hbijST).symm_apply_eq.mpr rfl
              have hp1 : ((Equiv.ofBijective _ hbijST).symm (m.1.1 * t.1)).1 = m.1 := congr_arg Prod.fst h1
              have hp2 : ((Equiv.ofBijective _ hbijST).symm (m.1.1 * t.1)).2 = t := congr_arg Prod.snd h1
              exact Prod.ext (Subtype.ext hp1) hp2
            right_inv := fun y => Subtype.ext ((Equiv.ofBijective _ hbijST).apply_symm_apply y.1) }
        have hcard_K : Nat.card K_ab = Nat.card M * Nat.card T := by
          rw [← Nat.card_prod, Nat.card_congr eK]
        have h1 := Subgroup.card_mul_index K_ab
        have h2 := Subgroup.card_mul_index M
        rw [hcard_K, hcard_ab, ← h2, hM_idx] at h1
        have h3 : (Nat.card M * Nat.card T) * K_ab.index = (Nat.card M * Nat.card T) * p := by
          linear_combination h1
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos Nat.card_pos Nat.card_pos) h3
      have hQ_card : Nat.card (Abelianization H ⧸ K_ab) = p := by rw [← Subgroup.index_eq_card, hKab_idx]
      have hQ_cyc : IsCyclic (Abelianization H ⧸ K_ab) := isCyclic_of_prime_card hQ_card
      obtain ⟨gQ, hgQ⟩ := hQ_cyc
      have hgQ_ord : orderOf gQ = p := by
        have htop : Subgroup.zpowers gQ = ⊤ := eq_top_iff.mpr fun y _ => hgQ y
        have h1 : Nat.card (Subgroup.zpowers gQ) = Nat.card (Abelianization H ⧸ K_ab) := by
          rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv]
        rw [Nat.card_zpowers, hQ_card] at h1; exact h1
      have hgQ_p : gQ ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hgQ_ord)
      let fZ : Multiplicative (ZMod p) →* (Abelianization H ⧸ K_ab) :=
        { toFun := fun k => gQ ^ (Multiplicative.toAdd k).val
          map_one' := by simp
          map_mul' := fun k₁ k₂ => by
            change gQ ^ (Multiplicative.toAdd k₁ + Multiplicative.toAdd k₂).val =
              gQ ^ (Multiplicative.toAdd k₁).val * gQ ^ (Multiplicative.toAdd k₂).val
            rw [ZMod.val_add, ← pow_add]
            have hmod := Nat.div_add_mod ((Multiplicative.toAdd k₁).val + (Multiplicative.toAdd k₂).val) p
            conv_rhs => rw [← hmod, pow_add, pow_mul, hgQ_p, one_pow, one_mul] }
      let eZ : Multiplicative (ZMod p) ≃* (Abelianization H ⧸ K_ab) :=
        MulEquiv.ofBijective fZ
          (bijective_of_injective_of_card_eq (fun k₁ k₂ h => by
            have hmod := pow_eq_pow_iff_modEq.mp h
            rw [hgQ_ord] at hmod
            exact Multiplicative.toAdd.injective (ZMod.val_injective p (by
              rwa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod)))
            (by rw [hQ_card, Nat.card_eq_fintype_card]; simp [ZMod.card]))
      exact ⟨eZ.symm.toMonoidHom.comp ((QuotientGroup.mk' K_ab).comp Abelianization.of),
        eZ.symm.surjective.comp ((QuotientGroup.mk'_surjective K_ab).comp QuotientGroup.mk_surjective)⟩
    obtain ⟨φH, hφH_surj⟩ := hex_surj_H
    let φX : X →* Multiplicative (ZMod p) := φH.comp (QuotientGroup.mk' N)
    have hφX_surj : Function.Surjective φX := hφH_surj.comp (QuotientGroup.mk'_surjective N)
    obtain ⟨PX⟩ := (inferInstance : Nonempty (Sylow p X))
    have hPX_nc : ¬ IsCyclic PX := fun hcyc => by
      have hN_cyc : IsCyclic N := Subgroup.isCyclic_of_le (hNp.le_sylow_of_normal PX)
      exact hPart2c hN_cyc hp_H
    have hloc_X : HasLocalPropertyR X p := (lem_2_1_basics_proved.2.2.mp hR_X) p hp hX_dvd
    have h25 := (lem_2_5_small_support_proved p hp PX hPX_nc hloc_X).2.2 ⟨φX, hφX_surj⟩
    exact hp2 h25.1
  have hR_H : HasPropertyR H := hasPropertyR_quotient_proved N hR_X
  have hF_H : HasConditionF H := by
    rw [hasConditionF_tfae_proved.1]
    intro r hr hrH
    obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow r H))
    exact (lem_2_2_brauer_proved r hr hrH R).2.1 ((lem_2_1_basics_proved.2.2.mp hR_H) r hr hrH)
  have hFH_ne1 : Nat.card (fittingSubgroup H) ≠ 1 := fun h1 => hFH_nc (by
    have : Subsingleton (fittingSubgroup H) := (Nat.card_eq_one_iff_unique.mp h1).1; infer_instance)
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hFH_ne1
  have hqp : q ≠ p := fun h => hFH_not_p (h ▸ hq_dvd)
  have hFH_q : IsPGroup q (fittingSubgroup H) := by
    rw [isPGroup_iff_primeFactors_card_subset hq_prime.ne_zero]
    intro r hr
    obtain ⟨hr_prime, hr_dvd, _⟩ := Nat.mem_primeFactors.mp hr
    have hrq : r = q := by
      by_contra hrq
      exact hFH_nc (hF_H (fittingSubgroup H) hFH_nilp ⟨r, q, hr_prime, hq_prime, hrq, hr_dvd, hq_dvd⟩)
    rw [hrq]
    exact Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_refl q, hq_prime.ne_zero⟩
  exact ⟨q, hq_prime, hqp, hFH_q, hFH_nc⟩

/-- **Lemma 3.2** (parts (1), (2), (4), (5); CFSG-free, zero external hypotheses; exact signature
matching `Rukolaine.Paper.lem_3_2_coprime_reduction`). -/
theorem lem_3_2_coprime_reduction_proved {G : Type*} [Group G] [Finite G]
    (hSolv : Group.IsSolvable G) (hR : HasPropertyR G) (p : ℕ) (hp : p.Prime)
    (hdvd : p ∣ Nat.card G) :
    let X := G ⧸ corePPrimeSubgroup G p
    let N := corePSubgroup X p
    let H := X ⧸ N
    let ΦN : Subgroup X := (frattini N).map N.subtype
    haveI hΦN_norm : ΦN.Normal := by
      constructor
      intro x hx g
      rcases hx with ⟨u, hu, rfl⟩
      let φ : MulAut N :=
        { toFun := fun n => ⟨g * n.1 * g⁻¹, (corePSubgroup_normal X p).conj_mem n.1 n.2 g⟩
          invFun := fun n => ⟨g⁻¹ * n.1 * g, by
            have := (corePSubgroup_normal X p).conj_mem' n.1 n.2 g
            simpa [mul_assoc] using this⟩
          left_inv := fun n => by ext; simp [mul_assoc]
          right_inv := fun n => by ext; simp [mul_assoc]
          map_mul' := fun a b => by ext; simp [mul_assoc] }
      have hchar : (frattini N).Characteristic := inferInstance
      have hmem : φ u ∈ frattini N := by
        have := (Subgroup.characteristic_iff_map_le.mp hchar) φ
        exact this ⟨u, hu, rfl⟩
      exact ⟨φ u, hmem, rfl⟩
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
            (fun v : V => μ ⟨g * v.1 * g⁻¹, by
              rcases v.2 with ⟨n, hn, hv⟩
              induction g using QuotientGroup.induction_on with
              | H x =>
                refine ⟨x * n * x⁻¹, (corePSubgroup_normal X p).conj_mem n hn x, ?_⟩
                rw [← hv]; rfl⟩) = μ'})) ∧
    (p ∣ Nat.card H → p ≠ 2 →
      ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ IsPGroup q (fittingSubgroup H) ∧ ¬ IsCyclic (fittingSubgroup H)) := by
  have : Fact p.Prime := ⟨hp⟩
  let O := corePPrimeSubgroup G p
  let X := G ⧸ O
  let N := corePSubgroup X p
  let H := X ⧸ N
  let ΦN : Subgroup X := (frattini N).map N.subtype
  have hΦN_norm : ΦN.Normal := normal_map_subtype_of_characteristic N (frattini N) inferInstance
  have hR_X : HasPropertyR X := hasPropertyR_quotient_proved O hR
  have hX_solv : Group.IsSolvable X := inferInstance
  have hO_cop : Nat.Coprime (Nat.card O) p := coprime_card_corePPrimeSubgroup p
  have hOX_bot : corePPrimeSubgroup X p = ⊥ := corePPrimeSubgroup_quotient_eq_bot p
  have hN_eq_F : N = fittingSubgroup X := (fittingSubgroup_eq_corePSubgroup_of_corePPrime_bot p hOX_bot).symm
  have hX_dvd : p ∣ Nat.card X := by
    have hcard : Nat.card G = Nat.card X * Nat.card O :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup O
    rw [hcard] at hdvd
    exact hO_cop.symm.dvd_of_dvd_mul_right hdvd
  have hN_ne_bot : N ≠ ⊥ := by
    intro hbot
    have hC : Subgroup.centralizer (fittingSubgroup X : Set X) ≤ fittingSubgroup X :=
      centralizer_fittingSubgroup_le_of_isSolvable hX_solv
    rw [← hN_eq_F, hbot] at hC
    have htop : (⊤ : Subgroup X) ≤ ⊥ := by
      calc (⊤ : Subgroup X) ≤ Subgroup.centralizer ((⊥ : Subgroup X) : Set X) := fun g _ x hx => by
            change x ∈ (⊥ : Subgroup X) at hx; rw [Subgroup.mem_bot] at hx; subst hx; simp
        _ ≤ ⊥ := hC
    have hcard1 : Nat.card X = 1 := by
      have htb : (⊤ : Subgroup X) = ⊥ := le_bot_iff.mp htop
      have h1 : Nat.card (⊤ : Subgroup X) = Nat.card (⊥ : Subgroup X) :=
        congr_arg (fun S : Subgroup X => Nat.card S) htb
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Subgroup.card_bot] at h1
      exact h1
    rw [hcard1] at hX_dvd
    exact hp.not_dvd_one hX_dvd
  have hPart1b := lem32_part1b (G := G) p
  have hPart2a : corePSubgroup H p = ⊥ := corePSubgroup_quotient_eq_bot p
  have hPart2b := lem32_part2b hX_solv p hN_eq_F
  have hPart2c := lem32_part2c p hN_ne_bot hPart2b
  have hPart2d := lem32_part2d p hPart2c
  have hPart4 : ∀ K : Subgroup H, K.Normal → K ≠ ⊥ → Nat.Coprime (Nat.card K) p →
      (∀ v : N.map (QuotientGroup.mk' ΦN), (∀ g : X, (QuotientGroup.mk g : H) ∈ K →
          (QuotientGroup.mk g : X ⧸ ΦN) * v.1 * (QuotientGroup.mk g : X ⧸ ΦN)⁻¹ = v.1) → v = 1) →
      (∃ L : Subgroup (X ⧸ ΦN), N.map (QuotientGroup.mk' ΦN) ⊓ L = ⊥ ∧ N.map (QuotientGroup.mk' ΦN) ⊔ L = ⊤) ∧
      (∀ μ : LinearChar (N.map (QuotientGroup.mk' ΦN)), μ ≠ 1 →
        p ^ (genRank p N - 1) - 1 ≤
          Nat.card {μ' : LinearChar (N.map (QuotientGroup.mk' ΦN)) // ∃ g : X ⧸ ΦN,
            (fun v : N.map (QuotientGroup.mk' ΦN) => μ ⟨g * v.1 * g⁻¹, by
              rcases v.2 with ⟨n, hn, hv⟩
              induction g using QuotientGroup.induction_on with
              | H x =>
                refine ⟨x * n * x⁻¹, (corePSubgroup_normal X p).conj_mem n hn x, ?_⟩
                rw [← hv]; rfl⟩) = μ'}) := by
    intro K hK_norm hK_ne hK_cop hCV_triv
    have hsplit := lem32_part4_split p hΦN_norm K hK_norm hK_ne hK_cop hCV_triv
    exact ⟨hsplit, lem32_part4_orbit p hR_X hΦN_norm hsplit⟩
  have hPart5 := lem32_part5 p hX_solv hR_X hX_dvd hPart2a hPart2c
  exact ⟨hR_X, hPart1b, hPart2a, hPart2b, hPart2c, hPart2d, hPart4, hPart5⟩

end Lemma32

end Rukolaine.Proofs
