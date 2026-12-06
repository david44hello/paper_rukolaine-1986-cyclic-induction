/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Defs.SolvableDefs
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.PolyNonvanishing
public import Rukolaine.Proofs.Theorem11
public import Rukolaine.Proofs.TausskyMaxClass
public import Rukolaine.Proofs.TausskyTheorem
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow

/-!
# Odd Heisenberg Local Criterion and Full Lemma 2.7

This module proves **Lemma 2.7(2)** (`lem_2_7_part2_proved`) and combines it with
`TausskyTheorem.lem_2_7_part1_proved` to prove the complete **`lem_2_7_nilp_heis_proved`**:
- Exact structure of `Heis3 p` (order `p^3`, exponent `p`, `center = commutator = {v = 0}`,
  `Abelianization (Heis3 p) ≃* Multiplicative (Fin 2 → ZMod p)`),
- Complete explicit classification of `Irr(Heis3 p) = {heisLin p u} ∪ {heisNonlin p a}`,
- Exact mod-`p` cyclic induction space `I_p(Heis3 p) = affineLineSpan p × 𝔽_p · S`,
- **`lem_2_7_part2_proved`** via `Theorem11.local_iff_fusion` and
  `PolyNonvanishing.punctured_opposite_weights_dot_eq_zero`,
- **`lem_2_7_nilp_heis_proved`**.
-/

@[expose] public section

noncomputable section

open scoped Classical BigOperators commutatorElement

namespace Rukolaine.Proofs

/-! ## Section 1: Structure and Irreducible Characters of `Heis3 p` -/

section HeisStructure

private lemma heis3_two_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

private lemma heis3_two_inv_add_two_inv (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := heis3_two_ne_zero p hp2
  have h : (2 : ZMod p) * ((2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹) = (2 : ZMod p) * 1 := by
    rw [mul_add, mul_inv_cancel₀ h2, mul_one]; ring
  exact mul_left_cancel₀ h2 h

lemma heis3_card (p : ℕ) [NeZero p] : Nat.card (Heis3 p) = p ^ 3 := by
  let e : Heis3 p ≃ (Fin 2 → ZMod p) × ZMod p :=
    { toFun := fun x => (x.v, x.z)
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_zmod]
  simp [ZMod.card]; ring

lemma heis3_pow_eq (p : ℕ) (x : Heis3 p) (k : ℕ) :
    x ^ k = ⟨(k : ZMod p) • x.v, (k : ZMod p) * x.z⟩ := by
  induction k with
  | zero =>
    ext i
    · change (0 : Fin 2 → ZMod p) i = _; simp
    · change (0 : ZMod p) = _; simp
  | succ k ih =>
    rw [pow_succ, ih]
    have hsymp : sympForm ((k : ZMod p) • x.v) x.v = 0 := by
      simp only [sympForm, Pi.smul_apply, smul_eq_mul]; ring
    ext i
    · change ((k : ZMod p) • x.v + x.v) i = (((k + 1 : ℕ) : ZMod p) • x.v) i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    · change (k : ZMod p) * x.z + x.z + (2 : ZMod p)⁻¹ * sympForm ((k : ZMod p) • x.v) x.v =
        ((k + 1 : ℕ) : ZMod p) * x.z
      rw [hsymp, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]; ring

lemma heis3_pow_p (p : ℕ) (x : Heis3 p) : x ^ p = 1 := by
  rw [heis3_pow_eq, ZMod.natCast_self]
  ext i
  · change ((0 : ZMod p) • x.v) i = (0 : Fin 2 → ZMod p) i; simp
  · change (0 : ZMod p) * x.z = 0; simp

lemma heis3_commutator_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x y : Heis3 p) :
    ⁅x, y⁆ = ⟨0, sympForm x.v y.v⟩ := by
  rw [commutatorElement_def]
  have h2 : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 := heis3_two_inv_add_two_inv p hp2
  ext i
  · change ((x.v + y.v + -x.v) + -y.v) i = (0 : Fin 2 → ZMod p) i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]; ring
  · change x.z + y.z + (2 : ZMod p)⁻¹ * sympForm x.v y.v + -x.z +
        (2 : ZMod p)⁻¹ * sympForm (x.v + y.v) (-x.v) + -y.z +
        (2 : ZMod p)⁻¹ * sympForm (x.v + y.v + -x.v) (-y.v) = sympForm x.v y.v
    have hs1 : sympForm (x.v + y.v) (-x.v) = sympForm x.v y.v := by
      simp only [sympForm, Pi.add_apply, Pi.neg_apply]; ring
    have hs2 : sympForm (x.v + y.v + -x.v) (-y.v) = 0 := by
      simp only [sympForm, Pi.add_apply, Pi.neg_apply]; ring
    rw [hs1, hs2]
    linear_combination sympForm x.v y.v * h2

lemma heis3_conj_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (g x : Heis3 p) :
    g⁻¹ * x * g = ⟨x.v, x.z - sympForm g.v x.v⟩ := by
  have h2 : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 := heis3_two_inv_add_two_inv p hp2
  ext i
  · change (-g.v + x.v + g.v) i = x.v i
    simp only [Pi.add_apply, Pi.neg_apply]; ring
  · change -g.z + x.z + (2 : ZMod p)⁻¹ * sympForm (-g.v) x.v + g.z +
        (2 : ZMod p)⁻¹ * sympForm (-g.v + x.v) g.v = x.z - sympForm g.v x.v
    have hs1 : sympForm (-g.v) x.v = -sympForm g.v x.v := by
      simp only [sympForm, Pi.neg_apply]; ring
    have hs2 : sympForm (-g.v + x.v) g.v = -sympForm g.v x.v := by
      simp only [sympForm, Pi.add_apply, Pi.neg_apply]; ring
    rw [hs1, hs2]
    linear_combination -sympForm g.v x.v * h2

lemma heis3_mem_center_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : Heis3 p) :
    x ∈ Subgroup.center (Heis3 p) ↔ x.v = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hx
    have h0 := congr_arg Heis3.z (hx ⟨![1, 0], 0⟩)
    have h1 := congr_arg Heis3.z (hx ⟨![0, 1], 0⟩)
    have h2 : (2 : ZMod p) ≠ 0 := heis3_two_ne_zero p hp2
    have hinv_ne : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero h2
    have hv1 : x.v 1 = 0 := by
      have h0' : 0 + x.z + (2 : ZMod p)⁻¹ * sympForm ![1, 0] x.v =
          x.z + 0 + (2 : ZMod p)⁻¹ * sympForm x.v ![1, 0] := h0
      have : (2 : ZMod p)⁻¹ * x.v 1 = (2 : ZMod p)⁻¹ * (-x.v 1) := by
        simp only [sympForm, zero_add, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          one_mul, zero_mul, sub_zero] at h0'
        linear_combination h0'
      have hsub : (2 : ZMod p)⁻¹ * (x.v 1 + x.v 1) = 0 := by linear_combination this
      have hsum : x.v 1 + x.v 1 = 0 := (mul_eq_zero.mp hsub).resolve_left hinv_ne
      have h2v : (2 : ZMod p) * x.v 1 = 0 := by linear_combination hsum
      exact (mul_eq_zero.mp h2v).resolve_left h2
    have hv0 : x.v 0 = 0 := by
      have h1' : 0 + x.z + (2 : ZMod p)⁻¹ * sympForm ![0, 1] x.v =
          x.z + 0 + (2 : ZMod p)⁻¹ * sympForm x.v ![0, 1] := h1
      have : (2 : ZMod p)⁻¹ * (-x.v 0) = (2 : ZMod p)⁻¹ * x.v 0 := by
        simp only [sympForm, zero_add, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          one_mul, zero_mul, sub_zero, zero_sub, mul_one, mul_zero] at h1'
        linear_combination h1'
      have hsub : (2 : ZMod p)⁻¹ * (x.v 0 + x.v 0) = 0 := by linear_combination -this
      have hsum : x.v 0 + x.v 0 = 0 := (mul_eq_zero.mp hsub).resolve_left hinv_ne
      have h2v : (2 : ZMod p) * x.v 0 = 0 := by linear_combination hsum
      exact (mul_eq_zero.mp h2v).resolve_left h2
    ext i; fin_cases i <;> assumption
  · intro hv g
    ext i
    · change (g.v + x.v) i = (x.v + g.v) i; rw [hv]; simp
    · change g.z + x.z + (2 : ZMod p)⁻¹ * sympForm g.v x.v =
        x.z + g.z + (2 : ZMod p)⁻¹ * sympForm x.v g.v
      rw [hv]; simp [sympForm, add_comm]

lemma heis3_commutator_eq_center (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    commutator (Heis3 p) = Subgroup.center (Heis3 p) := by
  apply le_antisymm
  · rw [commutator, Subgroup.commutator_le]
    intro x _ y _
    rw [heis3_commutator_eq p hp2, heis3_mem_center_iff p hp2]
  · intro x hx
    rw [heis3_mem_center_iff p hp2] at hx
    have heq : x = ⁅(⟨![1, 0], 0⟩ : Heis3 p), ⟨![0, x.z], 0⟩⁆ := by
      rw [heis3_commutator_eq p hp2]
      ext i
      · simp [hx]
      · simp [sympForm]
    rw [heq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Projection `Heis3 p →* Multiplicative (Fin 2 → ZMod p)` with kernel `commutator (Heis3 p)`. -/
def heisProj (p : ℕ) : Heis3 p →* Multiplicative (Fin 2 → ZMod p) where
  toFun x := Multiplicative.ofAdd x.v
  map_one' := rfl
  map_mul' _ _ := rfl

lemma heisProj_surjective (p : ℕ) : Function.Surjective (heisProj p) := fun v =>
  ⟨⟨Multiplicative.toAdd v, 0⟩, by simp [heisProj]⟩

lemma heisProj_ker (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (heisProj p).ker = commutator (Heis3 p) := by
  rw [heis3_commutator_eq_center p hp2]
  ext x
  rw [MonoidHom.mem_ker, heis3_mem_center_iff p hp2]
  change Multiplicative.ofAdd x.v = 1 ↔ x.v = 0
  exact ⟨fun h => Multiplicative.ofAdd.injective h, fun h => by rw [h]; rfl⟩

/-- Canonical isomorphism `Abelianization (Heis3 p) ≃* Multiplicative (Fin 2 → ZMod p)`. -/
def heisAbEquiv (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Abelianization (Heis3 p) ≃* Multiplicative (Fin 2 → ZMod p) :=
  (QuotientGroup.quotientMulEquivOfEq (heisProj_ker p hp2).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (heisProj p) (heisProj_surjective p))

/-- Primitive `p`-th root of unity `ζ = exp(2πi/p)` in `ℂ`. -/
def heisZeta (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

lemma heisZeta_prim (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (heisZeta p) p :=
  Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero

lemma heisZeta_sum_eq (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    ∑ z : ZMod p, heisZeta p ^ (a * z).val = if a = 0 then (p : ℂ) else 0 := by
  have hp : p.Prime := Fact.out
  have hζ := heisZeta_prim p
  by_cases ha : a = 0
  · subst ha; simp [ZMod.card]
  · simp only [ha, ↓reduceIte]
    let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ a ha
    have h1 : ∑ z : ZMod p, heisZeta p ^ (a * z).val = ∑ w : ZMod p, heisZeta p ^ w.val :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [h1]
    have h2 : ∑ w : ZMod p, heisZeta p ^ w.val = ∑ k ∈ Finset.range p, heisZeta p ^ k := by
      refine Finset.sum_bij (fun w _ => w.val) (fun w _ => Finset.mem_range.mpr (ZMod.val_lt w))
        (fun w₁ _ w₂ _ h => ZMod.val_injective p h)
        (fun k hk => ⟨(k : ZMod p), Finset.mem_univ _, by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]⟩)
        (fun _ _ => rfl)
    rw [h2]
    exact hζ.geom_sum_eq_zero hp.one_lt

/-- The `p^2` linear characters of `Heis3 p`, indexed by `u : Fin 2 → ZMod p`. -/
def heisLin (p : ℕ) [Fact p.Prime] (u : Fin 2 → ZMod p) : LinearChar (Heis3 p) :=
  let hp : p.Prime := Fact.out
  let hζ := heisZeta_prim p
  let ζu : ℂˣ := Units.mk0 (heisZeta p) (hζ.ne_zero hp.ne_zero)
  { toFun := fun x => ζu ^ (∑ i : Fin 2, u i * x.v i).val
    map_one' := by
      change ζu ^ (∑ i : Fin 2, u i * (0 : Fin 2 → ZMod p) i).val = 1
      simp
    map_mul' := fun x y => by
      change ζu ^ (∑ i : Fin 2, u i * (x.v + y.v) i).val = _
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [ZMod.val_add, ← pow_add]
      have hpow : ζu ^ p = 1 := Units.ext (by simpa [ζu] using hζ.pow_eq_one)
      have hmod := Nat.div_add_mod
        ((∑ i : Fin 2, u i * x.v i).val + (∑ i : Fin 2, u i * y.v i).val) p
      conv_rhs => rw [← hmod, pow_add, pow_mul, hpow, one_pow, one_mul] }

lemma heisLin_injective (p : ℕ) [Fact p.Prime] : Function.Injective (heisLin p) := by
  intro u v huv
  have hζ := heisZeta_prim p
  ext i
  have h1 := congr_arg (fun f : LinearChar (Heis3 p) =>
    (f ⟨Pi.single i (1 : ZMod p), 0⟩ : ℂ)) huv
  simp only [heisLin, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val,
    Units.val_mk0] at h1
  have hsum : ∀ w : Fin 2 → ZMod p, ∑ j : Fin 2, w j * (Pi.single i (1 : ZMod p) : Fin 2 → ZMod p) j = w i := fun w => by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum u, hsum v] at h1
  exact (ZMod.val_injective p) (hζ.pow_inj (ZMod.val_lt (u i)) (ZMod.val_lt (v i)) h1)

/-- The abelian index-`p` subgroup `M = {x : Heis3 p | x.v 0 = 0}` used to induce nonlinear characters. -/
def heisMaxAb (p : ℕ) : Subgroup (Heis3 p) where
  carrier := {x | x.v 0 = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change a.v 0 + b.v 0 = 0; rw [ha, hb, add_zero]
  inv_mem' {a} ha := by change -a.v 0 = 0; rw [ha, neg_zero]

lemma heisMaxAb_card (p : ℕ) [NeZero p] : Nat.card (heisMaxAb p) = p ^ 2 := by
  let e : heisMaxAb p ≃ ZMod p × ZMod p :=
    { toFun := fun x => (x.1.v 1, x.1.z)
      invFun := fun y => ⟨⟨![0, y.1], y.2⟩, rfl⟩
      left_inv := fun ⟨⟨v, z⟩, hv0⟩ => by
        apply Subtype.ext; ext i
        · fin_cases i
          · exact hv0.symm
          · rfl
        · rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]; ring

/-- Linear character `μ_a(0, y; z) = ζ^(a * z)` of `heisMaxAb p`. -/
def heisMaxAbChar (p : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ) : LinearChar (heisMaxAb p) :=
  let hp : p.Prime := Fact.out
  let hζ := heisZeta_prim p
  let ζu : ℂˣ := Units.mk0 (heisZeta p) (hζ.ne_zero hp.ne_zero)
  { toFun := fun x => ζu ^ (a.val * x.1.z).val
    map_one' := by
      change ζu ^ (a.val * (0 : ZMod p)).val = 1
      simp
    map_mul' := fun x y => by
      have hsymp : sympForm x.1.v y.1.v = 0 := by
        have hx0 : x.1.v 0 = 0 := x.2
        have hy0 : y.1.v 0 = 0 := y.2
        simp only [sympForm, hx0, hy0, zero_mul, mul_zero, sub_self]
      have hz : (x * y).1.z = x.1.z + y.1.z := by
        change x.1.z + y.1.z + (2 : ZMod p)⁻¹ * sympForm x.1.v y.1.v = x.1.z + y.1.z
        rw [hsymp, mul_zero, add_zero]
      rw [hz, mul_add, ZMod.val_add, ← pow_add]
      have hpow : ζu ^ p = 1 := Units.ext (by simpa [ζu] using hζ.pow_eq_one)
      have hmod := Nat.div_add_mod ((a.val * x.1.z).val + (a.val * y.1.z).val) p
      conv_rhs => rw [← hmod, pow_add, pow_mul, hpow, one_pow, one_mul] }

/-- The `p - 1` nonlinear irreducible characters of `Heis3 p`, indexed by `a : (ZMod p)ˣ`. -/
def heisNonlin (p : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ) : Heis3 p → ℂ :=
  indChar (heisMaxAb p) (heisMaxAbChar p a).toFunC

lemma heisNonlin_apply (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : (ZMod p)ˣ) (x : Heis3 p) :
    heisNonlin p a x = if x.v = 0 then (p : ℂ) * heisZeta p ^ (a.val * x.z).val else 0 := by
  have hp : p.Prime := Fact.out
  have hζ := heisZeta_prim p
  unfold heisNonlin indChar
  have hcardM : (Nat.card (heisMaxAb p) : ℂ) = (p : ℂ) ^ 2 := by
    rw [heisMaxAb_card p]; push_cast; rfl
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let e : Heis3 p ≃ (ZMod p × ZMod p) × ZMod p :=
    { toFun := fun g => ((g.v 0, g.v 1), g.z)
      invFun := fun t => ⟨![t.1.1, t.1.2], t.2⟩
      left_inv := fun ⟨v, z⟩ => Heis3.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl }
  have hconj : ∀ g : Heis3 p, g⁻¹ * x * g = ⟨x.v, x.z - sympForm g.v x.v⟩ :=
    fun g => heis3_conj_eq p hp2 g x
  by_cases hv : x.v = 0
  · simp only [hv, ↓reduceIte]
    have hmem : ∀ g : Heis3 p, g⁻¹ * x * g ∈ heisMaxAb p := fun g => by
      rw [hconj g]; change x.v 0 = 0; rw [hv]; rfl
    have hterm : ∀ g : Heis3 p,
        (if h : g⁻¹ * x * g ∈ heisMaxAb p then (heisMaxAbChar p a).toFunC ⟨g⁻¹ * x * g, h⟩ else 0) =
        heisZeta p ^ (a.val * x.z).val := fun g => by
      rw [dite_eq_left_of_eq_true (eq_true (hmem g))]
      simp only [LinearChar.toFunC, heisMaxAbChar, MonoidHom.coe_mk, OneHom.coe_mk,
        Units.val_pow_eq_pow_val, Units.val_mk0, hconj g, hv, sympForm]
      simp
    simp_rw [hterm]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardH : ((@Finset.univ (Heis3 p) (Fintype.ofFinite (Heis3 p))).card : ℂ) = (p : ℂ) ^ 3 := by
      rw [@Finset.card_univ (Heis3 p) (Fintype.ofFinite (Heis3 p)),
        ← @Nat.card_eq_fintype_card (Heis3 p) (Fintype.ofFinite (Heis3 p)), heis3_card p]
      push_cast; rfl
    rw [hcardH, hcardM]
    field_simp [hp_ne]
  · simp only [hv, ↓reduceIte]
    by_cases hv0 : x.v 0 = 0
    · have hv1 : x.v 1 ≠ 0 := by
        intro h1; apply hv; ext i; fin_cases i <;> assumption
      have hmem : ∀ g : Heis3 p, g⁻¹ * x * g ∈ heisMaxAb p := fun g => by
        rw [hconj g]; exact hv0
      have hsum_zero : @Finset.sum (Heis3 p) ℂ _ (@Finset.univ (Heis3 p) (Fintype.ofFinite (Heis3 p)))
          (fun g => if h : g⁻¹ * x * g ∈ heisMaxAb p then (heisMaxAbChar p a).toFunC ⟨g⁻¹ * x * g, h⟩ else 0) = 0 := by
        have hstep : ∀ g : Heis3 p,
            (if h : g⁻¹ * x * g ∈ heisMaxAb p then (heisMaxAbChar p a).toFunC ⟨g⁻¹ * x * g, h⟩ else 0) =
            heisZeta p ^ (a.val * x.z).val * heisZeta p ^ ((-a.val * x.v 1) * g.v 0).val := fun g => by
          rw [dite_eq_left_of_eq_true (eq_true (hmem g))]
          simp only [LinearChar.toFunC, heisMaxAbChar, MonoidHom.coe_mk, OneHom.coe_mk,
            Units.val_pow_eq_pow_val, Units.val_mk0, hconj g, sympForm, hv0, mul_zero, sub_zero]
          have heq : a.val * (x.z - g.v 0 * x.v 1) = a.val * x.z + (-a.val * x.v 1) * g.v 0 := by ring
          rw [heq, ZMod.val_add, ← pow_add]
          have hmod := Nat.div_add_mod ((a.val * x.z).val + ((-a.val * x.v 1) * g.v 0).val) p
          conv_rhs => rw [← hmod, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
        simp_rw [hstep]
        rw [← Finset.mul_sum]
        have hsum_e : @Finset.sum (Heis3 p) ℂ _ (@Finset.univ (Heis3 p) (Fintype.ofFinite (Heis3 p)))
            (fun g => heisZeta p ^ ((-a.val * x.v 1) * g.v 0).val) =
            ∑ t : (ZMod p × ZMod p) × ZMod p, heisZeta p ^ ((-a.val * x.v 1) * t.1.1).val := by
          let _ : Fintype (Heis3 p) := Fintype.ofFinite (Heis3 p)
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
        rw [hsum_e, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hcoef_ne : -a.val * x.v 1 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr a.ne_zero) hv1
        have hinner : ∑ w0 : ZMod p, heisZeta p ^ ((-a.val * x.v 1) * w0).val = 0 := by
          rw [heisZeta_sum_eq p]; simp only [hcoef_ne, ↓reduceIte]
        have hsum3 : ∑ w0 : ZMod p, ∑ _w1 : ZMod p, ∑ _z : ZMod p,
            heisZeta p ^ ((-a.val * x.v 1) * w0).val = 0 := by
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hinner, mul_zero]
        rw [hsum3, mul_zero]
      rw [hsum_zero, mul_zero]
    · have hnot : ∀ g : Heis3 p, g⁻¹ * x * g ∉ heisMaxAb p := fun g hm => by
        rw [hconj g] at hm; exact hv0 hm
      have hsum_zero : @Finset.sum (Heis3 p) ℂ _ (@Finset.univ (Heis3 p) (Fintype.ofFinite (Heis3 p)))
          (fun g => if h : g⁻¹ * x * g ∈ heisMaxAb p then (heisMaxAbChar p a).toFunC ⟨g⁻¹ * x * g, h⟩ else 0) = 0 :=
        Finset.sum_eq_zero (fun g _ => dite_eq_right_iff.mpr fun h => absurd h (hnot g))
      rw [hsum_zero, mul_zero]

lemma heisNonlin_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : (ZMod p)ˣ) :
    heisNonlin p a 1 = (p : ℂ) := by
  rw [heisNonlin_apply p hp2 a 1]
  have hv1 : (1 : Heis3 p).v = 0 := rfl
  have hz1 : (1 : Heis3 p).z = 0 := rfl
  simp [hv1, hz1]

lemma heisNonlin_isActualChar (p : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ) :
    IsActualChar (Heis3 p) (heisNonlin p a) := by
  obtain ⟨n, ρ, hρ⟩ := linearChar_isActualChar (heisMaxAbChar p a)
  rw [heisNonlin, hρ]
  exact indChar_isActualChar (heisMaxAb p) ρ

lemma heisNonlin_charInner (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a b : (ZMod p)ˣ) :
    charInner (heisNonlin p a) (heisNonlin p b) = if a = b then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hζ := heisZeta_prim p
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  unfold charInner
  rw [heis3_card p]
  let e : Heis3 p ≃ (Fin 2 → ZMod p) × ZMod p :=
    { toFun := fun g => (g.v, g.z)
      invFun := fun t => ⟨t.1, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum : @Finset.sum (Heis3 p) ℂ _ (@Finset.univ (Heis3 p) (Fintype.ofFinite (Heis3 p)))
      (fun g => heisNonlin p a g * heisNonlin p b g⁻¹) =
      ∑ t : (Fin 2 → ZMod p) × ZMod p,
        heisNonlin p a ⟨t.1, t.2⟩ * heisNonlin p b ⟨-t.1, -t.2⟩ := by
    let _ : Fintype (Heis3 p) := Fintype.ofFinite (Heis3 p)
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum, Fintype.sum_prod_type]
  have h0 : ∑ v : Fin 2 → ZMod p, ∑ z : ZMod p,
      heisNonlin p a ⟨v, z⟩ * heisNonlin p b ⟨-v, -z⟩ =
      ∑ z : ZMod p, heisNonlin p a ⟨0, z⟩ * heisNonlin p b ⟨0, -z⟩ := by
    rw [Finset.sum_eq_single (0 : Fin 2 → ZMod p)]
    · simp
    · intro v _ hv
      apply Finset.sum_eq_zero; intro z _
      rw [heisNonlin_apply p hp2 a ⟨v, z⟩]; simp [hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0]
  have hterm : ∀ z : ZMod p, heisNonlin p a ⟨0, z⟩ * heisNonlin p b ⟨0, -z⟩ =
      (p : ℂ) ^ 2 * heisZeta p ^ ((a.val - b.val) * z).val := fun z => by
    rw [heisNonlin_apply p hp2 a ⟨0, z⟩, heisNonlin_apply p hp2 b ⟨0, -z⟩]
    simp only [↓reduceIte]
    have hmul : heisZeta p ^ (a.val * z).val * heisZeta p ^ (b.val * (-z)).val =
        heisZeta p ^ ((a.val - b.val) * z).val := by
      rw [← pow_add]
      have h1 : (a.val - b.val) * z = a.val * z + b.val * (-z) := by ring
      rw [h1, ZMod.val_add]
      have hmod := Nat.div_add_mod ((a.val * z).val + (b.val * (-z)).val) p
      conv_lhs => rw [← hmod, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    calc (p : ℂ) * heisZeta p ^ (a.val * z).val * ((p : ℂ) * heisZeta p ^ (b.val * (-z)).val)
        = (p : ℂ) ^ 2 * (heisZeta p ^ (a.val * z).val * heisZeta p ^ (b.val * (-z)).val) := by ring
      _ = (p : ℂ) ^ 2 * heisZeta p ^ ((a.val - b.val) * z).val := by rw [hmul]
  simp_rw [hterm]
  rw [← Finset.mul_sum, heisZeta_sum_eq p]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, ↓reduceIte]
    push_cast
    field_simp [hp_ne]
  · have hne : a.val - b.val ≠ 0 := sub_ne_zero.mpr (fun h => hab (Units.ext h))
    simp [hab, hne]

/-- Every `heisNonlin p a` is an irreducible character of `Heis3 p` of degree `p`. -/
lemma heisNonlin_isIrredChar (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : (ZMod p)ˣ) :
    IsIrredChar (Heis3 p) (heisNonlin p a) := by
  have hact := heisNonlin_isActualChar p a
  have hmem : heisNonlin p a ∈ charRing (Heis3 p) := AddSubgroup.subset_closure hact
  have h1 : charInner (heisNonlin p a) (heisNonlin p a) = 1 := by
    rw [heisNonlin_charInner p hp2 a a]; simp
  -- Expand `heisNonlin p a` in `Irr(Heis3 p)`: `∑ m_ψ^2 = 1` with `m_ψ : ℕ`, so a single `m_ψ = 1`!
  let _ : Fintype {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ} := Fintype.ofFinite _
  have hexp : heisNonlin p a = ∑ ψ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ},
      charInner (heisNonlin p a) ψ.1 • ψ.1 :=
    classFunction_fourier_expansion (fun g h => charRing_conj hmem g h)
  have hnat : ∀ ψ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ},
      ∃ m : ℕ, charInner (heisNonlin p a) ψ.1 = (m : ℂ) := fun ψ =>
    exists_nat_charInner_of_isActualChar hact ψ.2
  choose m hm using hnat
  have hnorm : ∑ ψ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ}, (m ψ : ℂ) ^ 2 = 1 := by
    have hL : charInner (heisNonlin p a) (heisNonlin p a) =
        ∑ ψ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ},
          charInner (heisNonlin p a) ψ.1 * charInner ψ.1 (heisNonlin p a) := by
      conv_lhs => arg 1; rw [hexp]
      let _ : Fintype (Heis3 p) := Fintype.ofFinite _
      have hsum_inner : ∀ (s : Finset {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ})
          (c : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ} → ℂ),
          charInner (∑ ψ ∈ s, c ψ • ψ.1) (heisNonlin p a) =
            ∑ ψ ∈ s, c ψ * charInner ψ.1 (heisNonlin p a) := by
        intro s c
        induction s using Finset.induction_on with
        | empty => simp [charInner]
        | insert ψ s hψ ih =>
          rw [Finset.sum_insert hψ, Finset.sum_insert hψ, ← ih]
          simp only [charInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib, mul_add, mul_assoc, ← Finset.mul_sum]
          ring
      exact hsum_inner Finset.univ (fun ψ => charInner (heisNonlin p a) ψ.1)
    rw [h1] at hL
    symm
    refine hL.trans (Finset.sum_congr rfl fun ψ _ => ?_)
    rw [charInner_symm ψ.1 (heisNonlin p a), hm ψ, sq]
  have hnorm_nat : ∑ ψ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ}, m ψ ^ 2 = 1 := by
    exact_mod_cast hnorm
  have hex : ∃ ψ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ}, m ψ = 1 := by
    by_contra hall; push Not at hall
    have hle : ∀ ψ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ}, m ψ ^ 2 = 0 ∨ 4 ≤ m ψ ^ 2 := fun ψ => by
      have hne1 := hall ψ
      by_cases h0 : m ψ = 0
      · left; simp [h0]
      · right
        have : 2 ≤ m ψ := by omega
        nlinarith
    have hsum0_or_ge4 : (∑ ψ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ}, m ψ ^ 2) = 0 ∨
        4 ≤ ∑ ψ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ}, m ψ ^ 2 := by
      by_cases hall0 : ∀ ψ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ}, m ψ ^ 2 = 0
      · left; exact Finset.sum_eq_zero fun ψ _ => hall0 ψ
      · right
        push Not at hall0
        rcases hall0 with ⟨ψ₀, hne0⟩
        have h4 : 4 ≤ m ψ₀ ^ 2 := (hle ψ₀).resolve_left hne0
        exact h4.trans (Finset.single_le_sum (f := fun ψ => m ψ ^ 2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ψ₀))
    omega
  rcases hex with ⟨ψ₀, hm1⟩
  have hother0 : ∀ ψ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ}, ψ ≠ ψ₀ → m ψ = 0 := by
    intro ψ hne
    by_contra hne0
    have hge1 : 1 ≤ m ψ ^ 2 := by
      have : 1 ≤ m ψ := Nat.pos_of_ne_zero hne0
      nlinarith
    have hge2 : m ψ₀ ^ 2 + m ψ ^ 2 ≤ ∑ x : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ}, m x ^ 2 := by
      have hsub : ({ψ₀, ψ} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => m x ^ 2) hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (Ne.symm hne)] at this
      exact this
    rw [hm1, one_pow, hnorm_nat] at hge2
    omega
  have heq_ψ₀ : heisNonlin p a = ψ₀.1 := by
    rw [hexp, Finset.sum_eq_single ψ₀]
    · rw [hm ψ₀, hm1, Nat.cast_one, one_smul]
    · intro ψ _ hne
      rw [hm ψ, hother0 ψ hne, Nat.cast_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq_ψ₀]
  exact ψ₀.2

/-- Completeness of `Irr(Heis3 p)`: every irreducible character of `Heis3 p` is either
`heisLin p u` (`u : Fin 2 → ZMod p`) or `heisNonlin p a` (`a : (ZMod p)ˣ`). -/
lemma heis3_isIrredChar_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (ψ : Heis3 p → ℂ) :
    IsIrredChar (Heis3 p) ψ ↔
      (∃ u : Fin 2 → ZMod p, ψ = (heisLin p u).toFunC) ∨
      (∃ a : (ZMod p)ˣ, ψ = heisNonlin p a) := by
  have hp : p.Prime := Fact.out
  constructor
  · intro hψ
    by_contra hnot
    let _ : Fintype {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ} := Fintype.ofFinite _
    let reg : Heis3 p → ℂ := indChar (⊥ : Subgroup (Heis3 p)) (trivChar (⊥ : Subgroup (Heis3 p)))
    have hreg_act : IsActualChar (Heis3 p) reg := by
      obtain ⟨n, ρ, hρ⟩ := trivChar_isActualChar (⊥ : Subgroup (Heis3 p))
      rw [show reg = indChar ⊥ ρ.character from by rw [← hρ]]
      exact indChar_isActualChar ⊥ ρ
    have hreg_mem : reg ∈ charRing (Heis3 p) := AddSubgroup.subset_closure hreg_act
    have hreg_eval : ∀ g : Heis3 p, reg g = if g = 1 then (Nat.card (Heis3 p) : ℂ) else 0 := fun g => by
      unfold reg indChar
      have hbot_card : Nat.card (⊥ : Subgroup (Heis3 p)) = 1 := Subgroup.card_bot
      rw [hbot_card, Nat.cast_one, inv_one, one_mul]
      by_cases hg : g = 1
      · subst hg
        have hmem : ∀ x : Heis3 p, x⁻¹ * 1 * x ∈ (⊥ : Subgroup (Heis3 p)) := fun x => by simp
        simp only [↓reduceIte]
        have hstep : ∀ x : Heis3 p,
            (if h : x⁻¹ * 1 * x ∈ (⊥ : Subgroup (Heis3 p)) then trivChar (⊥ : Subgroup (Heis3 p)) ⟨x⁻¹ * 1 * x, h⟩ else 0) = 1 :=
          fun x => by rw [dite_eq_left_of_eq_true (eq_true (hmem x))]; rfl
        simp_rw [hstep]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          @Finset.card_univ (Heis3 p) (Fintype.ofFinite (Heis3 p)),
          ← @Nat.card_eq_fintype_card (Heis3 p) (Fintype.ofFinite (Heis3 p))]
      · have : ∀ x : Heis3 p, x⁻¹ * g * x ∉ (⊥ : Subgroup (Heis3 p)) := fun x hm => by
          rw [Subgroup.mem_bot] at hm
          apply hg
          calc g = x * (x⁻¹ * g * x) * x⁻¹ := by group
            _ = x * 1 * x⁻¹ := by rw [hm]
            _ = 1 := by group
        simp [hg, this]
    have hreg_inner : ∀ χ : Heis3 p → ℂ, charInner reg χ = χ 1 := fun χ => by
      unfold charInner
      simp_rw [hreg_eval]
      rw [Finset.sum_eq_single (1 : Heis3 p)]
      · simp only [↓reduceIte, inv_one]
        have hne : (Nat.card (Heis3 p) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      · intro g _ hg; simp [hg]
      · intro h; exact absurd (@Finset.mem_univ (Heis3 p) (Fintype.ofFinite _) 1) h
    have hexp := congr_fun (classFunction_fourier_expansion (f := reg) (fun g h => charRing_conj hreg_mem g h)) 1
    have hreg1 : reg 1 = (p ^ 3 : ℂ) := by
      rw [hreg_eval 1]; simp only [↓reduceIte]; rw [heis3_card p]; push_cast; rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hreg_inner] at hexp
    rw [hreg1] at hexp
    have hdeg : ∀ χ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ}, ∃ d : ℕ, 0 < d ∧ χ.1 1 = (d : ℂ) :=
      fun χ => exists_pos_nat_isIrredChar_one χ.2
    choose deg hdeg_pos hdeg_eq using hdeg
    have hsum_deg : ∑ χ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ}, deg χ ^ 2 = p ^ 3 := by
      have hC : ((∑ χ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ}, deg χ ^ 2 : ℕ) : ℂ) = ((p ^ 3 : ℕ) : ℂ) := by
        rw [Nat.cast_sum, Nat.cast_pow, hexp]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [hdeg_eq χ, Nat.cast_pow, sq]
      exact_mod_cast hC
    let S_lin : Finset {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ} :=
      Finset.univ.image (fun u : Fin 2 → ZMod p => ⟨(heisLin p u).toFunC, linearChar_isIrredChar (heisLin p u)⟩)
    let S_nl : Finset {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ} :=
      Finset.univ.image (fun a : (ZMod p)ˣ => ⟨heisNonlin p a, heisNonlin_isIrredChar p hp2 a⟩)
    have hdisj : Disjoint S_lin S_nl := by
      rw [Finset.disjoint_left]
      intro χ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨a, _, heq⟩
      have hdeg1 : heisNonlin p a 1 = (heisLin p u).toFunC 1 := congr_fun (congr_arg Subtype.val heq) 1
      rw [heisNonlin_one p hp2 a] at hdeg1
      simp only [LinearChar.toFunC, map_one, Units.val_one] at hdeg1
      exact hp.ne_one (by exact_mod_cast hdeg1)
    have hψ_not_union : (⟨ψ, hψ⟩ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ}) ∉ S_lin ∪ S_nl := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨u, _, hu⟩
        exact hnot (Or.inl ⟨u, (congr_arg Subtype.val hu).symm⟩)
      · rcases Finset.mem_image.mp h2 with ⟨a, _, ha⟩
        exact hnot (Or.inr ⟨a, (congr_arg Subtype.val ha).symm⟩)
    have hsum_Slin : ∑ χ ∈ S_lin, deg χ ^ 2 = p ^ 2 := by
      have h1 : ∀ χ ∈ S_lin, deg χ ^ 2 = 1 := by
        intro χ hχ
        rcases Finset.mem_image.mp hχ with ⟨u, _, rfl⟩
        have hd1 : (deg ⟨(heisLin p u).toFunC, linearChar_isIrredChar (heisLin p u)⟩ : ℂ) = 1 := by
          rw [← hdeg_eq]; simp [LinearChar.toFunC]
        have : deg ⟨(heisLin p u).toFunC, linearChar_isIrredChar (heisLin p u)⟩ = 1 := by exact_mod_cast hd1
        rw [this, one_pow]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_image_of_injective]
      · simp [ZMod.card]
      · intro u v h
        apply heisLin_injective p
        apply MonoidHom.ext; intro x; exact Units.ext (congr_fun (congr_arg Subtype.val h) x)
    have hsum_Snl : ∑ χ ∈ S_nl, deg χ ^ 2 = (p - 1) * p ^ 2 := by
      have h1 : ∀ χ ∈ S_nl, deg χ ^ 2 = p ^ 2 := by
        intro χ hχ
        rcases Finset.mem_image.mp hχ with ⟨a, _, rfl⟩
        have hdp : (deg ⟨heisNonlin p a, heisNonlin_isIrredChar p hp2 a⟩ : ℂ) = (p : ℂ) := by
          rw [← hdeg_eq]; exact heisNonlin_one p hp2 a
        have : deg ⟨heisNonlin p a, heisNonlin_isIrredChar p hp2 a⟩ = p := by exact_mod_cast hdp
        rw [this]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, Finset.card_image_of_injective]
      · rw [Finset.card_univ, ZMod.card_units]
      · intro a b h
        have hval : heisNonlin p a = heisNonlin p b := congr_arg Subtype.val h
        have hinner := heisNonlin_charInner p hp2 a b
        rw [hval, heisNonlin_charInner p hp2 b b] at hinner
        simp only [↓reduceIte] at hinner
        by_contra hne; simp [hne] at hinner
    have hsub_all : insert ⟨ψ, hψ⟩ (S_lin ∪ S_nl) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun χ => deg χ ^ 2) hsub_all (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert hψ_not_union, Finset.sum_union hdisj, hsum_deg, hsum_Slin, hsum_Snl] at hle
    have hf_ψ : 1 ≤ deg ⟨ψ, hψ⟩ ^ 2 := by have := hdeg_pos ⟨ψ, hψ⟩; nlinarith
    have htot : p ^ 2 + (p - 1) * p ^ 2 = p ^ 3 := by
      have hp1 : 1 ≤ p := hp.one_le; zify [hp1]; ring
    omega
  · rintro (⟨u, rfl⟩ | ⟨a, rfl⟩)
    · exact linearChar_isIrredChar (heisLin p u)
    · exact heisNonlin_isIrredChar p hp2 a

end HeisStructure

/-! ## Section 2: Mod-`p` Cyclic Induction Space `I_p(Heis3 p)` -/

section HeisCyclicInd

/-- Helper: every `θ ∈ charRing (Heis3 p)` has integer Fourier coordinates on `heisLin p u` and `heisNonlin p a`. -/
lemma heis3_charRing_coords (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {θ : Heis3 p → ℂ}
    (hθ : θ ∈ charRing (Heis3 p)) :
    (∃ f : (Fin 2 → ZMod p) → ℤ, ∀ u, charInner θ (heisLin p u).toFunC = (f u : ℂ)) ∧
    (∃ g : (ZMod p)ˣ → ℤ, ∀ a, charInner θ (heisNonlin p a) = (g a : ℂ)) := by
  constructor
  · have h : ∀ u : Fin 2 → ZMod p, ∃ k : ℤ, charInner θ (heisLin p u).toFunC = (k : ℂ) := fun u =>
      exists_int_charInner_of_mem_charRing hθ (linearChar_isIrredChar (heisLin p u))
    choose f hf using h
    exact ⟨f, hf⟩
  · have h : ∀ a : (ZMod p)ˣ, ∃ k : ℤ, charInner θ (heisNonlin p a) = (k : ℂ) := fun a =>
      exists_int_charInner_of_mem_charRing hθ (heisNonlin_isIrredChar p hp2 a)
    choose g hg using h
    exact ⟨g, hg⟩

/-- Fourier reconstruction in `R(Heis3 p)`: if two virtual characters `θ₁, θ₂ ∈ charRing (Heis3 p)`
have congruent Fourier coordinates modulo `p` on all `heisLin p u` and `heisNonlin p a`,
then `θ₁ - θ₂ ∈ p • charRing (Heis3 p)`. -/
lemma heis3_sub_mem_p_charRing (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {θ₁ θ₂ : Heis3 p → ℂ} (h1 : θ₁ ∈ charRing (Heis3 p)) (h2 : θ₂ ∈ charRing (Heis3 p))
    (hlin : ∀ u : Fin 2 → ZMod p, ∃ m : ℤ,
      charInner (θ₁ - θ₂) (heisLin p u).toFunC = ((p * m : ℤ) : ℂ))
    (hnl : ∀ a : (ZMod p)ˣ, ∃ m : ℤ,
      charInner (θ₁ - θ₂) (heisNonlin p a) = ((p * m : ℤ) : ℂ)) :
    ∃ β ∈ charRing (Heis3 p), θ₁ - θ₂ = (p : ℂ) • β := by
  have hsub : θ₁ - θ₂ ∈ charRing (Heis3 p) := sub_mem h1 h2
  let _ : Fintype {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ} := Fintype.ofFinite _
  have hexp := classFunction_fourier_expansion (f := θ₁ - θ₂) (fun g h => charRing_conj hsub g h)
  have hdiv : ∀ ψ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ},
      ∃ m : ℤ, charInner (θ₁ - θ₂) ψ.1 = ((p * m : ℤ) : ℂ) := fun ψ => by
    rcases (heis3_isIrredChar_iff p hp2 ψ.1).mp ψ.2 with ⟨u, hu⟩ | ⟨a, ha⟩
    · rw [hu]; exact hlin u
    · rw [ha]; exact hnl a
  choose m hm using hdiv
  let β : Heis3 p → ℂ := ∑ ψ : {χ : Heis3 p → ℂ // IsIrredChar (Heis3 p) χ}, (m ψ : ℂ) • ψ.1
  have hβ_mem : β ∈ charRing (Heis3 p) := by
    refine AddSubgroup.sum_mem _ fun ψ _ => ?_
    have hψ_mem : ψ.1 ∈ charRing (Heis3 p) := by
      rcases ψ.2 with ⟨n, ρ, _, hρ⟩
      exact AddSubgroup.subset_closure ⟨n, ρ, hρ⟩
    have hsmul : (m ψ : ℂ) • ψ.1 = (m ψ) • ψ.1 := by ext x; simp [zsmul_eq_mul]
    rw [hsmul]
    exact zsmul_mem hψ_mem _
  refine ⟨β, hβ_mem, ?_⟩
  rw [hexp]
  ext x
  simp only [β, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [hm ψ]; push_cast; ring

/-- Forward direction of `I_p(Heis3 p)`: every `α ∈ cyclicIndSubgroup (Heis3 p)` has
linear coordinates mod `p` in `affineLineSpan p` and CONSTANT nonlinear coordinates mod `p`. -/
lemma heis3_cyclicInd_coords_mod_p (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {α : Heis3 p → ℂ} (hα : α ∈ cyclicIndSubgroup (Heis3 p)) :
    ∃ (f : (Fin 2 → ZMod p) → ZMod p) (c : ZMod p),
      f ∈ affineLineSpan p ∧
      (∀ u : Fin 2 → ZMod p, ∃ k : ℤ, charInner α (heisLin p u).toFunC = (k : ℂ) ∧ (k : ZMod p) = f u) ∧
      (∀ a : (ZMod p)ˣ, ∃ k : ℤ, charInner α (heisNonlin p a) = (k : ℂ) ∧ (k : ZMod p) = c) := by
  have hp : p.Prime := Fact.out
  have hζ := heisZeta_prim p
  have h1_mem_aff : (fun _ : Fin 2 → ZMod p => (1 : ZMod p)) ∈ affineLineSpan p := by
    have := affine_line_indicators_span_low_degree (p := p) (1 : MvPolynomial (Fin 2) (ZMod p)) (by simp)
    simpa using this
  induction hα using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨C, hC_cyc, μ, rfl⟩
    by_cases hC_bot : C = ⊥
    · -- `C = ⊥`: `⟨Ind_⊥(μ), heisLin u⟩ = 1`, `⟨Ind_⊥(μ), heisNonlin a⟩ = p ≡ 0 (mod p)`.
      refine ⟨fun _ => 1, 0, h1_mem_aff, fun u => ⟨1, ?_, by simp⟩, fun a => ⟨p, ?_, by simp⟩⟩
      · rw [charInner_indChar_left _ _ (fun g h => charRing_conj (linearChar_mem_charRing _) g h)]
        have hsub : Subsingleton C := by
          rw [hC_bot]; exact ⟨fun s t => Subtype.ext (by rw [s.2, t.2])⟩
        have heq : μ.toFunC = resChar C (heisLin p u).toFunC := by
          ext y; have hy : y = 1 := Subsingleton.elim y 1; subst hy; simp [LinearChar.toFunC, resChar]
        rw [heq]
        have hirr : IsIrredChar C (resChar C (heisLin p u).toFunC) :=
          linearChar_isIrredChar ((heisLin p u).comp C.subtype)
        simpa using charInner_isIrredChar hirr hirr
      · rw [charInner_indChar_left _ _ (fun g h =>
          charRing_conj (AddSubgroup.subset_closure (heisNonlin_isActualChar p a)) g h)]
        have hsub : Subsingleton C := by
          rw [hC_bot]; exact ⟨fun s t => Subtype.ext (by rw [s.2, t.2])⟩
        let _ : Fintype C := Fintype.ofFinite C
        have hcardC : Nat.card C = 1 := by rw [hC_bot]; exact Subgroup.card_bot
        unfold charInner
        rw [hcardC, Nat.cast_one, inv_one, one_mul, Finset.sum_eq_single (1 : C)]
        · simp only [LinearChar.toFunC, map_one, Units.val_one, one_mul, inv_one, resChar]
          rw [show (1 : C).1 = (1 : Heis3 p) from rfl, heisNonlin_one p hp2 a]; simp
        · intro y _ hy; exact absurd (Subsingleton.elim y 1) hy
        · intro h; exact absurd (Finset.mem_univ _) h
    · -- `C ≠ ⊥` cyclic: `C = zpowers gC` with `gC ≠ 1`, `orderOf gC = p`.
      obtain ⟨⟨gC, hgC⟩, hgen⟩ := hC_cyc
      have hgC_ne1 : gC ≠ 1 := by
        intro h1; apply hC_bot; rw [eq_bot_iff]; intro y hy
        obtain ⟨k, hk⟩ := hgen ⟨y, hy⟩
        have hy_eq : y = gC ^ k := congr_arg Subtype.val hk.symm
        rw [hy_eq, h1, one_zpow]; rfl
      have hgC_ord : orderOf gC = p := by
        have hdvd := orderOf_dvd_of_pow_eq_one (heis3_pow_p p gC)
        exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h => hgC_ne1 (orderOf_eq_one_iff.mp h))
      have hcardC : Nat.card C = p := by
        have htop : Subgroup.zpowers (⟨gC, hgC⟩ : C) = ⊤ := eq_top_iff.mpr (fun y _ => hgen y)
        have heq : Nat.card C = Nat.card (⊤ : Subgroup C) :=
          Nat.card_congr Subgroup.topEquiv.toEquiv.symm
        rw [heq, ← htop, Nat.card_zpowers, ← Subgroup.orderOf_coe, hgC_ord]
      -- `μ ⟨gC, hgC⟩ = ζ ^ b.val` for some `b : ZMod p`.
      have hμ_pow : (μ ⟨gC, hgC⟩ : ℂ) ^ p = 1 := by
        have h1 : (⟨gC, hgC⟩ : C) ^ p = 1 := Subtype.ext (heis3_pow_p p gC)
        have h2 : (μ ⟨gC, hgC⟩) ^ p = 1 := by rw [← map_pow, h1, map_one]
        have h3 := congr_arg Units.val h2
        simpa using h3
      obtain ⟨b_nat, hb_lt, hb_eq⟩ := hζ.eq_pow_of_pow_eq_one hμ_pow
      let b : ZMod p := (b_nat : ZMod p)
      have hb_val : b.val = b_nat := by dsimp [b]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hb_lt]
      -- Map `eC : ZMod p ≃ C`, `k ↦ ⟨gC, hgC⟩ ^ k.val`.
      let eC : ZMod p ≃ C :=
        Equiv.ofBijective (fun k : ZMod p => (⟨gC, hgC⟩ : C) ^ k.val)
          (bijective_of_injective_of_card_eq (fun k₁ k₂ h => by
            have h1 : gC ^ k₁.val = gC ^ k₂.val := congr_arg Subtype.val h
            have hmod : k₁.val ≡ k₂.val [MOD orderOf gC] := pow_eq_pow_iff_modEq.mp h1
            rw [hgC_ord] at hmod
            exact ZMod.val_injective p (by
              rwa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt k₁), Nat.mod_eq_of_lt (ZMod.val_lt k₂)] at hmod))
            (by rw [Nat.card_zmod, hcardC]))
      have hμ_eC : ∀ k : ZMod p, (μ (eC k) : ℂ) = heisZeta p ^ (b * k).val := fun k => by
        change (μ ((⟨gC, hgC⟩ : C) ^ k.val) : ℂ) = heisZeta p ^ (b * k).val
        rw [map_pow, Units.val_pow_eq_pow_val, ← hb_eq, ← pow_mul, ← hb_val]
        have hval : (b * k).val = (b.val * k.val) % p := ZMod.val_mul b k
        rw [hval]
        have hmod := Nat.div_add_mod (b.val * k.val) p
        conv_lhs => rw [← hmod, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      by_cases hv0 : gC.v = 0
      · -- Central cyclic subgroup `C = Z(Heis3 p)`!
        have hz0 : gC.z ≠ 0 := fun h => hgC_ne1 (Heis3.ext hv0 h)
        by_cases hb0 : b = 0
        · -- `μ = 1`: linear part = `1`, nonlinear part = `0`!
          refine ⟨fun _ => 1, 0, h1_mem_aff, fun u => ⟨1, ?_, by simp⟩, fun a => ⟨0, ?_, by simp⟩⟩
          · rw [charInner_indChar_left _ _ (fun g h => charRing_conj (linearChar_mem_charRing _) g h)]
            unfold charInner
            rw [hcardC]
            have hsum : @Finset.sum C ℂ _ (@Finset.univ C (Fintype.ofFinite C))
                (fun y => μ.toFunC y * resChar C (heisLin p u).toFunC y⁻¹) =
                ∑ k : ZMod p, (μ (eC k) : ℂ) * (heisLin p u (eC k).1⁻¹ : ℂ) := by
              let _ : Fintype C := Fintype.ofFinite C
              exact (Fintype.sum_equiv eC _ _ (fun _ => rfl)).symm
            rw [hsum]
            have hterm : ∀ k : ZMod p, (μ (eC k) : ℂ) * (heisLin p u (eC k).1⁻¹ : ℂ) = 1 := fun k => by
              rw [hμ_eC k, hb0, zero_mul, ZMod.val_zero, pow_zero, one_mul]
              have hv_ek : ((eC k).1⁻¹).v = 0 := by
                have hpow : (eC k).1 = gC ^ k.val := rfl
                rw [hpow, heis3_pow_eq, hv0]; ext i; change -((k.val : ZMod p) • (0 : Fin 2 → ZMod p)) i = 0; simp
              simp [heisLin, hv_ek]
            simp_rw [hterm]
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), Int.cast_one]
          · rw [charInner_indChar_left _ _ (fun g h =>
              charRing_conj (AddSubgroup.subset_closure (heisNonlin_isActualChar p a)) g h)]
            unfold charInner
            rw [hcardC]
            have hsum : @Finset.sum C ℂ _ (@Finset.univ C (Fintype.ofFinite C))
                (fun y => μ.toFunC y * resChar C (heisNonlin p a) y⁻¹) =
                ∑ k : ZMod p, (μ (eC k) : ℂ) * heisNonlin p a (eC k).1⁻¹ := by
              let _ : Fintype C := Fintype.ofFinite C
              exact (Fintype.sum_equiv eC _ _ (fun _ => rfl)).symm
            rw [hsum]
            have hterm : ∀ k : ZMod p, (μ (eC k) : ℂ) * heisNonlin p a (eC k).1⁻¹ =
                (p : ℂ) * heisZeta p ^ ((-a.val * gC.z) * k).val := fun k => by
              rw [hμ_eC k, hb0, zero_mul, ZMod.val_zero, pow_zero, one_mul]
              have hpow : (eC k).1 = gC ^ k.val := rfl
              have hinv : (eC k).1⁻¹ = ⟨0, -(k * gC.z)⟩ := by
                rw [hpow, heis3_pow_eq, hv0]
                ext i
                · change -((k.val : ZMod p) • (0 : Fin 2 → ZMod p)) i = 0; simp
                · change -((k.val : ZMod p) * gC.z) = -(k * gC.z); rw [ZMod.natCast_zmod_val]
              rw [hinv, heisNonlin_apply p hp2 a]
              simp only [↓reduceIte]
              rw [show a.val * -(k * gC.z) = -a.val * gC.z * k by ring]
            simp_rw [hterm]
            rw [← Finset.mul_sum, heisZeta_sum_eq p]
            have hne0 : -a.val * gC.z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr a.ne_zero) hz0
            simp only [hne0, ↓reduceIte, mul_zero, Int.cast_zero]
        · -- Central `C` with `μ ≠ 1` (`b ≠ 0`): linear part = `0`, nonlinear part `∈ {0, p} ≡ 0 (mod p)`!
          refine ⟨0, 0, Submodule.zero_mem _, fun u => ⟨0, ?_, by simp⟩, fun a => ?_⟩
          · rw [charInner_indChar_left _ _ (fun g h => charRing_conj (linearChar_mem_charRing _) g h)]
            unfold charInner
            rw [hcardC]
            have hsum : @Finset.sum C ℂ _ (@Finset.univ C (Fintype.ofFinite C))
                (fun y => μ.toFunC y * resChar C (heisLin p u).toFunC y⁻¹) =
                ∑ k : ZMod p, (μ (eC k) : ℂ) * (heisLin p u (eC k).1⁻¹ : ℂ) := by
              let _ : Fintype C := Fintype.ofFinite C
              exact (Fintype.sum_equiv eC _ _ (fun _ => rfl)).symm
            rw [hsum]
            have hterm : ∀ k : ZMod p, (μ (eC k) : ℂ) * (heisLin p u (eC k).1⁻¹ : ℂ) =
                heisZeta p ^ (b * k).val := fun k => by
              rw [hμ_eC k]
              have hv_ek : ((eC k).1⁻¹).v = 0 := by
                have hpow : (eC k).1 = gC ^ k.val := rfl
                rw [hpow, heis3_pow_eq, hv0]; ext i; change -((k.val : ZMod p) • (0 : Fin 2 → ZMod p)) i = 0; simp
              simp [heisLin, hv_ek]
            simp_rw [hterm]
            rw [heisZeta_sum_eq p]; simp [hb0]
          · rw [charInner_indChar_left _ _ (fun g h =>
              charRing_conj (AddSubgroup.subset_closure (heisNonlin_isActualChar p a)) g h)]
            have hcalc : charInner μ.toFunC (resChar C (heisNonlin p a)) =
                if b - a.val * gC.z = 0 then (p : ℂ) else 0 := by
              unfold charInner
              rw [hcardC]
              have hsum : @Finset.sum C ℂ _ (@Finset.univ C (Fintype.ofFinite C))
                  (fun y => μ.toFunC y * resChar C (heisNonlin p a) y⁻¹) =
                  ∑ k : ZMod p, (μ (eC k) : ℂ) * heisNonlin p a (eC k).1⁻¹ := by
                let _ : Fintype C := Fintype.ofFinite C
                exact (Fintype.sum_equiv eC _ _ (fun _ => rfl)).symm
              rw [hsum]
              have hterm : ∀ k : ZMod p, (μ (eC k) : ℂ) * heisNonlin p a (eC k).1⁻¹ =
                  (p : ℂ) * heisZeta p ^ ((b - a.val * gC.z) * k).val := fun k => by
                rw [hμ_eC k]
                have hpow : (eC k).1 = gC ^ k.val := rfl
                have hinv : (eC k).1⁻¹ = ⟨0, -(k * gC.z)⟩ := by
                  rw [hpow, heis3_pow_eq, hv0]
                  ext i
                  · change -((k.val : ZMod p) • (0 : Fin 2 → ZMod p)) i = 0; simp
                  · change -((k.val : ZMod p) * gC.z) = -(k * gC.z); rw [ZMod.natCast_zmod_val]
                rw [hinv, heisNonlin_apply p hp2 a]
                simp only [↓reduceIte]
                have hmul : heisZeta p ^ (b * k).val * heisZeta p ^ (a.val * -(k * gC.z)).val =
                    heisZeta p ^ ((b - a.val * gC.z) * k).val := by
                  rw [← pow_add]
                  have h1 : (b - a.val * gC.z) * k = b * k + a.val * -(k * gC.z) := by ring
                  rw [h1, ZMod.val_add]
                  have hmod := Nat.div_add_mod ((b * k).val + (a.val * -(k * gC.z)).val) p
                  conv_lhs => rw [← hmod, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
                calc heisZeta p ^ (b * k).val * ((p : ℂ) * heisZeta p ^ (a.val * -(k * gC.z)).val)
                    = (p : ℂ) * (heisZeta p ^ (b * k).val * heisZeta p ^ (a.val * -(k * gC.z)).val) := by ring
                  _ = (p : ℂ) * heisZeta p ^ ((b - a.val * gC.z) * k).val := by rw [hmul]
              simp_rw [hterm]
              rw [← Finset.mul_sum, heisZeta_sum_eq p]
              split_ifs
              · rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), one_mul]
              · simp
            rw [hcalc]
            split_ifs
            · exact ⟨p, by simp, by simp⟩
            · exact ⟨0, by simp, by simp⟩
      · -- Noncentral cyclic subgroup `C = ⟨gC⟩` (`gC.v ≠ 0`)!
        -- Linear part = affine line indicator `1 - (gC.v 0 * u 0 + gC.v 1 * u 1 - b)^(p-1) ∈ affineLineSpan p`,
        -- Nonlinear part = CONSTANT `1`!
        have hv_or : gC.v 0 ≠ 0 ∨ gC.v 1 ≠ 0 := by
          by_contra h; push Not at h
          apply hv0; ext i; fin_cases i
          · exact h.1
          · exact h.2
        let fL : (Fin 2 → ZMod p) → ZMod p :=
          fun u => 1 - (gC.v 0 * u 0 + gC.v 1 * u 1 - b) ^ (p - 1)
        have hfL_mem : fL ∈ affineLineSpan p :=
          Submodule.subset_span ⟨gC.v 0, gC.v 1, b, hv_or, rfl⟩
        refine ⟨fL, 1, hfL_mem, fun u => ?_, fun a => ⟨1, ?_, by simp⟩⟩
        · rw [charInner_indChar_left _ _ (fun g h => charRing_conj (linearChar_mem_charRing _) g h)]
          let _ : Fintype C := Fintype.ofFinite C
          have hcalc : charInner μ.toFunC (resChar C (heisLin p u).toFunC) =
              if gC.v 0 * u 0 + gC.v 1 * u 1 - b = 0 then 1 else 0 := by
            unfold charInner
            rw [hcardC]
            have hsum := Fintype.sum_equiv eC (fun k : ZMod p => (μ (eC k) : ℂ) * (heisLin p u (eC k).1⁻¹ : ℂ))
              (fun y : C => μ.toFunC y * resChar C (heisLin p u).toFunC y⁻¹) (fun _ => rfl)
            rw [← hsum]
            have hterm : ∀ k : ZMod p, (μ (eC k) : ℂ) * (heisLin p u (eC k).1⁻¹ : ℂ) =
                heisZeta p ^ ((-(gC.v 0 * u 0 + gC.v 1 * u 1 - b)) * k).val := fun k => by
              rw [hμ_eC k]
              have hpow : (eC k).1 = gC ^ k.val := rfl
              have hlin_val : (heisLin p u (eC k).1⁻¹ : ℂ) =
                  heisZeta p ^ (-(gC.v 0 * u 0 + gC.v 1 * u 1) * k).val := by
                simp only [heisLin, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val,
                  Units.val_mk0]
                congr 2
                rw [hpow, heis3_pow_eq]
                change ∑ i : Fin 2, u i * -((k.val : ZMod p) * gC.v i) = _
                rw [Fin.sum_univ_two, ZMod.natCast_zmod_val]; ring
              rw [hlin_val, ← pow_add]
              have h1 : -(gC.v 0 * u 0 + gC.v 1 * u 1 - b) * k =
                  b * k + -(gC.v 0 * u 0 + gC.v 1 * u 1) * k := by ring
              rw [h1, ZMod.val_add]
              have hmod := Nat.div_add_mod ((b * k).val + (-(gC.v 0 * u 0 + gC.v 1 * u 1) * k).val) p
              conv_lhs => rw [← hmod, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
            simp_rw [hterm]
            rw [heisZeta_sum_eq p]
            by_cases h0 : gC.v 0 * u 0 + gC.v 1 * u 1 - b = 0
            · have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
              simp only [h0, neg_zero, ↓reduceIte, inv_mul_cancel₀ hpC]
            · simp only [h0, neg_ne_zero.mpr h0, ↓reduceIte, mul_zero]
          rw [hcalc]
          by_cases h0 : gC.v 0 * u 0 + gC.v 1 * u 1 - b = 0
          · refine ⟨1, by simp [h0], ?_⟩
            dsimp [fL]; rw [h0, zero_pow (by have := hp.two_le; omega : p - 1 ≠ 0)]; simp
          · refine ⟨0, by simp [h0], ?_⟩
            dsimp [fL]; rw [ZMod.pow_card_sub_one_eq_one h0]; simp
        · -- Nonlinear part of noncentral cyclic `C`: only `k = 0` contributes, giving `p⁻¹ * (1 * p) = 1`!
          rw [charInner_indChar_left _ _ (fun g h =>
            charRing_conj (AddSubgroup.subset_closure (heisNonlin_isActualChar p a)) g h)]
          let _ : Fintype C := Fintype.ofFinite C
          unfold charInner
          rw [hcardC]
          have hsum := Fintype.sum_equiv eC
            (fun k : ZMod p => (μ (eC k) : ℂ) * heisNonlin p a (eC k).1⁻¹)
            (fun y : C => μ.toFunC y * resChar C (heisNonlin p a) y⁻¹) (fun _ => rfl)
          rw [← hsum, Finset.sum_eq_single (0 : ZMod p)]
          · have heC0 : eC 0 = 1 := by apply Subtype.ext; change gC ^ (0 : ZMod p).val = 1; simp
            rw [heC0, map_one, Units.val_one, one_mul, show (1 : C).1 = (1 : Heis3 p) from rfl,
              inv_one, heisNonlin_one p hp2 a]
            simp only [inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr hp.ne_zero), Int.cast_one]
          · intro k _ hk
            have hv_ne : ((eC k).1⁻¹).v ≠ 0 := by
              have hpow : (eC k).1 = gC ^ k.val := rfl
              intro hzero; apply hv0
              ext i
              have hi := congr_fun hzero i
              rw [hpow, heis3_pow_eq] at hi
              change -((k.val : ZMod p) * gC.v i) = 0 at hi
              rw [ZMod.natCast_zmod_val, neg_eq_zero] at hi
              exact (mul_eq_zero.mp hi).resolve_left hk
            rw [heisNonlin_apply p hp2 a]; simp [hv_ne]
          · intro h; exact absurd (Finset.mem_univ _) h
  | zero =>
    exact ⟨0, 0, Submodule.zero_mem _, fun _ => ⟨0, by simp [charInner], by simp⟩,
      fun _ => ⟨0, by simp [charInner], by simp⟩⟩
  | add a b _ _ iha ihb =>
    rcases iha with ⟨fa, ca, hfa, haL, haN⟩
    rcases ihb with ⟨fb, cb, hfb, hbL, hbN⟩
    refine ⟨fa + fb, ca + cb, Submodule.add_mem _ hfa hfb, fun u => ?_, fun r => ?_⟩
    · rcases haL u with ⟨ka, hka, hfa_eq⟩; rcases hbL u with ⟨kb, hkb, hfb_eq⟩
      refine ⟨ka + kb, ?_, by simp [hfa_eq, hfb_eq]⟩
      let _ : Fintype (Heis3 p) := Fintype.ofFinite _
      have hadd : charInner (a + b) (heisLin p u).toFunC =
          charInner a (heisLin p u).toFunC + charInner b (heisLin p u).toFunC := by
        simp [charInner, add_mul, Finset.sum_add_distrib, mul_add]
      rw [hadd, hka, hkb]; push_cast; rfl
    · rcases haN r with ⟨ka, hka, hca_eq⟩; rcases hbN r with ⟨kb, hkb, hcb_eq⟩
      refine ⟨ka + kb, ?_, by simp [hca_eq, hcb_eq]⟩
      let _ : Fintype (Heis3 p) := Fintype.ofFinite _
      have hadd : charInner (a + b) (heisNonlin p r) =
          charInner a (heisNonlin p r) + charInner b (heisNonlin p r) := by
        simp [charInner, add_mul, Finset.sum_add_distrib, mul_add]
      rw [hadd, hka, hkb]; push_cast; rfl
  | neg a _ iha =>
    rcases iha with ⟨fa, ca, hfa, haL, haN⟩
    refine ⟨-fa, -ca, Submodule.neg_mem _ hfa, fun u => ?_, fun r => ?_⟩
    · rcases haL u with ⟨ka, hka, hfa_eq⟩
      refine ⟨-ka, ?_, by simp [hfa_eq]⟩
      let _ : Fintype (Heis3 p) := Fintype.ofFinite _
      have hneg : charInner (-a) (heisLin p u).toFunC = -charInner a (heisLin p u).toFunC := by
        simp [charInner]
      rw [hneg, hka]; push_cast; rfl
    · rcases haN r with ⟨ka, hka, hca_eq⟩
      refine ⟨-ka, ?_, by simp [hca_eq]⟩
      let _ : Fintype (Heis3 p) := Fintype.ofFinite _
      have hneg : charInner (-a) (heisNonlin p r) = -charInner a (heisNonlin p r) := by
        simp [charInner]
      rw [hneg, hka]; push_cast; rfl

/-- Reverse direction of `I_p(Heis3 p)`: every pair `(f, c)` with `f ∈ affineLineSpan p` and
`c : ZMod p` is realized modulo `p` by some `α ∈ cyclicIndSubgroup (Heis3 p)`! -/
lemma heis3_exists_cyclicInd_of_affineLineSpan (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {f : (Fin 2 → ZMod p) → ZMod p} (hf : f ∈ affineLineSpan p) (c : ZMod p) :
    ∃ α ∈ cyclicIndSubgroup (Heis3 p),
      (∀ u : Fin 2 → ZMod p, ∃ k : ℤ, charInner α (heisLin p u).toFunC = (k : ℂ) ∧ (k : ZMod p) = f u) ∧
      (∀ a : (ZMod p)ˣ, ∃ k : ℤ, charInner α (heisNonlin p a) = (k : ℂ) ∧ (k : ZMod p) = c) := by
  have hp : p.Prime := Fact.out
  have hζ := heisZeta_prim p
  -- Helper A: for any `(w, b)` with `w ≠ 0`, build `α_{w, b} ∈ cyclicIndSubgroup (Heis3 p)` realizing
  -- `(fun u => 1 - (w 0 * u 0 + w 1 * u 1 - b)^(p-1), 1)`.
  have hgen_line : ∀ (w : Fin 2 → ZMod p) (hw : w ≠ 0) (b : ZMod p),
      ∃ α ∈ cyclicIndSubgroup (Heis3 p),
        (∀ u : Fin 2 → ZMod p, ∃ k : ℤ, charInner α (heisLin p u).toFunC = (k : ℂ) ∧
          (k : ZMod p) = 1 - (w 0 * u 0 + w 1 * u 1 - b) ^ (p - 1)) ∧
        (∀ a : (ZMod p)ˣ, ∃ k : ℤ, charInner α (heisNonlin p a) = (k : ℂ) ∧ (k : ZMod p) = 1) := by
    intro w hw b
    let g0 : Heis3 p := ⟨w, 0⟩
    have hg0_ne1 : g0 ≠ 1 := fun h => hw (congr_arg Heis3.v h)
    have hg0_ord : orderOf g0 = p := by
      have hdvd := orderOf_dvd_of_pow_eq_one (heis3_pow_p p g0)
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h => hg0_ne1 (orderOf_eq_one_iff.mp h))
    let C : Subgroup (Heis3 p) := Subgroup.zpowers g0
    have hcardC : Nat.card C = p := by rw [Nat.card_zpowers, hg0_ord]
    let eC : ZMod p ≃ C :=
      Equiv.ofBijective (fun k : ZMod p => (⟨g0, Subgroup.mem_zpowers g0⟩ : C) ^ k.val)
        (bijective_of_injective_of_card_eq (fun k₁ k₂ h => by
          have h1 : g0 ^ k₁.val = g0 ^ k₂.val := congr_arg Subtype.val h
          have hmod : k₁.val ≡ k₂.val [MOD orderOf g0] := pow_eq_pow_iff_modEq.mp h1
          rw [hg0_ord] at hmod
          exact ZMod.val_injective p (by
            rwa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt k₁), Nat.mod_eq_of_lt (ZMod.val_lt k₂)] at hmod))
          (by rw [Nat.card_zmod, hcardC]))
    let ζu : ℂˣ := Units.mk0 (heisZeta p) (hζ.ne_zero hp.ne_zero)
    have hζu_pow : ζu ^ p = 1 := Units.ext (by simpa [ζu] using hζ.pow_eq_one)
    let μ : LinearChar C :=
      { toFun := fun y => ζu ^ (b * eC.symm y).val
        map_one' := by
          have h0 : eC.symm 1 = 0 := eC.symm_apply_eq.mpr (by
            apply Subtype.ext; change (1 : Heis3 p) = g0 ^ (0 : ZMod p).val; simp)
          simp [h0]
        map_mul' := fun y₁ y₂ => by
          have hadd_eC : ∀ k₁ k₂ : ZMod p, eC (k₁ + k₂) = eC k₁ * eC k₂ := fun k₁ k₂ => by
            apply Subtype.ext
            change g0 ^ (k₁ + k₂).val = g0 ^ k₁.val * g0 ^ k₂.val
            rw [ZMod.val_add, ← pow_add]
            have hmod := Nat.div_add_mod (k₁.val + k₂.val) p
            conv_rhs => rw [← hmod, pow_add, pow_mul, heis3_pow_p p g0, one_pow, one_mul]
          have hsymm_mul : eC.symm (y₁ * y₂) = eC.symm y₁ + eC.symm y₂ :=
            eC.symm_apply_eq.mpr (by rw [hadd_eC, eC.apply_symm_apply, eC.apply_symm_apply])
          rw [hsymm_mul, mul_add, ZMod.val_add, ← pow_add]
          have hmod := Nat.div_add_mod ((b * eC.symm y₁).val + (b * eC.symm y₂).val) p
          conv_rhs => rw [← hmod, pow_add, pow_mul, hζu_pow, one_pow, one_mul] }
    refine ⟨indChar C μ.toFunC, AddSubgroup.subset_closure ⟨C, inferInstance, μ, rfl⟩, fun u => ?_, fun a => ⟨1, ?_, by simp⟩⟩
    · rw [charInner_indChar_left _ _ (fun g h => charRing_conj (linearChar_mem_charRing _) g h)]
      let _ : Fintype C := Fintype.ofFinite C
      have hcalc : charInner μ.toFunC (resChar C (heisLin p u).toFunC) =
          if w 0 * u 0 + w 1 * u 1 - b = 0 then 1 else 0 := by
        unfold charInner; rw [hcardC]
        have hsum := Fintype.sum_equiv eC (fun k : ZMod p => (μ (eC k) : ℂ) * (heisLin p u (eC k).1⁻¹ : ℂ))
          (fun y : C => μ.toFunC y * resChar C (heisLin p u).toFunC y⁻¹) (fun _ => rfl)
        rw [← hsum]
        have hterm : ∀ k : ZMod p, (μ (eC k) : ℂ) * (heisLin p u (eC k).1⁻¹ : ℂ) =
            heisZeta p ^ ((-(w 0 * u 0 + w 1 * u 1 - b)) * k).val := fun k => by
          have hμk : (μ (eC k) : ℂ) = heisZeta p ^ (b * k).val := by
            simp [μ, ζu]
          have hlin_val : (heisLin p u (eC k).1⁻¹ : ℂ) =
              heisZeta p ^ (-(w 0 * u 0 + w 1 * u 1) * k).val := by
            simp only [heisLin, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val, Units.val_mk0]
            congr 2
            change ∑ i : Fin 2, u i * ((g0 ^ k.val)⁻¹).v i = _
            rw [heis3_pow_eq]
            change ∑ i : Fin 2, u i * -((k.val : ZMod p) * w i) = _
            rw [Fin.sum_univ_two, ZMod.natCast_zmod_val]; ring
          rw [hμk, hlin_val, ← pow_add]
          have h1 : -(w 0 * u 0 + w 1 * u 1 - b) * k = b * k + -(w 0 * u 0 + w 1 * u 1) * k := by ring
          rw [h1, ZMod.val_add]
          have hmod := Nat.div_add_mod ((b * k).val + (-(w 0 * u 0 + w 1 * u 1) * k).val) p
          conv_lhs => rw [← hmod, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
        simp_rw [hterm]
        rw [heisZeta_sum_eq p]
        by_cases h0 : w 0 * u 0 + w 1 * u 1 - b = 0
        · have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          simp only [h0, neg_zero, ↓reduceIte, inv_mul_cancel₀ hpC]
        · simp only [h0, neg_ne_zero.mpr h0, ↓reduceIte, mul_zero]
      rw [hcalc]
      by_cases h0 : w 0 * u 0 + w 1 * u 1 - b = 0
      · refine ⟨1, by simp [h0], ?_⟩
        rw [h0, zero_pow (by have := hp.two_le; omega : p - 1 ≠ 0)]; simp
      · refine ⟨0, by simp [h0], ?_⟩
        rw [ZMod.pow_card_sub_one_eq_one h0]; simp
    · rw [charInner_indChar_left _ _ (fun g h =>
        charRing_conj (AddSubgroup.subset_closure (heisNonlin_isActualChar p a)) g h)]
      let _ : Fintype C := Fintype.ofFinite C
      unfold charInner; rw [hcardC]
      have hsum := Fintype.sum_equiv eC (fun k : ZMod p => (μ (eC k) : ℂ) * heisNonlin p a (eC k).1⁻¹)
        (fun y : C => μ.toFunC y * resChar C (heisNonlin p a) y⁻¹) (fun _ => rfl)
      rw [← hsum, Finset.sum_eq_single (0 : ZMod p)]
      · have heC0 : eC 0 = 1 := by apply Subtype.ext; change g0 ^ (0 : ZMod p).val = 1; simp
        rw [heC0, map_one, Units.val_one, one_mul, show (1 : C).1 = (1 : Heis3 p) from rfl,
          inv_one, heisNonlin_one p hp2 a]
        simp only [inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr hp.ne_zero), Int.cast_one]
      · intro k _ hk
        have hv_ne : ((eC k).1⁻¹).v ≠ 0 := by
          intro hzero; apply hw; ext i
          have hi := congr_fun hzero i
          change -((g0 ^ k.val).v i) = 0 at hi
          rw [heis3_pow_eq] at hi
          change -((k.val : ZMod p) * w i) = 0 at hi
          rw [ZMod.natCast_zmod_val, neg_eq_zero] at hi
          exact (mul_eq_zero.mp hi).resolve_left hk
        rw [heisNonlin_apply p hp2 a]; simp [hv_ne]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Helper B: `(0, 1)` lies in `I_p(Heis3 p)`: sum of `p + 1` lines through `0` minus `indChar ⊥ 1`!
  have hpure_S : ∃ αS ∈ cyclicIndSubgroup (Heis3 p),
      (∀ u : Fin 2 → ZMod p, ∃ k : ℤ, charInner αS (heisLin p u).toFunC = (k : ℂ) ∧ (k : ZMod p) = 0) ∧
      (∀ a : (ZMod p)ˣ, ∃ k : ℤ, charInner αS (heisNonlin p a) = (k : ℂ) ∧ (k : ZMod p) = 1) := by
    have hlines : ∀ t : ZMod p, ∃ α ∈ cyclicIndSubgroup (Heis3 p),
        (∀ u, ∃ k : ℤ, charInner α (heisLin p u).toFunC = (k : ℂ) ∧
          (k : ZMod p) = 1 - (u 0 + t * u 1) ^ (p - 1)) ∧
        (∀ a, ∃ k : ℤ, charInner α (heisNonlin p a) = (k : ℂ) ∧ (k : ZMod p) = 1) := fun t => by
      have hw : (![1, t] : Fin 2 → ZMod p) ≠ 0 := fun h => one_ne_zero (congr_fun h 0)
      simpa using hgen_line ![1, t] hw 0
    choose αt hαt_mem hαt_L hαt_N using hlines
    obtain ⟨αinf, hαinf_mem, hαinf_L, hαinf_N⟩ :=
      hgen_line ![0, 1] (fun h => one_ne_zero (congr_fun h 1)) 0
    let reg : Heis3 p → ℂ := indChar (⊥ : Subgroup (Heis3 p)) (1 : LinearChar (⊥ : Subgroup (Heis3 p))).toFunC
    have hreg_mem : reg ∈ cyclicIndSubgroup (Heis3 p) :=
      AddSubgroup.subset_closure ⟨⊥, inferInstance, 1, rfl⟩
    let αS : Heis3 p → ℂ := (∑ t : ZMod p, αt t) + αinf - reg
    have hαS_mem : αS ∈ cyclicIndSubgroup (Heis3 p) :=
      sub_mem (add_mem (AddSubgroup.sum_mem _ fun t _ => hαt_mem t) hαinf_mem) hreg_mem
    -- Check `charInner reg` on `heisLin` (= 1) and `heisNonlin` (= p).
    have hreg_L : ∀ u : Fin 2 → ZMod p, charInner reg (heisLin p u).toFunC = 1 := fun u => by
      rw [charInner_indChar_left _ _ (fun g h => charRing_conj (linearChar_mem_charRing _) g h)]
      unfold charInner; rw [Subgroup.card_bot, Nat.cast_one, inv_one, one_mul, Finset.sum_eq_single 1]
      · simp [LinearChar.toFunC, resChar]
      · intro y _ hy; exact absurd (Subtype.ext (Subgroup.mem_bot.mp y.2)) hy
      · intro h; exact absurd (@Finset.mem_univ _ (Fintype.ofFinite _) 1) h
    have hreg_N : ∀ a : (ZMod p)ˣ, charInner reg (heisNonlin p a) = (p : ℂ) := fun a => by
      rw [charInner_indChar_left _ _ (fun g h =>
        charRing_conj (AddSubgroup.subset_closure (heisNonlin_isActualChar p a)) g h)]
      unfold charInner; rw [Subgroup.card_bot, Nat.cast_one, inv_one, one_mul, Finset.sum_eq_single 1]
      · simp only [LinearChar.toFunC, map_one, Units.val_one, one_mul, inv_one, resChar]
        rw [show (1 : (⊥ : Subgroup (Heis3 p))).1 = (1 : Heis3 p) from rfl, heisNonlin_one p hp2 a]
      · intro y _ hy; exact absurd (Subtype.ext (Subgroup.mem_bot.mp y.2)) hy
      · intro h; exact absurd (@Finset.mem_univ _ (Fintype.ofFinite _) 1) h
    refine ⟨αS, hαS_mem, fun u => ?_, fun a => ?_⟩
    · choose kt hktC hktZ using fun t => hαt_L t u
      rcases hαinf_L u with ⟨kinf, hkinfC, hkinfZ⟩
      refine ⟨(∑ t : ZMod p, kt t) + kinf - 1, ?_, ?_⟩
      · let _ : Fintype (Heis3 p) := Fintype.ofFinite _
        have hlin_inner : charInner αS (heisLin p u).toFunC =
            (∑ t : ZMod p, charInner (αt t) (heisLin p u).toFunC) +
            charInner αinf (heisLin p u).toFunC - charInner reg (heisLin p u).toFunC := by
          simp only [αS, charInner, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, sub_mul, add_mul,
            Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, mul_sub, mul_add,
            Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hlin_inner, hreg_L u, hkinfC]
        simp_rw [hktC]; push_cast; rfl
      · push_cast
        simp_rw [hktZ]
        rw [hkinfZ]
        -- Show `(∑ t : ZMod p, (1 - (u 0 + t * u 1)^(p-1))) + (1 - (u 1)^(p-1)) - 1 = 0` in `ZMod p`!
        have hzero_pow : (0 : ZMod p) ^ (p - 1) = 0 := zero_pow (by have := hp.two_le; omega)
        by_cases hu1 : u 1 = 0
        · by_cases hu0 : u 0 = 0
          · simp [hu0, hu1, hzero_pow, ZMod.card]
          · have h1 : ∀ t : ZMod p, (1 : ZMod p) - (u 0 + t * u 1) ^ (p - 1) = 0 := fun t => by
              rw [hu1, mul_zero, add_zero, ZMod.pow_card_sub_one_eq_one hu0, sub_self]
            simp [hu1, hzero_pow, ZMod.pow_card_sub_one_eq_one hu0]
        · have hinf0 : (1 : ZMod p) - ((![0, 1] : Fin 2 → ZMod p) 0 * u 0 + (![0, 1] : Fin 2 → ZMod p) 1 * u 1 - 0) ^ (p - 1) = 0 := by
            simp [ZMod.pow_card_sub_one_eq_one hu1]
          rw [hinf0, add_zero]
          let t0 : ZMod p := -u 0 * (u 1)⁻¹
          rw [Finset.sum_eq_single t0]
          · have hhit : u 0 + t0 * u 1 = 0 := by
              dsimp [t0]; rw [mul_assoc, inv_mul_cancel₀ hu1, mul_one, add_neg_cancel]
            rw [hhit, hzero_pow]; ring
          · intro t _ hne
            have hnz : u 0 + t * u 1 ≠ 0 := by
              intro h0; apply hne
              have : t * u 1 = -u 0 := eq_neg_of_add_eq_zero_right h0
              dsimp [t0]; rw [← this, mul_assoc, mul_inv_cancel₀ hu1, mul_one]
            rw [ZMod.pow_card_sub_one_eq_one hnz, sub_self]
          · intro h; exact absurd (Finset.mem_univ _) h
    · choose kt hktC hktZ using fun t => hαt_N t a
      rcases hαinf_N a with ⟨kinf, hkinfC, hkinfZ⟩
      refine ⟨(∑ t : ZMod p, kt t) + kinf - p, ?_, ?_⟩
      · let _ : Fintype (Heis3 p) := Fintype.ofFinite _
        have hlin_inner : charInner αS (heisNonlin p a) =
            (∑ t : ZMod p, charInner (αt t) (heisNonlin p a)) +
            charInner αinf (heisNonlin p a) - charInner reg (heisNonlin p a) := by
          simp only [αS, charInner, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, sub_mul, add_mul,
            Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, mul_sub, mul_add,
            Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hlin_inner, hreg_N a, hkinfC]
        simp_rw [hktC]; push_cast; rfl
      · push_cast; simp_rw [hktZ]; rw [hkinfZ]
        simp [ZMod.card]
  -- Now prove `(f, 0)` is realizable for any `f ∈ affineLineSpan p` by `Submodule.span_induction`,
  -- then add `c.val • αS`!
  obtain ⟨αS, hαS_mem, hαS_L, hαS_N⟩ := hpure_S
  have hpure_aff : ∀ g ∈ affineLineSpan p, ∃ α ∈ cyclicIndSubgroup (Heis3 p),
      (∀ u, ∃ k : ℤ, charInner α (heisLin p u).toFunC = (k : ℂ) ∧ (k : ZMod p) = g u) ∧
      (∀ a, ∃ k : ℤ, charInner α (heisNonlin p a) = (k : ℂ) ∧ (k : ZMod p) = 0) := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨a0, c0, b0, hor, rfl⟩
      have hw : (![a0, c0] : Fin 2 → ZMod p) ≠ 0 := by
        intro h; rcases hor with ha | hc
        · exact ha (congr_fun h 0)
        · exact hc (congr_fun h 1)
      obtain ⟨αL, hαL_mem, hαL_L, hαL_N⟩ := hgen_line ![a0, c0] hw b0
      refine ⟨αL - αS, sub_mem hαL_mem hαS_mem, fun u => ?_, fun a => ?_⟩
      · rcases hαL_L u with ⟨k1, hk1C, hk1Z⟩; rcases hαS_L u with ⟨k2, hk2C, hk2Z⟩
        refine ⟨k1 - k2, ?_, by simp [hk1Z, hk2Z]⟩
        let _ : Fintype (Heis3 p) := Fintype.ofFinite _
        have hsub : charInner (αL - αS) (heisLin p u).toFunC =
            charInner αL (heisLin p u).toFunC - charInner αS (heisLin p u).toFunC := by
          simp [charInner, sub_mul, Finset.sum_sub_distrib, mul_sub]
        rw [hsub, hk1C, hk2C]; push_cast; rfl
      · rcases hαL_N a with ⟨k1, hk1C, hk1Z⟩; rcases hαS_N a with ⟨k2, hk2C, hk2Z⟩
        refine ⟨k1 - k2, ?_, by simp [hk1Z, hk2Z]⟩
        let _ : Fintype (Heis3 p) := Fintype.ofFinite _
        have hsub : charInner (αL - αS) (heisNonlin p a) =
            charInner αL (heisNonlin p a) - charInner αS (heisNonlin p a) := by
          simp [charInner, sub_mul, Finset.sum_sub_distrib, mul_sub]
        rw [hsub, hk1C, hk2C]; push_cast; rfl
    · exact ⟨0, zero_mem _, fun _ => ⟨0, by simp [charInner], by simp⟩,
        fun _ => ⟨0, by simp [charInner], by simp⟩⟩
    · intro x y _ _ ihx ihy
      rcases ihx with ⟨αx, hαx, hxL, hxN⟩; rcases ihy with ⟨αy, hαy, hyL, hyN⟩
      refine ⟨αx + αy, add_mem hαx hαy, fun u => ?_, fun a => ?_⟩
      · rcases hxL u with ⟨k1, hk1C, hk1Z⟩; rcases hyL u with ⟨k2, hk2C, hk2Z⟩
        refine ⟨k1 + k2, ?_, by simp [hk1Z, hk2Z]⟩
        let _ : Fintype (Heis3 p) := Fintype.ofFinite _
        have hadd : charInner (αx + αy) (heisLin p u).toFunC =
            charInner αx (heisLin p u).toFunC + charInner αy (heisLin p u).toFunC := by
          simp [charInner, add_mul, Finset.sum_add_distrib, mul_add]
        rw [hadd, hk1C, hk2C]; push_cast; rfl
      · rcases hxN a with ⟨k1, hk1C, hk1Z⟩; rcases hyN a with ⟨k2, hk2C, hk2Z⟩
        refine ⟨k1 + k2, ?_, by simp [hk1Z, hk2Z]⟩
        let _ : Fintype (Heis3 p) := Fintype.ofFinite _
        have hadd : charInner (αx + αy) (heisNonlin p a) =
            charInner αx (heisNonlin p a) + charInner αy (heisNonlin p a) := by
          simp [charInner, add_mul, Finset.sum_add_distrib, mul_add]
        rw [hadd, hk1C, hk2C]; push_cast; rfl
    · intro r x _ ihx
      rcases ihx with ⟨αx, hαx, hxL, hxN⟩
      refine ⟨(r.val : ℤ) • αx, zsmul_mem hαx _, fun u => ?_, fun a => ?_⟩
      · rcases hxL u with ⟨k1, hk1C, hk1Z⟩
        refine ⟨(r.val : ℤ) * k1, ?_, by simp [hk1Z]⟩
        let _ : Fintype (Heis3 p) := Fintype.ofFinite _
        have hsm : charInner ((r.val : ℤ) • αx) (heisLin p u).toFunC =
            (r.val : ℂ) * charInner αx (heisLin p u).toFunC := by
          simp only [charInner, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast, mul_assoc,
            ← Finset.mul_sum]; ring
        rw [hsm, hk1C]; push_cast; rfl
      · rcases hxN a with ⟨k1, hk1C, hk1Z⟩
        refine ⟨(r.val : ℤ) * k1, ?_, by simp [hk1Z]⟩
        let _ : Fintype (Heis3 p) := Fintype.ofFinite _
        have hsm : charInner ((r.val : ℤ) • αx) (heisNonlin p a) =
            (r.val : ℂ) * charInner αx (heisNonlin p a) := by
          simp only [charInner, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast, mul_assoc,
            ← Finset.mul_sum]; ring
        rw [hsm, hk1C]; push_cast; rfl
  obtain ⟨αf, hαf_mem, hαf_L, hαf_N⟩ := hpure_aff f hf
  refine ⟨αf + (c.val : ℤ) • αS, add_mem hαf_mem (zsmul_mem hαS_mem _), fun u => ?_, fun a => ?_⟩
  · rcases hαf_L u with ⟨k1, hk1C, hk1Z⟩; rcases hαS_L u with ⟨k2, hk2C, hk2Z⟩
    refine ⟨k1 + (c.val : ℤ) * k2, ?_, by simp [hk1Z, hk2Z]⟩
    let _ : Fintype (Heis3 p) := Fintype.ofFinite _
    have hsm : ∀ x : Heis3 p, ((c.val : ℤ) • αS) x = (c.val : ℂ) * αS x := fun x => by
      simp [zsmul_eq_mul]
    have hadd : charInner (αf + (c.val : ℤ) • αS) (heisLin p u).toFunC =
        charInner αf (heisLin p u).toFunC + (c.val : ℂ) * charInner αS (heisLin p u).toFunC := by
      simp only [charInner, Pi.add_apply, hsm, add_mul, Finset.sum_add_distrib, mul_add,
        mul_assoc, ← Finset.mul_sum]; ring
    rw [hadd, hk1C, hk2C]; push_cast; rfl
  · rcases hαf_N a with ⟨k1, hk1C, hk1Z⟩; rcases hαS_N a with ⟨k2, hk2C, hk2Z⟩
    refine ⟨k1 + (c.val : ℤ) * k2, ?_, by simp [hk1Z, hk2Z]⟩
    let _ : Fintype (Heis3 p) := Fintype.ofFinite _
    have hsm : ∀ x : Heis3 p, ((c.val : ℤ) • αS) x = (c.val : ℂ) * αS x := fun x => by
      simp [zsmul_eq_mul]
    have hadd : charInner (αf + (c.val : ℤ) • αS) (heisNonlin p a) =
        charInner αf (heisNonlin p a) + (c.val : ℂ) * charInner αS (heisNonlin p a) := by
      simp only [charInner, Pi.add_apply, hsm, add_mul, Finset.sum_add_distrib, mul_add,
        mul_assoc, ← Finset.mul_sum]; ring
    rw [hadd, hk1C, hk2C]; push_cast; rfl

end HeisCyclicInd

/-! ## Section 3: Odd Heisenberg Local Criterion (Lemma 2.7(2)) and Full Lemma 2.7 -/

section OddHeisenbergCriterion

/-- Helper: any function `f : (Fin 2 → ZMod p) → ZMod p` constant on punctured lines lies in
`𝔽_p · δ_0 + affineLineSpan p`. -/
private lemma punctured_line_const_mem_delta_add_affineLineSpan (p : ℕ) [Fact p.Prime]
    (f : (Fin 2 → ZMod p) → ZMod p)
    (hconst : ∀ (u : Fin 2 → ZMod p), u ≠ 0 → ∀ k : (ZMod p)ˣ,
      f (fun i => k.val * u i) = f u) :
    ∃ c0 : ZMod p, (fun u => f u - if u = 0 then c0 else 0) ∈ affineLineSpan p := by
  have hp : p.Prime := Fact.out
  have hzero_pow : (0 : ZMod p) ^ (p - 1) = 0 := zero_pow (by have := hp.two_le; omega)
  -- Sum over the `p + 1` lines through `0` weighted by the value of `f` on each punctured line!
  let L_t (t : ZMod p) : (Fin 2 → ZMod p) → ZMod p :=
    fun u => 1 - (u 0 + t * u 1) ^ (p - 1)
  let L_inf : (Fin 2 → ZMod p) → ZMod p :=
    fun u => 1 - (u 1) ^ (p - 1)
  have hLt_mem : ∀ t : ZMod p, L_t t ∈ affineLineSpan p := fun t =>
    Submodule.subset_span ⟨1, t, 0, Or.inl one_ne_zero, by ext u; simp [L_t]⟩
  have hLinf_mem : L_inf ∈ affineLineSpan p :=
    Submodule.subset_span ⟨0, 1, 0, Or.inr one_ne_zero, by ext u; simp [L_inf]⟩
  -- Point on line `L_t`: `(-t, 1)`; point on line `L_inf`: `(1, 0)`.
  let h : (Fin 2 → ZMod p) → ZMod p :=
    (∑ t : ZMod p, f ![-t, 1] • L_t t) + f ![1, 0] • L_inf
  have hh_mem : h ∈ affineLineSpan p :=
    Submodule.add_mem _ (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hLt_mem t))
      (Submodule.smul_mem _ _ hLinf_mem)
  refine ⟨f 0 - h 0, ?_⟩
  have heq : (fun u => f u - if u = 0 then f 0 - h 0 else 0) = h := by
    ext u
    by_cases hu : u = 0
    · subst hu; simp
    · simp only [hu, ↓reduceIte, sub_zero]
      -- Show `h u = f u` for `u ≠ 0`!
      symm
      simp only [h, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hu1 : u 1 = 0
      · have hu0 : u 0 ≠ 0 := fun h0 => hu (by ext i; fin_cases i <;> assumption)
        have hsum0 : ∑ t : ZMod p, f ![-t, 1] * L_t t u = 0 := by
          apply Finset.sum_eq_zero; intro t _
          dsimp [L_t]; rw [hu1, mul_zero, add_zero, ZMod.pow_card_sub_one_eq_one hu0, sub_self, mul_zero]
        have hinf1 : L_inf u = 1 := by dsimp [L_inf]; rw [hu1, hzero_pow, sub_zero]
        rw [hsum0, zero_add, hinf1, mul_one]
        have hu_eq : u = fun i => (Units.mk0 (u 0) hu0).val * (![1, 0] : Fin 2 → ZMod p) i := by
          ext i; fin_cases i <;> simp [hu1]
        conv_rhs => rw [hu_eq]
        exact (hconst ![1, 0] (fun h0 => one_ne_zero (congr_fun h0 0)) (Units.mk0 (u 0) hu0)).symm
      · have hinf0 : L_inf u = 0 := by dsimp [L_inf]; rw [ZMod.pow_card_sub_one_eq_one hu1, sub_self]
        rw [hinf0, mul_zero, add_zero]
        let t0 : ZMod p := -u 0 * (u 1)⁻¹
        rw [Finset.sum_eq_single t0]
        · have hhit : u 0 + t0 * u 1 = 0 := by
            dsimp [t0]; rw [mul_assoc, inv_mul_cancel₀ hu1, mul_one, add_neg_cancel]
          have hL1 : L_t t0 u = 1 := by dsimp [L_t]; rw [hhit, hzero_pow, sub_zero]
          rw [hL1, mul_one]
          have hu_eq : u = fun i => (Units.mk0 (u 1) hu1).val * (![-t0, 1] : Fin 2 → ZMod p) i := by
            ext i; fin_cases i
            · change u 0 = u 1 * -(-u 0 * (u 1)⁻¹)
              rw [neg_mul, neg_neg, mul_comm (u 1), mul_assoc, inv_mul_cancel₀ hu1, mul_one]
            · simp
          conv_rhs => rw [hu_eq]
          exact (hconst ![-t0, 1] (fun h0 => one_ne_zero (congr_fun h0 1)) (Units.mk0 (u 1) hu1)).symm
        · intro t _ hne
          have hnz : u 0 + t * u 1 ≠ 0 := by
            intro h0; apply hne
            have : t * u 1 = -u 0 := eq_neg_of_add_eq_zero_right h0
            dsimp [t0]; rw [← this, mul_assoc, mul_inv_cancel₀ hu1, mul_one]
          dsimp [L_t]; rw [ZMod.pow_card_sub_one_eq_one hnz, sub_self, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
  rwa [heq]

/-- Helper: every `f ∈ affineLineSpan p` is represented by a polynomial `F : MvPolynomial (Fin 2) (ZMod p)`
of total degree `≤ p - 1`. -/
private lemma exists_poly_of_mem_affineLineSpan (p : ℕ) [Fact p.Prime]
    {f : (Fin 2 → ZMod p) → ZMod p} (hf : f ∈ affineLineSpan p) :
    ∃ F : MvPolynomial (Fin 2) (ZMod p), F.totalDegree ≤ p - 1 ∧
      ∀ v : Fin 2 → ZMod p, MvPolynomial.eval v F = f v := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, c, b, _, rfl⟩
    let L : MvPolynomial (Fin 2) (ZMod p) :=
      MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 - MvPolynomial.C b
    let F : MvPolynomial (Fin 2) (ZMod p) := 1 - L ^ (p - 1)
    have hL_deg : L.totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
    have hF_deg : F.totalDegree ≤ p - 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_pow L (p - 1)).trans (by nlinarith)
    refine ⟨F, hF_deg, fun v => by simp [F, L]⟩
  · exact ⟨0, by simp, fun _ => by simp⟩
  · intro x y _ _ ⟨Fx, hFx, hx⟩ ⟨Fy, hFy, hy⟩
    exact ⟨Fx + Fy, (MvPolynomial.totalDegree_add Fx Fy).trans (max_le hFx hFy),
      fun v => by simp [hx v, hy v]⟩
  · intro r x _ ⟨Fx, hFx, hx⟩
    exact ⟨MvPolynomial.C r * Fx, (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hFx),
      fun v => by simp [hx v]⟩

/-- **Lemma 2.7(2)** (Odd Heisenberg local criterion):
For an odd prime `p`, `P ∈ Syl_p(G)` with `P ≃* Heis3 p`, and `HasLocalConditionF G p`:
- (Sufficiency, without assuming controlled fusion): punctured-line stability on `P/P'` and
  `det(W_p) = 𝔽_p^×` imply `HasLocalPropertyR G p`.
- (Equivalence under controlled fusion): if `N_G(P)` controls `G`-fusion in `P`, then
  `HasLocalPropertyR G p` holds iff both conditions hold. -/
theorem lem_2_7_part2_proved (G : Type*) [Group G] [Finite G] (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (P : Sylow p G) (hIso : Nonempty (P ≃* Heis3 p)) (hF : HasLocalConditionF G p) :
    (ActionPuncturedLineStable p (actionOnAbelianization (normalizerConjAction (P : Subgroup G))) ∧
      ActionDetSurjective p (normalizerConjAction (P : Subgroup G)) →
      HasLocalPropertyR G p) ∧
    ((∀ (x y : P) (g : G), g * x.1 * g⁻¹ = y.1 →
        ∃ n : Subgroup.normalizer (P : Set G), n.1 * x.1 * n.1⁻¹ = y.1) →
      (HasLocalPropertyR G p ↔
        ActionPuncturedLineStable p (actionOnAbelianization (normalizerConjAction (P : Subgroup G))) ∧
        ActionDetSurjective p (normalizerConjAction (P : Subgroup G)))) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e⟩ := hIso
  let N := Subgroup.normalizer ((P : Subgroup G) : Set G)
  let φ : N →* MulAut P := normalizerConjAction (P : Subgroup G)
  -- Conjugated action `ψ : N →* MulAut (Heis3 p)`.
  let ψ : N →* MulAut (Heis3 p) :=
    { toFun := fun n => e.symm.trans ((φ n).trans e)
      map_one' := MulEquiv.ext fun x => by simp [φ]
      map_mul' := fun n₁ n₂ => MulEquiv.ext fun x => by simp [φ] }
  -- Induced linear action of `n : N` on `Fin 2 → ZMod p` via `heisProj` and on `ZMod p` via `center`.
  have hψ_v : ∀ (n : N) (x y : Heis3 p), x.v = y.v → (ψ n x).v = (ψ n y).v := fun n x y hxy => by
    have hker : x * y⁻¹ ∈ commutator (Heis3 p) := by
      rw [heis3_commutator_eq_center p hp2, heis3_mem_center_iff p hp2]
      change x.v + -y.v = 0; rw [hxy, add_neg_cancel]
    have hmem : ψ n (x * y⁻¹) ∈ commutator (Heis3 p) := by
      have hchar := Subgroup.characteristic_iff_le_comap.mp
        (inferInstance : (commutator (Heis3 p)).Characteristic) (ψ n)
      exact hchar hker
    rw [heis3_commutator_eq_center p hp2, heis3_mem_center_iff p hp2, map_mul, map_inv] at hmem
    have hadd : (ψ n x).v + -(ψ n y).v = 0 := hmem
    ext i
    have hi := congr_fun hadd i
    change (ψ n x).v i + -((ψ n y).v i) = 0 at hi
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
  -- Dual action of `N` on `u : Fin 2 → ZMod p`: `actDual n u` satisfies `heisLin p u (ψ n x) = heisLin p (actDual n u) x`.
  have hex_dual : ∀ (n : N) (u : Fin 2 → ZMod p),
      ∃ u' : Fin 2 → ZMod p, ∀ x : Heis3 p, heisLin p u (ψ n x) = heisLin p u' x := by
    intro n u
    -- `x ↦ (ψ n x).v` is an additive endomorphism of `Fin 2 → ZMod p`, so `u · (ψ n x).v = u' · x.v`!
    let A0 : Fin 2 → ZMod p := (ψ n ⟨![1, 0], 0⟩).v
    let A1 : Fin 2 → ZMod p := (ψ n ⟨![0, 1], 0⟩).v
    let u' : Fin 2 → ZMod p := ![u 0 * A0 0 + u 1 * A0 1, u 0 * A1 0 + u 1 * A1 1]
    refine ⟨u', fun x => ?_⟩
    have hxv : x.v = (x.v 0) • (![1, 0] : Fin 2 → ZMod p) + (x.v 1) • (![0, 1] : Fin 2 → ZMod p) := by
      ext i; fin_cases i <;> simp
    have hlin_v : (ψ n x).v = (x.v 0) • A0 + (x.v 1) • A1 := by
      let y : Heis3 p := (⟨![1, 0], 0⟩ : Heis3 p) ^ (x.v 0).val * (⟨![0, 1], 0⟩ : Heis3 p) ^ (x.v 1).val
      have hyv : x.v = y.v := by
        dsimp [y]; rw [heis3_pow_eq, heis3_pow_eq]
        change x.v = ((x.v 0).val : ZMod p) • ![1, 0] + ((x.v 1).val : ZMod p) • ![0, 1]
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hxv
      rw [hψ_v n x y hyv]
      dsimp [y]; rw [map_mul, map_pow, map_pow, heis3_pow_eq, heis3_pow_eq]
      change ((x.v 0).val : ZMod p) • A0 + ((x.v 1).val : ZMod p) • A1 = _
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simp only [heisLin, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 2
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hlin_v]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  choose actDual hactDual using hex_dual
  have hactDual_one : ∀ u, actDual 1 u = u := fun u => by
    apply heisLin_injective p; apply MonoidHom.ext; intro x
    have := hactDual 1 u x; simpa [ψ] using this.symm
  have hactDual_mul : ∀ n₁ n₂ u, actDual (n₁ * n₂) u = actDual n₂ (actDual n₁ u) := fun n₁ n₂ u => by
    apply heisLin_injective p; ext x
    have h1 : (heisLin p (actDual (n₁ * n₂) u) x : ℂ) = (heisLin p u (ψ (n₁ * n₂) x) : ℂ) :=
      congr_arg Units.val (hactDual (n₁ * n₂) u x).symm
    have h2 : (heisLin p u (ψ n₁ (ψ n₂ x)) : ℂ) = (heisLin p (actDual n₁ u) (ψ n₂ x) : ℂ) :=
      congr_arg Units.val (hactDual n₁ u (ψ n₂ x))
    have h3 : (heisLin p (actDual n₁ u) (ψ n₂ x) : ℂ) = (heisLin p (actDual n₂ (actDual n₁ u)) x : ℂ) :=
      congr_arg Units.val (hactDual n₂ (actDual n₁ u) x)
    have hmul : ψ (n₁ * n₂) x = ψ n₁ (ψ n₂ x) := by simp [map_mul]
    rw [h1, hmul, h2, h3]
  have hactDual_smul : ∀ n (k : ZMod p) u, actDual n (fun i => k * u i) = fun i => k * actDual n u i := by
    intro n k u
    apply heisLin_injective p
    apply MonoidHom.ext; intro x
    have hpow_lin : ∀ (w : Fin 2 → ZMod p) (y : Heis3 p),
        heisLin p (fun i => k * w i) y = (heisLin p w y) ^ k.val := fun w y => by
      simp only [heisLin, MonoidHom.coe_mk, OneHom.coe_mk, ← pow_mul]
      have h1 : (∑ i : Fin 2, k * w i * y.v i) = k * ∑ i : Fin 2, w i * y.v i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, ZMod.val_mul]
      have hζ := heisZeta_prim p
      let ζu : ℂˣ := Units.mk0 (heisZeta p) (hζ.ne_zero hp.ne_zero)
      have hpow : ζu ^ p = 1 := Units.ext (by simpa [ζu] using hζ.pow_eq_one)
      have hmod := Nat.div_add_mod (k.val * (∑ i : Fin 2, w i * y.v i).val) p
      rw [mul_comm (∑ i : Fin 2, w i * y.v i).val k.val]
      conv_rhs => rw [← hmod, pow_add, pow_mul, hpow, one_pow, one_mul]
    have h1 := hactDual n (fun i => k * u i) x
    have h2 := hactDual n u x
    rw [hpow_lin] at h1 ⊢
    rw [← h1, h2]
  have hactDual_zero : ∀ n, actDual n 0 = 0 := fun n => by
    have h0 : (fun i : Fin 2 => (0 : ZMod p) * (0 : Fin 2 → ZMod p) i) = 0 := by ext i; simp
    have h1 := hactDual_smul n 0 0
    rw [h0] at h1
    ext i; simpa using congr_fun h1 i
  have hactDual_ne_zero : ∀ n u, u ≠ 0 → actDual n u ≠ 0 := fun n u hu h0 => by
    apply hu
    have h1 := hactDual_mul n n⁻¹ u
    rw [mul_inv_cancel, hactDual_one, h0, hactDual_zero] at h1
    exact h1
  -- Action of `n : N` on `center (Heis3 p)` is multiplication by a unit `detN n : (ZMod p)ˣ`.
  have hex_det : ∀ n : N, ∃ d : (ZMod p)ˣ, ∀ z : ZMod p, ψ n ⟨0, z⟩ = ⟨0, d.val * z⟩ := by
    intro n
    have hc : ψ n ⟨0, 1⟩ ∈ Subgroup.center (Heis3 p) := by
      have hchar := Subgroup.characteristic_iff_le_comap.mp
        (inferInstance : (Subgroup.center (Heis3 p)).Characteristic) (ψ n)
      exact hchar ((heis3_mem_center_iff p hp2 ⟨0, 1⟩).mpr rfl)
    have hv : (ψ n ⟨0, 1⟩).v = 0 := (heis3_mem_center_iff p hp2 _).mp hc
    set d0 : ZMod p := (ψ n ⟨0, 1⟩).z
    have hd0 : d0 ≠ 0 := by
      intro h0
      have h1 : ψ n ⟨0, 1⟩ = 1 := Heis3.ext hv h0
      have h2 : (⟨0, 1⟩ : Heis3 p) = 1 := (ψ n).injective (h1.trans (map_one _).symm)
      exact one_ne_zero (congr_arg Heis3.z h2)
    refine ⟨Units.mk0 d0 hd0, fun z => ?_⟩
    have hz_eq : (⟨0, z⟩ : Heis3 p) = (⟨0, 1⟩ : Heis3 p) ^ z.val := by
      rw [heis3_pow_eq]
      exact Heis3.ext (by simp) (by simp)
    rw [hz_eq, map_pow, heis3_pow_eq]
    ext i
    · change ((z.val : ZMod p) • (ψ n ⟨0, 1⟩).v) i = 0; rw [hv]; simp
    · change (z.val : ZMod p) * d0 = d0 * z; rw [ZMod.natCast_zmod_val, mul_comm]
  choose detN hdetN using hex_det
  have hdetN_nonlin : ∀ (n : N) (a : (ZMod p)ˣ) (x : Heis3 p),
      heisNonlin p a (ψ n x) = heisNonlin p (detN n * a) x := fun n a x => by
    rw [heisNonlin_apply p hp2 a, heisNonlin_apply p hp2 (detN n * a)]
    by_cases hv : x.v = 0
    · have hx : x = ⟨0, x.z⟩ := Heis3.ext hv rfl
      have hψv : (ψ n x).v = 0 := by rw [hx, hdetN n x.z]
      simp only [hψv, hv, ↓reduceIte]
      conv_lhs => rw [hx, hdetN n x.z]
      congr 2; simp [mul_assoc, mul_comm a.val]
    · have hψv : (ψ n x).v ≠ 0 := fun h0 => by
        apply hv
        have hx : ψ n x ∈ Subgroup.center (Heis3 p) := (heis3_mem_center_iff p hp2 _).mpr h0
        have hchar := Subgroup.characteristic_iff_le_comap.mp
          (inferInstance : (Subgroup.center (Heis3 p)).Characteristic) (ψ n⁻¹)
        have h1 : ψ n⁻¹ (ψ n x) ∈ Subgroup.center (Heis3 p) := hchar hx
        have h2 : ψ n⁻¹ (ψ n x) = x := by rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
        rw [h2] at h1
        exact (heis3_mem_center_iff p hp2 x).mp h1
      simp only [hψv, hv, ↓reduceIte]
  -- Translate `ActionPuncturedLineStable` and `ActionDetSurjective` into `actDual` and `detN`!
  have hLine_iff : ActionPuncturedLineStable p (actionOnAbelianization φ) ↔
      ∀ (u : Fin 2 → ZMod p), u ≠ 0 → ∀ k : (ZMod p)ˣ,
        ∃ n : N, actDual n u = fun i => k.val * u i := by
    let eAbP : Abelianization P ≃* Abelianization (Heis3 p) :=
      { toFun := Abelianization.map e.toMonoidHom
        invFun := Abelianization.map e.symm.toMonoidHom
        left_inv := fun q => by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          change Abelianization.of (e.symm (e x)) = Abelianization.of x; simp
        right_inv := fun q => by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          change Abelianization.of (e (e.symm x)) = Abelianization.of x; simp
        map_mul' := map_mul _ }
    let eAb : Abelianization P ≃* Multiplicative (Fin 2 → ZMod p) :=
      eAbP.trans (heisAbEquiv p hp2)
    have heAb_of : ∀ x : P, eAb (Abelianization.of x) = heisProj p (e x) := fun _ => rfl
    have heAb_act : ∀ (n : N) (x : P),
        eAb (actionOnAbelianization φ n (Abelianization.of x)) = heisProj p (ψ n (e x)) := fun n x => by
      change heisProj p (e (φ n x)) = heisProj p (e (φ n (e.symm (e x))))
      rw [e.symm_apply_apply]
    constructor
    · intro hStab u hu k
      -- Build `μ : LinearChar (Abelianization P)` corresponding to `heisLin p u`.
      let μ : LinearChar (Abelianization P) :=
        { toFun := fun q => heisLin p u ⟨Multiplicative.toAdd (eAb q), 0⟩
          map_one' := by simp [heisLin]
          map_mul' := fun q₁ q₂ => by
            have h1 : (⟨Multiplicative.toAdd (eAb (q₁ * q₂)), 0⟩ : Heis3 p).v =
                (⟨Multiplicative.toAdd (eAb q₁), 0⟩ : Heis3 p).v +
                (⟨Multiplicative.toAdd (eAb q₂), 0⟩ : Heis3 p).v := by
              simp [map_mul]
            change heisLin p u ⟨Multiplicative.toAdd (eAb (q₁ * q₂)), 0⟩ =
              heisLin p u ⟨Multiplicative.toAdd (eAb q₁), 0⟩ *
              heisLin p u ⟨Multiplicative.toAdd (eAb q₂), 0⟩
            rw [← map_mul]
            simp only [heisLin, MonoidHom.coe_mk, OneHom.coe_mk]
            congr 2; exact congr_arg (fun v => ∑ i : Fin 2, u i * v i) h1 }
      have hμ_ne : μ ≠ 1 := by
        intro h1; apply hu
        apply heisLin_injective p
        apply MonoidHom.ext; intro y
        obtain ⟨x, rfl⟩ := e.surjective y
        have hq := congr_arg (fun f : LinearChar (Abelianization P) => f (Abelianization.of x)) h1
        change heisLin p u ⟨(e x).v, 0⟩ = 1 at hq
        change heisLin p u (e x) = heisLin p 0 (e x)
        simpa [heisLin] using hq
      obtain ⟨n, hn⟩ := hStab μ hμ_ne k
      refine ⟨n, ?_⟩
      apply heisLin_injective p
      apply MonoidHom.ext; intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      have hval := congr_fun hn (Abelianization.of x)
      have hL : μ (actionOnAbelianization φ n (Abelianization.of x)) = heisLin p (actDual n u) (e x) := by
        simp only [μ, MonoidHom.coe_mk, OneHom.coe_mk, heAb_act n x]
        change heisLin p u ⟨(ψ n (e x)).v, 0⟩ = heisLin p (actDual n u) (e x)
        rw [← hactDual n u (e x)]
        simp [heisLin]
      have hR : (μ (Abelianization.of x)) ^ k.val.val = heisLin p (fun i => k.val * u i) (e x) := by
        have h1 : μ (Abelianization.of x) = heisLin p u (e x) := rfl
        rw [h1]
        have h2 := hactDual_smul 1 k.val u
        rw [hactDual_one, hactDual_one] at h2
        -- Direct power check:
        simp only [heisLin, MonoidHom.coe_mk, OneHom.coe_mk, ← pow_mul]
        have hsum : (∑ i : Fin 2, k.val * u i * (e x).v i) = k.val * ∑ i : Fin 2, u i * (e x).v i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum, ZMod.val_mul]
        have hζ := heisZeta_prim p
        let ζu : ℂˣ := Units.mk0 (heisZeta p) (hζ.ne_zero hp.ne_zero)
        have hpow : ζu ^ p = 1 := Units.ext (by simpa [ζu] using hζ.pow_eq_one)
        have hmod := Nat.div_add_mod (k.val.val * (∑ i : Fin 2, u i * (e x).v i).val) p
        rw [mul_comm (∑ i : Fin 2, u i * (e x).v i).val k.val.val]
        conv_lhs => rw [← hmod, pow_add, pow_mul, hpow, one_pow, one_mul]
      rw [← hL, hval, hR]
    · intro hDual μ hμ k
      -- Extract `u : Fin 2 → ZMod p` such that `μ (of x) = heisLin p u (e x)`!
      have hζ := heisZeta_prim p
      have hμ_pow : ∀ q : Abelianization P, (μ q : ℂ) ^ p = 1 := fun q => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        have hxp : x ^ p = 1 := e.injective (by rw [map_pow, map_one]; exact heis3_pow_p p (e x))
        have hqp : (Abelianization.of x) ^ p = 1 := by rw [← map_pow, hxp, map_one]
        have h1 : (μ (Abelianization.of x)) ^ p = 1 := by rw [← map_pow, hqp, map_one]
        change (μ (Abelianization.of x) : ℂ) ^ p = 1
        simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val h1
      let q0 : Abelianization P := eAb.symm (Multiplicative.ofAdd ![1, 0])
      let q1 : Abelianization P := eAb.symm (Multiplicative.ofAdd ![0, 1])
      obtain ⟨a0, ha0_lt, ha0_eq⟩ := hζ.eq_pow_of_pow_eq_one (hμ_pow q0)
      obtain ⟨a1, ha1_lt, ha1_eq⟩ := hζ.eq_pow_of_pow_eq_one (hμ_pow q1)
      let u : Fin 2 → ZMod p := ![(a0 : ZMod p), (a1 : ZMod p)]
      have hμ_eq : ∀ x : P, μ (Abelianization.of x) = heisLin p u (e x) := fun x => by
        have hq : Abelianization.of x = q0 ^ ((e x).v 0).val * q1 ^ ((e x).v 1).val := by
          apply eAb.injective
          rw [map_mul, map_pow, map_pow, eAb.apply_symm_apply, eAb.apply_symm_apply]
          apply Multiplicative.toAdd.injective
          ext i; fin_cases i
          · change (e x).v 0 = ((e x).v 0).val • (1 : ZMod p) + ((e x).v 1).val • (0 : ZMod p)
            simp
          · change (e x).v 1 = ((e x).v 0).val • (0 : ZMod p) + ((e x).v 1).val • (1 : ZMod p)
            simp
        apply Units.ext
        rw [hq, map_mul, map_pow, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
          Units.val_pow_eq_pow_val, ← ha0_eq, ← ha1_eq, ← pow_mul, ← pow_mul, ← pow_add]
        simp only [heisLin, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val, Units.val_mk0,
          Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hval : ((a0 : ZMod p) * (e x).v 0 + (a1 : ZMod p) * (e x).v 1).val =
            (a0 * ((e x).v 0).val + a1 * ((e x).v 1).val) % p := by
          conv_lhs => rw [← ZMod.natCast_zmod_val ((e x).v 0), ← ZMod.natCast_zmod_val ((e x).v 1)]
          rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
        rw [hval]
        have hmod := Nat.div_add_mod (a0 * ((e x).v 0).val + a1 * ((e x).v 1).val) p
        conv_lhs => rw [← hmod, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      have hu_ne : u ≠ 0 := by
        intro h0; apply hμ; apply MonoidHom.ext; intro q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        change μ (Abelianization.of x) = 1
        rw [hμ_eq x, h0]; simp [heisLin]
      obtain ⟨n, hn⟩ := hDual u hu_ne k
      refine ⟨n, ?_⟩
      funext q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      change μ (actionOnAbelianization φ n (Abelianization.of x)) = (μ (Abelianization.of x)) ^ k.val.val
      have h1 : actionOnAbelianization φ n (Abelianization.of x) = Abelianization.of (φ n x) := rfl
      rw [h1, hμ_eq (φ n x), hμ_eq x]
      have h2 : e (φ n x) = ψ n (e x) := by simp [ψ]
      rw [h2, hactDual n u (e x), hn]
      simp only [heisLin, MonoidHom.coe_mk, OneHom.coe_mk, ← pow_mul]
      have hsum : (∑ i : Fin 2, k.val * u i * (e x).v i) = k.val * ∑ i : Fin 2, u i * (e x).v i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, ZMod.val_mul]
      let ζu : ℂˣ := Units.mk0 (heisZeta p) (hζ.ne_zero hp.ne_zero)
      have hpow : ζu ^ p = 1 := Units.ext (by simpa [ζu] using hζ.pow_eq_one)
      have hmod := Nat.div_add_mod (k.val.val * (∑ i : Fin 2, u i * (e x).v i).val) p
      rw [mul_comm (∑ i : Fin 2, u i * (e x).v i).val k.val.val]
      conv_rhs => rw [← hmod, pow_add, pow_mul, hpow, one_pow, one_mul]
  have hDet_iff : ActionDetSurjective p φ ↔ Function.Surjective detN := by
    constructor
    · intro hDet k
      obtain ⟨n, hn⟩ := hDet k
      refine ⟨n, ?_⟩
      have hc : e.symm ⟨0, 1⟩ ∈ Subgroup.center P := by
        rw [Subgroup.mem_center_iff]; intro g
        apply e.injective; rw [map_mul, map_mul, e.apply_symm_apply]
        exact Subgroup.mem_center_iff.mp ((heis3_mem_center_iff p hp2 ⟨0, 1⟩).mpr rfl) (e g)
      have h1 := congr_arg e (hn (e.symm ⟨0, 1⟩) hc)
      rw [map_pow, e.apply_symm_apply] at h1
      have h2 : e (φ n (e.symm ⟨0, 1⟩)) = ψ n ⟨0, 1⟩ := rfl
      rw [h2, hdetN n 1, heis3_pow_eq] at h1
      have h3 := congr_arg Heis3.z h1
      change (detN n).val * 1 = (k.val.val : ZMod p) * 1 at h3
      rw [mul_one, mul_one, ZMod.natCast_zmod_val] at h3
      exact Units.ext h3
    · intro hSurj k
      obtain ⟨n, hn⟩ := hSurj k
      refine ⟨n, fun z hz => ?_⟩
      have hzv : (e z).v = 0 := by
        rw [← heis3_mem_center_iff p hp2, Subgroup.mem_center_iff]
        intro y; obtain ⟨x, rfl⟩ := e.surjective y
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz x]
      apply e.injective
      have h1 : e (φ n z) = ψ n (e z) := by simp [ψ]
      have hz_eq : e z = ⟨0, (e z).z⟩ := Heis3.ext hzv rfl
      rw [h1, map_pow, hz_eq, hdetN n (e z).z, hn, heis3_pow_eq]
      ext i
      · simp
      · change k.val * (e z).z = (k.val.val : ZMod p) * (e z).z
        rw [ZMod.natCast_zmod_val]
  -- Helper: pull `HasFusionCondition P` to `Heis3 p` via `e`.
  have hSuff : ActionPuncturedLineStable p (actionOnAbelianization φ) ∧ ActionDetSurjective p φ →
      HasLocalPropertyR G p := by
    rintro ⟨hLine, hDet⟩
    rw [local_iff_fusion P hF]
    intro θ hθ
    -- Push `θ` to `θH : Heis3 p → ℂ` via `e.symm`.
    let θH : Heis3 p → ℂ := fun y => θ (e.symm y)
    have hθH_mem : θH ∈ charRing (Heis3 p) := comp_mem_charRing e.symm.toMonoidHom hθ.1
    have hθH_inv : ∀ (n : N) (y : Heis3 p), θH (ψ n y) = θH y := fun n y => by
      dsimp [θH, ψ]
      rw [e.symm_apply_apply]
      exact (hθ.2 (e.symm y) (φ n (e.symm y)) n.1 rfl).symm
    -- Extract integer Fourier coords of `θH`.
    obtain ⟨⟨fZ, hfZ⟩, ⟨gZ, hgZ⟩⟩ := heis3_charRing_coords p hp2 hθH_mem
    let f : (Fin 2 → ZMod p) → ZMod p := fun u => (fZ u : ZMod p)
    let g : (ZMod p)ˣ → ZMod p := fun a => (gZ a : ZMod p)
    -- `f` is constant on punctured lines (from `hLine`)!
    have hf_const : ∀ u : Fin 2 → ZMod p, u ≠ 0 → ∀ k : (ZMod p)ˣ,
        f (fun i => k.val * u i) = f u := by
      intro u hu k
      obtain ⟨n, hn⟩ := (hLine_iff.mp hLine) u hu k
      have hinner : charInner θH (heisLin p (actDual n u)).toFunC = charInner θH (heisLin p u).toFunC := by
        unfold charInner
        congr 1
        let _ : Fintype (Heis3 p) := Fintype.ofFinite (Heis3 p)
        refine Fintype.sum_equiv (ψ n).toEquiv _ _ fun y => ?_
        change θH y * (heisLin p (actDual n u) y⁻¹ : ℂ) = θH (ψ n y) * (heisLin p u (ψ n y)⁻¹ : ℂ)
        rw [hθH_inv n y, ← map_inv, hactDual n u y⁻¹]
      rw [hn, hfZ, hfZ] at hinner
      have hEq : fZ (fun i => k.val * u i) = fZ u := by exact_mod_cast hinner
      dsimp [f]; rw [hEq]
    -- `g` is constant on `(ZMod p)ˣ` (from `hDet`)!
    have hg_const : ∀ a : (ZMod p)ˣ, g a = g 1 := by
      intro a
      obtain ⟨n, hn⟩ := (hDet_iff.mp hDet) a
      have hinner : charInner θH (heisNonlin p a) = charInner θH (heisNonlin p 1) := by
        unfold charInner
        congr 1
        let _ : Fintype (Heis3 p) := Fintype.ofFinite (Heis3 p)
        refine Fintype.sum_equiv (ψ n).toEquiv _ _ fun y => ?_
        change θH y * heisNonlin p a y⁻¹ = θH (ψ n y) * heisNonlin p 1 (ψ n y)⁻¹
        rw [hθH_inv n y, ← map_inv, hdetN_nonlin n 1 y⁻¹, mul_one, hn]
      rw [hgZ, hgZ] at hinner
      have hEq : gZ a = gZ 1 := by exact_mod_cast hinner
      dsimp [g]; rw [hEq]
    -- Decompose `f = c0 • δ_0 + f_aff` with `f_aff ∈ affineLineSpan p`, and realize `(f_aff, g 1)` by `αH ∈ I(Heis3 p)`!
    obtain ⟨c0, hf_aff⟩ := punctured_line_const_mem_delta_add_affineLineSpan p f hf_const
    obtain ⟨αH, hαH_mem, hαH_L, hαH_N⟩ :=
      heis3_exists_cyclicInd_of_affineLineSpan p hp2 hf_aff (g 1)
    let cInt : ℤ := (c0.val : ℤ)
    -- Show `θH - (cInt • trivChar + αH) ∈ p • charRing (Heis3 p)` via `heis3_sub_mem_p_charRing`!
    have htriv_lin : ∀ u : Fin 2 → ZMod p,
        charInner (trivChar (Heis3 p)) (heisLin p u).toFunC = if u = 0 then 1 else 0 := fun u => by
      have htriv_eq : trivChar (Heis3 p) = (heisLin p 0).toFunC := by
        ext x; simp [trivChar, heisLin, LinearChar.toFunC]
      rw [htriv_eq]
      have h1 := linearChar_isIrredChar (heisLin p 0)
      have h2 := linearChar_isIrredChar (heisLin p u)
      rw [charInner_isIrredChar h1 h2]
      by_cases hu : u = 0
      · subst hu; simp
      · have hne : (heisLin p 0).toFunC ≠ (heisLin p u).toFunC := fun h =>
          hu (heisLin_injective p (MonoidHom.ext fun x => Units.ext (congr_fun h x))).symm
        simp [hu, hne]
    have htriv_nl : ∀ a : (ZMod p)ˣ, charInner (trivChar (Heis3 p)) (heisNonlin p a) = 0 := fun a => by
      have h1 := linearChar_isIrredChar (heisLin p 0)
      have h2 := heisNonlin_isIrredChar p hp2 a
      have htriv_eq : trivChar (Heis3 p) = (heisLin p 0).toFunC := by
        ext x; simp [trivChar, heisLin, LinearChar.toFunC]
      rw [htriv_eq, charInner_isIrredChar h1 h2]
      have hne : (heisLin p 0).toFunC ≠ heisNonlin p a := by
        intro hEq
        have hdeg := congr_fun hEq 1
        rw [heisNonlin_one p hp2 a] at hdeg
        have : (1 : ℂ) = (p : ℂ) := by simpa [LinearChar.toFunC] using hdeg
        exact hp.ne_one (by exact_mod_cast this.symm)
      simp [hne]
    have hRHS_mem : (cInt : ℂ) • trivChar (Heis3 p) + αH ∈ charRing (Heis3 p) := by
      refine add_mem ?_ (cyclicIndSubgroup_le_charRing _ hαH_mem)
      have : (cInt : ℂ) • trivChar (Heis3 p) = cInt • trivChar (Heis3 p) := by
        ext x; simp [zsmul_eq_mul]
      rw [this]; exact zsmul_mem (trivChar_mem_charRing _) _
    obtain ⟨βH, hβH_mem, hβH_eq⟩ := heis3_sub_mem_p_charRing p hp2 hθH_mem hRHS_mem
      (fun u => by
        rcases hαH_L u with ⟨kα, hkαC, hkαZ⟩
        have hdiff : charInner (θH - ((cInt : ℂ) • trivChar (Heis3 p) + αH)) (heisLin p u).toFunC =
            ((fZ u - (if u = 0 then cInt else 0) - kα : ℤ) : ℂ) := by
          let _ : Fintype (Heis3 p) := Fintype.ofFinite _
          have hlin : charInner (θH - ((cInt : ℂ) • trivChar (Heis3 p) + αH)) (heisLin p u).toFunC =
              charInner θH (heisLin p u).toFunC -
              (cInt : ℂ) * charInner (trivChar (Heis3 p)) (heisLin p u).toFunC -
              charInner αH (heisLin p u).toFunC := by
            simp only [charInner, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add,
              mul_assoc, ← Finset.mul_sum]; ring
          rw [hlin, hfZ u, htriv_lin u, hkαC]
          split_ifs <;> push_cast <;> ring
        have hmod0 : ((fZ u - (if u = 0 then cInt else 0) - kα : ℤ) : ZMod p) = 0 := by
          push_cast; rw [hkαZ]; dsimp [f, cInt]
          split_ifs <;> simp
        obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod0
        exact ⟨m, by rw [hdiff, hm]⟩)
      (fun a => by
        rcases hαH_N a with ⟨kα, hkαC, hkαZ⟩
        have hdiff : charInner (θH - ((cInt : ℂ) • trivChar (Heis3 p) + αH)) (heisNonlin p a) =
            ((gZ a - kα : ℤ) : ℂ) := by
          let _ : Fintype (Heis3 p) := Fintype.ofFinite _
          have hlin : charInner (θH - ((cInt : ℂ) • trivChar (Heis3 p) + αH)) (heisNonlin p a) =
              charInner θH (heisNonlin p a) -
              (cInt : ℂ) * charInner (trivChar (Heis3 p)) (heisNonlin p a) -
              charInner αH (heisNonlin p a) := by
            simp only [charInner, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add,
              mul_assoc, ← Finset.mul_sum]; ring
          rw [hlin, hgZ a, htriv_nl a, hkαC]; push_cast; ring
        have hmod0 : ((gZ a - kα : ℤ) : ZMod p) = 0 := by
          push_cast; rw [hkαZ, ← hg_const a]; simp [g]
        obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod0
        exact ⟨m, by rw [hdiff, hm]⟩)
    -- Pull `cInt`, `αH ∘ e`, `βH ∘ e` back to `P`!
    refine ⟨cInt, fun x => αH (e x), comp_mem_cyclicIndSubgroup_of_mulEquiv e hαH_mem,
      fun x => βH (e x), comp_mem_charRing e.toMonoidHom hβH_mem, ?_⟩
    ext x
    have h1 := congr_fun hβH_eq (e x)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, θH, e.symm_apply_apply] at h1
    change θ x = (cInt : ℂ) * trivChar P x + αH (e x) + (p : ℂ) * βH (e x)
    change θ x - ((cInt : ℂ) * 1 + αH (e x)) = (p : ℂ) * βH (e x) at h1
    change θ x = (cInt : ℂ) * 1 + αH (e x) + (p : ℂ) * βH (e x)
    linear_combination h1
  refine ⟨hSuff, fun hCtrl => ⟨fun hLoc => ?_, hSuff⟩⟩
  -- Necessity under controlled fusion `hCtrl`!
  have hFus : HasFusionCondition P := (local_iff_fusion P hF).mp hLoc
  -- Any `N`-invariant `θH ∈ charRing (Heis3 p)` has `θH ∘ e ∈ fusionLattice P`!
  have hFusH : ∀ θH ∈ charRing (Heis3 p), (∀ (n : N) (y : Heis3 p), θH (ψ n y) = θH y) →
      ∃ (c : ℤ) (αH : Heis3 p → ℂ), αH ∈ cyclicIndSubgroup (Heis3 p) ∧
        ∃ βH ∈ charRing (Heis3 p), θH = (c : ℂ) • trivChar (Heis3 p) + αH + (p : ℂ) • βH := by
    intro θH hθH_mem hθH_inv
    have hmem : (fun x : P => θH (e x)) ∈ fusionLattice P := by
      refine ⟨comp_mem_charRing e.toMonoidHom hθH_mem, fun x y g hgy => ?_⟩
      obtain ⟨n, hn⟩ := hCtrl x y g hgy
      have hφ : φ n x = y := Subtype.ext hn
      have hψ : ψ n (e x) = e y := by change e (φ n (e.symm (e x))) = e y; rw [e.symm_apply_apply, hφ]
      dsimp only; rw [← hψ, hθH_inv n (e x)]
    obtain ⟨c, α, hα, β, hβ, heq⟩ := hFus _ hmem
    refine ⟨c, fun y => α (e.symm y), comp_mem_cyclicIndSubgroup_of_mulEquiv e.symm hα,
      fun y => β (e.symm y), comp_mem_charRing e.symm.toMonoidHom hβ, ?_⟩
    ext y
    have h1 := congr_fun heq (e.symm y)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, trivChar, Pi.one_apply, mul_one,
      e.apply_symm_apply] at h1 ⊢
    exact h1
  constructor
  · -- Part (a): Prove `ActionPuncturedLineStable p (actionOnAbelianization φ)`!
    rw [hLine_iff]
    intro u0 hu0 k0
    -- Let `O` be the `N`-orbit of `u0` in `(Fin 2 → ZMod p)`.
    let O : Finset (Fin 2 → ZMod p) := Finset.univ.filter (fun v => ∃ n : N, actDual n u0 = v)
    have hu0_O : u0 ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, hactDual_one u0⟩⟩
    have hO_inv : ∀ (n : N) (v : Fin 2 → ZMod p), v ∈ O ↔ actDual n v ∈ O := fun n v => by
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m, rfl⟩; exact ⟨m * n, hactDual_mul m n u0⟩
      · rintro ⟨m, hm⟩
        refine ⟨m * n⁻¹, ?_⟩
        rw [hactDual_mul, hm, ← hactDual_mul, mul_inv_cancel, hactDual_one]
    have hO_ne0 : ∀ v ∈ O, v ≠ 0 := fun v hv => by
      rcases (Finset.mem_filter.mp hv).2 with ⟨n, rfl⟩
      exact hactDual_ne_zero n u0 hu0
    -- Orbit-sum character `θO = ∑_{v ∈ O} heisLin p v` is `N`-invariant!
    let θO : Heis3 p → ℂ := ∑ v ∈ O, (heisLin p v).toFunC
    have hθO_mem : θO ∈ charRing (Heis3 p) :=
      AddSubgroup.sum_mem _ fun v _ => linearChar_mem_charRing (heisLin p v)
    have hθO_inv : ∀ (n : N) (y : Heis3 p), θO (ψ n y) = θO y := fun n y => by
      simp only [θO, Finset.sum_apply]
      refine Finset.sum_bij (fun v _ => actDual n v)
        (fun v hv => (hO_inv n v).mp hv)
        (fun v₁ _ v₂ _ h => by
          have := congr_arg (actDual n⁻¹) h
          rwa [← hactDual_mul, ← hactDual_mul, mul_inv_cancel, hactDual_one, hactDual_one] at this)
        (fun v hv => ⟨actDual n⁻¹ v, (hO_inv n⁻¹ v).mp hv, by
          rw [← hactDual_mul, inv_mul_cancel, hactDual_one]⟩)
        (fun v _ => by simp only [LinearChar.toFunC, hactDual n v y])
    obtain ⟨c, αH, hαH_mem, βH, hβH_mem, hθO_eq⟩ := hFusH θO hθO_mem hθO_inv
    obtain ⟨fα, _, hfα_aff, hfα_L, _⟩ := heis3_cyclicInd_coords_mod_p p hp2 hαH_mem
    obtain ⟨F, hF_deg, hF_eval⟩ := exists_poly_of_mem_affineLineSpan p hfα_aff
    -- For every `v ≠ 0`, `MvPolynomial.eval v F = if v ∈ O then 1 else 0`!
    obtain ⟨⟨fβ, hfβ⟩, _⟩ := heis3_charRing_coords p hp2 hβH_mem
    have hF_O : ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        MvPolynomial.eval v F = if v ∈ O then (1 : ZMod p) else 0 := fun v hv => by
      rw [hF_eval v]
      rcases hfα_L v with ⟨kα, hkαC, hkαZ⟩
      have hθO_v : charInner θO (heisLin p v).toFunC = if v ∈ O then 1 else 0 := by
        let _ : Fintype (Heis3 p) := Fintype.ofFinite _
        have hsum : charInner θO (heisLin p v).toFunC =
            ∑ w ∈ O, charInner (heisLin p w).toFunC (heisLin p v).toFunC := by
          simp only [θO, charInner, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hsum]
        have hdelta : ∀ w, charInner (heisLin p w).toFunC (heisLin p v).toFunC = if w = v then 1 else 0 := fun w => by
          rw [charInner_isIrredChar (linearChar_isIrredChar _) (linearChar_isIrredChar _)]
          by_cases hwv : w = v
          · subst hwv; simp
          · have hne : (heisLin p w).toFunC ≠ (heisLin p v).toFunC := fun h =>
              hwv (heisLin_injective p (MonoidHom.ext fun x => Units.ext (congr_fun h x)))
            simp [hwv, hne]
        simp_rw [hdelta]; simp
      have htriv_v : charInner (trivChar (Heis3 p)) (heisLin p v).toFunC = 0 := by
        have htriv_eq : trivChar (Heis3 p) = (heisLin p 0).toFunC := by
          ext x; simp [trivChar, heisLin, LinearChar.toFunC]
        rw [htriv_eq, charInner_isIrredChar (linearChar_isIrredChar _) (linearChar_isIrredChar _)]
        have hne : (heisLin p 0).toFunC ≠ (heisLin p v).toFunC := fun hEq =>
          hv (heisLin_injective p (MonoidHom.ext fun x => Units.ext (congr_fun hEq x))).symm
        simp [hne]
      have hinner_eq : charInner θO (heisLin p v).toFunC =
          (c : ℂ) * charInner (trivChar (Heis3 p)) (heisLin p v).toFunC +
          charInner αH (heisLin p v).toFunC +
          (p : ℂ) * charInner βH (heisLin p v).toFunC := by
        conv_lhs => rw [hθO_eq]
        let _ : Fintype (Heis3 p) := Fintype.ofFinite _
        simp only [charInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, mul_add, mul_assoc, ← Finset.mul_sum]; ring
      rw [hθO_v, htriv_v, mul_zero, zero_add, hkαC, hfβ v] at hinner_eq
      have hint : (if v ∈ O then (1 : ℤ) else 0) = kα + p * fβ v := by
        have : ((if v ∈ O then (1 : ℤ) else 0 : ℤ) : ℂ) = ((kα + p * fβ v : ℤ) : ℂ) := by
          split_ifs at hinner_eq ⊢ <;> push_cast <;> exact hinner_eq
        exact_mod_cast this
      rw [← hkαZ]
      have hmod := congr_arg (fun z : ℤ => (z : ZMod p)) hint
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at hmod
      rw [← hmod]; split_ifs <;> simp
    -- Now show `k0 • u0 ∈ O`! Suppose not, and use `punctured_opposite_weights_dot_eq_zero`!
    by_contra hnot_k0
    have hmem_k0 : (fun i => k0.val * u0 i) ∉ O := fun hm => by
      rcases (Finset.mem_filter.mp hm).2 with ⟨n, hn⟩
      exact hnot_k0 ⟨n, hn⟩
    -- Define weight-`j` polynomial projection `Pj j` (`0 ≤ j ≤ p - 2`) of degree `≤ p - 1`.
    let scalePoly (t : (ZMod p)ˣ) (Q : MvPolynomial (Fin 2) (ZMod p)) : MvPolynomial (Fin 2) (ZMod p) :=
      ∑ s ∈ Q.support, MvPolynomial.monomial s (t.val ^ (s 0 + s 1) * Q.coeff s)
    have hscale_eval : ∀ (t : (ZMod p)ˣ) (Q : MvPolynomial (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p),
        MvPolynomial.eval v (scalePoly t Q) = MvPolynomial.eval (fun i => t.val * v i) Q := fun t Q v => by
      dsimp [scalePoly]
      conv_rhs => rw [Q.as_sum]
      simp only [map_sum, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, Fin.prod_univ_two, mul_pow, mul_pow, pow_add]
      ring
    have hscale_deg : ∀ (t : (ZMod p)ˣ) (Q : MvPolynomial (Fin 2) (ZMod p)),
        (scalePoly t Q).totalDegree ≤ Q.totalDegree := fun t Q => by
      dsimp [scalePoly]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro s hs
      exact le_trans (MvPolynomial.totalDegree_monomial_le s (t.val ^ (s 0 + s 1) * Q.coeff s))
        (MvPolynomial.le_totalDegree hs)
    let Pj (j : ℕ) : MvPolynomial (Fin 2) (ZMod p) :=
      -(∑ t : (ZMod p)ˣ, MvPolynomial.C ((t⁻¹ : (ZMod p)ˣ).val ^ j) * scalePoly t F)
    have hPj_deg : ∀ j, (Pj j).totalDegree ≤ p - 1 := fun j => by
      rw [MvPolynomial.totalDegree_neg]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro t _
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (hscale_deg t F).trans hF_deg
    have hPj_eval : ∀ (j : ℕ) (v : Fin 2 → ZMod p), v ≠ 0 →
        MvPolynomial.eval v (Pj j) =
          -(∑ t : (ZMod p)ˣ, ((t⁻¹ : (ZMod p)ˣ).val ^ j) * (if (fun i => t.val * v i) ∈ O then (1 : ZMod p) else 0)) := by
      intro j v hv
      simp only [Pj, map_neg, map_sum, map_mul, MvPolynomial.eval_C, hscale_eval]
      congr 1; refine Finset.sum_congr rfl fun t _ => ?_
      have htv : (fun i => t.val * v i) ≠ 0 := fun h0 => hv (by
        ext i; have := congr_fun h0 i; exact (mul_eq_zero.mp this).resolve_left t.ne_zero)
      rw [hF_O _ htv]
    have hPj_weight : ∀ (j : ℕ) (u : (ZMod p)ˣ) (v : Fin 2 → ZMod p), v ≠ 0 →
        MvPolynomial.eval (fun i => u.val * v i) (Pj j) = u.val ^ j * MvPolynomial.eval v (Pj j) := by
      intro j u v hv
      have huv : (fun i => u.val * v i) ≠ 0 := fun h0 => hv (by
        ext i; have := congr_fun h0 i; exact (mul_eq_zero.mp this).resolve_left u.ne_zero)
      rw [hPj_eval j _ huv, hPj_eval j v hv, mul_neg, Finset.mul_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun t => ?_
      have h1 : (fun i => t.val * (u.val * v i)) = (fun i => (t * u).val * v i) := by
        ext i; simp only [Units.val_mul, mul_assoc]
      rw [h1]
      have h2 : (t⁻¹ : (ZMod p)ˣ).val ^ j = u.val ^ j * (((t * u)⁻¹ : (ZMod p)ˣ).val ^ j) := by
        rw [← mul_pow]; congr 1
        have hinv : (t * u)⁻¹ = u⁻¹ * t⁻¹ := mul_inv_rev t u
        rw [hinv, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
      rw [h2, mul_assoc]; rfl
    -- Sum of `Pj j` over `j ∈ range (p - 1)` equals `1_O` on nonzero vectors!
    have hPj_sum : ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ∑ j ∈ Finset.range (p - 1), MvPolynomial.eval v (Pj j) = if v ∈ O then (1 : ZMod p) else 0 := by
      intro v hv
      simp_rw [hPj_eval _ v hv]
      rw [Finset.sum_neg_distrib, Finset.sum_comm]
      have hgeom : ∀ t : (ZMod p)ˣ,
          ∑ j ∈ Finset.range (p - 1), ((t⁻¹ : (ZMod p)ˣ).val ^ j) = if t = 1 then (-1 : ZMod p) else 0 := fun t => by
        by_cases ht : t = 1
        · subst ht
          simp only [inv_one, Units.val_one, one_pow, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one, ↓reduceIte]
          have hp1 : 1 ≤ p := hp.one_le
          rw [Nat.cast_sub hp1, ZMod.natCast_self, Nat.cast_one, zero_sub]
        · simp only [ht, ↓reduceIte]
          have ht1 : (t⁻¹ : (ZMod p)ˣ).val ≠ 1 := fun h => ht (inv_eq_one.mp (Units.ext h))
          have hmul := geom_sum_mul (t⁻¹ : (ZMod p)ˣ).val (p - 1)
          rw [ZMod.pow_card_sub_one_eq_one (t⁻¹ : (ZMod p)ˣ).ne_zero, sub_self] at hmul
          exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr ht1)
      have hstep : ∀ t : (ZMod p)ˣ,
          ∑ j ∈ Finset.range (p - 1),
            ((t⁻¹ : (ZMod p)ˣ).val ^ j) * (if (fun i => t.val * v i) ∈ O then (1 : ZMod p) else 0) =
          (if t = 1 then (-1 : ZMod p) else 0) * (if (fun i => t.val * v i) ∈ O then 1 else 0) := fun t => by
        rw [← Finset.sum_mul, hgeom t]
      simp_rw [hstep]
      rw [Finset.sum_eq_single (1 : (ZMod p)ˣ)]
      · have h1v : (fun i : Fin 2 => (1 : (ZMod p)ˣ).val * v i) = v := by ext i; simp
        rw [h1v]; simp only [↓reduceIte]; split_ifs <;> simp
      · intro t _ ht; simp [ht]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Since `1 • u0 ∈ O` and `k0 • u0 ∉ O`, some `j ∈ {1, ..., p - 2}` has `eval u0 (Pj j) ≠ 0`!
    have hex_j : ∃ j : ℕ, 1 ≤ j ∧ j ≤ p - 2 ∧ MvPolynomial.eval u0 (Pj j) ≠ 0 := by
      by_contra hall; push Not at hall
      have hconst_O : ∀ t : (ZMod p)ˣ, (if (fun i => t.val * u0 i) ∈ O then (1 : ZMod p) else 0) =
          MvPolynomial.eval u0 (Pj 0) := fun t => by
        have htu0 : (fun i => t.val * u0 i) ≠ 0 := fun h0 => hu0 (by
          ext i; have := congr_fun h0 i; exact (mul_eq_zero.mp this).resolve_left t.ne_zero)
        rw [← hPj_sum _ htu0, Finset.sum_eq_single 0]
        · rw [hPj_weight 0 t u0 hu0, pow_zero, one_mul]
        · intro j hj hj0
          rw [Finset.mem_range] at hj
          rw [hPj_weight j t u0 hu0, hall j (by omega) (by omega), mul_zero]
        · intro h0
          rw [Finset.mem_range] at h0; have := hp.two_le; omega
      have h1 := hconst_O 1
      have h2 := hconst_O k0
      have h1' : (fun i => (1 : (ZMod p)ˣ).val * u0 i) = u0 := by ext i; simp
      simp only [h1', hu0_O, ↓reduceIte] at h1
      simp only [hmem_k0, ↓reduceIte] at h2
      exact one_ne_zero (h1.trans h2.symm)
    rcases hex_j with ⟨j, hj1, hj2, hne_j⟩
    -- Compute `∑_{v ≠ 0} eval v (Pj j) * 1_O(v)` in TWO ways!
    -- Way 1: `= ∑_{v ∈ O} eval v (Pj j) = |O| * eval u0 (Pj j)`.
    have hPj_O_inv : ∀ v ∈ O, MvPolynomial.eval v (Pj j) = MvPolynomial.eval u0 (Pj j) := fun v hv => by
      rcases (Finset.mem_filter.mp hv).2 with ⟨n, rfl⟩
      rw [hPj_eval j _ (hactDual_ne_zero n u0 hu0), hPj_eval j u0 hu0]
      congr 1; refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      have hact_eq : (fun i => t.val * actDual n u0 i) = actDual n (fun i => t.val * u0 i) :=
        (hactDual_smul n t.val u0).symm
      simp only [hact_eq, ← hO_inv n]
    have hway1 : ∑ v ∈ (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0,
        MvPolynomial.eval v (Pj j) * (if v ∈ O then (1 : ZMod p) else 0) =
        (O.card : ZMod p) * MvPolynomial.eval u0 (Pj j) := by
      have h1 : ∑ v ∈ (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0,
          MvPolynomial.eval v (Pj j) * (if v ∈ O then (1 : ZMod p) else 0) =
          ∑ v ∈ O, MvPolynomial.eval v (Pj j) := by
        have hstep : ∀ v : Fin 2 → ZMod p,
            MvPolynomial.eval v (Pj j) * (if v ∈ O then (1 : ZMod p) else 0) =
            if v ∈ O then MvPolynomial.eval v (Pj j) else 0 := fun v => by split_ifs <;> simp
        simp_rw [hstep, ← Finset.sum_filter]
        have hfilt : ((Finset.univ : Finset (Fin 2 → ZMod p)).erase 0).filter (fun v => v ∈ O) = O := by
          ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => h.2, fun hv => ⟨hO_ne0 v hv, hv⟩⟩
        rw [hfilt]
      rw [h1, Finset.sum_congr rfl hPj_O_inv, Finset.sum_const, nsmul_eq_mul]
    -- Way 2: expand `1_O = ∑_{k < p - 1} Pj k`, every `k ≠ p - 1 - j` vanishes by scalar averaging,
    -- and `k = p - 1 - j` vanishes by `punctured_opposite_weights_dot_eq_zero`!
    have hway2 : ∑ v ∈ (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0,
        MvPolynomial.eval v (Pj j) * (if v ∈ O then (1 : ZMod p) else 0) = 0 := by
      have hrep : ∑ v ∈ (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0,
          MvPolynomial.eval v (Pj j) * (if v ∈ O then (1 : ZMod p) else 0) =
          ∑ k ∈ Finset.range (p - 1),
            ∑ v ∈ (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0,
              MvPolynomial.eval v (Pj j) * MvPolynomial.eval v (Pj k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [← Finset.mul_sum, hPj_sum v (Finset.mem_erase.mp hv).1]
      rw [hrep]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      by_cases hkj : k = p - 1 - j
      · subst hkj
        exact punctured_opposite_weights_dot_eq_zero hj1 hj2 (Pj j) (Pj (p - 1 - j))
          (hPj_deg j) (hPj_deg (p - 1 - j)) (hPj_weight j) (hPj_weight (p - 1 - j))
      · -- For `k ≠ p - 1 - j`, `j + k` is not divisible by `p - 1`, so scaling by any generator `u` multiplies sum by `u^(j+k) ≠ 1`!
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
        have hsum_scale : (g.val ^ (j + k)) *
            (∑ v ∈ (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0,
              MvPolynomial.eval v (Pj j) * MvPolynomial.eval v (Pj k)) =
            ∑ v ∈ (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0,
              MvPolynomial.eval v (Pj j) * MvPolynomial.eval v (Pj k) := by
          rw [Finset.mul_sum]
          let sc : (Fin 2 → ZMod p) → (Fin 2 → ZMod p) := fun v i => g.val * v i
          refine Finset.sum_bij (fun v _ => sc v)
            (fun v hv => Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hv).1 (by
              ext i; exact (mul_eq_zero.mp (congr_fun h0 i)).resolve_left g.ne_zero), Finset.mem_univ _⟩)
            (fun v₁ _ v₂ _ h => by
              ext i; exact mul_left_cancel₀ g.ne_zero (congr_fun h i))
            (fun v hv => ⟨fun i => (g⁻¹ : (ZMod p)ˣ).val * v i,
              Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hv).1 (by
                ext i; exact (mul_eq_zero.mp (congr_fun h0 i)).resolve_left (g⁻¹ : (ZMod p)ˣ).ne_zero),
                Finset.mem_univ _⟩,
              by ext i; simp only [sc, ← mul_assoc, Units.mul_inv, one_mul]⟩)
            (fun v hv => by
              have hv0 := (Finset.mem_erase.mp hv).1
              rw [hPj_weight j g v hv0, hPj_weight k g v hv0, pow_add]; ring)
        have hg_ne1 : g.val ^ (j + k) ≠ 1 := by
          intro h1
          have hg1 : g ^ (j + k) = 1 := Units.ext (by simpa using h1)
          have hord : orderOf g = p - 1 := by
            have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hg x
            have heq : Nat.card (⊤ : Subgroup (ZMod p)ˣ) = Nat.card (ZMod p)ˣ :=
              Nat.card_congr Subgroup.topEquiv.toEquiv
            rw [← Nat.card_zpowers, htop, heq, Nat.card_eq_fintype_card, ZMod.card_units]
          have hdvd : p - 1 ∣ j + k := hord ▸ orderOf_dvd_of_pow_eq_one hg1
          rcases hdvd with ⟨q, hq⟩
          have hq1 : q = 1 := by
            have hpos : 0 < j + k := by omega
            have hlt : j + k < 2 * (p - 1) := by omega
            nlinarith
          have hjk : j + k = p - 1 := by rw [hq, hq1, mul_one]
          omega
        have hdiff : (g.val ^ (j + k) - 1) *
            (∑ v ∈ (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0,
              MvPolynomial.eval v (Pj j) * MvPolynomial.eval v (Pj k)) = 0 := by
          linear_combination hsum_scale
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hg_ne1)
    -- Compare Way 1 and Way 2: `(|O| : ZMod p) * eval u0 (Pj j) = 0`, while `p ∤ |O|`!
    have hO_coprime : ¬ p ∣ O.card := by
      -- `P` acts trivially on `actDual` (since `P/P'` is abelian!), so `|O| ∣ [N : P]`, and `p ∤ [N : P]`!
      let P_in_N : Subgroup N := (P : Subgroup G).subgroupOf (Subgroup.normalizer ((P : Subgroup G) : Set G))
      let stab : Subgroup N :=
        { carrier := {n : N | actDual n u0 = u0}
          one_mem' := hactDual_one u0
          mul_mem' {a b} ha hb := by change actDual (a * b) u0 = u0; rw [hactDual_mul, ha, hb]
          inv_mem' {a} ha := by
            change actDual a⁻¹ u0 = u0
            have h1 := hactDual_mul a a⁻¹ u0
            rw [mul_inv_cancel, hactDual_one, ha] at h1; exact h1.symm }
      have hP_le_stab : P_in_N ≤ stab := by
        intro n hn
        change actDual n u0 = u0
        apply heisLin_injective p
        apply MonoidHom.ext; intro y
        rw [← hactDual n u0 y]
        obtain ⟨x, rfl⟩ := e.surjective y
        have hψn : ψ n (e x) = e ⟨n.1, hn⟩ * e x * (e ⟨n.1, hn⟩)⁻¹ := by
          change e (φ n (e.symm (e x))) = _
          rw [e.symm_apply_apply, ← map_mul, ← map_inv, ← map_mul]; rfl
        rw [hψn, map_mul, map_mul, map_inv, mul_comm ((heisLin p u0) (e ⟨n.1, hn⟩)), mul_assoc,
          mul_inv_cancel, mul_one]
      have hcard_O : O.card = stab.index := by
        -- Bijection `N ⧸ stab ≃ O` sending `mk n ↦ actDual n⁻¹ u0` (Wait: `actDual` is a RIGHT action, so `n ↦ actDual n⁻¹ u0` is a LEFT action!).
        let fO : N ⧸ stab → {v // v ∈ O} :=
          Quotient.lift (fun n : N => ⟨actDual n⁻¹ u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨n⁻¹, rfl⟩⟩⟩)
            (fun n₁ n₂ h => by
              have hrel : n₁⁻¹ * n₂ ∈ stab := QuotientGroup.leftRel_apply.mp h
              apply Subtype.ext
              change actDual n₁⁻¹ u0 = actDual n₂⁻¹ u0
              have h1 : n₂⁻¹ = (n₁⁻¹ * n₂)⁻¹ * n₁⁻¹ := by group
              rw [h1, hactDual_mul]
              have hinv : actDual (n₁⁻¹ * n₂)⁻¹ u0 = u0 := inv_mem hrel
              rw [hinv])
        have hfO_bij : Function.Bijective fO := by
          refine ⟨fun q₁ q₂ hEq => ?_, fun ⟨v, hv⟩ => ?_⟩
          · obtain ⟨n₁, rfl⟩ := QuotientGroup.mk_surjective q₁
            obtain ⟨n₂, rfl⟩ := QuotientGroup.mk_surjective q₂
            rw [QuotientGroup.eq]
            change actDual (n₁⁻¹ * n₂) u0 = u0
            have hv : actDual n₁⁻¹ u0 = actDual n₂⁻¹ u0 := congr_arg Subtype.val hEq
            rw [hactDual_mul, hv, ← hactDual_mul, inv_mul_cancel, hactDual_one]
          · rcases (Finset.mem_filter.mp hv).2 with ⟨n, rfl⟩
            exact ⟨QuotientGroup.mk n⁻¹, Subtype.ext (by simp [fO])⟩
        rw [Subgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective fO hfO_bij),
          Nat.card_eq_fintype_card, Fintype.card_coe]
      have hdvd_idx : stab.index ∣ P_in_N.index := Subgroup.index_dvd_of_le hP_le_stab
      have hP_idx_cop : ¬ p ∣ P_in_N.index := by
        have h1 : P_in_N.index ∣ (P : Subgroup G).index := by
          -- `|N| = |P_in_N| * P_in_N.index`, `|P_in_N| = |P|`, `|N| ∣ |G| = |P| * P.index`!
          have hcardPN : Nat.card P_in_N = Nat.card P := by
            let ePN : P_in_N ≃ P :=
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun x => ⟨⟨x.1, Subgroup.le_normalizer x.2⟩, x.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Nat.card_congr ePN
          have hN := Subgroup.card_mul_index P_in_N
          have hG := Subgroup.card_mul_index (P : Subgroup G)
          have hNG : Nat.card N ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
          rw [hcardPN] at hN
          rw [← hN, ← hG] at hNG
          exact (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp hNG
        intro hdvd
        exact P.not_dvd_index (hdvd.trans h1)
      intro hdvd
      exact hP_idx_cop ((hcard_O ▸ hdvd).trans hdvd_idx)
    have hO_ne0_mod : (O.card : ZMod p) ≠ 0 := fun h0 =>
      hO_coprime ((ZMod.natCast_eq_zero_iff O.card p).mp h0)
    have hprod0 : (O.card : ZMod p) * MvPolynomial.eval u0 (Pj j) = 0 := hway1.symm.trans hway2
    exact hne_j ((mul_eq_zero.mp hprod0).resolve_left hO_ne0_mod)
  · -- Part (b): Prove `ActionDetSurjective p φ`!
    rw [hDet_iff]
    intro a0
    let O1 : Finset (ZMod p)ˣ := Finset.univ.filter (fun a => ∃ n : N, detN n = a)
    have h1_O1 : (1 : (ZMod p)ˣ) ∈ O1 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, ?_⟩⟩
      have h := hdetN 1 1
      have h1 : ψ 1 ⟨0, 1⟩ = ⟨0, 1⟩ := by simp [ψ]
      rw [h1] at h
      exact Units.ext (by simpa using (congr_arg Heis3.z h).symm)
    have hdetN_mul : ∀ n₁ n₂ : N, detN (n₁ * n₂) = detN n₁ * detN n₂ := fun n₁ n₂ => by
      have h1 := hdetN (n₁ * n₂) 1
      have h2 : ψ (n₁ * n₂) ⟨0, 1⟩ = ψ n₁ (ψ n₂ ⟨0, 1⟩) := by simp [map_mul]
      rw [h2, hdetN n₂ 1, hdetN n₁ ((detN n₂).val * 1)] at h1
      have h3 := congr_arg Heis3.z h1
      exact Units.ext (by simpa [mul_assoc] using h3.symm)
    have hO1_inv : ∀ (n : N) (a : (ZMod p)ˣ), a ∈ O1 ↔ detN n * a ∈ O1 := fun n a => by
      simp only [O1, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m, rfl⟩; exact ⟨n * m, hdetN_mul n m⟩
      · rintro ⟨m, hm⟩
        refine ⟨n⁻¹ * m, ?_⟩
        rw [hdetN_mul, hm, ← mul_assoc, ← hdetN_mul, inv_mul_cancel]
        have h1 : detN 1 = 1 := by
          have h := hdetN 1 1; have h0 : ψ 1 ⟨0, 1⟩ = ⟨0, 1⟩ := by simp [ψ]
          rw [h0] at h; exact Units.ext (by simpa using (congr_arg Heis3.z h).symm)
        rw [h1, one_mul]
    let θ1 : Heis3 p → ℂ := ∑ a ∈ O1, heisNonlin p a
    have hθ1_mem : θ1 ∈ charRing (Heis3 p) :=
      AddSubgroup.sum_mem _ fun a _ => AddSubgroup.subset_closure (heisNonlin_isActualChar p a)
    have hθ1_inv : ∀ (n : N) (y : Heis3 p), θ1 (ψ n y) = θ1 y := fun n y => by
      simp only [θ1, Finset.sum_apply]
      refine Finset.sum_bij (fun a _ => detN n * a)
        (fun a ha => (hO1_inv n a).mp ha)
        (fun a₁ _ a₂ _ h => mul_left_cancel h)
        (fun a ha => ⟨(detN n)⁻¹ * a, by
          have h1 : detN n⁻¹ = (detN n)⁻¹ := by
            have := hdetN_mul n n⁻¹
            rw [mul_inv_cancel] at this
            have h1' : detN 1 = 1 := by
              have h := hdetN 1 1; have h0 : ψ 1 ⟨0, 1⟩ = ⟨0, 1⟩ := by simp [ψ]
              rw [h0] at h; exact Units.ext (by simpa using (congr_arg Heis3.z h).symm)
            rw [h1'] at this
            exact eq_inv_of_mul_eq_one_right this.symm
          rw [← h1]; exact (hO1_inv n⁻¹ a).mp ha, by simp⟩)
        (fun a _ => hdetN_nonlin n a y)
    obtain ⟨c, αH, hαH_mem, βH, hβH_mem, hθ1_eq⟩ := hFusH θ1 hθ1_mem hθ1_inv
    obtain ⟨_, cα, _, _, hfα_N⟩ := heis3_cyclicInd_coords_mod_p p hp2 hαH_mem
    obtain ⟨_, ⟨gβ, hgβ⟩⟩ := heis3_charRing_coords p hp2 hβH_mem
    -- Show `if a ∈ O1 then (1 : ZMod p) else 0 = cα` for ALL `a : (ZMod p)ˣ`!
    have hconst : ∀ a : (ZMod p)ˣ, (if a ∈ O1 then (1 : ZMod p) else 0) = cα := fun a => by
      rcases hfα_N a with ⟨kα, hkαC, hkαZ⟩
      have hθ1_a : charInner θ1 (heisNonlin p a) = if a ∈ O1 then 1 else 0 := by
        let _ : Fintype (Heis3 p) := Fintype.ofFinite _
        have hsum : charInner θ1 (heisNonlin p a) = ∑ b ∈ O1, charInner (heisNonlin p b) (heisNonlin p a) := by
          simp only [θ1, charInner, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hsum]; simp_rw [heisNonlin_charInner p hp2]; simp
      have htriv_a : charInner (trivChar (Heis3 p)) (heisNonlin p a) = 0 := by
        have h1 := linearChar_isIrredChar (heisLin p 0)
        have h2 := heisNonlin_isIrredChar p hp2 a
        have htriv_eq : trivChar (Heis3 p) = (heisLin p 0).toFunC := by
          ext x; simp [trivChar, heisLin, LinearChar.toFunC]
        rw [htriv_eq, charInner_isIrredChar h1 h2]
        have hne : (heisLin p 0).toFunC ≠ heisNonlin p a := by
          intro hEq
          have hdeg := congr_fun hEq 1
          rw [heisNonlin_one p hp2 a] at hdeg
          have : (1 : ℂ) = (p : ℂ) := by simpa [LinearChar.toFunC] using hdeg
          exact hp.ne_one (by exact_mod_cast this.symm)
        simp [hne]
      have hinner_eq : charInner θ1 (heisNonlin p a) =
          (c : ℂ) * charInner (trivChar (Heis3 p)) (heisNonlin p a) +
          charInner αH (heisNonlin p a) +
          (p : ℂ) * charInner βH (heisNonlin p a) := by
        conv_lhs => rw [hθ1_eq]
        let _ : Fintype (Heis3 p) := Fintype.ofFinite _
        simp only [charInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, mul_add, mul_assoc, ← Finset.mul_sum]; ring
      rw [hθ1_a, htriv_a, mul_zero, zero_add, hkαC, hgβ a] at hinner_eq
      have hint : (if a ∈ O1 then (1 : ℤ) else 0) = kα + p * gβ a := by
        have : ((if a ∈ O1 then (1 : ℤ) else 0 : ℤ) : ℂ) = ((kα + p * gβ a : ℤ) : ℂ) := by
          split_ifs at hinner_eq ⊢ <;> push_cast <;> exact hinner_eq
        exact_mod_cast this
      rw [← hkαZ]
      have hmod := congr_arg (fun z : ℤ => (z : ZMod p)) hint
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at hmod
      rw [← hmod]; split_ifs <;> simp
    have hcα1 : cα = 1 := by
      have := hconst 1; simp [h1_O1] at this; exact this.symm
    have ha0_O1 : a0 ∈ O1 := by
      by_contra hnot
      have := hconst a0
      simp only [hnot, ↓reduceIte, hcα1] at this
      exact zero_ne_one this
    exact (Finset.mem_filter.mp ha0_O1).2

/-- **Lemma 2.7** (Full combined statement matching `Rukolaine.Paper.lem_2_7_nilp_heis`). -/
theorem lem_2_7_nilp_heis_proved :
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
            ActionDetSurjective p (normalizerConjAction (P : Subgroup G))))) :=
  ⟨fun G _ _ hNilp => lem_2_7_part1_proved G hNilp,
   fun G _ _ p hp hp2 P hIso hF => lem_2_7_part2_proved G p hp hp2 P hIso hF⟩

end OddHeisenbergCriterion

end Rukolaine.Proofs
