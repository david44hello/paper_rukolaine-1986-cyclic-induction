/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Defs.SolvableDefs
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Defs.ExternalHypotheses
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.CoprimeReduction
public import Rukolaine.Proofs.HeisenbergLocal
public import Rukolaine.Proofs.NormalSylow
public import Rukolaine.Proofs.PGroupDichotomy
public import Rukolaine.Proofs.SL2Sufficiency
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.SolvableProp35Helpers
public import Rukolaine.Proofs.ThinAndRadicalBasics

/-!
# Proposition 5.4: Unique Normal-Sylow Nonsolvable Group (`𝔽_{11}^2 ⋊ SL_2(5)`)

This module proves:
- `card_SL2_5_in_SL2_11`: `|SL2_5_in_SL2_11| = 120` and free transitive action on `𝔽_{11}^2 \ {0}`.
- `hasPropertyR_SL2_5_in_SL2_11` and `hasPropertyR_F11SqSL2_5`: sufficiency.
- `prop_5_4_normal_sylow_nonsolv_proved`: exact signature matching
  `Rukolaine.Paper.prop_5_4_normal_sylow_nonsolv`.
-/

@[expose] public section

noncomputable section

open scoped Classical Matrix MatrixGroups

namespace Rukolaine.Proofs

/-! ## Section 1: Concrete Verification of `SL2_5_in_SL2_11` and `F11SqSL2_5` -/

section ConcreteF11

private lemma orderOf_val_dvd_natCard {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (x : K) : orderOf x.1 ∣ Nat.card K := by
  let _ : Fintype K := Fintype.ofFinite K
  rw [Subgroup.orderOf_coe, Nat.card_eq_fintype_card]; exact orderOf_dvd_card

private lemma nontrivial_of_ne_bot_f11 {G : Type*} [Group G] {K : Subgroup G} (h : K ≠ ⊥) :
    Nontrivial K := by
  rw [nontrivial_iff_exists_ne (1 : K)]; by_contra hall; push Not at hall
  exact h (eq_bot_iff.mpr fun x hx => congr_arg Subtype.val (hall ⟨x, hx⟩))

private lemma mat2_comm_nonscalar {K : Type*} [Field K] (g M N : Matrix (Fin 2) (Fin 2) K)
    (hg_ns : ¬ ∃ c : K, g = Matrix.scalar (Fin 2) c)
    (hMg : M * g = g * M) (hNg : N * g = g * N) : M * N = N * M :=
  mat2_comm_nonscalar_pub g M N hg_ns hMg hNg

private def sl2_5_genC : SL(2, ZMod 11) := sl2_5_genA * sl2_5_genB

private def sl2_5_rep (k : Fin 12) : SL(2, ZMod 11) :=
  let A := sl2_5_genA
  let B := sl2_5_genB
  match k with
  | 0 => 1
  | 1 => A
  | 2 => B * A
  | 3 => A * (B * A)
  | 4 => B * (A * (B * A))
  | 5 => A * (B * (A * (B * A)))
  | 6 => B * (B * (A * (B * A)))
  | 7 => B * (A * (B * (A * (B * A))))
  | 8 => B * (B * (A * (B * (A * (B * A)))))
  | 9 => A * (B * (B * (A * (B * (A * (B * A))))))
  | 10 => B * (A * (B * (B * (A * (B * (A * (B * A)))))))
  | 11 => A * (B * (A * (B * (B * (A * (B * (A * (B * A))))))))

private lemma sl2_5_rep_mem (k : Fin 12) : sl2_5_rep k ∈ SL2_5_in_SL2_11 := by
  have hA : sl2_5_genA ∈ SL2_5_in_SL2_11 := Subgroup.subset_closure (by simp)
  have hB : sl2_5_genB ∈ SL2_5_in_SL2_11 := Subgroup.subset_closure (by simp)
  have h2 : sl2_5_genB * sl2_5_genA ∈ SL2_5_in_SL2_11 := Subgroup.mul_mem _ hB hA
  have h3 := Subgroup.mul_mem _ hA h2
  have h4 := Subgroup.mul_mem _ hB h3
  have h5 := Subgroup.mul_mem _ hA h4
  have h6 := Subgroup.mul_mem _ hB h4
  have h7 := Subgroup.mul_mem _ hB h5
  have h8 := Subgroup.mul_mem _ hB h7
  have h9 := Subgroup.mul_mem _ hA h8
  have h10 := Subgroup.mul_mem _ hB h9
  have h11 := Subgroup.mul_mem _ hA h10
  fin_cases k
  · exact Subgroup.one_mem _
  · exact hA
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11

private lemma sl2_5_genC_mem : sl2_5_genC ∈ SL2_5_in_SL2_11 :=
  Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

private lemma sl2_5_genC_pow10 : sl2_5_genC ^ 10 = 1 := by
  apply Subtype.ext; decide

private lemma sl2_5_genA_pow4 : sl2_5_genA ^ 4 = 1 := by
  apply Subtype.ext; decide

private lemma sl2_5_genB_pow6 : sl2_5_genB ^ 6 = 1 := by
  apply Subtype.ext; decide

private def sl2_5_actA : Fin 12 → Fin 12 × Fin 10
  | 0 => (1, 0) | 1 => (0, 5) | 2 => (3, 0) | 3 => (2, 5)
  | 4 => (5, 0) | 5 => (4, 5) | 6 => (7, 9) | 7 => (6, 6)
  | 8 => (9, 0) | 9 => (8, 5) | 10 => (11, 0) | 11 => (10, 5)

private def sl2_5_actB : Fin 12 → Fin 12 × Fin 10
  | 0 => (1, 6) | 1 => (2, 0) | 2 => (0, 9) | 3 => (4, 0)
  | 4 => (6, 0) | 5 => (7, 0) | 6 => (3, 5) | 7 => (8, 0)
  | 8 => (5, 5) | 9 => (10, 0) | 10 => (11, 4) | 11 => (9, 1)

private lemma sl2_5_mul_A (k : Fin 12) :
    sl2_5_genA * sl2_5_rep k = sl2_5_rep (sl2_5_actA k).1 * sl2_5_genC ^ (sl2_5_actA k).2.val := by
  fin_cases k <;> apply Subtype.ext <;> decide

private lemma sl2_5_mul_B (k : Fin 12) :
    sl2_5_genB * sl2_5_rep k = sl2_5_rep (sl2_5_actB k).1 * sl2_5_genC ^ (sl2_5_actB k).2.val := by
  fin_cases k <;> apply Subtype.ext <;> decide

private lemma sl2_5_mem_iff_coset (M : SL(2, ZMod 11)) :
    M ∈ SL2_5_in_SL2_11 ↔ ∃ (k : Fin 12) (j : Fin 10), M = sl2_5_rep k * sl2_5_genC ^ j.val := by
  constructor
  · intro hM
    -- Show S := {M | ∃ k j, M = sl2_5_rep k * sl2_5_genC ^ j.val} is closed under left mul by A, B, A⁻¹, B⁻¹!
    let S : Set (SL(2, ZMod 11)) := {M | ∃ (k : Fin 12) (j : Fin 10), M = sl2_5_rep k * sl2_5_genC ^ j.val}
    have hpowC : ∀ n : ℕ, sl2_5_genC ^ n = sl2_5_genC ^ (n % 10) := fun n => by
      have hmod := Nat.div_add_mod n 10
      conv_lhs => rw [← hmod, pow_add, pow_mul, sl2_5_genC_pow10, one_pow, one_mul]
    have hmulA : ∀ X ∈ S, sl2_5_genA * X ∈ S := by
      rintro _ ⟨k, j, rfl⟩
      refine ⟨(sl2_5_actA k).1, ⟨((sl2_5_actA k).2.val + j.val) % 10, Nat.mod_lt _ (by decide)⟩, ?_⟩
      rw [← mul_assoc, sl2_5_mul_A k, mul_assoc, ← pow_add, hpowC]
    have hmulB : ∀ X ∈ S, sl2_5_genB * X ∈ S := by
      rintro _ ⟨k, j, rfl⟩
      refine ⟨(sl2_5_actB k).1, ⟨((sl2_5_actB k).2.val + j.val) % 10, Nat.mod_lt _ (by decide)⟩, ?_⟩
      rw [← mul_assoc, sl2_5_mul_B k, mul_assoc, ← pow_add, hpowC]
    have hAinv : sl2_5_genA⁻¹ = sl2_5_genA ^ 3 :=
      eq_inv_of_mul_eq_one_right (by rw [← pow_succ', sl2_5_genA_pow4]) |>.symm
    have hBinv : sl2_5_genB⁻¹ = sl2_5_genB ^ 5 :=
      eq_inv_of_mul_eq_one_right (by rw [← pow_succ', sl2_5_genB_pow6]) |>.symm
    have hmulAinv : ∀ X ∈ S, sl2_5_genA⁻¹ * X ∈ S := fun X hX => by
      rw [hAinv, pow_succ', pow_succ', pow_one, mul_assoc, mul_assoc]
      exact hmulA _ (hmulA _ (hmulA _ hX))
    have hmulBinv : ∀ X ∈ S, sl2_5_genB⁻¹ * X ∈ S := fun X hX => by
      rw [hBinv, pow_succ', pow_succ', pow_succ', pow_succ', pow_one, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
      exact hmulB _ (hmulB _ (hmulB _ (hmulB _ (hmulB _ hX))))
    -- Every element of closure {A, B} maps S into S by left multiplication!
    have hact : ∀ g ∈ SL2_5_in_SL2_11, ∀ X ∈ S, g * X ∈ S := by
      intro g hg
      refine Subgroup.closure_induction (p := fun g _ => ∀ X ∈ S, g * X ∈ S) ?_ ?_ ?_ ?_ hg
      · rintro y (rfl | rfl) X hX
        · exact hmulA X hX
        · exact hmulB X hX
      · intro X hX; rw [one_mul]; exact hX
      · intro a b _ _ iha ihb X hX; rw [mul_assoc]; exact iha _ (ihb _ hX)
      · intro a ha iha
        -- Since a ∈ SL2_5_in_SL2_11 has finite order, a⁻¹ = a ^ (orderOf a - 1) also preserves S!
        -- Actually even cleaner: prove directly on generators via `Subgroup.closure_induction_left` or finite-order power!
        intro X hX
        have hord_pos : 0 < orderOf a := orderOf_pos a
        have hinv_eq : a⁻¹ = a ^ (orderOf a - 1) :=
          (eq_inv_of_mul_eq_one_right (by
            rw [← pow_succ', show orderOf a - 1 + 1 = orderOf a by omega, pow_orderOf_eq_one])).symm
        rw [hinv_eq]
        have hpow : ∀ n : ℕ, ∀ Y ∈ S, a ^ n * Y ∈ S := fun n => by
          induction n with
          | zero => intro Y hY; rw [pow_zero, one_mul]; exact hY
          | succ n ihn => intro Y hY; rw [pow_succ', mul_assoc]; exact iha _ (ihn _ hY)
        exact hpow (orderOf a - 1) X hX
    have h1 : (1 : SL(2, ZMod 11)) ∈ S := ⟨0, 0, by simp [sl2_5_rep]⟩
    have hM' := hact M hM 1 h1
    rwa [mul_one] at hM'
  · rintro ⟨k, j, rfl⟩
    exact Subgroup.mul_mem _ (sl2_5_rep_mem k) (Subgroup.pow_mem _ sl2_5_genC_mem j.val)

private def sl2_5_orbVec (p : Fin 12 × Fin 10) : ZMod 11 × ZMod 11 :=
  let M := (sl2_5_rep p.1 * sl2_5_genC ^ p.2.val).1
  (M 0 0, M 1 0)

private def m11_mul (x y : ZMod 11 × ZMod 11 × ZMod 11 × ZMod 11) :
    ZMod 11 × ZMod 11 × ZMod 11 × ZMod 11 :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
   x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private def m11_pow (x : ZMod 11 × ZMod 11 × ZMod 11 × ZMod 11) :
    ℕ → ZMod 11 × ZMod 11 × ZMod 11 × ZMod 11
  | 0 => (1, 0, 0, 1)
  | n + 1 => m11_mul x (m11_pow x n)

private def m11_rep : Fin 12 → ZMod 11 × ZMod 11 × ZMod 11 × ZMod 11
  | 0 => (1, 0, 0, 1)
  | 1 => (0, 10, 1, 0)
  | 2 => (1, 8, 9, 7)
  | 3 => (2, 4, 1, 8)
  | 4 => (7, 9, 6, 0)
  | 5 => (5, 0, 7, 9)
  | 6 => (5, 5, 5, 3)
  | 7 => (0, 9, 6, 4)
  | 8 => (6, 9, 10, 6)
  | 9 => (1, 5, 6, 9)
  | 10 => (9, 2, 3, 2)
  | 11 => (8, 9, 9, 2)

private def m11_fastOrb (p : Fin 12 × Fin 10) : ZMod 11 × ZMod 11 :=
  let t := m11_mul (m11_rep p.1) (m11_pow (7, 2, 3, 1) p.2.val)
  (t.1, t.2.2.1)

private lemma sl2_5_orbVec_eq_fast (p : Fin 12 × Fin 10) :
    sl2_5_orbVec p = m11_fastOrb p := by
  have htup_mul : ∀ X Y : SL(2, ZMod 11),
      ((X * Y).1 0 0, (X * Y).1 0 1, (X * Y).1 1 0, (X * Y).1 1 1) =
      m11_mul (X.1 0 0, X.1 0 1, X.1 1 0, X.1 1 1) (Y.1 0 0, Y.1 0 1, Y.1 1 0, Y.1 1 1) := by
    intro X Y; simp only [m11_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have htup_C : (sl2_5_genC.1 0 0, sl2_5_genC.1 0 1, sl2_5_genC.1 1 0, sl2_5_genC.1 1 1) = (7, 2, 3, 1) := by decide
  have htup_Cpow : ∀ n : ℕ,
      ((sl2_5_genC ^ n).1 0 0, (sl2_5_genC ^ n).1 0 1, (sl2_5_genC ^ n).1 1 0, (sl2_5_genC ^ n).1 1 1) =
      m11_pow (7, 2, 3, 1) n := fun n => by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ', htup_mul, htup_C, ih]; rfl
  have htup_rep : ∀ k : Fin 12,
      ((sl2_5_rep k).1 0 0, (sl2_5_rep k).1 0 1, (sl2_5_rep k).1 1 0, (sl2_5_rep k).1 1 1) = m11_rep k := by
    intro k; fin_cases k <;> decide
  have hM := htup_mul (sl2_5_rep p.1) (sl2_5_genC ^ p.2.val)
  rw [htup_rep p.1, htup_Cpow p.2.val] at hM
  dsimp only [sl2_5_orbVec, m11_fastOrb]
  have h00 := congr_arg Prod.fst hM
  have h10 := congr_arg (fun t => t.2.2.1) hM
  exact Prod.ext h00 h10

private def m11_fastOrb_inv_idx : ℕ → Fin 12 × Fin 10
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 2)
  | 3 => (9, 1)
  | 4 => (5, 7)
  | 5 => (7, 5)
  | 6 => (7, 0)
  | 7 => (5, 2)
  | 8 => (9, 6)
  | 9 => (0, 7)
  | 10 => (1, 5)
  | 11 => (0, 0)
  | 12 => (2, 4)
  | 13 => (4, 6)
  | 14 => (8, 9)
  | 15 => (9, 7)
  | 16 => (6, 7)
  | 17 => (9, 0)
  | 18 => (6, 9)
  | 19 => (0, 9)
  | 20 => (2, 0)
  | 21 => (3, 9)
  | 22 => (1, 7)
  | 23 => (3, 0)
  | 24 => (4, 3)
  | 25 => (8, 8)
  | 26 => (2, 6)
  | 27 => (2, 8)
  | 28 => (4, 9)
  | 29 => (1, 8)
  | 30 => (10, 5)
  | 31 => (5, 8)
  | 32 => (5, 1)
  | 33 => (8, 1)
  | 34 => (1, 9)
  | 35 => (11, 5)
  | 36 => (11, 9)
  | 37 => (1, 6)
  | 38 => (10, 1)
  | 39 => (3, 7)
  | 40 => (6, 8)
  | 41 => (10, 9)
  | 42 => (9, 3)
  | 43 => (9, 4)
  | 44 => (4, 7)
  | 45 => (7, 8)
  | 46 => (0, 3)
  | 47 => (7, 7)
  | 48 => (10, 2)
  | 49 => (4, 5)
  | 50 => (10, 8)
  | 51 => (11, 7)
  | 52 => (0, 6)
  | 53 => (3, 1)
  | 54 => (8, 7)
  | 55 => (6, 6)
  | 56 => (8, 5)
  | 57 => (5, 9)
  | 58 => (2, 2)
  | 59 => (11, 8)
  | 60 => (6, 0)
  | 61 => (7, 4)
  | 62 => (5, 0)
  | 63 => (11, 6)
  | 64 => (3, 3)
  | 65 => (7, 1)
  | 66 => (6, 1)
  | 67 => (7, 6)
  | 68 => (3, 8)
  | 69 => (11, 1)
  | 70 => (5, 5)
  | 71 => (7, 9)
  | 72 => (6, 5)
  | 73 => (11, 3)
  | 74 => (2, 7)
  | 75 => (5, 4)
  | 76 => (8, 0)
  | 77 => (4, 2)
  | 78 => (8, 2)
  | 79 => (3, 6)
  | 80 => (0, 1)
  | 81 => (11, 2)
  | 82 => (10, 3)
  | 83 => (4, 0)
  | 84 => (10, 7)
  | 85 => (7, 2)
  | 86 => (0, 8)
  | 87 => (7, 3)
  | 88 => (8, 6)
  | 89 => (9, 9)
  | 90 => (9, 8)
  | 91 => (10, 4)
  | 92 => (6, 3)
  | 93 => (3, 2)
  | 94 => (10, 6)
  | 95 => (1, 1)
  | 96 => (11, 4)
  | 97 => (11, 0)
  | 98 => (1, 4)
  | 99 => (1, 2)
  | 100 => (5, 6)
  | 101 => (5, 3)
  | 102 => (10, 0)
  | 103 => (1, 3)
  | 104 => (4, 4)
  | 105 => (2, 3)
  | 106 => (2, 1)
  | 107 => (8, 3)
  | 108 => (4, 8)
  | 109 => (3, 5)
  | 110 => (0, 5)
  | 111 => (3, 4)
  | 112 => (2, 5)
  | 113 => (0, 4)
  | 114 => (6, 4)
  | 115 => (9, 5)
  | 116 => (6, 2)
  | 117 => (9, 2)
  | 118 => (8, 4)
  | 119 => (4, 1)
  | 120 => (2, 9)
  | _ => (0, 0)

private def m11_fastOrb_inv (q : ZMod 11 × ZMod 11) : Fin 12 × Fin 10 :=
  m11_fastOrb_inv_idx (11 * q.1.val + q.2.val)

private lemma m11_fastOrb_leftInv : ∀ a : Fin 12 × Fin 10, m11_fastOrb_inv (m11_fastOrb a) = a := by
  rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide

private lemma m11_fastOrb_inj : Function.Injective m11_fastOrb := fun a b h => by
  rw [← m11_fastOrb_leftInv a, h, m11_fastOrb_leftInv b]

lemma card_and_free_trans_SL2_5_in_SL2_11 :
    Nat.card SL2_5_in_SL2_11 = 120 ∧
    (∀ v : Fin 2 → ZMod 11, v ≠ 0 → ∃ g : SL2_5_in_SL2_11, g.1.1.mulVec ![1, 0] = v) ∧
    (∀ (v : Fin 2 → ZMod 11), v ≠ 0 → ∀ g : SL2_5_in_SL2_11, g.1.1.mulVec v = v → g = 1) := by
  let f : Fin 12 × Fin 10 → SL2_5_in_SL2_11 := fun p =>
    ⟨sl2_5_rep p.1 * sl2_5_genC ^ p.2.val, (sl2_5_mem_iff_coset _).mpr ⟨p.1, p.2, rfl⟩⟩
  have hf_surj : Function.Surjective f := fun ⟨M, hM⟩ => by
    obtain ⟨k, j, rfl⟩ := (sl2_5_mem_iff_coset M).mp hM
    exact ⟨(k, j), rfl⟩
  have horb_inj : Function.Injective sl2_5_orbVec := fun a b hab =>
    m11_fastOrb_inj ((sl2_5_orbVec_eq_fast a).symm.trans (hab.trans (sl2_5_orbVec_eq_fast b)))
  have hf_inj : Function.Injective f := fun p q hpq => horb_inj (by
    have hM : (f p).1.1 = (f q).1.1 := congr_arg (fun g : SL2_5_in_SL2_11 => g.1.1) hpq
    exact Prod.ext (congr_fun (congr_fun hM 0) 0) (congr_fun (congr_fun hM 1) 0))
  have hcard120 : Nat.card SL2_5_in_SL2_11 = 120 := by
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_prod,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide
  -- Image of sl2_5_orbVec lies in (ZMod 11 × ZMod 11) \ {(0, 0)} (which has card 120!), hence equals it!
  have hne0 : ∀ p : Fin 12 × Fin 10, sl2_5_orbVec p ≠ (0, 0) := fun p h => by
    have hdet : (f p).1.1.det = 1 := (f p).1.2
    have h00 : (f p).1.1 0 0 = 0 := congr_arg Prod.fst h
    have h10 : (f p).1.1 1 0 = 0 := congr_arg Prod.snd h
    rw [Matrix.det_fin_two, h00, h10] at hdet; simp at hdet; exact (by decide : (0 : ZMod 11) ≠ 1) hdet
  have htrans : ∀ v : Fin 2 → ZMod 11, v ≠ 0 → ∃ g : SL2_5_in_SL2_11, g.1.1.mulVec ![1, 0] = v := by
    intro v hv
    let NZ := {p : ZMod 11 × ZMod 11 // p ≠ (0, 0)}
    let gOrb : Fin 12 × Fin 10 → NZ := fun p => ⟨sl2_5_orbVec p, hne0 p⟩
    have hgOrb_inj : Function.Injective gOrb := fun a b h => horb_inj (congr_arg Subtype.val h)
    have hNZ_card : Nat.card NZ = 120 := by
      let _ : Fintype (ZMod 11 × ZMod 11) := inferInstance
      rw [Nat.card_eq_fintype_card]
      have h1 := Fintype.card_subtype_compl (fun p : ZMod 11 × ZMod 11 => p = (0, 0))
      rw [Fintype.card_subtype_eq, Fintype.card_prod, ZMod.card] at h1; exact h1
    have hgOrb_bij := bijective_of_injective_of_card_eq hgOrb_inj (by rw [hNZ_card, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide)
    have hv_ne : (v 0, v 1) ≠ (0, 0) := fun h => hv (by
      ext i; fin_cases i
      · exact congr_arg Prod.fst h
      · exact congr_arg Prod.snd h)
    obtain ⟨p, hp⟩ := hgOrb_bij.2 ⟨(v 0, v 1), hv_ne⟩
    refine ⟨f p, ?_⟩
    have hp' : sl2_5_orbVec p = (v 0, v 1) := congr_arg Subtype.val hp
    ext i
    have hf2 : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hf2 with rfl | rfl
    · have h0 := congr_arg Prod.fst hp'; simpa [f, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sl2_5_orbVec] using h0
    · have h1 := congr_arg Prod.snd hp'; simpa [f, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sl2_5_orbVec] using h1
  have hfree : ∀ v : Fin 2 → ZMod 11, v ≠ 0 → ∀ g : SL2_5_in_SL2_11, g.1.1.mulVec v = v → g = 1 := by
    intro v hv g hg
    obtain ⟨h, hh⟩ := htrans v hv
    have hfix0 : (h⁻¹ * g * h).1.1.mulVec ![1, 0] = ![1, 0] := by
      have h1 : (h⁻¹ * g * h).1.1 = h⁻¹.1.1 * g.1.1 * h.1.1 := rfl
      rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hh, hg, ← hh, Matrix.mulVec_mulVec]
      have hinv : h⁻¹.1.1 * h.1.1 = 1 := congr_arg (fun u : SL2_5_in_SL2_11 => u.1.1) (inv_mul_cancel h)
      rw [hinv, Matrix.one_mulVec]
    obtain ⟨p, hp⟩ := hf_surj (h⁻¹ * g * h)
    have hp0 : sl2_5_orbVec p = sl2_5_orbVec (0, 0) := by
      have h0 := congr_fun hfix0 0; have h1 := congr_fun hfix0 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, mul_one, mul_zero, add_zero] at h0 h1
      rw [← hp] at h0 h1
      exact Prod.ext h0 h1
    have hp_eq : p = (0, 0) := horb_inj hp0
    have h1 : h⁻¹ * g * h = 1 := by rw [← hp, hp_eq]; apply Subtype.ext; apply Subtype.ext; decide
    calc g = h * (h⁻¹ * g * h) * h⁻¹ := by group
      _ = 1 := by rw [h1]; group
  exact ⟨hcard120, htrans, hfree⟩

set_option maxHeartbeats 800000 in
/-- `SL2_5_in_SL2_11` satisfies Condition `(F)` and has all Sylows in Table 2, hence satisfies `(R)`. -/
lemma hasConditionF_and_sylow_SL2_5_in_SL2_11 :
    HasConditionF SL2_5_in_SL2_11 ∧
    (∀ p : ℕ, p.Prime → p ∣ Nat.card SL2_5_in_SL2_11 → ∀ P : Sylow p SL2_5_in_SL2_11, InSolvableSylowTable p P) := by
  obtain ⟨hcard120, _, hfree⟩ := card_and_free_trans_SL2_5_in_SL2_11
  have hp_cases : ∀ p : ℕ, p.Prime → p ∣ 120 → p = 2 ∨ p = 3 ∨ p = 5 := fun p hp h => by
    have h120 : 120 = 2 ^ 3 * 3 * 5 := by decide
    rw [h120] at h
    rcases hp.dvd_mul.mp h with h23 | h5
    · rcases hp.dvd_mul.mp h23 with h2' | h3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2'))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5))
  have hQ8 : ∀ P : Sylow 2 SL2_5_in_SL2_11, Nonempty (P ≃* QuaternionGroup 2) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    -- Build explicit Q_8 subgroup generated by A and Q := B*A*B*B*A*B*A*B*B*A*B!
    let A : SL2_5_in_SL2_11 := ⟨sl2_5_genA, Subgroup.subset_closure (by simp)⟩
    let B : SL2_5_in_SL2_11 := ⟨sl2_5_genB, Subgroup.subset_closure (by simp)⟩
    let Q : SL2_5_in_SL2_11 := B * A * B * B * A * B * A * B * B * A * B
    let S : Subgroup SL2_5_in_SL2_11 := Subgroup.closure {A, Q}
    have hA4 : A ^ 4 = 1 := Subtype.ext sl2_5_genA_pow4
    have hA2_ne1 : A ^ 2 ≠ 1 := fun h => by
      have := congr_arg (fun g : SL2_5_in_SL2_11 => g.1.1) h; revert this; decide
    have hQ2 : Q ^ 2 = A ^ 2 := by apply Subtype.ext; apply Subtype.ext; decide
    have hQA : Q * A = A ^ 3 * Q := by apply Subtype.ext; apply Subtype.ext; decide
    have hA_ord : orderOf A = 4 := by
      have hdvd := orderOf_dvd_of_pow_eq_one hA4
      have hne1 : orderOf A ≠ 1 := fun h => hA2_ne1 (by rw [orderOf_eq_one_iff.mp h, one_pow])
      have hne2 : orderOf A ≠ 2 := fun h => hA2_ne1 (by have := pow_orderOf_eq_one A; rwa [h] at this)
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf A ∣ 2 ^ 2 from hdvd) with ⟨j, hj2, hj⟩
      interval_cases j
      · exact absurd hj hne1
      · exact absurd hj hne2
      · exact hj
    have hQ_not : Q ∉ Subgroup.zpowers A := by
      rintro ⟨k, hk⟩
      have hmod : k ≡ (k.natMod 4 : ℤ) [ZMOD 4] := by
        rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
        simp [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg k (by decide : (4 : ℤ) ≠ 0))]
      have hk' : A ^ k = A ^ (k.natMod 4) := by
        simpa using zpow_eq_zpow_iff_modEq.mpr (show k ≡ (k.natMod 4 : ℤ) [ZMOD orderOf A] by rw [hA_ord]; exact hmod)
      change A ^ k = Q at hk; rw [hk'] at hk
      have hlt : k.natMod 4 < 4 := by
        have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 4)
        have := Int.emod_nonneg k (by decide : (4 : ℤ) ≠ 0); unfold Int.natMod; omega
      have hM : (A ^ k.natMod 4).1.1 = Q.1.1 := congr_arg (fun g : SL2_5_in_SL2_11 => g.1.1) hk
      interval_cases r : k.natMod 4 <;> revert hM <;> decide
    have hS_card : Nat.card S = 8 := by
      let f : Fin 4 × Fin 2 → S := fun p =>
        ⟨A ^ p.1.val * Q ^ p.2.val, S.mul_mem (S.pow_mem (Subgroup.subset_closure (by simp)) _)
          (S.pow_mem (Subgroup.subset_closure (by simp)) _)⟩
      have hf_inj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        have h1 : A ^ a₁.val * Q ^ b₁.val = A ^ a₂.val * Q ^ b₂.val := congr_arg Subtype.val h
        have hM : (A ^ a₁.val * Q ^ b₁.val).1.1 = (A ^ a₂.val * Q ^ b₂.val).1.1 :=
          congr_arg (fun g : SL2_5_in_SL2_11 => g.1.1) h1
        fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> first | rfl | (revert hM; decide)
      have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ => by
        -- Show {A^i * Q^j | i < 4, j < 2} is a subgroup containing A and Q (using opaque Q' to avoid unfolding Q)!
        suffices hgen : ∀ (A' Q' : SL2_5_in_SL2_11), A' ^ 4 = 1 → Q' ^ 2 = A' ^ 2 → Q' * A' = A' ^ 3 * Q' →
            ∀ y ∈ Subgroup.closure ({A', Q'} : Set SL2_5_in_SL2_11),
              ∃ p : Fin 4 × Fin 2, A' ^ p.1.val * Q' ^ p.2.val = y by
          obtain ⟨p, hp⟩ := hgen A Q hA4 hQ2 hQA x hx
          exact ⟨p, Subtype.ext hp⟩
        intro A' Q' hA'4 hQ'2 hQ'A' y hy
        let T : Set SL2_5_in_SL2_11 := Set.range (fun p : Fin 4 × Fin 2 => A' ^ p.1.val * Q' ^ p.2.val)
        have hpowA : ∀ n : ℕ, A' ^ n = A' ^ (n % 4) := fun n => by
          have hmod := Nat.div_add_mod n 4
          conv_lhs => rw [← hmod, pow_add, pow_mul, hA'4, one_pow, one_mul]
        have hQ_mul : ∀ (i : ℕ), Q' * A' ^ i = A' ^ (3 * i) * Q' := fun i => by
          induction i with
          | zero => simp
          | succ i ih =>
            calc Q' * A' ^ (i + 1) = (Q' * A') * A' ^ i := by rw [pow_succ', mul_assoc]
              _ = A' ^ 3 * (Q' * A' ^ i) := by rw [hQ'A', mul_assoc]
              _ = A' ^ (3 * (i + 1)) * Q' := by rw [ih, ← mul_assoc, ← pow_add]; congr 2; ring
        have hmulT : ∀ u ∈ T, ∀ v ∈ T, u * v ∈ T := by
          rintro _ ⟨⟨i₁, j₁⟩, rfl⟩ _ ⟨⟨i₂, j₂⟩, rfl⟩
          fin_cases j₁ <;> fin_cases j₂
          · refine ⟨(⟨(i₁.val + i₂.val) % 4, Nat.mod_lt _ (by decide)⟩, 0), ?_⟩
            simp [← pow_add, hpowA]
          · refine ⟨(⟨(i₁.val + i₂.val) % 4, Nat.mod_lt _ (by decide)⟩, 1), ?_⟩
            simp [← mul_assoc, ← pow_add, hpowA]
          · refine ⟨(⟨(i₁.val + 3 * i₂.val) % 4, Nat.mod_lt _ (by decide)⟩, 1), ?_⟩
            simp only [Fin.val_one, pow_one, Fin.val_zero, pow_zero, mul_one]
            symm
            calc A' ^ i₁.val * Q' * A' ^ i₂.val = A' ^ i₁.val * (Q' * A' ^ i₂.val) := by group
              _ = A' ^ i₁.val * (A' ^ (3 * i₂.val) * Q') := by rw [hQ_mul]
              _ = A' ^ (i₁.val + 3 * i₂.val) * Q' := by rw [← mul_assoc, ← pow_add]
              _ = A' ^ ((i₁.val + 3 * i₂.val) % 4) * Q' := by rw [← hpowA]
          · refine ⟨(⟨(i₁.val + 3 * i₂.val + 2) % 4, Nat.mod_lt _ (by decide)⟩, 0), ?_⟩
            simp only [Fin.val_one, pow_one, Fin.val_zero, pow_zero, mul_one]
            symm
            calc A' ^ i₁.val * Q' * (A' ^ i₂.val * Q') = A' ^ i₁.val * (Q' * A' ^ i₂.val) * Q' := by group
              _ = A' ^ i₁.val * (A' ^ (3 * i₂.val) * Q') * Q' := by rw [hQ_mul]
              _ = (A' ^ i₁.val * A' ^ (3 * i₂.val)) * (Q' * Q') := by group
              _ = A' ^ (i₁.val + 3 * i₂.val) * Q' ^ 2 := by rw [← pow_add, ← sq]
              _ = A' ^ (i₁.val + 3 * i₂.val + 2) := by rw [hQ'2, ← pow_add]
              _ = A' ^ ((i₁.val + 3 * i₂.val + 2) % 4) := hpowA _
        have hsubT : Subgroup.closure ({A', Q'} : Set SL2_5_in_SL2_11) ≤
            { carrier := T
              one_mem' := ⟨(0, 0), by simp⟩
              mul_mem' := fun ha hb => hmulT _ ha _ hb
              inv_mem' := fun {a} ha => by
                have hpow : ∀ n : ℕ, a ^ n ∈ T := fun n => by
                  induction n with
                  | zero => exact ⟨(0, 0), by simp⟩
                  | succ n ih => rw [pow_succ']; exact hmulT _ ha _ ih
                have hinv : a⁻¹ = a ^ (orderOf a - 1) :=
                  (eq_inv_of_mul_eq_one_right (by
                    rw [← pow_succ', show orderOf a - 1 + 1 = orderOf a by have := orderOf_pos a; omega,
                      pow_orderOf_eq_one])).symm
                rw [hinv]; exact hpow _ } := by
          rw [Subgroup.closure_le]
          rintro z (rfl | rfl)
          · exact ⟨(1, 0), by simp⟩
          · exact ⟨(0, 1), by simp⟩
        exact hsubT hy
      rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_prod,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide
    have hS_iso : Nonempty (S ≃* QuaternionGroup 2) := by
      suffices hgen : ∀ {G' : Type} [Group G'] [Finite G'] (A' Q' : G'), orderOf A' = 4 → Q' ∉ Subgroup.zpowers A' →
          Q' * A' * Q'⁻¹ = A'⁻¹ → Q' ^ 2 = A' ^ 2 → Nat.card (Subgroup.closure ({A', Q'} : Set G')) = 8 →
          Nonempty (Subgroup.closure ({A', Q'} : Set G') ≃* QuaternionGroup 2) by
        have hQA_conj : Q * A * Q⁻¹ = A⁻¹ := by
          have hA4 : A ^ 4 = 1 := hA_ord ▸ pow_orderOf_eq_one A
          have hA3 : A ^ 3 = A⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hA4])
          calc Q * A * Q⁻¹ = (A ^ 3 * Q) * Q⁻¹ := by rw [hQA]
            _ = A ^ 3 := by group
            _ = A⁻¹ := hA3
        exact hgen A Q hA_ord hQ_not hQA_conj hQ2 hS_card
      intro G' _ _ A' Q' hA'o hQ'n hQ'A' hQ'2 hC'
      let S' : Subgroup G' := Subgroup.closure {A', Q'}
      exact quaternion_iso_of_gens_pub (by decide) ⟨A', Subgroup.subset_closure (by simp)⟩
        ⟨Q', Subgroup.subset_closure (by simp)⟩
        ((orderOf_injective S'.subtype Subtype.val_injective _).symm.trans hA'o)
        (fun ⟨k, hk⟩ => hQ'n ⟨k, congr_arg Subtype.val hk⟩)
        (Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv]; exact hQ'A'))
        (Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_pow]; exact hQ'2))
        hC'
    have hP2_120 : pPart 2 120 = 8 := by
      unfold pPart; rw [show (120 : ℕ) = 2 ^ 3 * 15 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 15), add_zero]; norm_num
    obtain ⟨P0, hP0_eq⟩ : ∃ P0 : Sylow 2 SL2_5_in_SL2_11, (P0 : Subgroup _) = S :=
      ⟨sylowOfCardEqPPart S (IsPGroup.of_card (n := 3) hS_card) (by rw [hS_card, hcard120, hP2_120]), rfl⟩
    intro P
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL2_5_in_SL2_11 P0 P
    obtain ⟨eS⟩ := hS_iso
    let eConj : P ≃* P0 :=
      { toFun := fun ⟨y, hy⟩ => ⟨g⁻¹ * y * g, by
          rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hy
          rcases hy with ⟨z, hz, hzy⟩
          exact (show g⁻¹ * y * g = z by rw [← hzy]; simp [MulAut.conj_apply, mul_assoc]) ▸ hz⟩
        invFun := fun z => ⟨g * z.1 * g⁻¹, by
          rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨z.1, z.2, rfl⟩⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext (by group)
        right_inv := fun _ => Subtype.ext (by group)
        map_mul' := fun a b => Subtype.ext (by
          change g⁻¹ * (a.1 * b.1) * g = (g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g); group) }
    exact ⟨eConj.trans ((MulEquiv.subgroupCongr hP0_eq).trans eS)⟩
  have hTable : ∀ p : ℕ, p.Prime → p ∣ Nat.card SL2_5_in_SL2_11 →
      ∀ P : Sylow p SL2_5_in_SL2_11, InSolvableSylowTable p P := by
    intro p hp hdvd P
    rw [hcard120] at hdvd
    rcases hp_cases p hp hdvd with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨3, le_refl 3, hQ8 P⟩)⟩)))
    · exact Or.inl ((isCyclic_sylow_and_localF_of_not_sq_dvd Nat.prime_three (by rw [hcard120]; decide)).1 P)
    · exact Or.inl ((isCyclic_sylow_and_localF_of_not_sq_dvd Nat.prime_five (by rw [hcard120]; decide)).1 P)
  refine ⟨?_, hTable⟩
  rw [hasConditionF_tfae_proved.1]
  intro p hp hdvd
  rw [hcard120] at hdvd
  rcases hp_cases p hp hdvd with rfl | rfl | rfl
  · -- p = 2: any nonidentity odd-order g ∈ SL2_5_in_SL2_11 is nonscalar (det = 1, so only scalars are ±I of order 1, 2!),
    -- so C(g) is ABELIAN by mat2_comm_nonscalar, and Q ≤ C(g) has unique involution -I (by freeness!), hence Q is CYCLIC!
    intro g hg_ne1 hg_cop Q
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hg_ns : ¬ ∃ c : ZMod 11, g.1.1 = Matrix.scalar (Fin 2) c := by
      rintro ⟨c, hc⟩
      have hdet : g.1.1.det = 1 := g.1.2
      rw [hc, Matrix.det_fin_two] at hdet
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, sub_zero] at hdet
      have hc1 : c = 1 ∨ c = -1 := sq_eq_one_iff.mp (by linear_combination hdet)
      rcases hc1 with rfl | rfl
      · exact hg_ne1 (Subtype.ext (Subtype.ext (by rw [hc]; simp)))
      · have hg2 : g ^ 2 = 1 := Subtype.ext (Subtype.ext (by
          change g.1.1 ^ 2 = 1; rw [hc, sq, ← map_mul]; simp))
        have hdvd2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg2
        have ho1 : orderOf g = 1 := Nat.dvd_one.mp (hg_cop ▸ Nat.dvd_gcd (dvd_refl _) hdvd2)
        exact hg_ne1 (orderOf_eq_one_iff.mp ho1)
    have hQ_ab : IsMulCommutative Q := ⟨⟨fun a b => by
      set M : Matrix (Fin 2) (Fin 2) (ZMod 11) := g.1.1
      set A : Matrix (Fin 2) (Fin 2) (ZMod 11) := a.1.1.1.1
      set B : Matrix (Fin 2) (Fin 2) (ZMod 11) := b.1.1.1.1
      have ha : A * M = M * A :=
        (congr_arg (fun u : SL2_5_in_SL2_11 => u.1.1) (Subgroup.mem_centralizer_iff.mp a.1.2 g rfl)).symm
      have hb : B * M = M * B :=
        (congr_arg (fun u : SL2_5_in_SL2_11 => u.1.1) (Subgroup.mem_centralizer_iff.mp b.1.2 g rfl)).symm
      have hcomm : A * B = B * A := mat2_comm_nonscalar M A B hg_ns ha hb
      exact Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext hcomm)))⟩⟩
    by_contra hQnc
    rcases noncyclic_pgroup_contains_elem_sq_or_quaternion Nat.prime_two Q.isPGroup' hQnc with ⟨E, ⟨eE⟩⟩ | ⟨_, m, hm2, ⟨eQ⟩⟩
    · -- E ≃* C_2^2 has 3 distinct involutions, so at least one involution M ≠ -I!
      -- Any M ∈ SL_2(11) with M^2 = I and M ≠ ±I has trace 0 and fixes a nonzero vector? Wait: if M^2 = I and M ≠ ±I,
      -- (M - I)(M + I) = 0 and M + I ≠ 0, so pick a nonzero column v of M + I: then (M - I) v = 0, i.e., M v = v, contradicting hfree!
      have huniq_inv : ∀ u : SL2_5_in_SL2_11, u ^ 2 = 1 → u = 1 ∨ u.1.1 = -1 := fun u hu => by
        by_contra hne; push Not at hne
        have hne_neg : u.1.1 + 1 ≠ 0 := fun h0 => hne.2 (eq_neg_of_add_eq_zero_left h0)
        have hex_col : ∃ j : Fin 2, (fun i : Fin 2 => (u.1.1 + 1) i j) ≠ 0 := by
          by_contra hall; push Not at hall
          apply hne_neg; ext i j; exact congr_fun (hall j) i
        obtain ⟨j, hj⟩ := hex_col
        let v : Fin 2 → ZMod 11 := fun i => (u.1.1 + 1) i j
        have hfix : u.1.1.mulVec v = v := by
          have hsq : u.1.1 * u.1.1 = 1 := by
            have := congr_arg (fun w : SL2_5_in_SL2_11 => w.1.1) hu
            simpa [sq] using this
          ext i
          have hmul : (u.1.1 * (u.1.1 + 1)) i j = (u.1.1 + 1) i j := by
            rw [Matrix.mul_add, hsq, Matrix.mul_one, add_comm]
          simpa [Matrix.mulVec, dotProduct, v, Matrix.mul_apply] using hmul
        exact hne.1 (hfree v hj u hfix)
      let u1 : SL2_5_in_SL2_11 := (eE.symm (Multiplicative.ofAdd ![1, 0])).1.1.1
      let u2 : SL2_5_in_SL2_11 := (eE.symm (Multiplicative.ofAdd ![0, 1])).1.1.1
      have hu1_sq : u1 ^ 2 = 1 := by
        have h1 : (eE.symm (Multiplicative.ofAdd ![1, 0])) ^ 2 = 1 := by
          apply eE.injective; rw [map_pow, eE.apply_symm_apply, map_one]
          apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_ofAdd, toAdd_one]
          ext i; fin_cases i <;> simp [Pi.smul_apply] <;> rfl
        exact congr_arg (fun z : E => z.1.1.1) h1
      have hu2_sq : u2 ^ 2 = 1 := by
        have h1 : (eE.symm (Multiplicative.ofAdd ![0, 1])) ^ 2 = 1 := by
          apply eE.injective; rw [map_pow, eE.apply_symm_apply, map_one]
          apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_ofAdd, toAdd_one]
          ext i; fin_cases i <;> simp [Pi.smul_apply] <;> rfl
        exact congr_arg (fun z : E => z.1.1.1) h1
      have hu1_ne1 : u1 ≠ 1 := fun h => by
        have : eE.symm (Multiplicative.ofAdd ![1, 0]) = 1 := Subtype.ext (Subtype.ext (Subtype.ext h))
        have h0 := congr_fun (congr_arg (fun z => Multiplicative.toAdd (eE z)) this) 0; simp at h0
      have hu2_ne1 : u2 ≠ 1 := fun h => by
        have : eE.symm (Multiplicative.ofAdd ![0, 1]) = 1 := Subtype.ext (Subtype.ext (Subtype.ext h))
        have h1 := congr_fun (congr_arg (fun z => Multiplicative.toAdd (eE z)) this) 1; simp at h1
      have hu1_eq := (huniq_inv u1 hu1_sq).resolve_left hu1_ne1
      have hu2_eq := (huniq_inv u2 hu2_sq).resolve_left hu2_ne1
      have heq : eE.symm (Multiplicative.ofAdd ![1, 0]) = eE.symm (Multiplicative.ofAdd ![0, 1]) :=
        Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (hu1_eq.trans hu2_eq.symm)))))
      have h0 := congr_fun (congr_arg (fun z => Multiplicative.toAdd (eE z)) heq) 0; simp at h0
    · -- Q ≃* Q_{2^m} (m ≥ 2) is NONABELIAN, contradicting hQ_ab!
      have hcomm := congr_arg eQ (hQ_ab.is_comm.comm (eQ.symm (QuaternionGroup.a 1)) (eQ.symm (QuaternionGroup.xa 0)))
      rw [map_mul, map_mul, eQ.apply_symm_apply, eQ.apply_symm_apply] at hcomm
      have hne : QuaternionGroup.a (1 : ZMod (2 * 2 ^ (m - 1))) * QuaternionGroup.xa 0 ≠
          QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by
        change QuaternionGroup.xa (0 - 1 : ZMod (2 * 2 ^ (m - 1))) ≠ QuaternionGroup.xa (0 + 1)
        intro heq; injection heq with h1
        have h2 : (2 : ZMod (2 * 2 ^ (m - 1))) = 0 := by linear_combination -h1
        have hdvd : 2 * 2 ^ (m - 1) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp h2
        have hge : 4 ≤ 2 * 2 ^ (m - 1) := by
          have : 2 ≤ 2 ^ (m - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          omega
        have := Nat.le_of_dvd (by decide) hdvd; omega
      exact hne hcomm
  · exact (isCyclic_sylow_and_localF_of_not_sq_dvd Nat.prime_three (by rw [hcard120]; decide)).2
  · exact (isCyclic_sylow_and_localF_of_not_sq_dvd Nat.prime_five (by rw [hcard120]; decide)).2

theorem hasPropertyR_SL2_5_in_SL2_11 : HasPropertyR SL2_5_in_SL2_11 :=
  hasPropertyR_of_sylow_table hasConditionF_and_sylow_SL2_5_in_SL2_11.1
    hasConditionF_and_sylow_SL2_5_in_SL2_11.2

theorem hasPropertyR_F11SqSL2_5 : HasPropertyR F11SqSL2_5 := by
  obtain ⟨hH_card, hH_trans, hH_free⟩ := card_and_free_trans_SL2_5_in_SL2_11
  obtain ⟨hHF, hHTab⟩ := hasConditionF_and_sylow_SL2_5_in_SL2_11
  have hcardF11 : Nat.card F11SqSL2_5 = 121 * 120 := by
    let e : F11SqSL2_5 ≃ (Fin 2 → ZMod 11) × SL2_5_in_SL2_11 :=
      { toFun := fun g => (Multiplicative.toAdd g.left, g.right)
        invFun := fun p => ⟨Multiplicative.ofAdd p.1, p.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, hH_card, Nat.card_eq_fintype_card]; simp [ZMod.card]
  have hp_cases : ∀ p : ℕ, p.Prime → p ∣ 121 * 120 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 11 := fun p hp h => by
    rcases hp.dvd_mul.mp h with h1 | h2
    · have : p ∣ 11 := hp.dvd_of_dvd_pow (show p ∣ 11 ^ 2 by exact h1)
      exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp this)))
    · have h120 : 120 = 2 ^ 3 * 3 * 5 := by decide
      rw [h120] at h2
      rcases hp.dvd_mul.mp h2 with h23 | h5
      · rcases hp.dvd_mul.mp h23 with h2' | h3
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2'))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5)))
  have hV_p : IsPGroup 11 (Multiplicative (Fin 2 → ZMod 11)) := by
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact IsPGroup.of_card (n := 2) (by rw [Nat.card_eq_fintype_card]; simp [ZMod.card])
  have hCop11 : ¬ 11 ∣ Nat.card SL2_5_in_SL2_11 := by rw [hH_card]; decide
  -- Apply hasPropertyR_of_sylow_table!
  apply hasPropertyR_of_sylow_table
  · -- 1. HasConditionF F11SqSL2_5!
    rw [hasConditionF_tfae_proved.1]
    intro p hp hdvd x hx_ne1 hx_cop Q
    have : Fact p.Prime := ⟨hp⟩
    rw [hcardF11] at hdvd
    by_cases hp11 : p = 11
    · subst hp11
      -- Any 11'-element x ≠ 1 has x.right ≠ 1 (since inl(V) is an 11-group)!
      -- Wait: if y ∈ Q (11-element) commutes with x, then y.right = 1 (since 11 ∤ 120),
      -- so y = inl v commutes with x = (w, h), meaning h fixes v! Since h ≠ 1 acts freely, v = 0, so Q = ⊥ (cyclic)!
      have hxr_ne1 : x.right ≠ 1 := fun h1 => by
        have hx11 : x ^ 11 = 1 := by
          have : x = SemidirectProduct.inl x.left := SemidirectProduct.ext rfl h1
          rw [this, ← map_pow]
          have h11 : x.left ^ 11 = 1 := by
            apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]; ext i
            simp [nsmul_eq_mul, show (11 : ZMod 11) = 0 from ZMod.natCast_self 11]
          rw [h11, map_one]
        have ho1 : orderOf x = 1 := Nat.dvd_one.mp (hx_cop ▸ Nat.dvd_gcd (dvd_refl (orderOf x)) (orderOf_dvd_of_pow_eq_one hx11))
        exact hx_ne1 (orderOf_eq_one_iff.mp ho1)
      have hQ_sub : Subsingleton Q := by
        constructor; intro a b
        have htriv : ∀ y : Q, y = 1 := fun y => by
          -- y.1.1 is an 11-element, so y.1.1.right = 1!
          have hyr : y.1.1.right = 1 := by
            obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow y
            have hyk : y.1.1.right ^ (11 ^ k) = 1 := by
              have h1 : y.1.1 ^ (11 ^ k) = 1 := by
                have := pow_orderOf_eq_one y; rw [hk] at this
                exact congr_arg (fun w : Subgroup.centralizer ({x} : Set F11SqSL2_5) => w.1) (congr_arg Subtype.val this)
              have := congr_arg SemidirectProduct.rightHom h1; simpa [map_pow] using this
            let _ : Fintype SL2_5_in_SL2_11 := Fintype.ofFinite _
            have hd1 := orderOf_dvd_of_pow_eq_one hyk
            have hd2 : orderOf y.1.1.right ∣ 120 := by rw [← hH_card, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
            have hcop : Nat.Coprime (11 ^ k) 120 := (by decide : Nat.Coprime 11 120).pow_left k
            exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2))
          -- Now y.1.1 = inl v commutes with x = (w, h), so w + h(v) = v + w => h(v) = v => v = 0!
          have hcomm : x * y.1.1 = y.1.1 * x := Subgroup.mem_centralizer_iff.mp y.1.2 x rfl
          have hl := congr_arg (fun z : F11SqSL2_5 => Multiplicative.toAdd z.left) hcomm
          simp only [SemidirectProduct.mul_left, hyr, map_one, MulAut.one_apply, toAdd_mul] at hl
          have hfix : x.right.1.1.mulVec (Multiplicative.toAdd y.1.1.left) = Multiplicative.toAdd y.1.1.left := by
            have h1 : x.right.1.1.mulVec (Multiplicative.toAdd y.1.1.left) =
                Multiplicative.toAdd (sl2_5_vecAction x.right y.1.1.left) := rfl
            rw [h1]; ext i
            have hi := congr_fun hl i; simp only [Pi.add_apply] at hi
            linear_combination hi
          have hv0 : Multiplicative.toAdd y.1.1.left = 0 := by
            by_contra hne0; exact hxr_ne1 (hH_free _ hne0 x.right hfix)
          have hyl : y.1.1.left = 1 := Multiplicative.toAdd.injective (hv0.trans toAdd_one.symm)
          exact Subtype.ext (Subtype.ext (SemidirectProduct.ext hyl hyr))
        exact (htriv a).trans (htriv b).symm
      exact inferInstance
    · -- p ∈ {2, 3, 5}: rightHom is INJECTIVE on Q (since ker rightHom is an 11-group)!
      have hright_inj : Function.Injective (SemidirectProduct.rightHom.comp
          ((Subgroup.centralizer ({x} : Set F11SqSL2_5)).subtype.comp (Q : Subgroup _).subtype)) := by
        rw [injective_iff_map_eq_one]; intro y hy
        have hyr : y.1.1.right = 1 := hy
        have hy11 : y.1.1 ^ 11 = 1 := by
          have : y.1.1 = SemidirectProduct.inl y.1.1.left := SemidirectProduct.ext rfl hyr
          rw [this, ← map_pow]
          have h11 : y.1.1.left ^ 11 = 1 := by
            apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]; ext i
            simp [nsmul_eq_mul, show (11 : ZMod 11) = 0 from ZMod.natCast_self 11]
          rw [h11, map_one]
        obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow y
        have hyk : orderOf y.1.1 ∣ p ^ k := by
          have h1 : y.1.1 ^ (p ^ k) = 1 := by
            have := pow_orderOf_eq_one y; rw [hk] at this
            exact congr_arg (fun w : Subgroup.centralizer ({x} : Set F11SqSL2_5) => w.1) (congr_arg Subtype.val this)
          exact orderOf_dvd_of_pow_eq_one h1
        have hcop : Nat.Coprime (p ^ k) 11 := ((Nat.coprime_primes hp (by decide)).mpr hp11).pow_left k
        have ho1 : orderOf y.1.1 = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hyk (orderOf_dvd_of_pow_eq_one hy11))
        exact Subtype.ext (Subtype.ext (orderOf_eq_one_iff.mp ho1))
      by_cases hxr : x.right = 1
      · -- x = inl v (v ≠ 0): any y commuting with x has y.right fixing v, hence y.right = 1, so Q = ⊥!
        have hv_ne0 : Multiplicative.toAdd x.left ≠ 0 := fun h0 =>
          hx_ne1 (SemidirectProduct.ext (Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)) hxr)
        have hQ_sub : Subsingleton Q := by
          constructor; intro a b
          have htriv : ∀ y : Q, y = 1 := fun y => hright_inj (by
            have hcomm : x * y.1.1 = y.1.1 * x := Subgroup.mem_centralizer_iff.mp y.1.2 x rfl
            have hl := congr_arg (fun z : F11SqSL2_5 => Multiplicative.toAdd z.left) hcomm
            simp only [SemidirectProduct.mul_left, hxr, map_one, MulAut.one_apply, toAdd_mul] at hl
            have hfix : y.1.1.right.1.1.mulVec (Multiplicative.toAdd x.left) = Multiplicative.toAdd x.left := by
              have h1 : y.1.1.right.1.1.mulVec (Multiplicative.toAdd x.left) =
                  Multiplicative.toAdd (sl2_5_vecAction y.1.1.right x.left) := rfl
              rw [h1]; ext i
              have hi := congr_fun hl i; simp only [Pi.add_apply] at hi
              linear_combination -hi
            exact hH_free _ hv_ne0 y.1.1.right hfix)
          exact (htriv a).trans (htriv b).symm
        exact inferInstance
      · -- x.right ≠ 1: rightHom embeds Q into Sylow p (C_H(x.right)), cyclic by hHF!
        have hp_dvd_H : p ∣ Nat.card SL2_5_in_SL2_11 := by
          rw [hH_card]; rcases hp_cases p hp hdvd with rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl hp11
        have hlocH := hasConditionF_tfae_proved.1.mp hHF p hp hp_dvd_H
        have hxr_cop : Nat.Coprime (orderOf x.right) p := hx_cop.coprime_dvd_left (orderOf_map_dvd SemidirectProduct.rightHom x)
        let emb : Q →* Subgroup.centralizer ({x.right} : Set SL2_5_in_SL2_11) :=
          { toFun := fun y => ⟨y.1.1.right, Subgroup.mem_centralizer_iff.mpr fun w hw => by
              rw [Set.mem_singleton_iff] at hw; subst hw
              exact congr_arg SemidirectProduct.right (Subgroup.mem_centralizer_iff.mp y.1.2 x rfl)⟩
            map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
        have hemb_inj : Function.Injective emb := fun a b h => hright_inj (congr_arg Subtype.val h)
        have himg_p : IsPGroup p emb.range := Q.isPGroup'.of_surjective emb.rangeRestrict emb.rangeRestrict_surjective
        obtain ⟨QH, hQH⟩ := himg_p.exists_le_sylow
        have hQH_cyc : IsCyclic QH := hlocH x.right hxr hxr_cop QH
        have hImg_cyc : IsCyclic emb.range := by
          let f : emb.range →* QH := { toFun := fun a => ⟨a.1, hQH a.2⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
          have hf_inj : Function.Injective f := fun a b h => Subtype.ext (congr_arg (Subtype.val : QH → _) h)
          let e := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
          exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
        let eImg : Q ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict
          ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
        exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective
  · -- 2. InSolvableSylowTable p P for every p ∣ |F11SqSL2_5|!
    intro p hp hdvd P
    have : Fact p.Prime := ⟨hp⟩
    rw [hcardF11] at hdvd
    by_cases hp11 : p = 11
    · subst hp11
      -- Sylow 11 is Pin = inl.range ≃* C_11^2, and SL2_5_in_SL2_11 acts transitively on dual \ {1} -> punctured-line stable!
      let Psub : Subgroup F11SqSL2_5 := SemidirectProduct.inl.range
      let eP : Multiplicative (Fin 2 → ZMod 11) ≃* Psub :=
        MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
          ⟨fun a b h => SemidirectProduct.inl_injective (congr_arg Subtype.val h),
            SemidirectProduct.inl.rangeRestrict_surjective⟩
      have hPsub_p : IsPGroup 11 Psub := hV_p.of_surjective eP.toMonoidHom eP.surjective
      have hP11_card : pPart 11 (121 * 120) = 121 := by
        unfold pPart; rw [show (121 : ℕ) = 11 ^ 2 by decide, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 120), add_zero]
      have hPsub_card : Nat.card Psub = pPart 11 (Nat.card F11SqSL2_5) := by
        rw [← Nat.card_congr eP.toEquiv, hcardF11, hP11_card, Nat.card_eq_fintype_card]; simp [ZMod.card]
      obtain ⟨P0, hP0_eq⟩ : ∃ P0 : Sylow 11 F11SqSL2_5, (P0 : Subgroup F11SqSL2_5) = Psub :=
        ⟨sylowOfCardEqPPart Psub hPsub_p hPsub_card, rfl⟩
      apply inSolvableSylowTable_of_sylow (P₁ := P0)
      let eP0 : Multiplicative (Fin 2 → ZMod 11) ≃* P0 := eP.trans (MulEquiv.subgroupCongr hP0_eq.symm)
      refine Or.inr (Or.inl ⟨⟨eP0.symm⟩, ?_⟩)
      -- Prove ActionPuncturedLineStable 11 (normalizerConjAction P0):
      -- Even stronger: for ANY μ ≠ 1 in LinearChar P0, H-orbit of μ has size 120 = |LinearChar P0 \ {1}| (transitive)!
      intro μ hμ k
      -- Since SL2_5_in_SL2_11 acts freely on P0 \ {1}, it also acts freely on LinearChar P0 \ {1}?!
      -- Wait: if h ∈ SL2_5_in_SL2_11 fixes μ ≠ 1, then μ((h - I) v) = 1 for all v!
      -- Since h ≠ 1 acts freely on 𝔽_11^2 \ {0}, (h - I) is INVERTIBLE (ker(h - I) = 0!), so (h - I)(𝔽_11^2) = 𝔽_11^2,
      -- hence μ = 1, contradiction!!
      -- Therefore the orbit of μ under inr(SL2_5_in_SL2_11) has size 120 = |LinearChar P0 \ {1}|, hence hits μ^k!!
      have hinr_norm : ∀ h : SL2_5_in_SL2_11, SemidirectProduct.inr h ∈ Subgroup.normalizer ((P0 : Subgroup F11SqSL2_5) : Set F11SqSL2_5) := by
        intro h; rw [Subgroup.mem_normalizer_iff]; intro z; rw [hP0_eq]
        constructor
        · rintro ⟨a, rfl⟩; refine ⟨sl2_5_vecAction h a, ?_⟩; ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
            SemidirectProduct.inv_left, SemidirectProduct.inv_right]
        · rintro ⟨b, hb⟩; refine ⟨sl2_5_vecAction h⁻¹ b, ?_⟩
          have hz : z = (SemidirectProduct.inr h)⁻¹ * SemidirectProduct.inl b * SemidirectProduct.inr h := by
            calc z = (SemidirectProduct.inr h)⁻¹ * (SemidirectProduct.inr h * z * (SemidirectProduct.inr h)⁻¹) * SemidirectProduct.inr h := by group
              _ = _ := by rw [← hb]
          rw [hz]; ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
            SemidirectProduct.inv_left, SemidirectProduct.inv_right]
      let orbMap : SL2_5_in_SL2_11 → {ν : LinearChar P0 // ν ≠ 1} := fun h =>
        ⟨μ.comp (normalizerConjAction (P0 : Subgroup F11SqSL2_5) ⟨SemidirectProduct.inr h, hinr_norm h⟩).toMonoidHom, fun h1 => hμ (by
          apply MonoidHom.ext; intro x
          have h2 := DFunLike.congr_fun h1 (normalizerConjAction (P0 : Subgroup F11SqSL2_5) ⟨SemidirectProduct.inr h, hinr_norm h⟩⁻¹ x)
          simpa using h2)⟩
      have horb_inj : Function.Injective orbMap := fun h₁ h₂ hh => by
        let h := h₁ * h₂⁻¹
        suffices hh1 : h = 1 by exact eq_of_mul_inv_eq_one hh1
        by_contra hne
        -- Show (h.1.1 - 1) is invertible on Fin 2 → ZMod 11 (since ker = 0 by hH_free)!
        let L : (Fin 2 → ZMod 11) →ₗ[ZMod 11] (Fin 2 → ZMod 11) := Matrix.toLin' (h.1.1 - 1)
        have hL_inj : Function.Injective L := by
          intro v₁ v₂ hv
          have hsub : L (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
          have hfix : h.1.1.mulVec (v₁ - v₂) = v₁ - v₂ := by
            change (h.1.1 - 1).mulVec (v₁ - v₂) = 0 at hsub
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub; exact hsub
          by_contra hvne
          exact hne (hH_free (v₁ - v₂) (sub_ne_zero.mpr hvne) h hfix)
        have hL_bij := bijective_of_injective_of_card_eq hL_inj rfl
        apply hμ; apply MonoidHom.ext; intro x
        obtain ⟨v, hv⟩ := hL_bij.2 (Multiplicative.toAdd (eP0.symm x))
        have hx_eq : x = eP0 (sl2_5_vecAction h (Multiplicative.ofAdd v)) * (eP0 (Multiplicative.ofAdd v))⁻¹ := by
          apply eP0.symm.injective; rw [map_mul, map_inv, eP0.symm_apply_apply, eP0.symm_apply_apply]
          apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_inv, toAdd_ofAdd]
          change Multiplicative.toAdd (eP0.symm x) = h.1.1.mulVec v + -v
          rw [← hv]; change (h.1.1 - 1).mulVec v = _; rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_add_neg]
        have hfix_μ : ∀ y : P0, μ (normalizerConjAction (P0 : Subgroup F11SqSL2_5) ⟨SemidirectProduct.inr h, hinr_norm h⟩ y) = μ y := fun y => by
          have h_eq := DFunLike.congr_fun (congr_arg Subtype.val hh)
            (normalizerConjAction (P0 : Subgroup F11SqSL2_5) ⟨SemidirectProduct.inr h₂⁻¹, hinr_norm h₂⁻¹⟩ y)
          have hcomp : ∀ (a b : SL2_5_in_SL2_11) (z : P0),
              normalizerConjAction (P0 : Subgroup F11SqSL2_5) ⟨SemidirectProduct.inr a, hinr_norm a⟩
                (normalizerConjAction (P0 : Subgroup F11SqSL2_5) ⟨SemidirectProduct.inr b, hinr_norm b⟩ z) =
              normalizerConjAction (P0 : Subgroup F11SqSL2_5) ⟨SemidirectProduct.inr (a * b), hinr_norm (a * b)⟩ z := fun a b z => by
            apply Subtype.ext; change SemidirectProduct.inr a * (SemidirectProduct.inr b * z.1 * (SemidirectProduct.inr b)⁻¹) * (SemidirectProduct.inr a)⁻¹ =
              SemidirectProduct.inr (a * b) * z.1 * (SemidirectProduct.inr (a * b))⁻¹
            rw [map_mul]; group
          change μ (normalizerConjAction _ ⟨SemidirectProduct.inr h₁, _⟩ (normalizerConjAction _ ⟨SemidirectProduct.inr h₂⁻¹, _⟩ y)) =
            μ (normalizerConjAction _ ⟨SemidirectProduct.inr h₂, _⟩ (normalizerConjAction _ ⟨SemidirectProduct.inr h₂⁻¹, _⟩ y)) at h_eq
          rw [hcomp, hcomp, mul_inv_cancel] at h_eq
          have hone : normalizerConjAction (P0 : Subgroup F11SqSL2_5) ⟨SemidirectProduct.inr 1, hinr_norm 1⟩ y = y := by
            apply Subtype.ext; change SemidirectProduct.inr 1 * y.1 * (SemidirectProduct.inr 1)⁻¹ = y.1; simp
          rw [hone] at h_eq; exact h_eq
        have hact_v : eP0 (sl2_5_vecAction h (Multiplicative.ofAdd v)) =
            normalizerConjAction (P0 : Subgroup F11SqSL2_5) ⟨SemidirectProduct.inr h, hinr_norm h⟩ (eP0 (Multiplicative.ofAdd v)) := by
          apply Subtype.ext; change SemidirectProduct.inl (sl2_5_vecAction h (Multiplicative.ofAdd v)) =
            SemidirectProduct.inr h * SemidirectProduct.inl (Multiplicative.ofAdd v) * (SemidirectProduct.inr h)⁻¹
          ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
            SemidirectProduct.inv_left, SemidirectProduct.inv_right]
        rw [hx_eq, map_mul, map_inv, hact_v, hfix_μ, mul_inv_cancel]; rfl
      -- Compute |LinearChar P0| = 121 (so |{ν ≠ 1}| = 120 = |SL2_5_in_SL2_11|!), hence orbMap is SURJECTIVE!
      have hcard_NZ : Nat.card {ν : LinearChar P0 // ν ≠ 1} = 120 := by
        -- LinearChar P0 ≃ (Fin 2 → ZMod 11) via ζ_11!
        let ζ11 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 11)
        let ζ11u : ℂˣ := Units.mk0 ζ11 (Complex.exp_ne_zero _)
        have hζ11_pow : ζ11 ^ 11 = 1 := by
          dsimp only [ζ11]; rw [← Complex.exp_nat_mul]; push_cast
          rw [show (11 : ℂ) * (2 * ↑Real.pi * Complex.I / 11) = 2 * ↑Real.pi * Complex.I by ring]
          exact Complex.exp_two_pi_mul_I
        have hζ11u_pow : ζ11u ^ 11 = 1 := Units.ext (by simpa [ζ11u] using hζ11_pow)
        have hζ11_ne1 : ζ11 ≠ 1 := by
          intro h; have him := congr_arg Complex.im h; dsimp only [ζ11] at him
          rw [show (2 * ↑Real.pi * Complex.I / 11 : ℂ) = ↑(2 * Real.pi / 11 : ℝ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
          have hpos : 0 < Real.sin (2 * Real.pi / 11) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
            (by linarith [Real.pi_pos])
          linarith
        have hζ11u_ord : orderOf ζ11u = 11 :=
          orderOf_eq_prime hζ11u_pow (fun h => hζ11_ne1 (congr_arg Units.val h))
        let toC : (Fin 2 → ZMod 11) → LinearChar P0 := fun u =>
          { toFun := fun x => ζ11u ^ (u 0 * Multiplicative.toAdd (eP0.symm x) 0 + u 1 * Multiplicative.toAdd (eP0.symm x) 1).val
            map_one' := by simp
            map_mul' := fun a b => by
              simp only [map_mul, toAdd_mul, Pi.add_apply, mul_add]
              rw [show u 0 * Multiplicative.toAdd (eP0.symm a) 0 + u 0 * Multiplicative.toAdd (eP0.symm b) 0 +
                  (u 1 * Multiplicative.toAdd (eP0.symm a) 1 + u 1 * Multiplicative.toAdd (eP0.symm b) 1) =
                  (u 0 * Multiplicative.toAdd (eP0.symm a) 0 + u 1 * Multiplicative.toAdd (eP0.symm a) 1) +
                  (u 0 * Multiplicative.toAdd (eP0.symm b) 0 + u 1 * Multiplicative.toAdd (eP0.symm b) 1) by ring]
              rw [ZMod.val_add, ← pow_add]
              have hmod := Nat.div_add_mod ((u 0 * Multiplicative.toAdd (eP0.symm a) 0 + u 1 * Multiplicative.toAdd (eP0.symm a) 1).val +
                (u 0 * Multiplicative.toAdd (eP0.symm b) 0 + u 1 * Multiplicative.toAdd (eP0.symm b) 1).val) 11
              conv_rhs => rw [← hmod, pow_add, pow_mul, hζ11u_pow, one_pow, one_mul] }
        have htoC_inj : Function.Injective toC := fun u₁ u₂ h => by
          ext j; fin_cases j
          · have hv := DFunLike.congr_fun h (eP0 (Multiplicative.ofAdd ![1, 0]))
            simp only [toC, MonoidHom.coe_mk, OneHom.coe_mk, eP0.symm_apply_apply, toAdd_ofAdd,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_one, mul_zero, add_zero] at hv
            have hmod := pow_eq_pow_iff_modEq.mp hv
            rw [hζ11u_ord, Nat.ModEq, Nat.mod_eq_of_lt (u₁ 0).val_lt, Nat.mod_eq_of_lt (u₂ 0).val_lt] at hmod
            exact ZMod.val_injective 11 hmod
          · have hv := DFunLike.congr_fun h (eP0 (Multiplicative.ofAdd ![0, 1]))
            simp only [toC, MonoidHom.coe_mk, OneHom.coe_mk, eP0.symm_apply_apply, toAdd_ofAdd,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_one, mul_zero, zero_add] at hv
            have hmod := pow_eq_pow_iff_modEq.mp hv
            rw [hζ11u_ord, Nat.ModEq, Nat.mod_eq_of_lt (u₁ 1).val_lt, Nat.mod_eq_of_lt (u₂ 1).val_lt] at hmod
            exact ZMod.val_injective 11 hmod
        -- Since LinearChar P0 has card ≤ 121 (every character is determined by its values on 2 generators, each an 11th root of unity!),
        -- Wait: we only need Nat.card {ν : LinearChar P0 // ν ≠ 1} ≤ 120 (which combined with orbMap injective of size 120 gives = 120)!
        have hcard_LC_le : Finite (LinearChar P0) ∧ Nat.card (LinearChar P0) ≤ 121 := by
          let R11 := {z : ℂˣ // z ^ 11 = 1}
          have hR11_card : Nat.card R11 = 11 := by
            let f : Fin 11 → R11 := fun i => ⟨ζ11u ^ i.val, by rw [← pow_mul, mul_comm, pow_mul, hζ11u_pow, one_pow]⟩
            have hf_inj : Function.Injective f := fun a b hab => by
              have hmod := pow_eq_pow_iff_modEq.mp (congr_arg Subtype.val hab)
              rw [hζ11u_ord, Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
              exact Fin.ext hmod
            have hf_surj : Function.Surjective f := fun ⟨z, hz⟩ => by
              -- z is a root of X^11 - 1 = ∏_{i : Fin 11} (X - ζ11^i) in ℂ!
              have hroots : ∀ (w : ℂ), w ^ 11 = 1 → ∃ i : Fin 11, w = ζ11 ^ i.val := by
                intro w hw
                let poly : Polynomial ℂ := Polynomial.X ^ 11 - Polynomial.C 1
                have hdeg : poly.natDegree = 11 := Polynomial.natDegree_X_pow_sub_C
                have hne0 : poly ≠ 0 := by
                  intro h0; have := congr_arg (Polynomial.eval 0) h0; simp [poly] at this
                let S11 : Finset ℂ := Finset.univ.image (fun i : Fin 11 => ζ11 ^ i.val)
                have hS11_card : S11.card = 11 := by
                  rw [Finset.card_image_of_injective _ (fun a b hab => hf_inj (Subtype.ext (Units.ext (by simpa [f, ζ11u] using hab)))),
                    Finset.card_univ, Fintype.card_fin]
                have hS11_sub : S11 ⊆ poly.roots.toFinset := by
                  intro r hr; rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot]
                  rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
                  simp only [poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
                  rw [← pow_mul, mul_comm, pow_mul, hζ11_pow, one_pow, sub_self]
                have hle_roots : poly.roots.toFinset.card ≤ 11 :=
                  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' poly).trans (le_of_eq hdeg))
                have hEq : S11 = poly.roots.toFinset := Finset.eq_of_subset_of_card_le hS11_sub (by omega)
                have hw_in : w ∈ S11 := by
                  rw [hEq, Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot]
                  simp [poly, hw]
                rcases Finset.mem_image.mp hw_in with ⟨i, _, hi⟩
                exact ⟨i, hi.symm⟩
              obtain ⟨i, hi⟩ := hroots z (congr_arg Units.val hz)
              exact ⟨i, Subtype.ext (Units.ext (by simpa [f, ζ11u] using hi.symm))⟩
            rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_eq_fintype_card, Fintype.card_fin]
          have hP0_11 : ∀ v : Fin 2 → ZMod 11, (eP0 (Multiplicative.ofAdd v)) ^ 11 = 1 := fun v => by
            apply eP0.symm.injective; rw [map_pow, eP0.symm_apply_apply, map_one]
            apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_ofAdd, toAdd_one]
            ext i; simp [nsmul_eq_mul, show (11 : ZMod 11) = 0 from ZMod.natCast_self 11]
          let ev : LinearChar P0 → R11 × R11 := fun ν =>
            (⟨ν (eP0 (Multiplicative.ofAdd ![1, 0])), by rw [← map_pow, hP0_11, map_one]⟩,
             ⟨ν (eP0 (Multiplicative.ofAdd ![0, 1])), by rw [← map_pow, hP0_11, map_one]⟩)
          have hev_inj : Function.Injective ev := fun ν₁ ν₂ h => by
            have h0 : ν₁ (eP0 (Multiplicative.ofAdd ![1, 0])) = ν₂ (eP0 (Multiplicative.ofAdd ![1, 0])) :=
              congr_arg Subtype.val (congr_arg Prod.fst h)
            have h1 : ν₁ (eP0 (Multiplicative.ofAdd ![0, 1])) = ν₂ (eP0 (Multiplicative.ofAdd ![0, 1])) :=
              congr_arg Subtype.val (congr_arg Prod.snd h)
            apply MonoidHom.ext; intro x
            let v := Multiplicative.toAdd (eP0.symm x)
            have hx : x = (eP0 (Multiplicative.ofAdd ![1, 0])) ^ (v 0).val *
                (eP0 (Multiplicative.ofAdd ![0, 1])) ^ (v 1).val := by
              apply eP0.symm.injective; simp only [map_mul, map_pow, eP0.symm_apply_apply]
              apply Multiplicative.toAdd.injective; simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd]
              ext i; fin_cases i <;> simp [v, nsmul_eq_mul, ZMod.natCast_zmod_val]
            rw [hx, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, h0, h1]
          have : Finite R11 := Nat.finite_of_card_ne_zero (by omega)
          have hfin_LC : Finite (LinearChar P0) := Finite.of_injective ev hev_inj
          have hle := Nat.card_le_card_of_injective ev hev_inj
          rw [Nat.card_prod, hR11_card] at hle; exact ⟨hfin_LC, hle⟩
        have hNZ_le : Nat.card {ν : LinearChar P0 // ν ≠ 1} ≤ 120 := by
          have : Finite (LinearChar P0) := hcard_LC_le.1
          let _ : Fintype (LinearChar P0) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card]
          have h1 := Fintype.card_subtype_compl (fun ν : LinearChar P0 => ν = 1)
          rw [Fintype.card_subtype_eq] at h1
          have h1' : Fintype.card {ν : LinearChar P0 // ν ≠ 1} = Fintype.card (LinearChar P0) - 1 := h1
          have h2 : Fintype.card (LinearChar P0) ≤ 121 := by
            rw [← Nat.card_eq_fintype_card]; exact hcard_LC_le.2
          omega
        have hNZ_ge : 120 ≤ Nat.card {ν : LinearChar P0 // ν ≠ 1} :=
          hH_card ▸ Nat.card_le_card_of_injective orbMap horb_inj
        omega
      have horb_bij := bijective_of_injective_of_card_eq horb_inj (hH_card.trans hcard_NZ.symm)
      let μk : LinearChar P0 :=
        { toFun := fun x => (μ x) ^ k.val.val
          map_one' := by simp
          map_mul' := fun a b => by rw [map_mul, mul_pow] }
      have hμk_ne1 : μk ≠ 1 := fun h1 => hμ (by
        apply MonoidHom.ext; intro x
        have hx11 : (μ x) ^ 11 = 1 := by
          rw [← map_pow]; convert map_one μ
          apply eP0.symm.injective; rw [map_pow, map_one]; apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one]; ext i; simp [nsmul_eq_mul, show (11 : ZMod 11) = 0 from ZMod.natCast_self 11]
        have hxk : (μ x) ^ k.val.val = 1 := DFunLike.congr_fun h1 x
        have hcop : Nat.Coprime k.val.val 11 := by
          have hne0 : k.val ≠ 0 := Units.ne_zero k
          have hlt : k.val.val < 11 := k.val.val_lt
          have hpos : 0 < k.val.val := Nat.pos_of_ne_zero fun h0 => hne0 ((ZMod.val_eq_zero _).mp h0)
          exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr (fun hd => absurd (Nat.le_of_dvd hpos hd) (by omega)) |>.symm
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hxk) (orderOf_dvd_of_pow_eq_one hx11))))
      obtain ⟨h, hh⟩ := horb_bij.2 ⟨μk, hμk_ne1⟩
      refine ⟨⟨SemidirectProduct.inr h, hinr_norm h⟩, funext fun x => ?_⟩
      exact DFunLike.congr_fun (congr_arg Subtype.val hh) x
    · -- p ∈ {2, 3, 5}: transfer InSolvableSylowTable from SL2_5_in_SL2_11 via inr!
      have hp_dvd_H : p ∣ Nat.card SL2_5_in_SL2_11 := by
        rw [hH_card]; rcases hp_cases p hp hdvd with rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl hp11
      obtain ⟨QH⟩ := (inferInstance : Nonempty (Sylow p SL2_5_in_SL2_11))
      let Q0_sub : Subgroup F11SqSL2_5 := (QH : Subgroup SL2_5_in_SL2_11).map SemidirectProduct.inr
      let eQ_sub : QH ≃* Q0_sub := Subgroup.equivMapOfInjective (H := (QH : Subgroup SL2_5_in_SL2_11)) SemidirectProduct.inr SemidirectProduct.inr_injective
      have hQ0_p : IsPGroup p Q0_sub := QH.isPGroup'.of_surjective eQ_sub.toMonoidHom eQ_sub.surjective
      have hQ0_card : Nat.card Q0_sub = pPart p (Nat.card F11SqSL2_5) := by
        rw [← Nat.card_congr eQ_sub.toEquiv]
        have h1 := QH.card_eq_multiplicity; change Nat.card QH = pPart p (Nat.card SL2_5_in_SL2_11) at h1
        rw [h1, hcardF11, hH_card]; unfold pPart
        rw [show (121 : ℕ) = 11 ^ 2 by decide, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_of_ne hp11, zero_add]
      obtain ⟨Q0, hQ0_eq⟩ : ∃ Q0 : Sylow p F11SqSL2_5, (Q0 : Subgroup F11SqSL2_5) = Q0_sub :=
        ⟨sylowOfCardEqPPart Q0_sub hQ0_p hQ0_card, rfl⟩
      apply inSolvableSylowTable_of_sylow (P₁ := Q0)
      let eQ : QH ≃* Q0 := eQ_sub.trans (MulEquiv.subgroupCongr hQ0_eq.symm)
      refine (inTableForAction_iff_of_equiv eQ ?_ ?_).mp (hHTab p hp hp_dvd_H QH)
      · intro nH
        have hn_norm : SemidirectProduct.inr nH.1 ∈ Subgroup.normalizer ((Q0 : Subgroup F11SqSL2_5) : Set F11SqSL2_5) := by
          rw [Subgroup.mem_normalizer_iff]; intro z; rw [hQ0_eq, Subgroup.mem_map, Subgroup.mem_map]
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ⟨nH.1 * a * nH.1⁻¹, (Subgroup.mem_normalizer_iff.mp nH.2 a).mp ha, by simp [map_mul, map_inv]⟩
          · rintro ⟨b, hb, hbz⟩
            have hz_eq : z = SemidirectProduct.inr (nH.1⁻¹ * b * nH.1) := by
              calc z = (SemidirectProduct.inr nH.1)⁻¹ * (SemidirectProduct.inr nH.1 * z * (SemidirectProduct.inr nH.1)⁻¹) * SemidirectProduct.inr nH.1 := by group
                _ = (SemidirectProduct.inr nH.1)⁻¹ * SemidirectProduct.inr b * SemidirectProduct.inr nH.1 := by rw [← hbz]
                _ = SemidirectProduct.inr (nH.1⁻¹ * b * nH.1) := by simp [map_mul, map_inv]
            have hmem : nH.1⁻¹ * b * nH.1 ∈ (QH : Subgroup SL2_5_in_SL2_11) :=
              (Subgroup.mem_normalizer_iff.mp nH.2 _).mpr (by
                have heq : nH.1 * (nH.1⁻¹ * b * nH.1) * nH.1⁻¹ = b := by
                  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_assoc, mul_inv_cancel, mul_one]
                rw [heq]; exact hb)
            exact ⟨nH.1⁻¹ * b * nH.1, hmem, hz_eq.symm⟩
        refine ⟨⟨SemidirectProduct.inr nH.1, hn_norm⟩, fun a => Subtype.ext (by
          change SemidirectProduct.inr (nH.1 * a.1 * nH.1⁻¹) =
            SemidirectProduct.inr nH.1 * SemidirectProduct.inr a.1 * (SemidirectProduct.inr nH.1)⁻¹
          simp [map_mul, map_inv])⟩
      · intro g
        have hQ0_mem : ∀ x : F11SqSL2_5, x ∈ (Q0 : Subgroup F11SqSL2_5) ↔ x ∈ Q0_sub := fun x => by
          rw [hQ0_eq]
        have hg_norm : g.1.right ∈ Subgroup.normalizer ((QH : Subgroup SL2_5_in_SL2_11) : Set SL2_5_in_SL2_11) := by
          rw [Subgroup.mem_normalizer_iff]; intro a
          have h1 := Subgroup.mem_normalizer_iff.mp g.2 (SemidirectProduct.inr a)
          rw [hQ0_mem, hQ0_mem] at h1
          rw [Subgroup.mem_map, Subgroup.mem_map] at h1
          constructor
          · intro ha; obtain ⟨b, hb, hba⟩ := h1.mp ⟨a, ha, rfl⟩
            have hreq : b = g.1.right * a * g.1.right⁻¹ := by
              have := congr_arg SemidirectProduct.right hba
              simpa [SemidirectProduct.mul_right, SemidirectProduct.inv_right] using this
            exact hreq ▸ hb
          · intro ha
            have hb : SemidirectProduct.inr (g.1.right * a * g.1.right⁻¹) ∈ (Q0 : Subgroup F11SqSL2_5) :=
              (hQ0_mem _).mpr ⟨g.1.right * a * g.1.right⁻¹, ha, rfl⟩
            have h2 := (Subgroup.mem_normalizer_iff.mp (inv_mem g.2) _).mp hb
            rw [hQ0_mem] at h2
            rcases h2 with ⟨c, _, hce⟩
            have hca : c = a := by
              have := congr_arg SemidirectProduct.right hce
              simpa [SemidirectProduct.mul_right, SemidirectProduct.inv_right, mul_assoc] using this
            rw [hca] at hce
            have h3 : g.1 * SemidirectProduct.inr a * g.1⁻¹ = SemidirectProduct.inr (g.1.right * a * g.1.right⁻¹) := by
              calc g.1 * SemidirectProduct.inr a * g.1⁻¹
                  = g.1 * (g.1⁻¹ * SemidirectProduct.inr (g.1.right * a * g.1.right⁻¹) * g.1⁻¹⁻¹) * g.1⁻¹ := by rw [← hce]
                _ = SemidirectProduct.inr (g.1.right * a * g.1.right⁻¹) := by group
            rcases h1.mpr (by rw [h3]; exact ⟨g.1.right * a * g.1.right⁻¹, ha, rfl⟩) with ⟨c', hc', hc'a⟩
            exact (SemidirectProduct.inr_injective hc'a) ▸ hc'
        refine ⟨⟨g.1.right, hg_norm⟩, fun a => Subtype.ext (by
          change SemidirectProduct.inr (g.1.right * a.1 * g.1.right⁻¹) = g.1 * SemidirectProduct.inr a.1 * g.1⁻¹
          have hmem : g.1 * SemidirectProduct.inr a.1 * g.1⁻¹ ∈ (Q0 : Subgroup F11SqSL2_5) :=
            (Subgroup.mem_normalizer_iff.mp g.2 (SemidirectProduct.inr a.1)).mp ((hQ0_mem _).mpr ⟨a.1, a.2, rfl⟩)
          rw [hQ0_mem] at hmem
          rcases hmem with ⟨b, _, hb⟩
          have hbr : b = g.1.right * a.1 * g.1.right⁻¹ := by
            have := congr_arg SemidirectProduct.right hb
            simpa [SemidirectProduct.mul_right, SemidirectProduct.inv_right] using this
          rw [← hbr, hb])⟩

end ConcreteF11

/-! ## Section 2: Necessity and Complete Proof of Proposition 5.4 -/

section Prop54Necessity

private def sl2_5_q8_i : SL(2, ZMod 5) := ⟨Matrix.of ![![2, 0], ![0, 3]], by decide⟩
private def sl2_5_q8_j : SL(2, ZMod 5) := ⟨Matrix.of ![![0, 4], ![1, 0]], by decide⟩

private lemma sl2_5_contains_Q8 :
    ∃ Q : Subgroup (SL(2, ZMod 5)), Nonempty (Q ≃* QuaternionGroup 2) := by
  let φ : QuaternionGroup 2 →* SL(2, ZMod 5) :=
    { toFun := fun x => match x with
        | QuaternionGroup.a k => sl2_5_q8_i ^ k.val
        | QuaternionGroup.xa k => sl2_5_q8_j * sl2_5_q8_i ^ k.val
      map_one' := by change sl2_5_q8_i ^ (0 : ZMod 4).val = 1; decide
      map_mul' := fun x y => by
        cases x with
        | a k =>
          cases y with
          | a l => fin_cases k <;> fin_cases l <;> apply Subtype.ext <;> decide
          | xa l => fin_cases k <;> fin_cases l <;> apply Subtype.ext <;> decide
        | xa k =>
          cases y with
          | a l => fin_cases k <;> fin_cases l <;> apply Subtype.ext <;> decide
          | xa l => fin_cases k <;> fin_cases l <;> apply Subtype.ext <;> decide }
  have hφ_inj : Function.Injective φ := by
    have hval_ne : ∀ x y : QuaternionGroup 2, x ≠ y → (φ x).1 ≠ (φ y).1 := fun x y hxy => by
      cases x with
      | a k =>
        cases y with
        | a l => fin_cases k <;> fin_cases l <;> first | exact absurd rfl hxy | decide
        | xa l => fin_cases k <;> fin_cases l <;> decide
      | xa k =>
        cases y with
        | a l => fin_cases k <;> fin_cases l <;> decide
        | xa l => fin_cases k <;> fin_cases l <;> first | exact absurd rfl hxy | decide
    intro x y h; by_contra hne; exact hval_ne x y hne (congr_arg Subtype.val h)
  exact ⟨φ.range, ⟨(MulEquiv.ofBijective φ.rangeRestrict ⟨fun a b h => hφ_inj (congr_arg Subtype.val h), φ.rangeRestrict_surjective⟩).symm⟩⟩

private lemma sl2_5_card : Nat.card (SL(2, ZMod 5)) = 120 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using card_SL2_zmod 5

private lemma sl2_5_center_card : Nat.card (Subgroup.center (SL(2, ZMod 5))) = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ∀ A : SL(2, ZMod 5), A ∈ Subgroup.center (SL(2, ZMod 5)) ↔ A = 1 ∨ A = -1 := fun A => by
    constructor
    · intro hA
      rw [Subgroup.mem_center_iff] at hA
      let E01 : SL(2, ZMod 5) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
      let E10 : SL(2, ZMod 5) := ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; simp⟩
      have h1 : E01.1 * A.1 = A.1 * E01.1 := congr_arg Subtype.val (hA E01)
      have h2 : E10.1 * A.1 = A.1 * E10.1 := congr_arg Subtype.val (hA E10)
      have h10 : A.1 1 0 = 0 := by
        have := congr_fun (congr_fun h1 0) 0; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
      have h01 : A.1 0 1 = 0 := by
        have := congr_fun (congr_fun h2 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
      have hdiag : A.1 0 0 = A.1 1 1 := by
        have := congr_fun (congr_fun h1 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two, h10] at this; linear_combination -this
      have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by have := A.2; rwa [Matrix.det_fin_two] at this
      rw [h01, h10, ← hdiag] at hdet
      have hc2 : (A.1 0 0) ^ 2 = 1 := by linear_combination hdet
      rcases sq_eq_one_iff.mp hc2 with hc1 | hcm1
      · left; apply Subtype.ext; ext i j
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hj : j = 0 ∨ j = 1 := by fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [h01, h10, ← hdiag, hc1]
      · right; apply Subtype.ext; ext i j
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hj : j = 0 ∨ j = 1 := by fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [h01, h10, ← hdiag, hcm1]
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · rw [Subgroup.mem_center_iff]; intro B; simp
  let f : Bool → Subgroup.center (SL(2, ZMod 5)) := fun b =>
    if b then ⟨1, (hchar 1).mpr (Or.inl rfl)⟩ else ⟨-1, (hchar (-1)).mpr (Or.inr rfl)⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun ⟨A, hA⟩ => ?_⟩
    · cases a <;> cases b <;> first | rfl | (exfalso; have := congr_arg (fun z : Subgroup.center (SL(2, ZMod 5)) => z.1.1 0 0) h; simp [f] at this; exact (by decide +revert : (1 : ZMod 5) ≠ -1) (by first | exact this | exact this.symm))
    · rcases (hchar A).mp hA with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card]; decide

private lemma sl2_5_orderOf_mem (g : SL(2, ZMod 5)) :
    orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 4 ∨
    orderOf g = 5 ∨ orderOf g = 6 ∨ orderOf g = 10 := by
  -- Cayley-Hamilton for M ∈ SL_2(ZMod 5): M^2 = tr(M) • M - 1!
  let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := g.1
  let t : ZMod 5 := M 0 0 + M 1 1
  have hCH : M * M = t • M - 1 := by
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by have := g.2; rwa [Matrix.det_fin_two] at this
    ext i j
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp only [t, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero]
    · linear_combination -hdet
    · ring
    · ring
    · linear_combination -hdet
  have hMpow : ∀ n : ℕ, (g ^ n).1 = M ^ n := fun n => by
    induction n with | zero => rfl | succ n ih => rw [pow_succ', pow_succ']; exact congr_arg (M * ·) ih
  have h1 : g ^ 3 = 1 ∨ g ^ 4 = 1 ∨ g ^ 5 = 1 ∨ g ^ 6 = 1 ∨ g ^ 10 = 1 := by
    have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by
      have : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
      exact this t
    rcases ht_cases with ht | ht | ht | ht | ht
    · right; left; apply Subtype.ext; rw [hMpow]
      have h2 : M * M = -1 := by rw [hCH, ht, zero_smul, zero_sub]
      calc M ^ 4 = (M * M) * (M * M) := by rw [pow_succ, pow_succ, pow_succ, pow_one]; simp [Matrix.mul_assoc]
        _ = (-1) * (-1) := by rw [h2]
        _ = 1 := by simp
    · right; right; right; left; apply Subtype.ext; rw [hMpow]
      have h2 : M * M = M - 1 := by rw [hCH, ht, one_smul]
      have h3 : M * M * M = -1 := by
        calc M * M * M = (M - 1) * M := by rw [h2]
          _ = M * M - M := by rw [sub_mul, one_mul]
          _ = -1 := by rw [h2]; abel
      calc M ^ 6 = (M * M * M) * (M * M * M) := by simp [pow_succ, Matrix.mul_assoc]
        _ = (-1) * (-1) := by rw [h3]
        _ = 1 := by simp
    · right; right; left; apply Subtype.ext; change (g ^ 5).1 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)); rw [hMpow]
      let N := M - 1
      have h2 : N * N = 0 := by
        calc N * N = M * M - (2 : ZMod 5) • M + 1 := by
              dsimp only [N]; rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one, two_smul]; abel
          _ = 0 := by rw [hCH, ht]; abel
      have hMN : M = 1 + N := by dsimp only [N]; abel
      have hpowN : ∀ k : ℕ, M ^ k = 1 + (k : ZMod 5) • N := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih, hMN, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, Matrix.smul_mul, h2, smul_zero, add_zero]
          push_cast; rw [add_smul, one_smul]; abel
      rw [hpowN 5, show ((5 : ℕ) : ZMod 5) = 0 from ZMod.natCast_self 5, zero_smul, add_zero]
    · right; right; right; right; apply Subtype.ext; change (g ^ 10).1 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)); rw [hMpow]
      have h2 : (M + 1) * (M + 1) = 0 := by
        calc (M + 1) * (M + 1) = M * M + (2 : ZMod 5) • M + 1 := by
              rw [add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, two_smul]; abel
          _ = ((3 : ZMod 5) + 2) • M := by rw [hCH, ht, add_smul]; abel
          _ = 0 := by rw [show (3 : ZMod 5) + 2 = 0 by decide, zero_smul]
      let N' := -M - 1
      have hMN' : (-M) = 1 + N' := by dsimp only [N']; abel
      have h2' : N' * N' = 0 := by
        have : N' = -(M + 1) := by dsimp only [N']; abel
        rw [this, neg_mul_neg, h2]
      have hpowN : ∀ k : ℕ, (-M) ^ k = 1 + (k : ZMod 5) • N' := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih, hMN', add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, Matrix.smul_mul, h2', smul_zero, add_zero]
          push_cast; rw [add_smul, one_smul]; abel
      have h5 : (-M) ^ 5 = 1 := by rw [hpowN 5, show ((5 : ℕ) : ZMod 5) = 0 from ZMod.natCast_self 5, zero_smul, add_zero]
      calc M ^ 10 = ((-M) ^ 2) ^ 5 := by rw [neg_sq, ← pow_mul]
        _ = ((-M) ^ 5) ^ 2 := by rw [← pow_mul, mul_comm 2 5, pow_mul]
        _ = 1 := by rw [h5, one_pow]
    · left; apply Subtype.ext; rw [hMpow]
      have h2 : M * M = -M - 1 := by rw [hCH, ht, show (4 : ZMod 5) = -1 by decide, neg_one_smul]
      calc M ^ 3 = (M * M) * M := by simp [pow_succ, Matrix.mul_assoc]
        _ = (-M - 1) * M := by rw [h2]
        _ = -(M * M) - M := by rw [sub_mul, neg_mul, one_mul]
        _ = 1 := by rw [h2]; abel
  have hpos := orderOf_pos g
  rcases h1 with h | h | h | h | h
  · have hd := orderOf_dvd_of_pow_eq_one h; have hle := Nat.le_of_dvd (by decide) hd
    interval_cases k : orderOf g <;> (try rw [k] at hd) <;> simp_all
  · have hd := orderOf_dvd_of_pow_eq_one h; have hle := Nat.le_of_dvd (by decide) hd
    interval_cases k : orderOf g <;> (try rw [k] at hd) <;> simp_all
  · have hd := orderOf_dvd_of_pow_eq_one h; have hle := Nat.le_of_dvd (by decide) hd
    interval_cases k : orderOf g <;> (try rw [k] at hd) <;> simp_all
  · have hd := orderOf_dvd_of_pow_eq_one h; have hle := Nat.le_of_dvd (by decide) hd
    interval_cases k : orderOf g <;> (try rw [k] at hd) <;> simp_all
  · have hd := orderOf_dvd_of_pow_eq_one h; have hle := Nat.le_of_dvd (by decide) hd
    interval_cases k : orderOf g <;> (try rw [k] at hd) <;> simp_all

private lemma sl2_5_syl2_sq_in_center (P : Sylow 2 (SL(2, ZMod 5))) (x : P) :
    x.1 ^ 2 ∈ Subgroup.center (SL(2, ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨Q, ⟨eQ⟩⟩ := sl2_5_contains_Q8
  have hQ_card : Nat.card Q = 8 := by
    rw [Nat.card_congr eQ.toEquiv, Nat.card_eq_fintype_card]; decide
  have hQp : IsPGroup 2 Q := IsPGroup.of_card (n := 3) (by rw [hQ_card]; decide)
  have hQ_ppart : Nat.card Q = pPart 2 (Nat.card (SL(2, ZMod 5))) := by
    rw [hQ_card, sl2_5_card]; unfold pPart
    have : (120 : ℕ) = 2 ^ 3 * 15 := by decide
    rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 15), add_zero]; norm_num
  let Qsyl : Sylow 2 (SL(2, ZMod 5)) := sylowOfCardEqPPart Q hQp hQ_ppart
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (SL(2, ZMod 5)) Qsyl P
  have hx_mem : g⁻¹ * x.1 * g ∈ Q := by
    have h1 : x.1 ∈ ((g • Qsyl : Sylow 2 (SL(2, ZMod 5))) : Subgroup (SL(2, ZMod 5))) := hg ▸ x.2
    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h1
    rcases h1 with ⟨y, hy, heq⟩
    have : g⁻¹ * x.1 * g = y := by
      change g * y * g⁻¹ = x.1 at heq; rw [← heq]; group
    exact this ▸ hy
  have hsq_Q : ∀ q : Q, q.1 ^ 2 ∈ Subgroup.center (SL(2, ZMod 5)) := fun q => by
    have hsq_q8 : ∀ u : QuaternionGroup 2, u ^ 2 = 1 ∨ u ^ 2 = QuaternionGroup.a 2 := by decide
    rcases hsq_q8 (eQ q) with h1 | h2
    · have : q ^ 2 = 1 := eQ.injective (by rw [map_pow, map_one]; exact h1)
      have : q.1 ^ 2 = 1 := congr_arg Subtype.val this
      rw [this]; exact Subgroup.one_mem _
    · have hu_ord : orderOf (eQ.symm (QuaternionGroup.a 2)).1 = 2 := by
        rw [Subgroup.orderOf_coe]
        have h1 := orderOf_injective eQ.symm.toMonoidHom eQ.symm.injective (QuaternionGroup.a 2)
        change orderOf (eQ.symm (QuaternionGroup.a 2)) = orderOf (QuaternionGroup.a 2 : QuaternionGroup 2) at h1
        rw [h1]
        exact orderOf_eq_prime (by decide : (QuaternionGroup.a 2 : QuaternionGroup 2) ^ 2 = 1)
          (by decide : (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1)
      have huniq_inv : ∀ y : SL(2, ZMod 5), y ^ 2 = 1 → y ≠ 1 → y ∈ Subgroup.center (SL(2, ZMod 5)) := by
        intro y hy2 hyne
        have : y = -1 := sl2_unique_involution (by decide +revert : (2 : ZMod 5) ≠ 0) y hy2 hyne
        rw [this, Subgroup.mem_center_iff]; intro a; simp
      have hq2_eq : q ^ 2 = eQ.symm (QuaternionGroup.a 2) :=
        eQ.injective (by rw [map_pow, eQ.apply_symm_apply]; exact h2)
      have hq2_val : q.1 ^ 2 = (eQ.symm (QuaternionGroup.a 2)).1 := congr_arg Subtype.val hq2_eq
      rw [hq2_val]
      have hpow2 : (eQ.symm (QuaternionGroup.a 2)).1 ^ 2 = 1 := by
        have hp := pow_orderOf_eq_one (eQ.symm (QuaternionGroup.a 2)).1
        rwa [hu_ord] at hp
      exact huniq_inv _ hpow2 (fun h => by rw [h, orderOf_one] at hu_ord; omega)
  have hcent := hsq_Q ⟨g⁻¹ * x.1 * g, hx_mem⟩
  have hconj : g * ((g⁻¹ * x.1 * g) ^ 2) * g⁻¹ = x.1 ^ 2 := by
    rw [← conj_pow]; congr 1; group
  rw [← hconj]
  have hcomm := Subgroup.mem_center_iff.mp hcent g
  have heq : g * (g⁻¹ * x.1 * g) ^ 2 * g⁻¹ = (g⁻¹ * x.1 * g) ^ 2 := by
    calc g * (g⁻¹ * x.1 * g) ^ 2 * g⁻¹ = (g⁻¹ * x.1 * g) ^ 2 * g * g⁻¹ := by rw [hcomm]
      _ = (g⁻¹ * x.1 * g) ^ 2 := by group
  rw [heq]; exact hcent

set_option maxHeartbeats 800000 in
/-- If `H ≤ GL_2(𝔽_r)` (`r` odd prime) is a nonsolvable `r'`-subgroup satisfying `(R)`,
then under `DicksonPSL2Subgroups`, `H = H' ≃* SL_2(5)` (in particular `H ≤ SL_2(r)` and `|H| = 120`). -/
private lemma nonsolv_coprime_gl2_eq_sl2_5
    (hDick : DicksonPSL2Subgroups) (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod r)))
    (hH_ns : ¬ Group.IsSolvable H) (hH_cop : ¬ r ∣ Nat.card H)
    (hHR : HasPropertyR H) :
    H = (commutator H).map H.subtype ∧ Nonempty (H ≃* SL(2, ZMod 5)) ∧
    ∀ h : H, h.1.1.det = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨eD⟩, hdecomp⟩ := hDick.1 r hr2 H hH_ns hH_cop
  let D : Subgroup H := commutator H
  haveI : D.Normal := inferInstance
  have hD_card : Nat.card D = 120 := (Nat.card_congr eD.toEquiv).trans sl2_5_card
  have hHF : HasConditionF H := (hasConditionF_tfae_proved.1).mpr fun p hp hdvd =>
    (lem_2_2_brauer_proved p hp hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hHR) p hp hdvd)
  have hNoForb : NoForbiddenMixedSubgroup H := hasConditionF_tfae_proved.2.mp hHF
  -- Define Z = scalar subgroup of H!
  let Z : Subgroup H :=
    { carrier := {h : H | ∃ c : (ZMod r)ˣ, h.1 = Units.map (Matrix.scalar (Fin 2)).toMonoidHom c}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩
        exact ⟨ca * cb, by change a.1 * b.1 = _; rw [ha, hb, map_mul]⟩
      inv_mem' := by
        rintro a ⟨ca, ha⟩
        exact ⟨ca⁻¹, by change a.1⁻¹ = _; rw [ha, map_inv]⟩ }
  have hZ_center : Z ≤ Subgroup.center H := by
    rintro z ⟨c, hc⟩
    rw [Subgroup.mem_center_iff]; intro g; apply Subtype.ext; apply Units.ext
    change g.1.1 * z.1.1 = z.1.1 * g.1.1
    have hzc : z.1.1 = Matrix.scalar (Fin 2) (c : ZMod r) := by
      rw [hc]; rfl
    rw [hzc]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, mul_comm]
  have : Z.Normal := Subgroup.normal_of_le_center hZ_center
  have hZ_cyc : IsCyclic Z := by
    let φZ : Z →* (ZMod r)ˣ :=
      { toFun := fun z => Units.mk0 (z.1.1.1 0 0) (by
          rcases z.2 with ⟨c, hc⟩
          have h00 : z.1.1.1 0 0 = (c : ZMod r) := by rw [hc]; simp [Matrix.scalar_apply]
          rw [h00]; exact c.ne_zero)
        map_one' := Units.ext (by simp)
        map_mul' := fun a b => Units.ext (by
          rcases a.2 with ⟨ca, ha⟩; rcases b.2 with ⟨cb, hb⟩
          have haM : a.1.1.1 = Matrix.scalar (Fin 2) (ca : ZMod r) := by rw [ha]; rfl
          have hbM : b.1.1.1 = Matrix.scalar (Fin 2) (cb : ZMod r) := by rw [hb]; rfl
          change (a.1.1.1 * b.1.1.1) 0 0 = a.1.1.1 0 0 * b.1.1.1 0 0
          rw [haM, hbM]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]) }
    have hφZ_inj : Function.Injective φZ := fun a b hab => by
      rcases a.2 with ⟨ca, ha⟩; rcases b.2 with ⟨cb, hb⟩
      have hca : (ca : ZMod r) = (cb : ZMod r) := by
        have hval := congr_arg Units.val hab
        have ha00 : a.1.1.1 0 0 = (ca : ZMod r) := by rw [ha]; simp [Matrix.scalar_apply]
        have hb00 : b.1.1.1 0 0 = (cb : ZMod r) := by rw [hb]; simp [Matrix.scalar_apply]
        simpa [φZ, ha00, hb00] using hval
      apply Subtype.ext; apply Subtype.ext; rw [ha, hb, Units.ext hca]
    let eZ : Z ≃* φZ.range := MulEquiv.ofBijective φZ.rangeRestrict
      ⟨fun a b h => hφZ_inj (congr_arg Subtype.val h), φZ.rangeRestrict_surjective⟩
    exact isCyclic_of_surjective eZ.symm.toMonoidHom eZ.symm.surjective
  -- Every element of D = commutator H has det = 1!
  have hD_det1 : ∀ d : D, d.1.1.1.det = 1 := fun d => by
    have hker : D ≤ (Matrix.GeneralLinearGroup.det.comp H.subtype).ker :=
      Abelianization.commutator_subset_ker (Matrix.GeneralLinearGroup.det.comp H.subtype)
    have h1 : Matrix.GeneralLinearGroup.det d.1.1 = 1 := hker d.2
    exact congr_arg Units.val h1
  -- Unique involution of D is -1 ∈ D ⊓ Z!
  have hDZ_card : Nat.card (D ⊓ Z : Subgroup H) = 2 := by
    let jD : D := eD.symm (-1)
    have hjD_sq : jD ^ 2 = 1 := eD.injective (by rw [map_pow, map_one, eD.apply_symm_apply]; decide)
    have hjD_ne1 : jD ≠ 1 := fun h => (by decide : (-1 : SL(2, ZMod 5)) ≠ 1) (by
      have := congr_arg eD h; simpa [jD] using this)
    have hjD_neg1 : jD.1.1 = -1 := by
      -- Any 2×2 matrix M over ZMod r (r odd prime) with det M = 1, M^2 = 1, M ≠ 1 equals -1!
      let M : Matrix (Fin 2) (Fin 2) (ZMod r) := jD.1.1.1
      have hM_det : M.det = 1 := hD_det1 jD
      have hM_sq : M * M = 1 := by
        have := congr_arg (fun u : D => u.1.1.1) hjD_sq
        simpa [sq, M] using this
      have hM_ne1 : M ≠ 1 := fun h => hjD_ne1 (Subtype.ext (Subtype.ext (Units.ext h)))
      have hCH : M * M - (M 0 0 + M 1 1) • M + M.det • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring
      rw [hM_sq, hM_det, one_smul] at hCH
      have h2ne : (2 : ZMod r) ≠ 0 := by
        intro h20
        have hdvd := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h20)
        have hle := Nat.le_of_dvd (by decide) hdvd
        have hge2 := (Fact.out : r.Prime).two_le
        omega
      have htr_ne : M 0 0 + M 1 1 ≠ 0 := fun htr => by
        rw [htr, zero_smul, sub_zero] at hCH
        have h00 := congr_fun (congr_fun hCH 0) 0
        simp at h00
        have : (2 : ZMod r) = 0 := by linear_combination h00
        exact h2ne this
      have hM_sc : M = (2 / (M 0 0 + M 1 1)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
        have h1 : (M 0 0 + M 1 1) • M = (2 : ZMod r) • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
          ext i j; have hij := congr_fun (congr_fun hCH i) j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
          linear_combination -hij
        calc M = (M 0 0 + M 1 1)⁻¹ • ((M 0 0 + M 1 1) • M) := (inv_smul_smul₀ htr_ne M).symm
          _ = (M 0 0 + M 1 1)⁻¹ • ((2 : ZMod r) • (1 : Matrix (Fin 2) (Fin 2) (ZMod r))) := by rw [h1]
          _ = (2 / (M 0 0 + M 1 1)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by rw [smul_smul, div_eq_inv_mul]
      let c : ZMod r := 2 / (M 0 0 + M 1 1)
      have hc_sq : c ^ 2 = 1 := by
        have h00 := congr_fun (congr_fun hM_sq 0) 0
        rw [hM_sc] at h00; simpa [c, sq, Matrix.mul_apply, Fin.sum_univ_two] using h00
      rcases sq_eq_one_iff.mp hc_sq with hc1 | hcm1
      · exfalso; apply hM_ne1; rw [hM_sc]; change c • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = 1; rw [hc1, one_smul]
      · apply Units.ext; change M = -1; rw [hM_sc]; change c • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = -1
        rw [hcm1, neg_one_smul]
    have hjD_inZ : jD.1 ∈ Z := ⟨-1, by rw [hjD_neg1]; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]⟩
    have hjD_inDZ : jD.1 ∈ (D ⊓ Z : Subgroup H) := ⟨jD.2, hjD_inZ⟩
    have hDZ_le_Z_D : (D ⊓ Z : Subgroup H) ≤ (Subgroup.center D).map D.subtype := by
      rintro x ⟨hxD, hxZ⟩
      refine ⟨⟨x, hxD⟩, Subgroup.mem_center_iff.mpr fun d => Subtype.ext ?_, rfl⟩
      exact (Subgroup.mem_center_iff.mp (hZ_center hxZ) d.1)
    have hle2 : Nat.card (D ⊓ Z : Subgroup H) ≤ 2 := by
      have h1 := Subgroup.card_le_of_le hDZ_le_Z_D
      have h2 : Nat.card ((Subgroup.center D).map D.subtype) = Nat.card (Subgroup.center D) :=
        (Nat.card_congr ((Subgroup.center D).equivMapOfInjective D.subtype Subtype.val_injective).toEquiv).symm
      have h3 : Nat.card (Subgroup.center D) = 2 := by
        let eC : Subgroup.center D ≃ Subgroup.center (SL(2, ZMod 5)) :=
          { toFun := fun z => ⟨eD z.1, Subgroup.mem_center_iff.mpr fun y => by
              have := congr_arg eD (Subgroup.mem_center_iff.mp z.2 (eD.symm y))
              simpa [map_mul] using this⟩
            invFun := fun z => ⟨eD.symm z.1, Subgroup.mem_center_iff.mpr fun y => by
              have := congr_arg eD.symm (Subgroup.mem_center_iff.mp z.2 (eD y))
              simpa [map_mul] using this⟩
            left_inv := fun z => Subtype.ext (eD.symm_apply_apply z.1)
            right_inv := fun z => Subtype.ext (eD.apply_symm_apply z.1) }
        exact (Nat.card_congr eC).trans sl2_5_center_card
      omega
    have hge2 : 2 ≤ Nat.card (D ⊓ Z : Subgroup H) := by
      have hne : (⟨jD.1, hjD_inDZ⟩ : (D ⊓ Z : Subgroup H)) ≠ 1 := fun h => hjD_ne1 (Subtype.ext (congr_arg (fun z : (D ⊓ Z : Subgroup H) => z.1) h))
      have : Nontrivial (D ⊓ Z : Subgroup H) := ⟨⟨⟨jD.1, hjD_inDZ⟩, 1, hne⟩⟩
      exact Nat.succ_le_of_lt (Finite.one_lt_card_iff_nontrivial.mpr this)
    omega
  -- Show Z is a 2-group (any odd prime q | |Z| yields C_q × Q_8 ≤ H, violating HasConditionF H)!
  have hZ_p2 : IsPGroup 2 Z := by
    rw [IsPGroup.iff_card]
    by_contra hnot
    have hpos : 0 < Nat.card Z := Nat.card_pos
    obtain ⟨q, hq, hq_dvd, hq2⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ Nat.card Z ∧ q ≠ 2 := by
      by_contra hall; push Not at hall
      apply hnot
      have hpow2_aux : ∀ m : ℕ, 1 ≤ m → (∀ q : ℕ, q.Prime → q ∣ m → q = 2) → ∃ a : ℕ, m = 2 ^ a := fun m => by
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hm1 hno
          by_cases h1 : m = 1
          · exact ⟨0, h1⟩
          · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
            have hq2 : q = 2 := hno q hq hqd
            subst hq2; rcases hqd with ⟨m', rfl⟩
            obtain ⟨a, ha⟩ := ih m' (by omega) (by omega) (fun r hr hrd => hno r hr (hrd.trans (dvd_mul_left _ _)))
            exact ⟨a + 1, by rw [ha, pow_succ']⟩
      exact hpow2_aux (Nat.card Z) hpos hall
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card' q hq_dvd
    obtain ⟨Q0, ⟨eQ0⟩⟩ := sl2_5_contains_Q8
    let Q8 : Subgroup H := (Q0.map eD.symm.toMonoidHom).map D.subtype
    have eQ8 : QuaternionGroup 2 ≃* Q8 :=
      eQ0.symm.trans ((Q0.equivMapOfInjective eD.symm.toMonoidHom eD.symm.injective).trans
        ((Q0.map eD.symm.toMonoidHom).equivMapOfInjective D.subtype Subtype.val_injective))
    have hQ8_card : Nat.card Q8 = 8 := by rw [← Nat.card_congr eQ8.toEquiv, Nat.card_eq_fintype_card]; decide
    let Cz : Subgroup H := Subgroup.zpowers z.1
    have hCz_card : Nat.card Cz = q := by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz_ord]
    let K : Subgroup H := Cz ⊔ Q8
    have hcomm : ∀ (a : Cz) (b : Q8), a.1 * b.1 = b.1 * a.1 := fun a b => by
      have haZ : a.1 ∈ Z := (Subgroup.zpowers_le.mpr z.2) a.2
      exact (Subgroup.mem_center_iff.mp (hZ_center haZ) b.1).symm
    have hdisj : Cz ⊓ Q8 = ⊥ := by
      rw [eq_bot_iff]; intro x ⟨hxC, hxQ⟩
      have hd1 : orderOf x ∣ q := hCz_card ▸ orderOf_val_dvd_natCard Cz ⟨x, hxC⟩
      have hd2 : orderOf x ∣ 8 := hQ8_card ▸ orderOf_val_dvd_natCard Q8 ⟨x, hxQ⟩
      have hcop : Nat.Coprime q 8 := by
        rw [show (8 : ℕ) = 2 ^ 3 by decide]
        exact (hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).pow_right 3
      exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2)))
    let φK : Cz × Q8 →* K :=
      { toFun := fun p => ⟨p.1.1 * p.2.1, Subgroup.mul_mem_sup p.1.2 p.2.2⟩
        map_one' := Subtype.ext (mul_one 1)
        map_mul' := fun p₁ p₂ => Subtype.ext (by
          change p₁.1.1 * p₂.1.1 * (p₁.2.1 * p₂.2.1) = p₁.1.1 * p₁.2.1 * (p₂.1.1 * p₂.2.1)
          rw [mul_assoc p₁.1.1, ← mul_assoc p₂.1.1, hcomm p₂.1 p₁.2]; group) }
    have hφK_inj : Function.Injective φK := by
      rw [injective_iff_map_eq_one]; rintro ⟨a, b⟩ h
      have h1 : a.1 * b.1 = 1 := congr_arg Subtype.val h
      have h2 : a.1 = b.1⁻¹ := eq_inv_of_mul_eq_one_left h1
      have ha1 : a.1 = 1 := Subgroup.mem_bot.mp (hdisj ▸ ⟨a.2, h2 ▸ Q8.inv_mem b.2⟩)
      rw [ha1, one_mul] at h1; exact Prod.ext (Subtype.ext ha1) (Subtype.ext h1)
    have hφK_surj : Function.Surjective φK := fun ⟨x, hx⟩ => by
      haveI : Cz.Normal := Subgroup.normal_of_le_center ((Subgroup.zpowers_le.mpr z.2).trans hZ_center)
      have hx' : x ∈ ((Cz ⊔ Q8 : Subgroup H) : Set H) := hx
      rw [Subgroup.normal_mul Cz Q8] at hx'
      rcases Set.mem_mul.mp hx' with ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    let eK : Cz × Q8 ≃* K := MulEquiv.ofBijective φK ⟨hφK_inj, hφK_surj⟩
    have hK_nilp : Group.IsNilpotent K := by
      have hCz_nilp : Group.IsNilpotent Cz := inferInstance
      have hQ8_nilp : Group.IsNilpotent Q8 := (IsPGroup.of_card (p := 2) (n := 3) hQ8_card).isNilpotent
      exact Group.nilpotent_of_surjective eK.toMonoidHom eK.surjective
    have hK_card : Nat.card K = q * 8 := by rw [← Nat.card_congr eK.toEquiv, Nat.card_prod, hCz_card, hQ8_card]
    have hK_cyc : IsCyclic K := hHF K hK_nilp ⟨2, q, Nat.prime_two, hq, hq2.symm,
      by rw [hK_card]; exact dvd_mul_of_dvd_right (by decide) q, by rw [hK_card]; exact dvd_mul_right q 8⟩
    have hQ8_ab : IsMulCommutative Q8 := by
      constructor; constructor; intro a b
      have := hK_cyc.isMulCommutative.is_comm.comm (eK (1, a)) (eK (1, b))
      have h1 := congr_arg (fun y => (eK.symm y).2) this
      simpa [map_mul] using h1
    have hQ8_nc : ¬ IsMulCommutative (QuaternionGroup 2) := fun h => by
      have := h.is_comm.comm (QuaternionGroup.a 1) (QuaternionGroup.xa 0)
      exact (by decide : (QuaternionGroup.a (1 : ZMod 4) : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠ QuaternionGroup.xa 0 * QuaternionGroup.a 1) this
    exact hQ8_nc ⟨⟨fun a b => eQ8.injective (by rw [map_mul, map_mul, hQ8_ab.is_comm.comm])⟩⟩
  -- Show D ⊔ Z = ⊤!
  have hDZ_top : D ⊔ Z = ⊤ := by
    rw [eq_top_iff]; intro h _
    obtain ⟨d, hd, c, hc⟩ := hdecomp h.1 h.2
    have hd_mem : d ∈ D := hd
    have hz_mem : d⁻¹ * h ∈ Z := ⟨c, by
      change d.1⁻¹ * h.1 = _
      rw [hc]; group⟩
    have : h = d * (d⁻¹ * h) := by group
    rw [this]; exact Subgroup.mul_mem_sup hd_mem hz_mem
  -- Show Nat.card Z ≤ 2 (if 4 ∣ Nat.card Z, then H surjects onto C_2 while genRank 2 P2 ≥ 3, contradicting Lemma 2.5(2))!
  have hZ_le2 : Nat.card Z ≤ 2 := by
    by_contra hgt2
    obtain ⟨k, hk⟩ := hZ_p2.exists_card_eq
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · rw [pow_zero] at hk; exact hgt2 (by omega)
      · rw [pow_one] at hk; exact hgt2 (by omega)
    -- H / D ≃* Z / (D ⊓ Z) is a cyclic 2-group of order 2^(k-1) ≥ 2, so H surjects onto C_2!
    let πDZ : Z →* H ⧸ D := (QuotientGroup.mk' D).comp Z.subtype
    have hπDZ_surj : Function.Surjective πDZ := fun q => by
      induction q using QuotientGroup.induction_on with
      | H h =>
        have hh : h ∈ ((D ⊔ Z : Subgroup H) : Set H) := hDZ_top ▸ Subgroup.mem_top h
        rw [Subgroup.normal_mul D Z] at hh
        rcases Set.mem_mul.mp hh with ⟨d, hd, z, hz, rfl⟩
        refine ⟨⟨z, hz⟩, ?_⟩
        change (QuotientGroup.mk z : H ⧸ D) = QuotientGroup.mk (d * z)
        rw [QuotientGroup.eq]; have : z⁻¹ * (d * z) = z⁻¹ * d * z := by group
        rw [this]; exact Subgroup.Normal.conj_mem' inferInstance d hd z
    have hπDZ_ker : πDZ.ker = (D ⊓ Z : Subgroup H).subgroupOf Z := by
      ext z; simp [πDZ, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, z.2]
    have hHD_card : Nat.card (H ⧸ D) = 2 ^ (k - 1) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup πDZ.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πDZ hπDZ_surj).toEquiv] at h1
      have hker_card : Nat.card πDZ.ker = 2 := by
        rw [hπDZ_ker]
        have e1 : ((D ⊓ Z : Subgroup H).subgroupOf Z) ≃* (D ⊓ Z : Subgroup H) :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl }
        rw [Nat.card_congr e1.toEquiv, hDZ_card]
      rw [hk, hker_card, show (2 : ℕ) ^ k = 2 ^ (k - 1) * 2 by rw [← pow_succ, show k - 1 + 1 = k by omega]] at h1
      exact Nat.eq_of_mul_eq_mul_right (by decide) h1.symm
    have hHD_cyc : IsCyclic (H ⧸ D) := isCyclic_of_surjective πDZ hπDZ_surj
    obtain ⟨gHD, hgHD⟩ := hHD_cyc.exists_generator
    have hgHD_ord : orderOf gHD = 2 ^ (k - 1) := by rw [orderOf_eq_card_of_forall_mem_zpowers hgHD, hHD_card]
    -- Build surjection H →* H ⧸ D →* Multiplicative (ZMod 2)!
    let fC2 : (H ⧸ D) →* Multiplicative (ZMod 2) :=
      { toFun := fun q => Multiplicative.ofAdd ((Classical.choose (Subgroup.mem_zpowers_iff.mp (hgHD q)) : ℤ) : ZMod 2)
        map_one' := by
          have hspec := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hgHD 1))
          have hdvd : (orderOf gHD : ℤ) ∣ Classical.choose (Subgroup.mem_zpowers_iff.mp (hgHD 1)) :=
            orderOf_dvd_iff_zpow_eq_one.mpr hspec
          have h2dvd : (2 : ℤ) ∣ Classical.choose (Subgroup.mem_zpowers_iff.mp (hgHD 1)) := by
            refine dvd_trans ?_ hdvd; rw [hgHD_ord]; exact_mod_cast dvd_pow_self 2 (by omega : k - 1 ≠ 0)
          change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ZMod 2)
          congr 1; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2dvd
        map_mul' := fun a b => by
          let ia := Classical.choose (Subgroup.mem_zpowers_iff.mp (hgHD a))
          let ib := Classical.choose (Subgroup.mem_zpowers_iff.mp (hgHD b))
          let iab := Classical.choose (Subgroup.mem_zpowers_iff.mp (hgHD (a * b)))
          have ha := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hgHD a))
          have hb := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hgHD b))
          have hab := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hgHD (a * b)))
          have hdiff : gHD ^ (iab - (ia + ib)) = 1 := by
            rw [zpow_sub, zpow_add, hab, ha, hb, mul_inv_cancel]
          have hdvd : (2 : ℤ) ∣ (iab - (ia + ib)) := by
            refine dvd_trans ?_ (orderOf_dvd_iff_zpow_eq_one.mpr hdiff)
            rw [hgHD_ord]; exact_mod_cast dvd_pow_self 2 (by omega : k - 1 ≠ 0)
          have h0 : ((iab - (ia + ib) : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
          change Multiplicative.ofAdd (iab : ZMod 2) = Multiplicative.ofAdd ((ia : ZMod 2) + (ib : ZMod 2))
          congr 1; push_cast at h0; exact sub_eq_zero.mp h0 }
    have hfC2_surj : Function.Surjective fC2 := fun y => by
      have hy : Multiplicative.toAdd y = 0 ∨ Multiplicative.toAdd y = 1 := by
        have hlt := (Multiplicative.toAdd y).val_lt
        rcases (show (Multiplicative.toAdd y).val = 0 ∨ (Multiplicative.toAdd y).val = 1 by omega) with h0 | h1
        · left; exact ZMod.val_injective 2 (by simpa using h0)
        · right; exact ZMod.val_injective 2 (h1.trans (ZMod.val_one 2).symm)
      rcases hy with h0 | h1
      · refine ⟨1, ?_⟩; rw [map_one]; apply Multiplicative.toAdd.injective; simpa using h0.symm
      · refine ⟨gHD, ?_⟩
        apply Multiplicative.toAdd.injective; rw [h1]
        let ig := Classical.choose (Subgroup.mem_zpowers_iff.mp (hgHD gHD))
        have hg := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hgHD gHD))
        have hdiff : gHD ^ (ig - 1) = 1 := by rw [zpow_sub, zpow_one, hg, mul_inv_cancel]
        have hdvd : (2 : ℤ) ∣ (ig - 1) := by
          refine dvd_trans ?_ (orderOf_dvd_iff_zpow_eq_one.mpr hdiff)
          rw [hgHD_ord]; exact_mod_cast dvd_pow_self 2 (by omega : k - 1 ≠ 0)
        have h0 : ((ig - 1 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
        change (ig : ZMod 2) = 1; push_cast at h0; exact sub_eq_zero.mp h0
    have hH_card : Nat.card H = 120 * 2 ^ (k - 1) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup D
      rw [hHD_card, hD_card] at h1; linarith
    obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 H))
    have hP2_card : Nat.card P2 = 2 ^ (k + 2) := by
      have h1 := P2.card_eq_multiplicity; change Nat.card P2 = pPart 2 (Nat.card H) at h1
      rw [h1, hH_card]; unfold pPart
      rw [show (120 : ℕ) = 2 ^ 3 * 15 by decide, mul_assoc, mul_comm 15, ← mul_assoc, ← pow_add,
        Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 15), add_zero]
      congr 1; omega
    have hP2_nc : ¬ IsCyclic P2 := by
      intro hcyc
      obtain ⟨Q0, ⟨eQ0⟩⟩ := sl2_5_contains_Q8
      let Q8 : Subgroup H := (Q0.map eD.symm.toMonoidHom).map D.subtype
      have eQ8 : QuaternionGroup 2 ≃* Q8 :=
        eQ0.symm.trans ((Q0.equivMapOfInjective eD.symm.toMonoidHom eD.symm.injective).trans
          ((Q0.map eD.symm.toMonoidHom).equivMapOfInjective D.subtype Subtype.val_injective))
      have hQ8p : IsPGroup 2 Q8 := IsPGroup.of_card (n := 3) (by rw [← Nat.card_congr eQ8.toEquiv, Nat.card_eq_fintype_card]; decide)
      obtain ⟨Q2, hQ8_le⟩ := hQ8p.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H P2 Q2
      have hQ2_cyc : IsCyclic Q2 := by
        let eConj : P2 ≃* Q2 :=
          { toFun := fun x => ⟨g * x.1 * g⁻¹, by rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨x.1, x.2, rfl⟩⟩
            invFun := fun ⟨y, hy⟩ => ⟨g⁻¹ * y * g, by
              rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hy
              rcases hy with ⟨z, hz, heq⟩; exact (show g⁻¹ * y * g = z by rw [← heq]; simp [MulAut.conj_apply, mul_assoc]) ▸ hz⟩
            left_inv := fun x => Subtype.ext (by group)
            right_inv := fun x => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
        exact isCyclic_of_surjective eConj.toMonoidHom eConj.surjective
      have hQ8_ab : IsMulCommutative Q8 := ⟨⟨fun a b => Subtype.ext (by
        have := congr_arg Subtype.val (hQ2_cyc.isMulCommutative.is_comm.comm ⟨a.1, hQ8_le a.2⟩ ⟨b.1, hQ8_le b.2⟩)
        exact this)⟩⟩
      exact (by decide : (QuaternionGroup.a (1 : ZMod 4) : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠ QuaternionGroup.xa 0 * QuaternionGroup.a 1)
        (eQ8.injective (by rw [map_mul, map_mul, hQ8_ab.is_comm.comm]))
    have hloc2 : HasLocalPropertyR H 2 := (lem_2_1_basics_proved.2.2.mp hHR) 2 Nat.prime_two (by rw [hH_card]; exact dvd_mul_of_dvd_left (by decide) _)
    have hrank2 : genRank 2 P2 = 2 :=
      ((lem_2_5_small_support_proved 2 Nat.prime_two P2 hP2_nc hloc2).2.2
        ⟨fC2.comp (QuotientGroup.mk' D), hfC2_surj.comp (QuotientGroup.mk'_surjective D)⟩).2
    -- Now prove 3 ≤ genRank 2 P2 via K = Z^2 ≤ P2!
    have hZ_le_P2 : Z ≤ (P2 : Subgroup H) := by
      obtain ⟨Q2, hZ_le⟩ := hZ_p2.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H Q2 P2
      intro z hz
      have h1 : g * z * g⁻¹ ∈ (P2 : Subgroup H) := by
        rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨z, hZ_le hz, rfl⟩
      have h2 : g * z * g⁻¹ = z := by
        have := Subgroup.mem_center_iff.mp (hZ_center hz) g; rw [this]; group
      exact h2 ▸ h1
    obtain ⟨z0, hz0⟩ := hZ_cyc.exists_generator
    have hz0_ord : orderOf z0 = 2 ^ k := by rw [orderOf_eq_card_of_forall_mem_zpowers hz0, hk]
    let K : Subgroup H := Subgroup.zpowers (z0.1 ^ 2)
    have hK_le_Z : K ≤ Z := Subgroup.zpowers_le.mpr (Z.pow_mem z0.2 2)
    have hK_le_P2 : K ≤ (P2 : Subgroup H) := hK_le_Z.trans hZ_le_P2
    haveI : K.Normal := Subgroup.normal_of_le_center (hK_le_Z.trans hZ_center)
    let KP2 : Subgroup P2 := K.subgroupOf (P2 : Subgroup H)
    haveI : KP2.Normal := Subgroup.normal_subgroupOf
    have hK_card : Nat.card K = 2 ^ (k - 1) := by
      rw [Nat.card_zpowers, show orderOf (z0.1 ^ 2) = orderOf (z0 ^ 2) from by rw [← Subgroup.coe_pow, Subgroup.orderOf_coe]]
      rw [orderOf_pow, hz0_ord, show (2 : ℕ) ^ k = 2 * 2 ^ (k - 1) by rw [← pow_succ', show k - 1 + 1 = k by omega]]
      rw [Nat.gcd_eq_right (dvd_mul_right 2 (2 ^ (k - 1))), Nat.mul_div_cancel_left _ (by decide)]
    have hKP2_card : Nat.card KP2 = 2 ^ (k - 1) := by
      let eK : KP2 ≃* K :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hK_le_P2 x.2⟩, x.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
      rw [Nat.card_congr eK.toEquiv, hK_card]
    have hquot_card : Nat.card (P2 ⧸ KP2) = 8 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup KP2
      rw [hP2_card, hKP2_card, show (2 : ℕ) ^ (k + 2) = 8 * 2 ^ (k - 1) by
        rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega] at h1
      exact Nat.eq_of_mul_eq_mul_right (by positivity) h1.symm
    -- Every element of P2 has square in K!
    have hP2_sq_K : ∀ x : P2, x ^ 2 ∈ KP2 := fun x => by
      change x.1 ^ 2 ∈ K
      have hx_mem : x.1 ∈ ((D ⊔ Z : Subgroup H) : Set H) := hDZ_top ▸ Subgroup.mem_top x.1
      rw [Subgroup.normal_mul D Z] at hx_mem
      rcases Set.mem_mul.mp hx_mem with ⟨d, hd, z, hz, hx_eq⟩
      have hd_P2 : d ∈ (P2 : Subgroup H) := by
        have : d = x.1 * z⁻¹ := by rw [← hx_eq]; group
        rw [this]; exact P2.mul_mem x.2 (P2.inv_mem (hZ_le_P2 hz))
      -- d ∈ D ∩ P2, which is a 2-subgroup of D ≃* SL_2(5), so d^2 ∈ center D = D ⊓ Z!
      have hd2_DZ : d ^ 2 ∈ (D ⊓ Z : Subgroup H) := by
        let DP2 : Subgroup D := (P2 : Subgroup H).subgroupOf D
        have hDP2_p : IsPGroup 2 DP2 := by
          let φ : D.subgroupOf (P2 : Subgroup H) →* DP2 :=
            { toFun := fun u => ⟨⟨u.1.1, u.2⟩, u.1.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
          exact (P2.isPGroup'.to_subgroup (D.subgroupOf (P2 : Subgroup H))).of_surjective φ
            (fun u => ⟨⟨⟨u.1.1, u.2⟩, u.1.2⟩, rfl⟩)
        obtain ⟨QD, hQD_le⟩ := hDP2_p.exists_le_sylow
        have hQD_img_p : IsPGroup 2 ((QD : Subgroup D).map eD.toMonoidHom) :=
          QD.isPGroup'.of_surjective ((QD : Subgroup D).equivMapOfInjective eD.toMonoidHom eD.injective).toMonoidHom
            ((QD : Subgroup D).equivMapOfInjective eD.toMonoidHom eD.injective).surjective
        obtain ⟨QSL, hQSL_le⟩ := hQD_img_p.exists_le_sylow
        have hd2_cent : (⟨d, hd⟩ : D) ^ 2 ∈ Subgroup.center D := by
          have hmem_sl : eD ⟨d, hd⟩ ∈ (QSL : Subgroup (SL(2, ZMod 5))) := hQSL_le ⟨⟨d, hd⟩, hQD_le hd_P2, rfl⟩
          have hc := sl2_5_syl2_sq_in_center QSL ⟨eD ⟨d, hd⟩, hmem_sl⟩
          rw [← map_pow] at hc
          rw [Subgroup.mem_center_iff]; intro y
          exact eD.injective (by rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.mp hc (eD y))
        have hDZ_eq_cent : (D ⊓ Z : Subgroup H) = (Subgroup.center D).map D.subtype := by
          have hle : (D ⊓ Z : Subgroup H) ≤ (Subgroup.center D).map D.subtype := by
            rintro u ⟨huD, huZ⟩
            exact ⟨⟨u, huD⟩, Subgroup.mem_center_iff.mpr fun y => Subtype.ext (Subgroup.mem_center_iff.mp (hZ_center huZ) y.1), rfl⟩
          have hc : Nat.card ((Subgroup.center D).map D.subtype) = 2 := by
            have h1 : Nat.card ((Subgroup.center D).map D.subtype) = Nat.card (Subgroup.center D) :=
              (Nat.card_congr ((Subgroup.center D).equivMapOfInjective D.subtype Subtype.val_injective).toEquiv).symm
            let eC : Subgroup.center D ≃ Subgroup.center (SL(2, ZMod 5)) :=
              { toFun := fun u => ⟨eD u.1, Subgroup.mem_center_iff.mpr fun y => by
                  simpa [map_mul] using congr_arg eD (Subgroup.mem_center_iff.mp u.2 (eD.symm y))⟩
                invFun := fun u => ⟨eD.symm u.1, Subgroup.mem_center_iff.mpr fun y => by
                  simpa [map_mul] using congr_arg eD.symm (Subgroup.mem_center_iff.mp u.2 (eD y))⟩
                left_inv := fun u => Subtype.ext (eD.symm_apply_apply u.1)
                right_inv := fun u => Subtype.ext (eD.apply_symm_apply u.1) }
            rw [h1, Nat.card_congr eC, sl2_5_center_card]
          exact Subgroup.eq_of_le_of_card_ge hle (by rw [hDZ_card, hc])
        rw [hDZ_eq_cent]; exact ⟨⟨d, hd⟩ ^ 2, hd2_cent, rfl⟩
      -- Any element of Z of order dividing 2 lies in K = ⟨z0^2⟩ (since k ≥ 2)!
      have hinv_in_K : ∀ u : Z, u ^ 2 = 1 → u.1 ∈ K := fun u hu2 => by
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hz0 u)
        have hpow : z0 ^ (2 * n) = 1 := by rw [mul_comm, zpow_mul, hn]; exact_mod_cast hu2
        have hdvd : (2 ^ k : ℤ) ∣ 2 * n := by
          have hz0_int : (orderOf z0 : ℤ) = 2 ^ k := by exact_mod_cast hz0_ord
          rw [← hz0_int]; exact orderOf_dvd_iff_zpow_eq_one.mpr hpow
        have h2dvd_n : (2 : ℤ) ∣ n := by
          have h1 : (2 : ℤ) * 2 ^ (k - 1) ∣ 2 * n := by
            rwa [show (2 : ℤ) * 2 ^ (k - 1) = 2 ^ k by rw [← pow_succ', show k - 1 + 1 = k by omega]]
          have h2 : (2 ^ (k - 1) : ℤ) ∣ n := (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp h1
          exact dvd_trans (by exact_mod_cast dvd_pow_self 2 (by omega : k - 1 ≠ 0)) h2
        rcases h2dvd_n with ⟨m, rfl⟩
        have : u.1 = (z0.1 ^ 2) ^ m := by
          have := congr_arg Subtype.val hn.symm
          simpa [zpow_mul, Subgroup.coe_zpow] using this
        exact this ▸ Subgroup.zpow_mem K (Subgroup.mem_zpowers (z0.1 ^ 2)) m
      have hd2_K : d ^ 2 ∈ K := by
        have hu2 : (⟨d ^ 2, hd2_DZ.2⟩ : Z) ^ 2 = 1 := by
          let _ : Fintype (D ⊓ Z : Subgroup H) := Fintype.ofFinite _
          have hcard2 := pow_card_eq_one (x := (⟨d ^ 2, hd2_DZ⟩ : (D ⊓ Z : Subgroup H)))
          rw [← Nat.card_eq_fintype_card, hDZ_card] at hcard2
          exact Subtype.ext (congr_arg (fun z : (D ⊓ Z : Subgroup H) => z.1) hcard2)
        exact hinv_in_K ⟨d ^ 2, hd2_DZ.2⟩ hu2
      have hz2_K : z ^ 2 ∈ K := by
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hz0 ⟨z, hz⟩)
        have : z ^ 2 = (z0.1 ^ 2) ^ n := by
          have h1 : z = z0.1 ^ n := by simpa [Subgroup.coe_zpow] using congr_arg Subtype.val hn.symm
          rw [h1, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        exact this ▸ Subgroup.zpow_mem K (Subgroup.mem_zpowers (z0.1 ^ 2)) n
      rw [← hx_eq, sq]
      have hdz : d * z = z * d := Subgroup.mem_center_iff.mp (hZ_center hz) d
      have heq : d * z * (d * z) = d ^ 2 * z ^ 2 := by
        calc d * z * (d * z) = d * (z * d) * z := by group
          _ = d * (d * z) * z := by rw [← hdz]
          _ = d ^ 2 * z ^ 2 := by rw [sq, sq]; group
      rw [heq]; exact K.mul_mem hd2_K hz2_K
    -- P2 / KP2 has exponent dividing 2 (hence abelian and elementary abelian), so frattini P2 ≤ KP2!
    have hΦ_le_KP2 : frattini P2 ≤ KP2 := by
      have hquot_exp : ∀ q : P2 ⧸ KP2, q ^ 2 = 1 := fun q => by
        induction q using QuotientGroup.induction_on with
        | H x => rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hP2_sq_K x
      have hquot_ab : IsMulCommutative (P2 ⧸ KP2) := ⟨⟨fun a b => by
        have hinv : ∀ u : P2 ⧸ KP2, u⁻¹ = u := fun u =>
          (eq_inv_of_mul_eq_one_left (by rw [← sq]; exact hquot_exp u)).symm
        calc a * b = (a * b)⁻¹ := (hinv (a * b)).symm
          _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
          _ = b * a := by rw [hinv a, hinv b]⟩⟩
      intro x hx
      by_contra hx_not
      have hmk_ne1 : (QuotientGroup.mk x : P2 ⧸ KP2) ≠ 1 := fun h1 => hx_not ((QuotientGroup.eq_one_iff x).mp h1)
      let Q := P2 ⧸ KP2
      let _ : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hquot_ab.is_comm.comm }
      let _ : Module (ZMod 2) (Additive Q) :=
        { smul := fun c q => c.val • q
          one_smul := fun q => by change (1 : ZMod 2).val • q = q; rw [ZMod.val_one]; exact one_nsmul q
          mul_smul := fun a b q => by
            change (a * b).val • q = a.val • (b.val • q)
            rw [← mul_nsmul', ZMod.val_mul]
            have hmod := Nat.div_add_mod (a.val * b.val) 2
            conv_rhs => rw [← hmod, add_nsmul, mul_nsmul]
            have h2q : ∀ u : Additive Q, 2 • u = 0 := fun u => hquot_exp (Additive.toMul u)
            rw [h2q, nsmul_zero, zero_add]
          smul_zero := fun c => nsmul_zero c.val
          smul_add := fun c a b => nsmul_add a b c.val
          add_smul := fun a b q => by
            change (a + b).val • q = a.val • q + b.val • q
            rw [← add_nsmul, ZMod.val_add]
            have hmod := Nat.div_add_mod (a.val + b.val) 2
            conv_rhs => rw [← hmod, add_nsmul, mul_nsmul]
            have h2q : ∀ u : Additive Q, 2 • u = 0 := fun u => hquot_exp (Additive.toMul u)
            rw [h2q, nsmul_zero, zero_add]
          zero_smul := fun q => zero_nsmul q }
      let b := Module.Basis.ofVectorSpace (ZMod 2) (Additive Q)
      have hx_ne0 : Additive.ofMul (QuotientGroup.mk x : Q) ≠ 0 := fun h0 => hmk_ne1 (Additive.ofMul.injective h0)
      obtain ⟨i, hi⟩ : ∃ i, b.repr (Additive.ofMul (QuotientGroup.mk x : Q)) i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hx_ne0 (b.repr.injective (Finsupp.ext fun i => by simp [hall i]))
      let ψ : P2 →* Multiplicative (ZMod 2) :=
        { toFun := fun y => Multiplicative.ofAdd (b.repr (Additive.ofMul (QuotientGroup.mk y : Q)) i)
          map_one' := by simp
          map_mul' := fun a b' => by
            change Multiplicative.ofAdd (b.repr (Additive.ofMul (QuotientGroup.mk a : Q) + Additive.ofMul (QuotientGroup.mk b' : Q)) i) = _
            rw [map_add, Finsupp.add_apply, ofAdd_add] }
      have hψ_surj : Function.Surjective ψ := fun w => by
        obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective (Additive.toMul ((Multiplicative.toAdd w) • b i))
        refine ⟨q, ?_⟩
        change Multiplicative.ofAdd (b.repr (Additive.ofMul (QuotientGroup.mk q : Q)) i) = w
        rw [hq]; simp [b.repr_self]
      have hψ_idx : ψ.ker.index = 2 := by
        rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
          Nat.card_eq_fintype_card]; decide
      have hker_coatom : IsCoatom ψ.ker := by
        refine ⟨fun h => by rw [h, Subgroup.index_top] at hψ_idx; omega, fun L hlt => ?_⟩
        have hdvd := Subgroup.index_dvd_of_le (le_of_lt hlt); rw [hψ_idx] at hdvd
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
        · exact Subgroup.index_eq_one.mp h1
        · exfalso; have hEq := Subgroup.eq_of_le_of_card_ge (le_of_lt hlt) (by
            have hA := Subgroup.card_mul_index ψ.ker; have hB := Subgroup.card_mul_index L
            rw [hψ_idx] at hA; rw [h2] at hB; omega)
          exact ne_of_lt hlt hEq
      have hx_ker : x ∈ ψ.ker := by
        unfold frattini Order.radical at hx
        exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx ψ.ker) hker_coatom
      exact hi (by simpa [ψ] using congr_arg Multiplicative.toAdd hx_ker)
    have hcard_Φ : Nat.card (P2 ⧸ frattini P2) = 4 := by
      obtain ⟨m, hm⟩ := (P2.isPGroup'.to_quotient (frattini P2)).exists_card_eq
      have hmeq : m = genRank 2 P2 := by
        dsimp only [genRank]; rw [hm, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      rw [hm, hmeq, hrank2]; decide
    have hdvd8 : 8 ∣ Nat.card (P2 ⧸ frattini P2) := by
      let π : (P2 ⧸ frattini P2) →* (P2 ⧸ KP2) := QuotientGroup.map (frattini P2) KP2 (MonoidHom.id P2) (by simpa using hΦ_le_KP2)
      have hsurj : Function.Surjective π := fun q => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨QuotientGroup.mk x, rfl⟩
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hsurj).toEquiv, hquot_card] at h1
      exact ⟨Nat.card π.ker, h1⟩
    rw [hcard_Φ] at hdvd8; omega
  -- Since Nat.card (D ⊓ Z) = 2 and Nat.card Z ≤ 2, Z ≤ D, hence H = D!
  have hZ_le_D : Z ≤ D := by
    have hEq : (D ⊓ Z : Subgroup H) = Z := Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
    rw [← hEq]; exact inf_le_left
  have hD_top : D = ⊤ := by rw [← hDZ_top, sup_eq_left.mpr hZ_le_D]
  have hH_eq : H = (commutator H).map H.subtype := by
    ext g; simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subtype.exists]
    exact ⟨fun hg => ⟨g, hg, (SetLike.ext_iff.mp hD_top ⟨g, hg⟩).mpr (Subgroup.mem_top _), rfl⟩, fun ⟨_, hg, _, heq⟩ => heq ▸ hg⟩
  let eHD : H ≃* D := (Subgroup.topEquiv.symm).trans (MulEquiv.subgroupCongr hD_top.symm)
  refine ⟨hH_eq, ⟨eHD.trans eD⟩, fun h => hD_det1 ⟨h, (SetLike.ext_iff.mp hD_top h).mpr (Subgroup.mem_top h)⟩⟩

set_option maxHeartbeats 1200000 in
/-- **Proposition 5.4** (Unique Normal-Sylow Nonsolvable Group): a nonsolvable Rukolaine group
has a nontrivial normal Sylow `r`-subgroup iff `G ≅ 𝔽_{11}^2 ⋊ SL_2(5)`. -/
theorem prop_5_4_normal_sylow_nonsolv_proved
    (hFT : FeitThompson) (hHer : HeringTransitiveTheorem) (hDick : DicksonPSL2Subgroups)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) :
    ((HasPropertyR G ∧ ∃ (r : ℕ) (_ : r.Prime) (P : Sylow r G),
        (P : Subgroup G).Normal ∧ (P : Subgroup G) ≠ ⊥) ↔
      Nonempty (G ≃* F11SqSL2_5)) ∧
    HasPropertyR F11SqSL2_5 := by
  refine ⟨⟨?_, ?_⟩, hasPropertyR_F11SqSL2_5⟩
  · rintro ⟨hR, r, hr, P, hP_norm, hP_ne⟩
    haveI : Fact r.Prime := ⟨hr⟩
    haveI : (P : Subgroup G).Normal := hP_norm
    -- Step 1: Schur-Zassenhaus complement H to normal Sylow r-subgroup P!
    have hcop_idx : Nat.Coprime (Nat.card P) (P : Subgroup G).index := by
      have h1 := Subgroup.card_mul_index (P : Subgroup G)
      have hP_ppart : Nat.card P = pPart r (Nat.card G) := P.card_eq_multiplicity
      rw [hP_ppart] at h1 ⊢
      have hnot : ¬ r ∣ (P : Subgroup G).index := by
        intro hdvd
        have hpos : 0 < Nat.card G := Nat.card_pos
        have hpp_pos : 0 < pPart r (Nat.card G) := by unfold pPart; exact pow_pos hr.pos _
        have hidx_ne : (P : Subgroup G).index ≠ 0 := fun h0 => by rw [h0, mul_zero] at h1; omega
        have hfact := Nat.factorization_mul hpp_pos.ne' hidx_ne
        rw [h1] at hfact
        have hr_idx : 1 ≤ (P : Subgroup G).index.factorization r :=
          Nat.Prime.dvd_iff_one_le_factorization hr hidx_ne |>.mp hdvd
        have hpp : (pPart r (Nat.card G)).factorization r = (Nat.card G).factorization r := by
          unfold pPart; rw [Nat.Prime.factorization_pow hr, Finsupp.single_eq_same]
        have heval := DFunLike.congr_fun hfact r
        rw [Finsupp.add_apply, hpp] at heval; omega
      unfold pPart; exact (hr.coprime_iff_not_dvd.mpr hnot).pow_left _
    obtain ⟨H, hPH_compl⟩ := Subgroup.exists_right_complement'_of_coprime hcop_idx
    have hPH_bot : (P : Subgroup G) ⊓ H = ⊥ := hPH_compl.disjoint.eq_bot
    have hPH_top : (P : Subgroup G) ⊔ H = ⊤ := hPH_compl.sup_eq_top
    let πH : H →* G ⧸ (P : Subgroup G) := (QuotientGroup.mk' (P : Subgroup G)).comp H.subtype
    have hπH_inj : Function.Injective πH := by
      rw [injective_iff_map_eq_one]; intro h hh
      have hP : h.1 ∈ (P : Subgroup G) := (QuotientGroup.eq_one_iff h.1).mp hh
      exact Subtype.ext (Subgroup.mem_bot.mp (hPH_bot ▸ ⟨hP, h.2⟩))
    have hπH_surj : Function.Surjective πH := fun q => by
      induction q using QuotientGroup.induction_on with
      | H g =>
        have hg : g ∈ (((P : Subgroup G) ⊔ H : Subgroup G) : Set G) := hPH_top ▸ Subgroup.mem_top g
        rw [Subgroup.normal_mul (P : Subgroup G) H] at hg
        rcases Set.mem_mul.mp hg with ⟨p, hp, h, hh, rfl⟩
        refine ⟨⟨h, hh⟩, ?_⟩
        change (QuotientGroup.mk h : G ⧸ (P : Subgroup G)) = QuotientGroup.mk (p * h)
        rw [QuotientGroup.eq]; have : h⁻¹ * (p * h) = h⁻¹ * p * h := by group
        rw [this]; exact hP_norm.conj_mem' p hp h
    let eH_quot : H ≃* G ⧸ (P : Subgroup G) := MulEquiv.ofBijective πH ⟨hπH_inj, hπH_surj⟩
    have hH_card : Nat.card H = (P : Subgroup G).index := by
      rw [Nat.card_congr eH_quot.toEquiv, ← Subgroup.index_eq_card]
    have hH_cop : ¬ r ∣ Nat.card H := by
      rw [hH_card]; intro hdvd
      have h1 : 1 < Nat.card P := Finite.one_lt_card_iff_nontrivial.mpr (nontrivial_of_ne_bot_f11 hP_ne)
      obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
      have hk_pos : 1 ≤ k := by by_contra h0; push Not at h0; have hk0 : k = 0 := (by omega); rw [hk0, pow_zero] at hk; linarith
      have hrP : r ∣ Nat.card P := by rw [hk]; exact dvd_pow_self r (by omega)
      have := Nat.dvd_gcd hrP hdvd; rw [hcop_idx] at this; exact hr.ne_one (Nat.dvd_one.mp this)
    have hH_ns : ¬ Group.IsSolvable H := fun hHs => hns (by
      have hP_nilp : Group.IsNilpotent P := P.isPGroup'.isNilpotent
      have hP_solv : Group.IsSolvable P := inferInstance
      have hQ_solv : Group.IsSolvable (G ⧸ (P : Subgroup G)) :=
        Group.isSolvable_of_surjective (f := eH_quot.toMonoidHom) eH_quot.surjective
      exact Group.isSolvable_of_ker_le_range (P : Subgroup G).subtype (QuotientGroup.mk' (P : Subgroup G))
        (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
    have hHR : HasPropertyR H :=
      hasPropertyR_of_mulEquiv eH_quot (hasPropertyR_quotient_proved (P : Subgroup G) hR)
    have hr2 : r ≠ 2 := fun h2 => hH_ns (hFT H (by
      rw [Nat.odd_iff]; subst h2
      rcases Nat.mod_two_eq_zero_or_one (Nat.card H) with h0 | h1
      · exfalso; exact hH_cop (Nat.dvd_of_mod_eq_zero h0)
      · exact h1))
    -- Step 2: Apply Proposition 3.1 to normal Sylow r-subgroup P!
    have hGF : HasConditionF G := (hasConditionF_tfae_proved.1).mpr fun q hq hdvd =>
      (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hR) q hq hdvd)
    have hTab := prop_3_1_normal_sylow_proved r hr hR P hP_norm
    rcases hTab with hP_cyc | ⟨⟨eP2⟩, hPLS⟩ | ⟨f, hf3, ⟨ePf⟩, hTrans⟩ | ⟨hr_eq2, _⟩ | ⟨_, _, ⟨eHeis⟩, _, hDet⟩
    · -- Case 1: P cyclic => Ω_1(P) ◁ G has odd prime order r, contradicting Lemma 5.1(1)!
      exfalso
      obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
      have h1 : 1 < Nat.card P := Finite.one_lt_card_iff_nontrivial.mpr (nontrivial_of_ne_bot_f11 hP_ne)
      have hk1 : 1 ≤ k := by by_contra h0; push Not at h0; have hk0 : k = 0 := (by omega); rw [hk0, pow_zero] at hk; linarith
      obtain ⟨gP, hgP⟩ := hP_cyc.exists_generator
      have hgP_ord : orderOf gP = r ^ k := by rw [orderOf_eq_card_of_forall_mem_zpowers hgP, hk]
      let Ω1 : Subgroup P := Subgroup.zpowers (gP ^ (r ^ (k - 1)))
      have hΩ1_card : Nat.card Ω1 = r := by
        rw [Nat.card_zpowers, orderOf_pow, hgP_ord,
          show r ^ k = r ^ (k - 1) * r by rw [← pow_succ, show k - 1 + 1 = k by omega],
          Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (pow_pos hr.pos (k - 1))]
      have hΩ1_char : Ω1.Characteristic := by
        rw [Subgroup.characteristic_iff_le_comap]; intro φ x hx
        have hx_ord : orderOf x ∣ r := by
          have h1 := orderOf_val_dvd_natCard Ω1 ⟨x, hx⟩; rwa [hΩ1_card] at h1
        have hφx_pow : (φ x) ^ r = 1 := by rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp hx_ord, map_one]
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hgP (φ x))
        have hpow : gP ^ (n * r) = 1 := by rw [zpow_mul, hn]; exact_mod_cast hφx_pow
        have hdvd : (r ^ k : ℤ) ∣ n * r := by
          have hord_int : (orderOf gP : ℤ) = r ^ k := by exact_mod_cast hgP_ord
          rw [← hord_int]; exact orderOf_dvd_iff_zpow_eq_one.mpr hpow
        have hdvd' : (r ^ (k - 1) : ℤ) ∣ n := by
          have hr0 : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
          rw [show (r ^ k : ℤ) = r ^ (k - 1) * r by rw [← pow_succ, show k - 1 + 1 = k by omega]] at hdvd
          exact (mul_dvd_mul_iff_right hr0).mp hdvd
        rcases hdvd' with ⟨m, rfl⟩
        change φ x ∈ Ω1
        have : φ x = (gP ^ (r ^ (k - 1))) ^ m := by
          rw [← hn, ← zpow_natCast, ← zpow_mul]; rfl
        exact this ▸ Subgroup.zpow_mem Ω1 (Subgroup.mem_zpowers _) m
      let N : Subgroup G := Ω1.map (P : Subgroup G).subtype
      have hN_norm : N.Normal := by
        constructor; rintro _ ⟨x, hx, rfl⟩ g
        let φg : MulAut P :=
          { toFun := fun u => ⟨g * u.1 * g⁻¹, hP_norm.conj_mem u.1 u.2 g⟩
            invFun := fun u => ⟨g⁻¹ * u.1 * g, by simpa using hP_norm.conj_mem u.1 u.2 g⁻¹⟩
            left_inv := fun _ => Subtype.ext (by group)
            right_inv := fun _ => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
        exact ⟨φg x, (Subgroup.characteristic_iff_le_comap.mp hΩ1_char φg) hx, rfl⟩
      have hN_card : Nat.card N = r := by
        rw [← Nat.card_congr (Ω1.equivMapOfInjective (P : Subgroup G).subtype Subtype.val_injective).toEquiv, hΩ1_card]
      exact (lem_5_1_rad_basics_12_proved hFT G hns hR).1 N hN_norm r hr hr2 hN_card
    · -- Case 2: P ≃* C_r^2 with punctured-line stability => r = 11, H ≃* SL_2(5), G ≃* F11SqSL2_5!
      -- Build faithful linear representation ρ : H →* GL_2(ZMod r) on P!
      have hconj_mem : ∀ (h : H) (x : P), h.1 * x.1 * h.1⁻¹ ∈ (P : Subgroup G) := fun h x => hP_norm.conj_mem x.1 x.2 h.1
      let actH : H →* MulAut P :=
        { toFun := fun h =>
            { toFun := fun x => ⟨h.1 * x.1 * h.1⁻¹, hconj_mem h x⟩
              invFun := fun x => ⟨h.1⁻¹ * x.1 * h.1, by simpa using hP_norm.conj_mem x.1 x.2 h.1⁻¹⟩
              left_inv := fun x => Subtype.ext (by group)
              right_inv := fun x => Subtype.ext (by group)
              map_mul' := fun a b => Subtype.ext (by change h.1 * (a.1 * b.1) * h.1⁻¹ = (h.1 * a.1 * h.1⁻¹) * (h.1 * b.1 * h.1⁻¹); group) }
          map_one' := by ext x; simp
          map_mul' := fun a b => by ext x; change (a.1 * b.1) * x.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * x.1 * b.1⁻¹) * a.1⁻¹; group }
      have hactH_inj : Function.Injective actH := by
        rw [injective_iff_map_eq_one]; intro h hh
        by_contra hne
        -- Nonidentity h ∈ H has r'-order and commutes with noncyclic P = C_r^2, violating HasConditionF G!
        have hord_pos : 0 < orderOf h.1 := orderOf_pos h.1
        have hord_ne1 : orderOf h.1 ≠ 1 := fun h1 => hne (Subtype.ext (orderOf_eq_one_iff.mp h1))
        obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd hord_ne1
        have hqr : q ≠ r := fun hEq => hH_cop (hEq ▸ dvd_trans hq_dvd (orderOf_val_dvd_natCard H h))
        let z : G := h.1 ^ (orderOf h.1 / q)
        have hz_ord : orderOf z = q := by
          rw [orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hq_dvd)]
          exact Nat.div_div_self hq_dvd hord_pos.ne'
        have hz_comm : ∀ x : P, z * x.1 = x.1 * z := fun x => by
          have h1 : h.1 * x.1 = x.1 * h.1 := by
            have := congr_arg Subtype.val (DFunLike.congr_fun hh x)
            change h.1 * x.1 * h.1⁻¹ = x.1 at this
            calc h.1 * x.1 = (h.1 * x.1 * h.1⁻¹) * h.1 := by group
              _ = x.1 * h.1 := by rw [this]
          exact Commute.pow_left h1 _
        let K : Subgroup G := (P : Subgroup G) ⊔ Subgroup.zpowers z
        have hdisj : (P : Subgroup G) ⊓ Subgroup.zpowers z = ⊥ := by
          rw [eq_bot_iff]; intro y ⟨hyP, hyz⟩
          have hd1 : orderOf y ∣ Nat.card P := orderOf_val_dvd_natCard (P : Subgroup G) ⟨y, hyP⟩
          have hd2 : orderOf y ∣ q := by
            have h1 := orderOf_val_dvd_natCard (Subgroup.zpowers z) ⟨y, hyz⟩
            rwa [Nat.card_zpowers, hz_ord] at h1
          have hcop : Nat.Coprime (Nat.card P) q := by
            obtain ⟨m, hm⟩ := P.isPGroup'.exists_card_eq
            rw [hm]; exact (hr.coprime_iff_not_dvd.mpr fun h => hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm).pow_left m
          exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2)))
        let φK : P × Subgroup.zpowers z →* K :=
          { toFun := fun u => ⟨u.1.1 * u.2.1, Subgroup.mul_mem_sup u.1.2 u.2.2⟩
            map_one' := Subtype.ext (mul_one 1)
            map_mul' := fun u₁ u₂ => Subtype.ext (by
              have hc : u₂.1.1 * u₁.2.1 = u₁.2.1 * u₂.1.1 := by
                obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp u₁.2.2
                rw [← hn]; exact (Commute.zpow_left (hz_comm u₂.1) n).symm
              change u₁.1.1 * u₂.1.1 * (u₁.2.1 * u₂.2.1) = u₁.1.1 * u₁.2.1 * (u₂.1.1 * u₂.2.1)
              rw [mul_assoc u₁.1.1, ← mul_assoc u₂.1.1, hc]; group) }
        have hφK_inj : Function.Injective φK := by
          rw [injective_iff_map_eq_one]; rintro ⟨a, b⟩ h1
          have heq : a.1 * b.1 = 1 := congr_arg Subtype.val h1
          have ha1 : a.1 = 1 := Subgroup.mem_bot.mp (hdisj ▸ ⟨a.2, (eq_inv_of_mul_eq_one_left heq) ▸ Subgroup.inv_mem _ b.2⟩)
          rw [ha1, one_mul] at heq; exact Prod.ext (Subtype.ext ha1) (Subtype.ext heq)
        have hφK_surj : Function.Surjective φK := fun ⟨y, hy⟩ => by
          have hy' : y ∈ (((P : Subgroup G) ⊔ Subgroup.zpowers z : Subgroup G) : Set G) := hy
          rw [Subgroup.normal_mul (P : Subgroup G) _] at hy'
          rcases Set.mem_mul.mp hy' with ⟨a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
        let eK : P × Subgroup.zpowers z ≃* K := MulEquiv.ofBijective φK ⟨hφK_inj, hφK_surj⟩
        have hK_ab : IsMulCommutative K := by
          have hP_ab : IsMulCommutative P := ⟨⟨fun a b => eP2.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
          have hz_ab : IsMulCommutative (Subgroup.zpowers z) := ⟨⟨fun a b => Subtype.ext (by
            obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp a.2
            obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp b.2
            change a.1 * b.1 = b.1 * a.1; rw [← hm, ← hn, ← zpow_add, ← zpow_add, add_comm])⟩⟩
          exact ⟨⟨fun a b => eK.symm.injective (by
            rw [map_mul, map_mul]; exact Prod.ext (hP_ab.is_comm.comm _ _) (hz_ab.is_comm.comm _ _))⟩⟩
        have hK_card : Nat.card K = r ^ 2 * q := by
          rw [← Nat.card_congr eK.toEquiv, Nat.card_prod, Nat.card_congr eP2.toEquiv, Nat.card_zpowers, hz_ord,
            Nat.card_eq_fintype_card]; simp [ZMod.card]
        have hK_nilp : Group.IsNilpotent K := by
          let : CommGroup K := { (inferInstance : Group K) with mul_comm := hK_ab.is_comm.comm }
          exact inferInstance
        have hK_cyc : IsCyclic K := hGF K hK_nilp ⟨r, q, hr, hq, hqr.symm,
          by rw [hK_card]; exact dvd_mul_of_dvd_left (dvd_pow_self r (by decide)) q,
          by rw [hK_card]; exact dvd_mul_left q _⟩
        -- Yet P ≃* C_r^2 ≤ K is noncyclic (exponent r < r^2 = |P|)!
        have hP_cyc : IsCyclic P := by
          let embP : P ≃* (P : Subgroup G).subgroupOf K :=
            { toFun := fun a => ⟨⟨a.1, Subgroup.mem_sup_left a.2⟩, a.2⟩
              invFun := fun a => ⟨a.1.1, a.2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
          exact isCyclic_of_surjective embP.symm.toMonoidHom embP.symm.surjective
        obtain ⟨g0, hg0⟩ := hP_cyc.exists_generator
        have hord : orderOf g0 = r ^ 2 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_congr eP2.toEquiv, Nat.card_eq_fintype_card]; simp [ZMod.card]
        have hg0_r : g0 ^ r = 1 := eP2.injective (by
          rw [map_pow, map_one]; apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]
          ext i; simp [nsmul_eq_mul, ZMod.natCast_self])
        have hdvd := orderOf_dvd_of_pow_eq_one hg0_r
        rw [hord] at hdvd; have hle := Nat.le_of_dvd hr.pos hdvd; nlinarith [hr.two_le]
      -- Linearize actH via eP2 into ρ : H →* GL_2(ZMod r)!
      let toLinH (h : H) : (Fin 2 → ZMod r) →ₗ[ZMod r] (Fin 2 → ZMod r) :=
        { toFun := fun v => Multiplicative.toAdd (eP2 (actH h (eP2.symm (Multiplicative.ofAdd v))))
          map_add' := fun u v => by rw [ofAdd_add, map_mul, map_mul, map_mul, toAdd_mul]
          map_smul' := fun c v => by
            change Multiplicative.toAdd (eP2 (actH h (eP2.symm (Multiplicative.ofAdd (c • v))))) =
              c • Multiplicative.toAdd (eP2 (actH h (eP2.symm (Multiplicative.ofAdd v))))
            have hcv : c • v = c.val • v := by ext i; simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
            rw [hcv, ofAdd_nsmul, map_pow, map_pow, map_pow, toAdd_pow]
            ext i; simp [nsmul_eq_mul, ZMod.natCast_zmod_val] }
      let ρ : H →* Matrix.GeneralLinearGroup (Fin 2) (ZMod r) :=
        { toFun := fun h =>
            { val := LinearMap.toMatrix' (toLinH h)
              inv := LinearMap.toMatrix' (toLinH h⁻¹)
              val_inv := by
                rw [← LinearMap.toMatrix'_mul]
                have hcomp : toLinH h * toLinH h⁻¹ = LinearMap.id := by
                  apply LinearMap.ext; intro v; ext i
                  change Multiplicative.toAdd (eP2 (actH h (eP2.symm (eP2 (actH h⁻¹ (eP2.symm (Multiplicative.ofAdd v))))))) i = v i
                  rw [eP2.symm_apply_apply, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; simp
                rw [hcomp, LinearMap.toMatrix'_id]
              inv_val := by
                rw [← LinearMap.toMatrix'_mul]
                have hcomp : toLinH h⁻¹ * toLinH h = LinearMap.id := by
                  apply LinearMap.ext; intro v; ext i
                  change Multiplicative.toAdd (eP2 (actH h⁻¹ (eP2.symm (eP2 (actH h (eP2.symm (Multiplicative.ofAdd v))))))) i = v i
                  rw [eP2.symm_apply_apply, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; simp
                rw [hcomp, LinearMap.toMatrix'_id] }
          map_one' := Units.ext (by
            have : toLinH 1 = LinearMap.id := by apply LinearMap.ext; intro v; ext i; simp [toLinH]
            change LinearMap.toMatrix' (toLinH 1) = 1; rw [this, LinearMap.toMatrix'_id])
          map_mul' := fun a b => Units.ext (by
            change LinearMap.toMatrix' (toLinH (a * b)) = LinearMap.toMatrix' (toLinH a) * LinearMap.toMatrix' (toLinH b)
            rw [← LinearMap.toMatrix'_mul]; congr 1; apply LinearMap.ext; intro v; ext i
            simp [toLinH, map_mul]) }
      have hρ_action : ∀ (h : H) (x : P), eP2 (actH h x) = gl2VecAction r (ρ h) (eP2 x) := fun h x => by
        apply Multiplicative.toAdd.injective
        change Multiplicative.toAdd (eP2 (actH h x)) = (LinearMap.toMatrix' (toLinH h)).mulVec (Multiplicative.toAdd (eP2 x))
        rw [LinearMap.toMatrix'_mulVec]; dsimp only [toLinH]; simp
      have hρ_inj : Function.Injective ρ := fun a b hab => hactH_inj (by
        apply MulEquiv.ext; intro x; apply eP2.injective; rw [hρ_action, hρ_action, hab])
      let eHρ : H ≃* ρ.range := MulEquiv.ofBijective ρ.rangeRestrict
        ⟨fun a b h => hρ_inj (congr_arg Subtype.val h), ρ.rangeRestrict_surjective⟩
      have hρ_ns : ¬ Group.IsSolvable ρ.range := fun hs => hH_ns (Group.isSolvable_of_surjective (f := eHρ.symm.toMonoidHom) eHρ.symm.surjective)
      have hρ_cop : ¬ r ∣ Nat.card ρ.range := by rwa [← Nat.card_congr eHρ.toEquiv]
      have hρ_R : HasPropertyR ρ.range := hasPropertyR_of_mulEquiv eHρ.symm hHR
      obtain ⟨_, ⟨eρSL5⟩, hρ_det1⟩ := nonsolv_coprime_gl2_eq_sl2_5 hDick r hr2 ρ.range hρ_ns hρ_cop hρ_R
      have hH_card120 : Nat.card H = 120 := by
        rw [Nat.card_congr eHρ.toEquiv, Nat.card_congr eρSL5.toEquiv, sl2_5_card]
      -- ρ.range acts FREELY on (Fin 2 → ZMod r) \ {0}!
      have hρ_free : ∀ (g : ρ.range) (v : Fin 2 → ZMod r), v ≠ 0 → g.1.1.mulVec v = v → g = 1 := by
        intro g v hv hgv
        -- Since det g = 1 and g fixes v ≠ 0, (g - 1)^2 = 0, so g^r = 1, hence orderOf g ∣ r, forcing g = 1!
        have hdet : g.1.1.det = 1 := hρ_det1 g
        have htr : g.1.1 0 0 + g.1.1 1 1 = 2 := by
          -- Det(g - 1) = 0 since (g - 1) v = 0 and v ≠ 0!
          have hsub0 : (g.1.1 - 1).mulVec v = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hgv, sub_self]
          have hdet0 : (g.1.1 - 1).det = 0 := by
            by_contra hne
            have hunit : IsUnit (g.1.1 - 1) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne)
            exact hv (Matrix.mulVec_injective_of_isUnit hunit (show (g.1.1 - 1).mulVec v = (g.1.1 - 1).mulVec 0 by rw [hsub0, Matrix.mulVec_zero]))
          rw [Matrix.det_fin_two] at hdet0 hdet
          simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
            zero_ne_one, one_ne_zero, sub_zero] at hdet0
          linear_combination hdet - hdet0
        have hnilp : (g.1.1 - 1) * (g.1.1 - 1) = 0 := by
          have hCH : g.1.1 * g.1.1 - (g.1.1 0 0 + g.1.1 1 1) • g.1.1 + g.1.1.det • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) = 0 := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring
          rw [htr, hdet, one_smul] at hCH
          ext i j; have hij := congr_fun (congr_fun hCH i) j
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
          linear_combination hij
        let Ng := g.1.1 - 1
        have hgNg : g.1.1 = 1 + Ng := by dsimp only [Ng]; abel
        have hpow_g : ∀ n : ℕ, g.1.1 ^ n = 1 + (n : ZMod r) • Ng := fun n => by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, ih, hgNg, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, Matrix.smul_mul, hnilp, smul_zero, add_zero]
            push_cast; rw [add_smul, one_smul]; abel
        have hgr : g ^ r = 1 := Subtype.ext (Units.ext (by
          change g.1.1 ^ r = 1; rw [hpow_g r, ZMod.natCast_self, zero_smul, add_zero]))
        have hd1 : orderOf g ∣ r := orderOf_dvd_of_pow_eq_one hgr
        have hd2 : orderOf g ∣ Nat.card ρ.range := by
          let _ : Fintype ρ.range := Fintype.ofFinite ρ.range
          rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
        have hcop : Nat.Coprime r (Nat.card ρ.range) := hr.coprime_iff_not_dvd.mpr hρ_cop
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2))
      -- Use ActionPuncturedLineStable to find an element of order r - 1 in ρ.range ≃* SL_2(5)!
      have hr_eq11 : r = 11 := by
        let ζr : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
        let ζru : ℂˣ := Units.mk0 ζr (Complex.exp_ne_zero _)
        have hζ_pow : ζr ^ r = 1 := by
          dsimp only [ζr]; rw [← Complex.exp_nat_mul]; push_cast
          have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
          rw [show (r : ℂ) * (2 * ↑Real.pi * Complex.I / r) = 2 * ↑Real.pi * Complex.I by field_simp [hr0]]
          exact Complex.exp_two_pi_mul_I
        have hζu_pow : ζru ^ r = 1 := Units.ext (by simpa [ζru] using hζ_pow)
        have hζ_ne1 : ζr ≠ 1 := by
          intro h; have him := congr_arg Complex.im h; dsimp only [ζr] at him
          rw [show (2 * ↑Real.pi * Complex.I / (r : ℂ)) = ↑(2 * Real.pi / r : ℝ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
          have hr_gt2 : (2 : ℝ) < r := by exact_mod_cast (show 2 < r by have := hr.two_le; omega)
          have hpos : 0 < Real.sin (2 * Real.pi / r) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
            (by rw [div_lt_iff₀ (by positivity : (0 : ℝ) < r)]; nlinarith [Real.pi_pos])
          linarith
        have hζu_ord : orderOf ζru = r := orderOf_eq_prime hζu_pow (fun h => hζ_ne1 (congr_arg Units.val h))
        let μ0 : LinearChar P :=
          { toFun := fun x => ζru ^ (Multiplicative.toAdd (eP2 x) 0).val
            map_one' := by simp
            map_mul' := fun a b => by
              simp only [map_mul, toAdd_mul, Pi.add_apply, ZMod.val_add, ← pow_add]
              have hmod := Nat.div_add_mod ((Multiplicative.toAdd (eP2 a) 0).val + (Multiplicative.toAdd (eP2 b) 0).val) r
              conv_rhs => rw [← hmod, pow_add, pow_mul, hζu_pow, one_pow, one_mul] }
        have hμ0_ne1 : μ0 ≠ 1 := fun h1 => by
          have hv := DFunLike.congr_fun h1 (eP2.symm (Multiplicative.ofAdd ![1, 0]))
          simp only [μ0, MonoidHom.coe_mk, OneHom.coe_mk, eP2.apply_symm_apply, toAdd_ofAdd,
            Matrix.cons_val_zero, MonoidHom.one_apply] at hv
          have h1v : (1 : ZMod r).val = 1 := ZMod.val_one r
          rw [h1v, pow_one] at hv; exact hζ_ne1 (congr_arg Units.val hv)
        -- Pick a primitive root k0 generating (ZMod r)ˣ (order r - 1)!
        obtain ⟨k0, hk0⟩ := (inferInstance : IsCyclic (ZMod r)ˣ).exists_generator
        have hk0_ord : orderOf k0 = r - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hk0, Nat.card_eq_fintype_card, ZMod.card_units]
        obtain ⟨nN, hnN⟩ := hPLS μ0 hμ0_ne1 k0
        -- Write nN.1 = p * h (p ∈ P, h ∈ H); since P is abelian, p acts trivially on P, so h realizes the same scaling!
        have hnN_mem : nN.1 ∈ (((P : Subgroup G) ⊔ H : Subgroup G) : Set G) := hPH_top ▸ Subgroup.mem_top nN.1
        rw [Subgroup.normal_mul (P : Subgroup G) H] at hnN_mem
        rcases Set.mem_mul.mp hnN_mem with ⟨p, hp, h, hh, hph⟩
        have hh_scale : ∀ x : P, μ0 (actH ⟨h, hh⟩ x) = (μ0 x) ^ k0.val.val := fun x => by
          have h1 := congr_fun hnN x
          have hP_ab : IsMulCommutative P := ⟨⟨fun a b => eP2.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
          have hact_eq : normalizerConjAction (P : Subgroup G) nN x = actH ⟨h, hh⟩ x := Subtype.ext (by
            change nN.1 * x.1 * nN.1⁻¹ = h * x.1 * h⁻¹
            rw [← hph]
            have hcomm_p : p * (h * x.1 * h⁻¹) = (h * x.1 * h⁻¹) * p :=
              congr_arg Subtype.val (hP_ab.is_comm.comm ⟨p, hp⟩ (actH ⟨h, hh⟩ x))
            calc p * h * x.1 * (p * h)⁻¹ = p * (h * x.1 * h⁻¹) * p⁻¹ := by group
              _ = (h * x.1 * h⁻¹) * p * p⁻¹ := by rw [hcomm_p]
              _ = h * x.1 * h⁻¹ := by group)
          rwa [hact_eq] at h1
        -- Translate hh_scale into matrix entries of A := (ρ ⟨h, hh⟩).1: row 0 is (k0, 0)!
        let g0 : ρ.range := ⟨ρ ⟨h, hh⟩, ⟨⟨h, hh⟩, rfl⟩⟩
        have hg0_row0 : g0.1.1 0 0 = (k0 : ZMod r) ∧ g0.1.1 0 1 = 0 := by
          constructor
          · have hv := hh_scale (eP2.symm (Multiplicative.ofAdd ![1, 0]))
            have hL : μ0 (actH ⟨h, hh⟩ (eP2.symm (Multiplicative.ofAdd ![1, 0]))) = ζru ^ (g0.1.1 0 0).val := by
              change ζru ^ (Multiplicative.toAdd (eP2 (actH ⟨h, hh⟩ _)) 0).val = _
              rw [hρ_action, eP2.apply_symm_apply]; congr 2
              simp [g0, gl2VecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            have hR : (μ0 (eP2.symm (Multiplicative.ofAdd ![1, 0]))) ^ k0.val.val = ζru ^ (k0.val).val := by
              change (ζru ^ (Multiplicative.toAdd (eP2 (eP2.symm (Multiplicative.ofAdd ![1, 0]))) 0).val) ^ k0.val.val = _
              rw [eP2.apply_symm_apply]; simp [ZMod.val_one]
            rw [hL, hR] at hv
            have hmod := pow_eq_pow_iff_modEq.mp hv
            rw [hζu_ord, Nat.ModEq, Nat.mod_eq_of_lt (g0.1.1 0 0).val_lt, Nat.mod_eq_of_lt k0.val.val_lt] at hmod
            exact ZMod.val_injective r hmod
          · have hv := hh_scale (eP2.symm (Multiplicative.ofAdd ![0, 1]))
            have hL : μ0 (actH ⟨h, hh⟩ (eP2.symm (Multiplicative.ofAdd ![0, 1]))) = ζru ^ (g0.1.1 0 1).val := by
              change ζru ^ (Multiplicative.toAdd (eP2 (actH ⟨h, hh⟩ _)) 0).val = _
              rw [hρ_action, eP2.apply_symm_apply]; congr 2
              simp [g0, gl2VecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            have hR : (μ0 (eP2.symm (Multiplicative.ofAdd ![0, 1]))) ^ k0.val.val = 1 := by
              change (ζru ^ (Multiplicative.toAdd (eP2 (eP2.symm (Multiplicative.ofAdd ![0, 1]))) 0).val) ^ k0.val.val = 1
              rw [eP2.apply_symm_apply]; simp
            rw [hL, hR] at hv
            have hdvd := orderOf_dvd_of_pow_eq_one hv; rw [hζu_ord] at hdvd
            have h0 : (g0.1.1 0 1).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (g0.1.1 0 1).val_lt
            exact (ZMod.val_eq_zero _).mp h0
        -- Since g0.1.1 = [[k0, 0], [*, k0⁻¹]] (det = 1), g0^n has (0,0)-entry k0^n, so r - 1 ∣ orderOf g0!
        have hpow_00 : ∀ n : ℕ, (g0.1.1 ^ n) 0 0 = (k0 : ZMod r) ^ n ∧ (g0.1.1 ^ n) 0 1 = 0 := fun n => by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, pow_succ]
            constructor
            · simp [Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2, hg0_row0.1]
            · simp [Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2, hg0_row0.2]
        have hr1_dvd : (r - 1) ∣ orderOf g0 := by
          rw [← hk0_ord, orderOf_dvd_iff_pow_eq_one]
          apply Units.ext; change (k0 : ZMod r) ^ orderOf g0 = 1
          rw [← (hpow_00 (orderOf g0)).1]
          have h1 : g0.1.1 ^ orderOf g0 = 1 := congr_arg (fun u : ρ.range => u.1.1) (pow_orderOf_eq_one g0)
          rw [h1]; simp
        have hord_g0_mem := sl2_5_orderOf_mem (eρSL5 g0)
        have hord_g0_eq := orderOf_injective eρSL5.toMonoidHom eρSL5.injective g0
        change orderOf (eρSL5 g0) = orderOf g0 at hord_g0_eq
        rw [hord_g0_eq] at hord_g0_mem
        have hr_le11 : r ≤ 11 := by
          have hle := Nat.le_of_dvd (orderOf_pos g0) hr1_dvd
          rcases hord_g0_mem with h | h | h | h | h | h | h <;> omega
        have hr_not_dvd120 : ¬ r ∣ 120 := hH_card120 ▸ hH_cop
        have h5_dvd_SLr : 5 ∣ Nat.card (SL(2, ZMod r)) := by
          let embSL : ρ.range →* SL(2, ZMod r) :=
            { toFun := fun u => ⟨u.1.1, hρ_det1 u⟩
              map_one' := rfl, map_mul' := fun _ _ => rfl }
          have hemb_inj : Function.Injective embSL := fun a b h => Subtype.ext (Units.ext (congr_arg Subtype.val h))
          have hdvd := Subgroup.card_subgroup_dvd_card embSL.range
          rw [← Nat.card_congr (MulEquiv.ofBijective embSL.rangeRestrict ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), embSL.rangeRestrict_surjective⟩).toEquiv,
            ← Nat.card_congr eHρ.toEquiv, hH_card120] at hdvd
          exact dvd_trans (by decide : 5 ∣ 120) hdvd
        -- Check all odd primes r ≤ 11: only r = 11 has ¬ r ∣ 120 and 5 ∣ |SL(2, ZMod r)|!
        have hr_ge3 : 3 ≤ r := by have := hr.two_le; omega
        interval_cases r
        · exfalso; exact hr_not_dvd120 (by decide)
        · exfalso; exact (by decide : ¬ Nat.Prime 4) hr
        · exfalso; exact hr_not_dvd120 (by decide)
        · exfalso; exact (by decide : ¬ Nat.Prime 6) hr
        · exfalso; rw [card_SL2_zmod 7] at h5_dvd_SLr; exact (by decide : ¬ 5 ∣ 7 * (7 ^ 2 - 1)) h5_dvd_SLr
        · exfalso; exact (by decide : ¬ Nat.Prime 8) hr
        · exfalso; exact (by decide : ¬ Nat.Prime 9) hr
        · exfalso; exact (by decide : ¬ Nat.Prime 10) hr
        · rfl
      -- Now r = 11! Conjugate ρ.range in GL_2(11) to SL2_5_in_SL2_11 via hDick.2 and assemble G ≃* F11SqSL2_5!
      subst hr_eq11
      let S11 : Subgroup (SL(2, ZMod 11)) :=
        { carrier := {A | Matrix.SpecialLinearGroup.toGL A ∈ ρ.range}
          one_mem' := by change Matrix.SpecialLinearGroup.toGL 1 ∈ ρ.range; rw [map_one]; exact ρ.range.one_mem
          mul_mem' := fun {A B} hA hB => by
            change Matrix.SpecialLinearGroup.toGL (A * B) ∈ ρ.range; rw [map_mul]; exact ρ.range.mul_mem hA hB
          inv_mem' := fun {A} hA => by
            change Matrix.SpecialLinearGroup.toGL A⁻¹ ∈ ρ.range; rw [map_inv]; exact ρ.range.inv_mem hA }
      let eρS11 : ρ.range ≃* S11 :=
        { toFun := fun u => ⟨⟨u.1.1, hρ_det1 u⟩, by
            have hEq : Matrix.SpecialLinearGroup.toGL ⟨u.1.1, hρ_det1 u⟩ = u.1 := Units.ext rfl
            change Matrix.SpecialLinearGroup.toGL ⟨u.1.1, hρ_det1 u⟩ ∈ ρ.range
            rw [hEq]; exact u.2⟩
          invFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A.1, A.2⟩
          left_inv := fun u => Subtype.ext (Units.ext rfl)
          right_inv := fun A => Subtype.ext (Subtype.ext rfl)
          map_mul' := fun _ _ => rfl }
      obtain ⟨gC, hgC⟩ := hDick.2 S11 ⟨eρS11.symm.trans eρSL5⟩
      -- Build conjugated isomorphism eP11 : P ≃* Multiplicative (Fin 2 → ZMod 11) and eH11 : H ≃* SL2_5_in_SL2_11!
      let eP11 : P ≃* Multiplicative (Fin 2 → ZMod 11) := eP2.trans (gl2VecAction 11 gC)
      have hconj_mem11 : ∀ h : H, gC * ρ h * gC⁻¹ ∈ SL2_5_in_SL2_11.map (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod 11)) := fun h => by
        rw [← hgC]
        have hEq : Matrix.SpecialLinearGroup.toGL ⟨(ρ h).1, hρ_det1 ⟨ρ h, ⟨h, rfl⟩⟩⟩ = ρ h := Units.ext rfl
        refine ⟨Matrix.SpecialLinearGroup.toGL ⟨(ρ h).1, hρ_det1 ⟨ρ h, ⟨h, rfl⟩⟩⟩, ?_, ?_⟩
        · exact ⟨⟨(ρ h).1, hρ_det1 ⟨ρ h, ⟨h, rfl⟩⟩⟩, by
            change Matrix.SpecialLinearGroup.toGL ⟨(ρ h).1, _⟩ ∈ ρ.range
            rw [hEq]; exact ⟨h, rfl⟩, rfl⟩
        · change gC * Matrix.SpecialLinearGroup.toGL ⟨(ρ h).1, hρ_det1 ⟨ρ h, ⟨h, rfl⟩⟩⟩ * gC⁻¹ = gC * ρ h * gC⁻¹
          rw [hEq]
      have htoGL_inj : Function.Injective (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod 11)) := fun A B h =>
        Subtype.ext (congr_arg Units.val h)
      let eH11_fun : H → SL2_5_in_SL2_11 := fun h =>
        ⟨(hconj_mem11 h).choose, (hconj_mem11 h).choose_spec.1⟩
      have heH11_spec : ∀ h : H, Matrix.SpecialLinearGroup.toGL (eH11_fun h).1 = gC * ρ h * gC⁻¹ := fun h =>
        (hconj_mem11 h).choose_spec.2
      let φH11 : H →* SL2_5_in_SL2_11 :=
        { toFun := eH11_fun
          map_one' := Subtype.ext (htoGL_inj (by
            change Matrix.SpecialLinearGroup.toGL (eH11_fun 1).1 = Matrix.SpecialLinearGroup.toGL 1
            rw [heH11_spec 1, map_one, map_one, mul_one, mul_inv_cancel]))
          map_mul' := fun a b => Subtype.ext (htoGL_inj (by
            rw [Subgroup.coe_mul, map_mul, heH11_spec, heH11_spec, heH11_spec, map_mul]; group)) }
      have hφH11_inj : Function.Injective φH11 := fun a b hab => hρ_inj (by
        have h1 : Matrix.SpecialLinearGroup.toGL (eH11_fun a).1 = Matrix.SpecialLinearGroup.toGL (eH11_fun b).1 :=
          congr_arg (fun u : SL2_5_in_SL2_11 => Matrix.SpecialLinearGroup.toGL u.1) hab
        rw [heH11_spec, heH11_spec] at h1
        exact mul_left_cancel (mul_right_cancel h1))
      have hφH11_bij := bijective_of_injective_of_card_eq hφH11_inj (hH_card120.trans card_and_free_trans_SL2_5_in_SL2_11.1.symm)
      let eH11 : H ≃* SL2_5_in_SL2_11 := MulEquiv.ofBijective φH11 hφH11_bij
      have he11_act : ∀ (h : H) (x : P), eP11 (actH h x) = sl2_5_vecAction (eH11 h) (eP11 x) := fun h x => by
        change gl2VecAction 11 gC (eP2 (actH h x)) =
          gl2VecAction 11 (Matrix.SpecialLinearGroup.toGL (eH11_fun h).1) (gl2VecAction 11 gC (eP2 x))
        rw [hρ_action, heH11_spec h, ← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul]
        congr 2; group
      -- Assemble G ≃* F11SqSL2_5!
      let φG : F11SqSL2_5 →* G :=
        { toFun := fun q => (eP11.symm q.left).1 * (eH11.symm q.right).1
          map_one' := by simp
          map_mul' := fun q₁ q₂ => by
            change (eP11.symm (q₁.left * sl2_5_vecAction q₁.right q₂.left)).1 * (eH11.symm (q₁.right * q₂.right)).1 =
              ((eP11.symm q₁.left).1 * (eH11.symm q₁.right).1) * ((eP11.symm q₂.left).1 * (eH11.symm q₂.right).1)
            have hconj : (eH11.symm q₁.right).1 * (eP11.symm q₂.left).1 * (eH11.symm q₁.right).1⁻¹ =
                (eP11.symm (sl2_5_vecAction q₁.right q₂.left)).1 := by
              have h1 := he11_act (eH11.symm q₁.right) (eP11.symm q₂.left)
              rw [eH11.apply_symm_apply, eP11.apply_symm_apply] at h1
              exact congr_arg Subtype.val (eP11.injective (h1.trans (eP11.apply_symm_apply _).symm))
            rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, ← hconj]; group }
      have hφG_inj : Function.Injective φG := by
        rw [injective_iff_map_eq_one]; intro q hq
        have h1 : (eP11.symm q.left).1 * (eH11.symm q.right).1 = 1 := hq
        have hmem : (eP11.symm q.left).1 ∈ (P : Subgroup G) ⊓ H :=
          ⟨(eP11.symm q.left).2, (eq_inv_of_mul_eq_one_left h1) ▸ H.inv_mem (eH11.symm q.right).2⟩
        rw [hPH_bot, Subgroup.mem_bot] at hmem
        have hL : q.left = 1 := by have : eP11.symm q.left = 1 := Subtype.ext hmem; simpa using congr_arg eP11 this
        have hR : q.right = 1 := by rw [hmem, one_mul] at h1; have : eH11.symm q.right = 1 := Subtype.ext h1; simpa using congr_arg eH11 this
        exact SemidirectProduct.ext hL hR
      have hφG_surj : Function.Surjective φG := fun g => by
        have hg : g ∈ (((P : Subgroup G) ⊔ H : Subgroup G) : Set G) := hPH_top ▸ Subgroup.mem_top g
        rw [Subgroup.normal_mul (P : Subgroup G) H] at hg
        rcases Set.mem_mul.mp hg with ⟨p, hp, h, hh, rfl⟩
        refine ⟨⟨eP11 ⟨p, hp⟩, eH11 ⟨h, hh⟩⟩, ?_⟩
        change (eP11.symm (eP11 ⟨p, hp⟩)).1 * (eH11.symm (eH11 ⟨h, hh⟩)).1 = p * h; simp
      exact ⟨(MulEquiv.ofBijective φG ⟨hφG_inj, hφG_surj⟩).symm⟩
    · -- Case 3: P ≃* C_r^f (f ≥ 3) with ActionTransitiveOnPuncturedDual => Hering contradiction!
      exfalso
      have hconj_mem : ∀ (h : H) (x : P), h.1 * x.1 * h.1⁻¹ ∈ (P : Subgroup G) := fun h x => hP_norm.conj_mem x.1 x.2 h.1
      let actH : H →* MulAut P :=
        { toFun := fun h =>
            { toFun := fun x => ⟨h.1 * x.1 * h.1⁻¹, hconj_mem h x⟩
              invFun := fun x => ⟨h.1⁻¹ * x.1 * h.1, by simpa using hP_norm.conj_mem x.1 x.2 h.1⁻¹⟩
              left_inv := fun x => Subtype.ext (by group)
              right_inv := fun x => Subtype.ext (by group)
              map_mul' := fun a b => Subtype.ext (by change h.1 * (a.1 * b.1) * h.1⁻¹ = (h.1 * a.1 * h.1⁻¹) * (h.1 * b.1 * h.1⁻¹); group) }
          map_one' := by ext x; simp
          map_mul' := fun a b => by ext x; change (a.1 * b.1) * x.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * x.1 * b.1⁻¹) * a.1⁻¹; group }
      have hactH_inj : Function.Injective actH := by
        rw [injective_iff_map_eq_one]; intro h hh
        by_contra hne
        have hord_pos : 0 < orderOf h.1 := orderOf_pos h.1
        have hord_ne1 : orderOf h.1 ≠ 1 := fun h1 => hne (Subtype.ext (orderOf_eq_one_iff.mp h1))
        obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd hord_ne1
        have hqr : q ≠ r := fun hEq => hH_cop (hEq ▸ dvd_trans hq_dvd (orderOf_val_dvd_natCard H h))
        let z : G := h.1 ^ (orderOf h.1 / q)
        have hz_ord : orderOf z = q := by
          rw [orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hq_dvd)]; exact Nat.div_div_self hq_dvd hord_pos.ne'
        have hz_comm : ∀ x : P, z * x.1 = x.1 * z := fun x => by
          have h1 : h.1 * x.1 = x.1 * h.1 := by
            have := congr_arg Subtype.val (DFunLike.congr_fun hh x)
            change h.1 * x.1 * h.1⁻¹ = x.1 at this
            calc h.1 * x.1 = (h.1 * x.1 * h.1⁻¹) * h.1 := by group
              _ = x.1 * h.1 := by rw [this]
          exact Commute.pow_left h1 _
        let K : Subgroup G := (P : Subgroup G) ⊔ Subgroup.zpowers z
        have hdisj : (P : Subgroup G) ⊓ Subgroup.zpowers z = ⊥ := by
          rw [eq_bot_iff]; intro y ⟨hyP, hyz⟩
          have hd1 : orderOf y ∣ Nat.card P := orderOf_val_dvd_natCard (P : Subgroup G) ⟨y, hyP⟩
          have hd2 : orderOf y ∣ q := by
            have h1 := orderOf_val_dvd_natCard (Subgroup.zpowers z) ⟨y, hyz⟩
            rwa [Nat.card_zpowers, hz_ord] at h1
          have hcop : Nat.Coprime (Nat.card P) q := by
            obtain ⟨m, hm⟩ := P.isPGroup'.exists_card_eq
            rw [hm]; exact (hr.coprime_iff_not_dvd.mpr fun h => hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm).pow_left m
          exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2)))
        let φK : P × Subgroup.zpowers z →* K :=
          { toFun := fun u => ⟨u.1.1 * u.2.1, Subgroup.mul_mem_sup u.1.2 u.2.2⟩
            map_one' := Subtype.ext (mul_one 1)
            map_mul' := fun u₁ u₂ => Subtype.ext (by
              have hc : u₂.1.1 * u₁.2.1 = u₁.2.1 * u₂.1.1 := by
                obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp u₁.2.2
                rw [← hn]; exact (Commute.zpow_left (hz_comm u₂.1) n).symm
              change u₁.1.1 * u₂.1.1 * (u₁.2.1 * u₂.2.1) = u₁.1.1 * u₁.2.1 * (u₂.1.1 * u₂.2.1)
              rw [mul_assoc u₁.1.1, ← mul_assoc u₂.1.1, hc]; group) }
        have hφK_inj : Function.Injective φK := by
          rw [injective_iff_map_eq_one]; rintro ⟨a, b⟩ h1
          have heq : a.1 * b.1 = 1 := congr_arg Subtype.val h1
          have ha1 : a.1 = 1 := Subgroup.mem_bot.mp (hdisj ▸ ⟨a.2, (eq_inv_of_mul_eq_one_left heq) ▸ Subgroup.inv_mem _ b.2⟩)
          rw [ha1, one_mul] at heq; exact Prod.ext (Subtype.ext ha1) (Subtype.ext heq)
        have hφK_surj : Function.Surjective φK := fun ⟨y, hy⟩ => by
          have hy' : y ∈ (((P : Subgroup G) ⊔ Subgroup.zpowers z : Subgroup G) : Set G) := hy
          rw [Subgroup.normal_mul (P : Subgroup G) _] at hy'
          rcases Set.mem_mul.mp hy' with ⟨a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
        let eK : P × Subgroup.zpowers z ≃* K := MulEquiv.ofBijective φK ⟨hφK_inj, hφK_surj⟩
        have hK_ab : IsMulCommutative K := by
          have hP_ab : IsMulCommutative P := ⟨⟨fun a b => ePf.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
          have hz_ab : IsMulCommutative (Subgroup.zpowers z) := ⟨⟨fun a b => Subtype.ext (by
            obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp a.2
            obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp b.2
            change a.1 * b.1 = b.1 * a.1; rw [← hm, ← hn, ← zpow_add, ← zpow_add, add_comm])⟩⟩
          exact ⟨⟨fun a b => eK.symm.injective (by
            rw [map_mul, map_mul]; exact Prod.ext (hP_ab.is_comm.comm _ _) (hz_ab.is_comm.comm _ _))⟩⟩
        have hK_card : Nat.card K = r ^ f * q := by
          rw [← Nat.card_congr eK.toEquiv, Nat.card_prod, Nat.card_congr ePf.toEquiv, Nat.card_zpowers, hz_ord,
            Nat.card_eq_fintype_card]; simp [ZMod.card]
        have hK_nilp : Group.IsNilpotent K := by
          let : CommGroup K := { (inferInstance : Group K) with mul_comm := hK_ab.is_comm.comm }
          exact inferInstance
        have hK_cyc : IsCyclic K := hGF K hK_nilp ⟨r, q, hr, hq, hqr.symm,
          by rw [hK_card]; exact dvd_mul_of_dvd_left (dvd_pow_self r (by omega)) q,
          by rw [hK_card]; exact dvd_mul_left q _⟩
        have hP_cyc : IsCyclic P := by
          let embP : P ≃* (P : Subgroup G).subgroupOf K :=
            { toFun := fun a => ⟨⟨a.1, Subgroup.mem_sup_left a.2⟩, a.2⟩, invFun := fun a => ⟨a.1.1, a.2⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
          exact isCyclic_of_surjective embP.symm.toMonoidHom embP.symm.surjective
        obtain ⟨g0, hg0⟩ := hP_cyc.exists_generator
        have hord : orderOf g0 = r ^ f := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_congr ePf.toEquiv, Nat.card_eq_fintype_card]; simp [ZMod.card]
        have hg0_r : g0 ^ r = 1 := ePf.injective (by
          rw [map_pow, map_one]; apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]
          ext i; simp [nsmul_eq_mul, ZMod.natCast_self])
        have hdvd := orderOf_dvd_of_pow_eq_one hg0_r
        rw [hord] at hdvd; have hle := Nat.le_of_dvd hr.pos hdvd
        have hge : r ^ 2 ≤ r ^ f := Nat.pow_le_pow_right hr.pos (by omega)
        nlinarith [hr.two_le]
      -- Contragredient representation ρ* : H →* GL_f(ZMod r): h ↦ (M_h⁻¹)ᵀ!
      let toLinH (h : H) : (Fin f → ZMod r) →ₗ[ZMod r] (Fin f → ZMod r) :=
        { toFun := fun v => Multiplicative.toAdd (ePf (actH h (ePf.symm (Multiplicative.ofAdd v))))
          map_add' := fun u v => by rw [ofAdd_add, map_mul, map_mul, map_mul, toAdd_mul]
          map_smul' := fun c v => by
            change Multiplicative.toAdd (ePf (actH h (ePf.symm (Multiplicative.ofAdd (c • v))))) =
              c • Multiplicative.toAdd (ePf (actH h (ePf.symm (Multiplicative.ofAdd v))))
            have hcv : c • v = c.val • v := by ext i; simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
            rw [hcv, ofAdd_nsmul, map_pow, map_pow, map_pow, toAdd_pow]
            ext i; simp [nsmul_eq_mul, ZMod.natCast_zmod_val] }
      let ρDual : H →* Matrix.GeneralLinearGroup (Fin f) (ZMod r) :=
        { toFun := fun h =>
            { val := (LinearMap.toMatrix' (toLinH h⁻¹))ᵀ
              inv := (LinearMap.toMatrix' (toLinH h))ᵀ
              val_inv := by
                rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_mul]
                have hcomp : toLinH h * toLinH h⁻¹ = LinearMap.id := by
                  apply LinearMap.ext; intro v; ext i
                  change Multiplicative.toAdd (ePf (actH h (ePf.symm (ePf (actH h⁻¹ (ePf.symm (Multiplicative.ofAdd v))))))) i = v i
                  rw [ePf.symm_apply_apply, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; simp
                rw [hcomp, LinearMap.toMatrix'_id, Matrix.transpose_one]
              inv_val := by
                rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_mul]
                have hcomp : toLinH h⁻¹ * toLinH h = LinearMap.id := by
                  apply LinearMap.ext; intro v; ext i
                  change Multiplicative.toAdd (ePf (actH h⁻¹ (ePf.symm (ePf (actH h (ePf.symm (Multiplicative.ofAdd v))))))) i = v i
                  rw [ePf.symm_apply_apply, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; simp
                rw [hcomp, LinearMap.toMatrix'_id, Matrix.transpose_one] }
          map_one' := Units.ext (by
            have : toLinH 1 = LinearMap.id := by apply LinearMap.ext; intro v; ext i; simp [toLinH]
            change (LinearMap.toMatrix' (toLinH 1⁻¹))ᵀ = 1; rw [inv_one, this, LinearMap.toMatrix'_id, Matrix.transpose_one])
          map_mul' := fun a b => Units.ext (by
            change (LinearMap.toMatrix' (toLinH (a * b)⁻¹))ᵀ =
              (LinearMap.toMatrix' (toLinH a⁻¹))ᵀ * (LinearMap.toMatrix' (toLinH b⁻¹))ᵀ
            rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_mul, mul_inv_rev]
            congr 2; apply LinearMap.ext; intro v; ext i; simp [toLinH, map_mul]) }
      have hρDual_inj : Function.Injective ρDual := fun a b hab => by
        have hM : LinearMap.toMatrix' (toLinH a⁻¹) = LinearMap.toMatrix' (toLinH b⁻¹) := by
          have h1 := congr_arg (fun u : Matrix.GeneralLinearGroup (Fin f) (ZMod r) => u.1ᵀ) hab
          simpa [ρDual, Matrix.transpose_transpose] using h1
        have hact : actH a⁻¹ = actH b⁻¹ := by
          apply MulEquiv.ext; intro x; apply ePf.injective; apply Multiplicative.toAdd.injective
          have hx : x = ePf.symm (Multiplicative.ofAdd (Multiplicative.toAdd (ePf x))) := by simp
          conv_lhs => rw [hx]
          conv_rhs => rw [hx]
          change (toLinH a⁻¹) (Multiplicative.toAdd (ePf x)) = (toLinH b⁻¹) (Multiplicative.toAdd (ePf x))
          rw [← LinearMap.toMatrix'_mulVec, ← LinearMap.toMatrix'_mulVec, hM]
        exact inv_injective (hactH_inj hact)
      let eHρD : H ≃* ρDual.range := MulEquiv.ofBijective ρDual.rangeRestrict
        ⟨fun a b h => hρDual_inj (congr_arg Subtype.val h), ρDual.rangeRestrict_surjective⟩
      have hρD_ns : ¬ Group.IsSolvable ρDual.range := fun hs => hH_ns (Group.isSolvable_of_surjective (f := eHρD.symm.toMonoidHom) eHρD.symm.surjective)
      -- Translate ActionTransitiveOnPuncturedDual into transitivity of ρDual.range on (Fin f → ZMod r) \ {0}!
      have hρD_trans : ∀ u w : Fin f → ZMod r, u ≠ 0 → w ≠ 0 → ∃ g ∈ ρDual.range, g.1.mulVec u = w := by
        intro u w hu hw
        let ζr : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
        let ζru : ℂˣ := Units.mk0 ζr (Complex.exp_ne_zero _)
        have hζ_pow : ζr ^ r = 1 := by
          dsimp only [ζr]; rw [← Complex.exp_nat_mul]; push_cast
          have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
          rw [show (r : ℂ) * (2 * ↑Real.pi * Complex.I / r) = 2 * ↑Real.pi * Complex.I by field_simp [hr0]]
          exact Complex.exp_two_pi_mul_I
        have hζu_pow : ζru ^ r = 1 := Units.ext (by simpa [ζru] using hζ_pow)
        have hζ_ne1 : ζr ≠ 1 := by
          intro h; have him := congr_arg Complex.im h; dsimp only [ζr] at him
          rw [show (2 * ↑Real.pi * Complex.I / (r : ℂ)) = ↑(2 * Real.pi / r : ℝ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
          have hr_gt2 : (2 : ℝ) < r := by exact_mod_cast (show 2 < r by have := hr.two_le; omega)
          have hpos : 0 < Real.sin (2 * Real.pi / r) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
            (by rw [div_lt_iff₀ (by positivity : (0 : ℝ) < r)]; nlinarith [Real.pi_pos])
          linarith
        have hζu_ord : orderOf ζru = r := orderOf_eq_prime hζu_pow (fun h => hζ_ne1 (congr_arg Units.val h))
        let mkChar (v : Fin f → ZMod r) : LinearChar P :=
          { toFun := fun x => ζru ^ (dotProduct v (Multiplicative.toAdd (ePf x))).val
            map_one' := by simp [dotProduct]
            map_mul' := fun a b => by
              simp only [map_mul, toAdd_mul, dotProduct_add, ZMod.val_add, ← pow_add]
              have hmod := Nat.div_add_mod
                ((dotProduct v (Multiplicative.toAdd (ePf a))).val + (dotProduct v (Multiplicative.toAdd (ePf b))).val) r
              conv_rhs => rw [← hmod, pow_add, pow_mul, hζu_pow, one_pow, one_mul] }
        have hmk_ne1 : ∀ v : Fin f → ZMod r, v ≠ 0 → mkChar v ≠ 1 := fun v hv h1 => by
          have ⟨i, hi⟩ : ∃ i : Fin f, v i ≠ 0 := by
            by_contra hall; push Not at hall; exact hv (funext hall)
          have hval := DFunLike.congr_fun h1 (ePf.symm (Multiplicative.ofAdd (Pi.single i 1)))
          simp only [mkChar, MonoidHom.coe_mk, OneHom.coe_mk, ePf.apply_symm_apply, toAdd_ofAdd,
            dotProduct_single, mul_one, MonoidHom.one_apply] at hval
          have hdvd := orderOf_dvd_of_pow_eq_one hval; rw [hζu_ord] at hdvd
          exact hi ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdvd (v i).val_lt))
        obtain ⟨nN, hnN⟩ := hTrans (mkChar u) (mkChar w) (hmk_ne1 u hu) (hmk_ne1 w hw)
        have hnN_mem : nN.1 ∈ (((P : Subgroup G) ⊔ H : Subgroup G) : Set G) := hPH_top ▸ Subgroup.mem_top nN.1
        rw [Subgroup.normal_mul (P : Subgroup G) H] at hnN_mem
        rcases Set.mem_mul.mp hnN_mem with ⟨p, hp, h, hh, hph⟩
        have hh_eq : ∀ x : P, mkChar u (actH ⟨h, hh⟩ x) = mkChar w x := fun x => by
          have h1 := congr_fun hnN x
          have hP_ab : IsMulCommutative P := ⟨⟨fun a b => ePf.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
          have hact_eq : normalizerConjAction (P : Subgroup G) nN x = actH ⟨h, hh⟩ x := Subtype.ext (by
            change nN.1 * x.1 * nN.1⁻¹ = h * x.1 * h⁻¹
            rw [← hph]
            have hcomm_p : p * (h * x.1 * h⁻¹) = (h * x.1 * h⁻¹) * p :=
              congr_arg Subtype.val (hP_ab.is_comm.comm ⟨p, hp⟩ (actH ⟨h, hh⟩ x))
            calc p * h * x.1 * (p * h)⁻¹ = p * (h * x.1 * h⁻¹) * p⁻¹ := by group
              _ = (h * x.1 * h⁻¹) * p * p⁻¹ := by rw [hcomm_p]
              _ = h * x.1 * h⁻¹ := by group)
          rwa [hact_eq] at h1
        refine ⟨ρDual ⟨h, hh⟩⁻¹, ⟨⟨h, hh⟩⁻¹, rfl⟩, ?_⟩
        ext j
        have hv := hh_eq (ePf.symm (Multiplicative.ofAdd (Pi.single j 1)))
        have hdot : dotProduct u ((LinearMap.toMatrix' (toLinH ⟨h, hh⟩)).mulVec (Pi.single j 1)) = dotProduct w (Pi.single j 1) := by
          have hL : mkChar u (actH ⟨h, hh⟩ (ePf.symm (Multiplicative.ofAdd (Pi.single j 1)))) =
              ζru ^ (dotProduct u ((LinearMap.toMatrix' (toLinH ⟨h, hh⟩)).mulVec (Pi.single j 1))).val := by
            change ζru ^ (dotProduct u (toLinH ⟨h, hh⟩ (Pi.single j 1))).val = _
            rw [LinearMap.toMatrix'_mulVec]
          have hR : mkChar w (ePf.symm (Multiplicative.ofAdd (Pi.single j 1))) =
              ζru ^ (dotProduct w (Pi.single j 1)).val := by
            change ζru ^ (dotProduct w (Multiplicative.toAdd (ePf (ePf.symm (Multiplicative.ofAdd (Pi.single j 1)))))).val = _
            rw [ePf.apply_symm_apply, toAdd_ofAdd]
          rw [hL, hR] at hv
          have hmod := pow_eq_pow_iff_modEq.mp hv
          rw [hζu_ord, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
          exact ZMod.val_injective r hmod
        have htr : ((ρDual ⟨h, hh⟩⁻¹).1.mulVec u) j = dotProduct u ((LinearMap.toMatrix' (toLinH ⟨h, hh⟩)).mulVec (Pi.single j 1)) := by
          change ((LinearMap.toMatrix' (toLinH (⟨h, hh⟩⁻¹)⁻¹))ᵀ.mulVec u) j = _
          rw [inv_inv]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [htr, hdot, dotProduct_single, mul_one]
      have hr_dvd := hHer r f hf3 ρDual.range hρD_ns hρD_trans
      rw [← Nat.card_congr eHρD.toEquiv] at hr_dvd
      exact hH_cop hr_dvd
    · -- Case 4: r = 2 (contradicts hr2!)
      exact absurd hr_eq2 hr2
    · -- Case 5: P ≃* Heis3 r with ActionDetSurjective => contradiction since det(SL_2(5)) = 1!
      exfalso
      have h2ne : (2 : ZMod r) ≠ 0 := by
        intro h20; have hdvd := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h20)
        have := Nat.le_of_dvd (by decide) hdvd; have := hr.two_le; omega
      have hcomm_heis : ∀ a b : Heis3 r, a * b * a⁻¹ * b⁻¹ = ⟨0, sympForm a.v b.v⟩ := fun a b => by
        have h2inv : (2 : ZMod r)⁻¹ + (2 : ZMod r)⁻¹ = 1 := by
          have : (2 : ZMod r) * ((2 : ZMod r)⁻¹ + (2 : ZMod r)⁻¹) = 2 * 1 := by
            rw [mul_add, mul_inv_cancel₀ h2ne]; ring
          exact mul_left_cancel₀ h2ne this
        ext i
        · change ((a.v + b.v + -a.v) + -b.v) i = 0; simp
        · change (a.z + b.z + (2 : ZMod r)⁻¹ * sympForm a.v b.v) + -a.z +
              (2 : ZMod r)⁻¹ * sympForm (a.v + b.v) (-a.v) + -b.z +
              (2 : ZMod r)⁻¹ * sympForm (a.v + b.v + -a.v) (-b.v) = sympForm a.v b.v
          have hs1 : sympForm (a.v + b.v) (-a.v) = sympForm a.v b.v := by
            simp only [sympForm, Pi.add_apply, Pi.neg_apply]; ring
          have hs2 : sympForm (a.v + b.v + -a.v) (-b.v) = 0 := by
            simp only [sympForm, Pi.add_apply, Pi.neg_apply]; ring
          rw [hs1, hs2, mul_zero, add_zero]
          calc a.z + b.z + (2 : ZMod r)⁻¹ * sympForm a.v b.v + -a.z + (2 : ZMod r)⁻¹ * sympForm a.v b.v + -b.z
              = ((2 : ZMod r)⁻¹ + (2 : ZMod r)⁻¹) * sympForm a.v b.v := by ring
            _ = sympForm a.v b.v := by rw [h2inv, one_mul]
      have hcenter_heis : ∀ x : Heis3 r, x ∈ Subgroup.center (Heis3 r) ↔ x.v = 0 := fun x => by
        rw [Subgroup.mem_center_iff]; constructor
        · intro hx
          have h0 : x.v 0 = 0 := by
            have hc := congr_arg Heis3.z (hcomm_heis x ⟨![0, 1], 0⟩)
            have h1 : x * ⟨![0, 1], 0⟩ * x⁻¹ * (⟨![0, 1], 0⟩ : Heis3 r)⁻¹ = 1 := by
              rw [← hx ⟨![0, 1], 0⟩]; group
            rw [h1] at hc; change (0 : ZMod r) = sympForm x.v ![0, 1] at hc
            simpa [sympForm] using hc.symm
          have h1 : x.v 1 = 0 := by
            have hc := congr_arg Heis3.z (hcomm_heis x ⟨![1, 0], 0⟩)
            have h1' : x * ⟨![1, 0], 0⟩ * x⁻¹ * (⟨![1, 0], 0⟩ : Heis3 r)⁻¹ = 1 := by
              rw [← hx ⟨![1, 0], 0⟩]; group
            rw [h1'] at hc; change (0 : ZMod r) = sympForm x.v ![1, 0] at hc
            have hneg : -x.v 1 = 0 := by simpa [sympForm] using hc.symm
            exact neg_eq_zero.mp hneg
          ext i; fin_cases i <;> assumption
        · intro hv y; ext i
          · change (y.v + x.v) i = (x.v + y.v) i; simp [add_comm]
          · change y.z + x.z + (2 : ZMod r)⁻¹ * sympForm y.v x.v = x.z + y.z + (2 : ZMod r)⁻¹ * sympForm x.v y.v
            rw [hv]; simp [sympForm, add_comm]
      have hpow_z_heis : ∀ (z : ZMod r) (n : ℕ), (⟨0, z⟩ : Heis3 r) ^ n = ⟨0, (n : ZMod r) * z⟩ := fun z n => by
        induction n with
        | zero => ext i <;> simp [show (1 : Heis3 r) = ⟨0, 0⟩ from rfl]
        | succ n ih =>
          rw [pow_succ, ih]; ext i
          · change (0 + 0 : Fin 2 → ZMod r) i = 0; simp
          · change (n : ZMod r) * z + z + (2 : ZMod r)⁻¹ * sympForm 0 0 = ((n + 1 : ℕ) : ZMod r) * z
            simp [sympForm]; push_cast; ring
      have hconj_mem : ∀ (h : H) (x : P), h.1 * x.1 * h.1⁻¹ ∈ (P : Subgroup G) := fun h x => hP_norm.conj_mem x.1 x.2 h.1
      let actH : H →* MulAut P :=
        { toFun := fun h =>
            { toFun := fun x => ⟨h.1 * x.1 * h.1⁻¹, hconj_mem h x⟩
              invFun := fun x => ⟨h.1⁻¹ * x.1 * h.1, by simpa using hP_norm.conj_mem x.1 x.2 h.1⁻¹⟩
              left_inv := fun x => Subtype.ext (by group)
              right_inv := fun x => Subtype.ext (by group)
              map_mul' := fun a b => Subtype.ext (by change h.1 * (a.1 * b.1) * h.1⁻¹ = (h.1 * a.1 * h.1⁻¹) * (h.1 * b.1 * h.1⁻¹); group) }
          map_one' := by ext x; simp
          map_mul' := fun a b => by ext x; change (a.1 * b.1) * x.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * x.1 * b.1⁻¹) * a.1⁻¹; group }
      -- Conjugation by h preserves center (Heis3 r) = {v = 0}, hence induces well-defined linear map on Fin 2 → ZMod r!
      have hact_v_indep : ∀ (h : H) (x y : Heis3 r), x.v = y.v →
          (eHeis (actH h (eHeis.symm x))).v = (eHeis (actH h (eHeis.symm y))).v := fun h x y hxy => by
        have hdiff_cent : x * y⁻¹ ∈ Subgroup.center (Heis3 r) := by
          rw [hcenter_heis]; ext i; change (x.v + -y.v) i = 0; rw [hxy]; simp
        have hact_cent : eHeis (actH h (eHeis.symm (x * y⁻¹))) ∈ Subgroup.center (Heis3 r) := by
          rw [Subgroup.mem_center_iff]; intro u
          have := Subgroup.mem_center_iff.mp hdiff_cent (eHeis (actH h⁻¹ (eHeis.symm u)))
          have h1 := congr_arg (fun w => eHeis (actH h (eHeis.symm w))) this
          simpa [map_mul] using h1
        have hv0 : (eHeis (actH h (eHeis.symm (x * y⁻¹)))).v = 0 := (hcenter_heis _).mp hact_cent
        have hmul : eHeis (actH h (eHeis.symm x)) = eHeis (actH h (eHeis.symm (x * y⁻¹))) * eHeis (actH h (eHeis.symm y)) := by
          rw [← map_mul, ← map_mul, ← map_mul, inv_mul_cancel_right]
        rw [hmul]; change (eHeis (actH h (eHeis.symm (x * y⁻¹)))).v + (eHeis (actH h (eHeis.symm y))).v = _
        rw [hv0, zero_add]
      let toLinH (h : H) : (Fin 2 → ZMod r) →ₗ[ZMod r] (Fin 2 → ZMod r) :=
        { toFun := fun v => (eHeis (actH h (eHeis.symm ⟨v, 0⟩))).v
          map_add' := fun u v => by
            have h1 : (⟨u + v, 0⟩ : Heis3 r).v = (⟨u, 0⟩ * ⟨v, 0⟩ : Heis3 r).v := rfl
            rw [hact_v_indep h _ _ h1, map_mul, map_mul, map_mul]; rfl
          map_smul' := fun c v => by
            have hpow_v : ∀ (n : ℕ) (w : Heis3 r), (w ^ n).v = (n : ZMod r) • w.v := fun n w => by
              induction n with
              | zero => ext i; change (0 : Fin 2 → ZMod r) i = _; simp
              | succ n ih => rw [pow_succ]; change (w ^ n).v + w.v = _; rw [ih]; push_cast; rw [add_smul, one_smul]
            have hcv : (⟨c • v, 0⟩ : Heis3 r).v = ((⟨v, 0⟩ : Heis3 r) ^ c.val).v := by
              rw [hpow_v]; ext i; simp [ZMod.natCast_zmod_val]
            rw [hact_v_indep h _ _ hcv, map_pow, map_pow, map_pow, hpow_v]; ext i; simp [ZMod.natCast_zmod_val] }
      have htoLin_comp : ∀ (a b : H) (v : Fin 2 → ZMod r), toLinH (a * b) v = toLinH a (toLinH b v) := fun a b v => by
        change (eHeis (actH (a * b) (eHeis.symm ⟨v, 0⟩))).v = (eHeis (actH a (eHeis.symm ⟨(eHeis (actH b (eHeis.symm ⟨v, 0⟩))).v, 0⟩))).v
        rw [map_mul, MulAut.mul_apply]
        conv_lhs => rw [← eHeis.symm_apply_apply (actH b (eHeis.symm ⟨v, 0⟩))]
        exact hact_v_indep a (eHeis (actH b (eHeis.symm ⟨v, 0⟩))) ⟨(eHeis (actH b (eHeis.symm ⟨v, 0⟩))).v, 0⟩ rfl
      let ρ : H →* Matrix.GeneralLinearGroup (Fin 2) (ZMod r) :=
        { toFun := fun h =>
            { val := LinearMap.toMatrix' (toLinH h)
              inv := LinearMap.toMatrix' (toLinH h⁻¹)
              val_inv := by
                rw [← LinearMap.toMatrix'_comp]
                have : (toLinH h).comp (toLinH h⁻¹) = LinearMap.id := by
                  apply LinearMap.ext; intro v; ext i; change (toLinH h (toLinH h⁻¹ v)) i = v i; rw [← htoLin_comp, mul_inv_cancel]; simp [toLinH]
                rw [this, LinearMap.toMatrix'_id]
              inv_val := by
                rw [← LinearMap.toMatrix'_comp]
                have : (toLinH h⁻¹).comp (toLinH h) = LinearMap.id := by
                  apply LinearMap.ext; intro v; ext i; change (toLinH h⁻¹ (toLinH h v)) i = v i; rw [← htoLin_comp, inv_mul_cancel]; simp [toLinH]
                rw [this, LinearMap.toMatrix'_id] }
          map_one' := Units.ext (by
            have : toLinH 1 = LinearMap.id := by apply LinearMap.ext; intro v; ext i; simp [toLinH]
            change LinearMap.toMatrix' (toLinH 1) = 1; rw [this, LinearMap.toMatrix'_id])
          map_mul' := fun a b => Units.ext (by
            change LinearMap.toMatrix' (toLinH (a * b)) = LinearMap.toMatrix' (toLinH a) * LinearMap.toMatrix' (toLinH b)
            rw [← LinearMap.toMatrix'_comp]; congr 1; apply LinearMap.ext; intro v; ext i; exact congr_fun (htoLin_comp a b v) i) }
      -- Action of h on central generator z0 = ⟨0, 1⟩ scales z0 by det(ρ h)!
      let z0 : P := eHeis.symm ⟨0, 1⟩
      have hact_z0 : ∀ h : H, eHeis (actH h z0) = ⟨0, (ρ h).1.det⟩ := fun h => by
        let e1 : Heis3 r := ⟨![1, 0], 0⟩
        let e2 : Heis3 r := ⟨![0, 1], 0⟩
        have hcomm12 : e1 * e2 * e1⁻¹ * e2⁻¹ = ⟨0, 1⟩ := by rw [hcomm_heis]; simp [e1, e2, sympForm]
        have hz0_eq : z0 = eHeis.symm e1 * eHeis.symm e2 * (eHeis.symm e1)⁻¹ * (eHeis.symm e2)⁻¹ := by
          simp only [z0, ← map_inv, ← map_mul, hcomm12]
        rw [hz0_eq, map_mul, map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, map_mul, map_inv, map_inv, hcomm_heis]
        congr 1
        have hv1 : (eHeis (actH h (eHeis.symm e1))).v = (ρ h).1.mulVec ![1, 0] := by
          change toLinH h ![1, 0] = (LinearMap.toMatrix' (toLinH h)).mulVec ![1, 0]; rw [LinearMap.toMatrix'_mulVec]
        have hv2 : (eHeis (actH h (eHeis.symm e2))).v = (ρ h).1.mulVec ![0, 1] := by
          change toLinH h ![0, 1] = (LinearMap.toMatrix' (toLinH h)).mulVec ![0, 1]; rw [LinearMap.toMatrix'_mulVec]
        rw [hv1, hv2]; simp [sympForm, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      -- Prove ρ is injective (any h ∈ ker ρ acts trivially on P/Z(P) and Z(P), hence has order dividing r and |H|, so acts trivially on P, contradicting (F))!
      have hρ_inj : Function.Injective ρ := by
        rw [injective_iff_map_eq_one]; intro h hh
        have hv_fix : ∀ x : P, (eHeis (actH h x)).v = (eHeis x).v := fun x => by
          have h1 := hact_v_indep h (eHeis x) ⟨(eHeis x).v, 0⟩ rfl
          rw [eHeis.symm_apply_apply] at h1
          have h2 : toLinH h (eHeis x).v = (eHeis x).v := by
            rw [← LinearMap.toMatrix'_mulVec]
            change (ρ h).1.mulVec (eHeis x).v = _; rw [hh]; simp
          exact h1.trans h2
        have hz_fix : ∀ z : ZMod r, actH h (eHeis.symm ⟨0, z⟩) = eHeis.symm ⟨0, z⟩ := fun z => by
          have hz_pow : eHeis.symm ⟨0, z⟩ = z0 ^ z.val := eHeis.injective (by
            rw [map_pow, eHeis.apply_symm_apply, eHeis.apply_symm_apply, hpow_z_heis, ZMod.natCast_zmod_val, mul_one])
          rw [hz_pow, map_pow]; congr 1; apply eHeis.injective
          rw [hact_z0 h, hh, Units.val_one, Matrix.det_one, eHeis.apply_symm_apply]
        have hact_r : (actH h) ^ r = 1 := by
          apply MulEquiv.ext; intro x; apply eHeis.injective
          have hstep : ∀ n : ℕ, eHeis (((actH h) ^ n) x) = eHeis x * ⟨0, (n : ZMod r) * ((eHeis (actH h x)).z - (eHeis x).z)⟩ := fun n => by
            set δ : ZMod r := (eHeis (actH h x)).z - (eHeis x).z
            induction n with
            | zero =>
              simp only [pow_zero, MulAut.one_apply, Nat.cast_zero, zero_mul]
              apply Heis3.ext
              · ext i; change (eHeis x).v i = ((eHeis x).v + 0) i; simp
              · change (eHeis x).z = (eHeis x).z + 0 + (2 : ZMod r)⁻¹ * sympForm (eHeis x).v 0; simp [sympForm]
            | succ n ih =>
              rw [pow_succ', MulAut.mul_apply]
              have h1 : ((actH h) ^ n) x = x * eHeis.symm ⟨0, (n : ZMod r) * δ⟩ :=
                eHeis.injective (by rw [map_mul, eHeis.apply_symm_apply, ih])
              rw [h1, map_mul, hz_fix, map_mul, eHeis.apply_symm_apply]
              have hx_eq : eHeis (actH h x) = eHeis x * ⟨0, δ⟩ := by
                apply Heis3.ext
                · ext i; change (eHeis (actH h x)).v i = ((eHeis x).v + 0) i; rw [hv_fix x]; simp
                · change (eHeis (actH h x)).z = (eHeis x).z + δ + (2 : ZMod r)⁻¹ * sympForm (eHeis x).v 0
                  simp [δ, sympForm]
              rw [hx_eq, mul_assoc]; congr 1
              apply Heis3.ext
              · ext i; change (0 + 0 : Fin 2 → ZMod r) i = 0; simp
              · change δ + (n : ZMod r) * δ + (2 : ZMod r)⁻¹ * sympForm 0 0 = ((n + 1 : ℕ) : ZMod r) * δ
                simp [sympForm]; push_cast; ring
          rw [hstep r, ZMod.natCast_self, zero_mul]
          apply Heis3.ext
          · ext i; change ((eHeis x).v + 0) i = (eHeis x).v i; simp
          · change (eHeis x).z + 0 + (2 : ZMod r)⁻¹ * sympForm (eHeis x).v 0 = (eHeis x).z; simp [sympForm]
        have hact_eq1 : actH h = 1 := by
          have hd1 : orderOf (actH h) ∣ r := orderOf_dvd_of_pow_eq_one hact_r
          have hd2 : orderOf (actH h) ∣ Nat.card H :=
            dvd_trans (orderOf_map_dvd actH h) (by rw [← Subgroup.orderOf_coe h]; exact orderOf_val_dvd_natCard H h)
          exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp ((hr.coprime_iff_not_dvd.mpr hH_cop) ▸ Nat.dvd_gcd hd1 hd2))
        -- Now h centralizes P (noncyclic abelian subgroup C_r^2 = ⟨e1, z0⟩ ≤ P), violating HasConditionF G!
        by_contra hne
        have hord_pos : 0 < orderOf h.1 := orderOf_pos h.1
        have hord_ne1 : orderOf h.1 ≠ 1 := fun h1 => hne (Subtype.ext (orderOf_eq_one_iff.mp h1))
        obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd hord_ne1
        have hqr : q ≠ r := fun hEq => hH_cop (hEq ▸ dvd_trans hq_dvd (orderOf_val_dvd_natCard H h))
        let z : G := h.1 ^ (orderOf h.1 / q)
        have hz_ord : orderOf z = q := by
          rw [orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hq_dvd)]; exact Nat.div_div_self hq_dvd hord_pos.ne'
        have hz_comm : ∀ x : P, z * x.1 = x.1 * z := fun x => by
          have h1 : h.1 * x.1 = x.1 * h.1 := by
            have := congr_arg Subtype.val (DFunLike.congr_fun hact_eq1 x)
            change h.1 * x.1 * h.1⁻¹ = x.1 at this
            calc h.1 * x.1 = (h.1 * x.1 * h.1⁻¹) * h.1 := by group
              _ = x.1 * h.1 := by rw [this]
          exact Commute.pow_left h1 _
        let K : Subgroup G := (P : Subgroup G) ⊔ Subgroup.zpowers z
        have hdisj : (P : Subgroup G) ⊓ Subgroup.zpowers z = ⊥ := by
          rw [eq_bot_iff]; intro y ⟨hyP, hyz⟩
          have hd1 : orderOf y ∣ Nat.card P := orderOf_val_dvd_natCard (P : Subgroup G) ⟨y, hyP⟩
          have hd2 : orderOf y ∣ q := by
            have h1 := orderOf_val_dvd_natCard (Subgroup.zpowers z) ⟨y, hyz⟩
            rwa [Nat.card_zpowers, hz_ord] at h1
          have hcop : Nat.Coprime (Nat.card P) q := by
            obtain ⟨m, hm⟩ := P.isPGroup'.exists_card_eq
            rw [hm]; exact (hr.coprime_iff_not_dvd.mpr fun h => hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm).pow_left m
          exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2)))
        let φK : P × Subgroup.zpowers z →* K :=
          { toFun := fun u => ⟨u.1.1 * u.2.1, Subgroup.mul_mem_sup u.1.2 u.2.2⟩
            map_one' := Subtype.ext (mul_one 1)
            map_mul' := fun u₁ u₂ => Subtype.ext (by
              have hc : u₂.1.1 * u₁.2.1 = u₁.2.1 * u₂.1.1 := by
                obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp u₁.2.2
                rw [← hn]; exact (Commute.zpow_left (hz_comm u₂.1) n).symm
              change u₁.1.1 * u₂.1.1 * (u₁.2.1 * u₂.2.1) = u₁.1.1 * u₁.2.1 * (u₂.1.1 * u₂.2.1)
              rw [mul_assoc u₁.1.1, ← mul_assoc u₂.1.1, hc]; group) }
        have hφK_inj : Function.Injective φK := by
          rw [injective_iff_map_eq_one]; rintro ⟨a, b⟩ h1
          have heq : a.1 * b.1 = 1 := congr_arg Subtype.val h1
          have ha1 : a.1 = 1 := Subgroup.mem_bot.mp (hdisj ▸ ⟨a.2, (eq_inv_of_mul_eq_one_left heq) ▸ Subgroup.inv_mem _ b.2⟩)
          rw [ha1, one_mul] at heq; exact Prod.ext (Subtype.ext ha1) (Subtype.ext heq)
        have hφK_surj : Function.Surjective φK := fun ⟨y, hy⟩ => by
          have hy' : y ∈ (((P : Subgroup G) ⊔ Subgroup.zpowers z : Subgroup G) : Set G) := hy
          rw [Subgroup.normal_mul (P : Subgroup G) _] at hy'
          rcases Set.mem_mul.mp hy' with ⟨a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
        let eK : P × Subgroup.zpowers z ≃* K := MulEquiv.ofBijective φK ⟨hφK_inj, hφK_surj⟩
        have hK_nilp : Group.IsNilpotent K := by
          have hP_nilp : Group.IsNilpotent P := P.isPGroup'.isNilpotent
          exact Group.nilpotent_of_surjective eK.toMonoidHom eK.surjective
        have hK_card : Nat.card K = r ^ 3 * q := by
          let eHP : Heis3 r ≃ (Fin 2 → ZMod r) × ZMod r :=
            { toFun := fun w => (w.v, w.z), invFun := fun p => ⟨p.1, p.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          rw [← Nat.card_congr eK.toEquiv, Nat.card_prod, Nat.card_congr eHeis.toEquiv, Nat.card_congr eHP,
            Nat.card_prod, Nat.card_zpowers, hz_ord]
          simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]; ring
        have hK_cyc : IsCyclic K := hGF K hK_nilp ⟨r, q, hr, hq, hqr.symm,
          by rw [hK_card]; exact dvd_mul_of_dvd_left (dvd_pow_self r (by decide)) q,
          by rw [hK_card]; exact dvd_mul_left q _⟩
        have hP_ab : IsMulCommutative P := ⟨⟨fun a b => by
          have := hK_cyc.isMulCommutative.is_comm.comm (eK (a, 1)) (eK (b, 1))
          simpa [map_mul] using congr_arg (fun u => (eK.symm u).1) this⟩⟩
        have hHeis_nc : ¬ IsMulCommutative (Heis3 r) := fun hC => by
          have hc := hcomm_heis ⟨![1, 0], 0⟩ ⟨![0, 1], 0⟩
          have h1 : (⟨![1, 0], 0⟩ : Heis3 r) * ⟨![0, 1], 0⟩ * (⟨![1, 0], 0⟩)⁻¹ * (⟨![0, 1], 0⟩)⁻¹ = 1 := by
            rw [hC.is_comm.comm ⟨![1, 0], 0⟩ ⟨![0, 1], 0⟩]; group
          rw [h1] at hc
          have h01 := congr_arg Heis3.z hc; change (0 : ZMod r) = sympForm ![1, 0] ![0, 1] at h01
          simp [sympForm] at h01
        exact hHeis_nc ⟨⟨fun a b => eHeis.symm.injective (by rw [map_mul, map_mul, hP_ab.is_comm.comm])⟩⟩
      -- Apply Dickson + nonsolv_coprime_gl2_eq_sl2_5 => det(ρ h) = 1 for all h : H!
      let eHρ : H ≃* ρ.range := MulEquiv.ofBijective ρ.rangeRestrict
        ⟨fun a b h => hρ_inj (congr_arg Subtype.val h), ρ.rangeRestrict_surjective⟩
      have hρ_ns : ¬ Group.IsSolvable ρ.range := fun hs => hH_ns (Group.isSolvable_of_surjective (f := eHρ.symm.toMonoidHom) eHρ.symm.surjective)
      have hρ_cop : ¬ r ∣ Nat.card ρ.range := by rwa [← Nat.card_congr eHρ.toEquiv]
      have hρ_R : HasPropertyR ρ.range := hasPropertyR_of_mulEquiv eHρ.symm hHR
      obtain ⟨_, _, hρ_det1⟩ := nonsolv_coprime_gl2_eq_sl2_5 hDick r hr2 ρ.range hρ_ns hρ_cop hρ_R
      -- Therefore every g ∈ N_G(P) fixes z0 ∈ Z(P), contradicting ActionDetSurjective with k = -1!
      have hz0_cent : z0 ∈ Subgroup.center (P : Subgroup G) :=
        Subgroup.mem_center_iff.mpr fun y => eHeis.injective (by
          rw [map_mul, map_mul, show eHeis z0 = ⟨0, 1⟩ from eHeis.apply_symm_apply _]
          exact (Subgroup.mem_center_iff.mp ((hcenter_heis ⟨0, 1⟩).mpr rfl)) (eHeis y))
      obtain ⟨nN, hnN⟩ := hDet (-1 : (ZMod r)ˣ)
      have hpow_neg1 := hnN z0 hz0_cent
      have hnN_mem : nN.1 ∈ (((P : Subgroup G) ⊔ H : Subgroup G) : Set G) := hPH_top ▸ Subgroup.mem_top nN.1
      rw [Subgroup.normal_mul (P : Subgroup G) H] at hnN_mem
      rcases Set.mem_mul.mp hnN_mem with ⟨p, hp, h, hh, hph⟩
      have hnN_fix : normalizerConjAction (P : Subgroup G) nN z0 = z0 := by
        have h1 : actH ⟨h, hh⟩ z0 = z0 := eHeis.injective (by
          rw [hact_z0 ⟨h, hh⟩, hρ_det1 ⟨ρ ⟨h, hh⟩, ⟨⟨h, hh⟩, rfl⟩⟩, eHeis.apply_symm_apply])
        apply Subtype.ext; change nN.1 * z0.1 * nN.1⁻¹ = z0.1
        rw [← hph]
        have hhz : h * z0.1 * h⁻¹ = z0.1 := congr_arg Subtype.val h1
        have hpz : p * z0.1 = z0.1 * p := congr_arg Subtype.val (Subgroup.mem_center_iff.mp hz0_cent ⟨p, hp⟩)
        calc p * h * z0.1 * (p * h)⁻¹ = p * (h * z0.1 * h⁻¹) * p⁻¹ := by group
          _ = p * z0.1 * p⁻¹ := by rw [hhz]
          _ = z0.1 * p * p⁻¹ := by rw [hpz]
          _ = z0.1 := by group
      rw [hnN_fix] at hpow_neg1
      have hz_eq := congr_arg (fun w : P => (eHeis w).z) hpow_neg1
      rw [map_pow, eHeis.apply_symm_apply, hpow_z_heis, ZMod.natCast_zmod_val, mul_one] at hz_eq
      have : (2 : ZMod r) = 0 := by
        have : (1 : ZMod r) = -1 := by simpa using hz_eq
        linear_combination this
      exact h2ne this
  · rintro ⟨eG⟩
    refine ⟨hasPropertyR_of_mulEquiv eG hasPropertyR_F11SqSL2_5, 11, by decide, ?_⟩
    -- Normal Sylow 11-subgroup of F11SqSL2_5 transported back via eG.symm!
    haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
    let P0_sub : Subgroup F11SqSL2_5 := (SemidirectProduct.inl : Multiplicative (Fin 2 → ZMod 11) →* F11SqSL2_5).range
    have hP0_card : Nat.card P0_sub = 121 := by
      let e0 : Multiplicative (Fin 2 → ZMod 11) ≃* P0_sub :=
        MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
          ⟨fun a b h => SemidirectProduct.inl_injective (congr_arg Subtype.val h), SemidirectProduct.inl.rangeRestrict_surjective⟩
      rw [← Nat.card_congr e0.toEquiv, Nat.card_eq_fintype_card]; simp [ZMod.card]
    have hF11_card : Nat.card F11SqSL2_5 = 121 * 120 := by
      let eProd : F11SqSL2_5 ≃ Multiplicative (Fin 2 → ZMod 11) × SL2_5_in_SL2_11 :=
        { toFun := fun x => (x.left, x.right), invFun := fun p => ⟨p.1, p.2⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Nat.card_congr eProd, Nat.card_prod, card_and_free_trans_SL2_5_in_SL2_11.1, Nat.card_eq_fintype_card]
      simp [ZMod.card]
    have hP0_norm : P0_sub.Normal := by
      constructor; rintro _ ⟨a, rfl⟩ g
      refine ⟨sl2_5_vecAction g.right a, ?_⟩
      ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.inv_left, SemidirectProduct.inv_right, mul_comm, mul_assoc]
    let PG_sub : Subgroup G := P0_sub.map eG.symm.toMonoidHom
    have hPG_card : Nat.card PG_sub = 121 := by
      rw [← Nat.card_congr (P0_sub.equivMapOfInjective eG.symm.toMonoidHom eG.symm.injective).toEquiv, hP0_card]
    have hPG_p : IsPGroup 11 PG_sub := IsPGroup.of_card (n := 2) hPG_card
    have hPG_ppart : Nat.card PG_sub = pPart 11 (Nat.card G) := by
      rw [Nat.card_congr eG.toEquiv, hF11_card, hPG_card]; unfold pPart
      rw [show (121 : ℕ) = 11 ^ 2 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 120), add_zero]
    let PG : Sylow 11 G := sylowOfCardEqPPart PG_sub hPG_p hPG_ppart
    refine ⟨PG, ?_, ?_⟩
    · change PG_sub.Normal; constructor; rintro _ ⟨y, hy, rfl⟩ g
      refine ⟨eG g * y * (eG g)⁻¹, hP0_norm.conj_mem y hy (eG g), ?_⟩
      simp [map_mul, map_inv]
    · intro hbot
      have h1 : PG_sub = ⊥ := hbot
      rw [h1] at hPG_card; simp at hPG_card

end Prop54Necessity

end Rukolaine.Proofs
