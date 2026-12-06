/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Defs.SolvableDefs
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.CentralizerInertia
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.CoprimeReduction
public import Rukolaine.Proofs.NormalSylow
public import Rukolaine.Proofs.PGroupDichotomy
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.SolvableBaseGroups
public import Rukolaine.Proofs.TausskyTheorem

/-!
# Proposition 3.4: Nonnormal Sylow 3-Subgroup (`X = G / O_{3'}(G) ≃* AGL_2(3)`)

This module proves Proposition 3.4 of the paper (CFSG-free, zero external hypotheses):
if `G` is a finite solvable Rukolaine group and `X = G / O_{3'}(G)` has a nonnormal Sylow
`3`-subgroup, then `X ≃* AGL2_3` (and `HasPropertyR AGL2_3`).

## Main Export
- `prop_3_4_p_eq_3_proved`: exact signature matching `Rukolaine.Paper.prop_3_4_p_eq_3`.
-/

@[expose] public section

noncomputable section

open scoped Classical MatrixGroups

namespace Rukolaine.Proofs

/-! ## Section 1: Elementary Helpers (`Q_8`, `ZMod 3`, `GL_2(3)`, `Heis_3(3)`) -/

section Prop34Helpers

private abbrev Dual3 := (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3

private lemma zmod3_cases_34 (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = -1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma three_eq_zero_zmod3 : (3 : ZMod 3) = 0 := by decide
private lemma two_ne_zero_zmod3 : (2 : ZMod 3) ≠ 0 := by decide
private lemma zmod3_val_one : (1 : ZMod 3).val = 1 := by decide
private lemma zmod3_val_two : (2 : ZMod 3).val = 2 := by decide
private lemma dvd4_of_dvd48_ge8 {s : ℕ} (h1 : 8 ≤ s) (h2 : s ∣ 48) : 4 ∣ s := by
  have := Nat.le_of_dvd (by decide) h2
  interval_cases s <;> simp_all
private lemma dvd48_of_dvd48_ge26 {s : ℕ} (h1 : 26 ≤ s) (h2 : s ∣ 48) : 48 ∣ s := by
  have := Nat.le_of_dvd (by decide) h2
  interval_cases s <;> simp_all

private lemma sign_triple_case {i j : Fin 3} (hij : i ≠ j) {s : Fin 3 → ZMod 3}
    (hs : ∀ t, s t = 1 ∨ s t = -1) (heq : s i = s j)
    (hno : ¬ ((s 0 = 1 ∧ s 1 = 1) ∨ (s 0 = 1 ∧ s 2 = 1) ∨ (s 1 = 1 ∧ s 2 = 1))) :
    (s 0 = 1 ∨ s 1 = 1 ∨ s 2 = 1 →
      (∀ t : Fin 3, (t = i ∨ t = j) → s t = -1) ∧ (∀ t : Fin 3, t ≠ i → t ≠ j → s t = 1)) ∧
    (¬ (s 0 = 1 ∨ s 1 = 1 ∨ s 2 = 1) → ∀ t : Fin 3, s t = -1) := by
  have hni : s i ≠ 1 := fun hsi => by
    have hsj : s j = 1 := heq.symm.trans hsi
    fin_cases i <;> fin_cases j <;> simp_all
  have hsi_m1 : s i = -1 := (hs i).resolve_left hni
  have hsj_m1 : s j = -1 := heq.symm.trans hsi_m1
  constructor
  · intro hor
    refine ⟨fun t ht => by rcases ht with rfl | rfl <;> assumption, fun t hti htj => ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases t <;> simp_all
  · intro hnor t
    exact (hs t).resolve_left fun ht1 => hnor (by fin_cases t <;> simp_all)
private lemma one_add_one_zmod2 : (1 : ZMod 2) + 1 = 0 := by decide
private lemma card_zmod3_units : Fintype.card (ZMod 3)ˣ = 2 := by decide

private lemma isCyclic_of_le_34 {G : Type*} [Group G] {A B : Subgroup G}
    (hAB : A ≤ B) (hB : IsCyclic B) : IsCyclic A := by
  let f : A →* B :=
    { toFun := fun a => ⟨a.1, hAB a.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  have hf_inj : Function.Injective f := fun a b h => Subtype.ext (congr_arg (Subtype.val : B → G) h)
  let e : A ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
  exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
private lemma card_sl2_3_pow8 :
    Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) // M.1.det = 1 ∧ M ^ 8 = 1} = 8 := by
  let S := {p : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 //
    p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = 1 ∧
    (Matrix.of ![![p.1, p.2.1], ![p.2.2.1, p.2.2.2]]) ^ 8 = 1}
  let e : {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) // M.1.det = 1 ∧ M ^ 8 = 1} ≃ S :=
    { toFun := fun ⟨M, hdet, h8⟩ =>
        ⟨(M.1 0 0, M.1 0 1, M.1 1 0, M.1 1 1), by
          have hM : Matrix.of ![![M.1 0 0, M.1 0 1], ![M.1 1 0, M.1 1 1]] = M.1 := by
            ext i j; fin_cases i <;> fin_cases j <;> rfl
          refine ⟨by simpa [Matrix.det_fin_two] using hdet, ?_⟩
          rw [hM]; exact congr_arg Units.val h8⟩
      invFun := fun ⟨p, hdet, h8⟩ =>
        let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![p.1, p.2.1], ![p.2.2.1, p.2.2.2]]
        ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [Matrix.det_fin_two]; simp [M, hdet]),
          by change M.det = 1; rw [Matrix.det_fin_two]; simpa [M] using hdet,
          Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h8)⟩
      left_inv := fun ⟨M, _, _⟩ => Subtype.ext (Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
      right_inv := fun ⟨_, _, _⟩ => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

private lemma pPart_three_12 : pPart 3 12 = 3 := by
  unfold pPart
  have h : (12 : ℕ) = 3 * 2 ^ 2 := by norm_num
  rw [h, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_three, Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), add_zero, pow_one]

private lemma pPart_two_12 : pPart 2 12 = 4 := by
  unfold pPart
  have h : (12 : ℕ) = 3 * 2 ^ 2 := by norm_num
  rw [h, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_three, Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3),
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, zero_add]; decide

private lemma pPart_two_24_34 : pPart 2 24 = 8 := by
  unfold pPart
  have h : (24 : ℕ) = 3 * 2 ^ 3 := by norm_num
  rw [h, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_three, Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3),
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, zero_add]; decide

private lemma fact_48_3 : (48 : ℕ).factorization 3 = 1 := by
  have h : (48 : ℕ) = 3 * 2 ^ 4 := by norm_num
  rw [h, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_three, Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), add_zero]

private lemma pPart_three_432_34 : pPart 3 432 = 27 := by
  unfold pPart
  have h : (432 : ℕ) = 2 ^ 4 * 3 ^ 3 := by norm_num
  rw [h, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2),
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same, zero_add]; decide

private lemma card_sylow_dvd_index_34 {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) : Nat.card (Sylow p G) ∣ (P : Subgroup G).index := by
  have hbij : Function.Bijective (fun q : G ⧸ MulAction.stabilizer G P =>
      Quotient.liftOn' q (fun g => g • P) (fun a b hab => by
        have hmem : a⁻¹ * b ∈ MulAction.stabilizer G P := QuotientGroup.leftRel_apply.mp hab
        change (a⁻¹ * b) • P = P at hmem
        calc a • P = a • ((a⁻¹ * b) • P) := by rw [hmem]
          _ = b • P := by rw [← mul_smul, mul_inv_cancel_left])) := by
    refine ⟨fun q₁ q₂ h => ?_, fun Q => ?_⟩
    · induction q₁ using QuotientGroup.induction_on with | H a =>
      induction q₂ using QuotientGroup.induction_on with | H b =>
      change a • P = b • P at h
      apply QuotientGroup.eq.mpr
      change (a⁻¹ * b) • P = P
      rw [mul_smul, ← h, inv_smul_smul]
    · obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
      exact ⟨QuotientGroup.mk g, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), ← Subgroup.index_eq_card]
  apply Subgroup.index_dvd_of_le
  intro x hx
  change x • P = P
  apply Sylow.ext; rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
  ext z
  change z ∈ Subgroup.map (MulAut.conj x).toMonoidHom (P : Subgroup G) ↔ z ∈ (P : Subgroup G)
  rw [Subgroup.mem_map]; constructor
  · rintro ⟨w, hw, rfl⟩; exact P.mul_mem (P.mul_mem hx hw) (inv_mem hx)
  · intro hz; refine ⟨x⁻¹ * z * x, P.mul_mem (P.mul_mem (inv_mem hx) hz) hx, ?_⟩
    change x * (x⁻¹ * z * x) * x⁻¹ = z; group

private lemma commutator_le_frattini_34 {P : Type*} [Group P] [Finite P] {p : ℕ} [Fact p.Prime]
    (hP : IsPGroup p P) : commutator P ≤ frattini P := by
  have := hP.isNilpotent
  unfold frattini Order.radical
  apply le_iInf; intro K
  apply le_iInf; intro hK
  have hn := Subgroup.NormalizerCondition.normal_of_coatom K Group.normalizerCondition_of_isNilpotent hK
  have hc := isCyclic_of_prime_card (K.index_eq_card.symm.trans (hP.isCoatom_iff_index_eq_prime.mp hK))
  rw [← QuotientGroup.ker_mk' K]
  exact Abelianization.commutator_subset_ker (QuotientGroup.mk' K)

private lemma normal_map_mk'_34 {G : Type*} [Group G] (N K : Subgroup G) [N.Normal] [K.Normal] :
    (K.map (QuotientGroup.mk' N)).Normal := by
  constructor; intro x hx g
  rcases hx with ⟨k, hk, rfl⟩
  induction g using QuotientGroup.induction_on with
  | H y => exact ⟨y * k * y⁻¹, Subgroup.Normal.conj_mem inferInstance k hk y, rfl⟩

private lemma elemAb_iso_fin_34 {V : Type*} [Group V] [Finite V]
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

/-- `|Aut(Q_8)| = 24`. -/
lemma card_mulAut_Q8 : Nat.card (MulAut (QuaternionGroup 2)) = 24 := by
  let Q := QuaternionGroup 2
  let a2 : Q := QuaternionGroup.a (2 : ZMod 4)
  have ha2_sq : a2 ^ 2 = 1 := by decide
  have ha2_ne1 : a2 ≠ 1 := by decide
  have huniq_inv : ∀ x : Q, x ^ 2 = 1 → x = 1 ∨ x = a2 := by decide
  have hfix_a2 : ∀ φ : MulAut Q, φ a2 = a2 := fun φ => by
    have hsq : (φ a2) ^ 2 = 1 := by rw [← map_pow, ha2_sq, map_one]
    have hne : φ a2 ≠ 1 := fun h => ha2_ne1 (φ.injective (h.trans (map_one φ).symm))
    exact (huniq_inv (φ a2) hsq).resolve_left hne
  let S := {p : Q × Q // p.1 ^ 2 = a2 ∧ p.2 ^ 2 = a2 ∧ p.2 * p.1 * p.2⁻¹ = p.1⁻¹}
  let toS : MulAut Q → S := fun φ =>
    ⟨(φ (QuaternionGroup.a 1), φ (QuaternionGroup.xa 0)), by
      refine ⟨?_, ?_, ?_⟩
      · rw [← map_pow]; change φ (QuaternionGroup.a 1 ^ 2) = a2
        rw [show (QuaternionGroup.a (1 : ZMod 4) : Q) ^ 2 = a2 by decide, hfix_a2]
      · rw [← map_pow]; change φ (QuaternionGroup.xa 0 ^ 2) = a2
        rw [show (QuaternionGroup.xa (0 : ZMod 4) : Q) ^ 2 = a2 by decide, hfix_a2]
      · rw [← map_inv, ← map_mul, ← map_mul, ← map_inv]
        congr 1⟩
  have htoS_inj : Function.Injective toS := fun φ₁ φ₂ h => by
    have hu : φ₁ (QuaternionGroup.a 1) = φ₂ (QuaternionGroup.a 1) := congr_arg (fun s : S => s.1.1) h
    have hv : φ₁ (QuaternionGroup.xa 0) = φ₂ (QuaternionGroup.xa 0) := congr_arg (fun s : S => s.1.2) h
    ext x
    have hgen : ∀ y : Q, (∃ k : Fin 4, y = QuaternionGroup.a 1 ^ k.val) ∨
        (∃ k : Fin 4, y = QuaternionGroup.xa 0 * QuaternionGroup.a 1 ^ k.val) := by decide
    rcases hgen x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [map_pow, map_pow, hu]
    · rw [map_mul, map_mul, map_pow, map_pow, hv, hu]
  have htoS_surj : Function.Surjective toS := fun ⟨⟨u, v⟩, hu2, hv2, hvu⟩ => by
    have hu4 : u ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu2, ha2_sq]
    have hu_inv : u⁻¹ = u ^ 3 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hu4)).symm
    have hpow4 : ∀ n : ℕ, u ^ n = u ^ (n % 4) := fun n => by
      have hmod := Nat.div_add_mod n 4
      conv_lhs => rw [← hmod, pow_add, pow_mul, hu4, one_pow, one_mul]
    have huv : u * v = v * u ^ 3 := by
      have h1 : v * u = u⁻¹ * v := by rw [← hvu]; group
      have h2 : v * u ^ 3 = u * v := by
        calc v * u ^ 3 = v * u * u ^ 2 := by rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, mul_assoc]
          _ = u⁻¹ * v * u ^ 2 := by rw [h1]
          _ = u⁻¹ * (v * u ^ 2) := by group
          _ = u⁻¹ * (u⁻¹ * u⁻¹ * v) := by
            have hvu2 : v * u ^ 2 = u⁻¹ * u⁻¹ * v := by
              rw [sq, ← mul_assoc, h1, mul_assoc, h1]; group
            rw [hvu2]
          _ = (u⁻¹) ^ 3 * v := by rw [pow_three]; group
          _ = u * v := by
            have : (u⁻¹) ^ 3 = u := by rw [hu_inv, ← pow_mul, hpow4]; simp
            rw [this]
      exact h2.symm
    have huv_pow : ∀ n : ℕ, u ^ n * v = v * u ^ (3 * n) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, mul_assoc, huv, ← mul_assoc, ih, mul_assoc, ← pow_add,
          show 3 * n + 3 = 3 * (n + 1) by omega]
    have hu_zpow : ∀ i j : ZMod 4, u ^ (i + j).val = u ^ i.val * u ^ j.val := fun i j => by
      rw [ZMod.val_add, ← pow_add, ← hpow4]
    have hu_neg : ∀ i : ZMod 4, u ^ (-i).val = u ^ (3 * i.val) := fun i => by
      have h1 : (u ^ i.val) * (u ^ (-i).val) = 1 := by
        rw [← hu_zpow, add_neg_cancel, ZMod.val_zero, pow_zero]
      have h2 : (u ^ i.val) * (u ^ (3 * i.val)) = 1 := by
        rw [← pow_add, show i.val + 3 * i.val = 4 * i.val by omega, pow_mul, hu4, one_pow]
      exact mul_left_cancel (h1.trans h2.symm)
    let f : Q →* Q :=
      { toFun := fun x => match x with
          | QuaternionGroup.a i => u ^ i.val
          | QuaternionGroup.xa i => v * u ^ i.val
        map_one' := by change u ^ (0 : ZMod 4).val = 1; simp
        map_mul' := fun x y => by
          cases x with
          | a i =>
            cases y with
            | a j =>
              change u ^ (i + j).val = u ^ i.val * u ^ j.val
              exact hu_zpow i j
            | xa j =>
              change v * u ^ (j - i).val = u ^ i.val * (v * u ^ j.val)
              rw [← mul_assoc, huv_pow, mul_assoc, ← hu_neg, ← hu_zpow, sub_eq_neg_add, add_comm]
          | xa i =>
            cases y with
            | a j =>
              change v * u ^ (i + j).val = (v * u ^ i.val) * u ^ j.val
              rw [mul_assoc, hu_zpow]
            | xa j =>
              change u ^ (2 + j - i).val = (v * u ^ i.val) * (v * u ^ j.val)
              calc u ^ (2 + j - i).val
                  = u ^ ((2 : ZMod 4) + (j + -i)).val := by ring_nf
                _ = u ^ (2 : ZMod 4).val * u ^ (j + -i).val := hu_zpow _ _
                _ = (v * v) * (u ^ (-i).val * u ^ j.val) := by
                  have hcomm_u : u ^ j.val * u ^ (-i).val = u ^ (-i).val * u ^ j.val := by
                    rw [← pow_add, add_comm, pow_add]
                  rw [show (2 : ZMod 4).val = 2 by decide, hu2, ← hv2, sq, hu_zpow, hcomm_u]
                _ = v * (v * u ^ (3 * i.val)) * u ^ j.val := by rw [hu_neg]; group
                _ = v * (u ^ i.val * v) * u ^ j.val := by rw [huv_pow]
                _ = (v * u ^ i.val) * (v * u ^ j.val) := by group }
    have hf_inj : Function.Injective f := by
      have hu_ne1 : u ≠ 1 := fun h => ha2_ne1 (by rw [← hu2, h, one_pow])
      have hu_ne_a2 : u ≠ a2 := fun h => ha2_ne1 (by rw [← hu2, h, ha2_sq])
      have hu_ord : orderOf u = 4 := by
        have hdvd := orderOf_dvd_of_pow_eq_one hu4
        have hne1 : orderOf u ≠ 1 := fun h => hu_ne1 (orderOf_eq_one_iff.mp h)
        have hne2 : orderOf u ≠ 2 := fun h => ha2_ne1 (by
          have hp := pow_orderOf_eq_one u; rw [h, hu2] at hp; exact hp)
        have hle := Nat.le_of_dvd (by decide) hdvd; have hpos := orderOf_pos u
        interval_cases (orderOf u) <;> simp_all
      have hv_not : ∀ k : ZMod 4, v ≠ u ^ k.val := fun k hk => by
        have hcomm : v * u = u * v := by rw [hk, ← pow_succ, ← pow_succ']
        have hinv : u = u⁻¹ := by rw [← hvu, hcomm]; group
        have hu2_one : u ^ 2 = 1 := by rw [sq]; calc u * u = u * u⁻¹ := by rw [← hinv]
          _ = 1 := mul_inv_cancel u
        exact ha2_ne1 (hu2.symm.trans hu2_one)
      have hu_inj : ∀ i j : ZMod 4, u ^ i.val = u ^ j.val → i = j := fun i j hij => by
        have hmod := pow_eq_pow_iff_modEq.mp hij
        rw [hu_ord, Nat.ModEq, Nat.mod_eq_of_lt i.val_lt, Nat.mod_eq_of_lt j.val_lt] at hmod
        exact ZMod.val_injective 4 hmod
      intro x y hxy
      cases x with
      | a i =>
        cases y with
        | a j => exact congr_arg QuaternionGroup.a (hu_inj i j hxy)
        | xa j =>
          exfalso
          have h1 : v = u ^ (i - j).val := by
            have h2 : u ^ i.val = v * u ^ j.val := hxy
            calc v = u ^ i.val * (u ^ j.val)⁻¹ := by rw [h2]; group
              _ = u ^ i.val * u ^ (-j).val := by
                have : (u ^ j.val)⁻¹ = u ^ (-j).val :=
                  (eq_inv_of_mul_eq_one_left (by rw [← hu_zpow, neg_add_cancel, ZMod.val_zero, pow_zero])).symm
                rw [this]
              _ = u ^ (i - j).val := by rw [← hu_zpow, sub_eq_add_neg]
          exact hv_not (i - j) h1
      | xa i =>
        cases y with
        | a j =>
          exfalso
          have h1 : v = u ^ (j - i).val := by
            have h2 : v * u ^ i.val = u ^ j.val := hxy
            calc v = u ^ j.val * (u ^ i.val)⁻¹ := by rw [← h2]; group
              _ = u ^ j.val * u ^ (-i).val := by
                have : (u ^ i.val)⁻¹ = u ^ (-i).val :=
                  (eq_inv_of_mul_eq_one_left (by rw [← hu_zpow, neg_add_cancel, ZMod.val_zero, pow_zero])).symm
                rw [this]
              _ = u ^ (j - i).val := by rw [← hu_zpow, sub_eq_add_neg]
          exact hv_not (j - i) h1
        | xa j => exact congr_arg QuaternionGroup.xa (hu_inj i j (mul_left_cancel hxy))
    let φ : MulAut Q := MulEquiv.ofBijective f (bijective_of_injective_of_card_eq hf_inj rfl)
    refine ⟨φ, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change u ^ (1 : ZMod 4).val = u; rw [show (1 : ZMod 4).val = 1 by decide, pow_one]
    · change v * u ^ (0 : ZMod 4).val = v; simp
  rw [Nat.card_congr (Equiv.ofBijective toS ⟨htoS_inj, htoS_surj⟩), Nat.card_eq_fintype_card]
  decide

/-- Every element of `Heis3 3` has `x ^ 3 = 1`, so `Monoid.exponent (Heis3 3) = 3`. -/
lemma heis3_three_cube (x : Heis3 3) : x ^ 3 = 1 := by
  rw [pow_three, ← mul_assoc]
  apply Heis3.ext
  · change (x.v + x.v) + x.v = 0
    have h3z : (3 : ZMod 3) = 0 := three_eq_zero_zmod3
    ext i; simp only [Pi.add_apply, Pi.zero_apply]
    calc x.v i + x.v i + x.v i = 3 * x.v i := by ring
      _ = 0 := by rw [h3z, zero_mul]
  · change (x.z + x.z + (2 : ZMod 3)⁻¹ * sympForm x.v x.v) + x.z +
      (2 : ZMod 3)⁻¹ * sympForm (x.v + x.v) x.v = 0
    have hs1 : sympForm x.v x.v = 0 := by unfold sympForm; ring
    have hs2 : sympForm (x.v + x.v) x.v = 0 := by unfold sympForm; simp; ring
    have h3z : (3 : ZMod 3) = 0 := three_eq_zero_zmod3
    rw [hs1, hs2, mul_zero, add_zero, add_zero]
    calc x.z + x.z + x.z = 3 * x.z := by ring
      _ = 0 := by rw [h3z, zero_mul]

/-- The only involution in `SL_2(3)` is `-1`. -/
private lemma sl2_3_involution_eq_neg_one (M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (hM2 : M ^ 2 = 1) (hdet : M.1.det = 1) : M = 1 ∨ M = -1 := by
  have hf2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hCH : M.1 ^ 2 - (M.1 0 0 + M.1 1 1) • M.1 + 1 = 0 := by
    ext i j; rcases hf2 i with rfl | rfl <;> rcases hf2 j with rfl | rfl
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.zero_apply]
      rw [Matrix.det_fin_two] at hdet; linear_combination -hdet
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.zero_apply]; ring
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        Matrix.zero_apply]; ring
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.zero_apply]
      rw [Matrix.det_fin_two] at hdet; linear_combination -hdet
  have hM2m : M.1 ^ 2 = 1 := congr_arg Units.val hM2
  rw [hM2m] at hCH
  rcases zmod3_cases_34 (M.1 0 0 + M.1 1 1) with htr | htr | htr
  · exfalso; rw [htr, zero_smul, sub_zero] at hCH
    have h00 := congr_fun (congr_fun hCH 0) 0
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.zero_apply] at h00
    exact (by decide : (1 : ZMod 3) + 1 ≠ 0) h00
  · right; apply Units.ext; ext i j
    have hij := congr_fun (congr_fun hCH i) j
    rw [htr, one_smul] at hij
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Units.val_neg, Units.val_one,
      Matrix.neg_apply] at hij ⊢
    linear_combination -hij + three_eq_zero_zmod3 * (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j
  · left; apply Units.ext; ext i j
    have hij := congr_fun (congr_fun hCH i) j
    rw [htr, neg_one_smul, sub_neg_eq_add] at hij
    simp only [Matrix.add_apply, Matrix.zero_apply, Units.val_one] at hij ⊢
    linear_combination hij - three_eq_zero_zmod3 * (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j

/-- Any element of `GL_2(3)` of `3'`-order commuting with an element of order `3` is `±1`. -/
private lemma gl2_3_comm_order3_coprime (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (hA_ne1 : A ≠ 1) (hA3 : A ^ 3 = 1) (hcomm : B * A = A * B) (hcop : Nat.Coprime (orderOf B) 3) :
    B = 1 ∨ B = -1 := by
  let N : Matrix (Fin 2) (Fin 2) (ZMod 3) := A.1 - 1
  have hN3 : N ^ 3 = 0 := by
    have hA3m : A.1 ^ 3 = 1 := congr_arg Units.val hA3
    have hexp : (A.1 - 1) ^ 3 = A.1 ^ 3 - 3 • A.1 ^ 2 + 3 • A.1 - 1 := by
      rw [pow_three, pow_two]; noncomm_ring
    have h3z : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 3), (3 : ℕ) • M = 0 := fun M => by
      ext i j; simp [show (3 : ZMod 3) = 0 by decide]
    change (A.1 - 1) ^ 3 = 0; rw [hexp, h3z, h3z, hA3m]; simp
  have hN_ne0 : N ≠ 0 := fun h0 => hA_ne1 (Units.ext (sub_eq_zero.mp h0))
  have hex_vw : ∃ v w : Fin 2 → ZMod 3, v ≠ 0 ∧ N.mulVec v = 0 ∧ N.mulVec w = v := by
    have hex_w0 : ∃ w₀ : Fin 2 → ZMod 3, N.mulVec w₀ ≠ 0 := by
      by_contra hall; push Not at hall
      apply hN_ne0; ext i j
      have := congr_fun (hall (Pi.single j 1)) i; simpa [Matrix.mulVec_single] using this
    obtain ⟨w₀, hw₀⟩ := hex_w0
    by_cases h1 : N.mulVec (N.mulVec w₀) = 0
    · exact ⟨N.mulVec w₀, w₀, hw₀, h1, rfl⟩
    · refine ⟨N.mulVec (N.mulVec w₀), N.mulVec w₀, h1, ?_, rfl⟩
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show N * N * N = N ^ 3 by rw [pow_three, mul_assoc],
        hN3, Matrix.zero_mulVec]
  obtain ⟨v, w, hv_ne0, hNv, hNw⟩ := hex_vw
  have hlin : ∀ a b : ZMod 3, a • v + b • w = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    have h1 : N.mulVec (a • v + b • w) = 0 := by rw [hab, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hNv, hNw, smul_zero, zero_add] at h1
    have hb0 : b = 0 := (smul_eq_zero.mp h1).resolve_right hv_ne0
    rw [hb0, zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.mp hab).resolve_right hv_ne0, hb0⟩
  have hspan : ∀ u : Fin 2 → ZMod 3, ∃ a b : ZMod 3, u = a • v + b • w := by
    let f : ZMod 3 × ZMod 3 → (Fin 2 → ZMod 3) := fun p => p.1 • v + p.2 • w
    have hf_inj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
      have hsub : (a₁ - a₂) • v + (b₁ - b₂) • w = 0 := by
        ext i; have hi := congr_fun h i; simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linear_combination hi
      obtain ⟨ha, hb⟩ := hlin _ _ hsub
      exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)
    have hf_bij := bijective_of_injective_of_card_eq hf_inj (by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide)
    intro u; obtain ⟨⟨a, b⟩, hab⟩ := hf_bij.2 u; exact ⟨a, b, hab.symm⟩
  have hcommN : B.1 * N = N * B.1 := by
    have hcomm' : B.1 * A.1 = A.1 * B.1 := congr_arg Units.val hcomm
    dsimp only [N]; rw [mul_sub, sub_mul, mul_one, one_mul, hcomm']
  have hNBv : N.mulVec (B.1.mulVec v) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hcommN, ← Matrix.mulVec_mulVec, hNv, Matrix.mulVec_zero]
  obtain ⟨c, d0, hBv⟩ := hspan (B.1.mulVec v)
  have hd0 : d0 = 0 := by
    rw [hBv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hNv, hNw, smul_zero, zero_add] at hNBv
    exact (smul_eq_zero.mp hNBv).resolve_right hv_ne0
  rw [hd0, zero_smul, add_zero] at hBv
  have hc_ne0 : c ≠ 0 := fun hc0 => hv_ne0 (by
    rw [hc0, zero_smul] at hBv
    have hinv := congr_arg (B⁻¹).1.mulVec hBv
    simpa [Matrix.mulVec_mulVec] using hinv)
  obtain ⟨d, c', hBw⟩ := hspan (B.1.mulVec w)
  have hNBw : N.mulVec (B.1.mulVec w) = c • v := by
    rw [Matrix.mulVec_mulVec, ← hcommN, ← Matrix.mulVec_mulVec, hNw, hBv]
  rw [hBw, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hNv, hNw, smul_zero, zero_add] at hNBw
  have hcc' : c' = c := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hNBw, sub_self])).resolve_right hv_ne0)
  rw [hcc'] at hBw
  have hc_cases : c = 1 ∨ c = -1 := (zmod3_cases_34 c).resolve_left hc_ne0
  have hB3_v : (B ^ 3).1.mulVec v = c • v := by
    have hpow : ∀ n : ℕ, (B ^ n).1.mulVec v = (c ^ n) • v := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul, pow_succ', mul_comm]
    rw [hpow 3]; congr 1; rcases hc_cases with hc | hc <;> rw [hc] <;> ring
  have hB3_w : (B ^ 3).1.mulVec w = c • w := by
    have hB2_val : (B ^ 2).1 = B.1 * B.1 := by rw [sq, Units.val_mul]
    have hB3_val : (B ^ 3).1 = B.1 * (B ^ 2).1 := by rw [pow_succ', Units.val_mul]
    have h1 : (B ^ 2).1.mulVec w = (c ^ 2) • w + (2 * c * d) • v := by
      rw [hB2_val, ← Matrix.mulVec_mulVec, hBw, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hBw, hBv, smul_add, smul_smul, smul_smul]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hB3_val, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hBw, hBv]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h3z : (3 : ZMod 3) = 0 := by decide
    rcases hc_cases with hc | hc <;> rw [hc]
    · linear_combination h3z * d * v i
    · linear_combination h3z * d * v i
  have hB3_eq : B ^ 3 = if c = 1 then 1 else -1 := by
    apply Units.ext; apply Matrix.ext_of_mulVec_single; intro j
    obtain ⟨a, b, hj⟩ := hspan (Pi.single j 1)
    rw [hj, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hB3_v, hB3_w]
    rcases hc_cases with hc1 | hcm1
    · simp [hc1]
    · have hne : c ≠ 1 := by rw [hcm1]; decide
      simp only [hne, ↓reduceIte]
      simp only [hcm1, Units.val_neg, Units.val_one, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul, smul_neg]
  have hB6 : B ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hB3_eq]
    split_ifs <;> simp
  have hdvd2 : orderOf B ∣ 2 :=
    hcop.dvd_of_dvd_mul_right (show orderOf B ∣ 2 * 3 from orderOf_dvd_of_pow_eq_one hB6)
  have hB2 : B ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd2
  have hBeq : B = B ^ 3 := by rw [pow_succ, hB2, one_mul]
  rw [hBeq, hB3_eq]; split_ifs <;> simp

/-- No subgroup `S ≤ GL_2(3)` of order `12` has `O_3(S) = ⊥`. -/
private lemma gl2_3_no_subgroup_card_12_no_normal_sylow3
    (S : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
    (hcard : Nat.card S = 12) (hO3 : corePSubgroup S 3 = ⊥) : False := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Every Sylow 3-subgroup of S has order 3 and is nonnormal, so n_3(S) = 4.
  obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 S))
  have hP3_card : Nat.card P3 = 3 := by
    have h1 := P3.card_eq_multiplicity
    change Nat.card P3 = pPart 3 (Nat.card S) at h1
    rw [h1, hcard, pPart_three_12]
  have hP3_nn : ¬ (P3 : Subgroup S).Normal := fun hN => by
    have hle : (P3 : Subgroup S) ≤ corePSubgroup S 3 := le_corePSubgroup hN P3.isPGroup'
    rw [hO3, le_bot_iff] at hle
    have h1 : Nat.card P3 = 1 := by
      rw [hle]; exact Subgroup.card_bot
    omega
  have hnsyl3_dvd : Nat.card (Sylow 3 S) ∣ 4 := by
    have h1 := card_sylow_dvd_index_34 P3
    have hidx : (P3 : Subgroup S).index = 4 := by
      have hm := Subgroup.card_mul_index (P3 : Subgroup S)
      rw [hP3_card, hcard] at hm; omega
    rwa [hidx] at h1
  have hnsyl3_mod : Nat.card (Sylow 3 S) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 S
  have hnsyl3_ne1 : Nat.card (Sylow 3 S) ≠ 1 := fun h1 => hP3_nn (by
    have : Subsingleton (Sylow 3 S) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Sylow.normal_of_subsingleton P3)
  have hnsyl3_eq4 : Nat.card (Sylow 3 S) = 4 := by
    have hpos : 0 < Nat.card (Sylow 3 S) := Nat.card_pos
    have hle4 := Nat.le_of_dvd (by decide) hnsyl3_dvd
    interval_cases h : Nat.card (Sylow 3 S) <;> simp_all [Nat.ModEq]
  -- Count elements of order 3: each of the 4 Sylow 3-subgroups has 2 elements of order 3, pairwise disjoint.
  let ord3Set : Set S := {x : S | orderOf x = 3}
  have hord3_card : Nat.card ord3Set = 8 := by
    let f : (P : Sylow 3 S) × {x : P // x ≠ 1} → ord3Set := fun ⟨P, ⟨x, hx⟩⟩ =>
      ⟨x.1, by
        have hP_card : Nat.card P = 3 := by
          have h1 := P.card_eq_multiplicity
          change Nat.card P = pPart 3 (Nat.card S) at h1
          rw [h1, hcard, pPart_three_12]
        have hdvd : orderOf x ∣ 3 := by
          let _ : Fintype P := Fintype.ofFinite P
          have h1 := orderOf_dvd_card (x := x)
          rw [← Nat.card_eq_fintype_card] at h1
          exact h1.trans (dvd_of_eq hP_card)
        have ho : orderOf x = 3 := (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left
          (fun h => hx (orderOf_eq_one_iff.mp h))
        exact (orderOf_injective (P : Subgroup S).subtype Subtype.val_injective x).trans ho⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · rintro ⟨P₁, ⟨x₁, hx₁⟩⟩ ⟨P₂, ⟨x₂, hx₂⟩⟩ h
        have hval : x₁.1 = x₂.1 := congr_arg Subtype.val h
        have hP12 : P₁ = P₂ := by
          have hP1_card : Nat.card P₁ = 3 := by
            have h1 := P₁.card_eq_multiplicity; change Nat.card P₁ = pPart 3 (Nat.card S) at h1
            rw [h1, hcard, pPart_three_12]
          have hP2_card : Nat.card P₂ = 3 := by
            have h1 := P₂.card_eq_multiplicity; change Nat.card P₂ = pPart 3 (Nat.card S) at h1
            rw [h1, hcard, pPart_three_12]
          have hord : orderOf x₁.1 = 3 := by
            have hdvd : orderOf x₁ ∣ 3 := by
              let _ : Fintype P₁ := Fintype.ofFinite P₁
              have h1 := orderOf_dvd_card (x := x₁)
              rw [← Nat.card_eq_fintype_card] at h1
              exact h1.trans (dvd_of_eq hP1_card)
            have ho : orderOf x₁ = 3 := (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left
              (fun h0 => hx₁ (orderOf_eq_one_iff.mp h0))
            exact (orderOf_injective (P₁ : Subgroup S).subtype Subtype.val_injective x₁).trans ho
          have hzp_le1 : Subgroup.zpowers x₁.1 ≤ P₁ := Subgroup.zpowers_le.mpr x₁.2
          have hzp_le2 : Subgroup.zpowers x₁.1 ≤ P₂ := Subgroup.zpowers_le.mpr (hval ▸ x₂.2)
          have hzp_card : Nat.card (Subgroup.zpowers x₁.1) = 3 := by rw [Nat.card_zpowers, hord]
          have h1 := Subgroup.eq_of_le_of_card_ge hzp_le1 (by rw [hzp_card, hP1_card])
          have h2 := Subgroup.eq_of_le_of_card_ge hzp_le2 (by rw [hzp_card, hP2_card])
          exact Sylow.ext (h1.symm.trans h2)
        subst hP12
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hval)))
      · rintro ⟨x, hx⟩
        have hx3 : orderOf x = 3 := hx
        have hxp : IsPGroup 3 (Subgroup.zpowers x) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx3]; decide)
        obtain ⟨P, hP⟩ := hxp.exists_le_sylow
        have hxP : x ∈ (P : Subgroup S) := hP (Subgroup.mem_zpowers x)
        have hne : (⟨x, hxP⟩ : P) ≠ 1 := fun h => by
          have : x = 1 := congr_arg Subtype.val h
          rw [this, orderOf_one] at hx3; omega
        exact ⟨⟨P, ⟨⟨x, hxP⟩, hne⟩⟩, Subtype.ext rfl⟩
    let _ : Fintype (Sylow 3 S) := Fintype.ofFinite _
    let _ : ∀ P : Sylow 3 S, Fintype {x : P // x ≠ 1} := fun P => Fintype.ofFinite _
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfiber : ∀ P : Sylow 3 S, Fintype.card {x : P // x ≠ 1} = 2 := fun P => by
      have hP_card : Nat.card P = 3 := by
        have h1 := P.card_eq_multiplicity; change Nat.card P = pPart 3 (Nat.card S) at h1
        rw [h1, hcard, pPart_three_12]
      let _ : Fintype P := Fintype.ofFinite P
      have h1 : Fintype.card {x : P // x ≠ 1} = Fintype.card P - 1 := by
        have h2 := Fintype.card_subtype_compl (fun x : P => x = 1)
        rw [Fintype.card_subtype_eq] at h2; exact h2
      rw [h1, ← Nat.card_eq_fintype_card, hP_card]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hnsyl3_eq4]
  -- Therefore S has a unique (hence normal) Sylow 2-subgroup Q of order 4!
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 2 S))
  have hQ_card : Nat.card Q = 4 := by
    have h1 := Q.card_eq_multiplicity; change Nat.card Q = pPart 2 (Nat.card S) at h1
    rw [h1, hcard, pPart_two_12]
  have hQ_norm : (Q : Subgroup S).Normal := by
    have hdisj : ∀ (Q' : Sylow 2 S) (x : S), x ∈ (Q' : Subgroup S) → orderOf x ≠ 3 := fun Q' x hx ho3 => by
      obtain ⟨k, hk⟩ := Q'.isPGroup'.exists_orderOf_eq_pow ⟨x, hx⟩
      have h3 : 3 = 2 ^ k := by
        have h1 := orderOf_injective (Q' : Subgroup S).subtype Subtype.val_injective ⟨x, hx⟩
        change orderOf x = orderOf (⟨x, hx⟩ : Q') at h1
        rw [← ho3, h1, hk]
      have hdvd : 3 ∣ 2 ^ k := by rw [h3]
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd; omega
    have huniq : ∀ Q' : Sylow 2 S, Q' = Q := fun Q' => by
      have hsub : ((Q' : Subgroup S) : Set S) ⊆ ord3Setᶜ := fun x hx h3 => hdisj Q' x hx h3
      have hsubQ : ((Q : Subgroup S) : Set S) ⊆ ord3Setᶜ := fun x hx h3 => hdisj Q x hx h3
      have hcompl_card : Nat.card {x : S // x ∈ ord3Setᶜ} = 4 := by
        let _ : Fintype S := Fintype.ofFinite S
        have h1 : Fintype.card {x : S // ¬ orderOf x = 3} = Fintype.card S - Fintype.card {x : S // orderOf x = 3} :=
          Fintype.card_subtype_compl (fun x : S => orderOf x = 3)
        have h2 : Fintype.card S = 12 := by rw [← Nat.card_eq_fintype_card, hcard]
        have h3 : Fintype.card {x : S // orderOf x = 3} = 8 := by rw [← Nat.card_eq_fintype_card]; exact hord3_card
        rw [Nat.card_eq_fintype_card]; change Fintype.card {x : S // ¬ orderOf x = 3} = 4
        rw [h1, h2, h3]
      have hQ'card : Nat.card Q' = 4 := by
        have h1 := Q'.card_eq_multiplicity; change Nat.card Q' = pPart 2 (Nat.card S) at h1
        rw [h1, hcard, pPart_two_12]
      have heq_set : ∀ (T : Subgroup S), (T : Set S) ⊆ ord3Setᶜ → Nat.card T = 4 → (T : Set S) = ord3Setᶜ :=
        fun T hT hTc => by
          let i : T → {x : S // x ∈ ord3Setᶜ} := fun x => ⟨x.1, hT x.2⟩
          have hi : Function.Injective i := fun a b h => Subtype.ext (congr_arg (fun z : {x : S // x ∈ ord3Setᶜ} => z.1) h)
          have hbij := bijective_of_injective_of_card_eq hi (hTc.trans hcompl_card.symm)
          ext x; constructor
          · exact fun hx => hT hx
          · intro hx; obtain ⟨⟨y, hy⟩, hxy⟩ := hbij.2 ⟨x, hx⟩
            have : y = x := congr_arg Subtype.val hxy
            exact this ▸ hy
      exact Sylow.ext (SetLike.coe_injective ((heq_set Q' hsub hQ'card).trans (heq_set Q hsubQ hQ_card).symm))
    have : Subsingleton (Sylow 2 S) := ⟨fun a b => (huniq a).trans (huniq b).symm⟩
    exact Sylow.normal_of_subsingleton Q
  -- Pick x ∈ S of order 3; conjugation by x acts on Q of order 4.
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' 3 (show 3 ∣ Nat.card S by rw [hcard]; decide)
  have hx_ne1 : x.1 ≠ 1 := fun h => by
    have : x = 1 := Subtype.ext h; rw [this, orderOf_one] at hx_ord; omega
  have hx3 : x.1 ^ 3 = 1 := by
    have h1 := pow_orderOf_eq_one x; rw [hx_ord] at h1; exact congr_arg Subtype.val h1
  -- Any q ∈ Q fixed by x has q.1 ∈ {1, -1} by gl2_3_comm_order3_coprime.
  have hfix_sub : ∀ q : Q, x * q.1 * x⁻¹ = q.1 → q.1.1 = 1 ∨ q.1.1 = -1 := fun q hq => by
    have hcomm : q.1.1 * x.1 = x.1 * q.1.1 := by
      have hxq : x * q.1 = q.1 * x := by
        calc x * q.1 = (x * q.1 * x⁻¹) * x := by group
          _ = q.1 * x := by rw [hq]
      exact (congr_arg Subtype.val hxq).symm
    obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow q
    have hord_q : orderOf q.1.1 = 2 ^ k := by
      have h1 : orderOf q.1 = orderOf q := orderOf_injective (Q : Subgroup S).subtype Subtype.val_injective q
      have h2 : orderOf q.1.1 = orderOf q.1 := orderOf_injective S.subtype Subtype.val_injective q.1
      rw [h2, h1, hk]
    have hcop3 : Nat.Coprime (orderOf q.1.1) 3 := by rw [hord_q]; exact (by decide : Nat.Coprime 2 3).pow_left k
    exact gl2_3_comm_order3_coprime x.1 q.1.1 hx_ne1 hx3 hcomm hcop3
  -- Look at the 3 nonidentity elements of Q; since |Q| = 4 and x has order 3, x fixes 1 or all 4!
  have hno_fix : ∀ q : Q, q ≠ 1 → x * q.1 * x⁻¹ ≠ q.1 := by
    intro q hq_ne1 hq_fix
    have hq_m1 : q.1.1 = -1 := (hfix_sub q hq_fix).resolve_left (fun h => hq_ne1 (Subtype.ext (Subtype.ext h)))
    have hex_r : ∃ r : Q, r ≠ 1 ∧ r ≠ q := by
      by_contra hall; push Not at hall
      let f : Q → Bool := fun y => decide (y = 1)
      have hf_inj : Function.Injective f := fun a b hab => by
        by_cases ha : a = 1
        · subst ha; by_cases hb : b = 1
          · exact hb.symm
          · simp [f, hb] at hab
        · by_cases hb : b = 1
          · subst hb; simp [f, ha] at hab
          · exact (hall a ha).trans (hall b hb).symm
      have hle2 : Nat.card Q ≤ 2 := (Nat.card_le_card_of_injective f hf_inj).trans (by rw [Nat.card_eq_fintype_card]; decide)
      omega
    obtain ⟨r, hr1, hrq⟩ := hex_r
    let r' : Q := ⟨x * r.1 * x⁻¹, hQ_norm.conj_mem r.1 r.2 x⟩
    let r'' : Q := ⟨x * r'.1 * x⁻¹, hQ_norm.conj_mem r'.1 r'.2 x⟩
    have hr'_ne1 : r' ≠ 1 := fun h => hr1 (Subtype.ext (by
      have h1 : x * r.1 * x⁻¹ = 1 := congr_arg Subtype.val h
      calc r.1 = x⁻¹ * (x * r.1 * x⁻¹) * x := by group
        _ = 1 := by rw [h1]; group))
    have hr'_neq : r' ≠ q := fun h => hrq (Subtype.ext (by
      have h1 : x * r.1 * x⁻¹ = q.1 := congr_arg Subtype.val h
      calc r.1 = x⁻¹ * (x * r.1 * x⁻¹) * x := by group
        _ = x⁻¹ * (x * q.1 * x⁻¹) * x := by rw [h1, hq_fix]
        _ = q.1 := by group))
    have hr''_ne1 : r'' ≠ 1 := fun h => hr'_ne1 (Subtype.ext (by
      have h1 : x * r'.1 * x⁻¹ = 1 := congr_arg Subtype.val h
      calc r'.1 = x⁻¹ * (x * r'.1 * x⁻¹) * x := by group
        _ = 1 := by rw [h1]; group))
    have hr''_neq : r'' ≠ q := fun h => hr'_neq (Subtype.ext (by
      have h1 : x * r'.1 * x⁻¹ = q.1 := congr_arg Subtype.val h
      calc r'.1 = x⁻¹ * (x * r'.1 * x⁻¹) * x := by group
        _ = x⁻¹ * (x * q.1 * x⁻¹) * x := by rw [h1, hq_fix]
        _ = q.1 := by group))
    have hcycle : x * r''.1 * x⁻¹ = r.1 := by
      have hx3s : x ^ 3 = 1 := Subtype.ext hx3
      change x * (x * (x * r.1 * x⁻¹) * x⁻¹) * x⁻¹ = r.1
      calc x * (x * (x * r.1 * x⁻¹) * x⁻¹) * x⁻¹
          = x ^ 3 * r.1 * (x ^ 3)⁻¹ := by rw [pow_three]; group
        _ = r.1 := by rw [hx3s]; group
    have hr_fix : r' = r := by
      by_cases h1 : r' = r
      · exact h1
      · have hex : r'' = r ∨ r'' = r' := by
          -- {1, q, r, r'} has 4 distinct elements, so it equals all of Q (card 4), forcing r'' ∈ {1, q, r, r'}!
          let emb4 : Fin 4 → Q := ![1, q, r, r']
          have hemb4_inj : Function.Injective emb4 := by
            intro i j hij
            have hf4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
            rcases hf4 i with rfl | rfl | rfl | rfl <;> rcases hf4 j with rfl | rfl | rfl | rfl
            · rfl
            · exact absurd hij.symm hq_ne1
            · exact absurd hij.symm hr1
            · exact absurd hij.symm hr'_ne1
            · exact absurd hij hq_ne1
            · rfl
            · exact absurd hij.symm hrq
            · exact absurd hij.symm hr'_neq
            · exact absurd hij hr1
            · exact absurd hij hrq
            · rfl
            · exact absurd hij.symm h1
            · exact absurd hij hr'_ne1
            · exact absurd hij hr'_neq
            · exact absurd hij h1
            · rfl
          have hbij := bijective_of_injective_of_card_eq hemb4_inj (by
            rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hQ_card.symm)
          obtain ⟨k, hk⟩ := hbij.2 r''
          have hf4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
          rcases hf4 k with rfl | rfl | rfl | rfl
          · exact absurd hk.symm hr''_ne1
          · exact absurd hk.symm hr''_neq
          · exact Or.inl hk.symm
          · exact Or.inr hk.symm
        rcases hex with h2 | h2
        · exfalso; apply h1; apply Subtype.ext
          calc r'.1 = x * r.1 * x⁻¹ := rfl
            _ = x * r''.1 * x⁻¹ := by rw [← h2]
            _ = r.1 := hcycle
        · exfalso; apply h1; apply Subtype.ext
          have h3 : x * r'.1 * x⁻¹ = r'.1 := congr_arg Subtype.val h2
          calc r'.1 = x⁻¹ * (x * r'.1 * x⁻¹) * x := by group
            _ = x⁻¹ * r'.1 * x := by rw [h3]
            _ = r.1 := by change x⁻¹ * (x * r.1 * x⁻¹) * x = r.1; group
    have hr_m1 : r.1.1 = -1 := (hfix_sub r (congr_arg Subtype.val hr_fix)).resolve_left
      (fun h => hr1 (Subtype.ext (Subtype.ext h)))
    exact hrq (Subtype.ext (Subtype.ext (hr_m1.trans hq_m1.symm)))
  -- So x has NO nonidentity fixed points in Q! Pick any q ∈ Q \ {1}; then {1, q, xqx⁻¹, x²qx⁻²} = Q!
  have hQ_nt : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q, hq_ne1⟩ := exists_ne (1 : Q)
  let q1 : Q := ⟨x * q.1 * x⁻¹, hQ_norm.conj_mem q.1 q.2 x⟩
  let q2 : Q := ⟨x * q1.1 * x⁻¹, hQ_norm.conj_mem q1.1 q1.2 x⟩
  have hq1_ne1 : q1 ≠ 1 := fun h => hq_ne1 (Subtype.ext (by
    have h1 : x * q.1 * x⁻¹ = 1 := congr_arg Subtype.val h
    calc q.1 = x⁻¹ * (x * q.1 * x⁻¹) * x := by group
      _ = 1 := by rw [h1]; group))
  have hq2_ne1 : q2 ≠ 1 := fun h => hq1_ne1 (Subtype.ext (by
    have h1 : x * q1.1 * x⁻¹ = 1 := congr_arg Subtype.val h
    calc q1.1 = x⁻¹ * (x * q1.1 * x⁻¹) * x := by group
      _ = 1 := by rw [h1]; group))
  have hq1_neq : q1 ≠ q := fun h => hno_fix q hq_ne1 (congr_arg Subtype.val h)
  have hq2_neq1 : q2 ≠ q1 := fun h => hno_fix q1 hq1_ne1 (congr_arg Subtype.val h)
  have hq2_neq : q2 ≠ q := fun h => hq1_neq (Subtype.ext (by
    have hx3s : x ^ 3 = 1 := Subtype.ext hx3
    have h1 : x * q1.1 * x⁻¹ = q.1 := congr_arg Subtype.val h
    calc q1.1 = x * q.1 * x⁻¹ := rfl
      _ = x * (x * q1.1 * x⁻¹) * x⁻¹ := by rw [h1]
      _ = x ^ 3 * q.1 * (x ^ 3)⁻¹ := by change x * (x * (x * q.1 * x⁻¹) * x⁻¹) * x⁻¹ = _; rw [pow_three]; group
      _ = q.1 := by rw [hx3s]; group))
  -- Since |Q| = 4, Q = {1, q, q1, q2}. Thus q * q1 must be q2 (cannot be 1, q, q1)!
  -- Wait: if q * q1 = 1 then q1 = q⁻¹, so q2 = x q⁻¹ x⁻¹ = q1⁻¹ = q, contradicting hq2_neq!
  have hqq1_eq : q * q1 = q2 := by
    have hmem : ∀ y : Q, y = 1 ∨ y = q ∨ y = q1 ∨ y = q2 := by
      let emb : Fin 4 → Q := ![1, q, q1, q2]
      have hemb_inj : Function.Injective emb := by
        intro i j hij
        have hf4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
        rcases hf4 i with rfl | rfl | rfl | rfl <;> rcases hf4 j with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hij.symm hq_ne1
        · exact absurd hij.symm hq1_ne1
        · exact absurd hij.symm hq2_ne1
        · exact absurd hij hq_ne1
        · rfl
        · exact absurd hij.symm hq1_neq
        · exact absurd hij.symm hq2_neq
        · exact absurd hij hq1_ne1
        · exact absurd hij hq1_neq
        · rfl
        · exact absurd hij.symm hq2_neq1
        · exact absurd hij hq2_ne1
        · exact absurd hij hq2_neq
        · exact absurd hij hq2_neq1
        · rfl
      have hbij := bijective_of_injective_of_card_eq hemb_inj (by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hQ_card.symm)
      intro y; obtain ⟨i, hi⟩ := hbij.2 y; fin_cases i <;> simp [emb] at hi <;> simp [hi]
    rcases hmem (q * q1) with h | h | h | h
    · exfalso
      have hq1_inv : q1 = q⁻¹ := eq_inv_of_mul_eq_one_right h
      have hq2_inv : q2 = q1⁻¹ := Subtype.ext (by
        change x * q1.1 * x⁻¹ = q1.1⁻¹
        have h1 : q1.1 = q.1⁻¹ := congr_arg Subtype.val hq1_inv
        have h2 : x * q.1 * x⁻¹ = q1.1 := rfl
        calc x * q1.1 * x⁻¹ = x * q.1⁻¹ * x⁻¹ := by rw [h1]
          _ = (x * q.1 * x⁻¹)⁻¹ := by group
          _ = q1.1⁻¹ := by rw [h2])
      rw [hq1_inv, inv_inv] at hq2_inv; exact hq2_neq hq2_inv
    · exfalso; exact hq1_ne1 (mul_left_cancel (h.trans (mul_one q).symm))
    · exfalso; exact hq_ne1 (mul_right_cancel (h.trans (one_mul q1).symm))
    · exact h
  have hq_sq : q ^ 2 = 1 := by
    by_contra hne
    have hq4 : q ^ 4 = 1 := by
      let _ : Fintype Q := Fintype.ofFinite Q
      have h1 := pow_card_eq_one (x := q)
      rw [← Nat.card_eq_fintype_card] at h1
      exact hQ_card ▸ h1
    have hq2_ord2 : (q ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hq4
    have hq_ord4 : orderOf q = 4 := by
      have hdvd := orderOf_dvd_of_pow_eq_one hq4
      have hne1 : orderOf q ≠ 1 := fun h => hq_ne1 (orderOf_eq_one_iff.mp h)
      have hne2 : orderOf q ≠ 2 := fun h => hne (by have hp := pow_orderOf_eq_one q; rw [h] at hp; exact hp)
      have hle := Nat.le_of_dvd (by decide) hdvd; have hpos := orderOf_pos q
      interval_cases (orderOf q) <;> simp_all
    have hq_gen : ∀ y : Q, ∃ k : Fin 4, y = q ^ k.val := by
      let f : Fin 4 → Q := fun k => q ^ k.val
      have hf_inj : Function.Injective f := fun i j hij => by
        have hmod := pow_eq_pow_iff_modEq.mp hij
        rw [hq_ord4, Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hmod
        exact Fin.ext hmod
      have hbij := bijective_of_injective_of_card_eq hf_inj (by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hQ_card.symm)
      intro y; obtain ⟨k, hk⟩ := hbij.2 y; exact ⟨k, hk.symm⟩
    have hfix_q2 : x * (q ^ 2).1 * x⁻¹ = (q ^ 2).1 := by
      let y : Q := ⟨x * (q ^ 2).1 * x⁻¹, hQ_norm.conj_mem (q ^ 2).1 (q ^ 2).2 x⟩
      have hy2 : y ^ 2 = 1 := Subtype.ext (by
        change (x * (q ^ 2).1 * x⁻¹) ^ 2 = 1; rw [conj_pow, show (q ^ 2).1 ^ 2 = 1 from congr_arg Subtype.val hq2_ord2]; group)
      have hy_ne1 : y ≠ 1 := fun h => hne (Subtype.ext (by
        have h1 : x * (q ^ 2).1 * x⁻¹ = 1 := congr_arg Subtype.val h
        calc (q ^ 2).1 = x⁻¹ * (x * (q ^ 2).1 * x⁻¹) * x := by group
          _ = 1 := by rw [h1]; group))
      obtain ⟨k, hk⟩ := hq_gen y
      fin_cases k
      · exact absurd hk hy_ne1
      · exfalso; rw [hk, pow_one] at hy2; exact hne hy2
      · exact congr_arg Subtype.val hk
      · exfalso; rw [hk] at hy2
        have h1 : q ^ 6 = 1 := by rw [← pow_mul] at hy2; exact hy2
        have h2 : q ^ 2 = 1 := by
          calc q ^ 2 = q ^ 4 * q ^ 2 := by rw [hq4, one_mul]
            _ = q ^ 6 := by rw [← pow_add]
            _ = 1 := h1
        exact hne h2
    exact hno_fix (q ^ 2) hne hfix_q2
  -- Now det(q) = det(q1) = det(q2), and q * q1 = q2 => det(q) * det(q) = det(q) => det(q) = 1!
  have hdet_eq1 : q1.1.1.1.det = q.1.1.1.det := by
    change (x.1 * q.1.1 * x.1⁻¹).1.det = q.1.1.1.det
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]
  have hdet_eq2 : q2.1.1.1.det = q.1.1.1.det := by
    have : q2.1.1.1.det = q1.1.1.1.det := by
      change (x.1 * q1.1.1 * x.1⁻¹).1.det = q1.1.1.1.det
      rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]
    exact this.trans hdet_eq1
  have hdet_q : q.1.1.1.det = 1 := by
    have hmul : q.1.1.1.det * q1.1.1.1.det = q2.1.1.1.det := by
      have h1 := congr_arg (fun y : Q => y.1.1.1.det) hqq1_eq
      rw [← Matrix.det_mul]; exact h1
    rw [hdet_eq1, hdet_eq2] at hmul
    have hne0 : q.1.1.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det q.1.1.1).mp q.1.1.isUnit).ne_zero
    exact mul_left_cancel₀ hne0 (hmul.trans (mul_one _).symm)
  rcases sl2_3_involution_eq_neg_one q.1.1 (congr_arg (fun y : Q => y.1.1) hq_sq) hdet_q with h1 | hm1
  · exact hq_ne1 (Subtype.ext (Subtype.ext h1))
  · exact hno_fix q hq_ne1 (Subtype.ext (by change x.1 * q.1.1 * x.1⁻¹ = q.1.1; rw [hm1]; simp))

/-- Every subgroup `S ≤ GL_2(3)` with `3 ∣ |S|` and `O_3(S) = ⊥` has `|S| = 24` or `|S| = 48`;
if `|S| = 24`, then `S` admits a surjective homomorphism onto `Multiplicative (ZMod 3)`. -/
private lemma gl2_3_subgroup_card_24_or_48
    (S : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
    (h3 : 3 ∣ Nat.card S) (hO3 : corePSubgroup S 3 = ⊥) :
    Nat.card S = 48 ∨
    (Nat.card S = 24 ∧ ∃ φ : S →* Multiplicative (ZMod 3), Function.Surjective φ) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdvd48 : Nat.card S ∣ 48 := card_GL2_3 ▸ Subgroup.card_subgroup_dvd_card S
  obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 S))
  have hP3_card : Nat.card P3 = 3 := by
    have h1 := P3.card_eq_multiplicity; change Nat.card P3 = pPart 3 (Nat.card S) at h1
    rw [h1]; unfold pPart
    have hle : (Nat.card S).factorization 3 ≤ 1 := by
      have := (Nat.factorization_le_iff_dvd Nat.card_pos.ne' (by decide : (48 : ℕ) ≠ 0)).mpr hdvd48 3
      rw [fact_48_3] at this; exact this
    have hge : 1 ≤ (Nat.card S).factorization 3 :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three Nat.card_pos.ne').mp h3
    have heq : (Nat.card S).factorization 3 = 1 := le_antisymm hle hge
    rw [heq, pow_one]
  have hP3_nn : ¬ (P3 : Subgroup S).Normal := fun hN => by
    have hle : (P3 : Subgroup S) ≤ corePSubgroup S 3 := le_corePSubgroup hN P3.isPGroup'
    rw [hO3, le_bot_iff] at hle
    have h1 : Nat.card P3 = 1 := by
      rw [hle]; exact Subgroup.card_bot
    omega
  have hnsyl3_dvd_idx : Nat.card (Sylow 3 S) ∣ (P3 : Subgroup S).index := card_sylow_dvd_index_34 P3
  have hidx_dvd16 : (P3 : Subgroup S).index ∣ 16 := by
    have hm := Subgroup.card_mul_index (P3 : Subgroup S)
    rw [hP3_card] at hm
    rcases hdvd48 with ⟨k, hk⟩
    refine ⟨k, ?_⟩; nlinarith
  have hnsyl3_dvd16 : Nat.card (Sylow 3 S) ∣ 16 := hnsyl3_dvd_idx.trans hidx_dvd16
  have hnsyl3_mod : Nat.card (Sylow 3 S) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 S
  have hnsyl3_ne1 : Nat.card (Sylow 3 S) ≠ 1 := fun h1 => hP3_nn (by
    have : Subsingleton (Sylow 3 S) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Sylow.normal_of_subsingleton P3)
  have h4_dvd_nsyl3 : 4 ∣ Nat.card (Sylow 3 S) := by
    have hpos : 0 < Nat.card (Sylow 3 S) := Nat.card_pos
    have hle16 := Nat.le_of_dvd (by decide) hnsyl3_dvd16
    interval_cases h : Nat.card (Sylow 3 S) <;> simp_all [Nat.ModEq]
  have h12_dvd : 12 ∣ Nat.card S := by
    have hm := Subgroup.card_mul_index (P3 : Subgroup S)
    rw [hP3_card] at hm
    have h4_dvd_idx : 4 ∣ (P3 : Subgroup S).index := h4_dvd_nsyl3.trans hnsyl3_dvd_idx
    rcases h4_dvd_idx with ⟨m, hm'⟩
    exact ⟨m, by omega⟩
  have hcases : Nat.card S = 12 ∨ Nat.card S = 24 ∨ Nat.card S = 48 := by
    rcases h12_dvd with ⟨k, hk⟩
    have hk_dvd4 : k ∣ 4 := by rcases hdvd48 with ⟨m, hm⟩; refine ⟨m, ?_⟩; nlinarith
    have hk_pos : 0 < k := by have := Nat.card_pos (α := S); omega
    have hk_le4 := Nat.le_of_dvd (by decide) hk_dvd4
    interval_cases k <;> simp_all
  rcases hcases with h12 | h24 | h48
  · exact absurd h12 (fun h => gl2_3_no_subgroup_card_12_no_normal_sylow3 S h hO3)
  · right; refine ⟨h24, ?_⟩
    -- Prove S = SL_2(3) (all matrices in S have det = 1), else S ∩ SL_2(3) has order 12 with O_3 = ⊥!
    let detHom : S →* (ZMod 3)ˣ :=
      (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ZMod 3)).comp S.subtype
    have hker_eq_top : detHom.ker = ⊤ := by
      by_contra hne
      have hdet_surj : Function.Surjective detHom := by
        have hker_lt : Nat.card detHom.ker < 24 := by
          have hle := Subgroup.card_subgroup_dvd_card detHom.ker
          rw [h24] at hle
          have hne24 : Nat.card detHom.ker ≠ 24 := fun hc => hne (Subgroup.eq_of_le_of_card_ge le_top (by
            rw [hc, Nat.card_congr Subgroup.topEquiv.toEquiv, h24]))
          have hle24 := Nat.le_of_dvd (by decide) hle; omega
        have hr_card : Nat.card detHom.range = 2 := by
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup detHom.ker
          rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange detHom).toEquiv, h24] at h1
          have hr_dvd : Nat.card detHom.range ∣ 2 := by
            have hsub := Subgroup.card_subgroup_dvd_card detHom.range
            have hz2 : Nat.card (ZMod 3)ˣ = 2 := by rw [Nat.card_eq_fintype_card, card_zmod3_units]
            rwa [hz2] at hsub
          have hr_pos : 0 < Nat.card detHom.range := Nat.card_pos
          have hr_le2 := Nat.le_of_dvd (by decide) hr_dvd
          interval_cases hr : Nat.card detHom.range <;> omega
        intro u
        have htop : detHom.range = ⊤ := Subgroup.eq_of_le_of_card_ge le_top (by
          rw [hr_card, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, card_zmod3_units])
        have hmem : u ∈ detHom.range := htop ▸ Subgroup.mem_top u
        exact hmem
      have hker_card : Nat.card detHom.ker = 12 := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup detHom.ker
        have h2 : Nat.card (S ⧸ detHom.ker) = 2 := by
          rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detHom hdet_surj).toEquiv,
            Nat.card_eq_fintype_card, card_zmod3_units]
        rw [h2, h24] at h1; omega
      let S0 : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := detHom.ker.map S.subtype
      have hS0_card : Nat.card S0 = 12 :=
        (Nat.card_congr (detHom.ker.equivMapOfInjective S.subtype Subtype.val_injective).toEquiv).symm.trans hker_card
      have hS0_O3 : corePSubgroup S0 3 = ⊥ := by
        let eS0 : detHom.ker ≃* S0 := detHom.ker.equivMapOfInjective S.subtype Subtype.val_injective
        let K : Subgroup S := (corePSubgroup S0 3).comap eS0.toMonoidHom |>.map detHom.ker.subtype
        have hK_p : IsPGroup 3 K := by
          have h1 : IsPGroup 3 (corePSubgroup S0 3) := isPGroup_corePSubgroup 3
          have h2 : IsPGroup 3 ((corePSubgroup S0 3).comap eS0.toMonoidHom) := by
            have eK : ((corePSubgroup S0 3).comap eS0.toMonoidHom) ≃* corePSubgroup S0 3 :=
              { toFun := fun x => ⟨eS0 x.1, x.2⟩
                invFun := fun y => ⟨eS0.symm y.1, by simp [y.2]⟩
                left_inv := fun x => Subtype.ext (eS0.symm_apply_apply x.1)
                right_inv := fun y => Subtype.ext (eS0.apply_symm_apply y.1)
                map_mul' := fun a b => Subtype.ext (map_mul eS0 a.1 b.1) }
            exact h1.of_injective eK.toMonoidHom eK.injective
          exact h2.map detHom.ker.subtype
        have hK_norm : K.Normal := by
          constructor; intro x hx g
          rcases hx with ⟨⟨y, hyker⟩, hy, rfl⟩
          have hker_norm : detHom.ker.Normal := detHom.normal_ker
          have hgy_ker : g * y * g⁻¹ ∈ detHom.ker := hker_norm.conj_mem y hyker g
          refine ⟨⟨g * y * g⁻¹, hgy_ker⟩, ?_, rfl⟩
          let ψ : MulAut S0 :=
            { toFun := fun z => ⟨g.1 * z.1 * g.1⁻¹, by
                rcases z.2 with ⟨w, hw, hw_eq⟩
                refine ⟨g * w * g⁻¹, hker_norm.conj_mem w hw g, ?_⟩
                change g.1 * w.1 * g.1⁻¹ = g.1 * z.1 * g.1⁻¹; rw [show w.1 = z.1 from hw_eq]⟩
              invFun := fun z => ⟨g.1⁻¹ * z.1 * g.1, by
                rcases z.2 with ⟨w, hw, hw_eq⟩
                refine ⟨g⁻¹ * w * g, by simpa [mul_assoc] using hker_norm.conj_mem' w hw g, ?_⟩
                change g.1⁻¹ * w.1 * g.1 = g.1⁻¹ * z.1 * g.1; rw [show w.1 = z.1 from hw_eq]⟩
              left_inv := fun z => Subtype.ext (by group)
              right_inv := fun z => Subtype.ext (by group)
              map_mul' := fun a b => Subtype.ext (by change g.1 * (a.1 * b.1) * g.1⁻¹ = (g.1 * a.1 * g.1⁻¹) * (g.1 * b.1 * g.1⁻¹); group) }
          have hchar : (corePSubgroup S0 3).Characteristic := by
            rw [Subgroup.characteristic_iff_map_le]; intro φ
            have hp_map : IsPGroup 3 ((corePSubgroup S0 3).map φ.toMonoidHom) :=
              (isPGroup_corePSubgroup 3).map φ.toMonoidHom
            have hnorm_map : ((corePSubgroup S0 3).map φ.toMonoidHom).Normal := by
              constructor; intro u hu v
              rcases hu with ⟨w, hw, rfl⟩
              exact ⟨φ.symm v * w * (φ.symm v)⁻¹, (corePSubgroup_normal S0 3).conj_mem w hw (φ.symm v), by simp⟩
            exact le_corePSubgroup hnorm_map hp_map
          have hmem : ψ (eS0 ⟨y, hyker⟩) ∈ corePSubgroup S0 3 :=
            (Subgroup.characteristic_iff_map_le.mp hchar ψ) ⟨eS0 ⟨y, hyker⟩, hy, rfl⟩
          exact hmem
        have hK_bot : K = ⊥ := le_bot_iff.mp ((le_corePSubgroup hK_norm hK_p).trans (le_of_eq hO3))
        rw [eq_bot_iff]; intro z hz
        have hzK : (eS0.symm z).1 ∈ K := ⟨eS0.symm z, by simpa using hz, rfl⟩
        rw [hK_bot, Subgroup.mem_bot] at hzK
        have h1 : eS0.symm z = 1 := Subtype.ext hzK
        have : z = eS0 1 := by rw [← h1, eS0.apply_symm_apply]
        simpa using this
      exact gl2_3_no_subgroup_card_12_no_normal_sylow3 S0 hS0_card hS0_O3
    -- Now S = SL_2(3) (every element has det = 1). Its Sylow 2-subgroup Q_8 is normal (unique of order 8)!
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 2 S))
    have hQ_card : Nat.card Q = 8 := by
      have h1 := Q.card_eq_multiplicity; change Nat.card Q = pPart 2 (Nat.card S) at h1
      rw [h1, h24, pPart_two_24_34]
    have hS_det1 : ∀ x : S, x.1.1.det = 1 := fun x => by
      have hx : x ∈ detHom.ker := hker_eq_top ▸ Subgroup.mem_top x
      exact congr_arg Units.val hx
    have h8_card : Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) // M.1.det = 1 ∧ M ^ 8 = 1} = 8 :=
      card_sl2_3_pow8
    have hQ_norm : (Q : Subgroup S).Normal := by
      have huniq : ∀ Q' : Sylow 2 S, Q' = Q := fun Q' => by
        have hQ'_card : Nat.card Q' = 8 := by
          have h1 := Q'.card_eq_multiplicity; change Nat.card Q' = pPart 2 (Nat.card S) at h1
          rw [h1, h24, pPart_two_24_34]
        have hsub : ∀ (T : Sylow 2 S), Nat.card T = 8 →
            ∀ x : S, x ∈ (T : Subgroup S) → x.1.1.det = 1 ∧ x.1 ^ 8 = 1 := fun T hTc x hx => by
          refine ⟨hS_det1 x, ?_⟩
          let _ : Fintype T := Fintype.ofFinite T
          have h1 : (⟨x, hx⟩ : T) ^ 8 = 1 := by
            have hpow := pow_card_eq_one (x := (⟨x, hx⟩ : T))
            rw [← Nat.card_eq_fintype_card] at hpow
            exact hTc ▸ hpow
          exact congr_arg (fun y : T => y.1.1) h1
        let target := {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) // M.1.det = 1 ∧ M ^ 8 = 1}
        have hbij_T : ∀ (T : Sylow 2 S) (hTc : Nat.card T = 8),
            ∀ M : target, ∃ x : T, x.1.1 = M.1 := fun T hTc => by
          let f : T → target := fun x => ⟨x.1.1, hsub T hTc x.1 x.2⟩
          have hf_inj : Function.Injective f := fun a b h =>
            Subtype.ext (Subtype.ext (congr_arg (fun z : target => z.1) h))
          have hbij := bijective_of_injective_of_card_eq hf_inj (hTc.trans h8_card.symm)
          intro M; obtain ⟨x, hx⟩ := hbij.2 M; exact ⟨x, congr_arg Subtype.val hx⟩
        apply Sylow.ext; ext x; constructor
        · intro hx
          obtain ⟨y, hy⟩ := hbij_T Q hQ_card ⟨x.1, hsub Q' hQ'_card x hx⟩
          have : y.1 = x := Subtype.ext hy
          exact this ▸ y.2
        · intro hx
          obtain ⟨y, hy⟩ := hbij_T Q' hQ'_card ⟨x.1, hsub Q hQ_card x hx⟩
          have : y.1 = x := Subtype.ext hy
          exact this ▸ y.2
      have : Subsingleton (Sylow 2 S) := ⟨fun a b => (huniq a).trans (huniq b).symm⟩
      exact Sylow.normal_of_subsingleton Q
    have hquot_card : Nat.card (S ⧸ (Q : Subgroup S)) = 3 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Q : Subgroup S)
      rw [h24, hQ_card] at h1; omega
    have : IsCyclic (S ⧸ (Q : Subgroup S)) := isCyclic_of_prime_card hquot_card
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := S ⧸ (Q : Subgroup S))
    have hg_ord : orderOf g = 3 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, hquot_card]
    let eQ : (S ⧸ (Q : Subgroup S)) ≃* Multiplicative (ZMod 3) :=
      (MulEquiv.ofBijective
        ({ toFun := fun a : Multiplicative (ZMod 3) => g ^ (Multiplicative.toAdd a).val
           map_one' := by simp
           map_mul' := fun a b => by
             change g ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val = _
             rw [ZMod.val_add, ← pow_add]
             have hmod := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) 3
             have hg3 : g ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hg_ord)
             conv_rhs => rw [← hmod, pow_add, pow_mul, hg3, one_pow, one_mul] } :
          Multiplicative (ZMod 3) →* (S ⧸ (Q : Subgroup S)))
        (bijective_of_injective_of_card_eq
          (fun a b hab => by
            have hmod := pow_eq_pow_iff_modEq.mp hab
            rw [hg_ord, Nat.ModEq, Nat.mod_eq_of_lt (Multiplicative.toAdd a).val_lt,
              Nat.mod_eq_of_lt (Multiplicative.toAdd b).val_lt] at hmod
            exact Multiplicative.toAdd.injective (ZMod.val_injective 3 hmod))
          (by rw [Nat.card_eq_fintype_card, hquot_card]; simp [ZMod.card]))).symm
    exact ⟨eQ.toMonoidHom.comp (QuotientGroup.mk' (Q : Subgroup S)),
      eQ.surjective.comp (QuotientGroup.mk'_surjective _)⟩
  · exact Or.inl h48

/-- In `𝔽_3^3`, a `2`-group `K` acting faithfully with `|C_V(k)| ≤ 3` for all `k ≠ 1` and
containing `C_2^2` fixes either a unique `𝔽_3`-line or exactly `3` `𝔽_3`-lines in the dual `V^*`.
Consequently, if `K ◁ H` acts on `V`, some nontrivial `μ ∈ V^*` has `H`-orbit size `≤ 6`. -/
private lemma prop34_case_elem_d3_orbit_le_6
    {V H : Type*} [Group V] [Finite V] [Group H] [Finite H]
    (hVab : IsMulCommutative V) (hVexp : ∀ v : V, v ^ 3 = 1) (hVcard : Nat.card V = 3 ^ 3)
    (act : H →* MulAut V) (hact_inj : Function.Injective act)
    (hfix_le3 : ∀ h : H, h ≠ 1 → Nat.Coprime (orderOf h) 3 → Nat.card {v : V // act h v = v} ≤ 3)
    (K : Subgroup H) (hK_norm : K.Normal) (hK2 : IsPGroup 2 K)
    (E : Subgroup K) (eE : E ≃* Multiplicative (Fin 2 → ZMod 2)) :
    (∀ v : V, (∀ k : K, act k.1 v = v) → v = 1) ∧
    ∃ μ : LinearChar V, μ ≠ 1 ∧
      Nat.card {μ' : LinearChar V // ∃ h : H, (fun v : V => μ (act h v)) = μ'} ≤ 6 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Identify V ≃* Multiplicative (Fin 3 → ZMod 3) and work in W := (Fin 3 → ZMod 3) and its dual!
  obtain ⟨eV⟩ := elemAb_iso_fin_34 3 3 hVab hVexp hVcard
  -- Every MulAut V induces an 𝔽_3-linear equivalence of W = Fin 3 → ZMod 3!
  let toLin (h : H) : (Fin 3 → ZMod 3) ≃ₗ[ZMod 3] (Fin 3 → ZMod 3) :=
    let f : (Fin 3 → ZMod 3) →+ (Fin 3 → ZMod 3) :=
      { toFun := fun x => Multiplicative.toAdd (eV (act h (eV.symm (Multiplicative.ofAdd x))))
        map_zero' := by simp
        map_add' := fun x y => by simp [ofAdd_add] }
    let g : (Fin 3 → ZMod 3) →+ (Fin 3 → ZMod 3) :=
      { toFun := fun x => Multiplicative.toAdd (eV (act h⁻¹ (eV.symm (Multiplicative.ofAdd x))))
        map_zero' := by simp
        map_add' := fun x y => by simp [ofAdd_add] }
    { toAddHom := f
      invFun := g
      left_inv := fun x => by
        change Multiplicative.toAdd (eV (act h⁻¹ (eV.symm (eV (act h (eV.symm (Multiplicative.ofAdd x))))))) = x
        rw [eV.symm_apply_apply, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; simp
      right_inv := fun x => by
        change Multiplicative.toAdd (eV (act h (eV.symm (eV (act h⁻¹ (eV.symm (Multiplicative.ofAdd x))))))) = x
        rw [eV.symm_apply_apply, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; simp
      map_smul' := fun c x => by
        change f (c • x) = c • f x
        rcases zmod3_cases_34 c with rfl | rfl | rfl
        · simp
        · simp
        · simp }
  have htoLin_mul : ∀ h₁ h₂ : H, ∀ x, toLin (h₁ * h₂) x = toLin h₁ (toLin h₂ x) := fun h₁ h₂ x => by
    change Multiplicative.toAdd (eV (act (h₁ * h₂) (eV.symm (Multiplicative.ofAdd x)))) =
      Multiplicative.toAdd (eV (act h₁ (eV.symm (Multiplicative.ofAdd (Multiplicative.toAdd (eV (act h₂ (eV.symm (Multiplicative.ofAdd x)))))))))
    rw [ofAdd_toAdd, eV.symm_apply_apply, map_mul, MulAut.mul_apply]
  have htoLin_one : ∀ x, toLin 1 x = x := fun x => by
    change Multiplicative.toAdd (eV (act 1 _)) = x; simp
  have htoLin_inj : ∀ h₁ h₂ : H, (∀ x, toLin h₁ x = toLin h₂ x) → h₁ = h₂ := fun h₁ h₂ heq => by
    apply hact_inj; ext v
    have h1 := heq (Multiplicative.toAdd (eV v))
    have h2 : eV (act h₁ v) = eV (act h₂ v) := by
      have := congr_arg Multiplicative.ofAdd h1
      simpa [toLin] using this
    exact eV.injective h2
  have hfixW : ∀ h : H, h ≠ 1 → Nat.Coprime (orderOf h) 3 →
      Nat.card {x : Fin 3 → ZMod 3 // toLin h x = x} ≤ 3 := fun h hne hcop => by
    let eFix : {x : Fin 3 → ZMod 3 // toLin h x = x} ≃ {v : V // act h v = v} :=
      { toFun := fun ⟨x, hx⟩ => ⟨eV.symm (Multiplicative.ofAdd x), by
          have := congr_arg (fun y => eV.symm (Multiplicative.ofAdd y)) hx
          simpa [toLin] using this⟩
        invFun := fun ⟨v, hv⟩ => ⟨Multiplicative.toAdd (eV v), by
          change Multiplicative.toAdd (eV (act h (eV.symm (eV v)))) = _; simp [hv]⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (by simp)
        right_inv := fun ⟨v, _⟩ => Subtype.ext (by simp) }
    rw [Nat.card_congr eFix]; exact hfix_le3 h hne hcop
  -- Step 1: Prove C_V(E) = ⊥ (hence C_V(K) = ⊥).
  let e1 : H := (eE.symm (Multiplicative.ofAdd ![1, 0])).1.1
  let e2 : H := (eE.symm (Multiplicative.ofAdd ![0, 1])).1.1
  let e3 : H := (eE.symm (Multiplicative.ofAdd ![1, 1])).1.1
  have he1_sq : e1 * e1 = 1 := by
    have : eE.symm (Multiplicative.ofAdd ![1, 0]) * eE.symm (Multiplicative.ofAdd ![1, 0]) = 1 := by
      rw [← map_mul]; convert map_one eE.symm; apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_ofAdd, toAdd_one]
      have hf2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      ext i; rcases hf2 i with rfl | rfl <;> simp [one_add_one_zmod2]
    exact congr_arg (fun u : E => u.1.1) this
  have he2_sq : e2 * e2 = 1 := by
    have : eE.symm (Multiplicative.ofAdd ![0, 1]) * eE.symm (Multiplicative.ofAdd ![0, 1]) = 1 := by
      rw [← map_mul]; convert map_one eE.symm; apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_ofAdd, toAdd_one]
      have hf2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      ext i; rcases hf2 i with rfl | rfl <;> simp [one_add_one_zmod2]
    exact congr_arg (fun u : E => u.1.1) this
  have he3_eq : e1 * e2 = e3 := by
    have : eE.symm (Multiplicative.ofAdd ![1, 0]) * eE.symm (Multiplicative.ofAdd ![0, 1]) =
        eE.symm (Multiplicative.ofAdd ![1, 1]) := by
      rw [← map_mul]; congr 1; apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
      have hf2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      ext i; rcases hf2 i with rfl | rfl <;> simp
    exact congr_arg (fun u : E => u.1.1) this
  have he12_comm : e1 * e2 = e2 * e1 := by
    have : eE.symm (Multiplicative.ofAdd ![1, 0]) * eE.symm (Multiplicative.ofAdd ![0, 1]) =
        eE.symm (Multiplicative.ofAdd ![0, 1]) * eE.symm (Multiplicative.ofAdd ![1, 0]) := by
      rw [← map_mul eE.symm, ← map_mul eE.symm]; congr 1
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_mul, add_comm]
    exact congr_arg (fun u : E => u.1.1) this
  have he1_ne1 : e1 ≠ 1 := fun h => by
    have : eE.symm (Multiplicative.ofAdd ![1, 0]) = 1 := Subtype.ext (Subtype.ext h)
    have h1 := congr_arg (fun u => Multiplicative.toAdd (eE u) 0) this
    simp at h1
  have he2_ne1 : e2 ≠ 1 := fun h => by
    have : eE.symm (Multiplicative.ofAdd ![0, 1]) = 1 := Subtype.ext (Subtype.ext h)
    have h1 := congr_arg (fun u => Multiplicative.toAdd (eE u) 1) this
    simp at h1
  have he3_ne1 : e3 ≠ 1 := fun h => by
    have : eE.symm (Multiplicative.ofAdd ![1, 1]) = 1 := Subtype.ext (Subtype.ext h)
    have h1 := congr_arg (fun u => Multiplicative.toAdd (eE u) 0) this
    simp at h1
  have hord2_cop : ∀ h : H, h * h = 1 → Nat.Coprime (orderOf h) 3 := fun h h2 => by
    have hdvd : orderOf h ∣ 2 := orderOf_dvd_of_pow_eq_one (by simpa [sq] using h2)
    exact (by decide : Nat.Coprime 2 3).coprime_dvd_left hdvd
  have he3_sq : e3 * e3 = 1 := by
    rw [← he3_eq]; calc e1 * e2 * (e1 * e2) = e1 * (e2 * e1) * e2 := by group
      _ = (e1 * e1) * (e2 * e2) := by rw [← he12_comm]; group
      _ = 1 := by rw [he1_sq, he2_sq, mul_one]
  have hCVK : ∀ v : V, (∀ k : K, act k.1 v = v) → v = 1 := by
    intro v hv
    let x : Fin 3 → ZMod 3 := Multiplicative.toAdd (eV v)
    have hx1 : toLin e1 x = x := by
      have h1 : act e1 v = v := hv (eE.symm (Multiplicative.ofAdd ![1, 0])).1
      change Multiplicative.toAdd (eV (act e1 (eV.symm (eV v)))) = x; simp [h1, x]
    have hx2 : toLin e2 x = x := by
      have h1 : act e2 v = v := hv (eE.symm (Multiplicative.ofAdd ![0, 1])).1
      change Multiplicative.toAdd (eV (act e2 (eV.symm (eV v)))) = x; simp [h1, x]
    by_contra hv_ne1
    have hx_ne0 : x ≠ 0 := fun h0 => hv_ne1 (eV.injective (by
      have := congr_arg Multiplicative.ofAdd h0; simpa [x] using this))
    -- Then span(x) has order 3, and lies in Fix(e1), Fix(e2), Fix(e3), each of card ≤ 3!
    -- So Fix(e1) = Fix(e2) = Fix(e3) = span(x)!
    have hspan_x : ∀ (h : H), h ≠ 1 → h * h = 1 → toLin h x = x →
        ∀ y : Fin 3 → ZMod 3, toLin h y = y → ∃ c : ZMod 3, y = c • x := fun h hne h2 hhx => by
      let g : ZMod 3 → {y : Fin 3 → ZMod 3 // toLin h y = y} := fun c => ⟨c • x, by rw [map_smul, hhx]⟩
      have hg_inj : Function.Injective g := fun c₁ c₂ heq => by
        have h1 : (c₁ - c₂) • x = 0 := by
          rw [sub_smul, sub_eq_zero]; exact congr_arg Subtype.val heq
        exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hx_ne0)
      have hcard_fix : Nat.card {y : Fin 3 → ZMod 3 // toLin h y = y} = 3 :=
        le_antisymm (hfixW h hne (hord2_cop h h2)) ((by rw [Nat.card_eq_fintype_card]; decide : 3 ≤ Nat.card (ZMod 3)).trans
          (Nat.card_le_card_of_injective g hg_inj))
      have hbij := bijective_of_injective_of_card_eq hg_inj (by rw [Nat.card_eq_fintype_card, hcard_fix]; decide)
      intro y hy; obtain ⟨c, hc⟩ := hbij.2 ⟨y, hy⟩; exact ⟨c, (congr_arg Subtype.val hc).symm⟩
    have hx3 : toLin e3 x = x := by rw [← he3_eq, htoLin_mul, hx2, hx1]
    -- Every y ∈ W decomposes as y = y_{++} + y_{+-} + y_{-+} + y_{--} in ZMod 3 (since 4 = 1)!
    -- Wait: y_{+-} ∈ Fix(e1) = span(x) AND e2•y_{+-} = -y_{+-}, while e2•x = x => y_{+-} = 0!
    -- Similarly y_{-+} = 0 and y_{--} = 0, so EVERY y ∈ W lies in span(x), giving 27 ≤ 3, contradiction!
    have hall_span : ∀ y : Fin 3 → ZMod 3, ∃ c : ZMod 3, y = c • x := fun y => by
      let ypp := y + toLin e1 y + toLin e2 y + toLin e3 y
      let ypm := y + toLin e1 y - toLin e2 y - toLin e3 y
      let ymp := y - toLin e1 y + toLin e2 y - toLin e3 y
      let ymm := y - toLin e1 y - toLin e2 y + toLin e3 y
      have hT1 : ∀ z, toLin e1 (toLin e1 z) = z := fun z => by rw [← htoLin_mul, he1_sq, htoLin_one]
      have hT2 : ∀ z, toLin e2 (toLin e2 z) = z := fun z => by rw [← htoLin_mul, he2_sq, htoLin_one]
      have hT3 : ∀ z, toLin e3 z = toLin e1 (toLin e2 z) := fun z => by rw [← he3_eq, htoLin_mul]
      have hT12 : ∀ z, toLin e1 (toLin e2 z) = toLin e2 (toLin e1 z) := fun z => by
        rw [← htoLin_mul, he12_comm, htoLin_mul]
      have hsum : y = ypp + ypm + ymp + ymm := by
        ext i; simp only [ypp, ypm, ymp, ymm, Pi.add_apply, Pi.sub_apply]
        linear_combination -three_eq_zero_zmod3 * y i
      have hpp1 : toLin e1 ypp = ypp := by
        simp only [ypp, map_add, hT3, hT1]; abel
      have hpm1 : toLin e1 ypm = ypm := by
        simp only [ypm, map_add, map_sub, hT3, hT1]; abel
      have hpm2 : toLin e2 ypm = -ypm := by
        simp only [ypm, map_add, map_sub, hT3, hT12, hT2]; abel
      have hmp2 : toLin e2 ymp = ymp := by
        simp only [ymp, map_add, map_sub, hT3, hT12, hT2]; abel
      have hmp1 : toLin e1 ymp = -ymp := by
        simp only [ymp, map_add, map_sub, hT3, hT1]; abel
      have hmm3 : toLin e3 ymm = ymm := by
        simp only [ymm, map_add, map_sub, hT3, hT1, hT2, hT12]; abel
      have hmm1 : toLin e1 ymm = -ymm := by
        simp only [ymm, map_add, map_sub, hT3, hT1]; abel
      have hpm0 : ypm = 0 := by
        obtain ⟨c, hc⟩ := hspan_x e1 he1_ne1 he1_sq hx1 ypm hpm1
        have h1 : c • x = -(c • x) := by rw [← hc, ← hpm2, hc, map_smul, hx2]
        have h2 : (2 * c) • x = 0 := by
          ext i; have hi := congr_fun h1 i; simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply] at hi ⊢
          linear_combination hi
        have hc0 : c = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hx_ne0)).resolve_left two_ne_zero_zmod3
        rw [hc, hc0, zero_smul]
      have hmp0 : ymp = 0 := by
        obtain ⟨c, hc⟩ := hspan_x e2 he2_ne1 he2_sq hx2 ymp hmp2
        have h1 : c • x = -(c • x) := by rw [← hc, ← hmp1, hc, map_smul, hx1]
        have h2 : (2 * c) • x = 0 := by
          ext i; have hi := congr_fun h1 i; simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply] at hi ⊢
          linear_combination hi
        have hc0 : c = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hx_ne0)).resolve_left two_ne_zero_zmod3
        rw [hc, hc0, zero_smul]
      have hmm0 : ymm = 0 := by
        obtain ⟨c, hc⟩ := hspan_x e3 he3_ne1 he3_sq hx3 ymm hmm3
        have h1 : c • x = -(c • x) := by rw [← hc, ← hmm1, hc, map_smul, hx1]
        have h2 : (2 * c) • x = 0 := by
          ext i; have hi := congr_fun h1 i; simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply] at hi ⊢
          linear_combination hi
        have hc0 : c = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hx_ne0)).resolve_left two_ne_zero_zmod3
        rw [hc, hc0, zero_smul]
      rw [hpm0, hmp0, hmm0, add_zero, add_zero, add_zero] at hsum
      rw [hsum]; exact hspan_x e1 he1_ne1 he1_sq hx1 ypp hpp1
    have hle3 : Nat.card (Fin 3 → ZMod 3) ≤ 3 := by
      let f : (Fin 3 → ZMod 3) → ZMod 3 := fun y => (hall_span y).choose
      have hf_inj : Function.Injective f := fun y₁ y₂ h => by
        dsimp only [f] at h
        rw [(hall_span y₁).choose_spec, (hall_span y₂).choose_spec, h]
      exact (Nat.card_le_card_of_injective f hf_inj).trans (by rw [Nat.card_eq_fintype_card]; decide)
    have h27 : Nat.card (Fin 3 → ZMod 3) = 27 := by rw [Nat.card_eq_fintype_card]; decide
    omega
  refine ⟨hCVK, ?_⟩
  -- Step 2: Action of H on dual space W^* = Fin 3 → ZMod 3 via dot product (contragedient: h • u = (toLin h)^T u).
  -- Actually even simpler: work directly on `L := {ℓ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3 // ℓ ≠ 0}`!
  -- Every ℓ : W →ₗ ZMod 3 gives a LinearChar V via `v ↦ exp(2πi (ℓ (toAdd (eV v))).val / 3)`,
  -- and the H-action on LinearChar V is literally `(h • ℓ) x = ℓ (toLin h x)`!
  let eD : Dual3 ≃ (Fin 3 → ZMod 3) :=
    { toFun := fun ℓ i => ℓ (Pi.single i 1)
      invFun := fun u =>
        { toFun := fun x => ∑ i : Fin 3, u i * x i
          map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x => by simp [Finset.mul_sum]; congr 1; ext i; ring }
      left_inv := fun ℓ => by
        apply LinearMap.ext; intro x; simp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hx : x = ∑ i : Fin 3, x i • Pi.single i (1 : ZMod 3) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hx, map_sum]
        congr 1; ext i; rw [map_smul, smul_eq_mul, mul_comm]
      right_inv := fun u => by
        ext i; change ∑ j : Fin 3, u j * (Pi.single i (1 : ZMod 3) : Fin 3 → ZMod 3) j = u i
        simp [Pi.single_apply] }
  have : Finite Dual3 := Finite.of_equiv (Fin 3 → ZMod 3) eD.symm
  have hcard_Dual : Nat.card Dual3 = 27 := by
    rw [Nat.card_congr eD, Nat.card_eq_fintype_card]; simp [ZMod.card]
  let lActD (h : H) (ℓ : Dual3) : Dual3 := ℓ.comp (toLin h⁻¹).toLinearMap
  have hlAct_one : ∀ ℓ : Dual3, lActD 1 ℓ = ℓ := fun ℓ => by
    apply LinearMap.ext; intro x; simp [lActD, htoLin_one]
  have hlAct_mul : ∀ h₁ h₂ : H, ∀ ℓ : Dual3, lActD (h₁ * h₂) ℓ = lActD h₁ (lActD h₂ ℓ) := fun h₁ h₂ ℓ => by
    apply LinearMap.ext; intro x; change ℓ (toLin (h₁ * h₂)⁻¹ x) = ℓ (toLin h₂⁻¹ (toLin h₁⁻¹ x))
    rw [mul_inv_rev, htoLin_mul]
  let isKFixed (ℓ : Dual3) : Prop := ℓ ≠ 0 ∧ ∀ k : K, lActD k.1 ℓ = ℓ ∨ lActD k.1 ℓ = -ℓ
  have hKFixed_neg : ∀ ℓ, isKFixed ℓ → isKFixed (-ℓ) := fun ℓ ⟨h0, hfix⟩ => by
    refine ⟨neg_ne_zero.mpr h0, fun k => ?_⟩
    rcases hfix k with h1 | h1
    · left; apply LinearMap.ext; intro x
      have hx := LinearMap.congr_fun h1 x
      change -(ℓ (toLin k.1⁻¹ x)) = -(ℓ x)
      change ℓ (toLin k.1⁻¹ x) = ℓ x at hx; rw [hx]
    · right; apply LinearMap.ext; intro x
      have hx := LinearMap.congr_fun h1 x
      change -(ℓ (toLin k.1⁻¹ x)) = - -(ℓ x)
      change ℓ (toLin k.1⁻¹ x) = -(ℓ x) at hx; rw [hx]
  have hKFixed_H_inv : ∀ (h : H) (ℓ : Dual3), isKFixed ℓ → isKFixed (lActD h ℓ) := fun h ℓ ⟨h0, hfix⟩ => by
    refine ⟨fun heq => h0 (by
      have := congr_arg (lActD h⁻¹) heq
      rw [← hlAct_mul, inv_mul_cancel, hlAct_one] at this
      exact this.trans (by apply LinearMap.ext; intro x; simp [lActD])), fun k => ?_⟩
    let k' : K := ⟨h⁻¹ * k.1 * h, by simpa [mul_assoc] using hK_norm.conj_mem' k.1 k.2 h⟩
    have hrel : lActD k.1 (lActD h ℓ) = lActD h (lActD k'.1 ℓ) := by
      rw [← hlAct_mul, ← hlAct_mul]; congr 1; change k.1 * h = h * (h⁻¹ * k.1 * h); group
    rw [hrel]
    rcases hfix k' with h1 | h1
    · left; rw [h1]
    · right; rw [h1]; apply LinearMap.ext; intro x; change (-ℓ) (toLin h⁻¹ x) = -(ℓ (toLin h⁻¹ x)); rfl
  -- Prove there exists at least one K-fixed line (since 2-group K acts on 13 lines!).
  have hex_KFixed : ∃ ℓ : Dual3, isKFixed ℓ := by
    let NonZero := {ℓ : Dual3 // ℓ ≠ 0}
    let eqv : Setoid NonZero :=
      { r := fun a b => a.1 = b.1 ∨ a.1 = -b.1
        iseqv := ⟨fun a => Or.inl rfl,
          fun h => h.imp Eq.symm (fun h => by rw [h, neg_neg]),
          fun h1 h2 => by
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact Or.inl (h1.trans h2)
            · exact Or.inr (h1.trans h2)
            · exact Or.inr (h1.trans (congr_arg Neg.neg h2))
            · exact Or.inl (h1.trans ((congr_arg Neg.neg h2).trans (neg_neg _)))⟩ }
    let Line := Quotient eqv
    let : MulAction K Line :=
      { smul := fun k => Quotient.lift (fun a => Quotient.mk eqv ⟨lActD k.1 a.1, fun h0 => a.2 (by
          have := congr_arg (lActD k.1⁻¹) h0
          rw [← hlAct_mul, inv_mul_cancel, hlAct_one] at this
          exact this.trans (by apply LinearMap.ext; intro x; simp [lActD]))⟩) (fun a b hab => Quotient.sound (by
            rcases hab with h | h
            · left; exact congr_arg (lActD k.1) h
            · right; apply LinearMap.ext; intro x
              change a.1 (toLin k.1⁻¹ x) = -(b.1 (toLin k.1⁻¹ x))
              rw [h]; rfl))
        one_smul := fun q => by
          induction q using Quotient.inductionOn with
          | h a => exact Quotient.sound (Or.inl (hlAct_one a.1))
        mul_smul := fun k₁ k₂ q => by
          induction q using Quotient.inductionOn with
          | h a => exact Quotient.sound (Or.inl (hlAct_mul k₁.1 k₂.1 a.1)) }
    have hcard_NZ : Nat.card NonZero = 26 := by
      let _ : Fintype Dual3 := Fintype.ofFinite Dual3
      rw [Nat.card_eq_fintype_card]
      have h1 := Fintype.card_subtype_compl (fun ℓ : Dual3 => ℓ = 0)
      rw [Fintype.card_subtype_eq] at h1
      have h2 : Fintype.card Dual3 = 27 := by rw [← Nat.card_eq_fintype_card, hcard_Dual]
      rw [h2] at h1; exact h1
    have hcard_Line : Nat.card Line = 13 := by
      let _ : Fintype NonZero := Fintype.ofFinite NonZero
      let _ : Fintype Line := Fintype.ofFinite Line
      have h2 : 2 * Fintype.card Line = Fintype.card NonZero := by
        have hsum : Fintype.card NonZero = ∑ L : Line, Fintype.card {a : NonZero // Quotient.mk eqv a = L} := by
          rw [← Fintype.card_sigma]
          exact Fintype.card_congr
            { toFun := fun a => ⟨Quotient.mk eqv a, ⟨a, rfl⟩⟩
              invFun := fun p => p.2.1
              left_inv := fun _ => rfl
              right_inv := fun ⟨L, ⟨a, ha⟩⟩ => by subst ha; rfl }
        have hfib : ∀ L : Line, Fintype.card {a : NonZero // Quotient.mk eqv a = L} = 2 := fun L => by
          induction L using Quotient.inductionOn with
          | h a =>
            have hne : a ≠ ⟨-a.1, neg_ne_zero.mpr a.2⟩ := fun h => by
              have h1 : a.1 = -a.1 := congr_arg Subtype.val h
              apply a.2; apply LinearMap.ext; intro x
              have hx := LinearMap.congr_fun h1 x
              have h2 : (2 : ZMod 3) * a.1 x = 0 := by
                simp only [LinearMap.neg_apply] at hx; linear_combination hx
              exact (mul_eq_zero.mp h2).resolve_left two_ne_zero_zmod3
            let e2 : {b : NonZero // Quotient.mk eqv b = Quotient.mk eqv a} ≃ Bool :=
              { toFun := fun b => decide (b.1 = a)
                invFun := fun b => if b then ⟨a, rfl⟩ else ⟨⟨-a.1, neg_ne_zero.mpr a.2⟩, Quotient.sound (Or.inr rfl)⟩
                left_inv := fun ⟨b, hb⟩ => by
                  rcases Quotient.exact hb with h | h
                  · have hba : b = a := Subtype.ext h
                    subst hba; simp
                  · have hba : b = ⟨-a.1, neg_ne_zero.mpr a.2⟩ := Subtype.ext h
                    subst hba; simp [hne.symm]
                right_inv := fun b => by
                  cases b
                  · exact decide_eq_false hne.symm
                  · simp }
            rw [Fintype.card_congr e2]; decide
        rw [hsum]; simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
      rw [Nat.card_eq_fintype_card]; rw [Nat.card_eq_fintype_card] at hcard_NZ; omega
    have hmod := hK2.card_modEq_card_fixedPoints Line
    rw [hcard_Line] at hmod
    have hfix_pos : 0 < Nat.card (MulAction.fixedPoints K Line) := by
      by_contra h0; push Not at h0
      have hz : Nat.card (MulAction.fixedPoints K Line) = 0 := Nat.eq_zero_of_le_zero h0
      rw [hz] at hmod; revert hmod; decide
    obtain ⟨⟨L, hL⟩⟩ := Nat.card_pos_iff.mp hfix_pos
    induction L using Quotient.inductionOn with
    | h a =>
      refine ⟨a.1, a.2, fun k => ?_⟩
      exact Quotient.exact (hL k)
  -- Convert a `Dual3` element to a `LinearChar V` (= V →* ℂˣ) and relate orbit sizes!
  let ζ3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  let ζ3u : ℂˣ := Units.mk0 ζ3 (Complex.exp_ne_zero _)
  have hζ3_pow3 : ζ3 ^ 3 = 1 := by
    dsimp only [ζ3]; rw [← Complex.exp_nat_mul]; push_cast
    rw [show (3 : ℂ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I by ring]
    exact Complex.exp_two_pi_mul_I
  have hζ3u_pow3 : ζ3u ^ 3 = 1 := Units.ext (by simpa [ζ3u] using hζ3_pow3)
  have hζ3_ne1 : ζ3 ≠ 1 := by
    intro h
    have hre := congr_arg Complex.re h
    dsimp only [ζ3] at hre
    rw [show (2 * ↑Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3 : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    linarith
  have hζ3u_ne1 : ζ3u ≠ 1 := fun h => hζ3_ne1 (congr_arg Units.val h)
  let dualToChar (ℓ : Dual3) : LinearChar V :=
    { toFun := fun v => ζ3u ^ (ℓ (Multiplicative.toAdd (eV v))).val
      map_one' := by simp
      map_mul' := fun v₁ v₂ => by
        simp only [map_mul, toAdd_mul, map_add, ZMod.val_add, ← pow_add]
        have hmod := Nat.div_add_mod ((ℓ (Multiplicative.toAdd (eV v₁))).val + (ℓ (Multiplicative.toAdd (eV v₂))).val) 3
        conv_rhs => rw [← hmod, pow_add, pow_mul, hζ3u_pow3, one_pow, one_mul] }
  have hdualToChar_inj : Function.Injective dualToChar := fun ℓ₁ ℓ₂ h => by
    apply LinearMap.ext; intro x
    have hv := DFunLike.congr_fun h (eV.symm (Multiplicative.ofAdd x))
    simp only [dualToChar, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply, toAdd_ofAdd] at hv
    have hord : orderOf ζ3u = 3 := orderOf_eq_prime hζ3u_pow3 hζ3u_ne1
    have hmod := pow_eq_pow_iff_modEq.mp hv
    rw [hord, Nat.ModEq, Nat.mod_eq_of_lt (ℓ₁ x).val_lt, Nat.mod_eq_of_lt (ℓ₂ x).val_lt] at hmod
    exact ZMod.val_injective 3 hmod
  have hdualToChar_eq_one : ∀ ℓ : Dual3, dualToChar ℓ = 1 ↔ ℓ = 0 := fun ℓ => by
    constructor
    · intro h; exact hdualToChar_inj (h.trans (by ext v; simp [dualToChar]))
    · rintro rfl; ext v; simp [dualToChar]
  have hdual_act : ∀ (ℓ : Dual3) (h : H),
      (fun v : V => (dualToChar ℓ) (act h v)) = (dualToChar (lActD h⁻¹ ℓ) : V → ℂˣ) := fun ℓ h => by
    funext v; simp [dualToChar, lActD, toLin]
  have hwin_of_card_le6 : Nat.card {ℓ : Dual3 // isKFixed ℓ} ≤ 6 →
      ∃ μ : LinearChar V, μ ≠ 1 ∧
        Nat.card {μ' : LinearChar V // ∃ h : H, (fun v : V => μ (act h v)) = μ'} ≤ 6 := fun hle6 => by
    obtain ⟨ℓ₀, hℓ₀⟩ := hex_KFixed
    refine ⟨dualToChar ℓ₀, fun h1 => hℓ₀.1 ((hdualToChar_eq_one ℓ₀).mp h1), ?_⟩
    let emb : {μ' : LinearChar V // ∃ h : H, (fun v : V => (dualToChar ℓ₀) (act h v)) = μ'} →
        {ℓ : Dual3 // isKFixed ℓ} := fun ⟨μ', hμ'⟩ =>
      ⟨lActD hμ'.choose⁻¹ ℓ₀, hKFixed_H_inv hμ'.choose⁻¹ ℓ₀ hℓ₀⟩
    have hemb_inj : Function.Injective emb := fun ⟨μ₁, h₁⟩ ⟨μ₂, h₂⟩ heq => by
      have hℓ_eq : lActD h₁.choose⁻¹ ℓ₀ = lActD h₂.choose⁻¹ ℓ₀ := congr_arg Subtype.val heq
      apply Subtype.ext
      have e1 : (μ₁ : V → ℂˣ) = (dualToChar (lActD h₁.choose⁻¹ ℓ₀) : V → ℂˣ) :=
        h₁.choose_spec.symm.trans (hdual_act ℓ₀ h₁.choose)
      have e2 : (μ₂ : V → ℂˣ) = (dualToChar (lActD h₂.choose⁻¹ ℓ₀) : V → ℂˣ) :=
        h₂.choose_spec.symm.trans (hdual_act ℓ₀ h₂.choose)
      apply MonoidHom.ext; intro v
      exact (congr_fun e1 v).trans ((congr_arg (fun ℓ : Dual3 => (dualToChar ℓ) v) hℓ_eq).trans (congr_fun e2 v).symm)
    exact (Nat.card_le_card_of_injective emb hemb_inj).trans hle6
  -- Now prove `Nat.card {ℓ : Dual3 // isKFixed ℓ} ≤ 6`!
  apply hwin_of_card_le6
  obtain ⟨ℓ₁, hℓ₁⟩ := hex_KFixed
  by_cases huniq : ∀ ℓ : Dual3, isKFixed ℓ → ℓ = ℓ₁ ∨ ℓ = -ℓ₁
  · -- Only 2 elements in `{ℓ // isKFixed ℓ}`!
    let f : {ℓ : Dual3 // isKFixed ℓ} → Bool := fun x => decide (x.1 = ℓ₁)
    have hf_inj : Function.Injective f := fun ⟨a, ha⟩ ⟨b, hb⟩ h => by
      have hne : -ℓ₁ ≠ ℓ₁ := fun heq => hℓ₁.1 (by
        apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun heq x
        change -(ℓ₁ x) = ℓ₁ x at hx
        exact (mul_eq_zero.mp (show (2 : ZMod 3) * ℓ₁ x = 0 by linear_combination -hx)).resolve_left two_ne_zero_zmod3)
      rcases huniq a ha with ha1 | ha1 <;> rcases huniq b hb with hb1 | hb1
      · exact Subtype.ext (ha1.trans hb1.symm)
      · exfalso; subst ha1; subst hb1; simp [f, hne] at h
      · exfalso; subst ha1; subst hb1; simp [f, hne] at h
      · exact Subtype.ext (ha1.trans hb1.symm)
    exact (Nat.card_le_card_of_injective f hf_inj).trans (by simp)
  · -- At least 2 distinct K-fixed lines: ℓ₁ and ℓ₂ (linearly independent!).
    push Not at huniq
    obtain ⟨ℓ₂, hℓ₂, h2_ne1, h2_nem1⟩ := huniq
    -- ℓ₁ and ℓ₂ are linearly independent in Dual3, so span{ℓ₁, ℓ₂} has dim 2.
    have hneg_smul : ∀ ℓ : Dual3, (-1 : ZMod 3) • ℓ = -ℓ := fun ℓ => by
      apply LinearMap.ext; intro x; simp
    have hli12 : ∀ a b : ZMod 3, a • ℓ₁ + b • ℓ₂ = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      rcases zmod3_cases_34 b with rfl | rfl | rfl
      · rw [zero_smul, add_zero] at hab
        exact ⟨(smul_eq_zero.mp hab).resolve_right hℓ₁.1, rfl⟩
      · exfalso; rw [one_smul] at hab
        rcases zmod3_cases_34 a with rfl | rfl | rfl
        · rw [zero_smul, zero_add] at hab; exact hℓ₂.1 hab
        · rw [one_smul] at hab; exact h2_nem1 (eq_neg_of_add_eq_zero_right hab)
        · rw [hneg_smul] at hab; exact h2_ne1 (neg_add_eq_zero.mp hab).symm
      · exfalso; rw [hneg_smul] at hab
        rcases zmod3_cases_34 a with rfl | rfl | rfl
        · rw [zero_smul, zero_add, neg_eq_zero] at hab; exact hℓ₂.1 hab
        · rw [one_smul] at hab; exact h2_ne1 (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hab)).symm
        · rw [hneg_smul] at hab
          exact h2_nem1 (eq_neg_of_add_eq_zero_right (by rw [← neg_add, neg_eq_zero] at hab; exact hab))
    -- Pick a 3rd covector ℓ₀ ∉ span{ℓ₁, ℓ₂} (since |Dual3| = 27 > 9 = |span{ℓ₁, ℓ₂}|).
    have hex_ℓ0 : ∃ ℓ₀ : Dual3, ∀ a b : ZMod 3, ℓ₀ ≠ a • ℓ₁ + b • ℓ₂ := by
      by_contra hall; push Not at hall
      let g : Dual3 → ZMod 3 × ZMod 3 := fun ℓ => ((hall ℓ).choose, (hall ℓ).choose_spec.choose)
      have hg_inj : Function.Injective g := fun u v h => by
        have h1 : (hall u).choose = (hall v).choose := congr_arg Prod.fst h
        have h2 : (hall u).choose_spec.choose = (hall v).choose_spec.choose := congr_arg Prod.snd h
        exact (hall u).choose_spec.choose_spec.trans
          ((congr_arg₂ (fun a b => a • ℓ₁ + b • ℓ₂) h1 h2).trans (hall v).choose_spec.choose_spec.symm)
      have := (Nat.card_le_card_of_injective g hg_inj).trans (by rw [Nat.card_prod, Nat.card_eq_fintype_card]; decide : Nat.card (ZMod 3 × ZMod 3) ≤ 9)
      omega
    obtain ⟨ℓ₀, hℓ₀⟩ := hex_ℓ0
    -- Basis {ℓ₁, ℓ₂, ℓ₀} of Dual3! Define the 𝔽_3-linear projection π : Dual3 → Dual3 onto span{ℓ₁, ℓ₂} along ℓ₀,
    -- then average over K (since |K| = 2^m is invertible mod 3!) to get a K-equivariant projection π_avg,
    -- whose value (ℓ₀ - π_avg ℓ₀) is a 3rd K-fixed line ℓ₃ linearly independent of {ℓ₁, ℓ₂}!
    have hspan3 : ∀ ℓ : Dual3, ∃ a b c : ZMod 3, ℓ = a • ℓ₁ + b • ℓ₂ + c • ℓ₀ := by
      let f : ZMod 3 × ZMod 3 × ZMod 3 → Dual3 := fun p => p.1 • ℓ₁ + p.2.1 • ℓ₂ + p.2.2 • ℓ₀
      have hf_inj : Function.Injective f := fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h => by
        have hsub : (a₁ - a₂) • ℓ₁ + (b₁ - b₂) • ℓ₂ + (c₁ - c₂) • ℓ₀ = 0 := by
          apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun h x
          simp only [f, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hx ⊢
          linear_combination hx
        have hc : c₁ - c₂ = 0 := by
          by_contra hcne
          have hinv : (c₁ - c₂)⁻¹ * (c₁ - c₂) = 1 := inv_mul_cancel₀ hcne
          apply hℓ₀ (-(c₁ - c₂)⁻¹ * (a₁ - a₂)) (-(c₁ - c₂)⁻¹ * (b₁ - b₂))
          have h1 := congr_arg ((c₁ - c₂)⁻¹ • ·) hsub
          simp only [smul_add, smul_smul, hinv, one_smul, smul_zero] at h1
          apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun h1 x
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hx ⊢
          linear_combination hx
        rw [hc, zero_smul, add_zero] at hsub
        obtain ⟨ha, hb⟩ := hli12 _ _ hsub
        exact Prod.ext (sub_eq_zero.mp ha) (Prod.ext (sub_eq_zero.mp hb) (sub_eq_zero.mp hc))
      have hbij := bijective_of_injective_of_card_eq hf_inj (by
        rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, hcard_Dual]; decide)
      intro ℓ; obtain ⟨⟨a, b, c⟩, habc⟩ := hbij.2 ℓ; exact ⟨a, b, c, habc.symm⟩
    -- Every k ∈ K preserves span{ℓ₁, ℓ₂}, so lActD k ℓ₀ = a(k)•ℓ₁ + b(k)•ℓ₂ + χ₃(k)•ℓ₀ with χ₃(k) ∈ {±1}!
    have hK_on_ℓ0 : ∀ k : K, ∃ a b c : ZMod 3, (c = 1 ∨ c = -1) ∧
        lActD k.1 ℓ₀ = a • ℓ₁ + b • ℓ₂ + c • ℓ₀ := fun k => by
      obtain ⟨a, b, c, hc⟩ := hspan3 (lActD k.1 ℓ₀)
      have hc_ne0 : c ≠ 0 := fun h0 => by
        rw [h0, zero_smul, add_zero] at hc
        have h1 := congr_arg (lActD k.1⁻¹) hc
        rw [← hlAct_mul, inv_mul_cancel, hlAct_one] at h1
        have hlAct_lin : ∀ (r : ZMod 3) (u v : Dual3), lActD k.1⁻¹ (r • u + v) = r • lActD k.1⁻¹ u + lActD k.1⁻¹ v :=
          fun r u v => by apply LinearMap.ext; intro x; simp [lActD]
        have hlAct_smul : ∀ (r : ZMod 3) (u : Dual3), lActD k.1⁻¹ (r • u) = r • lActD k.1⁻¹ u :=
          fun r u => by apply LinearMap.ext; intro x; simp [lActD]
        rw [hlAct_lin, hlAct_smul] at h1
        have h1k := hℓ₁.2 k⁻¹; have h2k := hℓ₂.2 k⁻¹; simp only [Subgroup.coe_inv] at h1k h2k
        rcases h1k with h1a | h1a <;> rcases h2k with h2a | h2a
        · exact hℓ₀ a b (by simpa [h1a, h2a] using h1)
        · exact hℓ₀ a (-b) (by rw [h1, h1a, h2a, smul_neg, ← neg_smul])
        · exact hℓ₀ (-a) b (by rw [h1, h1a, h2a, smul_neg, ← neg_smul])
        · exact hℓ₀ (-a) (-b) (by rw [h1, h1a, h2a, smul_neg, smul_neg, ← neg_smul, ← neg_smul])
      exact ⟨a, b, c, (zmod3_cases_34 c).resolve_left hc_ne0, hc⟩
    -- Define the character χ₃ : K → (ZMod 3)ˣ by the ℓ₀-coefficient, and average χ₃(k)⁻¹ • lActD k ℓ₀ over k ∈ K!
    let χ3 (k : K) : ZMod 3 := (hK_on_ℓ0 k).choose_spec.choose_spec.choose
    have hχ3_cases : ∀ k : K, χ3 k = 1 ∨ χ3 k = -1 := fun k => (hK_on_ℓ0 k).choose_spec.choose_spec.choose_spec.1
    have hχ3_sq : ∀ k : K, χ3 k * χ3 k = 1 := fun k => by rcases hχ3_cases k with h | h <;> rw [h] <;> ring
    have hχ3_mul : ∀ k₁ k₂ : K, χ3 (k₁ * k₂) = χ3 k₁ * χ3 k₂ := fun k₁ k₂ => by
      have hspec1 := (hK_on_ℓ0 k₁).choose_spec.choose_spec.choose_spec.2
      have hspec2 := (hK_on_ℓ0 k₂).choose_spec.choose_spec.choose_spec.2
      have hspec12 := (hK_on_ℓ0 (k₁ * k₂)).choose_spec.choose_spec.choose_spec.2
      have hlin : ∀ (h : H) (r s t : ZMod 3) (u v w : Dual3),
          lActD h (r • u + s • v + t • w) = r • lActD h u + s • lActD h v + t • lActD h w :=
        fun h r s t u v w => by apply LinearMap.ext; intro x; simp [lActD]
      have hEq : lActD (k₁ * k₂).1 ℓ₀ = lActD k₁.1 (lActD k₂.1 ℓ₀) := hlAct_mul k₁.1 k₂.1 ℓ₀
      rw [hspec12, hspec2, hlin, hspec1] at hEq
      -- Compare coefficients of ℓ₀: (χ3 (k₁ * k₂) - χ3 k₁ * χ3 k₂) • ℓ₀ ∈ span{ℓ₁, ℓ₂}!
      rcases hℓ₁.2 k₁ with h1a | h1a <;> rcases hℓ₂.2 k₁ with h2a | h2a
      · rw [h1a, h2a] at hEq
        by_contra hne
        have hdiff : χ3 (k₁ * k₂) - χ3 k₂ * χ3 k₁ ≠ 0 := fun h => hne (by linear_combination h)
        have hcomb : (χ3 (k₁ * k₂) - χ3 k₂ * χ3 k₁) • ℓ₀ =
            ((hK_on_ℓ0 k₂).choose + χ3 k₂ * (hK_on_ℓ0 k₁).choose - (hK_on_ℓ0 (k₁ * k₂)).choose) • ℓ₁ +
            ((hK_on_ℓ0 k₂).choose_spec.choose + χ3 k₂ * (hK_on_ℓ0 k₁).choose_spec.choose - (hK_on_ℓ0 (k₁ * k₂)).choose_spec.choose) • ℓ₂ := by
          apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun hEq x
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hx ⊢
          linear_combination hx
        have hinv := inv_mul_cancel₀ hdiff
        have := congr_arg ((χ3 (k₁ * k₂) - χ3 k₂ * χ3 k₁)⁻¹ • ·) hcomb
        simp only [smul_smul, hinv, one_smul, smul_add] at this
        exact hℓ₀ _ _ this
      · rw [h1a, h2a] at hEq
        by_contra hne
        have hdiff : χ3 (k₁ * k₂) - χ3 k₂ * χ3 k₁ ≠ 0 := fun h => hne (by linear_combination h)
        have hcomb : (χ3 (k₁ * k₂) - χ3 k₂ * χ3 k₁) • ℓ₀ =
            ((hK_on_ℓ0 k₂).choose + χ3 k₂ * (hK_on_ℓ0 k₁).choose - (hK_on_ℓ0 (k₁ * k₂)).choose) • ℓ₁ +
            (-(hK_on_ℓ0 k₂).choose_spec.choose + χ3 k₂ * (hK_on_ℓ0 k₁).choose_spec.choose - (hK_on_ℓ0 (k₁ * k₂)).choose_spec.choose) • ℓ₂ := by
          apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun hEq x
          simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul] at hx ⊢
          linear_combination hx
        have hinv := inv_mul_cancel₀ hdiff
        have := congr_arg ((χ3 (k₁ * k₂) - χ3 k₂ * χ3 k₁)⁻¹ • ·) hcomb
        simp only [smul_smul, hinv, one_smul, smul_add] at this
        exact hℓ₀ _ _ this
      · rw [h1a, h2a] at hEq
        by_contra hne
        have hdiff : χ3 (k₁ * k₂) - χ3 k₂ * χ3 k₁ ≠ 0 := fun h => hne (by linear_combination h)
        have hcomb : (χ3 (k₁ * k₂) - χ3 k₂ * χ3 k₁) • ℓ₀ =
            (-(hK_on_ℓ0 k₂).choose + χ3 k₂ * (hK_on_ℓ0 k₁).choose - (hK_on_ℓ0 (k₁ * k₂)).choose) • ℓ₁ +
            ((hK_on_ℓ0 k₂).choose_spec.choose + χ3 k₂ * (hK_on_ℓ0 k₁).choose_spec.choose - (hK_on_ℓ0 (k₁ * k₂)).choose_spec.choose) • ℓ₂ := by
          apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun hEq x
          simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul] at hx ⊢
          linear_combination hx
        have hinv := inv_mul_cancel₀ hdiff
        have := congr_arg ((χ3 (k₁ * k₂) - χ3 k₂ * χ3 k₁)⁻¹ • ·) hcomb
        simp only [smul_smul, hinv, one_smul, smul_add] at this
        exact hℓ₀ _ _ this
      · rw [h1a, h2a] at hEq
        by_contra hne
        have hdiff : χ3 (k₁ * k₂) - χ3 k₂ * χ3 k₁ ≠ 0 := fun h => hne (by linear_combination h)
        have hcomb : (χ3 (k₁ * k₂) - χ3 k₂ * χ3 k₁) • ℓ₀ =
            (-(hK_on_ℓ0 k₂).choose + χ3 k₂ * (hK_on_ℓ0 k₁).choose - (hK_on_ℓ0 (k₁ * k₂)).choose) • ℓ₁ +
            (-(hK_on_ℓ0 k₂).choose_spec.choose + χ3 k₂ * (hK_on_ℓ0 k₁).choose_spec.choose - (hK_on_ℓ0 (k₁ * k₂)).choose_spec.choose) • ℓ₂ := by
          apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun hEq x
          simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul] at hx ⊢
          linear_combination hx
        have hinv := inv_mul_cancel₀ hdiff
        have := congr_arg ((χ3 (k₁ * k₂) - χ3 k₂ * χ3 k₁)⁻¹ • ·) hcomb
        simp only [smul_smul, hinv, one_smul, smul_add] at this
        exact hℓ₀ _ _ this
    let _ : Fintype K := Fintype.ofFinite K
    let ℓ₃ : Dual3 := ∑ k : K, χ3 k • lActD k.1 ℓ₀
    -- Check lActD g ℓ₃ = χ3 g • ℓ₃!
    have hℓ₃_act : ∀ g : K, lActD g.1 ℓ₃ = χ3 g • ℓ₃ := fun g => by
      apply LinearMap.ext; intro x
      simp only [ℓ₃, lActD, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      have hrew : ∀ k : K, χ3 k * ℓ₀ (toLin k.1⁻¹ (toLin g.1⁻¹ x)) =
          χ3 g * (χ3 (g * k) * ℓ₀ (toLin (g * k).1⁻¹ x)) := fun k => by
        rw [hχ3_mul g k, Subgroup.coe_mul, mul_inv_rev, htoLin_mul]
        calc χ3 k * ℓ₀ (toLin k.1⁻¹ (toLin g.1⁻¹ x))
            = (χ3 g * χ3 g) * (χ3 k * ℓ₀ (toLin k.1⁻¹ (toLin g.1⁻¹ x))) := by rw [hχ3_sq g, one_mul]
          _ = χ3 g * (χ3 g * χ3 k * ℓ₀ (toLin k.1⁻¹ (toLin g.1⁻¹ x))) := by ring
      have hsum_eq :
          ∑ k : K, χ3 k * ℓ₀ ((toLin k.1⁻¹).toLinearMap ((toLin g.1⁻¹).toLinearMap x)) =
          ∑ k : K, χ3 g * (χ3 (g * k) * ℓ₀ ((toLin (g * k).1⁻¹).toLinearMap x)) :=
        Finset.sum_congr rfl fun k _ => hrew k
      rw [hsum_eq]
      exact Fintype.sum_equiv (Equiv.mulLeft g)
        (fun k : K => χ3 g * (χ3 (g * k) * ℓ₀ ((toLin (g * k).1⁻¹).toLinearMap x)))
        (fun k : K => χ3 g * (χ3 k * ℓ₀ ((toLin k.1⁻¹).toLinearMap x)))
        (fun _ => rfl)
    -- Check the ℓ₀-coefficient of ℓ₃ is (|K| : ZMod 3) ≠ 0, so ℓ₃ ∉ span{ℓ₁, ℓ₂}!
    have hℓ₃_not_span : ∀ a b : ZMod 3, ℓ₃ ≠ a • ℓ₁ + b • ℓ₂ := by
      intro a b hab
      obtain ⟨m, hm⟩ := hK2.exists_card_eq
      have hK_ne0 : ((Fintype.card K : ℕ) : ZMod 3) ≠ 0 := by
        rw [← Nat.card_eq_fintype_card, hm, Nat.cast_pow]
        exact pow_ne_zero m two_ne_zero_zmod3
      have hdecomp : ∃ A B : ZMod 3, ℓ₃ = A • ℓ₁ + B • ℓ₂ + ((Fintype.card K : ℕ) : ZMod 3) • ℓ₀ := by
        refine ⟨∑ k : K, χ3 k * (hK_on_ℓ0 k).choose, ∑ k : K, χ3 k * (hK_on_ℓ0 k).choose_spec.choose, ?_⟩
        apply LinearMap.ext; intro x
        simp only [ℓ₃, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
          smul_eq_mul, Finset.sum_mul]
        have hterm : ∀ k : K, χ3 k * (lActD k.1 ℓ₀) x =
            χ3 k * (hK_on_ℓ0 k).choose * ℓ₁ x + χ3 k * (hK_on_ℓ0 k).choose_spec.choose * ℓ₂ x + ℓ₀ x := fun k => by
          have hk := LinearMap.congr_fun (hK_on_ℓ0 k).choose_spec.choose_spec.choose_spec.2 x
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hk
          rw [hk]
          calc χ3 k * ((hK_on_ℓ0 k).choose * ℓ₁ x + (hK_on_ℓ0 k).choose_spec.choose * ℓ₂ x + χ3 k * ℓ₀ x)
              = χ3 k * (hK_on_ℓ0 k).choose * ℓ₁ x + χ3 k * (hK_on_ℓ0 k).choose_spec.choose * ℓ₂ x + (χ3 k * χ3 k) * ℓ₀ x := by ring
            _ = χ3 k * (hK_on_ℓ0 k).choose * ℓ₁ x + χ3 k * (hK_on_ℓ0 k).choose_spec.choose * ℓ₂ x + ℓ₀ x := by rw [hχ3_sq k, one_mul]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      obtain ⟨A, B, hAB⟩ := hdecomp
      rw [hab] at hAB
      have hcomb : ((Fintype.card K : ℕ) : ZMod 3) • ℓ₀ = (a - A) • ℓ₁ + (b - B) • ℓ₂ := by
        apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun hAB x
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hx ⊢
        linear_combination -hx
      have hinv := inv_mul_cancel₀ hK_ne0
      have := congr_arg (((Fintype.card K : ℕ) : ZMod 3)⁻¹ • ·) hcomb
      simp only [smul_smul, hinv, one_smul, smul_add] at this
      exact hℓ₀ _ _ this
    -- Now {ℓ₁, ℓ₂, ℓ₃} is a basis of Dual3 on which EVERY k ∈ K acts diagonally by (ε₁(k), ε₂(k), ε₃(k)) ∈ {±1}^3!
    have hli3 : ∀ a b c : ZMod 3, a • ℓ₁ + b • ℓ₂ + c • ℓ₃ = 0 → a = 0 ∧ b = 0 ∧ c = 0 := fun a b c habc => by
      have hc0 : c = 0 := by
        by_contra hcne
        have hinv := inv_mul_cancel₀ hcne
        have h1 := congr_arg (c⁻¹ • ·) habc
        simp only [smul_add, smul_smul, hinv, one_smul, smul_zero] at h1
        apply hℓ₃_not_span (-(c⁻¹ * a)) (-(c⁻¹ * b))
        apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun h1 x
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hx ⊢
        linear_combination hx
      rw [hc0, zero_smul, add_zero] at habc
      obtain ⟨ha, hb⟩ := hli12 a b habc
      exact ⟨ha, hb, hc0⟩
    have hspan_123 : ∀ ℓ : Dual3, ∃ a b c : ZMod 3, ℓ = a • ℓ₁ + b • ℓ₂ + c • ℓ₃ := by
      let f : ZMod 3 × ZMod 3 × ZMod 3 → Dual3 := fun p => p.1 • ℓ₁ + p.2.1 • ℓ₂ + p.2.2 • ℓ₃
      have hf_inj : Function.Injective f := fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h => by
        have hsub : (a₁ - a₂) • ℓ₁ + (b₁ - b₂) • ℓ₂ + (c₁ - c₂) • ℓ₃ = 0 := by
          apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun h x
          simp only [f, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hx ⊢
          linear_combination hx
        obtain ⟨ha, hb, hc⟩ := hli3 _ _ _ hsub
        exact Prod.ext (sub_eq_zero.mp ha) (Prod.ext (sub_eq_zero.mp hb) (sub_eq_zero.mp hc))
      have hbij := bijective_of_injective_of_card_eq hf_inj (by
        rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, hcard_Dual]; decide)
      intro ℓ; obtain ⟨⟨a, b, c⟩, habc⟩ := hbij.2 ℓ; exact ⟨a, b, c, habc.symm⟩
    -- Define the 3 sign characters σ₁, σ₂, σ₃ : K → {±1} ⊂ ZMod 3!
    let σ (i : Fin 3) (k : K) : ZMod 3 :=
      match i with
      | 0 => if lActD k.1 ℓ₁ = ℓ₁ then 1 else -1
      | 1 => if lActD k.1 ℓ₂ = ℓ₂ then 1 else -1
      | 2 => χ3 k
    have hσ_act0 : ∀ k : K, lActD k.1 ℓ₁ = σ 0 k • ℓ₁ := fun k => by
      dsimp only [σ]; split_ifs with h
      · rw [one_smul, h]
      · rw [hneg_smul]; exact (hℓ₁.2 k).resolve_left h
    have hσ_act1 : ∀ k : K, lActD k.1 ℓ₂ = σ 1 k • ℓ₂ := fun k => by
      dsimp only [σ]; split_ifs with h
      · rw [one_smul, h]
      · rw [hneg_smul]; exact (hℓ₂.2 k).resolve_left h
    have hσ_act2 : ∀ k : K, lActD k.1 ℓ₃ = σ 2 k • ℓ₃ := hℓ₃_act
    -- Since {ℓ₁, ℓ₂, ℓ₃} spans Dual3, any k ∈ K is uniquely determined by (σ 0 k, σ 1 k, σ 2 k) ∈ {±1}^3!
    -- Wait: if σ 0 k = σ 1 k = 1 and σ 2 k = -1, then k fixes a 2-dim subspace of Dual3, hence fixes a 2-dim subspace
    -- of W (order 9 > 3!), contradicting hfixW! So NO k ≠ 1 can have two 1's among (σ 0 k, σ 1 k, σ 2 k)!
    have hno_two_ones : ∀ k : K, k ≠ 1 →
        ¬ ((σ 0 k = 1 ∧ σ 1 k = 1) ∨ (σ 0 k = 1 ∧ σ 2 k = 1) ∨ (σ 1 k = 1 ∧ σ 2 k = 1)) := by
      intro k hk_ne1 htwo
      -- Build the dual basis {v₁, v₂, v₃} in W = Fin 3 → ZMod 3 via the evaluation isomorphism!
      let evalMap : (Fin 3 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3) :=
        { toFun := fun x => ![ℓ₁ x, ℓ₂ x, ℓ₃ x]
          map_add' := fun x y => by ext i; fin_cases i <;> simp
          map_smul' := fun c x => by ext i; fin_cases i <;> simp }
      have heval_inj : Function.Injective evalMap := by
        intro x y hxy
        have h0 : ∀ ℓ : Dual3, ℓ (x - y) = 0 := fun ℓ => by
          obtain ⟨a, b, c, rfl⟩ := hspan_123 ℓ
          have h1 : ℓ₁ x = ℓ₁ y := congr_fun hxy 0
          have h2 : ℓ₂ x = ℓ₂ y := congr_fun hxy 1
          have h3 : ℓ₃ x = ℓ₃ y := congr_fun hxy 2
          simp [map_sub, h1, h2, h3]
        ext i
        let pi_i : Dual3 := LinearMap.proj i
        have := h0 pi_i
        simpa [pi_i, sub_eq_zero] using this
      have heval_bij := bijective_of_injective_of_card_eq heval_inj rfl
      -- For any x ∈ W, evalMap (toLin k⁻¹ x) = ![σ 0 k * ℓ₁ x, σ 1 k * ℓ₂ x, σ 2 k * ℓ₃ x]!
      have heval_act : ∀ x : Fin 3 → ZMod 3,
          evalMap (toLin k.1⁻¹ x) = ![σ 0 k * ℓ₁ x, σ 1 k * ℓ₂ x, σ 2 k * ℓ₃ x] := fun x => by
        ext i; fin_cases i
        · exact LinearMap.congr_fun (hσ_act0 k) x
        · exact LinearMap.congr_fun (hσ_act1 k) x
        · exact LinearMap.congr_fun (hσ_act2 k) x
      have hord_cop : Nat.Coprime (orderOf k.1⁻¹) 3 := by
        obtain ⟨m, hm⟩ := hK2.exists_orderOf_eq_pow k⁻¹
        have h1 : orderOf (k.1⁻¹ : H) = orderOf (k⁻¹ : K) := by
          change orderOf (K.subtype k⁻¹) = orderOf k⁻¹
          exact orderOf_injective K.subtype Subtype.val_injective k⁻¹
        rw [h1, hm]; exact (by decide : Nat.Coprime 2 3).pow_left m
      have hkne : k.1⁻¹ ≠ 1 := fun h => hk_ne1 (Subtype.ext (inv_eq_one.mp h))
      have hfix_le := hfixW k.1⁻¹ hkne hord_cop
      -- In each of the 3 cases, there are 9 elements x ∈ W fixed by toLin k⁻¹!
      have hcard_ge9 : ∀ (i₀ : Fin 3), (∀ j : Fin 3, j ≠ i₀ → σ j k = 1) → False := fun i₀ hones => by
        let targetFn : Fin 3 → ZMod 3 × ZMod 3 → (Fin 3 → ZMod 3) := fun i p =>
          match i with
          | 0 => ![0, p.1, p.2]
          | 1 => ![p.1, 0, p.2]
          | 2 => ![p.1, p.2, 0]
        let sub9 : ZMod 3 × ZMod 3 → {x : Fin 3 → ZMod 3 // toLin k.1⁻¹ x = x} := fun p =>
          ⟨(heval_bij.2 (targetFn i₀ p)).choose, heval_inj (by
            have hspec : evalMap (heval_bij.2 (targetFn i₀ p)).choose = targetFn i₀ p :=
              (heval_bij.2 (targetFn i₀ p)).choose_spec
            have h0 : ℓ₁ (heval_bij.2 (targetFn i₀ p)).choose = targetFn i₀ p 0 := congr_fun hspec 0
            have h1 : ℓ₂ (heval_bij.2 (targetFn i₀ p)).choose = targetFn i₀ p 1 := congr_fun hspec 1
            have h2 : ℓ₃ (heval_bij.2 (targetFn i₀ p)).choose = targetFn i₀ p 2 := congr_fun hspec 2
            rw [heval_act, hspec, h0, h1, h2]
            fin_cases i₀
            · have hs1 : σ 1 k = 1 := hones 1 (by decide)
              have hs2 : σ 2 k = 1 := hones 2 (by decide)
              ext j; fin_cases j <;> simp [targetFn, hs1, hs2]
            · have hs0 : σ 0 k = 1 := hones 0 (by decide)
              have hs2 : σ 2 k = 1 := hones 2 (by decide)
              ext j; fin_cases j <;> simp [targetFn, hs0, hs2]
            · have hs0 : σ 0 k = 1 := hones 0 (by decide)
              have hs1 : σ 1 k = 1 := hones 1 (by decide)
              ext j; fin_cases j <;> simp [targetFn, hs0, hs1])⟩
        have hsub9_inj : Function.Injective sub9 := fun p₁ p₂ h => by
          have h1 : targetFn i₀ p₁ = targetFn i₀ p₂ := by
            have := congr_arg (fun y => evalMap y.1) h
            dsimp only [sub9] at this
            rwa [(heval_bij.2 (targetFn i₀ p₁)).choose_spec, (heval_bij.2 (targetFn i₀ p₂)).choose_spec] at this
          fin_cases i₀
          · exact Prod.ext (congr_fun h1 1) (congr_fun h1 2)
          · exact Prod.ext (congr_fun h1 0) (congr_fun h1 2)
          · exact Prod.ext (congr_fun h1 0) (congr_fun h1 1)
        have h9 : 9 ≤ Nat.card {x : Fin 3 → ZMod 3 // toLin k.1⁻¹ x = x} :=
          (by rw [Nat.card_prod, Nat.card_eq_fintype_card]; decide : 9 ≤ Nat.card (ZMod 3 × ZMod 3)).trans
            (Nat.card_le_card_of_injective sub9 hsub9_inj)
        omega
      rcases htwo with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
      · exact hcard_ge9 2 (fun j hj => match j with | 0 => h0 | 1 => h1 | 2 => absurd rfl hj)
      · exact hcard_ge9 1 (fun j hj => match j with | 0 => h0 | 1 => absurd rfl hj | 2 => h2)
      · exact hcard_ge9 0 (fun j hj => match j with | 0 => absurd rfl hj | 1 => h1 | 2 => h2)
    -- Therefore, the 3 nonidentity elements of E ≤ K must have DISTINCT sign triples among
    -- {(-1, -1, 1), (-1, 1, -1), (1, -1, -1)} (since if (-1, -1, -1) were in E, its product with another
    -- element would have two 1's!). Thus ANY pair of distinct coordinates (i, j) has some k ∈ K with σ i k ≠ σ j k!
    have hsep : ∀ i j : Fin 3, i ≠ j → ∃ k : K, σ i k ≠ σ j k := by
      -- Map K into {±1}^3 via k ↦ (σ 0 k, σ 1 k, σ 2 k); it's injective!
      have hσ_inj : Function.Injective (fun k : K => (σ 0 k, σ 1 k, σ 2 k)) := fun k₁ k₂ h => by
        have h0 : σ 0 k₁ = σ 0 k₂ := congr_arg Prod.fst h
        have h1 : σ 1 k₁ = σ 1 k₂ := congr_arg (fun p => p.2.1) h
        have h2 : σ 2 k₁ = σ 2 k₂ := congr_arg (fun p => p.2.2) h
        apply Subtype.ext; apply htoLin_inj; intro x
        -- Dual3 maps agree on all of Dual3 -> toLin k₁⁻¹ = toLin k₂⁻¹ -> toLin k₁ = toLin k₂!
        have hl : ∀ ℓ : Dual3, lActD k₁.1 ℓ = lActD k₂.1 ℓ := fun ℓ => by
          obtain ⟨a, b, c, rfl⟩ := hspan_123 ℓ
          apply LinearMap.ext; intro y; simp only [lActD, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
          have e0 := LinearMap.congr_fun (hσ_act0 k₁) y
          have e0' := LinearMap.congr_fun (hσ_act0 k₂) y
          have e1 := LinearMap.congr_fun (hσ_act1 k₁) y
          have e1' := LinearMap.congr_fun (hσ_act1 k₂) y
          have e2 := LinearMap.congr_fun (hσ_act2 k₁) y
          have e2' := LinearMap.congr_fun (hσ_act2 k₂) y
          simp only [lActD, LinearMap.comp_apply, LinearMap.smul_apply] at e0 e0' e1 e1' e2 e2'
          rw [e0, e0', e1, e1', e2, e2', h0, h1, h2]
        have hinv_eq : ∀ y, toLin k₁.1⁻¹ y = toLin k₂.1⁻¹ y := fun y => by
          ext j; exact LinearMap.congr_fun (hl (LinearMap.proj j)) y
        have hk12 : k₁.1⁻¹ = k₂.1⁻¹ := htoLin_inj _ _ hinv_eq
        rw [inv_inj.mp hk12]
      have hK_ge4 : 4 ≤ Nat.card K := by
        have hE4 : Nat.card E = 4 := by rw [Nat.card_congr eE.toEquiv, Nat.card_eq_fintype_card]; decide
        exact hE4 ▸ Nat.card_le_card_of_injective E.subtype Subtype.val_injective
      intro i j hij
      by_contra hall; push Not at hall
      -- Every k ∈ K has σ i k = σ j k ∈ {1, -1}, and σ r k ∈ {1, -1} (for the 3rd coord r),
      -- AND no k ≠ 1 has two 1's! So the ONLY possibilities for (σ i k, σ j k, σ r k) are:
      -- (1, 1, 1) [for k = 1], (-1, -1, 1), (-1, -1, -1) — AT MOST 3 elements in K, contradicting |K| ≥ 4!
      let f : K → Fin 3 := fun k =>
        if k = 1 then 0 else if σ 0 k = 1 ∨ σ 1 k = 1 ∨ σ 2 k = 1 then 1 else 2
      have hf_inj : Function.Injective f := fun k₁ k₂ hf => by
        by_cases h1 : k₁ = 1
        · subst h1; by_cases h2 : k₂ = 1
          · exact h2.symm
          · dsimp only [f] at hf; simp [h2] at hf; split_ifs at hf <;> omega
        · by_cases h2 : k₂ = 1
          · subst h2; dsimp only [f] at hf; simp [h1] at hf; split_ifs at hf <;> omega
          · have hσ_cases : ∀ k : K, k ≠ 1 →
                (σ 0 k = 1 ∨ σ 1 k = 1 ∨ σ 2 k = 1 →
                  (∀ t : Fin 3, (t = i ∨ t = j) → σ t k = -1) ∧ (∀ t : Fin 3, t ≠ i → t ≠ j → σ t k = 1)) ∧
                (¬ (σ 0 k = 1 ∨ σ 1 k = 1 ∨ σ 2 k = 1) → ∀ t : Fin 3, σ t k = -1) := fun k hk =>
              sign_triple_case (s := fun t => σ t k) hij (fun t => by
                fin_cases t
                · dsimp only [σ]; split_ifs <;> simp
                · dsimp only [σ]; split_ifs <;> simp
                · exact hχ3_cases k) (hall k) (hno_two_ones k hk)
            dsimp only [f] at hf; simp only [h1, h2, ↓reduceIte] at hf
            split_ifs at hf with c1 c2 c2
            · apply hσ_inj
              have a1 := (hσ_cases k₁ h1).1 c1
              have a2 := (hσ_cases k₂ h2).1 c2
              have heq_t : ∀ t : Fin 3, σ t k₁ = σ t k₂ := fun t => by
                by_cases ht : t = i ∨ t = j
                · rw [a1.1 t ht, a2.1 t ht]
                · push Not at ht; rw [a1.2 t ht.1 ht.2, a2.2 t ht.1 ht.2]
              exact Prod.ext (heq_t 0) (Prod.ext (heq_t 1) (heq_t 2))
            · omega
            · omega
            · apply hσ_inj
              have a1 := (hσ_cases k₁ h1).2 c1
              have a2 := (hσ_cases k₂ h2).2 c2
              exact Prod.ext ((a1 0).trans (a2 0).symm) (Prod.ext ((a1 1).trans (a2 1).symm) ((a1 2).trans (a2 2).symm))
      have hle3 : Nat.card K ≤ 3 :=
        (Nat.card_le_card_of_injective f hf_inj).trans (by rw [Nat.card_eq_fintype_card]; decide)
      omega
    -- Now ANY K-fixed covector `ℓ = a • ℓ₁ + b • ℓ₂ + c • ℓ₃` can have AT MOST ONE nonzero coordinate among (a, b, c)!
    -- Because if e.g. a ≠ 0 and b ≠ 0, pick k ∈ K with σ 0 k ≠ σ 1 k; then lActD k ℓ = ±ℓ fails!
    have hKFixed_sub : ∀ ℓ : Dual3, isKFixed ℓ →
        ℓ = ℓ₁ ∨ ℓ = -ℓ₁ ∨ ℓ = ℓ₂ ∨ ℓ = -ℓ₂ ∨ ℓ = ℓ₃ ∨ ℓ = -ℓ₃ := fun ℓ ⟨h0, hfix⟩ => by
      obtain ⟨a, b, c, rfl⟩ := hspan_123 ℓ
      have hact_comb : ∀ k : K, lActD k.1 (a • ℓ₁ + b • ℓ₂ + c • ℓ₃) =
          (σ 0 k * a) • ℓ₁ + (σ 1 k * b) • ℓ₂ + (σ 2 k * c) • ℓ₃ := fun k => by
        apply LinearMap.ext; intro x
        have e0 := LinearMap.congr_fun (hσ_act0 k) x
        have e1 := LinearMap.congr_fun (hσ_act1 k) x
        have e2 := LinearMap.congr_fun (hσ_act2 k) x
        simp only [lActD, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at e0 e1 e2 ⊢
        rw [e0, e1, e2]; ring
      have hnot_ab : ¬ (a ≠ 0 ∧ b ≠ 0) := fun ⟨ha, hb⟩ => by
        obtain ⟨k, hk⟩ := hsep 0 1 (by decide)
        rcases hfix k with h | h
        · rw [hact_comb] at h
          have hsub : (σ 0 k * a - a) • ℓ₁ + (σ 1 k * b - b) • ℓ₂ + (σ 2 k * c - c) • ℓ₃ = 0 := by
            apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun h x
            simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hx ⊢
            linear_combination hx
          obtain ⟨h0', h1', _⟩ := hli3 _ _ _ hsub
          have s0 : σ 0 k = 1 := mul_right_cancel₀ ha (by rw [one_mul]; exact sub_eq_zero.mp h0')
          have s1 : σ 1 k = 1 := mul_right_cancel₀ hb (by rw [one_mul]; exact sub_eq_zero.mp h1')
          exact hk (s0.trans s1.symm)
        · rw [hact_comb] at h
          have hsub : (σ 0 k * a + a) • ℓ₁ + (σ 1 k * b + b) • ℓ₂ + (σ 2 k * c + c) • ℓ₃ = 0 := by
            apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun h x
            simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul, LinearMap.zero_apply] at hx ⊢
            linear_combination hx
          obtain ⟨h0', h1', _⟩ := hli3 _ _ _ hsub
          have s0 : σ 0 k = -1 := mul_right_cancel₀ ha (by rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_left h0')
          have s1 : σ 1 k = -1 := mul_right_cancel₀ hb (by rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_left h1')
          exact hk (s0.trans s1.symm)
      have hnot_ac : ¬ (a ≠ 0 ∧ c ≠ 0) := fun ⟨ha, hc⟩ => by
        obtain ⟨k, hk⟩ := hsep 0 2 (by decide)
        rcases hfix k with h | h
        · rw [hact_comb] at h
          have hsub : (σ 0 k * a - a) • ℓ₁ + (σ 1 k * b - b) • ℓ₂ + (σ 2 k * c - c) • ℓ₃ = 0 := by
            apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun h x
            simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hx ⊢
            linear_combination hx
          obtain ⟨h0', _, h2'⟩ := hli3 _ _ _ hsub
          have s0 : σ 0 k = 1 := mul_right_cancel₀ ha (by rw [one_mul]; exact sub_eq_zero.mp h0')
          have s2 : σ 2 k = 1 := mul_right_cancel₀ hc (by rw [one_mul]; exact sub_eq_zero.mp h2')
          exact hk (s0.trans s2.symm)
        · rw [hact_comb] at h
          have hsub : (σ 0 k * a + a) • ℓ₁ + (σ 1 k * b + b) • ℓ₂ + (σ 2 k * c + c) • ℓ₃ = 0 := by
            apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun h x
            simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul, LinearMap.zero_apply] at hx ⊢
            linear_combination hx
          obtain ⟨h0', _, h2'⟩ := hli3 _ _ _ hsub
          have s0 : σ 0 k = -1 := mul_right_cancel₀ ha (by rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_left h0')
          have s2 : σ 2 k = -1 := mul_right_cancel₀ hc (by rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_left h2')
          exact hk (s0.trans s2.symm)
      have hnot_bc : ¬ (b ≠ 0 ∧ c ≠ 0) := fun ⟨hb, hc⟩ => by
        obtain ⟨k, hk⟩ := hsep 1 2 (by decide)
        rcases hfix k with h | h
        · rw [hact_comb] at h
          have hsub : (σ 0 k * a - a) • ℓ₁ + (σ 1 k * b - b) • ℓ₂ + (σ 2 k * c - c) • ℓ₃ = 0 := by
            apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun h x
            simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hx ⊢
            linear_combination hx
          obtain ⟨_, h1', h2'⟩ := hli3 _ _ _ hsub
          have s1 : σ 1 k = 1 := mul_right_cancel₀ hb (by rw [one_mul]; exact sub_eq_zero.mp h1')
          have s2 : σ 2 k = 1 := mul_right_cancel₀ hc (by rw [one_mul]; exact sub_eq_zero.mp h2')
          exact hk (s1.trans s2.symm)
        · rw [hact_comb] at h
          have hsub : (σ 0 k * a + a) • ℓ₁ + (σ 1 k * b + b) • ℓ₂ + (σ 2 k * c + c) • ℓ₃ = 0 := by
            apply LinearMap.ext; intro x; have hx := LinearMap.congr_fun h x
            simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul, LinearMap.zero_apply] at hx ⊢
            linear_combination hx
          obtain ⟨_, h1', h2'⟩ := hli3 _ _ _ hsub
          have s1 : σ 1 k = -1 := mul_right_cancel₀ hb (by rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_left h1')
          have s2 : σ 2 k = -1 := mul_right_cancel₀ hc (by rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_left h2')
          exact hk (s1.trans s2.symm)
      rcases zmod3_cases_34 a with rfl | rfl | rfl
      · rcases zmod3_cases_34 b with rfl | rfl | rfl
        · rcases zmod3_cases_34 c with rfl | rfl | rfl
          · exact absurd (by simp) h0
          · right; right; right; right; left; simp
          · right; right; right; right; right; rw [zero_smul, zero_smul, zero_add, zero_add, hneg_smul]
        · have hc0 : c = 0 := by_contra fun hc => hnot_bc ⟨one_ne_zero, hc⟩
          subst hc0; right; right; left; simp
        · have hc0 : c = 0 := by_contra fun hc => hnot_bc ⟨neg_ne_zero.mpr one_ne_zero, hc⟩
          subst hc0; right; right; right; left; rw [zero_smul, zero_smul, zero_add, add_zero, hneg_smul]
      · have hb0 : b = 0 := by_contra fun hb => hnot_ab ⟨one_ne_zero, hb⟩
        have hc0 : c = 0 := by_contra fun hc => hnot_ac ⟨one_ne_zero, hc⟩
        subst hb0; subst hc0; left; simp
      · have hb0 : b = 0 := by_contra fun hb => hnot_ab ⟨neg_ne_zero.mpr one_ne_zero, hb⟩
        have hc0 : c = 0 := by_contra fun hc => hnot_ac ⟨neg_ne_zero.mpr one_ne_zero, hc⟩
        subst hb0; subst hc0; right; left; rw [zero_smul, zero_smul, add_zero, add_zero, hneg_smul]
    let surj6 : Fin 6 → Dual3 := ![ℓ₁, -ℓ₁, ℓ₂, -ℓ₂, ℓ₃, -ℓ₃]
    have hsub : ∀ x : {ℓ : Dual3 // isKFixed ℓ}, ∃ i : Fin 6, surj6 i = x.1 := fun ⟨ℓ, hℓ⟩ => by
      rcases hKFixed_sub ℓ hℓ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    let emb6 : {ℓ : Dual3 // isKFixed ℓ} → Fin 6 := fun x => (hsub x).choose
    have hemb6_inj : Function.Injective emb6 := fun x y h => Subtype.ext (by
      have h' : (hsub x).choose = (hsub y).choose := h
      rw [← (hsub x).choose_spec, ← (hsub y).choose_spec, h'])
    exact (Nat.card_le_card_of_injective emb6 hemb6_inj).trans (by rw [Nat.card_eq_fintype_card]; decide)

end Prop34Helpers

/-! ## Section 2: Proof of Proposition 3.4 -/

/-- Step A of Proposition 3.4: `genRank 3 (O_3(G / O_{3'}(G))) = 2`. -/
private lemma prop34_rank_eq_two (G : Type) [Group G] [Finite G]
    (hSolv : Group.IsSolvable G) (hR : HasPropertyR G)
    (P : Sylow 3 (G ⧸ corePPrimeSubgroup G 3))
    (hnn : ¬ (P : Subgroup (G ⧸ corePPrimeSubgroup G 3)).Normal) :
    genRank 3 (corePSubgroup (G ⧸ corePPrimeSubgroup G 3) 3) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- First establish 3 ∣ |G| (else P = ⊥ is normal).
  have hdvd3 : 3 ∣ Nat.card G := by
    by_contra hndvd
    have hndvdX : ¬ 3 ∣ Nat.card (G ⧸ corePPrimeSubgroup G 3) := fun h =>
      hndvd (h.trans (by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (corePPrimeSubgroup G 3)
        exact ⟨Nat.card (corePPrimeSubgroup G 3), h1⟩))
    have hP_card : Nat.card P = 1 := by
      have h1 := P.card_eq_multiplicity
      change Nat.card P = pPart 3 (Nat.card (G ⧸ corePPrimeSubgroup G 3)) at h1
      rw [h1]; unfold pPart; rw [Nat.factorization_eq_zero_of_not_dvd hndvdX, pow_zero]
    have hP_bot : (P : Subgroup (G ⧸ corePPrimeSubgroup G 3)) = ⊥ :=
      Subgroup.eq_bot_of_card_eq _ hP_card
    exact hnn (hP_bot ▸ Subgroup.normal_bot)
  -- Apply Lemma 3.2 at p = 3.
  have h32 := lem_3_2_coprime_reduction_proved hSolv hR 3 Nat.prime_three hdvd3
  let X := G ⧸ corePPrimeSubgroup G 3
  let N := corePSubgroup X 3
  let H := X ⧸ N
  let ΦN : Subgroup X := (frattini N).map N.subtype
  have hΦN_norm : ΦN.Normal := by
    constructor; intro x hx g; rcases hx with ⟨u, hu, rfl⟩
    let φ : MulAut N :=
      { toFun := fun n => ⟨g * n.1 * g⁻¹, (corePSubgroup_normal X 3).conj_mem n.1 n.2 g⟩
        invFun := fun n => ⟨g⁻¹ * n.1 * g, by simpa [mul_assoc] using (corePSubgroup_normal X 3).conj_mem' n.1 n.2 g⟩
        left_inv := fun n => by ext; simp [mul_assoc]
        right_inv := fun n => by ext; simp [mul_assoc]
        map_mul' := fun a b => by ext; simp [mul_assoc] }
    have hchar : (frattini N).Characteristic := inferInstance
    exact ⟨φ u, (Subgroup.characteristic_iff_map_le.mp hchar φ) ⟨u, hu, rfl⟩, rfl⟩
  let Xbar := X ⧸ ΦN
  let V : Subgroup Xbar := N.map (QuotientGroup.mk' ΦN)
  let d := genRank 3 N
  have hRX : HasPropertyR X := h32.1
  have hO3H : corePSubgroup H 3 = ⊥ := h32.2.2.1
  have hH_faith : ∀ g : X, (∀ n : N, g * n.1 * g⁻¹ * n.1⁻¹ ∈ ΦN) → g ∈ N := h32.2.2.2.1
  have hH_3_d2 : 3 ∣ Nat.card H ∧ 2 ≤ d := h32.2.2.2.2.2.1 P hnn
  have h3_dvd_H : 3 ∣ Nat.card H := hH_3_d2.1
  have hd_ge2 : 2 ≤ d := hH_3_d2.2
  have hSplit := h32.2.2.2.2.2.2.1
  have hFit := h32.2.2.2.2.2.2.2 h3_dvd_H (by decide)
  -- Basic properties of X, H, Xbar, V.
  have hSolvX : Group.IsSolvable X := inferInstance
  have hSolvH : Group.IsSolvable H := inferInstance
  have hRXbar : HasPropertyR Xbar := lem_2_1_basics_proved.1 ΦN hRX
  have hFXbar : HasConditionF Xbar := hasConditionF_tfae_proved.1.mpr (fun q hq hdq =>
    (lem_2_2_brauer_proved q hq hdq (Classical.arbitrary _)).2.1
      ((lem_2_1_basics_proved.2.2.mp hRXbar) q hq hdq))
  have hV_norm : V.Normal := normal_map_mk'_34 ΦN N
  have hN_p : IsPGroup 3 N := isPGroup_corePSubgroup 3
  -- V ≃* N / frattini N is elementary abelian of order 3^d.
  let πΦ : N →* V :=
    { toFun := fun n => ⟨QuotientGroup.mk' ΦN n.1, ⟨n.1, n.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
  have hπΦ_surj : Function.Surjective πΦ := by
    rintro ⟨v, n, hn, rfl⟩; exact ⟨⟨n, hn⟩, rfl⟩
  have hπΦ_ker : πΦ.ker = frattini N := by
    ext ⟨n, hn⟩
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change (QuotientGroup.mk n : Xbar) = 1 ↔ (⟨n, hn⟩ : N) ∈ frattini N
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨u, hu, heq⟩; exact (Subtype.ext heq : u = ⟨n, hn⟩) ▸ hu
    · intro h; exact ⟨⟨n, hn⟩, h, rfl⟩
  let eVN : (N ⧸ frattini N) ≃* V :=
    (QuotientGroup.quotientMulEquivOfEq hπΦ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective πΦ hπΦ_surj)
  have hV_p : IsPGroup 3 V := (hN_p.to_quotient (frattini N)).of_surjective eVN.toMonoidHom eVN.surjective
  have hV_ab : IsMulCommutative V := by
    have hcomm_q : IsMulCommutative (N ⧸ frattini N) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (commutator_le_frattini_34 hN_p)
    exact ⟨⟨fun a b => by
      obtain ⟨x, rfl⟩ := eVN.surjective a; obtain ⟨y, rfl⟩ := eVN.surjective b
      rw [← map_mul, ← map_mul, hcomm_q.is_comm.comm x y]⟩⟩
  have hV_exp : ∀ v : V, v ^ 3 = 1 := fun v => by
    obtain ⟨q, rfl⟩ := eVN.surjective v
    rw [← map_pow]
    suffices hq : q ^ 3 = 1 by rw [hq, map_one]
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact power_subgroup_le_frattini hN_p (Subgroup.subset_closure ⟨x, rfl⟩)
  have hV_card : Nat.card V = 3 ^ d := by
    rw [← Nat.card_congr eVN.toEquiv]
    have hQp : IsPGroup 3 (N ⧸ frattini N) := hN_p.to_quotient (frattini N)
    obtain ⟨k, hk⟩ := hQp.exists_card_eq
    have hdk : d = k := by
      dsimp only [d, genRank]
      rw [hk, Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
    rw [hdk, hk]
  -- Canonical isomorphism Xbar ⧸ V ≃* H, and faithful action actH : H →* MulAut V!
  let πXV : Xbar →* H :=
    QuotientGroup.lift ΦN (QuotientGroup.mk' N) (fun x hx => by
      rcases hx with ⟨u, _, rfl⟩; exact (QuotientGroup.eq_one_iff u.1).mpr u.2)
  have hπXV_surj : Function.Surjective πXV := fun h => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h
    exact ⟨QuotientGroup.mk x, rfl⟩
  have hπXV_ker : πXV.ker = V := by
    ext q; induction q using QuotientGroup.induction_on with
    | H x =>
      change (QuotientGroup.mk x : H) = 1 ↔ (QuotientGroup.mk x : Xbar) ∈ V
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_map]
      constructor
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨n, hn, heq⟩
        have hdiff : n⁻¹ * x ∈ ΦN := QuotientGroup.eq.mp heq
        rcases hdiff with ⟨u, _, hu⟩
        change u.1 = n⁻¹ * x at hu
        have : x = n * u.1 := by rw [hu]; group
        rw [this]; exact N.mul_mem hn u.2
  let eXbarV_H : (Xbar ⧸ V) ≃* H :=
    (QuotientGroup.quotientMulEquivOfEq hπXV_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective πXV hπXV_surj)
  -- Conjugation action of Xbar on V factors through H!
  have hconj_Xbar_mem : ∀ (g : Xbar) (v : V), g * v.1 * g⁻¹ ∈ V := fun g v =>
    hV_norm.conj_mem v.1 v.2 g
  have hconj_V_triv : ∀ (v₁ v₂ : V), v₁.1 * v₂.1 * v₁.1⁻¹ = v₂.1 := fun v₁ v₂ => by
    have : v₁ * v₂ * v₁⁻¹ = v₂ := by rw [hV_ab.is_comm.comm v₁ v₂]; group
    exact congr_arg Subtype.val this
  let actXbar : Xbar →* MulAut V :=
    { toFun := fun g =>
        { toFun := fun v => ⟨g * v.1 * g⁻¹, hconj_Xbar_mem g v⟩
          invFun := fun v => ⟨g⁻¹ * v.1 * g, by simpa [mul_assoc] using hV_norm.conj_mem' v.1 v.2 g⟩
          left_inv := fun v => Subtype.ext (by group)
          right_inv := fun v => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by
            change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
      map_one' := by ext v; simp
      map_mul' := fun a b => by
        ext v; change (a * b) * v.1 * (a * b)⁻¹ = a * (b * v.1 * b⁻¹) * a⁻¹; group }
  let actH : H →* MulAut V :=
    (QuotientGroup.lift V actXbar (fun x hx => by
      ext v; exact hconj_V_triv ⟨x, hx⟩ v)).comp eXbarV_H.symm.toMonoidHom
  have hactH_mk : ∀ (x : X) (v : V),
      (actH (QuotientGroup.mk x : H) v).1 = (QuotientGroup.mk x : Xbar) * v.1 * (QuotientGroup.mk x : Xbar)⁻¹ := fun x v => by
    have he : eXbarV_H (QuotientGroup.mk (QuotientGroup.mk x : Xbar) : Xbar ⧸ V) = (QuotientGroup.mk x : H) := rfl
    rw [← he]; simp only [actH, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]; rfl
  have hactH_inj : Function.Injective actH := by
    rw [injective_iff_map_eq_one]; intro h hh
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h
    rw [QuotientGroup.eq_one_iff]
    apply hH_faith x; intro n
    have hv : (⟨QuotientGroup.mk n.1, ⟨n.1, n.2, rfl⟩⟩ : V) ∈ (⊤ : Subgroup V) := Subgroup.mem_top _
    have h1 := congr_arg Subtype.val (MulEquiv.congr_fun hh ⟨QuotientGroup.mk n.1, ⟨n.1, n.2, rfl⟩⟩)
    rw [hactH_mk] at h1
    change (QuotientGroup.mk (x * n.1 * x⁻¹) : Xbar) = QuotientGroup.mk n.1 at h1
    have h2 : (QuotientGroup.mk (x * n.1 * x⁻¹ * n.1⁻¹) : Xbar) = 1 := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff _).mp h2
  -- Apply Lemma 3.2(3) (`lem_3_2_prime_field_proved`) on Y = Xbar, V, p = 3.
  have hPF := lem_3_2_prime_field_proved hFXbar 3 Nat.prime_three V hV_p hV_ab hV_exp d hV_card
  have hfix_le3 : ∀ h : H, h ≠ 1 → Nat.Coprime (orderOf h) 3 → Nat.card {v : V // actH h v = v} ≤ 3 := fun h hne hcop => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h
    let y : Xbar := QuotientGroup.mk x
    have hy_not_triv : ¬ ∀ v : V, y * v.1 * y⁻¹ = v.1 := fun hall => hne (hactH_inj (by
      ext v; rw [hactH_mk, map_one, MulAut.one_apply]; exact hall v))
    have hy_cop : Nat.Coprime (orderOf (QuotientGroup.mk y : Xbar ⧸ V)) 3 := by
      have hord : orderOf (QuotientGroup.mk y : Xbar ⧸ V) = orderOf (QuotientGroup.mk x : H) :=
        (orderOf_injective eXbarV_H.toMonoidHom eXbarV_H.injective (QuotientGroup.mk y)).symm
      rwa [hord]
    have hle := hPF.1 y hy_not_triv hy_cop
    have hEq : {v : V // actH (QuotientGroup.mk x) v = v} = {v : V // y * v.1 * y⁻¹ = v.1} := by
      congr 1; ext v; rw [Subtype.ext_iff, hactH_mk]
    rwa [hEq]
  -- Extract K := fittingSubgroup H: noncyclic q-group for a prime q ≠ 3.
  obtain ⟨q, hq_prime, hq_ne3, hKq, hKnc⟩ := hFit
  let K : Subgroup H := fittingSubgroup H
  have hK_norm : K.Normal := inferInstance
  have hK_ne_bot : K ≠ ⊥ := fun hb => hKnc (by
    have : Subsingleton K := (Nat.card_eq_one_iff_unique.mp (by rw [hb, Subgroup.card_bot])).1
    exact inferInstance)
  -- Dichotomy on K: either K contains C_q^2 or q = 2 and K is generalized quaternion!
  -- Prove `d = 2` in BOTH cases!
  have hd_eq2 : d = 2 := by
    rcases noncyclic_pgroup_contains_elem_sq_or_quaternion hq_prime hKq hKnc with ⟨E, ⟨eE⟩⟩ | ⟨rfl, m, hm2, ⟨eQ⟩⟩
    · -- Case 2: K contains E ≃* C_q^2.
      let E' : Subgroup (Xbar ⧸ V) := (E.map K.subtype).map eXbarV_H.symm.toMonoidHom
      have eE' : E' ≃* Multiplicative (Fin 2 → ZMod q) :=
        (((E.equivMapOfInjective K.subtype Subtype.val_injective).trans
          ((E.map K.subtype).equivMapOfInjective eXbarV_H.symm.toMonoidHom eXbarV_H.symm.injective)).symm).trans eE
      have hE'_faith : ∀ y : Xbar, (QuotientGroup.mk y : Xbar ⧸ V) ∈ E' → (∀ v : V, y * v.1 * y⁻¹ = v.1) → y ∈ V := by
        intro y _ htriv
        have h1 : actH (eXbarV_H (QuotientGroup.mk y)) = 1 := by
          ext v; induction y using QuotientGroup.induction_on with
          | H x => rw [show eXbarV_H (QuotientGroup.mk (QuotientGroup.mk x : Xbar)) = QuotientGroup.mk x from rfl,
            hactH_mk]; exact htriv v
        have h2 : eXbarV_H (QuotientGroup.mk y) = 1 := hactH_inj (h1.trans (map_one actH).symm)
        have h3 : (QuotientGroup.mk y : Xbar ⧸ V) = 1 := eXbarV_H.injective (h2.trans (map_one eXbarV_H).symm)
        exact (QuotientGroup.eq_one_iff y).mp h3
      obtain ⟨hq_dvd2, hd_le⟩ := hPF.2 q hq_prime hq_ne3 E' ⟨eE'⟩ hE'_faith
      have hq2 : q = 2 := (Nat.dvd_prime Nat.prime_two).mp hq_dvd2 |>.resolve_left hq_prime.ne_one
      subst hq2
      -- Now d ∈ {2, 3}. Rule out d = 3 using prop34_case_elem_d3_orbit_le_6 + Lemma 3.2(4)!
      by_contra hd_ne2
      have hd3 : d = 3 := by omega
      rw [hd3] at hV_card
      obtain ⟨hCVK, μ, hμ_ne1, horb_le6⟩ :=
        prop34_case_elem_d3_orbit_le_6 hV_ab hV_exp hV_card actH hactH_inj hfix_le3 K hK_norm hKq E eE
      have hK_cop3 : Nat.Coprime (Nat.card K) 3 := by
        obtain ⟨r, hr⟩ := hKq.exists_card_eq; rw [hr]; exact (by decide : Nat.Coprime 2 3).pow_left r
      have hK_fix0 : ∀ v : V, (∀ g : X, (QuotientGroup.mk g : H) ∈ K →
          (QuotientGroup.mk g : Xbar) * v.1 * (QuotientGroup.mk g : Xbar)⁻¹ = v.1) → v = 1 := fun v hv =>
        hCVK v (fun k => by
          obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective k.1
          apply Subtype.ext; rw [← hg, hactH_mk]; exact hv g (hg ▸ k.2))
      have hlb := (hSplit K hK_norm hK_ne_bot hK_cop3 hK_fix0).2 μ hμ_ne1
      change 3 ^ (d - 1) - 1 ≤ _ at hlb
      rw [hd3] at hlb
      -- Show the Xbar-orbit of μ equals the H-orbit of μ (size ≤ 6), contradicting 3^(3-1) - 1 = 8 ≤ 6!
      have heq_orb : Nat.card {μ' : LinearChar V // ∃ g : Xbar,
            (fun v : V => μ ⟨g * v.1 * g⁻¹, by
              rcases v.2 with ⟨n, hn, hv⟩
              induction g using QuotientGroup.induction_on with
              | H x => exact ⟨x * n * x⁻¹, (corePSubgroup_normal X 3).conj_mem n hn x, by rw [← hv]; rfl⟩⟩) = μ'} =
          Nat.card {μ' : LinearChar V // ∃ h : H, (fun v : V => μ (actH h v)) = μ'} := by
        refine Nat.card_congr
          { toFun := fun ⟨μ', hμ'⟩ => ⟨μ', by
              rcases hμ' with ⟨g, hg⟩
              induction g using QuotientGroup.induction_on with
              | H x => exact ⟨QuotientGroup.mk x, (funext fun v => congr_arg μ (Subtype.ext (hactH_mk x v))).trans hg⟩⟩
            invFun := fun ⟨μ', hμ'⟩ => ⟨μ', by
              rcases hμ' with ⟨h, hh⟩
              obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h
              exact ⟨QuotientGroup.mk x, (funext fun v => congr_arg μ (Subtype.ext (hactH_mk x v).symm)).trans hh⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq_orb] at hlb
      omega
    · -- Case 1: K ≃* Q_{2^{m-1}} (m ≥ 2).
      -- Pick an element h3 ∈ H of order 3; it acts nontrivially on K (since C_H(K) ≤ K is a 2-group!).
      obtain ⟨h3, hh3_ord⟩ := exists_prime_orderOf_dvd_card' 3 h3_dvd_H
      have hh3_pow3 : h3 ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hh3_ord)
      let α : MulAut K :=
        { toFun := fun k => ⟨h3 * k.1 * h3⁻¹, hK_norm.conj_mem k.1 k.2 h3⟩
          invFun := fun k => ⟨h3⁻¹ * k.1 * h3, by simpa [mul_assoc] using hK_norm.conj_mem' k.1 k.2 h3⟩
          left_inv := fun k => Subtype.ext (by group)
          right_inv := fun k => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by
            change h3 * (a.1 * b.1) * h3⁻¹ = (h3 * a.1 * h3⁻¹) * (h3 * b.1 * h3⁻¹); group) }
      have hα_pow3 : α ^ 3 = 1 := by
        have hpow : ∀ n : ℕ, ∀ k : K, ((α ^ n) k).1 = h3 ^ n * k.1 * (h3 ^ n)⁻¹ := fun n => by
          induction n with
          | zero => intro k; simp
          | succ n ih =>
            intro k; rw [pow_succ', MulAut.mul_apply, pow_succ']
            change h3 * ((α ^ n) k).1 * h3⁻¹ = (h3 * h3 ^ n) * k.1 * (h3 * h3 ^ n)⁻¹
            rw [ih, mul_inv_rev h3 (h3 ^ n)]; simp only [mul_assoc]
        ext k; exact (hpow 3 k).trans (by rw [hh3_pow3]; simp)
      have hα_ne1 : α ≠ 1 := fun h1 => by
        have hcent : h3 ∈ Subgroup.centralizer (K : Set H) := Subgroup.mem_centralizer_iff.mpr fun k hk => by
          have := congr_arg Subtype.val (MulEquiv.congr_fun h1 ⟨k, hk⟩)
          change h3 * k * h3⁻¹ = k at this
          calc k * h3 = (h3 * k * h3⁻¹) * h3 := by rw [this]
            _ = h3 * k := by group
        have hh3_K : h3 ∈ K := centralizer_fittingSubgroup_le_of_isSolvable hSolvH hcent
        obtain ⟨r, hr⟩ := hKq.exists_orderOf_eq_pow ⟨h3, hh3_K⟩
        have hord_eq : orderOf h3 = orderOf (⟨h3, hh3_K⟩ : K) :=
          orderOf_injective K.subtype Subtype.val_injective ⟨h3, hh3_K⟩
        have h3_eq : 3 = 2 ^ r := by rw [← hh3_ord, hord_eq, hr]
        have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (show 3 ∣ 2 ^ r by rw [h3_eq])
        omega
      have hm_eq2 : m = 2 := (quaternion_odd_aut_forces_Q8 hm2 Nat.prime_three (by decide) eQ α hα_ne1 hα_pow3).2
      subst hm_eq2
      -- So K ≃* Q_8, |K| = 8, |Z(K)| = 2, and H / Z(K) ↪ Aut(Q_8) (order 24), so |H| ∣ 48!
      have hK_card8 : Nat.card K = 8 := by
        rw [Nat.card_congr eQ.toEquiv, Nat.card_eq_fintype_card]; decide
      let conjK : H →* MulAut K :=
        { toFun := fun h =>
            { toFun := fun k => ⟨h * k.1 * h⁻¹, hK_norm.conj_mem k.1 k.2 h⟩
              invFun := fun k => ⟨h⁻¹ * k.1 * h, by simpa [mul_assoc] using hK_norm.conj_mem' k.1 k.2 h⟩
              left_inv := fun k => Subtype.ext (by group)
              right_inv := fun k => Subtype.ext (by group)
              map_mul' := fun a b => Subtype.ext (by
                change h * (a.1 * b.1) * h⁻¹ = (h * a.1 * h⁻¹) * (h * b.1 * h⁻¹); group) }
          map_one' := by ext k; simp
          map_mul' := fun a b => by
            ext k; change (a * b) * k.1 * (a * b)⁻¹ = a * (b * k.1 * b⁻¹) * a⁻¹
            rw [mul_inv_rev a b]; simp only [mul_assoc] }
      have hker_le : conjK.ker ≤ K := fun h hh =>
        centralizer_fittingSubgroup_le_of_isSolvable hSolvH (Subgroup.mem_centralizer_iff.mpr fun k hk => by
          have := congr_arg Subtype.val (MulEquiv.congr_fun hh ⟨k, hk⟩)
          change h * k * h⁻¹ = k at this
          calc k * h = (h * k * h⁻¹) * h := by rw [this]
            _ = h * k := by group)
      have hker_card_dvd2 : Nat.card conjK.ker ∣ 2 := by
        -- conjK.ker ↪ Z(Q_8) (which has order 2)!
        let toZ : conjK.ker → {x : QuaternionGroup 2 // ∀ y : QuaternionGroup 2, y * x = x * y} := fun ⟨h, hh⟩ =>
          ⟨eQ ⟨h, hker_le hh⟩, fun y => by
            obtain ⟨k, rfl⟩ := eQ.surjective y
            rw [← map_mul, ← map_mul]; congr 1; apply Subtype.ext
            have := congr_arg Subtype.val (MulEquiv.congr_fun hh k)
            change h * k.1 * h⁻¹ = k.1 at this
            calc k.1 * h = (h * k.1 * h⁻¹) * h := by rw [this]
              _ = h * k.1 := by group⟩
        have htoZ_inj : Function.Injective toZ := fun a b hab =>
          Subtype.ext (congr_arg (Subtype.val : K → H) (eQ.injective (congr_arg Subtype.val hab)))
        have hZ_card : Nat.card {x : QuaternionGroup 2 // ∀ y : QuaternionGroup 2, y * x = x * y} = 2 := by
          rw [Nat.card_eq_fintype_card]; decide
        have hle2 := (Nat.card_le_card_of_injective toZ htoZ_inj).trans (le_of_eq hZ_card)
        have hpos : 0 < Nat.card conjK.ker := Nat.card_pos
        interval_cases h : Nat.card conjK.ker <;> decide
      have hrange_dvd24 : Nat.card conjK.range ∣ 24 := by
        have h1 := Subgroup.card_subgroup_dvd_card conjK.range
        have hAut_card : Nat.card (MulAut K) = 24 := by
          let eAut : MulAut K ≃ MulAut (QuaternionGroup 2) :=
            { toFun := fun φ => eQ.symm.trans (φ.trans eQ)
              invFun := fun ψ => eQ.trans (ψ.trans eQ.symm)
              left_inv := fun φ => by ext x; simp
              right_inv := fun ψ => by ext x; simp }
          rw [Nat.card_congr eAut, card_mulAut_Q8]
        rwa [hAut_card] at h1
      have hH_dvd48 : Nat.card H ∣ 48 := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup conjK.ker
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange conjK).toEquiv] at h1
        rw [h1]; exact mul_dvd_mul hrange_dvd24 hker_card_dvd2
      -- Prove C_V(K) = ⊥: let z ∈ K be the unique involution (eQ.symm (a 2)).
      -- If v ∈ V \ {1} is fixed by K, then a Sylow 2-subgroup K̃ of the preimage of K in Xbar has K̃ ≃* Q_8
      -- and centralizes v (of order 3), violating HasLocalConditionF Xbar 2!
      have hCVK : ∀ v : V, (∀ g : X, (QuotientGroup.mk g : H) ∈ K →
          (QuotientGroup.mk g : Xbar) * v.1 * (QuotientGroup.mk g : Xbar)⁻¹ = v.1) → v = 1 := by
        intro v hv
        by_contra hv_ne1
        let preK : Subgroup Xbar := (K.map eXbarV_H.symm.toMonoidHom).comap (QuotientGroup.mk' V)
        obtain ⟨Ktilde⟩ := (inferInstance : Nonempty (Sylow 2 preK))
        -- Show Ktilde ≃* K (order 8), since |preK| = |V| * |K| = 3^d * 8!
        have hpreK_card : Nat.card preK = 3 ^ d * 8 := by
          let f : preK →* K :=
            { toFun := fun y => ⟨eXbarV_H (QuotientGroup.mk y.1), by
                rcases y.2 with ⟨k, hk, heq⟩
                have : eXbarV_H (QuotientGroup.mk y.1) = k := by
                  change eXbarV_H (QuotientGroup.mk' V y.1) = k
                  rw [← heq]; exact eXbarV_H.apply_symm_apply k
                exact this ▸ hk⟩
              map_one' := Subtype.ext (by simp)
              map_mul' := fun a b => Subtype.ext (by simp) }
          have hf_surj : Function.Surjective f := fun ⟨k, hk⟩ => by
            obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (eXbarV_H.symm k)
            refine ⟨⟨y, ⟨k, hk, hy.symm⟩⟩, Subtype.ext (by
              change eXbarV_H (QuotientGroup.mk y) = k; rw [hy, eXbarV_H.apply_symm_apply])⟩
          have hf_ker_card : Nat.card f.ker = 3 ^ d := by
            let eK : f.ker ≃ V :=
              { toFun := fun ⟨⟨y, _⟩, hy⟩ => ⟨y, by
                  have h1 : eXbarV_H (QuotientGroup.mk y) = 1 := congr_arg Subtype.val hy
                  exact (QuotientGroup.eq_one_iff y).mp (eXbarV_H.injective (h1.trans (map_one eXbarV_H).symm))⟩
                invFun := fun ⟨y, hy⟩ => ⟨⟨y, by
                  change QuotientGroup.mk' V y ∈ K.map eXbarV_H.symm.toMonoidHom
                  rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).mpr hy]; exact Subgroup.one_mem _⟩,
                  Subtype.ext (by
                    change eXbarV_H (QuotientGroup.mk y) = 1
                    rw [(QuotientGroup.eq_one_iff y).mpr hy, map_one])⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [Nat.card_congr eK, hV_card]
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
          rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv,
            hK_card8, hf_ker_card, mul_comm] at h1
          exact h1
        have hKt_card : Nat.card Ktilde = 8 := by
          have h1 := Ktilde.card_eq_multiplicity; change Nat.card Ktilde = pPart 2 (Nat.card preK) at h1
          rw [h1, hpreK_card]; unfold pPart
          rw [Nat.factorization_mul (pow_ne_zero d (by decide)) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3),
            zero_add, show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
            Finsupp.single_eq_same]
        -- Every element of Ktilde maps into K and acts trivially on v, so Ktilde ≤ C_{Xbar}(v)!
        have hKt_comm : ∀ u : Ktilde, u.1.1 * v.1 = v.1 * u.1.1 := fun u => by
          have hu_preK := u.1.2
          obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective u.1.1
          have hxK : (QuotientGroup.mk x : H) ∈ K := by
            rcases hu_preK with ⟨k, hk, heq⟩
            have h1 : (QuotientGroup.mk x : H) = k := by
              change eXbarV_H (QuotientGroup.mk' V (QuotientGroup.mk x : Xbar)) = k
              rw [hx, ← heq]; exact eXbarV_H.apply_symm_apply k
            exact h1 ▸ hk
          have hconj := hv x hxK
          rw [hx] at hconj
          calc u.1.1 * v.1 = (u.1.1 * v.1 * u.1.1⁻¹) * u.1.1 := by group
            _ = v.1 * u.1.1 := by rw [hconj]
        -- Ktilde is isomorphic to K (hence noncyclic!) via projection to K.
        let projK : Ktilde →* K :=
          { toFun := fun u => ⟨eXbarV_H (QuotientGroup.mk u.1.1), by
              rcases u.1.2 with ⟨k, hk, heq⟩
              have h1 : eXbarV_H (QuotientGroup.mk u.1.1) = k := by
                change eXbarV_H (QuotientGroup.mk' V u.1.1) = k
                rw [← heq]; exact eXbarV_H.apply_symm_apply k
              exact h1 ▸ hk⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun a b => Subtype.ext (by simp) }
        have hprojK_inj : Function.Injective projK := by
          rw [injective_iff_map_eq_one]; intro u hu
          have huV : u.1.1 ∈ V := (QuotientGroup.eq_one_iff u.1.1).mp
            (eXbarV_H.injective ((congr_arg Subtype.val hu).trans (map_one eXbarV_H).symm))
          have hu3 : u.1.1 ^ 3 = 1 := congr_arg Subtype.val (hV_exp ⟨u.1.1, huV⟩)
          have hu3' : u ^ 3 = 1 := Subtype.ext (Subtype.ext hu3)
          obtain ⟨r, hr⟩ := Ktilde.isPGroup'.exists_orderOf_eq_pow u
          have hdvd : 2 ^ r ∣ 3 := hr ▸ orderOf_dvd_of_pow_eq_one hu3'
          have hr0 : r = 0 := by
            by_contra hne
            have h2dvd3 : 2 ∣ 3 := (dvd_pow_self 2 hne).trans hdvd
            omega
          rw [hr0, pow_zero] at hr; exact orderOf_eq_one_iff.mp hr
        have hprojK_bij := bijective_of_injective_of_card_eq hprojK_inj (hKt_card.trans hK_card8.symm)
        have hKt_nc : ¬ IsCyclic Ktilde := fun hcyc => hKnc (isCyclic_of_surjective projK hprojK_bij.2)
        -- Embed Ktilde as a 2-subgroup of centralizer {v.1} in Xbar!
        let C := Subgroup.centralizer ({v.1} : Set Xbar)
        let embC : Ktilde →* C :=
          { toFun := fun u => ⟨u.1.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
              rw [Set.mem_singleton_iff] at hw; subst hw; exact (hKt_comm u).symm⟩
            map_one' := Subtype.ext rfl
            map_mul' := fun _ _ => Subtype.ext rfl }
        have hembC_inj : Function.Injective embC := fun a b h =>
          Subtype.ext (Subtype.ext (congr_arg (Subtype.val : C → Xbar) h))
        have hImg_p : IsPGroup 2 embC.range :=
          Ktilde.isPGroup'.of_surjective embC.rangeRestrict embC.rangeRestrict_surjective
        obtain ⟨Q2, hQ2⟩ := hImg_p.exists_le_sylow
        have hloc2 : HasLocalConditionF Xbar 2 := hasConditionF_tfae_proved.1.mp hFXbar 2 Nat.prime_two (by
          have hd8 : 8 ∣ Nat.card preK := by rw [hpreK_card]; exact dvd_mul_left 8 _
          exact (by decide : 2 ∣ 8).trans (hd8.trans (Subgroup.card_subgroup_dvd_card preK)))
        have hv_ne1' : v.1 ≠ 1 := fun h => hv_ne1 (Subtype.ext h)
        have hv_cop2 : Nat.Coprime (orderOf v.1) 2 := by
          have ho3 : orderOf v.1 = 3 := orderOf_eq_prime (congr_arg Subtype.val (hV_exp v)) hv_ne1'
          rw [ho3]; decide
        have hQ2_cyc : IsCyclic Q2 := hloc2 v.1 hv_ne1' hv_cop2 Q2
        -- Since Ktilde embeds into Q2, Ktilde is cyclic — contradiction!
        have hKt_cyc : IsCyclic Ktilde := by
          let f : Ktilde →* Q2 :=
            { toFun := fun u => ⟨embC u, hQ2 ⟨u, rfl⟩⟩
              map_one' := Subtype.ext (map_one embC)
              map_mul' := fun a b => Subtype.ext (map_mul embC a b) }
          have hf_inj : Function.Injective f := fun a b h => hembC_inj (congr_arg Subtype.val h)
          let eImg : Ktilde ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
            ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
          exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective
        exact hKt_nc hKt_cyc
      -- Now Lemma 3.2(4) says every H-orbit on LinearChar V \ {1} has size s with 3^(d-1) - 1 ≤ s and s ∣ 48!
      have hK_cop3 : Nat.Coprime (Nat.card K) 3 := by rw [hK_card8]; decide
      have hOrbitLB := (hSplit K hK_norm hK_ne_bot hK_cop3 hCVK).2
      -- Define MulAction H (LinearChar V) and verify orbit sizes divide |H| ∣ 48 and are ≥ 3^(d-1) - 1!
      let : MulAction H (LinearChar V) :=
        { smul := fun h μ => μ.comp (actH h⁻¹).toMonoidHom
          one_smul := fun μ => MonoidHom.ext fun v => by
            change μ ((actH 1⁻¹) v) = μ v; rw [inv_one, map_one, MulAut.one_apply]
          mul_smul := fun h₁ h₂ μ => MonoidHom.ext fun v => by
            change μ ((actH (h₁ * h₂)⁻¹) v) = μ ((actH h₂⁻¹) ((actH h₁⁻¹) v))
            rw [mul_inv_rev, map_mul, MulAut.mul_apply] }
      have horb_eq : ∀ μ : LinearChar V,
          Nat.card (MulAction.orbit H μ) =
            Nat.card {μ' : LinearChar V // ∃ g : Xbar,
              (fun v : V => μ ⟨g * v.1 * g⁻¹, by
                rcases v.2 with ⟨n, hn, hv⟩
                induction g using QuotientGroup.induction_on with
                | H x => exact ⟨x * n * x⁻¹, (corePSubgroup_normal X 3).conj_mem n hn x, by rw [← hv]; rfl⟩⟩) = μ'} := fun μ => by
        refine Nat.card_congr
          { toFun := fun ⟨μ', hμ'⟩ => ⟨μ', by
              rcases hμ' with ⟨h, rfl⟩
              obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective h⁻¹
              refine ⟨QuotientGroup.mk x, funext fun v => ?_⟩
              change μ ⟨(QuotientGroup.mk x : Xbar) * v.1 * (QuotientGroup.mk x : Xbar)⁻¹, _⟩ = μ ((actH h⁻¹) v)
              rw [← hx]; congr 1; exact Subtype.ext (hactH_mk x v).symm⟩
            invFun := fun ⟨μ', hμ'⟩ => ⟨μ', by
              rcases hμ' with ⟨g, hg⟩
              induction g using QuotientGroup.induction_on with
              | H x =>
                refine ⟨(QuotientGroup.mk x : H)⁻¹, MonoidHom.ext fun v => ?_⟩
                rw [← hg]; change μ ((actH ((QuotientGroup.mk x : H)⁻¹)⁻¹) v) = _
                rw [inv_inv]; congr 1; exact Subtype.ext (hactH_mk x v)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have horb_dvd48 : ∀ μ : LinearChar V, Nat.card (MulAction.orbit H μ) ∣ 48 := fun μ => by
        have hdvdH : Nat.card (MulAction.orbit H μ) ∣ Nat.card H := by
          rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H μ)]
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer H μ)
          exact ⟨Nat.card (MulAction.stabilizer H μ), h1⟩
        exact hdvdH.trans hH_dvd48
      have hcard_dual : Nat.card (LinearChar V) = 3 ^ d := by
        obtain ⟨eV⟩ := elemAb_iso_fin_34 3 d hV_ab hV_exp hV_card
        let ζ3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
        let ζ3u : ℂˣ := Units.mk0 ζ3 (Complex.exp_ne_zero _)
        have hζ3_3 : ζ3 ^ 3 = 1 := by
          dsimp only [ζ3]; rw [← Complex.exp_nat_mul]; push_cast
          rw [show (3 : ℂ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I by ring]
          exact Complex.exp_two_pi_mul_I
        have hζ3u_3 : ζ3u ^ 3 = 1 := Units.ext (by simpa [ζ3u] using hζ3_3)
        have hζ3_ne1 : ζ3 ≠ 1 := by
          intro h; have hre := congr_arg Complex.re h; dsimp only [ζ3] at hre
          rw [show (2 * ↑Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3 : ℝ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
          have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
            rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
          linarith
        have hζ3u_ne1 : ζ3u ≠ 1 := fun h => hζ3_ne1 (congr_arg Units.val h)
        have hζ3u_ord : orderOf ζ3u = 3 := orderOf_eq_prime hζ3u_3 hζ3u_ne1
        let toChar : (Fin d → ZMod 3) → LinearChar V := fun u =>
          { toFun := fun v => ζ3u ^ (∑ i : Fin d, u i * Multiplicative.toAdd (eV v) i).val
            map_one' := by simp
            map_mul' := fun v₁ v₂ => by
              simp only [map_mul, toAdd_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib, ZMod.val_add, ← pow_add]
              have hmod := Nat.div_add_mod ((∑ i : Fin d, u i * Multiplicative.toAdd (eV v₁) i).val +
                (∑ i : Fin d, u i * Multiplicative.toAdd (eV v₂) i).val) 3
              conv_rhs => rw [← hmod, pow_add, pow_mul, hζ3u_3, one_pow, one_mul] }
        have htoChar_inj : Function.Injective toChar := fun u₁ u₂ h => by
          ext j
          have hv := DFunLike.congr_fun h (eV.symm (Multiplicative.ofAdd (Pi.single j 1)))
          simp only [toChar, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply, toAdd_ofAdd,
            Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv
          have hmod := pow_eq_pow_iff_modEq.mp hv
          rw [hζ3u_ord, Nat.ModEq, Nat.mod_eq_of_lt (u₁ j).val_lt, Nat.mod_eq_of_lt (u₂ j).val_lt] at hmod
          exact ZMod.val_injective 3 hmod
        have htoChar_surj : Function.Surjective toChar := fun μ => by
          have hcube : ∀ v : V, (μ v) ^ 3 = 1 := fun v => by rw [← map_pow, hV_exp v, map_one]
          have hpow_ex : ∀ c : ℂˣ, c ^ 3 = 1 → ∃ k : ZMod 3, c = ζ3u ^ k.val := fun c hc => by
            have hcc : (c : ℂ) ^ 3 = 1 := congr_arg Units.val hc
            have hfact : ((c : ℂ) - 1) * ((c : ℂ) - ζ3) * ((c : ℂ) - ζ3 ^ 2) = 0 := by
              have hsum : 1 + ζ3 + ζ3 ^ 2 = 0 := by
                have h1 : (ζ3 - 1) * (1 + ζ3 + ζ3 ^ 2) = ζ3 ^ 3 - 1 := by ring
                rw [hζ3_3, sub_self] at h1
                exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hζ3_ne1)
              calc ((c : ℂ) - 1) * ((c : ℂ) - ζ3) * ((c : ℂ) - ζ3 ^ 2)
                  = (c : ℂ) ^ 3 - 1 - (1 + ζ3 + ζ3 ^ 2) * (c : ℂ) ^ 2 + (ζ3 + ζ3 ^ 2 + ζ3 ^ 3) * (c : ℂ) + (1 - ζ3 ^ 3) := by ring
                _ = 0 := by rw [hcc, hζ3_3, hsum]; linear_combination (c : ℂ) * hsum
            rcases mul_eq_zero.mp hfact with h12 | h3
            · rcases mul_eq_zero.mp h12 with h1 | h2
              · exact ⟨0, Units.ext (by simp [sub_eq_zero.mp h1])⟩
              · exact ⟨1, Units.ext (by rw [sub_eq_zero.mp h2, zmod3_val_one]; simp [ζ3u])⟩
            · exact ⟨2, Units.ext (by rw [sub_eq_zero.mp h3, zmod3_val_two]; simp [ζ3u])⟩
          let u : Fin d → ZMod 3 := fun i => (hpow_ex (μ (eV.symm (Multiplicative.ofAdd (Pi.single i 1)))) (hcube _)).choose
          refine ⟨u, ?_⟩; apply MonoidHom.ext; intro v
          let : CommGroup V := { (inferInstance : Group V) with mul_comm := hV_ab.is_comm.comm }
          have hv_decomp : v = ∏ i : Fin d, (eV.symm (Multiplicative.ofAdd (Pi.single i (1 : ZMod 3)))) ^ (Multiplicative.toAdd (eV v) i).val := by
            apply eV.injective; rw [map_prod]; apply Multiplicative.toAdd.injective
            rw [toAdd_prod]; ext j; rw [Finset.sum_apply]
            have hterm' : ∀ i : Fin d,
                Multiplicative.toAdd (eV ((eV.symm (Multiplicative.ofAdd (Pi.single i (1 : ZMod 3)))) ^ (Multiplicative.toAdd (eV v) i).val)) j =
                if j = i then Multiplicative.toAdd (eV v) i else 0 := fun i => by
              rw [map_pow, toAdd_pow, MulEquiv.apply_symm_apply, toAdd_ofAdd, Pi.smul_apply, Pi.single_apply]
              split_ifs <;> simp [nsmul_eq_mul]
            simp_rw [hterm']
            rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ j) h)]
          conv_rhs => rw [hv_decomp, map_prod]
          simp only [map_pow, toChar, MonoidHom.coe_mk, OneHom.coe_mk]
          have hterm : ∀ i : Fin d, μ (eV.symm (Multiplicative.ofAdd (Pi.single i 1))) ^ (Multiplicative.toAdd (eV v) i).val =
              ζ3u ^ ((u i).val * (Multiplicative.toAdd (eV v) i).val) := fun i => by
            rw [(hpow_ex _ (hcube _)).choose_spec, ← pow_mul]
          simp_rw [hterm]
          rw [Finset.prod_pow_eq_pow_sum]
          have hmod_eq : (∑ i : Fin d, u i * Multiplicative.toAdd (eV v) i).val ≡
              ∑ i : Fin d, (u i).val * (Multiplicative.toAdd (eV v) i).val [MOD 3] := by
            rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
            push_cast; simp
          exact pow_eq_pow_iff_modEq.mpr (hζ3u_ord.symm ▸ hmod_eq)
        rw [← Nat.card_congr (Equiv.ofBijective toChar ⟨htoChar_inj, htoChar_surj⟩),
          Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      -- Now eliminate d ≥ 5, d = 4, d = 3 via orbit size divisibility!
      by_contra hd_ne2
      have hd_ge3 : 3 ≤ d := by omega
      -- First check d ≥ 5: pick any μ ≠ 1; orbit size ≥ 3^(d-1) - 1 ≥ 80 > 48!
      by_cases hd5 : 5 ≤ d
      · have hnt : Nontrivial (LinearChar V) := Finite.one_lt_card_iff_nontrivial.mp (by
          rw [hcard_dual]; exact lt_of_lt_of_le (by decide : 1 < 3 ^ 5) (Nat.pow_le_pow_right (by decide) hd5))
        obtain ⟨μ, hμ⟩ := exists_ne (1 : LinearChar V)
        have hlb := hOrbitLB μ hμ
        change 3 ^ (d - 1) - 1 ≤ _ at hlb
        rw [← horb_eq μ] at hlb
        have hle48 : Nat.card (MulAction.orbit H μ) ≤ 48 := Nat.le_of_dvd (by decide) (horb_dvd48 μ)
        have h81 : 81 ≤ 3 ^ (d - 1) := (by decide : 81 = 3 ^ 4) ▸ Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · -- d ∈ {3, 4}: partition LinearChar V \ {1} (size 3^d - 1) into H-orbits!
        -- In both cases, every orbit has size divisible by m_div (48 for d=4, 4 for d=3),
        -- hence m_div ∣ (3^d - 1), contradicting 48 ∤ 80 and 4 ∤ 26!
        have hd34 : d = 3 ∨ d = 4 := by omega
        let NZ := {μ : LinearChar V // μ ≠ 1}
        have hNZ_card : Nat.card NZ = 3 ^ d - 1 := by
          let _ : Fintype (LinearChar V) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card]
          have h1 := Fintype.card_subtype_compl (fun μ : LinearChar V => μ = 1)
          rw [Fintype.card_subtype_eq] at h1
          have hc : Fintype.card (LinearChar V) = 3 ^ d := by
            rw [← Nat.card_eq_fintype_card, hcard_dual]
          rw [hc] at h1
          simpa [NZ] using h1
        have hone_smul : ∀ h : H, h • (1 : LinearChar V) = 1 := fun h => MonoidHom.ext fun v => rfl
        let : MulAction H NZ :=
          { smul := fun h μ => ⟨h • μ.1, fun h1 => μ.2 (by
              have := congr_arg (h⁻¹ • ·) h1
              simpa [inv_smul_smul, hone_smul] using this)⟩
            one_smul := fun μ => Subtype.ext (one_smul H μ.1)
            mul_smul := fun h₁ h₂ μ => Subtype.ext (mul_smul h₁ h₂ μ.1) }
        have horb_NZ : ∀ μ : NZ, Nat.card (MulAction.orbit H μ) = Nat.card (MulAction.orbit H μ.1) := fun μ => by
          let e : MulAction.orbit H μ ≃ MulAction.orbit H μ.1 :=
            { toFun := fun ⟨x, hx⟩ => ⟨x.1, by rcases hx with ⟨h, rfl⟩; exact ⟨h, rfl⟩⟩
              invFun := fun ⟨y, hy⟩ => ⟨⟨y, by
                rcases hy with ⟨h, rfl⟩
                intro h1; exact μ.2 (by have := congr_arg (h⁻¹ • ·) h1; simpa [inv_smul_smul, hone_smul] using this)⟩,
                by rcases hy with ⟨h, rfl⟩; exact ⟨h, rfl⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Nat.card_congr e
        have hsum_orbs : ∀ m_div : ℕ, (∀ μ : NZ, m_div ∣ Nat.card (MulAction.orbit H μ.1)) → m_div ∣ (3 ^ d - 1) := by
          intro m_div hdiv
          let _ : Fintype NZ := Fintype.ofFinite NZ
          let _ : Fintype (MulAction.orbitRel.Quotient H NZ) := Fintype.ofFinite _
          rw [← hNZ_card, Nat.card_eq_fintype_card]
          have hsum : Fintype.card NZ = ∑ q : MulAction.orbitRel.Quotient H NZ,
              Fintype.card {x : NZ // Quotient.mk'' x = q} := by
            rw [← Fintype.card_sigma]
            exact Fintype.card_congr
              { toFun := fun x => ⟨Quotient.mk'' x, ⟨x, rfl⟩⟩
                invFun := fun p => p.2.1
                left_inv := fun _ => rfl
                right_inv := fun ⟨q, ⟨x, hx⟩⟩ => by subst hx; rfl }
          rw [hsum]
          apply Finset.dvd_sum; intro q _
          induction q using Quotient.inductionOn' with
          | h μ =>
            have heq : Fintype.card {x : NZ // (Quotient.mk'' x : MulAction.orbitRel.Quotient H NZ) = Quotient.mk'' μ} =
                Nat.card (MulAction.orbit H μ) := by
              rw [Nat.card_eq_fintype_card]
              exact Fintype.card_congr
                { toFun := fun ⟨x, hx⟩ => ⟨x, Quotient.exact' hx⟩
                  invFun := fun ⟨x, hx⟩ => ⟨x, Quotient.sound' hx⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [heq, horb_NZ μ]; exact hdiv μ
        rcases hd34 with hd3 | hd4
        · -- d = 3: every orbit size s ≥ 8 with s ∣ 48 satisfies 4 ∣ s, so 4 ∣ 26!
          have h4_dvd : 4 ∣ (3 ^ d - 1) := hsum_orbs 4 (fun μ => by
            have hlb := hOrbitLB μ.1 μ.2
            change 3 ^ (d - 1) - 1 ≤ _ at hlb
            rw [← horb_eq μ.1, hd3] at hlb
            exact dvd4_of_dvd48_ge8 (by norm_num at hlb; exact hlb) (horb_dvd48 μ.1))
          rw [hd3] at h4_dvd; revert h4_dvd; decide
        · -- d = 4: every orbit size s ≥ 26 with s ∣ 48 equals 48, so 48 ∣ 80!
          have h48_dvd : 48 ∣ (3 ^ d - 1) := hsum_orbs 48 (fun μ => by
            have hlb := hOrbitLB μ.1 μ.2
            change 3 ^ (d - 1) - 1 ≤ _ at hlb
            rw [← horb_eq μ.1, hd4] at hlb
            exact dvd48_of_dvd48_ge26 (by norm_num at hlb; exact hlb) (horb_dvd48 μ.1))
          rw [hd4] at h48_dvd; revert h48_dvd; decide
  exact hd_eq2

/-- **Proposition 3.4** (`p = 3`: unique nonnormal `X = G / O_{3'}(G)` is `AGL_2(3)`, which
satisfies `(R)`; exact signature matching `Rukolaine.Paper.prop_3_4_p_eq_3`). -/
theorem prop_3_4_p_eq_3_proved (G : Type) [Group G] [Finite G]
    (hSolv : Group.IsSolvable G) (hR : HasPropertyR G)
    (P : Sylow 3 (G ⧸ corePPrimeSubgroup G 3))
    (hnn : ¬ (P : Subgroup (G ⧸ corePPrimeSubgroup G 3)).Normal) :
    Nonempty ((G ⧸ corePPrimeSubgroup G 3) ≃* AGL2_3) ∧ HasPropertyR AGL2_3 := by
  refine ⟨?_, hasPropertyR_AGL2_3⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd3 : 3 ∣ Nat.card G := by
    by_contra hndvd
    have hndvdX : ¬ 3 ∣ Nat.card (G ⧸ corePPrimeSubgroup G 3) := fun h =>
      hndvd (h.trans (by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (corePPrimeSubgroup G 3)
        exact ⟨Nat.card (corePPrimeSubgroup G 3), h1⟩))
    have hP_card : Nat.card P = 1 := by
      have h1 := P.card_eq_multiplicity
      change Nat.card P = pPart 3 (Nat.card (G ⧸ corePPrimeSubgroup G 3)) at h1
      rw [h1]; unfold pPart; rw [Nat.factorization_eq_zero_of_not_dvd hndvdX, pow_zero]
    exact hnn ((Subgroup.eq_bot_of_card_eq _ hP_card) ▸ Subgroup.normal_bot)
  have h32 := lem_3_2_coprime_reduction_proved hSolv hR 3 Nat.prime_three hdvd3
  let X := G ⧸ corePPrimeSubgroup G 3
  let N := corePSubgroup X 3
  let H := X ⧸ N
  let ΦN : Subgroup X := (frattini N).map N.subtype
  have hΦN_norm : ΦN.Normal := by
    constructor; intro x hx g; rcases hx with ⟨u, hu, rfl⟩
    let φ : MulAut N :=
      { toFun := fun n => ⟨g * n.1 * g⁻¹, (corePSubgroup_normal X 3).conj_mem n.1 n.2 g⟩
        invFun := fun n => ⟨g⁻¹ * n.1 * g, by simpa [mul_assoc] using (corePSubgroup_normal X 3).conj_mem' n.1 n.2 g⟩
        left_inv := fun n => by ext; simp [mul_assoc]
        right_inv := fun n => by ext; simp [mul_assoc]
        map_mul' := fun a b => by ext; simp [mul_assoc] }
    have hchar : (frattini N).Characteristic := inferInstance
    exact ⟨φ u, (Subgroup.characteristic_iff_map_le.mp hchar φ) ⟨u, hu, rfl⟩, rfl⟩
  let Xbar := X ⧸ ΦN
  let V : Subgroup Xbar := N.map (QuotientGroup.mk' ΦN)
  let d := genRank 3 N
  have hRX : HasPropertyR X := h32.1
  have hO3H : corePSubgroup H 3 = ⊥ := h32.2.2.1
  have hH_faith : ∀ g : X, (∀ n : N, g * n.1 * g⁻¹ * n.1⁻¹ ∈ ΦN) → g ∈ N := h32.2.2.2.1
  have h3_dvd_H : 3 ∣ Nat.card H := (h32.2.2.2.2.2.1 P hnn).1
  have hSplit := h32.2.2.2.2.2.2.1
  have hV_norm : V.Normal := normal_map_mk'_34 ΦN N
  have hN_p : IsPGroup 3 N := isPGroup_corePSubgroup 3
  let πΦ : N →* V :=
    { toFun := fun n => ⟨QuotientGroup.mk' ΦN n.1, ⟨n.1, n.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
  have hπΦ_surj : Function.Surjective πΦ := by rintro ⟨v, n, hn, rfl⟩; exact ⟨⟨n, hn⟩, rfl⟩
  have hπΦ_ker : πΦ.ker = frattini N := by
    ext ⟨n, hn⟩; rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change (QuotientGroup.mk n : Xbar) = 1 ↔ (⟨n, hn⟩ : N) ∈ frattini N
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨u, hu, heq⟩; exact (Subtype.ext heq : u = ⟨n, hn⟩) ▸ hu
    · intro h; exact ⟨⟨n, hn⟩, h, rfl⟩
  let eVN : (N ⧸ frattini N) ≃* V :=
    (QuotientGroup.quotientMulEquivOfEq hπΦ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective πΦ hπΦ_surj)
  have hV_ab : IsMulCommutative V := by
    have hcomm_q : IsMulCommutative (N ⧸ frattini N) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (commutator_le_frattini_34 hN_p)
    exact ⟨⟨fun a b => by
      obtain ⟨x, rfl⟩ := eVN.surjective a; obtain ⟨y, rfl⟩ := eVN.surjective b
      rw [← map_mul, ← map_mul, hcomm_q.is_comm.comm x y]⟩⟩
  have hV_exp : ∀ v : V, v ^ 3 = 1 := fun v => by
    obtain ⟨q, rfl⟩ := eVN.surjective v; rw [← map_pow]
    suffices hq : q ^ 3 = 1 by rw [hq, map_one]
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact power_subgroup_le_frattini hN_p (Subgroup.subset_closure ⟨x, rfl⟩)
  have hV_card : Nat.card V = 3 ^ d := by
    rw [← Nat.card_congr eVN.toEquiv]
    obtain ⟨k, hk⟩ := (hN_p.to_quotient (frattini N)).exists_card_eq
    have hdk : d = k := by
      dsimp only [d, genRank]; rw [hk, Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
    rw [hdk, hk]
  let πXV : Xbar →* H :=
    QuotientGroup.lift ΦN (QuotientGroup.mk' N) (fun x hx => by
      rcases hx with ⟨u, _, rfl⟩; exact (QuotientGroup.eq_one_iff u.1).mpr u.2)
  have hπXV_surj : Function.Surjective πXV := fun h => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h; exact ⟨QuotientGroup.mk x, rfl⟩
  have hπXV_ker : πXV.ker = V := by
    ext q; induction q using QuotientGroup.induction_on with
    | H x =>
      change (QuotientGroup.mk x : H) = 1 ↔ (QuotientGroup.mk x : Xbar) ∈ V
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_map]
      constructor
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨n, hn, heq⟩
        have hdiff : n⁻¹ * x ∈ ΦN := QuotientGroup.eq.mp heq
        rcases hdiff with ⟨u, _, hu⟩; change u.1 = n⁻¹ * x at hu
        have : x = n * u.1 := by rw [hu]; group
        rw [this]; exact N.mul_mem hn u.2
  let eXbarV_H : (Xbar ⧸ V) ≃* H :=
    (QuotientGroup.quotientMulEquivOfEq hπXV_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective πXV hπXV_surj)
  have hconj_Xbar_mem : ∀ (g : Xbar) (v : V), g * v.1 * g⁻¹ ∈ V := fun g v => hV_norm.conj_mem v.1 v.2 g
  have hconj_V_triv : ∀ (v₁ v₂ : V), v₁.1 * v₂.1 * v₁.1⁻¹ = v₂.1 := fun v₁ v₂ => by
    have : v₁ * v₂ * v₁⁻¹ = v₂ := by rw [hV_ab.is_comm.comm v₁ v₂]; group
    exact congr_arg Subtype.val this
  let actXbar : Xbar →* MulAut V :=
    { toFun := fun g =>
        { toFun := fun v => ⟨g * v.1 * g⁻¹, hconj_Xbar_mem g v⟩
          invFun := fun v => ⟨g⁻¹ * v.1 * g, by simpa [mul_assoc] using hV_norm.conj_mem' v.1 v.2 g⟩
          left_inv := fun v => Subtype.ext (by group)
          right_inv := fun v => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by
            change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
      map_one' := by ext v; simp
      map_mul' := fun a b => by
        ext v; change (a * b) * v.1 * (a * b)⁻¹ = a * (b * v.1 * b⁻¹) * a⁻¹
        rw [mul_inv_rev]; simp only [mul_assoc] }
  let actH : H →* MulAut V :=
    (QuotientGroup.lift V actXbar (fun x hx => by
      ext v; exact hconj_V_triv ⟨x, hx⟩ v)).comp eXbarV_H.symm.toMonoidHom
  have hactH_mk : ∀ (x : X) (v : V),
      (actH (QuotientGroup.mk x : H) v).1 = (QuotientGroup.mk x : Xbar) * v.1 * (QuotientGroup.mk x : Xbar)⁻¹ := fun x v => by
    have he : eXbarV_H (QuotientGroup.mk (QuotientGroup.mk x : Xbar) : Xbar ⧸ V) = (QuotientGroup.mk x : H) := rfl
    rw [← he]; simp only [actH, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]; rfl
  have hactH_inj : Function.Injective actH := by
    rw [injective_iff_map_eq_one]; intro h hh
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h
    rw [QuotientGroup.eq_one_iff]
    apply hH_faith x; intro n
    have h1 := congr_arg Subtype.val (MulEquiv.congr_fun hh ⟨QuotientGroup.mk n.1, ⟨n.1, n.2, rfl⟩⟩)
    rw [hactH_mk] at h1
    change (QuotientGroup.mk (x * n.1 * x⁻¹) : Xbar) = QuotientGroup.mk n.1 at h1
    have h2 : (QuotientGroup.mk (x * n.1 * x⁻¹ * n.1⁻¹) : Xbar) = 1 := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff _).mp h2
  have hd_eq2 : d = 2 := prop34_rank_eq_two G hSolv hR P hnn
  -- Now d = 2! Identify V ≃* Multiplicative (Fin 2 → ZMod 3), embed H ↪ GL_2(3), prove H ≃* GL_2(3)!
  rw [hd_eq2] at hV_card
  obtain ⟨eV⟩ := elemAb_iso_fin_34 3 2 hV_ab hV_exp hV_card
  -- Build the injective homomorphism ρ : H →* GL_2(3) from actH and eV!
  let toLinH (h : H) : (Fin 2 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) :=
    { toFun := fun x => Multiplicative.toAdd (eV (actH h (eV.symm (Multiplicative.ofAdd x))))
      map_add' := fun x y => by simp [ofAdd_add]
      map_smul' := fun c x => by rcases zmod3_cases_34 c with rfl | rfl | rfl <;> simp }
  let toGL (h : H) : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    ⟨LinearMap.toMatrix' (toLinH h), LinearMap.toMatrix' (toLinH h⁻¹),
      by rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]; congr 1; apply LinearMap.ext; intro x
         change Multiplicative.toAdd (eV (actH h (eV.symm (eV (actH h⁻¹ (eV.symm (Multiplicative.ofAdd x))))))) = x
         rw [eV.symm_apply_apply, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; simp,
      by rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]; congr 1; apply LinearMap.ext; intro x
         change Multiplicative.toAdd (eV (actH h⁻¹ (eV.symm (eV (actH h (eV.symm (Multiplicative.ofAdd x))))))) = x
         rw [eV.symm_apply_apply, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; simp⟩
  let ρ : H →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    { toFun := toGL
      map_one' := Units.ext (by
        change LinearMap.toMatrix' (toLinH 1) = 1; rw [← LinearMap.toMatrix'_id]; congr 1
        apply LinearMap.ext; intro x
        change Multiplicative.toAdd (eV (actH 1 (eV.symm (Multiplicative.ofAdd x)))) = x; simp)
      map_mul' := fun h₁ h₂ => Units.ext (by
        change LinearMap.toMatrix' (toLinH (h₁ * h₂)) = LinearMap.toMatrix' (toLinH h₁) * LinearMap.toMatrix' (toLinH h₂)
        rw [← LinearMap.toMatrix'_comp]; congr 1; apply LinearMap.ext; intro x
        change Multiplicative.toAdd (eV (actH (h₁ * h₂) (eV.symm (Multiplicative.ofAdd x)))) =
          Multiplicative.toAdd (eV (actH h₁ (eV.symm (Multiplicative.ofAdd (Multiplicative.toAdd (eV (actH h₂ (eV.symm (Multiplicative.ofAdd x)))))))))
        rw [ofAdd_toAdd, eV.symm_apply_apply, map_mul, MulAut.mul_apply]) }
  have hρ_action : ∀ (h : H) (v : V), eV (actH h v) = gl2VecAction 3 (ρ h) (eV v) := fun h v => by
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd (eV (actH h v)) = (toGL h).1.mulVec (Multiplicative.toAdd (eV v))
    dsimp only [toGL]
    rw [LinearMap.toMatrix'_mulVec]
    simp [toLinH]
  have hρ_inj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]; intro h hh
    apply hactH_inj; apply MulEquiv.ext; intro v
    apply eV.injective
    rw [hρ_action, hh, map_one, map_one, MulAut.one_apply, MulAut.one_apply]
  let S := ρ.range
  let eHS : H ≃* S := MulEquiv.ofBijective ρ.rangeRestrict
    ⟨fun a b h => hρ_inj (congr_arg Subtype.val h), ρ.rangeRestrict_surjective⟩
  have hS_3 : 3 ∣ Nat.card S := (Nat.card_congr eHS.toEquiv) ▸ h3_dvd_H
  have hS_O3 : corePSubgroup S 3 = ⊥ := by
    rw [eq_bot_iff]; intro s hs
    have hK_p : IsPGroup 3 ((corePSubgroup S 3).comap eHS.toMonoidHom) := by
      have eK : ((corePSubgroup S 3).comap eHS.toMonoidHom) ≃* corePSubgroup S 3 :=
        { toFun := fun x => ⟨eHS x.1, x.2⟩
          invFun := fun y => ⟨eHS.symm y.1, by simp [y.2]⟩
          left_inv := fun x => Subtype.ext (eHS.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (eHS.apply_symm_apply y.1)
          map_mul' := fun a b => Subtype.ext (map_mul eHS a.1 b.1) }
      exact (isPGroup_corePSubgroup 3).of_injective eK.toMonoidHom eK.injective
    have hK_norm : ((corePSubgroup S 3).comap eHS.toMonoidHom).Normal :=
      (corePSubgroup_normal S 3).comap eHS.toMonoidHom
    have hle : (corePSubgroup S 3).comap eHS.toMonoidHom ≤ ⊥ :=
      (le_corePSubgroup hK_norm hK_p).trans (le_of_eq hO3H)
    have hmem : eHS.symm s ∈ (⊥ : Subgroup H) := hle (by simpa using hs)
    rw [Subgroup.mem_bot] at hmem
    have : s = eHS 1 := by rw [← hmem, eHS.apply_symm_apply]
    simpa using this
  -- Apply gl2_3_subgroup_card_24_or_48! Rule out |S| = 24 via lem_2_5_small_support_proved (2)!
  have hS_card48 : Nat.card S = 48 := by
    rcases gl2_3_subgroup_card_24_or_48 S hS_3 hS_O3 with h48 | ⟨_, φS, hφS_surj⟩
    · exact h48
    · exfalso
      -- P : Sylow 3 X is noncyclic (since N is noncyclic of rank d = 2, or since P is nonnormal in X and
      -- cyclic Sylow 3 would contradict N ≤ P cyclic -> 3 ∤ |H| by lem_3_2!).
      have hP_nc : ¬ IsCyclic P := fun hP_cyc => by
        have hN_le_P : N ≤ (P : Subgroup X) := hN_p.le_sylow_of_normal P
        have hN_cyc : IsCyclic N := isCyclic_of_le_34 hN_le_P hP_cyc
        exact h32.2.2.2.2.1 hN_cyc h3_dvd_H
      have hloc3 : HasLocalPropertyR X 3 :=
        (lem_2_1_basics_proved.2.2.mp hRX) 3 Nat.prime_three (by
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
          exact h3_dvd_H.trans ⟨Nat.card N, h1⟩)
      let φX : X →* Multiplicative (ZMod 3) := φS.comp (eHS.toMonoidHom.comp (QuotientGroup.mk' N))
      have hφX_surj : Function.Surjective φX :=
        hφS_surj.comp (eHS.surjective.comp (QuotientGroup.mk'_surjective N))
      have h32_eq := (lem_2_5_small_support_proved 3 Nat.prime_three P hP_nc hloc3).2.2 ⟨φX, hφX_surj⟩
      omega
  -- Therefore ρ : H ≃* GL_2(3) is an isomorphism!
  have hρ_bij : Function.Bijective ρ :=
    bijective_of_injective_of_card_eq hρ_inj (by rw [Nat.card_congr eHS.toEquiv, hS_card48, card_GL2_3])
  let eHGL : H ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) := MulEquiv.ofBijective ρ hρ_bij
  -- Now split Xbar = V ⋊ L using the central involution z := eHGL.symm (-1) ∈ Z(H)!
  let zH : H := eHGL.symm (-1)
  let Z2 : Subgroup H := Subgroup.zpowers zH
  have hzH_sq : zH ^ 2 = 1 := eHGL.injective (by simp [zH])
  have hzH_ne1 : zH ≠ 1 := fun h => by
    have h1 : (-1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 1 := by
      have := congr_arg eHGL h
      rwa [show eHGL zH = -1 from eHGL.apply_symm_apply (-1), map_one] at this
    have hM : (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 1 := by
      have := congr_arg Units.val h1
      simpa using this
    have h00 : (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0 :=
      congr_arg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) => M 0 0) hM
    simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
    exact two_ne_zero_zmod3 (by linear_combination -h00)
  have hZ2_norm : Z2.Normal := by
    have hz_cent : ∀ h : H, h * zH * h⁻¹ = zH := fun h => eHGL.injective (by
      rw [map_mul, map_mul, map_inv, show eHGL zH = -1 from eHGL.apply_symm_apply (-1),
        mul_neg, mul_one, neg_mul, mul_inv_cancel])
    constructor; intro x hx h
    rcases hx with ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    change zH ^ k = h * zH ^ k * h⁻¹
    rw [← conj_zpow, hz_cent]
  have hZ2_ne_bot : Z2 ≠ ⊥ := fun hb => hzH_ne1 (by
    have : zH ∈ Z2 := Subgroup.mem_zpowers zH
    rw [hb, Subgroup.mem_bot] at this; exact this)
  have hZ2_cop3 : Nat.Coprime (Nat.card Z2) 3 := by
    have hord : orderOf zH = 2 := orderOf_eq_prime hzH_sq hzH_ne1
    rw [Nat.card_zpowers, hord]; decide
  have hZ2_fix0 : ∀ v : V, (∀ g : X, (QuotientGroup.mk g : H) ∈ Z2 →
      (QuotientGroup.mk g : Xbar) * v.1 * (QuotientGroup.mk g : Xbar)⁻¹ = v.1) → v = 1 := fun v hv => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective zH
    have h1 := hv g (hg.symm ▸ Subgroup.mem_zpowers zH)
    have h2 : actH zH v = v := Subtype.ext (by rw [← hg, hactH_mk]; exact h1)
    have h3 : gl2VecAction 3 (-1) (eV v) = eV v := by
      have := congr_arg eV h2; rw [hρ_action] at this
      change gl2VecAction 3 (eHGL zH) (eV v) = eV v at this
      rwa [show eHGL zH = -1 from eHGL.apply_symm_apply (-1)] at this
    apply eV.injective; apply Multiplicative.toAdd.injective; ext i
    have h4' : - Multiplicative.toAdd (eV v) i = Multiplicative.toAdd (eV v) i := by
      have h4 := congr_fun (congr_arg Multiplicative.toAdd h3) i
      change ((-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).mulVec (Multiplicative.toAdd (eV v))) i = _ at h4
      simpa [Matrix.neg_mulVec, Matrix.one_mulVec] using h4
    rw [map_one, toAdd_one, Pi.zero_apply]
    exact (mul_eq_zero.mp (show (2 : ZMod 3) * Multiplicative.toAdd (eV v) i = 0 by linear_combination -h4')).resolve_left two_ne_zero_zmod3
  obtain ⟨L, hVL_bot, hVL_top⟩ := (hSplit Z2 hZ2_norm hZ2_ne_bot hZ2_cop3 hZ2_fix0).1
  -- Build the isomorphism eXbar : Xbar ≃* AGL2_3!
  let πL : L →* H := (eXbarV_H.toMonoidHom.comp (QuotientGroup.mk' V)).comp L.subtype
  have hπL_inj : Function.Injective πL := by
    rw [injective_iff_map_eq_one]; intro l hl
    have hlV : l.1 ∈ V := (QuotientGroup.eq_one_iff l.1).mp
      (eXbarV_H.injective (hl.trans (map_one eXbarV_H).symm))
    have hlbot : l.1 ∈ V ⊓ L := ⟨hlV, l.2⟩
    rw [hVL_bot, Subgroup.mem_bot] at hlbot
    exact Subtype.ext hlbot
  have hπL_surj : Function.Surjective πL := fun h => by
    obtain ⟨q, hq⟩ := eXbarV_H.surjective h
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective q
    have hg_mem : g ∈ ((V ⊔ L : Subgroup Xbar) : Set Xbar) := hVL_top ▸ Subgroup.mem_top g
    rw [Subgroup.normal_mul V L] at hg_mem
    rcases Set.mem_mul.mp hg_mem with ⟨v, hv, l, hl, rfl⟩
    refine ⟨⟨l, hl⟩, ?_⟩
    rw [← hq, ← hg]
    change eXbarV_H (QuotientGroup.mk l) = eXbarV_H (QuotientGroup.mk (v * l))
    congr 1; rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff v).mpr hv, one_mul]
  let eL_GL : L ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    (MulEquiv.ofBijective πL ⟨hπL_inj, hπL_surj⟩).trans eHGL
  have heL_act : ∀ (l : L) (v : V),
      eV ⟨l.1 * v.1 * l.1⁻¹, hconj_Xbar_mem l.1 v⟩ = gl2VecAction 3 (eL_GL l) (eV v) := fun l v => by
    have hact_eq : actH (πL l) v = ⟨l.1 * v.1 * l.1⁻¹, hconj_Xbar_mem l.1 v⟩ := by
      obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective l.1
      have hπ : πL l = (QuotientGroup.mk x : H) := by
        change eXbarV_H (QuotientGroup.mk l.1) = _
        rw [← hx]; rfl
      rw [hπ]; exact Subtype.ext (by rw [hactH_mk, hx])
    rw [← hact_eq, hρ_action]; rfl
  let φAGL : AGL2_3 →* Xbar :=
    { toFun := fun p => (eV.symm p.left).1 * (eL_GL.symm p.right).1
      map_one' := by simp
      map_mul' := fun p₁ p₂ => by
        change (eV.symm (p₁.left * gl2VecAction 3 p₁.right p₂.left)).1 *
            (eL_GL.symm (p₁.right * p₂.right)).1 =
          ((eV.symm p₁.left).1 * (eL_GL.symm p₁.right).1) *
            ((eV.symm p₂.left).1 * (eL_GL.symm p₂.right).1)
        have hconj : (eL_GL.symm p₁.right).1 * (eV.symm p₂.left).1 * (eL_GL.symm p₁.right).1⁻¹ =
            (eV.symm (gl2VecAction 3 p₁.right p₂.left)).1 := by
          have h1 := heL_act (eL_GL.symm p₁.right) (eV.symm p₂.left)
          rw [eL_GL.apply_symm_apply, eV.apply_symm_apply] at h1
          exact congr_arg Subtype.val (eV.injective (h1.trans (eV.apply_symm_apply _).symm))
        rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, ← hconj]
        group }
  have hφAGL_inj : Function.Injective φAGL := by
    rw [injective_iff_map_eq_one]; intro p hp
    have h1 : (eV.symm p.left).1 * (eL_GL.symm p.right).1 = 1 := hp
    have h2 : (eV.symm p.left).1 = ((eL_GL.symm p.right).1)⁻¹ := eq_inv_of_mul_eq_one_left h1
    have hmem : (eV.symm p.left).1 ∈ V ⊓ L := ⟨(eV.symm p.left).2, h2 ▸ L.inv_mem (eL_GL.symm p.right).2⟩
    rw [hVL_bot, Subgroup.mem_bot] at hmem
    have hL1 : p.left = 1 := by
      have : eV.symm p.left = 1 := Subtype.ext hmem
      have := congr_arg eV this; simpa using this
    have hR1 : p.right = 1 := by
      rw [hmem, one_mul] at h1
      have : eL_GL.symm p.right = 1 := Subtype.ext h1
      have := congr_arg eL_GL this; simpa using this
    exact SemidirectProduct.ext hL1 hR1
  have hφAGL_surj : Function.Surjective φAGL := fun g => by
    have hg_mem : g ∈ ((V ⊔ L : Subgroup Xbar) : Set Xbar) := hVL_top ▸ Subgroup.mem_top g
    rw [Subgroup.normal_mul V L] at hg_mem
    rcases Set.mem_mul.mp hg_mem with ⟨v, hv, l, hl, rfl⟩
    refine ⟨⟨eV ⟨v, hv⟩, eL_GL ⟨l, hl⟩⟩, ?_⟩
    change (eV.symm (eV ⟨v, hv⟩)).1 * (eL_GL.symm (eL_GL ⟨l, hl⟩)).1 = v * l
    simp
  let eXbar_AGL : Xbar ≃* AGL2_3 := (MulEquiv.ofBijective φAGL ⟨hφAGL_inj, hφAGL_surj⟩).symm
  -- Finally, prove ΦN = ⊥ via lem_2_4_normal_pgroup_cor_proved (else 27 ≤ 9)!
  have hΦN_bot : ΦN = ⊥ := by
    by_contra hΦN_ne
    have hΦN_p : IsPGroup 3 ΦN := (hN_p.to_subgroup (frattini N)).map N.subtype
    have hloc3X : HasLocalPropertyR X 3 :=
      (lem_2_1_basics_proved.2.2.mp hRX) 3 Nat.prime_three (by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        exact h3_dvd_H.trans ⟨Nat.card N, h1⟩)
    have hineq := lem_2_4_normal_pgroup_cor_proved 3 Nat.prime_three hloc3X ΦN hΦN_ne hΦN_p P
    -- P / ΦN_in_P ≃* P.mapSurjective (mk' ΦN), which is a Sylow 3-subgroup of Xbar ≃* AGL2_3,
    -- hence isomorphic to Heis3 3 (order 27, exponent 3)!
    let πP : P →* Xbar := (QuotientGroup.mk' ΦN).comp (P : Subgroup X).subtype
    have hker_πP : πP.ker = ΦN.subgroupOf (P : Subgroup X) := by
      ext ⟨x, hx⟩; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      change (QuotientGroup.mk x : Xbar) = 1 ↔ x ∈ ΦN
      exact QuotientGroup.eq_one_iff x
    let Q3 : Sylow 3 Xbar := P.mapSurjective (QuotientGroup.mk'_surjective ΦN)
    have hQ3_range : (Q3 : Subgroup Xbar) = πP.range := by
      ext q; simp only [Q3, Sylow.coe_mapSurjective, Subgroup.mem_map, πP, MonoidHom.mem_range,
        MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨a, ha, hq⟩ => ⟨a, ha, hq⟩, fun ⟨a, ha, hq⟩ => ⟨a, ha, hq⟩⟩
    let ePQ : (P ⧸ ΦN.subgroupOf (P : Subgroup X)) ≃* Q3 :=
      ((QuotientGroup.quotientMulEquivOfEq hker_πP.symm).trans
        (QuotientGroup.quotientKerEquivRange πP)).trans (MulEquiv.subgroupCongr hQ3_range.symm)
    -- Transfer Q3 across eXbar_AGL to a Sylow 3-subgroup of AGL2_3, which by inSolvableSylowTable_AGL2_3 is Heis3 3!
    let Q3_AGL : Sylow 3 AGL2_3 := Q3.mapSurjective (f := eXbar_AGL.toMonoidHom) eXbar_AGL.surjective
    have hTab := inSolvableSylowTable_AGL2_3 3 Nat.prime_three (by rw [card_AGL2_3]; decide) Q3_AGL
    -- Every Sylow 3-subgroup of AGL2_3 has order 27 and exponent dividing 3!
    have hQ3_AGL_card : Nat.card Q3_AGL = 27 := by
      have h1 := Q3_AGL.card_eq_multiplicity; change Nat.card Q3_AGL = pPart 3 (Nat.card AGL2_3) at h1
      rw [h1, card_AGL2_3, pPart_three_432_34]
    have hQ3_AGL_exp3 : ∀ y : Q3_AGL, y ^ 3 = 1 := by
      rcases hTab with hcyc | ⟨⟨e9⟩, _⟩ | ⟨f, _, ⟨ef⟩, _⟩ | ⟨h32, _⟩ | ⟨_, _, ⟨eHeis⟩, _, _⟩
      · exfalso
        let U : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
          ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, 2], ![0, 1]],
            by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> rfl,
            by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> rfl⟩
        have hU3 : U ^ 3 = 1 := Units.ext (by
          rw [pow_three]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> rfl)
        let a : AGL2_3 := ⟨Multiplicative.ofAdd ![0, 1], 1⟩
        let b : AGL2_3 := ⟨1, U⟩
        have hne_comm : a * b ≠ b * a := fun h => by
          have hL := congr_arg (fun g : AGL2_3 => Multiplicative.toAdd g.left 0) h
          have h1 : Multiplicative.toAdd (a * b).left 0 = (0 : ZMod 3) := by
            change Multiplicative.toAdd (a.left * gl2VecAction 3 a.right b.left) 0 = 0
            simp [a, b]
          have h2 : Multiplicative.toAdd (b * a).left 0 = (1 : ZMod 3) := by
            change Multiplicative.toAdd (b.left * gl2VecAction 3 b.right a.left) 0 = 1
            simp [a, b, U, gl2VecAction, dotProduct, Fin.sum_univ_two]
          rw [h1, h2] at hL; exact zero_ne_one hL
        let T : Subgroup AGL2_3 :=
          { carrier := {g | ∃ x : ZMod 3, g.right = U ^ x.val}
            one_mem' := ⟨0, by simp⟩
            mul_mem' {u v} hu hv := by
              rcases hu with ⟨x, hx⟩; rcases hv with ⟨y, hy⟩
              refine ⟨x + y, ?_⟩
              change u.right * v.right = U ^ (x + y).val
              rw [hx, hy, ZMod.val_add, ← pow_add]
              have hmod := Nat.div_add_mod (x.val + y.val) 3
              conv_lhs => rw [← hmod, pow_add, pow_mul, hU3, one_pow, one_mul]
            inv_mem' {u} hu := by
              rcases hu with ⟨x, hx⟩
              refine ⟨-x, ?_⟩
              change u.right⁻¹ = U ^ (-x).val
              rw [hx]
              symm; apply eq_inv_of_mul_eq_one_right; rw [← pow_add]
              have hmod : (x.val + (-x).val) % 3 = 0 := by rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
              have hdiv := Nat.div_add_mod (x.val + (-x).val) 3
              rw [← hdiv, hmod, add_zero, pow_mul, hU3, one_pow] }
        have hU_ne1 : U ≠ 1 := fun h => by
          have hM : (U.val : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 1 := congr_arg Units.val h
          have h01 := congr_fun (congr_fun hM 0) 1
          simp [U] at h01
        have hT_card : Nat.card T = 27 := by
          let eT : T ≃ (Fin 2 → ZMod 3) × ZMod 3 :=
            { toFun := fun g => (Multiplicative.toAdd g.1.left, g.2.choose)
              invFun := fun p => ⟨⟨Multiplicative.ofAdd p.1, U ^ p.2.val⟩, ⟨p.2, rfl⟩⟩
              left_inv := fun g => Subtype.ext (SemidirectProduct.ext (by simp) g.2.choose_spec.symm)
              right_inv := fun ⟨v, x⟩ => Prod.ext (by simp) (by
                have hspec : U ^ (⟨x, rfl⟩ : ∃ y : ZMod 3, U ^ x.val = U ^ y.val).choose.val = U ^ x.val :=
                  (⟨x, rfl⟩ : ∃ y : ZMod 3, U ^ x.val = U ^ y.val).choose_spec.symm
                have hU_ord : orderOf U = 3 := orderOf_eq_prime hU3 hU_ne1
                have hmod := pow_eq_pow_iff_modEq.mp hspec
                rw [hU_ord, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt x.val_lt] at hmod
                exact ZMod.val_injective 3 hmod) }
          rw [Nat.card_congr eT, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; simp [ZMod.card]
        have hTp : IsPGroup 3 T := IsPGroup.of_card (n := 3) hT_card
        obtain ⟨Q_T, hQT_le⟩ := hTp.exists_le_sylow
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq AGL2_3 Q3_AGL Q_T
        have hQT_cyc : IsCyclic Q_T := by
          let eConj : Q3_AGL ≃* Q_T :=
            { toFun := fun y => ⟨g * y.1 * g⁻¹, by
                rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨y.1, y.2, rfl⟩⟩
              invFun := fun ⟨y0, hy0⟩ => ⟨g⁻¹ * y0 * g, by
                rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hy0
                rcases hy0 with ⟨z, hz, heq⟩
                exact (show g⁻¹ * y0 * g = z by rw [← heq]; simp [MulAut.conj_apply, mul_assoc]) ▸ hz⟩
              left_inv := fun y => Subtype.ext (by group)
              right_inv := fun y => Subtype.ext (by group)
              map_mul' := fun u v => Subtype.ext (by
                change g * (u.1 * v.1) * g⁻¹ = (g * u.1 * g⁻¹) * (g * v.1 * g⁻¹); group) }
          exact isCyclic_of_surjective eConj.toMonoidHom eConj.surjective
        have haT : a ∈ (Q_T : Subgroup AGL2_3) := hQT_le ⟨0, by simp [a]⟩
        have hbT : b ∈ (Q_T : Subgroup AGL2_3) := hQT_le ⟨1, by simp [b, zmod3_val_one]⟩
        have hcomm_ab : (⟨a, haT⟩ : Q_T) * ⟨b, hbT⟩ = ⟨b, hbT⟩ * ⟨a, haT⟩ :=
          hQT_cyc.isMulCommutative.is_comm.comm _ _
        exact hne_comm (congr_arg Subtype.val hcomm_ab)
      · exfalso; have h1 := Nat.card_congr e9.toEquiv; rw [hQ3_AGL_card, Nat.card_eq_fintype_card] at h1
        simp [ZMod.card] at h1
      · intro y; apply ef.injective; rw [map_pow, map_one]; apply Multiplicative.toAdd.injective
        ext i; simp [toAdd_pow, Pi.smul_apply, nsmul_eq_mul, three_eq_zero_zmod3]
      · omega
      · intro y; exact eHeis.injective (by rw [map_pow, map_one]; exact heis3_three_cube (eHeis y))
    let ePQ_AGL : (P ⧸ ΦN.subgroupOf (P : Subgroup X)) ≃* Q3_AGL :=
      ePQ.trans ((Q3 : Subgroup Xbar).equivMapOfInjective eXbar_AGL.toMonoidHom eXbar_AGL.injective)
    have hcard27 : Nat.card (P ⧸ ΦN.subgroupOf (P : Subgroup X)) = 27 :=
      (Nat.card_congr ePQ_AGL.toEquiv).trans hQ3_AGL_card
    have hexp_dvd3 : Monoid.exponent (P ⧸ ΦN.subgroupOf (P : Subgroup X)) ∣ 3 := by
      rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      intro y; exact ePQ_AGL.injective (by rw [map_pow, map_one]; exact hQ3_AGL_exp3 (ePQ_AGL y))
    have hexp_le3 : Monoid.exponent (P ⧸ ΦN.subgroupOf (P : Subgroup X)) ≤ 3 :=
      Nat.le_of_dvd (by decide) hexp_dvd3
    have hsq_le9 : (Monoid.exponent (P ⧸ ΦN.subgroupOf (P : Subgroup X))) ^ 2 ≤ 9 := by nlinarith
    have hineq' : Nat.card (P ⧸ ΦN.subgroupOf (P : Subgroup X)) ≤
        (Monoid.exponent (P ⧸ ΦN.subgroupOf (P : Subgroup X))) ^ 2 := hineq
    rw [hcard27] at hineq'
    omega
  -- ΦN = ⊥ => X ≃* X ⧸ ΦN = Xbar ≃* AGL2_3!
  let eX_Xbar : X ≃* Xbar :=
    (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hΦN_bot.symm)
  exact ⟨eX_Xbar.trans eXbar_AGL⟩

end Rukolaine.Proofs
