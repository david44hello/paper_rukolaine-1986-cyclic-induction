/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Defs.ExternalHypotheses
public import Rukolaine.Proofs.CentralizerInertia
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.ThinAndRadicalBasics
public import Rukolaine.Proofs.F11Frobenius
public import Rukolaine.Proofs.Prop42And43Main
public import Rukolaine.Proofs.PSL2AutBridge
public import Rukolaine.Proofs.Section5Central
public import Rukolaine.Proofs.Section5OddModule
public import Rukolaine.Proofs.Section5Split

/-!
# Section 5.4: Exclusion of Noncentral Minimal Normal Elementary Radicals (Proposition 5.7)

This module proves `prop_5_7_noncentral_elem_proved`:
there is no nonsolvable Rukolaine group `G` with a minimal normal, noncentral, elementary
abelian `r`-subgroup `V ◁ G` such that `H = G ⧸ V` is almost simple.
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical BigOperators

namespace Rukolaine.Proofs

section Section5NoncentralHelpers

private lemma fin2_cases_nc (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_cases_nc (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma pPart_prime_pow_mul_nc {p k m : ℕ} (hp : Nat.Prime p) (hm : ¬ p ∣ m) :
    pPart p (p ^ k * m) = p ^ k := by
  unfold pPart
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0, Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

private lemma zmod2_one_ne_zero_nc : (1 : ZMod 2) ≠ 0 := by decide

private lemma sl2_5_genA_sq_nc : (sl2_5_genA ^ 2).1 = -1 := by
  ext i j; rcases fin2_cases_nc i with rfl | rfl <;> rcases fin2_cases_nc j with rfl | rfl <;> decide

private def upperSL2_nc (K : Type*) [Field K] (a : K) : SL(2, K) :=
  ⟨!![1, a; 0, 1], by rw [Matrix.det_fin_two]; simp⟩

private def upperSL2_hom_nc (K : Type*) [Field K] : Multiplicative K →* PSL(2, K) where
  toFun x := QuotientGroup.mk (upperSL2_nc K (Multiplicative.toAdd x))
  map_one' := by
    have h1 : upperSL2_nc K 0 = 1 := Subtype.ext (by
      change (!![1, (0 : K); 0, 1] : Matrix (Fin 2) (Fin 2) K) = 1
      ext i j; rcases fin2_cases_nc i with rfl | rfl <;> rcases fin2_cases_nc j with rfl | rfl <;> simp)
    change QuotientGroup.mk (upperSL2_nc K (Multiplicative.toAdd (1 : Multiplicative K))) = 1
    rw [toAdd_one, h1]; exact QuotientGroup.mk_one _
  map_mul' a b := by
    change QuotientGroup.mk (upperSL2_nc K (Multiplicative.toAdd (a * b))) =
      QuotientGroup.mk (upperSL2_nc K (Multiplicative.toAdd a)) *
        QuotientGroup.mk (upperSL2_nc K (Multiplicative.toAdd b))
    rw [← QuotientGroup.mk_mul]; congr 1; apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j; rcases fin2_cases_nc i with rfl | rfl <;> rcases fin2_cases_nc j with rfl | rfl <;>
      simp [upperSL2_nc, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma zmod3_add3_nc (x : ZMod 3) : x + x + x = 0 := by fin_cases x <;> decide

private lemma sl3_zmod3_comm_not_center_nc :
    let A : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; decide⟩
    let B : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]], by rw [Matrix.det_fin_three]; decide⟩
    (A * B) * (B * A)⁻¹ ∉ Subgroup.center (SL(3, ZMod 3)) := by
  intro A B hcent
  let E20 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]], by rw [Matrix.det_fin_three]; decide⟩
  let E02 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; decide⟩
  have hE02 : (A * B) * (B * A)⁻¹ = E02 := by
    apply mul_inv_eq_of_eq_mul; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> decide
  have h4 := congr_arg Subtype.val ((Subgroup.mem_center_iff.mp hcent) E20)
  rw [hE02] at h4
  have h00 := congr_fun (congr_fun h4 0) 0
  revert h00; decide

private lemma upperSL2_hom_nc_inj (K : Type*) [Field K] : Function.Injective (upperSL2_hom_nc K) := by
  rw [injective_iff_map_eq_one]; intro x hx
  change QuotientGroup.mk (upperSL2_nc K (Multiplicative.toAdd x)) = 1 at hx
  rw [QuotientGroup.eq_one_iff] at hx
  have hcomm := congr_arg Subtype.val ((Subgroup.mem_center_iff.mp hx)
    (⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩ : SL(2, K)))
  change (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K) * (upperSL2_nc K (Multiplicative.toAdd x)).1 =
    (upperSL2_nc K (Multiplicative.toAdd x)).1 * !![1, 0; 1, 1] at hcomm
  have h00 := congr_fun (congr_fun hcomm 0) 0
  simp [upperSL2_nc, Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact Multiplicative.toAdd.injective (by simpa using h00)

private lemma card_F11SqSL2_5_nc : Nat.card F11SqSL2_5 = 14520 := by
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  let eP : F11SqSL2_5 ≃ (Fin 2 → ZMod 11) × SL2_5_in_SL2_11 :=
    { toFun := fun x => (Multiplicative.toAdd x.left, x.right),
      invFun := fun p => ⟨Multiplicative.ofAdd p.1, p.2⟩,
      left_inv := fun _ => SemidirectProduct.ext rfl rfl,
      right_inv := fun _ => Prod.ext rfl rfl }
  rw [Nat.card_congr eP, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
    card_and_free_trans_SL2_5_in_SL2_11.1]; decide

/-- Unified cardinality formula for `PSL(2, K)` over a finite field `K` of characteristic `p`. -/
lemma card_PSL2_field_nc (K : Type*) [Field K] [Finite K] (p : ℕ) [CharP K p] [Fact p.Prime] :
    Nat.card (PSL(2, K)) = Nat.card K * ((Nat.card K) ^ 2 - 1) / Nat.gcd 2 (Nat.card K - 1) := by
  have hp : p.Prime := Fact.out
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  letI : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  by_cases h2 : (2 : K) = 0
  · have hq_even : 2 ∣ Nat.card K := by
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((CharP.cast_eq_zero_iff K p 2).mp (by simpa using h2))
      subst hp2
      have hcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
      rw [Nat.card_zmod] at hcard
      have hpos : 1 ≤ Module.finrank (ZMod 2) K := by
        have : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
        by_contra h0; push Not at h0; have : Module.finrank (ZMod 2) K = 0 := by omega
        rw [this, pow_zero] at hcard; omega
      rw [hcard]; exact dvd_pow_self 2 (by omega)
    have hgcd : Nat.gcd 2 (Nat.card K - 1) = 1 := by
      change Nat.Coprime 2 (Nat.card K - 1)
      rw [Nat.coprime_two_left]; obtain ⟨m, hm⟩ := hq_even
      have hge : 2 ≤ Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      rw [Nat.odd_iff]; omega
    rw [hgcd, Nat.div_one, (card_PSL2_field_even K h2).2]
  · have hq_odd : Odd (Nat.card K) := by
      have hp2 : p ≠ 2 := fun h => h2 (by subst h; simpa using CharP.cast_eq_zero K 2)
      have hcard := Module.natCard_eq_pow_finrank (K := ZMod p) (V := K)
      rw [Nat.card_zmod] at hcard; rw [hcard]
      exact (hp.odd_of_ne_two hp2).pow
    have hgcd : Nat.gcd 2 (Nat.card K - 1) = 2 := Nat.gcd_eq_left (by obtain ⟨m, hm⟩ := hq_odd; omega)
    rw [hgcd]
    have h1 := (card_PSL2_field_odd K h2).1
    omega

private lemma linearChar_mul_star_nc {G : Type*} [Group G] [Finite G] (μ : LinearChar G) (g : G) :
    μ.toFunC g * starRingEnd ℂ (μ.toFunC g) = 1 := by
  have hord : 0 < orderOf g := orderOf_pos g
  have hpow : (μ.toFunC g) ^ orderOf g = 1 := by
    change ((μ g : ℂˣ) : ℂ) ^ orderOf g = 1
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have hnorm : ‖μ.toFunC g‖ = 1 := by
    have hp : ‖μ.toFunC g‖ ^ orderOf g = 1 := by rw [← norm_pow, hpow, norm_one]
    have hnn : 0 ≤ ‖μ.toFunC g‖ := norm_nonneg _
    nlinarith [pow_left_inj₀ hnn zero_le_one hord.ne' |>.mp (hp.trans (one_pow _).symm)]
  have hsq : μ.toFunC g * starRingEnd ℂ (μ.toFunC g) = ((‖μ.toFunC g‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, hnorm]; norm_num

private lemma isIrredChar_of_mem_charRing_of_norm_one_nc {G : Type*} [Group G] [Finite G]
    {χ : G → ℂ} (hχ : χ ∈ charRing G) (hnorm : charInner χ χ = 1) (hpos : 0 < (χ 1).re) :
    IsIrredChar G χ := by
  rw [charRing_eq_closure_isIrredChar] at hχ
  have hex_all : ∀ f ∈ AddSubgroup.closure {φ : G → ℂ | IsIrredChar G φ},
      ∃ (S : Finset (G → ℂ)) (c : (G → ℂ) → ℤ),
        (∀ φ ∈ S, IsIrredChar G φ) ∧ f = ∑ φ ∈ S, (c φ : ℂ) • φ := fun f hf => by
    induction hf using AddSubgroup.closure_induction with
    | mem φ hφ => exact ⟨{φ}, fun _ => 1, fun ψ hψ => by rw [Finset.mem_singleton.mp hψ]; exact hφ, by simp⟩
    | zero => exact ⟨∅, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
    | add f₁ f₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨S₁, c₁, hS₁, rfl⟩; rcases ih₂ with ⟨S₂, c₂, hS₂, rfl⟩
      refine ⟨S₁ ∪ S₂, fun φ => (if φ ∈ S₁ then c₁ φ else 0) + (if φ ∈ S₂ then c₂ φ else 0),
        fun φ hφ => (Finset.mem_union.mp hφ).elim (hS₁ φ) (hS₂ φ), ?_⟩
      ext g; simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left (fun φ _ hφ => by simp [hφ])]
        exact Finset.sum_congr rfl fun φ hφ => by simp [hφ]
      · rw [← Finset.sum_subset Finset.subset_union_right (fun φ _ hφ => by simp [hφ])]
        exact Finset.sum_congr rfl fun φ hφ => by simp [hφ]
    | neg f _ ih =>
      rcases ih with ⟨S, c, hS, rfl⟩
      exact ⟨S, fun φ => -c φ, hS, by ext g; simp [Finset.sum_apply, Finset.sum_neg_distrib]⟩
  rcases hex_all χ hχ with ⟨S, c, hS, hχ_eq⟩
  have hinner : charInner χ χ = ∑ φ ∈ S, ((c φ : ℂ) ^ 2) := by
    rw [hχ_eq]
    have hlinL : ∀ (T : Finset (G → ℂ)) (a : (G → ℂ) → ℂ) (ψ : G → ℂ),
        charInner (∑ φ ∈ T, a φ • φ) ψ = ∑ φ ∈ T, a φ * charInner φ ψ := fun T a ψ => by
      unfold charInner; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun φ _ => ?_
      refine Finset.sum_congr rfl fun g _ => by ring
    have hlinR : ∀ (T : Finset (G → ℂ)) (a : (G → ℂ) → ℂ) (ψ : G → ℂ),
        charInner ψ (∑ φ ∈ T, a φ • φ) = ∑ φ ∈ T, a φ * charInner ψ φ := fun T a ψ => by
      unfold charInner; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun φ _ => ?_
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [hlinL]; refine Finset.sum_congr rfl fun φ hφ => ?_
    rw [hlinR]
    have hsum : ∑ ψ ∈ S, (c ψ : ℂ) * charInner φ ψ = (c φ : ℂ) := by
      trans ∑ ψ ∈ S, (if ψ = φ then (c ψ : ℂ) else 0)
      · refine Finset.sum_congr rfl fun ψ hψ => ?_
        rw [charInner_isIrredChar (hS φ hφ) (hS ψ hψ)]
        by_cases heq : φ = ψ
        · subst heq; simp
        · simp [heq, Ne.symm heq]
      · simp [hφ]
    rw [hsum, sq]
  rw [hinner] at hnorm
  have hsumZ : ∑ φ ∈ S, (c φ) ^ 2 = 1 := by
    exact_mod_cast (show ((∑ φ ∈ S, (c φ) ^ 2 : ℤ) : ℂ) = (1 : ℂ) by simpa using hnorm)
  have hex1 : ∃ φ₀ ∈ S, (c φ₀) ^ 2 = 1 ∧ ∀ ψ ∈ S, ψ ≠ φ₀ → c ψ = 0 := by
    have hne0 : ∃ φ₀ ∈ S, c φ₀ ≠ 0 := by
      by_contra h; push Not at h
      have h0 : ∑ φ ∈ S, (c φ) ^ 2 = 0 := Finset.sum_eq_zero fun φ hφ => by rw [h φ hφ]; ring
      omega
    obtain ⟨φ₀, hφ₀, hc₀⟩ := hne0
    have hge1 : 1 ≤ (c φ₀) ^ 2 := by
      have : c φ₀ ≤ -1 ∨ 1 ≤ c φ₀ := by omega
      rcases this with h | h <;> nlinarith
    have hrest : ∑ ψ ∈ S.erase φ₀, (c ψ) ^ 2 = 0 := by
      have h1 := Finset.add_sum_erase S (fun φ => (c φ) ^ 2) hφ₀
      have hnn : 0 ≤ ∑ ψ ∈ S.erase φ₀, (c ψ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      omega
    have hc1 : (c φ₀) ^ 2 = 1 := by
      have h1 := Finset.add_sum_erase S (fun φ => (c φ) ^ 2) hφ₀
      omega
    refine ⟨φ₀, hφ₀, hc1, fun ψ hψ hne => ?_⟩
    have hsq0 : (c ψ) ^ 2 = 0 := by
      have hmem : ψ ∈ S.erase φ₀ := Finset.mem_erase.mpr ⟨hne, hψ⟩
      have h1 := Finset.add_sum_erase (S.erase φ₀) (fun φ => (c φ) ^ 2) hmem
      have hnn : 0 ≤ ∑ τ ∈ (S.erase φ₀).erase ψ, (c τ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ (c ψ) ^ 2 := sq_nonneg _
      omega
    exact sq_eq_zero_iff.mp hsq0
  obtain ⟨φ₀, hφ₀, hc1, hzero⟩ := hex1
  have hχ_single : χ = (c φ₀ : ℂ) • φ₀ := by
    rw [hχ_eq, ← Finset.add_sum_erase S _ hφ₀]
    have h0 : ∑ ψ ∈ S.erase φ₀, (c ψ : ℂ) • ψ = 0 := Finset.sum_eq_zero fun ψ hψ => by
      rw [hzero ψ (Finset.mem_of_mem_erase hψ) (Finset.ne_of_mem_erase hψ)]; simp
    rw [h0, add_zero]
  rcases sq_eq_one_iff.mp hc1 with h1 | hm1
  · rw [hχ_single, h1]; simpa using hS φ₀ hφ₀
  · exfalso
    have hφ_pos : 0 < (φ₀ 1).re := by
      rcases hS φ₀ hφ₀ with ⟨n, ρ, hρ_irr, hρ_eq⟩
      have hn : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
        subst hn0
        obtain ⟨W₁, W₂, hne⟩ := hρ_irr.exists_pair_ne
        have hW : W₁.toSubmodule = W₂.toSubmodule := by
          ext x
          have hx0 : x = 0 := Subsingleton.elim x 0
          rw [hx0]; simp only [Submodule.zero_mem]
        exact hne (Subrepresentation.ext hW)
      have h1 : φ₀ 1 = (n : ℂ) := by
        rw [hρ_eq]; simp [Representation.character, LinearMap.trace_one, Module.finrank_fin_fun]
      rw [h1]; exact_mod_cast hn
    have hχ1 : (χ 1).re = -(φ₀ 1).re := by rw [hχ_single, hm1]; simp
    linarith

/-- **Clifford Multiplicity-One Extension Lemma**: if `θ : LinearChar V` (`V ◁ G`) extends to
a linear character `θ_ext : LinearChar J` of its inertia group `J = I_G(θ)`, then
`χ := Ind_J^G(θ_ext)` is irreducible and `⟨Ind_V^G(θ), χ⟩_G = 1`. -/
lemma exists_irred_mult_one_of_linear_ext {G : Type*} [Group G] [Finite G]
    (V : Subgroup G) [V.Normal] (θ : LinearChar V)
    (J : Subgroup G)
    (hJ_def : ∀ g : G, g ∈ J ↔ ∀ x : V,
      θ.toFunC ⟨g⁻¹ * x.1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g⟩ = θ.toFunC x)
    (hV_le_J : V ≤ J)
    (θ_ext : LinearChar J)
    (hθ_ext : ∀ v : V, θ_ext ⟨v.1, hV_le_J v.2⟩ = θ v) :
    ∃ χ : G → ℂ, IsIrredChar G χ ∧ charInner (indChar V θ.toFunC) χ = 1 := by
  let χ : G → ℂ := indChar J θ_ext.toFunC
  have hχ_in : χ ∈ charRing G := indChar_mem_charRing J (linearChar_mem_charRing θ_ext)
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype J := Fintype.ofFinite J
  letI : Fintype V := Fintype.ofFinite V
  have hmul_invJ : ∀ a : J, θ_ext.toFunC a * θ_ext.toFunC a⁻¹ = 1 := fun a => by
    change ((θ_ext a : ℂˣ) : ℂ) * ((θ_ext a⁻¹ : ℂˣ) : ℂ) = 1
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hmul_invV : ∀ a : V, θ.toFunC a * θ.toFunC a⁻¹ = 1 := fun a => by
    change ((θ a : ℂˣ) : ℂ) * ((θ a⁻¹ : ℂˣ) : ℂ) = 1
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hχ_norm : charInner χ χ = 1 := by
    rw [charInner_indChar_left J θ_ext.toFunC (charRing_conj hχ_in)]
    unfold charInner resChar χ indChar
    simp only [Subgroup.coe_inv]
    have hswap : (Nat.card J : ℂ)⁻¹ * ∑ j : J, θ_ext.toFunC j * ((Nat.card J : ℂ)⁻¹ *
        ∑ g : G, if h : g⁻¹ * j.1⁻¹ * g ∈ J then θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, h⟩ else 0) =
        (Nat.card J : ℂ)⁻¹ * ∑ g : G, (Nat.card J : ℂ)⁻¹ * ∑ j : J,
          if h : g⁻¹ * j.1⁻¹ * g ∈ J then θ_ext.toFunC j * θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, h⟩ else 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    trans (Nat.card J : ℂ)⁻¹ * ∑ g : G, (Nat.card J : ℂ)⁻¹ * ∑ j : J,
        if h : g⁻¹ * j.1⁻¹ * g ∈ J then θ_ext.toFunC j * θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, h⟩ else 0
    · convert hswap using 2
    have hterm : ∀ g : G, (Nat.card J : ℂ)⁻¹ * ∑ j : J,
        (if h : g⁻¹ * j.1⁻¹ * g ∈ J then θ_ext.toFunC j * θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, h⟩ else 0) =
        if g ∈ J then 1 else 0 := fun g => by
      by_cases hg : g ∈ J
      · rw [if_pos hg]
        have hall : ∀ j : J, g⁻¹ * j.1⁻¹ * g ∈ J := fun j => J.mul_mem (J.mul_mem (J.inv_mem hg) (J.inv_mem j.2)) hg
        have hval : ∀ j : J, θ_ext.toFunC j * θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, hall j⟩ = 1 := fun j => by
          have hconj : (⟨g⁻¹ * j.1⁻¹ * g, hall j⟩ : J) = ⟨g, hg⟩⁻¹ * j⁻¹ * ⟨g, hg⟩ := Subtype.ext rfl
          change ((θ_ext j : ℂˣ) : ℂ) * ((θ_ext _ : ℂˣ) : ℂ) = 1
          rw [hconj, ← Units.val_mul, ← map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
          have : θ_ext j * ((θ_ext ⟨g, hg⟩)⁻¹ * (θ_ext j)⁻¹ * θ_ext ⟨g, hg⟩) = 1 := by
            rw [mul_comm (θ_ext ⟨g, hg⟩)⁻¹ (θ_ext j)⁻¹, mul_assoc (θ_ext j)⁻¹, inv_mul_cancel, mul_one, mul_inv_cancel]
          rw [this, Units.val_one]
        have hsum : ∑ j : J, (if h : g⁻¹ * j.1⁻¹ * g ∈ J then θ_ext.toFunC j * θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, h⟩ else 0) =
            (Nat.card J : ℂ) := by
          trans ∑ _j : J, (1 : ℂ)
          · refine Finset.sum_congr rfl fun j _ => by rw [dif_pos (hall j), hval j]
          · rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
        rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
      · rw [if_neg hg]
        have hVconj : ∀ v : V, g⁻¹ * v.1⁻¹ * g ∈ J := fun v =>
          hV_le_J (by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v.1⁻¹ (V.inv_mem v.2) g)
        have hex_v0 : ∃ v0 : V, θ_ext.toFunC ⟨v0.1, hV_le_J v0.2⟩ *
            θ_ext.toFunC ⟨g⁻¹ * v0.1⁻¹ * g, hVconj v0⟩ ≠ 1 := by
          by_contra hall; push Not at hall
          apply hg; rw [hJ_def]; intro x
          have h1 := hall x
          have hconj_V : g⁻¹ * x.1 * g ∈ V := by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g
          have hinv_eq : (⟨g⁻¹ * x.1⁻¹ * g, hVconj x⟩ : J) = (⟨g⁻¹ * x.1 * g, hV_le_J hconj_V⟩ : J)⁻¹ :=
            Subtype.ext (by change g⁻¹ * x.1⁻¹ * g = (g⁻¹ * x.1 * g)⁻¹; group)
          rw [hinv_eq] at h1
          have hmul := congr_arg (· * θ_ext.toFunC ⟨g⁻¹ * x.1 * g, hV_le_J hconj_V⟩) h1
          rw [mul_assoc, one_mul] at hmul
          have hcancel : θ_ext.toFunC (⟨g⁻¹ * x.1 * g, hV_le_J hconj_V⟩ : J)⁻¹ *
              θ_ext.toFunC ⟨g⁻¹ * x.1 * g, hV_le_J hconj_V⟩ = 1 := by
            rw [mul_comm]; exact hmul_invJ _
          rw [hcancel, mul_one] at hmul
          have hL : θ_ext.toFunC ⟨x.1, hV_le_J x.2⟩ = θ.toFunC x := congr_arg Units.val (hθ_ext x)
          have hR : θ_ext.toFunC ⟨g⁻¹ * x.1 * g, hV_le_J hconj_V⟩ = θ.toFunC ⟨g⁻¹ * x.1 * g, hconj_V⟩ :=
            congr_arg Units.val (hθ_ext ⟨g⁻¹ * x.1 * g, hconj_V⟩)
          rw [hL, hR] at hmul; exact hmul.symm
        obtain ⟨v0, hv0_ne⟩ := hex_v0
        set c : ℂ := θ_ext.toFunC ⟨v0.1, hV_le_J v0.2⟩ * θ_ext.toFunC ⟨g⁻¹ * v0.1⁻¹ * g, hVconj v0⟩
        set S : ℂ := ∑ j : J, if h : g⁻¹ * j.1⁻¹ * g ∈ J then θ_ext.toFunC j * θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, h⟩ else 0
        have hcS : c * S = S := by
          dsimp only [S]
          rw [Finset.mul_sum]
          let e : J ≃ J := Equiv.mulLeft (⟨v0.1, hV_le_J v0.2⟩ : J)
          conv_rhs => rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hmem_iff : g⁻¹ * (e j).1⁻¹ * g ∈ J ↔ g⁻¹ * j.1⁻¹ * g ∈ J := by
            have heq : g⁻¹ * (e j).1⁻¹ * g = (g⁻¹ * j.1⁻¹ * g) * (g⁻¹ * v0.1⁻¹ * g) := by
              change g⁻¹ * (v0.1 * j.1)⁻¹ * g = _; group
            rw [heq]
            have hgv : g⁻¹ * v0.1⁻¹ * g ∈ J := hVconj v0
            exact ⟨fun h => by
              have : g⁻¹ * j.1⁻¹ * g = ((g⁻¹ * j.1⁻¹ * g) * (g⁻¹ * v0.1⁻¹ * g)) * (g⁻¹ * v0.1⁻¹ * g)⁻¹ := by group
              rw [this]; exact J.mul_mem h (J.inv_mem hgv), fun h => J.mul_mem h hgv⟩
          by_cases hj : g⁻¹ * j.1⁻¹ * g ∈ J
          · have hej : g⁻¹ * (e j).1⁻¹ * g ∈ J := hmem_iff.mpr hj
            rw [dif_pos hj, dif_pos hej]
            have hL : θ_ext.toFunC (e j) = θ_ext.toFunC ⟨v0.1, hV_le_J v0.2⟩ * θ_ext.toFunC j := by
              change ((θ_ext (⟨v0.1, hV_le_J v0.2⟩ * j) : ℂˣ) : ℂ) = _
              rw [map_mul, Units.val_mul]; rfl
            have hR : θ_ext.toFunC ⟨g⁻¹ * (e j).1⁻¹ * g, hej⟩ =
                θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, hj⟩ * θ_ext.toFunC ⟨g⁻¹ * v0.1⁻¹ * g, hVconj v0⟩ := by
              have heq : (⟨g⁻¹ * (e j).1⁻¹ * g, hej⟩ : J) =
                  ⟨g⁻¹ * j.1⁻¹ * g, hj⟩ * ⟨g⁻¹ * v0.1⁻¹ * g, hVconj v0⟩ :=
                Subtype.ext (by change g⁻¹ * (v0.1 * j.1)⁻¹ * g = (g⁻¹ * j.1⁻¹ * g) * (g⁻¹ * v0.1⁻¹ * g); group)
              rw [heq]; change ((θ_ext _ : ℂˣ) : ℂ) = _; rw [map_mul, Units.val_mul]; rfl
            rw [hL, hR]; dsimp only [c]; ring
          · have hej : g⁻¹ * (e j).1⁻¹ * g ∉ J := mt hmem_iff.mp hj
            rw [dif_neg hj, dif_neg hej, mul_zero]
        have hS0 : S = 0 := (mul_eq_zero.mp (show (c - 1) * S = 0 by linear_combination hcS)).resolve_left (sub_ne_zero.mpr hv0_ne)
        rw [hS0, mul_zero]
    simp_rw [hterm]
    have hsumJ : ∑ g : G, (if g ∈ J then (1 : ℂ) else 0) = (Nat.card J : ℂ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun g : G => g ∈ J)).card = Nat.card J := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact_mod_cast hcard
    rw [hsumJ, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  have hχ_pos : 0 < (χ 1).re := by
    have h1 : χ 1 = ((Nat.card G : ℂ) / (Nat.card J : ℂ)) := by
      unfold χ indChar
      have hterm : ∀ g : G, (if h : g⁻¹ * (1 : G) * g ∈ J then θ_ext.toFunC ⟨g⁻¹ * 1 * g, h⟩ else 0) = 1 := fun g => by
        have hmem : g⁻¹ * (1 : G) * g ∈ J := by simp
        rw [dif_pos hmem]
        have h1' : (⟨g⁻¹ * (1 : G) * g, hmem⟩ : J) = 1 := Subtype.ext (by simp)
        rw [h1']; change ((θ_ext 1 : ℂˣ) : ℂ) = 1; rw [map_one]; exact Units.val_one
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one, div_eq_inv_mul]
    rw [h1]
    have hG : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hJ : (0 : ℝ) < (Nat.card J : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hre : (((Nat.card G : ℂ) / (Nat.card J : ℂ))).re = (Nat.card G : ℝ) / (Nat.card J : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre]; exact div_pos hG hJ
  have hχ_irr : IsIrredChar G χ := isIrredChar_of_mem_charRing_of_norm_one_nc hχ_in hχ_norm hχ_pos
  have hmult1 : charInner (indChar V θ.toFunC) χ = 1 := by
    rw [charInner_indChar_left V θ.toFunC (charRing_conj hχ_in)]
    unfold charInner resChar χ indChar
    simp only [Subgroup.coe_inv]
    have hVconjV : ∀ (g : G) (v : V), g⁻¹ * v.1⁻¹ * g ∈ V := fun g v => by
      simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v.1⁻¹ (V.inv_mem v.2) g
    have hswap : (Nat.card V : ℂ)⁻¹ * ∑ v : V, θ.toFunC v * ((Nat.card J : ℂ)⁻¹ *
        ∑ g : G, if h : g⁻¹ * v.1⁻¹ * g ∈ J then θ_ext.toFunC ⟨g⁻¹ * v.1⁻¹ * g, h⟩ else 0) =
        (Nat.card J : ℂ)⁻¹ * ∑ g : G, (Nat.card V : ℂ)⁻¹ * ∑ v : V,
          θ.toFunC v * θ.toFunC ⟨g⁻¹ * v.1⁻¹ * g, hVconjV g v⟩ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      refine Finset.sum_congr rfl fun v _ => ?_
      have hgv_V : g⁻¹ * v.1⁻¹ * g ∈ V := hVconjV g v
      have hgv_J : g⁻¹ * v.1⁻¹ * g ∈ J := hV_le_J hgv_V
      rw [dif_pos hgv_J]
      have hv_eq : θ_ext.toFunC ⟨g⁻¹ * v.1⁻¹ * g, hgv_J⟩ = θ.toFunC ⟨g⁻¹ * v.1⁻¹ * g, hgv_V⟩ :=
        congr_arg Units.val (hθ_ext ⟨g⁻¹ * v.1⁻¹ * g, hgv_V⟩)
      rw [hv_eq]; ring
    trans (Nat.card J : ℂ)⁻¹ * ∑ g : G, (Nat.card V : ℂ)⁻¹ * ∑ v : V,
        θ.toFunC v * θ.toFunC ⟨g⁻¹ * v.1⁻¹ * g, hVconjV g v⟩
    · convert hswap using 2
    have hterm : ∀ g : G, (Nat.card V : ℂ)⁻¹ * ∑ v : V,
        θ.toFunC v * θ.toFunC ⟨g⁻¹ * v.1⁻¹ * g, hVconjV g v⟩ =
        if g ∈ J then 1 else 0 := fun g => by
      by_cases hg : g ∈ J
      · rw [if_pos hg]
        have hval : ∀ v : V, θ.toFunC v * θ.toFunC ⟨g⁻¹ * v.1⁻¹ * g, hVconjV g v⟩ = 1 := fun v => by
          have hfix := (hJ_def g).mp hg v⁻¹
          have heq : (⟨g⁻¹ * v.1⁻¹ * g, hVconjV g v⟩ : V) = ⟨g⁻¹ * (v⁻¹).1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance (v⁻¹).1 (v⁻¹).2 g⟩ :=
            Subtype.ext rfl
          rw [heq, hfix]; exact hmul_invV v
        simp_rw [hval, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      · rw [if_neg hg]
        have hex_v0 : ∃ v0 : V, θ.toFunC v0 * θ.toFunC ⟨g⁻¹ * v0.1⁻¹ * g, hVconjV g v0⟩ ≠ 1 := by
          by_contra hall; push Not at hall
          apply hg; rw [hJ_def]; intro x
          have h1 := hall x
          have hconj_V : g⁻¹ * x.1 * g ∈ V := by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g
          have hinv_eq : (⟨g⁻¹ * x.1⁻¹ * g, hVconjV g x⟩ : V) = (⟨g⁻¹ * x.1 * g, hconj_V⟩ : V)⁻¹ :=
            Subtype.ext (by change g⁻¹ * x.1⁻¹ * g = (g⁻¹ * x.1 * g)⁻¹; group)
          rw [hinv_eq] at h1
          have hmul := congr_arg (· * θ.toFunC ⟨g⁻¹ * x.1 * g, hconj_V⟩) h1
          rw [mul_assoc, one_mul] at hmul
          have hcancel : θ.toFunC (⟨g⁻¹ * x.1 * g, hconj_V⟩ : V)⁻¹ * θ.toFunC ⟨g⁻¹ * x.1 * g, hconj_V⟩ = 1 := by
            rw [mul_comm]; exact hmul_invV _
          rw [hcancel, mul_one] at hmul; exact hmul.symm
        obtain ⟨v0, hv0_ne⟩ := hex_v0
        set c : ℂ := θ.toFunC v0 * θ.toFunC ⟨g⁻¹ * v0.1⁻¹ * g, hVconjV g v0⟩
        set S : ℂ := ∑ v : V, θ.toFunC v * θ.toFunC ⟨g⁻¹ * v.1⁻¹ * g, hVconjV g v⟩
        have hcS : c * S = S := by
          dsimp only [S]
          rw [Finset.mul_sum]
          let e : V ≃ V := Equiv.mulLeft v0
          conv_rhs => rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hL : θ.toFunC (e v) = θ.toFunC v0 * θ.toFunC v := by
            change ((θ (v0 * v) : ℂˣ) : ℂ) = _; rw [map_mul, Units.val_mul]; rfl
          have hR : θ.toFunC ⟨g⁻¹ * (e v).1⁻¹ * g, hVconjV g (e v)⟩ =
              θ.toFunC ⟨g⁻¹ * v.1⁻¹ * g, hVconjV g v⟩ * θ.toFunC ⟨g⁻¹ * v0.1⁻¹ * g, hVconjV g v0⟩ := by
            have heq : (⟨g⁻¹ * (e v).1⁻¹ * g, hVconjV g (e v)⟩ : V) =
                ⟨g⁻¹ * v.1⁻¹ * g, hVconjV g v⟩ * ⟨g⁻¹ * v0.1⁻¹ * g, hVconjV g v0⟩ :=
              Subtype.ext (by change g⁻¹ * (v0.1 * v.1)⁻¹ * g = (g⁻¹ * v.1⁻¹ * g) * (g⁻¹ * v0.1⁻¹ * g); group)
            rw [heq]; change ((θ _ : ℂˣ) : ℂ) = _; rw [map_mul, Units.val_mul]; rfl
          rw [hL, hR]; dsimp only [c]; ring
        have hS0 : S = 0 := (mul_eq_zero.mp (show (c - 1) * S = 0 by linear_combination hcS)).resolve_left (sub_ne_zero.mpr hv0_ne)
        rw [hS0, mul_zero]
    simp_rw [hterm]
    have hsumJ : ∑ g : G, (if g ∈ J then (1 : ℂ) else 0) = (Nat.card J : ℂ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun g : G => g ∈ J)).card = Nat.card J := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact_mod_cast hcard
    rw [hsumJ, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  exact ⟨χ, hχ_irr, hmult1⟩

/-- Every nilpotent endomorphism of a `d`-dimensional vector space satisfies `f ^ d = 0`. -/
lemma nilpotent_pow_finrank_eq_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : V →ₗ[F] V) (n : ℕ) (hn : f ^ n = 0) :
    f ^ Module.finrank F V = 0 := by
  set d := Module.finrank F V
  -- Chain K_i := (f ^ i).range is descending: K_{i+1} ≤ K_i
  have hdesc : ∀ i : ℕ, LinearMap.range (f ^ (i + 1)) ≤ LinearMap.range (f ^ i) := fun i => by
    rintro _ ⟨v, rfl⟩
    exact ⟨f v, by rw [pow_succ, Module.End.mul_apply]⟩
  have hstab : ∀ i : ℕ, LinearMap.range (f ^ (i + 1)) = LinearMap.range (f ^ i) →
      ∀ j : ℕ, LinearMap.range (f ^ (i + j)) = LinearMap.range (f ^ i) := fun i hi j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc]
      apply le_antisymm
      · exact (hdesc (i + j)).trans (le_of_eq ih)
      · rw [← ih]
        intro y hy
        have hy_i : y ∈ LinearMap.range (f ^ i) := ih ▸ hy
        rw [← hi] at hy_i
        -- Wait: f^{i+1} V = f^i V ⇒ f (f^i V) = f^i V, so f^{i+j+1} V = f^{i+j} V!
        have hstep : ∀ k : ℕ, LinearMap.range (f ^ (k + 1)) = Submodule.map f (LinearMap.range (f ^ k)) := fun k => by
          ext z; simp only [LinearMap.mem_range, Submodule.mem_map]
          constructor
          · rintro ⟨v, rfl⟩; exact ⟨(f ^ k) v, ⟨v, rfl⟩, by rw [pow_succ', Module.End.mul_apply]⟩
          · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, by rw [pow_succ', Module.End.mul_apply]⟩
        rw [hstep (i + j), ih, ← hstep i, hi]; exact ih ▸ hy
  by_cases hex : ∃ i < d, LinearMap.range (f ^ (i + 1)) = LinearMap.range (f ^ i)
  · obtain ⟨i, hi_lt, hi_eq⟩ := hex
    have h0 : LinearMap.range (f ^ i) = ⊥ := by
      have h1 := hstab i hi_eq n
      have h2 : f ^ (i + n) = 0 := by rw [pow_add, hn, mul_zero]
      rw [h2, LinearMap.range_zero] at h1
      exact h1.symm
    have hd_le : LinearMap.range (f ^ d) ≤ LinearMap.range (f ^ i) := by
      have : ∀ k : ℕ, LinearMap.range (f ^ (i + k)) ≤ LinearMap.range (f ^ i) := fun k => by
        induction k with
        | zero => exact le_rfl
        | succ k ih => rw [← Nat.add_assoc]; exact (hdesc (i + k)).trans ih
      have heq : i + (d - i) = d := by omega
      rw [← heq]; exact this (d - i)
    rw [h0, le_bot_iff, LinearMap.range_eq_bot] at hd_le
    exact hd_le
  · push Not at hex
    have hstrict : ∀ i ≤ d, Module.finrank F (LinearMap.range (f ^ i)) ≤ d - i := fun i => by
      induction i with
      | zero => intro _; simpa [d] using Submodule.finrank_le (LinearMap.range (f ^ 0))
      | succ i ih =>
        intro hi
        have hlt : LinearMap.range (f ^ (i + 1)) < LinearMap.range (f ^ i) :=
          lt_of_le_of_ne (hdesc i) (hex i (by omega))
        have hfr_lt : Module.finrank F (LinearMap.range (f ^ (i + 1))) <
            Module.finrank F (LinearMap.range (f ^ i)) := Submodule.finrank_lt_finrank_of_lt hlt
        have hih := ih (by omega)
        omega
    have hd0 : Module.finrank F (LinearMap.range (f ^ d)) = 0 := by
      have := hstrict d le_rfl; omega
    exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hd0)

/-- Over `ZMod 2`, any `2`-element `g ∈ End(V)` (`g^(2^k) = 1`) on a `d`-dimensional vector space
satisfies `g ^ (2 ^ m) = 1` whenever `d ≤ 2 ^ m`. -/
lemma unipotent_pow_eq_one_mod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (f : V →ₗ[ZMod 2] V) (k m : ℕ) (hpow : f ^ (2 ^ k) = 1)
    (hm : Module.finrank (ZMod 2) V ≤ 2 ^ m) :
    f ^ (2 ^ m) = 1 := by
  have hchar2 : ∀ (x : V →ₗ[ZMod 2] V), x + x = 0 := fun x => by
    ext v; simp only [LinearMap.add_apply, LinearMap.zero_apply]
    have h2 : (2 : ZMod 2) • x v = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, zero_smul]
    rwa [two_smul] at h2
  have hpow2 : ∀ (N : V →ₗ[ZMod 2] V) (t : ℕ), (1 + N) ^ (2 ^ t) = 1 + N ^ (2 ^ t) := fun N t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, pow_mul, ih, sq]
      simp only [mul_add, add_mul, mul_one, one_mul]
      rw [← sq, ← pow_mul, ← pow_succ, add_assoc, ← add_assoc (N ^ 2 ^ t), hchar2, zero_add]
  let N : V →ₗ[ZMod 2] V := f - 1
  have hf_eq : f = 1 + N := by dsimp only [N]; abel
  have hN_nilp : N ^ (2 ^ k) = 0 := by
    have h1 : (1 + N) ^ (2 ^ k) = 1 := by rwa [← hf_eq]
    rw [hpow2] at h1
    exact add_left_cancel (h1.trans (add_zero 1).symm)
  have hN_d : N ^ Module.finrank (ZMod 2) V = 0 := nilpotent_pow_finrank_eq_zero N (2 ^ k) hN_nilp
  have hN_m : N ^ (2 ^ m) = 0 := by
    have heq : 2 ^ m = Module.finrank (ZMod 2) V + (2 ^ m - Module.finrank (ZMod 2) V) := by omega
    rw [heq, pow_add, hN_d, zero_mul]
  rw [hf_eq, hpow2, hN_m, add_zero]

/-- Exact lift of an element of odd prime order `q` across a normal `2`-subgroup `V ◁ G`. -/
lemma lift_odd_prime_across_2group {G : Type*} [Group G] [Finite G]
    (V : Subgroup G) [V.Normal] (hVp : IsPGroup 2 V)
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (g : G ⧸ V) (hg : orderOf g = q) :
    ∃ y : G, QuotientGroup.mk y = g ∧ orderOf y = q := by
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective g
  have hxq_V : x ^ q ∈ V := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hx, ← hg, pow_orderOf_eq_one]
  obtain ⟨k, hk⟩ := hVp ⟨x ^ q, hxq_V⟩
  have hxq_pow : (x ^ q) ^ (2 ^ k) = 1 := congr_arg Subtype.val hk
  have hcop : Nat.Coprime (2 ^ k) q :=
    ((Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm).pow_left k
  haveI : Fact q.Prime := ⟨hq⟩
  have h2k_ne0 : ((2 ^ k : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 2 ^ k := (ZMod.natCast_eq_zero_iff (2 ^ k) q).mp h0
    have hq_le := Nat.dvd_gcd hd (dvd_refl q)
    rw [hcop.gcd_eq_one] at hq_le
    exact hq.ne_one (Nat.dvd_one.mp hq_le)
  let m : ℕ := (((2 ^ k : ℕ) : ZMod q)⁻¹).val
  have hmod : (2 ^ k * m) % q = 1 := by
    have h1 : ((2 ^ k * m : ℕ) : ZMod q) = 1 := by
      rw [Nat.cast_mul, show (m : ZMod q) = ((2 ^ k : ℕ) : ZMod q)⁻¹ from ZMod.natCast_zmod_val _]
      exact mul_inv_cancel₀ h2k_ne0
    have h2 := congr_arg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_one] at h2
    exact h2
  refine ⟨x ^ (2 ^ k * m), ?_, ?_⟩
  · rw [QuotientGroup.mk_pow, hx, ← pow_mod_orderOf, hg, hmod, pow_one]
  · have hy_pow : (x ^ (2 ^ k * m)) ^ q = 1 := by
      calc (x ^ (2 ^ k * m)) ^ q = x ^ (q * (2 ^ k * m)) := by rw [← pow_mul, mul_comm]
        _ = ((x ^ q) ^ (2 ^ k)) ^ m := by rw [pow_mul, pow_mul]
        _ = 1 := by rw [hxq_pow, one_pow]
    have hy_ne1 : x ^ (2 ^ k * m) ≠ 1 := by
      intro h1
      have hmk : QuotientGroup.mk (s := V) (x ^ (2 ^ k * m)) = 1 := by rw [h1, QuotientGroup.mk_one]
      rw [QuotientGroup.mk_pow, hx, ← pow_mod_orderOf, hg, hmod, pow_one] at hmk
      rw [hmk, orderOf_one] at hg
      exact hq.ne_one hg.symm
    exact orderOf_eq_prime hy_pow hy_ne1

/-- Under `HasConditionF G`, an element `g ∈ G ⧸ V` of odd prime order `q` acting on a normal
elementary abelian `2`-subgroup `V ◁ G` fixes at most a `1`-dimensional subspace of `V`. -/
lemma odd_prime_fixes_le_one_dim {G : Type*} [Group G] [Finite G]
    (hF : HasConditionF G) (V : Subgroup G) [V.Normal]
    (hVp : IsPGroup 2 V) (hVab : IsMulCommutative V) (hVexp : ∀ v : V, v ^ 2 = 1)
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (y : G) (hy_ord : orderOf y = q) :
    Nat.card {v : V // y * v.1 * y⁻¹ = v.1} ≤ 2 := by
  by_contra hgt
  push Not at hgt
  -- C_V(y) is an elementary abelian 2-subgroup of V of order ≥ 4 (hence contains C_2^2)!
  let CV : Subgroup V :=
    { carrier := {v : V | y * v.1 * y⁻¹ = v.1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change y * (a.1 * b.1) * y⁻¹ = a.1 * b.1
        calc y * (a.1 * b.1) * y⁻¹ = (y * a.1 * y⁻¹) * (y * b.1 * y⁻¹) := by group
          _ = a.1 * b.1 := by rw [ha, hb]
      inv_mem' := fun {a} ha => by
        change y * a.1⁻¹ * y⁻¹ = a.1⁻¹
        have h1 := congr_arg Inv.inv ha
        simpa [mul_assoc] using h1 }
  have hCV_card : 2 < Nat.card CV := hgt
  have hCV_p : IsPGroup 2 CV := by
    intro v; exact ⟨1, Subtype.ext (by rw [pow_one]; exact hVexp v.1)⟩
  have hCV_ge4 : 4 ≤ Nat.card CV := by
    obtain ⟨k, hk⟩ := hCV_p.exists_card_eq
    rw [hk] at hCV_card ⊢
    have hk2 : 2 ≤ k := by
      by_contra hlt; push Not at hlt
      interval_cases k <;> omega
    exact le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hk2)
  -- Pick two distinct nonidentity elements v1, v2 ∈ CV (so ⟨v1, v2⟩ ≅ C_2^2)!
  have hex_v1 : ∃ v1 : CV, v1 ≠ 1 := by
    have : Nontrivial CV := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_ne 1
  obtain ⟨v1, hv1_ne⟩ := hex_v1
  have hex_v2 : ∃ v2 : CV, v2 ≠ 1 ∧ v2 ≠ v1 := by
    letI : Fintype CV := Fintype.ofFinite CV
    have hfc : 4 ≤ Fintype.card CV := by rwa [← Nat.card_eq_fintype_card]
    have hcard_lt : ({(1 : CV), v1} : Finset CV).card < Fintype.card CV :=
      lt_of_le_of_lt (Finset.card_le_two) (by omega)
    obtain ⟨v2, -, hv2_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv2_not
    exact ⟨v2, hv2_not.1, hv2_not.2⟩
  obtain ⟨v2, hv2_ne, hv2_ne1⟩ := hex_v2
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hy_V_disj : ∀ k : ℕ, y ^ k ∈ V → q ∣ k := fun k hk => by
    obtain ⟨t, ht⟩ := hVp ⟨y ^ k, hk⟩
    have h1 : y ^ (k * 2 ^ t) = 1 := by rw [pow_mul]; exact congr_arg Subtype.val ht
    have hd : q ∣ k * 2 ^ t := by rw [← hy_ord]; exact orderOf_dvd_of_pow_eq_one h1
    exact ((Nat.coprime_primes hq Nat.prime_two).mpr hq2 |>.pow_right t).dvd_of_dvd_mul_right hd
  -- Embed Multiplicative (ZMod q × ZMod 2 × ZMod 2) into G!
  have hv1_comm_y : v1.1.1 * y = y * v1.1.1 := by
    have h := v1.2; calc v1.1.1 * y = (y * v1.1.1 * y⁻¹) * y := by rw [h]
      _ = y * v1.1.1 := by group
  have hv2_comm_y : v2.1.1 * y = y * v2.1.1 := by
    have h := v2.2; calc v2.1.1 * y = (y * v2.1.1 * y⁻¹) * y := by rw [h]
      _ = y * v2.1.1 := by group
  have hv12_comm : v1.1.1 * v2.1.1 = v2.1.1 * v1.1.1 :=
    congr_arg Subtype.val ((IsMulCommutative.is_comm (M := V)).comm v1.1 v2.1)
  have hv1_sq : v1.1.1 ^ 2 = 1 := congr_arg Subtype.val (hVexp v1.1)
  have hv2_sq : v2.1.1 ^ 2 = 1 := congr_arg Subtype.val (hVexp v2.1)
  have hy_q : y ^ q = 1 := by rw [← hy_ord, pow_orderOf_eq_one]
  let f : Multiplicative (ZMod q × ZMod 2 × ZMod 2) →* G :=
    { toFun := fun z =>
        let t := Multiplicative.toAdd z
        y ^ t.1.val * v1.1.1 ^ t.2.1.val * v2.1.1 ^ t.2.2.val
      map_one' := by simp
      map_mul' := fun a b => by
        set ta := Multiplicative.toAdd a; set tb := Multiplicative.toAdd b
        have h1 : y ^ (ta.1 + tb.1).val = y ^ ta.1.val * y ^ tb.1.val := by
          rw [ZMod.val_add, ← pow_add]
          have hdiv : (ta.1.val + tb.1.val) = q * ((ta.1.val + tb.1.val) / q) + (ta.1.val + tb.1.val) % q :=
            (Nat.div_add_mod _ q).symm
          conv_rhs => rw [hdiv, pow_add, pow_mul, hy_q, one_pow, one_mul]
        have h2 : v1.1.1 ^ (ta.2.1 + tb.2.1).val = v1.1.1 ^ ta.2.1.val * v1.1.1 ^ tb.2.1.val := by
          rw [ZMod.val_add, ← pow_add]
          have hdiv : (ta.2.1.val + tb.2.1.val) = 2 * ((ta.2.1.val + tb.2.1.val) / 2) + (ta.2.1.val + tb.2.1.val) % 2 :=
            (Nat.div_add_mod _ 2).symm
          conv_rhs => rw [hdiv, pow_add, pow_mul, hv1_sq, one_pow, one_mul]
        have h3 : v2.1.1 ^ (ta.2.2 + tb.2.2).val = v2.1.1 ^ ta.2.2.val * v2.1.1 ^ tb.2.2.val := by
          rw [ZMod.val_add, ← pow_add]
          have hdiv : (ta.2.2.val + tb.2.2.val) = 2 * ((ta.2.2.val + tb.2.2.val) / 2) + (ta.2.2.val + tb.2.2.val) % 2 :=
            (Nat.div_add_mod _ 2).symm
          conv_rhs => rw [hdiv, pow_add, pow_mul, hv2_sq, one_pow, one_mul]
        change y ^ (ta.1 + tb.1).val * v1.1.1 ^ (ta.2.1 + tb.2.1).val * v2.1.1 ^ (ta.2.2 + tb.2.2).val =
          (y ^ ta.1.val * v1.1.1 ^ ta.2.1.val * v2.1.1 ^ ta.2.2.val) *
          (y ^ tb.1.val * v1.1.1 ^ tb.2.1.val * v2.1.1 ^ tb.2.2.val)
        rw [h1, h2, h3]
        have c1 : Commute (v1.1.1 ^ ta.2.1.val) (y ^ tb.1.val) := (Commute.pow_right (Commute.pow_left hv1_comm_y _) _)
        have c2 : Commute (v2.1.1 ^ ta.2.2.val) (y ^ tb.1.val) := (Commute.pow_right (Commute.pow_left hv2_comm_y _) _)
        have c3 : Commute (v2.1.1 ^ ta.2.2.val) (v1.1.1 ^ tb.2.1.val) := (Commute.pow_right (Commute.pow_left hv12_comm.symm _) _)
        calc y ^ ta.1.val * y ^ tb.1.val * (v1.1.1 ^ ta.2.1.val * v1.1.1 ^ tb.2.1.val) * (v2.1.1 ^ ta.2.2.val * v2.1.1 ^ tb.2.2.val)
            = y ^ ta.1.val * (v1.1.1 ^ ta.2.1.val * y ^ tb.1.val) * v1.1.1 ^ tb.2.1.val * v2.1.1 ^ ta.2.2.val * v2.1.1 ^ tb.2.2.val := by
              rw [c1.eq]; group
          _ = y ^ ta.1.val * v1.1.1 ^ ta.2.1.val * (y ^ tb.1.val * (v2.1.1 ^ ta.2.2.val * v1.1.1 ^ tb.2.1.val)) * v2.1.1 ^ tb.2.2.val := by
              rw [c3.eq]; group
          _ = y ^ ta.1.val * v1.1.1 ^ ta.2.1.val * (v2.1.1 ^ ta.2.2.val * y ^ tb.1.val) * v1.1.1 ^ tb.2.1.val * v2.1.1 ^ tb.2.2.val := by
              rw [c2.eq]; group
          _ = (y ^ ta.1.val * v1.1.1 ^ ta.2.1.val * v2.1.1 ^ ta.2.2.val) *
              (y ^ tb.1.val * v1.1.1 ^ tb.2.1.val * v2.1.1 ^ tb.2.2.val) := by group }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]; intro z hz
    set t := Multiplicative.toAdd z
    have hV_mem : y ^ t.1.val ∈ V := by
      have heq : y ^ t.1.val = (v1.1.1 ^ t.2.1.val * v2.1.1 ^ t.2.2.val)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        change y ^ t.1.val * v1.1.1 ^ t.2.1.val * v2.1.1 ^ t.2.2.val = 1 at hz
        simpa [mul_assoc] using hz
      rw [heq]; exact V.inv_mem (V.mul_mem (V.pow_mem v1.1.2 _) (V.pow_mem v2.1.2 _))
    have ht1 : t.1 = 0 := by
      have hd := hy_V_disj t.1.val hV_mem
      have hlt := ZMod.val_lt t.1
      have h0 : t.1.val = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
      exact (ZMod.val_eq_zero t.1).mp h0
    have hv_eq : v1.1.1 ^ t.2.1.val * v2.1.1 ^ t.2.2.val = 1 := by
      change y ^ t.1.val * v1.1.1 ^ t.2.1.val * v2.1.1 ^ t.2.2.val = 1 at hz
      rw [ht1, ZMod.val_zero, pow_zero, one_mul] at hz; exact hz
    have ht21 : t.2.1 = 0 ∧ t.2.2 = 0 := by
      rcases zmod2_cases_nc t.2.1 with h21 | h21 <;> rcases zmod2_cases_nc t.2.2 with h22 | h22
      · exact ⟨h21, h22⟩
      · rw [h21, h22, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul] at hv_eq
        exact absurd (Subtype.ext (Subtype.ext hv_eq)) hv2_ne
      · rw [h21, h22, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one] at hv_eq
        exact absurd (Subtype.ext (Subtype.ext hv_eq)) hv1_ne
      · rw [h21, h22, ZMod.val_one, pow_one, pow_one] at hv_eq
        have heq : v2 = v1 := Subtype.ext (Subtype.ext (by
          calc v2.1.1 = v1.1.1 * (v1.1.1 * v2.1.1) := by rw [← mul_assoc, ← sq, hv1_sq, one_mul]
            _ = v1.1.1 := by rw [hv_eq, mul_one]))
        exact absurd heq hv2_ne1
    apply Multiplicative.toAdd.injective
    change t = 0
    exact Prod.ext ht1 (Prod.ext ht21.1 ht21.2)
  let eF := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
  exact (hasConditionF_tfae_proved.2.mp hF).1 2 q Nat.prime_two hq hq2.symm ⟨f.range, ⟨eF.symm⟩⟩

/-- **Weight / Eigenvalue Lower Bound for `PSL_2(p)` in Characteristic 2**:
if `PSL(2, ZMod p)` (`p ≥ 5` prime) embeds into `V ≃ₗ[ZMod 2] V`, then `p ≤ 2 * finrank V + 1`. -/
lemma psl2_prime_le_two_dim_plus_one_mod2 (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (ρ : PSL(2, ZMod p) →* (V ≃ₗ[ZMod 2] V)) (hρ_inj : Function.Injective ρ) :
    p ≤ 2 * Module.finrank (ZMod 2) V + 1 := by
  have hp : p.Prime := Fact.out
  have hp_odd : p ≠ 2 := by omega
  set d := Module.finrank (ZMod 2) V
  let b := Module.finBasisOfFinrankEq (ZMod 2) V (rfl : Module.finrank (ZMod 2) V = d)
  -- Element u = [1 1; 0 1] ∈ PSL(2, ZMod p) of order p, and torus t_c = [c 0; 0 c⁻¹] conjugating u to u^(c^2)
  let uSL : SL(2, ZMod p) := ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
  let u : PSL(2, ZMod p) := QuotientGroup.mk uSL
  have huSL_pow : ∀ k : ℕ, (uSL ^ k).1 = !![1, (k : ZMod p); 0, 1] := fun k => by
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
      ext i j; fin_cases i <;> fin_cases j <;> simp [uSL, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  have hu_pow_p : u ^ p = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    have h1 : uSL ^ p = 1 := Subtype.ext (by
      rw [huSL_pow, ZMod.natCast_self]; ext i j; fin_cases i <;> fin_cases j <;> simp)
    rw [h1]; exact Subgroup.one_mem _
  have hu_ne1 : u ≠ 1 := by
    intro h1
    rw [QuotientGroup.eq_one_iff] at h1
    rcases (Subgroup.mem_center_iff.mp h1) with hcent
    -- Any central element of SL(2, ZMod p) is scalar, so (0, 1) entry is 0, contradicting 1 ≠ 0!
    have hcomm := congr_arg Subtype.val (hcent ⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩)
    change (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)) * uSL.1 = uSL.1 * !![1, 0; 1, 1] at hcomm
    have h00 := congr_fun (congr_fun hcomm 0) 0
    simp [uSL, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hconj : ∀ c : (ZMod p)ˣ, ∃ t : PSL(2, ZMod p), t⁻¹ * u * t = u ^ ((c : ZMod p) ^ 2).val := fun c => by
    have hc_ne : (c : ZMod p) ≠ 0 := c.ne_zero
    let tSL : SL(2, ZMod p) := ⟨!![(c : ZMod p)⁻¹, 0; 0, (c : ZMod p)], by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, sub_zero]
      exact inv_mul_cancel₀ hc_ne⟩
    let tSL_inv : SL(2, ZMod p) := ⟨!![(c : ZMod p), 0; 0, (c : ZMod p)⁻¹], by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, sub_zero]
      exact mul_inv_cancel₀ hc_ne⟩
    have hinv : tSL⁻¹ = tSL_inv := inv_eq_of_mul_eq_one_left (Subtype.ext (by
      change tSL_inv.1 * tSL.1 = 1
      ext i j; rcases fin2_cases_nc i with rfl | rfl <;> rcases fin2_cases_nc j with rfl | rfl <;>
        (simp only [tSL, tSL_inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, ↓reduceIte, zero_ne_one, one_ne_zero,
          mul_zero, zero_mul, add_zero, zero_add];
         try field_simp [hc_ne])))
    refine ⟨QuotientGroup.mk tSL, ?_⟩
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow]
    congr 1; rw [hinv]; apply Subtype.ext
    rw [huSL_pow, ZMod.natCast_zmod_val]
    change tSL_inv.1 * uSL.1 * tSL.1 = !![1, (c : ZMod p) ^ 2; 0, 1]
    ext i j; rcases fin2_cases_nc i with rfl | rfl <;> rcases fin2_cases_nc j with rfl | rfl <;>
      (simp only [tSL, tSL_inv, uSL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul];
       try (field_simp [hc_ne]; try ring))
  -- Move ρ(u) to the splitting field K of X^p - 1 over ZMod 2!
  let poly : Polynomial (ZMod 2) := Polynomial.X ^ p - 1
  let K := Polynomial.SplittingField poly
  let ι : ZMod 2 →+* K := algebraMap (ZMod 2) K
  let M0 : Matrix (Fin d) (Fin d) (ZMod 2) := LinearMap.toMatrix b b ((ρ u : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V)
  let M : Matrix (Fin d) (Fin d) K := M0.map ι
  have hρu_pow_coe : ∀ k : ℕ, ((ρ u : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V) ^ k = (((ρ u) ^ k : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, ih]; rfl
  have hM_pow : M ^ p = 1 := by
    have hM0_pow : M0 ^ p = 1 := by
      have h1 : ((ρ u : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V) ^ p = 1 := by
        have hup : (ρ u) ^ p = 1 := by rw [← map_pow, hu_pow_p, map_one]
        rw [hρu_pow_coe, hup]; rfl
      rw [show M0 ^ p = LinearMap.toMatrix b b (((ρ u : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V) ^ p) from
        (map_pow (LinearMap.toMatrixAlgEquiv b) _ p).symm, h1]
      exact LinearMap.toMatrix_id b
    calc M ^ p = (M0 ^ p).map ι := (RingHom.map_pow (ι.mapMatrix) M0 p).symm
      _ = (1 : Matrix (Fin d) (Fin d) (ZMod 2)).map ι := by rw [hM0_pow]
      _ = 1 := Matrix.map_one ι (map_zero ι) (map_one ι)
  have hM_ne1 : M ≠ 1 := by
    intro h1
    have hM0_1 : M0 = 1 := by
      ext i j; apply ι.injective
      have := congr_fun (congr_fun h1 i) j
      simpa [M, Matrix.one_apply] using this
    have hlin : ((ρ u : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V) = LinearMap.id :=
      (LinearMap.toMatrix b b).injective (hM0_1.trans (LinearMap.toMatrix_id b).symm)
    have hρ1 : ρ u = 1 := LinearEquiv.ext fun v => LinearMap.congr_fun hlin v
    exact hu_ne1 (hρ_inj (hρ1.trans (map_one ρ).symm))
  -- Split X^p - 1 in K: M^p - 1 = ∏_{r ∈ roots} (M - r • 1) = 0, so some root ζ ≠ 1 has det(M - ζ • 1) = 0!
  let polyK : Polynomial K := Polynomial.map ι poly
  have hpolyK_eq : polyK = Polynomial.X ^ p - 1 := by
    simp [polyK, poly, Polynomial.map_sub, Polynomial.map_pow]
  have hpolyK_monic : polyK.Monic := by
    rw [hpolyK_eq]; exact Polynomial.monic_X_pow_sub_C 1 hp.ne_zero
  have hsplits : polyK.Splits := Polynomial.SplittingField.splits poly
  have hprod : polyK = (polyK.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    Polynomial.Splits.eq_prod_roots_of_monic hsplits hpolyK_monic
  have haeval0 : Polynomial.aeval M polyK = 0 := by
    rw [hpolyK_eq, map_sub, map_pow, Polynomial.aeval_X, map_one, hM_pow, sub_self]
  have hex_root : ∃ ζ : K, ζ ∈ polyK.roots ∧ ζ ≠ 1 ∧ (M - ζ • (1 : Matrix (Fin d) (Fin d) K)).det = 0 := by
    by_contra hall; push Not at hall
    -- Every root r ≠ 1 has M - r • 1 invertible, and r = 1 has multiplicity 1 in X^p - 1 (since p is odd)!
    have h1_mult : polyK.roots.count 1 ≤ 1 := by
      have hsep : polyK.Separable := by
        rw [hpolyK_eq]
        have hp_ne0_K : (p : K) ≠ 0 := by
          have hp_ne0_2 : (p : ZMod 2) ≠ 0 := by
            intro h0; exact hp_odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp ((ZMod.natCast_eq_zero_iff p 2).mp h0)).symm
          rw [show (p : K) = ι (p : ZMod 2) from (map_natCast ι p).symm]
          exact fun h => hp_ne0_2 (ι.injective (h.trans (map_zero ι).symm))
        simpa using Polynomial.separable_X_pow_sub_C (1 : K) hp_ne0_K one_ne_zero
      exact Multiset.nodup_iff_count_le_one.mp (Polynomial.nodup_roots hsep) 1
    -- Convert Multiset product to List product so we work in Matrix (non-commutative ring) cleanly!
    obtain ⟨l, hl_eq⟩ : ∃ l : List K, (l : Multiset K) = polyK.roots := Quotient.exists_rep polyK.roots
    have hl_count : l.count 1 ≤ 1 := by
      have hc : (l : Multiset K).count 1 = l.count 1 := Multiset.coe_count 1 l
      rw [hl_eq] at hc; omega
    have hprod_list : (l.map fun a => M - a • (1 : Matrix (Fin d) (Fin d) K)).prod = 0 := by
      have h1 := congr_arg (Polynomial.aeval M) hprod
      rw [haeval0, ← hl_eq] at h1
      have hlist_poly : ((l : Multiset K).map fun a => Polynomial.X - Polynomial.C a).prod =
          (l.map fun a => Polynomial.X - Polynomial.C a).prod := by
        rw [Multiset.map_coe, Multiset.prod_coe]
      rw [hlist_poly] at h1
      have hlist_eval : ∀ (L : List K),
          Polynomial.aeval M (L.map fun a => Polynomial.X - Polynomial.C a).prod =
          (L.map fun a => M - a • (1 : Matrix (Fin d) (Fin d) K)).prod := fun L => by
        induction L with
        | nil => simp
        | cons a L ih =>
          rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul, ih]
          congr 1; simp [Algebra.algebraMap_eq_smul_one]
      rw [← hlist_eval]; exact h1.symm
    have hcomm_M1 : ∀ a : K, (M - a • (1 : Matrix (Fin d) (Fin d) K)) * (M - 1) =
        (M - 1) * (M - a • (1 : Matrix (Fin d) (Fin d) K)) := fun a => by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub]
      abel
    have hfactor : ∀ (L : List K), (∀ a ∈ L, a ≠ 1 → IsUnit (M - a • (1 : Matrix (Fin d) (Fin d) K))) →
        ∃ U : Matrix (Fin d) (Fin d) K, IsUnit U ∧ U * (M - 1) = (M - 1) * U ∧
          (L.map fun a => M - a • (1 : Matrix (Fin d) (Fin d) K)).prod = U * (M - 1) ^ (L.count 1) := fun L => by
      induction L with
      | nil => intro _; exact ⟨1, isUnit_one, by simp, by simp⟩
      | cons a L ih =>
        intro hu
        obtain ⟨U, hU_u, hU_c, hU_eq⟩ := ih (fun x hx => hu x (List.mem_cons_of_mem a hx))
        rw [List.map_cons, List.prod_cons, hU_eq]
        by_cases ha : a = 1
        · subst ha
          rw [List.count_cons_self, one_smul]
          refine ⟨U, hU_u, hU_c, ?_⟩
          rw [← Matrix.mul_assoc, ← hU_c, Matrix.mul_assoc, ← pow_succ']
        · rw [show (a :: L).count 1 = L.count 1 by simp [List.count_cons, ha]]
          have ha_u : IsUnit (M - a • (1 : Matrix (Fin d) (Fin d) K)) := hu a List.mem_cons_self ha
          refine ⟨(M - a • 1) * U, ha_u.mul hU_u, ?_, by rw [Matrix.mul_assoc]⟩
          calc (M - a • 1) * U * (M - 1) = (M - a • 1) * (U * (M - 1)) := by rw [Matrix.mul_assoc]
            _ = (M - a • 1) * ((M - 1) * U) := by rw [hU_c]
            _ = ((M - a • 1) * (M - 1)) * U := by rw [Matrix.mul_assoc]
            _ = ((M - 1) * (M - a • 1)) * U := by rw [hcomm_M1]
            _ = (M - 1) * ((M - a • 1) * U) := by rw [Matrix.mul_assoc]
    have hl_units : ∀ a ∈ l, a ≠ 1 → IsUnit (M - a • (1 : Matrix (Fin d) (Fin d) K)) := fun a ha hane => by
      have ha_root : a ∈ polyK.roots := by rw [← hl_eq]; exact Multiset.mem_coe.mpr ha
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (hall a ha_root hane))
    obtain ⟨U, hU_u, _, hU_eq⟩ := hfactor l hl_units
    rw [hU_eq] at hprod_list
    obtain ⟨u_unit, rfl⟩ := hU_u
    have hpow0 : (M - 1) ^ (l.count 1) = 0 := by
      have h1 := congr_arg (u_unit.inv * ·) hprod_list
      rw [← Matrix.mul_assoc, u_unit.inv_val, Matrix.one_mul, Matrix.mul_zero] at h1
      exact h1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl_count with hc0 | hc1
    · rw [hc0, pow_zero] at hpow0
      exact hM_ne1 (by
        have hd0 : d = 0 := by
          by_contra hdne
          have h00 := congr_fun (congr_fun hpow0 ⟨0, Nat.pos_of_ne_zero hdne⟩) ⟨0, Nat.pos_of_ne_zero hdne⟩
          simp at h00
        ext i; exact absurd i.2 (by omega))
    · rw [hc1, pow_one] at hpow0
      exact hM_ne1 (sub_eq_zero.mp hpow0)
  obtain ⟨ζ, hζ_root, hζ_ne1, hζ_det⟩ := hex_root
  have hζ_pow_p : ζ ^ p = 1 := by
    have h1 : Polynomial.eval ζ polyK = 0 := (Polynomial.mem_roots hpolyK_monic.ne_zero).mp hζ_root
    rw [hpolyK_eq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at h1
    exact sub_eq_zero.mp h1
  have hζ_ne0 : ζ ≠ 0 := fun h0 => by rw [h0, zero_pow hp.ne_zero] at hζ_pow_p; exact zero_ne_one hζ_pow_p
  have hζ_ord : orderOf (Units.mk0 ζ hζ_ne0) = p := orderOf_eq_prime
    (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hζ_pow_p))
    (fun h => hζ_ne1 (congr_arg Units.val h))
  -- Since det(M - ζ • 1) = 0, pick nonzero eigenvector v ∈ K^d with M *ᵥ v = ζ • v!
  obtain ⟨v, hv_ne, hv_eig⟩ : ∃ v : Fin d → K, v ≠ 0 ∧ M.mulVec v = ζ • v := by
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hζ_det
    refine ⟨v, hv_ne, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv0
    exact sub_eq_zero.mp hv0
  have hM_pow_eig : ∀ k : ℕ, (M ^ k).mulVec v = (ζ ^ k) • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig, smul_smul, ← pow_succ]
  -- For every c : (ZMod p)ˣ, ζ^((c^2).val) is an eigenvalue of M, hence a root of M.charpoly!
  have hsq_root : ∀ c : (ZMod p)ˣ, Polynomial.IsRoot M.charpoly (ζ ^ ((c : ZMod p) ^ 2).val) := fun c => by
    obtain ⟨t, ht⟩ := hconj c
    let T0 : Matrix (Fin d) (Fin d) (ZMod 2) := LinearMap.toMatrix b b ((ρ t : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V)
    let Tinv0 : Matrix (Fin d) (Fin d) (ZMod 2) := LinearMap.toMatrix b b ((ρ t⁻¹ : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V)
    let T : Matrix (Fin d) (Fin d) K := T0.map ι
    let Tinv : Matrix (Fin d) (Fin d) K := Tinv0.map ι
    have hTinvT : Tinv * T = 1 := by
      have h0 : Tinv0 * T0 = 1 := by
        rw [← LinearMap.toMatrix_comp b b b]
        have hcomp : ((ρ t⁻¹ : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V).comp ((ρ t : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V) =
            LinearMap.id := by
          ext x; change (ρ t⁻¹ * ρ t) x = x; rw [← map_mul, inv_mul_cancel, map_one]; rfl
        rw [hcomp, LinearMap.toMatrix_id b]
      calc Tinv * T = (Tinv0 * T0).map ι := (RingHom.map_mul (ι.mapMatrix) Tinv0 T0).symm
        _ = (1 : Matrix (Fin d) (Fin d) (ZMod 2)).map ι := by rw [h0]
        _ = 1 := Matrix.map_one ι (map_zero ι) (map_one ι)
    have hTM : Tinv * M * T = M ^ ((c : ZMod p) ^ 2).val := by
      have h0 : Tinv0 * M0 * T0 = M0 ^ ((c : ZMod p) ^ 2).val := by
        rw [show M0 ^ ((c : ZMod p) ^ 2).val = LinearMap.toMatrix b b (((ρ u : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V) ^ ((c : ZMod p) ^ 2).val) from
          (map_pow (LinearMap.toMatrixAlgEquiv b) _ _).symm]
        rw [← LinearMap.toMatrix_comp b b b, ← LinearMap.toMatrix_comp b b b, hρu_pow_coe]
        congr 1; ext x
        change (ρ t⁻¹ * ρ u * ρ t) x = ((ρ u) ^ ((c : ZMod p) ^ 2).val) x
        rw [← map_mul, ← map_mul, ht, map_pow]
      calc Tinv * M * T = (Tinv0 * M0 * T0).map ι := by
            change ι.mapMatrix Tinv0 * ι.mapMatrix M0 * ι.mapMatrix T0 = ι.mapMatrix (Tinv0 * M0 * T0)
            rw [← map_mul, ← map_mul]
        _ = (M0 ^ ((c : ZMod p) ^ 2).val).map ι := by rw [h0]
        _ = M ^ ((c : ZMod p) ^ 2).val := RingHom.map_pow (ι.mapMatrix) M0 _
    have hTv_ne : T.mulVec v ≠ 0 := fun h0 => hv_ne (by
      have h1 := congr_arg Tinv.mulVec h0
      rw [Matrix.mulVec_mulVec, hTinvT, Matrix.one_mulVec, Matrix.mulVec_zero] at h1; exact h1)
    have hMTv : M.mulVec (T.mulVec v) = (ζ ^ ((c : ZMod p) ^ 2).val) • (T.mulVec v) := by
      have hTTinv : T * Tinv = 1 := by
        have h0 : T0 * Tinv0 = 1 := by
          rw [← LinearMap.toMatrix_comp b b b]
          have hcomp : ((ρ t : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V).comp ((ρ t⁻¹ : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V) =
              LinearMap.id := by
            ext x; change (ρ t * ρ t⁻¹) x = x; rw [← map_mul, mul_inv_cancel, map_one]; rfl
          rw [hcomp, LinearMap.toMatrix_id b]
        calc T * Tinv = (T0 * Tinv0).map ι := (RingHom.map_mul (ι.mapMatrix) T0 Tinv0).symm
          _ = (1 : Matrix (Fin d) (Fin d) (ZMod 2)).map ι := by rw [h0]
          _ = 1 := Matrix.map_one ι (map_zero ι) (map_one ι)
      have hMT : M * T = T * M ^ ((c : ZMod p) ^ 2).val := by
        calc M * T = (T * Tinv) * M * T := by rw [hTTinv, Matrix.one_mul]
          _ = T * (Tinv * M * T) := by simp only [Matrix.mul_assoc]
          _ = T * M ^ ((c : ZMod p) ^ 2).val := by rw [hTM]
      rw [Matrix.mulVec_mulVec, hMT, ← Matrix.mulVec_mulVec, hM_pow_eig, Matrix.mulVec_smul]
    have hdet0 : (M - (ζ ^ ((c : ZMod p) ^ 2).val) • (1 : Matrix (Fin d) (Fin d) K)).det = 0 := by
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨T.mulVec v, hTv_ne, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMTv, sub_self]
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
    have heq : (ζ ^ ((c : ZMod p) ^ 2).val) • (1 : Matrix (Fin d) (Fin d) K) - M =
        -(M - (ζ ^ ((c : ZMod p) ^ 2).val) • (1 : Matrix (Fin d) (Fin d) K)) := by abel
    rw [show Matrix.scalar (Fin d) (ζ ^ ((c : ZMod p) ^ 2).val) =
        (ζ ^ ((c : ZMod p) ^ 2).val) • (1 : Matrix (Fin d) (Fin d) K) by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]]
    rw [heq, Matrix.det_neg, hdet0, mul_zero]
  -- Count the distinct roots ζ^((c^2).val) as c ranges over (ZMod p)ˣ: at least (p - 1) / 2!
  let froot : (ZMod p)ˣ → K := fun c => ζ ^ ((c : ZMod p) ^ 2).val
  let Sroots : Finset K := Finset.univ.image froot
  have hSroots_sub : ∀ r ∈ Sroots, r ∈ M.charpoly.roots := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨c, _, rfl⟩
    exact (Polynomial.mem_roots M.charpoly_monic.ne_zero).mpr (hsq_root c)
  have hSroots_le_d : Sroots.card ≤ d := by
    have h1 : Sroots.card ≤ M.charpoly.roots.card := by
      have hsub : Sroots.val ⊆ M.charpoly.roots := fun r hr => hSroots_sub r hr
      exact Multiset.card_le_card (Multiset.le_iff_subset Sroots.nodup |>.mpr hsub)
    have h2 : M.charpoly.roots.card ≤ M.charpoly.natDegree := Polynomial.card_roots' M.charpoly
    have h3 : M.charpoly.natDegree = d := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega
  -- Every fiber of froot has size ≤ 2 (c₁^2 = c₂^2 ⇒ c₁ = c₂ ∨ c₁ = -c₂), so p - 1 ≤ 2 * Sroots.card!
  have hfiber : ∀ r ∈ Sroots, (Finset.univ.filter (fun c : (ZMod p)ˣ => froot c = r)).card ≤ 2 := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨c0, _, rfl⟩
    have hsub : Finset.univ.filter (fun c : (ZMod p)ˣ => froot c = froot c0) ⊆ {c0, -c0} := by
      intro c hc
      have heq : ζ ^ ((c : ZMod p) ^ 2).val = ζ ^ ((c0 : ZMod p) ^ 2).val := (Finset.mem_filter.mp hc).2
      have hmod : ((c : ZMod p) ^ 2).val ≡ ((c0 : ZMod p) ^ 2).val [MOD p] := by
        have hmod0 := pow_eq_pow_iff_modEq.mp (Units.ext (by simpa [Units.val_pow_eq_pow_val] using heq) :
          (Units.mk0 ζ hζ_ne0) ^ ((c : ZMod p) ^ 2).val = (Units.mk0 ζ hζ_ne0) ^ ((c0 : ZMod p) ^ 2).val)
        rw [hζ_ord] at hmod0; exact hmod0
      have hval_eq : ((c : ZMod p) ^ 2).val = ((c0 : ZMod p) ^ 2).val := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
        exact hmod
      have hsq_eq : (c : ZMod p) ^ 2 = (c0 : ZMod p) ^ 2 := by
        rw [← ZMod.natCast_zmod_val ((c : ZMod p) ^ 2), hval_eq, ZMod.natCast_zmod_val]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
      · exact Finset.mem_insert.mpr (Or.inl (Units.ext hpos))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Units.ext (show (c : ZMod p) = ((-c0 : (ZMod p)ˣ) : ZMod p) by simpa using hneg))))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hsum_eq : Fintype.card (ZMod p)ˣ = ∑ r ∈ Sroots, (Finset.univ.filter (fun c : (ZMod p)ˣ => froot c = r)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (fun c _ => Finset.mem_image_of_mem froot (Finset.mem_univ c))]
  have hle : p - 1 ≤ 2 * Sroots.card := by
    rw [← hcard_u, hsum_eq]
    calc ∑ r ∈ Sroots, (Finset.univ.filter (fun c : (ZMod p)ˣ => froot c = r)).card
        ≤ ∑ _r ∈ Sroots, 2 := Finset.sum_le_sum hfiber
      _ = 2 * Sroots.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

set_option maxHeartbeats 1600000 in
/-- **Abstract `A_5 / S_5` Subcase Exclusion (Proposition 5.7, Subcase 1)**:
if `G` is a finite Rukolaine group with a minimal normal, noncentral, elementary abelian
`2`-subgroup `V ◁ G` such that `H = G ⧸ V` has an index-`1` or index-`2` normal subgroup `A`
of order `60` with `U ≅ C_2^2 ≤ A`, an element `τ ∈ A` of order `3` normalizing `U` without
fixed points on `U \ {1}`, and (when `[H : A] = 2`) an element `σ ∈ H \ A` with `σ^2 ∈ U`,
`σ` normalizing `U`, and `σ τ σ⁻¹ = τ⁻¹`, then `False`. -/
private lemma subcase_A5_S5_abstract_false
    (G : Type) [Group G] [Finite G] (hR : HasPropertyR G)
    (V : Subgroup G) [V.Normal]
    (hVmin : IsMinimalNormal V) (hVncent : ¬ V ≤ Subgroup.center G)
    (hVp : IsPGroup 2 V) (hVab : IsMulCommutative V) (hVexp : ∀ v : V, v ^ 2 = 1)
    (hFaith : Subgroup.centralizer (V : Set G) = V)
    (A : Subgroup (G ⧸ V)) [A.Normal] (hA_card : Nat.card A = 60)
    (hH_idx : A.index = 1 ∨ A.index = 2)
    (U : Subgroup (G ⧸ V)) (hU_le : U ≤ A) (hU_card : Nat.card U = 4)
    (hU_exp : ∀ u : U, u ^ 2 = 1)
    (u1 : G ⧸ V) (hu1 : u1 ∈ U) (hu1_ne : u1 ≠ 1)
    (τ : G ⧸ V) (hτ_A : τ ∈ A) (hτ_ord : orderOf τ = 3)
    (hτ_norm : ∀ u ∈ U, τ * u * τ⁻¹ ∈ U) (hτ_nfix : τ * u1 * τ⁻¹ ≠ u1)
    (hσ_if : A.index = 2 → ∃ σ : G ⧸ V, σ ∉ A ∧ σ ^ 2 ∈ U ∧
      (∀ u ∈ U, σ * u * σ⁻¹ ∈ U) ∧ σ * τ * σ⁻¹ = τ⁻¹) :
    False := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hF : HasConditionF G := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
    (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hR) q hq hdvd))
  have hloc2 : HasLocalPropertyR G 2 := (lem_2_1_basics_proved.2.2.mp hR) 2 Nat.prime_two
    (by
      have hne : V ≠ ⊥ := hVmin.2.1
      obtain ⟨k, hk⟩ := hVp.exists_card_eq
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0; have : k = 0 := by omega
        rw [this, pow_zero] at hk; exact hne (Subgroup.card_eq_one.mp hk)
      exact (dvd_pow_self 2 (by omega)).trans (hk ▸ Subgroup.card_subgroup_dvd_card V))
  let H := G ⧸ V
  -- Equip Additive V as a ZMod 2-vector space!
  letI : CommGroup V := { (inferInstance : Group V) with mul_comm := hVab.is_comm.comm }
  letI : AddCommGroup (Additive V) := inferInstance
  letI : Module (ZMod 2) (Additive V) :=
    { smul := fun c v => Additive.ofMul ((Additive.toMul v) ^ c.val)
      one_smul := fun v => by
        change Additive.ofMul ((Additive.toMul v) ^ (1 : ZMod 2).val) = v
        rw [ZMod.val_one, pow_one, ofMul_toMul]
      mul_smul := fun a b v => by
        change Additive.ofMul ((Additive.toMul v) ^ (a * b).val) =
          Additive.ofMul (((Additive.toMul v) ^ b.val) ^ a.val)
        rw [← pow_mul, mul_comm b.val a.val, ZMod.val_mul]
        have hdiv : a.val * b.val = 2 * ((a.val * b.val) / 2) + (a.val * b.val) % 2 := (Nat.div_add_mod _ 2).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, hVexp, one_pow, one_mul]
      smul_zero := fun c => by change Additive.ofMul ((1 : V) ^ c.val) = Additive.ofMul 1; rw [one_pow]
      smul_add := fun c v w => by
        change Additive.ofMul ((Additive.toMul v * Additive.toMul w) ^ c.val) =
          Additive.ofMul ((Additive.toMul v) ^ c.val * (Additive.toMul w) ^ c.val)
        rw [mul_pow]
      add_smul := fun a b v => by
        change Additive.ofMul ((Additive.toMul v) ^ (a + b).val) =
          Additive.ofMul ((Additive.toMul v) ^ a.val * (Additive.toMul v) ^ b.val)
        rw [← pow_add, ZMod.val_add]
        have hdiv : a.val + b.val = 2 * ((a.val + b.val) / 2) + (a.val + b.val) % 2 := (Nat.div_add_mod _ 2).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, hVexp, one_pow, one_mul]
      zero_smul := fun v => by
        change Additive.ofMul ((Additive.toMul v) ^ (0 : ZMod 2).val) = Additive.ofMul 1
        rw [ZMod.val_zero, pow_zero] }
  letI : Finite (Additive V) := Finite.of_equiv V Additive.ofMul
  letI : FiniteDimensional (ZMod 2) (Additive V) := Module.Finite.of_finite
  set d := Module.finrank (ZMod 2) (Additive V)
  have hV_card_eq : Nat.card V = 2 ^ d := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive V)
    rw [Nat.card_zmod] at h1
    exact (Nat.card_congr Additive.ofMul).trans h1
  -- Build the faithful conjugation action act : H →* (Additive V ≃ₗ[ZMod 2] Additive V)!
  have hconj_wd : ∀ g₁ g₂ : G, QuotientGroup.mk (s := V) g₁ = QuotientGroup.mk g₂ →
      ∀ v : V, g₁ * v.1 * g₁⁻¹ = g₂ * v.1 * g₂⁻¹ := fun g₁ g₂ hq v => by
    have hmem : g₁⁻¹ * g₂ ∈ V := QuotientGroup.eq.mp hq
    have hcomm := congr_arg Subtype.val ((IsMulCommutative.is_comm (M := V)).comm ⟨g₁⁻¹ * g₂, hmem⟩ v)
    change (g₁⁻¹ * g₂) * v.1 = v.1 * (g₁⁻¹ * g₂) at hcomm
    calc g₁ * v.1 * g₁⁻¹ = g₁ * ((g₁⁻¹ * g₂) * v.1 * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ := by
          rw [hcomm]; group
      _ = g₂ * v.1 * g₂⁻¹ := by group
  let act : H →* (Additive V ≃ₗ[ZMod 2] Additive V) :=
    { toFun := fun h =>
        let g := (QuotientGroup.mk_surjective h).choose
        let hg := (QuotientGroup.mk_surjective h).choose_spec
        { toFun := fun v => Additive.ofMul ⟨g * (Additive.toMul v).1 * g⁻¹,
            Subgroup.Normal.conj_mem inferInstance (Additive.toMul v).1 (Additive.toMul v).2 g⟩
          invFun := fun v => Additive.ofMul ⟨g⁻¹ * (Additive.toMul v).1 * g, by
            simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance (Additive.toMul v).1 (Additive.toMul v).2 g⟩
          left_inv := fun v => by apply Additive.toMul.injective; apply Subtype.ext; change g⁻¹ * (g * (Additive.toMul v).1 * g⁻¹) * g = (Additive.toMul v).1; group
          right_inv := fun v => by apply Additive.toMul.injective; apply Subtype.ext; change g * (g⁻¹ * (Additive.toMul v).1 * g) * g⁻¹ = (Additive.toMul v).1; group
          map_add' := fun v w => by
            apply Additive.toMul.injective; apply Subtype.ext
            change g * ((Additive.toMul v).1 * (Additive.toMul w).1) * g⁻¹ =
              (g * (Additive.toMul v).1 * g⁻¹) * (g * (Additive.toMul w).1 * g⁻¹); group
          map_smul' := fun c v => by
            apply Additive.toMul.injective; apply Subtype.ext
            change g * ((Additive.toMul v) ^ c.val).1 * g⁻¹ =
              ((⟨g * (Additive.toMul v).1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance (Additive.toMul v).1 (Additive.toMul v).2 g⟩ : V) ^ c.val).1
            simp only [Subgroup.coe_pow, conj_pow] }
      map_one' := by
        apply LinearEquiv.ext; intro v; apply Additive.toMul.injective; apply Subtype.ext
        set g := (QuotientGroup.mk_surjective (1 : H)).choose
        have hg : QuotientGroup.mk (s := V) g = QuotientGroup.mk 1 := (QuotientGroup.mk_surjective (1 : H)).choose_spec
        exact (hconj_wd g 1 hg (Additive.toMul v)).trans (by simp)
      map_mul' := fun h₁ h₂ => by
        apply LinearEquiv.ext; intro v; apply Additive.toMul.injective; apply Subtype.ext
        set g₁ := (QuotientGroup.mk_surjective h₁).choose
        set g₂ := (QuotientGroup.mk_surjective h₂).choose
        set g₁₂ := (QuotientGroup.mk_surjective (h₁ * h₂)).choose
        have hg : QuotientGroup.mk (s := V) g₁₂ = QuotientGroup.mk (g₁ * g₂) := by
          rw [(QuotientGroup.mk_surjective (h₁ * h₂)).choose_spec, QuotientGroup.mk_mul,
            (QuotientGroup.mk_surjective h₁).choose_spec, (QuotientGroup.mk_surjective h₂).choose_spec]
        exact (hconj_wd g₁₂ (g₁ * g₂) hg (Additive.toMul v)).trans (by
          change (g₁ * g₂) * (Additive.toMul v).1 * (g₁ * g₂)⁻¹ =
            g₁ * (g₂ * (Additive.toMul v).1 * g₂⁻¹) * g₁⁻¹; group) }
  have hact_mk : ∀ (g : G) (v : V),
      Additive.toMul (act (QuotientGroup.mk g) (Additive.ofMul v)) =
      ⟨g * v.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance v.1 v.2 g⟩ := fun g v => by
    apply Subtype.ext
    set g' := (QuotientGroup.mk_surjective (QuotientGroup.mk (s := V) g)).choose
    have hg' : QuotientGroup.mk (s := V) g' = QuotientGroup.mk g :=
      (QuotientGroup.mk_surjective (QuotientGroup.mk (s := V) g)).choose_spec
    exact hconj_wd g' g hg' v
  have hact_inj : Function.Injective act := by
    rw [injective_iff_map_eq_one]; intro h hh
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective h
    rw [QuotientGroup.eq_one_iff, ← hFaith, Subgroup.mem_centralizer_iff]
    intro v hv
    have h1 := hact_mk g ⟨v, hv⟩
    have h2 : act (QuotientGroup.mk g) (Additive.ofMul ⟨v, hv⟩) = Additive.ofMul ⟨v, hv⟩ := by rw [hh]; rfl
    rw [h2, toMul_ofMul] at h1
    have h3 : v = g * v * g⁻¹ := congr_arg Subtype.val h1
    calc v * g = (g * v * g⁻¹) * g := by rw [← h3]
      _ = g * v := by group
  -- Step 1: Bound d = 4!
  -- First, card H ∈ {60, 120}, so Sylow 2-subgroup of H has order 4 or 8, hence exp(P_H) ≤ 4, so exp(P) ≤ 8!
  have hH_card : Nat.card H = 60 ∨ Nat.card H = 120 := by
    have hmul := Subgroup.card_mul_index A
    rw [hA_card] at hmul
    rcases hH_idx with h1 | h2
    · left; rw [← hmul, h1, mul_one]
    · right; rw [← hmul, h2]
  have hd_le4 : d ≤ 4 := by
    by_contra hgt; push Not at hgt
    -- For d ≥ 5, Nat.card V = 2^d ≥ 32 > 2 * exp(P) (since exp(P_H) ≤ 4 ⇒ exp(P) ≤ 8 ⇒ 2 * exp(P) ≤ 16)!
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
    have hP_exp_le8 : Monoid.exponent P ≤ 8 := by
      -- Map P into H: its image is a 2-subgroup of H of order dividing 8 (since |H| ∈ {60, 120}),
      -- and cannot be C_8? Wait: even if its order is 8, its exponent divides 8? Wait: if |P_H| = 8, could exp(P_H) = 8?
      -- NO! Because when |H| = 120, U ≅ C_2^2 ≤ P_H (index 2 in P_H), so EVERY x ∈ P_H has x^2 ∈ U, so x^4 = (x^2)^2 = 1!!
      -- Hence exp(P_H) ∣ 4, so for every x ∈ P, x^4 ∈ V, so x^8 = (x^4)^2 = 1!!
      have hH_2pow4 : ∀ h : H, IsPElement 2 h → h ^ 4 = 1 := by
        intro h ⟨k, hk⟩
        have hh_pow : h ^ (2 ^ k) = 1 := by rw [← hk, pow_orderOf_eq_one]
        by_cases hA_mem : h ∈ A
        · -- orderOf ⟨h, hA_mem⟩ divides 2^k and 60, hence divides 4!
          have hdvd60 : orderOf (⟨h, hA_mem⟩ : A) ∣ 60 := by rw [← hA_card]; exact orderOf_dvd_natCard _
          have hdvd2k : orderOf (⟨h, hA_mem⟩ : A) ∣ 2 ^ k := by rw [← Subgroup.orderOf_coe, hk]
          have hdvd4 : orderOf (⟨h, hA_mem⟩ : A) ∣ 4 := by
            have h60 : 60 = 4 * 15 := by norm_num
            have hcop : Nat.Coprime (orderOf (⟨h, hA_mem⟩ : A)) 15 := by
              have : Nat.Coprime (2 ^ k) 15 := (by norm_num : Nat.Coprime 2 15).pow_left k
              exact this.coprime_dvd_left hdvd2k
            rw [h60] at hdvd60
            exact hcop.dvd_of_dvd_mul_right hdvd60
          have h4 := orderOf_dvd_iff_pow_eq_one.mp hdvd4
          exact congr_arg Subtype.val h4
        · -- h ∉ A, so A.index = 2, hence h^2 ∈ A! Since U ∈ Syl_2(A) has exponent 2,
          -- EVERY 2-element of A is conjugate into U, hence has square 1!!
          have hh2_A : h ^ 2 ∈ A := by
            rcases hH_idx with h1 | h2
            · exfalso; exact hA_mem ((Subgroup.index_eq_one.mp h1) ▸ Subgroup.mem_top h)
            · have hqcard : Nat.card (H ⧸ A) = 2 := by rw [Subgroup.index_eq_card] at h2; exact h2
              letI : Fintype (H ⧸ A) := Fintype.ofFinite _
              have hqpow : (QuotientGroup.mk (s := A) h) ^ 2 = 1 := by
                rw [← hqcard, Nat.card_eq_fintype_card]; exact pow_card_eq_one
              exact (QuotientGroup.eq_one_iff _).mp (by rwa [QuotientGroup.mk_pow])
          -- Show every 2-element of A has square 1 (since U ∈ Syl_2(A) has exponent 2)!
          have hA_2_sq1 : ∀ a : A, IsPElement 2 a → a ^ 2 = 1 := by
            intro a ha
            let UA : Subgroup A := U.subgroupOf A
            have hUA_p : IsPGroup 2 UA := fun x => ⟨1, Subtype.ext (Subtype.ext (by
              change x.1.1 ^ 2 = 1; exact congr_arg Subtype.val (hU_exp ⟨x.1.1, x.2⟩)))⟩
            have hUA_card : Nat.card UA = 4 := by
              have eUA : UA ≃ U :=
                { toFun := fun x => ⟨x.1.1, x.2⟩
                  invFun := fun x => ⟨⟨x.1, hU_le x.2⟩, x.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [Nat.card_congr eUA, hU_card]
            have hUA_ppart : Nat.card UA = pPart 2 (Nat.card A) := by
              rw [hUA_card, hA_card, show (60 : ℕ) = 2 ^ 2 * 15 by norm_num,
                pPart_prime_pow_mul_nc Nat.prime_two (by norm_num)]; norm_num
            let S0 : Sylow 2 A := sylowOfCardEqPPart UA hUA_p hUA_ppart
            have hcyc_p : IsPGroup 2 (Subgroup.zpowers a) := by
              intro z; rcases z.2 with ⟨n, hn⟩
              obtain ⟨t, ht⟩ := ha
              have ha_pow : a ^ (2 ^ t) = 1 := by rw [← ht, pow_orderOf_eq_one]
              refine ⟨t, Subtype.ext ?_⟩
              change z.1 ^ (2 ^ t) = 1
              rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha_pow, one_zpow]
            obtain ⟨S1, hS1⟩ := hcyc_p.exists_le_sylow
            obtain ⟨g, hg⟩ := MulAction.exists_smul_eq A S1 S0
            have hga : g * a * g⁻¹ ∈ UA := by
              have ha1 : a ∈ (S1 : Subgroup A) := hS1 (Subgroup.mem_zpowers a)
              have hga0 : g * a * g⁻¹ ∈ ((g • S1 : Sylow 2 A) : Subgroup A) := ⟨a, ha1, rfl⟩
              rw [hg] at hga0; exact hga0
            have hsq : (g * a * g⁻¹) ^ 2 = 1 :=
              Subtype.ext (by change ((g * a * g⁻¹).1) ^ 2 = 1; exact congr_arg Subtype.val (hU_exp ⟨(g * a * g⁻¹).1, hga⟩))
            rw [conj_pow] at hsq
            calc a ^ 2 = g⁻¹ * (g * a ^ 2 * g⁻¹) * g := by group
              _ = 1 := by rw [hsq]; group
          have hh2_p : IsPElement 2 (⟨h ^ 2, hh2_A⟩ : A) := by
            have hpow : (⟨h ^ 2, hh2_A⟩ : A) ^ (2 ^ k) = 1 := Subtype.ext (by
              change (h ^ 2) ^ (2 ^ k) = 1; rw [← pow_mul, mul_comm, pow_mul, hh_pow, one_pow])
            obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hpow)
            exact ⟨m, hm⟩
          have h4 := congr_arg Subtype.val (hA_2_sq1 ⟨h ^ 2, hh2_A⟩ hh2_p)
          simpa [← pow_mul] using h4
      have hP_pow8 : ∀ x : P, x ^ 8 = 1 := fun x => by
        apply Subtype.ext
        have hx_p : IsPElement 2 (QuotientGroup.mk (s := V) x.1) := by
          obtain ⟨k, hk⟩ := P.isPGroup' x
          have hpow : (QuotientGroup.mk (s := V) x.1) ^ (2 ^ k) = 1 := by
            rw [← QuotientGroup.mk_pow, ← Subgroup.coe_pow, congr_arg Subtype.val hk, Subgroup.coe_one, QuotientGroup.mk_one]
          obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hpow)
          exact ⟨m, hm⟩
        have hx4_V : x.1 ^ 4 ∈ V := by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact hH_2pow4 _ hx_p
        have hx8 : (x.1 ^ 4) ^ 2 = 1 := congr_arg Subtype.val (hVexp ⟨x.1 ^ 4, hx4_V⟩)
        simpa [← pow_mul] using hx8
      have hdvd8 : Monoid.exponent P ∣ 8 := Monoid.exponent_dvd_of_forall_pow_eq_one hP_pow8
      exact Nat.le_of_dvd (by norm_num) hdvd8
    have hV_exp_le2 : Monoid.exponent V ≤ 2 :=
      Nat.le_of_dvd (by norm_num) (Monoid.exponent_dvd_of_forall_pow_eq_one hVexp)
    have hP_nc : ¬ IsCyclic P := by
      intro hcyc
      have hV_le_P : V ≤ (P : Subgroup G) := hVp.le_sylow_of_normal P
      have hV_cyc : IsCyclic V := by
        let f : V →* P := Subgroup.inclusion hV_le_P
        let eV := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => Subgroup.inclusion_injective hV_le_P (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
        exact isCyclic_of_surjective eV.symm.toMonoidHom eV.symm.surjective
      obtain ⟨g, hg⟩ := hV_cyc.exists_generator
      have hd := orderOf_dvd_of_pow_eq_one (hVexp g)
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, hV_card_eq] at hd
      have hle := Nat.le_of_dvd (by norm_num) hd
      have : 2 ^ 5 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    have hV_gt : Monoid.exponent V * Monoid.exponent P < Nat.card V := by
      rw [hV_card_eq]
      have h1 : Monoid.exponent V * Monoid.exponent P ≤ 2 * 8 := Nat.mul_le_mul hV_exp_le2 hP_exp_le8
      have h2 : 2 ^ 5 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    -- By lem_2_3_centralizer_proved, G acts transitively on V \ {1}, so (2^d - 1) ∣ |H|!
    have htrans := ((lem_2_3_centralizer_proved 2 Nat.prime_two P hP_nc hloc2).2.2 V inferInstance hVp hVab).2.1 hV_gt |>.2
    obtain ⟨v0, hv0_ne⟩ : ∃ v0 : V, v0 ≠ 1 := by
      have : Nontrivial V := V.nontrivial_iff_ne_bot.mpr hVmin.2.1
      exact exists_ne 1
    -- Orbit of v0 under H has size 2^d - 1 and divides |H| ∈ {60, 120}; since 2^d - 1 is odd, (2^d - 1) ∣ 15!
    let actH : MulAction H V :=
      { smul := fun h v => Additive.toMul (act h (Additive.ofMul v))
        one_smul := fun v => by change Additive.toMul (act 1 (Additive.ofMul v)) = v; rw [map_one]; rfl
        mul_smul := fun a b v => by
          change Additive.toMul (act (a * b) (Additive.ofMul v)) = Additive.toMul (act a (Additive.ofMul (Additive.toMul (act b (Additive.ofMul v)))))
          rw [map_mul, ofMul_toMul]; rfl }
    have horb : ∀ v : V, v ≠ 1 → v ∈ MulAction.orbit H v0 := fun v hv => by
      obtain ⟨g, hg⟩ := htrans v0.1 v.1 v0.2 v.2 (fun h => hv0_ne (Subtype.ext h)) (fun h => hv (Subtype.ext h))
      refine ⟨QuotientGroup.mk g, ?_⟩
      change Additive.toMul (act (QuotientGroup.mk g) (Additive.ofMul v0)) = v
      rw [hact_mk]; exact Subtype.ext hg
    have horb_card : Nat.card (MulAction.orbit H v0) = 2 ^ d - 1 := by
      letI : Fintype V := Fintype.ofFinite V
      have hset : (MulAction.orbit H v0 : Set V) = {v : V | v ≠ 1} := by
        ext v; constructor
        · rintro ⟨h, rfl⟩ h1
          change Additive.toMul (act h (Additive.ofMul v0)) = 1 at h1
          have h0 : act h (Additive.ofMul v0) = 0 := by
            apply Additive.toMul.injective; simpa using h1
          exact hv0_ne (by
            have := (act h).injective (h0.trans (map_zero (act h)).symm)
            simpa using congr_arg Additive.toMul this)
        · exact horb v
      rw [hset, Nat.card_eq_fintype_card]
      change Fintype.card {v : V // ¬ (v = 1)} = 2 ^ d - 1
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hV_card_eq]
    have hdvd_H : (2 ^ d - 1) ∣ Nat.card H := by
      rw [← horb_card, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H v0)]
      exact Subgroup.card_quotient_dvd_card _
    have hge31 : 31 ≤ 2 ^ d - 1 := by
      have : 2 ^ 5 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    have hodd_d : Nat.Coprime (2 ^ d - 1) 8 := by
      have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
      have hcop2 : Nat.Coprime (2 ^ d - 1) 2 := by
        rw [Nat.coprime_two_right]; obtain ⟨m, hm⟩ := h2d
        rw [Nat.odd_iff]; omega
      exact hcop2.pow_right 3
    have hdvd15 : (2 ^ d - 1) ∣ 15 := by
      rcases hH_card with h60 | h120
      · rw [h60] at hdvd_H
        have : (2 ^ d - 1) ∣ 8 * 15 := dvd_trans hdvd_H (by norm_num)
        exact hodd_d.dvd_of_dvd_mul_left this
      · rw [h120] at hdvd_H
        exact hodd_d.dvd_of_dvd_mul_left (by simpa [show (120 : ℕ) = 8 * 15 by norm_num] using hdvd_H)
    have hle15 := Nat.le_of_dvd (by norm_num) hdvd15
    omega
  -- Step 2: By Cauchy, A has an element γ of order 5; on Additive V, t^5 - 1 = (t - 1)(t^4 + t^3 + t^2 + t + 1)
  -- with t^4 + t^3 + t^2 + t + 1 irreducible over ZMod 2, and dim C_V(γ) ≤ 1, forcing d = 4!
  have hd_eq4 : d = 4 := by
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h5_dvd : 5 ∣ Nat.card A := by rw [hA_card]; norm_num
    obtain ⟨γA, hγA_ord⟩ := exists_prime_orderOf_dvd_natCard 5 h5_dvd
    let γ : H := γA.1
    have hγ_ord : orderOf γ = 5 := by rw [Subgroup.orderOf_coe, hγA_ord]
    obtain ⟨yγ, hyγ_mk, hyγ_ord⟩ := lift_odd_prime_across_2group V hVp 5 (by decide) (by norm_num) γ hγ_ord
    have hfix_le2 : Nat.card {v : V // yγ * v.1 * yγ⁻¹ = v.1} ≤ 2 :=
      odd_prime_fixes_le_one_dim hF V hVp hVab hVexp 5 (by decide) (by norm_num) yγ hyγ_ord
    have hfix_sub : ∀ v : V, act γ (Additive.ofMul v) = Additive.ofMul v ↔ yγ * v.1 * yγ⁻¹ = v.1 := fun v => by
      rw [← hyγ_mk]
      constructor
      · intro h; have h1 := hact_mk yγ v; rw [h, toMul_ofMul] at h1; exact (congr_arg Subtype.val h1).symm
      · intro h; apply Additive.toMul.injective; rw [hact_mk, toMul_ofMul]; exact Subtype.ext h
    -- The set of fixed points of act γ in V has size ≤ 2, and every non-fixed orbit has size 5!
    -- So |V| ≡ |Fix| (mod 5), i.e. 2^d % 5 = |Fix| % 5 with 1 ≤ |Fix| ≤ 2!
    let Gγ := Subgroup.zpowers (act γ)
    have hGγ_card : Nat.card Gγ = 5 := by
      rw [Nat.card_zpowers, orderOf_injective act hact_inj γ, hγ_ord]
    have hGγ_p : IsPGroup 5 Gγ :=
      IsPGroup.of_card (by rw [hGγ_card, pow_one])
    letI : MulAction Gγ V :=
      { smul := fun g v => Additive.toMul (g.1 (Additive.ofMul v))
        one_smul := fun v => by change Additive.toMul ((1 : Gγ).1 (Additive.ofMul v)) = v; simp
        mul_smul := fun a b v => by
          change Additive.toMul ((a * b).1 (Additive.ofMul v)) =
            Additive.toMul (a.1 (Additive.ofMul (Additive.toMul (b.1 (Additive.ofMul v)))))
          simp [Subgroup.coe_mul] }
    have hmod5 : Nat.card V ≡ Nat.card (MulAction.fixedPoints Gγ V) [MOD 5] :=
      hGγ_p.card_modEq_card_fixedPoints V
    have hfix_eq : Nat.card (MulAction.fixedPoints Gγ V) = Nat.card {v : V // yγ * v.1 * yγ⁻¹ = v.1} := by
      refine Nat.card_congr
        { toFun := fun v => ⟨v.1, (hfix_sub v.1).mp (by
            have hfx := v.2 ⟨act γ, Subgroup.mem_zpowers (act γ)⟩
            change Additive.toMul (act γ (Additive.ofMul v.1)) = v.1 at hfx
            exact Additive.toMul.injective (by simpa using hfx))⟩
          invFun := fun v => ⟨v.1, by
            rintro ⟨g, hg⟩
            rcases Subgroup.mem_zpowers_iff.mp hg with ⟨n, rfl⟩
            change Additive.toMul (((act γ) ^ n) (Additive.ofMul v.1)) = v.1
            have h1 : act γ (Additive.ofMul v.1) = Additive.ofMul v.1 := (hfix_sub v.1).mpr v.2
            have hpow : ∀ m : ℤ, ((act γ) ^ m) (Additive.ofMul v.1) = Additive.ofMul v.1 := fun m => by
              have hnat : ∀ k : ℕ, ((act γ) ^ k) (Additive.ofMul v.1) = Additive.ofMul v.1 := fun k => by
                induction k with
                | zero => rfl
                | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, ih, h1]
              cases m with
              | ofNat k => exact hnat k
              | negSucc k =>
                have hinv : (act γ)⁻¹ (Additive.ofMul v.1) = Additive.ofMul v.1 :=
                  (act γ).injective (by change (act γ) ((act γ).symm _) = _; rw [LinearEquiv.apply_symm_apply, h1])
                have hnat' : ∀ k : ℕ, ((act γ)⁻¹ ^ k) (Additive.ofMul v.1) = Additive.ofMul v.1 := fun k => by
                  induction k with
                  | zero => rfl
                  | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, ih, hinv]
                rw [zpow_negSucc, ← inv_pow]; exact hnat' (k + 1)
            rw [hpow n, toMul_ofMul]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hfix_pos : 1 ≤ Nat.card {v : V // yγ * v.1 * yγ⁻¹ = v.1} := by
      have : Nonempty {v : V // yγ * v.1 * yγ⁻¹ = v.1} := ⟨⟨1, by simp⟩⟩
      exact Nat.card_pos
    rw [hV_card_eq, hfix_eq] at hmod5
    -- Now 2^d ≡ k [MOD 5] with 1 ≤ k ≤ 2 and d ≤ 4!
    -- Check d ∈ {0, 1, 2, 3, 4}: d=0 impossible (V ≠ ⊥); d=1 → 2^1 = 2 (then V = C_2, central! Contradicts hVncent);
    -- d=2 → 2^2 = 4 ∉ {1, 2} mod 5; d=3 → 2^3 = 8 ≡ 3 ∉ {1, 2} mod 5; d=4 → 2^4 = 16 ≡ 1 (YES)!
    have hd_ge2 : 2 ≤ d := by
      by_contra hlt; push Not at hlt
      interval_cases d
      · simp at hV_card_eq; exact hVmin.2.1 hV_card_eq
      · -- |V| = 2 ⇒ V ≤ center G, contradicting hVncent!
        simp only [pow_one] at hV_card_eq
        apply hVncent; intro v hv
        rw [Subgroup.mem_center_iff]; intro g
        have hconj_v : g * v * g⁻¹ ∈ V := Subgroup.Normal.conj_mem inferInstance v hv g
        by_cases hv1 : v = 1
        · subst hv1; simp
        · have hne1 : g * v * g⁻¹ ≠ 1 := fun h => hv1 (by
            calc v = g⁻¹ * (g * v * g⁻¹) * g := by group
              _ = 1 := by rw [h]; group)
          have heq : (⟨g * v * g⁻¹, hconj_v⟩ : V) = ⟨v, hv⟩ := by
            letI : Fintype V := Fintype.ofFinite V
            have hfc : Fintype.card V = 2 := by rwa [← Nat.card_eq_fintype_card]
            by_contra hne
            have hne_val : g * v * g⁻¹ ≠ v := fun h => hne (Subtype.ext h)
            have h3 : ({(1 : V), ⟨v, hv⟩, ⟨g * v * g⁻¹, hconj_v⟩} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [Subtype.ext_iff, hv1, hne_val.symm]
              · simp [Subtype.ext_iff, hv1, hne1, Ne.symm hv1, Ne.symm hne1]
            have hle : ({(1 : V), ⟨v, hv⟩, ⟨g * v * g⁻¹, hconj_v⟩} : Finset V).card ≤ Fintype.card V :=
              Finset.card_le_univ _
            omega
          have h3 : g * v * g⁻¹ = v := congr_arg Subtype.val heq
          calc g * v = (g * v * g⁻¹) * g := by group
            _ = v * g := by rw [h3]
    have hd_cases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hd_cases with hd2 | hd3 | hd4
    · exfalso; rw [hd2, Nat.ModEq] at hmod5; norm_num at hmod5; omega
    · exfalso; rw [hd3, Nat.ModEq] at hmod5; norm_num at hmod5; omega
    · exact hd4
  -- Step 3: Show EVERY element of order 3 in A has NO nonzero fixed points on V (so τ^2 + τ + 1 = 0 on V)!
  have hord3_nfix : ∀ t : H, orderOf t = 3 → ∀ v : Additive V, act t v = v → v = 0 := by
    intro t ht_ord
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨yt, hyt_mk, hyt_ord⟩ := lift_odd_prime_across_2group V hVp 3 (by decide) (by norm_num) t ht_ord
    have hfix_le2 : Nat.card {v : V // yt * v.1 * yt⁻¹ = v.1} ≤ 2 :=
      odd_prime_fixes_le_one_dim hF V hVp hVab hVexp 3 (by decide) (by norm_num) yt hyt_ord
    let Gt := Subgroup.zpowers (act t)
    have hGt_card : Nat.card Gt = 3 := by
      rw [Nat.card_zpowers, orderOf_injective act hact_inj t, ht_ord]
    have hGt_p : IsPGroup 3 Gt := IsPGroup.of_card (by rw [hGt_card, pow_one])
    letI : MulAction Gt V :=
      { smul := fun g v => Additive.toMul (g.1 (Additive.ofMul v))
        one_smul := fun v => by change Additive.toMul ((1 : Gt).1 (Additive.ofMul v)) = v; simp
        mul_smul := fun a b v => by
          change Additive.toMul ((a * b).1 (Additive.ofMul v)) =
            Additive.toMul (a.1 (Additive.ofMul (Additive.toMul (b.1 (Additive.ofMul v)))))
          simp [Subgroup.coe_mul] }
    have hmod3 : Nat.card V ≡ Nat.card (MulAction.fixedPoints Gt V) [MOD 3] :=
      hGt_p.card_modEq_card_fixedPoints V
    have hfix_sub : ∀ v : V, act t (Additive.ofMul v) = Additive.ofMul v ↔ yt * v.1 * yt⁻¹ = v.1 := fun v => by
      rw [← hyt_mk]
      constructor
      · intro h; have h1 := hact_mk yt v; rw [h, toMul_ofMul] at h1; exact (congr_arg Subtype.val h1).symm
      · intro h; apply Additive.toMul.injective; rw [hact_mk, toMul_ofMul]; exact Subtype.ext h
    have hfix_eq : Nat.card (MulAction.fixedPoints Gt V) = Nat.card {v : V // yt * v.1 * yt⁻¹ = v.1} := by
      refine Nat.card_congr
        { toFun := fun v => ⟨v.1, (hfix_sub v.1).mp (by
            have hfx := v.2 ⟨act t, Subgroup.mem_zpowers (act t)⟩
            change Additive.toMul (act t (Additive.ofMul v.1)) = v.1 at hfx
            exact Additive.toMul.injective (by simpa using hfx))⟩
          invFun := fun v => ⟨v.1, by
            rintro ⟨g, hg⟩
            rcases Subgroup.mem_zpowers_iff.mp hg with ⟨n, rfl⟩
            change Additive.toMul (((act t) ^ n) (Additive.ofMul v.1)) = v.1
            have h1 : act t (Additive.ofMul v.1) = Additive.ofMul v.1 := (hfix_sub v.1).mpr v.2
            have hpow : ∀ m : ℤ, ((act t) ^ m) (Additive.ofMul v.1) = Additive.ofMul v.1 := fun m => by
              have hnat : ∀ k : ℕ, ((act t) ^ k) (Additive.ofMul v.1) = Additive.ofMul v.1 := fun k => by
                induction k with
                | zero => rfl
                | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, ih, h1]
              cases m with
              | ofNat k => exact hnat k
              | negSucc k =>
                have hinv : (act t)⁻¹ (Additive.ofMul v.1) = Additive.ofMul v.1 :=
                  (act t).injective (by change (act t) ((act t).symm _) = _; rw [LinearEquiv.apply_symm_apply, h1])
                have hnat' : ∀ k : ℕ, ((act t)⁻¹ ^ k) (Additive.ofMul v.1) = Additive.ofMul v.1 := fun k => by
                  induction k with
                  | zero => rfl
                  | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, ih, hinv]
                rw [zpow_negSucc, ← inv_pow]; exact hnat' (k + 1)
            rw [hpow n, toMul_ofMul]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hfix_pos : 1 ≤ Nat.card {v : V // yt * v.1 * yt⁻¹ = v.1} := by
      have : Nonempty {v : V // yt * v.1 * yt⁻¹ = v.1} := ⟨⟨1, by simp⟩⟩
      exact Nat.card_pos
    rw [hV_card_eq, hd_eq4, hfix_eq] at hmod3
    -- 16 ≡ 1 (mod 3) and 1 ≤ |Fix| ≤ 2 ⇒ |Fix| = 1!
    have hfix_eq1 : Nat.card {v : V // yt * v.1 * yt⁻¹ = v.1} = 1 := by
      rw [Nat.ModEq] at hmod3; norm_num at hmod3; omega
    intro v hv
    have h1 : (⟨Additive.toMul v, (hfix_sub (Additive.toMul v)).mp (by simpa using hv)⟩ : {x : V // yt * x.1 * yt⁻¹ = x.1}) =
        ⟨1, by simp⟩ := (Nat.card_eq_one_iff_unique.mp hfix_eq1).1.elim _ _
    exact Additive.toMul.injective (congr_arg Subtype.val h1)
  have hord5_nfix : ∀ t : H, orderOf t = 5 → ∀ v : Additive V, act t v = v → v = 0 := by
    intro t ht_ord
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨yt, hyt_mk, hyt_ord⟩ := lift_odd_prime_across_2group V hVp 5 (by decide) (by norm_num) t ht_ord
    have hfix_le2 : Nat.card {v : V // yt * v.1 * yt⁻¹ = v.1} ≤ 2 :=
      odd_prime_fixes_le_one_dim hF V hVp hVab hVexp 5 (by decide) (by norm_num) yt hyt_ord
    let Gt := Subgroup.zpowers (act t)
    have hGt_card : Nat.card Gt = 5 := by
      rw [Nat.card_zpowers, orderOf_injective act hact_inj t, ht_ord]
    have hGt_p : IsPGroup 5 Gt := IsPGroup.of_card (by rw [hGt_card, pow_one])
    letI : MulAction Gt V :=
      { smul := fun g v => Additive.toMul (g.1 (Additive.ofMul v))
        one_smul := fun v => by change Additive.toMul ((1 : Gt).1 (Additive.ofMul v)) = v; simp
        mul_smul := fun a b v => by
          change Additive.toMul ((a * b).1 (Additive.ofMul v)) =
            Additive.toMul (a.1 (Additive.ofMul (Additive.toMul (b.1 (Additive.ofMul v)))))
          simp [Subgroup.coe_mul] }
    have hmod5 : Nat.card V ≡ Nat.card (MulAction.fixedPoints Gt V) [MOD 5] :=
      hGt_p.card_modEq_card_fixedPoints V
    have hfix_sub : ∀ v : V, act t (Additive.ofMul v) = Additive.ofMul v ↔ yt * v.1 * yt⁻¹ = v.1 := fun v => by
      rw [← hyt_mk]
      constructor
      · intro h; have h1 := hact_mk yt v; rw [h, toMul_ofMul] at h1; exact (congr_arg Subtype.val h1).symm
      · intro h; apply Additive.toMul.injective; rw [hact_mk, toMul_ofMul]; exact Subtype.ext h
    have hfix_eq : Nat.card (MulAction.fixedPoints Gt V) = Nat.card {v : V // yt * v.1 * yt⁻¹ = v.1} := by
      refine Nat.card_congr
        { toFun := fun v => ⟨v.1, (hfix_sub v.1).mp (by
            have hfx := v.2 ⟨act t, Subgroup.mem_zpowers (act t)⟩
            change Additive.toMul (act t (Additive.ofMul v.1)) = v.1 at hfx
            exact Additive.toMul.injective (by simpa using hfx))⟩
          invFun := fun v => ⟨v.1, by
            rintro ⟨g, hg⟩
            rcases Subgroup.mem_zpowers_iff.mp hg with ⟨n, rfl⟩
            change Additive.toMul (((act t) ^ n) (Additive.ofMul v.1)) = v.1
            have h1 : act t (Additive.ofMul v.1) = Additive.ofMul v.1 := (hfix_sub v.1).mpr v.2
            have hpow : ∀ m : ℤ, ((act t) ^ m) (Additive.ofMul v.1) = Additive.ofMul v.1 := fun m => by
              have hnat : ∀ k : ℕ, ((act t) ^ k) (Additive.ofMul v.1) = Additive.ofMul v.1 := fun k => by
                induction k with
                | zero => rfl
                | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, ih, h1]
              cases m with
              | ofNat k => exact hnat k
              | negSucc k =>
                have hinv : (act t)⁻¹ (Additive.ofMul v.1) = Additive.ofMul v.1 :=
                  (act t).injective (by change (act t) ((act t).symm _) = _; rw [LinearEquiv.apply_symm_apply, h1])
                have hnat' : ∀ k : ℕ, ((act t)⁻¹ ^ k) (Additive.ofMul v.1) = Additive.ofMul v.1 := fun k => by
                  induction k with
                  | zero => rfl
                  | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, ih, hinv]
                rw [zpow_negSucc, ← inv_pow]; exact hnat' (k + 1)
            rw [hpow n, toMul_ofMul]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hfix_pos : 1 ≤ Nat.card {v : V // yt * v.1 * yt⁻¹ = v.1} := by
      have : Nonempty {v : V // yt * v.1 * yt⁻¹ = v.1} := ⟨⟨1, by simp⟩⟩
      exact Nat.card_pos
    rw [hV_card_eq, hd_eq4, hfix_eq] at hmod5
    have hfix_eq1 : Nat.card {v : V // yt * v.1 * yt⁻¹ = v.1} = 1 := by
      rw [Nat.ModEq] at hmod5; norm_num at hmod5; omega
    intro v hv
    have h1 : (⟨Additive.toMul v, (hfix_sub (Additive.toMul v)).mp (by simpa using hv)⟩ : {x : V // yt * x.1 * yt⁻¹ = x.1}) =
        ⟨1, by simp⟩ := (Nat.card_eq_one_iff_unique.mp hfix_eq1).1.elim _ _
    exact Additive.toMul.injective (congr_arg Subtype.val h1)
  -- Helper: any τ-invariant subspace W ≤ Additive V has EVEN finrank (hence finrank ∈ {0, 2, 4})!
  have hτ_inv_even : ∀ (t : H), orderOf t = 3 → ∀ (W : Submodule (ZMod 2) (Additive V)),
      (∀ w ∈ W, act t w ∈ W) → Even (Module.finrank (ZMod 2) W) := fun t ht_ord W hW_inv => by
    -- |W| = 2^(finrank W) ≡ |Fix_t(W)| = 1 (mod 3), so finrank W is EVEN!
    let Gt := Subgroup.zpowers (act t)
    have hGt_card : Nat.card Gt = 3 := by rw [Nat.card_zpowers, orderOf_injective act hact_inj t, ht_ord]
    have hGt_p : IsPGroup 3 Gt := by
      haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact IsPGroup.of_card (by rw [hGt_card, pow_one])
    have hW_pow : ∀ (g : Gt) (w : W), g.1 w.1 ∈ W := fun g w => by
      rcases Subgroup.mem_zpowers_iff.mp g.2 with ⟨n, hn⟩
      rw [← hn]
      have hnat : ∀ k : ℕ, ((act t) ^ k) w.1 ∈ W := fun k => by
        induction k with
        | zero => exact w.2
        | succ k ih => rw [pow_succ', LinearEquiv.mul_apply]; exact hW_inv _ ih
      have hinv : ∀ w' ∈ W, (act t)⁻¹ w' ∈ W := fun w' hw' => by
        have ht3 : (act t) ^ 3 = 1 := by rw [← map_pow, ← ht_ord, pow_orderOf_eq_one, map_one]
        have heq : (act t)⁻¹ = (act t) ^ 2 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, ht3])
        rw [heq]; exact hW_inv _ (hW_inv _ hw')
      cases n with
      | ofNat k => exact hnat k
      | negSucc k =>
        rw [zpow_negSucc, ← inv_pow]
        have hnat' : ∀ k : ℕ, ((act t)⁻¹ ^ k) w.1 ∈ W := fun k => by
          induction k with
          | zero => exact w.2
          | succ k ih => rw [pow_succ', LinearEquiv.mul_apply]; exact hinv _ ih
        exact hnat' (k + 1)
    letI : MulAction Gt W :=
      { smul := fun g w => ⟨g.1 w.1, hW_pow g w⟩
        one_smul := fun w => Subtype.ext (by change (1 : Gt).1 w.1 = w.1; simp)
        mul_smul := fun a b w => Subtype.ext (by change (a * b).1 w.1 = a.1 (b.1 w.1); simp [Subgroup.coe_mul]) }
    have hmod3 : Nat.card W ≡ Nat.card (MulAction.fixedPoints Gt W) [MOD 3] := by
      haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact hGt_p.card_modEq_card_fixedPoints W
    have hfix1 : Nat.card (MulAction.fixedPoints Gt W) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b => ?_⟩, ⟨⟨0, fun g => Subtype.ext (map_zero g.1)⟩⟩⟩
      have ha0 : a.1.1 = 0 := hord3_nfix t ht_ord a.1.1 (congr_arg Subtype.val (a.2 ⟨act t, Subgroup.mem_zpowers _⟩))
      have hb0 : b.1.1 = 0 := hord3_nfix t ht_ord b.1.1 (congr_arg Subtype.val (b.2 ⟨act t, Subgroup.mem_zpowers _⟩))
      exact Subtype.ext (Subtype.ext (ha0.trans hb0.symm))
    have hW_card : Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
      have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)
      rwa [Nat.card_zmod] at h1
    rw [hW_card, hfix1, Nat.ModEq] at hmod3
    -- 2^m % 3 = 1 ↔ Even m!
    have hm_le : Module.finrank (ZMod 2) W ≤ 4 := by
      rw [← hd_eq4]; exact Submodule.finrank_le W
    set m := Module.finrank (ZMod 2) W
    interval_cases m <;> simp_all [Nat.even_iff]
  -- Similarly, any order-5 element t has NO 3-dimensional invariant subspace W (2^3 = 8 ≡ 3 ≢ 1 mod 5)!
  have hord5_not_dim3 : ∀ (t : H), orderOf t = 5 → ∀ (W : Submodule (ZMod 2) (Additive V)),
      (∀ w ∈ W, act t w ∈ W) → Module.finrank (ZMod 2) W ≠ 3 := fun t ht_ord W hW_inv hdim3 => by
    let Gt := Subgroup.zpowers (act t)
    have hGt_card : Nat.card Gt = 5 := by rw [Nat.card_zpowers, orderOf_injective act hact_inj t, ht_ord]
    have hGt_p : IsPGroup 5 Gt := by
      haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact IsPGroup.of_card (by rw [hGt_card, pow_one])
    have hW_pow : ∀ (g : Gt) (w : W), g.1 w.1 ∈ W := fun g w => by
      rcases Subgroup.mem_zpowers_iff.mp g.2 with ⟨n, hn⟩
      rw [← hn]
      have hnat : ∀ k : ℕ, ((act t) ^ k) w.1 ∈ W := fun k => by
        induction k with
        | zero => exact w.2
        | succ k ih => rw [pow_succ', LinearEquiv.mul_apply]; exact hW_inv _ ih
      have hinv : ∀ w' ∈ W, (act t)⁻¹ w' ∈ W := fun w' hw' => by
        have ht5 : (act t) ^ 5 = 1 := by rw [← map_pow, ← ht_ord, pow_orderOf_eq_one, map_one]
        have heq : (act t)⁻¹ = (act t) ^ 4 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, ht5])
        rw [heq]; exact hW_inv _ (hW_inv _ (hW_inv _ (hW_inv _ hw')))
      cases n with
      | ofNat k => exact hnat k
      | negSucc k =>
        rw [zpow_negSucc, ← inv_pow]
        have hnat' : ∀ k : ℕ, ((act t)⁻¹ ^ k) w.1 ∈ W := fun k => by
          induction k with
          | zero => exact w.2
          | succ k ih => rw [pow_succ', LinearEquiv.mul_apply]; exact hinv _ ih
        exact hnat' (k + 1)
    letI : MulAction Gt W :=
      { smul := fun g w => ⟨g.1 w.1, hW_pow g w⟩
        one_smul := fun w => Subtype.ext (by change (1 : Gt).1 w.1 = w.1; simp)
        mul_smul := fun a b w => Subtype.ext (by change (a * b).1 w.1 = a.1 (b.1 w.1); simp [Subgroup.coe_mul]) }
    have hmod5 : Nat.card W ≡ Nat.card (MulAction.fixedPoints Gt W) [MOD 5] := by
      haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact hGt_p.card_modEq_card_fixedPoints W
    have hfix1 : Nat.card (MulAction.fixedPoints Gt W) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b => ?_⟩, ⟨⟨0, fun g => Subtype.ext (map_zero g.1)⟩⟩⟩
      have ha0 : a.1.1 = 0 := hord5_nfix t ht_ord a.1.1 (congr_arg Subtype.val (a.2 ⟨act t, Subgroup.mem_zpowers _⟩))
      have hb0 : b.1.1 = 0 := hord5_nfix t ht_ord b.1.1 (congr_arg Subtype.val (b.2 ⟨act t, Subgroup.mem_zpowers _⟩))
      exact Subtype.ext (Subtype.ext (ha0.trans hb0.symm))
    have hW_card : Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
      have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)
      rwa [Nat.card_zmod] at h1
    rw [hW_card, hdim3, hfix1, Nat.ModEq] at hmod5
    norm_num at hmod5
  -- Step 4: Analyze U = {1, u1, u2, u3} and X := C_V(U) (dim 2)!
  let u2 : H := τ * u1 * τ⁻¹
  let u3 : H := τ ^ 2 * u1 * (τ ^ 2)⁻¹
  have hu1_ne_u2 : u1 ≠ u2 := Ne.symm hτ_nfix
  have hu2 : u2 ∈ U := hτ_norm u1 hu1
  have hu3 : u3 ∈ U := by
    change τ ^ 2 * u1 * (τ ^ 2)⁻¹ ∈ U
    have : τ ^ 2 * u1 * (τ ^ 2)⁻¹ = τ * u2 * τ⁻¹ := by dsimp only [u2]; rw [sq]; group
    rw [this]; exact hτ_norm u2 hu2
  have hτ_cubed : τ ^ 3 = 1 := by rw [← hτ_ord, pow_orderOf_eq_one]
  have hu2_ne1 : u2 ≠ 1 := fun h => hu1_ne (by
    calc u1 = τ⁻¹ * u2 * τ := by dsimp only [u2]; group
      _ = 1 := by rw [h]; group)
  have hu3_ne1 : u3 ≠ 1 := fun h => hu1_ne (by
    calc u1 = (τ ^ 2)⁻¹ * u3 * (τ ^ 2) := by dsimp only [u3]; group
      _ = 1 := by rw [h]; group)
  have hu1_sq : u1 ^ 2 = 1 := congr_arg Subtype.val (hU_exp ⟨u1, hu1⟩)
  have hu2_sq : u2 ^ 2 = 1 := congr_arg Subtype.val (hU_exp ⟨u2, hu2⟩)
  have hu3_sq : u3 ^ 2 = 1 := congr_arg Subtype.val (hU_exp ⟨u3, hu3⟩)
  have hU_ab : ∀ x y : U, x * y = y * x := fun x y => by
    have h1 : (x * y) * (x * y) = 1 := by rw [← sq]; exact hU_exp (x * y)
    have hx : x * x = 1 := by rw [← sq]; exact hU_exp x
    have hy : y * y = 1 := by rw [← sq]; exact hU_exp y
    calc x * y = x * ((x * y) * (x * y)) * y := by rw [h1, mul_one]
      _ = (x * x) * y * x * (y * y) := by group
      _ = y * x := by rw [hx, hy, one_mul, mul_one]
  have hu3_ne_u1 : u3 ≠ u1 := fun h => hτ_nfix (by
    have h1 : τ * u3 * τ⁻¹ = u1 := by
      dsimp only [u3]
      calc τ * (τ ^ 2 * u1 * (τ ^ 2)⁻¹) * τ⁻¹ = τ ^ 3 * u1 * (τ ^ 3)⁻¹ := by
            rw [pow_succ' τ 2]; group
        _ = u1 := by rw [hτ_cubed]; group
    rw [h] at h1; exact h1)
  have hu3_ne_u2 : u3 ≠ u2 := fun h => hτ_nfix (by
    dsimp only [u2, u3] at h
    have h1 : τ⁻¹ * (τ ^ 2 * u1 * (τ ^ 2)⁻¹) * τ = τ⁻¹ * (τ * u1 * τ⁻¹) * τ := by rw [h]
    have hL : τ⁻¹ * (τ ^ 2 * u1 * (τ ^ 2)⁻¹) * τ = τ * u1 * τ⁻¹ := by rw [sq]; group
    have hR : τ⁻¹ * (τ * u1 * τ⁻¹) * τ = u1 := by group
    rw [hL, hR] at h1; exact h1)
  have hu123 : u1 * u2 * u3 = 1 := by
    -- U has 4 distinct elements {1, u1, u2, u3}; u1 * u2 ∈ U \ {1, u1, u2}, so u1 * u2 = u3!
    have hu12_U : u1 * u2 ∈ U := U.mul_mem hu1 hu2
    have hu12_ne1 : u1 * u2 ≠ 1 := fun h => hτ_nfix (by
      calc u2 = u1 * (u1 * u2) := by rw [← mul_assoc, ← sq, hu1_sq, one_mul]
        _ = u1 := by rw [h, mul_one])
    have hu12_ne_u1 : u1 * u2 ≠ u1 := fun h => hu2_ne1 (mul_left_cancel (h.trans (mul_one u1).symm))
    have hu12_ne_u2 : u1 * u2 ≠ u2 := fun h => hu1_ne (mul_right_cancel (h.trans (one_mul u2).symm))
    letI : Fintype U := Fintype.ofFinite U
    have hU_fcard : Fintype.card U = 4 := by rwa [← Nat.card_eq_fintype_card]
    let S4 : Finset U := {1, ⟨u1, hu1⟩, ⟨u2, hu2⟩, ⟨u3, hu3⟩}
    have hS4_card : S4.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Subtype.ext_iff, Ne.symm hu3_ne_u2]
      · simp [Subtype.ext_iff, hu1_ne_u2, Ne.symm hu3_ne_u1]
      · simp [Subtype.ext_iff, Ne.symm hu1_ne, Ne.symm hu2_ne1, Ne.symm hu3_ne1]
    have hS4_univ : S4 = Finset.univ := Finset.eq_univ_of_card S4 (by rw [hS4_card, hU_fcard])
    have hmem : (⟨u1 * u2, hu12_U⟩ : U) ∈ S4 := by rw [hS4_univ]; exact Finset.mem_univ _
    simp only [S4, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
    have heq3 : u1 * u2 = u3 := by
      rcases hmem with h | h | h | h
      · exact absurd h hu12_ne1
      · exact absurd h hu12_ne_u1
      · exact absurd h hu12_ne_u2
      · exact h
    rw [heq3, ← sq, hu3_sq]
  -- Define X := C_V(U) as a Submodule (ZMod 2) (Additive V), and show finrank X = 2!
  let Xmod : Submodule (ZMod 2) (Additive V) :=
    { carrier := {v | ∀ u : U, act u.1 v = v}
      zero_mem' := fun u => map_zero (act u.1)
      add_mem' := fun {a b} ha hb u => by rw [map_add, ha u, hb u]
      smul_mem' := fun c {a} ha u => by rw [map_smul, ha u] }
  have hX_τ_inv : ∀ v ∈ Xmod, act τ v ∈ Xmod := fun v hv u => by
    have hconj : u.1 * τ = τ * (τ⁻¹ * u.1 * τ) := by group
    have hu' : τ⁻¹ * u.1 * τ ∈ U := by
      have : τ⁻¹ * u.1 * τ = τ ^ 2 * u.1 * (τ ^ 2)⁻¹ := by
        have h1 : τ⁻¹ = τ ^ 2 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, hτ_cubed])
        have h2 : (τ ^ 2)⁻¹ = τ := by rw [← h1, inv_inv]
        rw [h1, h2]
      rw [this]
      have : τ ^ 2 * u.1 * (τ ^ 2)⁻¹ = τ * (τ * u.1 * τ⁻¹) * τ⁻¹ := by rw [sq]; group
      rw [this]; exact hτ_norm _ (hτ_norm u.1 u.2)
    change (act u.1 * act τ) v = act τ v
    rw [← map_mul, hconj, map_mul, LinearEquiv.mul_apply, hv ⟨_, hu'⟩]
  have hX_ne_bot : Xmod ≠ ⊥ := by
    -- U is a 2-group acting on the 2-group V ≠ 1, so C_V(U) ≠ 1!
    have hUp : IsPGroup 2 U := fun u => ⟨1, by rw [pow_one]; exact hU_exp u⟩
    letI : MulAction U V :=
      { smul := fun u v => Additive.toMul (act u.1 (Additive.ofMul v))
        one_smul := fun v => by change Additive.toMul (act (1 : U).1 (Additive.ofMul v)) = v; simp
        mul_smul := fun a b v => by
          change Additive.toMul (act (a * b).1 (Additive.ofMul v)) =
            Additive.toMul (act a.1 (Additive.ofMul (Additive.toMul (act b.1 (Additive.ofMul v)))))
          simp [Subgroup.coe_mul] }
    have h2_dvd : 2 ∣ Nat.card V := by rw [hV_card_eq, hd_eq4]; norm_num
    have h1_fix : (1 : V) ∈ MulAction.fixedPoints U V := fun u => by
      change Additive.toMul (act u.1 (Additive.ofMul 1)) = 1
      have : Additive.ofMul (1 : V) = 0 := rfl
      rw [this, map_zero]; rfl
    obtain ⟨v, hv_fix, hv_ne1⟩ := hUp.exists_fixed_point_of_prime_dvd_card_of_fixed_point V h2_dvd h1_fix
    intro hbot
    have hv_X : Additive.ofMul v ∈ Xmod := fun u => by
      have hfu := hv_fix u
      change Additive.toMul (act u.1 (Additive.ofMul v)) = v at hfu
      exact Additive.toMul.injective (by simpa using hfu)
    rw [hbot, Submodule.mem_bot] at hv_X
    exact hv_ne1 (congr_arg Additive.toMul hv_X).symm
  have hX_ne_top : Xmod ≠ ⊤ := by
    intro htop
    have hu1_id : act u1 = 1 := LinearEquiv.ext fun v => by
      have : v ∈ Xmod := by rw [htop]; trivial
      exact this ⟨u1, hu1⟩
    exact hu1_ne (hact_inj (hu1_id.trans (map_one act).symm))
  have hX_dim : Module.finrank (ZMod 2) Xmod = 2 := by
    have hev := hτ_inv_even τ hτ_ord Xmod hX_τ_inv
    have hle : Module.finrank (ZMod 2) Xmod ≤ 4 := by rw [← hd_eq4]; exact Submodule.finrank_le Xmod
    have hne0 : Module.finrank (ZMod 2) Xmod ≠ 0 := fun h0 => hX_ne_bot (Submodule.finrank_eq_zero.mp h0)
    have hne4 : Module.finrank (ZMod 2) Xmod ≠ 4 := fun h4 => hX_ne_top (Submodule.eq_top_of_finrank_eq (h4.trans hd_eq4.symm))
    rcases hev with ⟨k, hk⟩; omega
  -- Step 5: Show C_V(u1) = Xmod = range(act u1 - 1), and u1 - τ is injective on Additive V!
  let T1 : Additive V →ₗ[ZMod 2] Additive V := (act u1).toLinearMap - LinearMap.id
  let T2 : Additive V →ₗ[ZMod 2] Additive V := (act u2).toLinearMap - LinearMap.id
  let T3 : Additive V →ₗ[ZMod 2] Additive V := (act u3).toLinearMap - LinearMap.id
  have hT_sq0 : ∀ (u : H), u ^ 2 = 1 → ∀ v : Additive V,
      ((act u).toLinearMap - (LinearMap.id : Additive V →ₗ[ZMod 2] Additive V))
        (((act u).toLinearMap - (LinearMap.id : Additive V →ₗ[ZMod 2] Additive V)) v) = 0 := fun u hu2' v => by
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, map_sub]
    have h2 : act u (act u v) = v := by
      change (act u * act u) v = v; rw [← map_mul, ← sq, hu2', map_one]; rfl
    have h2z : ∀ z : Additive V, z + z = 0 := fun z => by
      have := two_smul (ZMod 2) z; rw [show (2 : ZMod 2) = 0 from rfl, zero_smul] at this; exact this.symm
    rw [h2]
    calc v - act u v - (act u v - v) = (v + v) - (act u v + act u v) := by abel
      _ = 0 := by rw [h2z, h2z, sub_self]
  have hT1_im_le_ker : LinearMap.range T1 ≤ LinearMap.ker T1 := by
    rintro _ ⟨v, rfl⟩; exact hT_sq0 u1 hu1_sq v
  have hX_le_ker1 : Xmod ≤ LinearMap.ker T1 := fun v hv => by
    rw [LinearMap.mem_ker]
    simp only [T1, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, hv ⟨u1, hu1⟩, sub_self]
  have hker1_dim : Module.finrank (ZMod 2) (LinearMap.ker T1) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T1
    have hle_rn : Module.finrank (ZMod 2) (LinearMap.range T1) ≤ Module.finrank (ZMod 2) (LinearMap.ker T1) :=
      Submodule.finrank_mono hT1_im_le_ker
    have hge2 : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker T1) := by
      calc 2 = Module.finrank (ZMod 2) Xmod := hX_dim.symm
        _ ≤ Module.finrank (ZMod 2) (LinearMap.ker T1) := Submodule.finrank_mono hX_le_ker1
    have hlt4 : Module.finrank (ZMod 2) (LinearMap.ker T1) < 4 := by
      by_contra hge4; push Not at hge4
      have htop : LinearMap.ker T1 = ⊤ := Submodule.eq_top_of_finrank_eq (by
        have := Submodule.finrank_le (LinearMap.ker T1); omega)
      have hu1_1 : act u1 = 1 := LinearEquiv.ext fun v => by
        have hv0 : T1 v = 0 := by rw [← LinearMap.mem_ker, htop]; trivial
        exact sub_eq_zero.mp hv0
      exact hu1_ne (hact_inj (hu1_1.trans (map_one act).symm))
    -- Rule out finrank (ker T1) = 3 (i.e. finrank (range T1) = 1)!
    by_contra hne2
    have hker3 : Module.finrank (ZMod 2) (LinearMap.ker T1) = 3 := by omega
    have him1 : Module.finrank (ZMod 2) (LinearMap.range T1) = 1 := by omega
    -- Pick the unique nonzero vector v1 ∈ range T1!
    have him1_card : Nat.card (LinearMap.range T1) = 2 := by
      have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range T1)
      rw [Nat.card_zmod, him1, pow_one] at h1; exact h1
    obtain ⟨v1, hv1_ne0⟩ : ∃ v1 : LinearMap.range T1, v1 ≠ 0 := by
      have : Nontrivial (LinearMap.range T1) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      exact exists_ne 0
    have him1_eq : ∀ w : Additive V, w ∈ LinearMap.range T1 → w = 0 ∨ w = v1.1 := fun w hw => by
      letI : Fintype (LinearMap.range T1) := Fintype.ofFinite _
      have hfc : Fintype.card (LinearMap.range T1) = 2 := by rwa [← Nat.card_eq_fintype_card]
      have hS : ({(0 : LinearMap.range T1), v1} : Finset (LinearMap.range T1)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hv1_ne0.symm, hfc])
      have hmem : (⟨w, hw⟩ : LinearMap.range T1) ∈ ({(0 : LinearMap.range T1), v1} : Finset (LinearMap.range T1)) := by
        rw [hS]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
      exact hmem
    -- Show v1 ∈ Xmod (every u ∈ U commutes with u1, hence preserves range T1 = {0, v1}, hence fixes v1)!
    have hv1_X : v1.1 ∈ Xmod := fun u => by
      have huv1_im : act u.1 v1.1 ∈ LinearMap.range T1 := by
        rcases v1.2 with ⟨w, hw⟩
        refine ⟨act u.1 w, ?_⟩
        change act u1 (act u.1 w) - act u.1 w = act u.1 v1.1
        have hc : u1 * u.1 = u.1 * u1 := congr_arg Subtype.val (hU_ab ⟨u1, hu1⟩ u)
        have h1 : act u1 (act u.1 w) = act u.1 (act u1 w) := by
          change (act u1 * act u.1) w = (act u.1 * act u1) w; rw [← map_mul, ← map_mul, hc]
        rw [h1, ← map_sub]; exact congr_arg (act u.1) hw
      rcases him1_eq _ huv1_im with h0 | heq
      · exfalso; exact hv1_ne0 (Subtype.ext ((act u.1).injective (h0.trans (map_zero _).symm)))
      · exact heq
    -- Set v2 := act τ v1 ∈ range T2, v3 := act (τ^2) v1 ∈ range T3; note v1 + v2 + v3 = 0 and v1 ≠ v2!
    let v2 : Additive V := act τ v1.1
    let v3 : Additive V := act (τ ^ 2) v1.1
    have hv123_sum : v1.1 + v2 + v3 = 0 := by
      apply hord3_nfix τ hτ_ord
      rw [map_add, map_add]
      have hτv2 : act τ v2 = v3 := by dsimp only [v2, v3]; change (act τ * act τ) v1.1 = _; rw [← map_mul, ← sq]
      have hτv3 : act τ v3 = v1.1 := by
        dsimp only [v3]; change (act τ * act (τ ^ 2)) v1.1 = v1.1
        rw [← map_mul, ← pow_succ', hτ_cubed, map_one]; rfl
      rw [hτv2, hτv3]; abel
    have hv2_ne_v1 : v2 ≠ v1.1 := fun h => hv1_ne0 (Subtype.ext (hord3_nfix τ hτ_ord v1.1 h))
    have hT2_vals : ∀ w : Additive V, T2 w = 0 ∨ T2 w = v2 := fun w => by
      have hconj : T2 w = act τ (T1 (act τ⁻¹ w)) := by
        simp only [T1, T2, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, map_sub]
        have h1 : act τ (act u1 (act τ⁻¹ w)) = act u2 w := by
          change (act τ * act u1 * act τ⁻¹) w = act u2 w
          rw [← map_mul, ← map_mul]
        have h2 : act τ (act τ⁻¹ w) = w := by
          change (act τ * act τ⁻¹) w = w; rw [← map_mul, mul_inv_cancel, map_one]; rfl
        rw [h1, h2]
      rw [hconj]
      rcases him1_eq _ ⟨act τ⁻¹ w, rfl⟩ with h0 | heq
      · left; rw [h0, map_zero]
      · right; rw [heq]
    have hT3_vals : ∀ w : Additive V, T3 w = 0 ∨ T3 w = v3 := fun w => by
      have hconj : T3 w = act (τ ^ 2) (T1 (act (τ ^ 2)⁻¹ w)) := by
        simp only [T1, T3, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, map_sub]
        have h1 : act (τ ^ 2) (act u1 (act (τ ^ 2)⁻¹ w)) = act u3 w := by
          change (act (τ ^ 2) * act u1 * act (τ ^ 2)⁻¹) w = act u3 w
          rw [← map_mul, ← map_mul]
        have h2 : act (τ ^ 2) (act (τ ^ 2)⁻¹ w) = w := by
          change (act (τ ^ 2) * act (τ ^ 2)⁻¹) w = w; rw [← map_mul, mul_inv_cancel, map_one]; rfl
        rw [h1, h2]
      rw [hconj]
      rcases him1_eq _ ⟨act (τ ^ 2)⁻¹ w, rfl⟩ with h0 | heq
      · left; rw [h0, map_zero]
      · right; rw [heq]
    -- For every w, T3 w = T1 w + T2 w (because u3 = u1 * u2 and T2 w ∈ {0, v2} ⊆ Xmod ⊆ ker T1)!
    have hv2_X : v2 ∈ Xmod := hX_τ_inv v1.1 hv1_X
    have hT3_eq : ∀ w : Additive V, T3 w = T1 w + T2 w := fun w => by
      have hu3_eq : u3 = u1 * u2 := by
        calc u3 = (u1 * u2) * (u1 * u2 * u3) := by
              have hc : u1 * u2 * (u1 * u2) = 1 := by rw [← sq]; exact congr_arg Subtype.val (hU_exp ⟨u1 * u2, U.mul_mem hu1 hu2⟩)
              calc u3 = 1 * u3 := (one_mul u3).symm
                _ = (u1 * u2 * (u1 * u2)) * u3 := by rw [hc]
                _ = (u1 * u2) * (u1 * u2 * u3) := by group
          _ = u1 * u2 := by rw [hu123, mul_one]
      have hT2_fix : act u1 (T2 w) = T2 w := by
        rcases hT2_vals w with h0 | h2
        · rw [h0, map_zero]
        · rw [h2]; exact hv2_X ⟨u1, hu1⟩
      have hact_u3 : act u3 w = act u1 (act u2 w) := by
        change act u3 w = (act u1 * act u2) w; rw [← map_mul, hu3_eq]
      have hact_u2 : act u2 w = w + T2 w := by
        simp only [T2, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap]; abel
      simp only [T3, T1, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
      rw [hact_u3, hact_u2, map_add, hT2_fix]; abel
    -- Deduce ker T1 ≤ ker T2, hence ker T1 ≤ Xmod, contradicting dim (ker T1) = 3 > 2 = dim Xmod!
    have hker1_le_X : LinearMap.ker T1 ≤ Xmod := by
      intro w hw
      have hT1_0 : T1 w = 0 := hw
      have hT2_0 : T2 w = 0 := by
        rcases hT2_vals w with h0 | h2
        · exact h0
        · exfalso
          have hT3_v2 : T3 w = v2 := by rw [hT3_eq, hT1_0, zero_add, h2]
          rcases hT3_vals w with h30 | h3v3
          · rw [h30] at hT3_v2
            exact hv1_ne0 (Subtype.ext ((act τ).injective (hT3_v2.symm.trans (map_zero _).symm)))
          · rw [h3v3] at hT3_v2
            -- v3 = v2 ⇒ v1 = v2 + v3 = 0 (char 2)!
            have h2v : v2 + v2 = 0 := by
              have := two_smul (ZMod 2) v2; rw [show (2 : ZMod 2) = 0 from rfl, zero_smul] at this; exact this.symm
            have hv1_0 : v1.1 = 0 := by
              have h1 := hv123_sum; rw [hT3_v2, add_assoc, h2v, add_zero] at h1; exact h1
            exact hv1_ne0 (Subtype.ext hv1_0)
      intro u
      -- U = {1, u1, u2, u3}, and w is fixed by u1, u2, hence u3 = u1 * u2, hence all of U!
      have hw1 : act u1 w = w := sub_eq_zero.mp hT1_0
      have hw2 : act u2 w = w := sub_eq_zero.mp hT2_0
      have hw3 : act u3 w = w := by
        have hT3_0 : T3 w = 0 := by rw [hT3_eq, hT1_0, hT2_0, add_zero]
        exact sub_eq_zero.mp hT3_0
      letI : Fintype U := Fintype.ofFinite U
      have hU_fcard : Fintype.card U = 4 := by rwa [← Nat.card_eq_fintype_card]
      let S4 : Finset U := {1, ⟨u1, hu1⟩, ⟨u2, hu2⟩, ⟨u3, hu3⟩}
      have hS4_card : S4.card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Subtype.ext_iff, Ne.symm hu3_ne_u2]
        · simp [Subtype.ext_iff, hu1_ne_u2, Ne.symm hu3_ne_u1]
        · simp [Subtype.ext_iff, Ne.symm hu1_ne, Ne.symm hu2_ne1, Ne.symm hu3_ne1]
      have hu_mem : u ∈ S4 := by rw [Finset.eq_univ_of_card S4 (by rw [hS4_card, hU_fcard])]; exact Finset.mem_univ u
      simp only [S4, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subgroup.coe_one] at hu_mem
      rcases hu_mem with h | h | h | h
      · rw [h, map_one]; rfl
      · rw [h]; exact hw1
      · rw [h]; exact hw2
      · rw [h]; exact hw3
    have hle := Submodule.finrank_mono hker1_le_X
    omega
  have hker1_eq_X : LinearMap.ker T1 = Xmod :=
    (Submodule.eq_of_le_of_finrank_eq hX_le_ker1 (by rw [hX_dim, hker1_dim])).symm
  have him1_eq_X : LinearMap.range T1 = Xmod := by
    have hle : LinearMap.range T1 ≤ Xmod := hker1_eq_X ▸ hT1_im_le_ker
    have hrn := LinearMap.finrank_range_add_finrank_ker T1
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  -- Step 6: Lift U to a complement ⟨ũ1, ũ2⟩ ≅ C_2^2 inside R := preimage(U), and show R / X ≅ C_2^4!
  let R : Subgroup G := U.comap (QuotientGroup.mk' V)
  have hV_le_R : V ≤ R := fun v hv => by
    change QuotientGroup.mk (s := V) v ∈ U
    rw [(QuotientGroup.eq_one_iff v).mpr hv]; exact U.one_mem
  let Xsub : Subgroup G :=
    { carrier := {x : G | ∃ hx : x ∈ V, Additive.ofMul (⟨x, hx⟩ : V) ∈ Xmod}
      one_mem' := ⟨V.one_mem, Xmod.zero_mem⟩
      mul_mem' := fun {a b} ⟨haV, haX⟩ ⟨hbV, hbX⟩ => ⟨V.mul_mem haV hbV, Xmod.add_mem haX hbX⟩
      inv_mem' := fun {a} ⟨haV, haX⟩ => ⟨V.inv_mem haV, by
        have heq : (⟨a⁻¹, V.inv_mem haV⟩ : V) = ⟨a, haV⟩ := by
          apply Subtype.ext; have h2 : a * a = 1 := by rw [← sq]; exact congr_arg Subtype.val (hVexp ⟨a, haV⟩)
          exact inv_eq_of_mul_eq_one_left h2
        rw [heq]; exact haX⟩ }
  have hXsub_le_V : Xsub ≤ V := fun _ h => h.1
  have hXsub_le_R : Xsub ≤ R := hXsub_le_V.trans hV_le_R
  -- Show [R, V] ≤ Xsub, i.e., for all r ∈ R, v ∈ V, r * v * r⁻¹ * v⁻¹ ∈ Xsub!
  have hRV_comm_X : ∀ r ∈ R, ∀ v ∈ V, r * v * r⁻¹ * v⁻¹ ∈ Xsub := fun r hr v hv => by
    have hrU : QuotientGroup.mk (s := V) r ∈ U := hr
    -- Show act u w - w ∈ Xmod for EVERY u ∈ U and w ∈ Additive V!
    have hTU_in_X : ∀ u ∈ U, ∀ w : Additive V, act u w - w ∈ Xmod := fun u hu w => by
      letI : Fintype U := Fintype.ofFinite U
      have hU_fcard : Fintype.card U = 4 := by rwa [← Nat.card_eq_fintype_card]
      let S4 : Finset U := {1, ⟨u1, hu1⟩, ⟨u2, hu2⟩, ⟨u3, hu3⟩}
      have hS4_card : S4.card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Subtype.ext_iff, Ne.symm hu3_ne_u2]
        · simp [Subtype.ext_iff, hu1_ne_u2, Ne.symm hu3_ne_u1]
        · simp [Subtype.ext_iff, Ne.symm hu1_ne, Ne.symm hu2_ne1, Ne.symm hu3_ne1]
      have hu_mem : (⟨u, hu⟩ : U) ∈ S4 := by rw [Finset.eq_univ_of_card S4 (by rw [hS4_card, hU_fcard])]; exact Finset.mem_univ _
      simp only [S4, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subgroup.coe_one] at hu_mem
      rcases hu_mem with h | h | h | h
      · rw [h, map_one]; simp [Xmod.zero_mem]
      · rw [h]; rw [← him1_eq_X]; exact ⟨w, rfl⟩
      · rw [h]
        have hconj : act u2 w - w = act τ (T1 (act τ⁻¹ w)) := by
          simp only [T1, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, map_sub]
          have h1 : act τ (act u1 (act τ⁻¹ w)) = act u2 w := by
            change (act τ * act u1 * act τ⁻¹) w = act u2 w; rw [← map_mul, ← map_mul]
          have h2 : act τ (act τ⁻¹ w) = w := by
            change (act τ * act τ⁻¹) w = w; rw [← map_mul, mul_inv_cancel, map_one]; rfl
          rw [h1, h2]
        rw [hconj]; exact hX_τ_inv _ (him1_eq_X ▸ ⟨act τ⁻¹ w, rfl⟩)
      · rw [h]
        have hconj : act u3 w - w = act τ (act τ (T1 (act (τ ^ 2)⁻¹ w))) := by
          simp only [T1, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, map_sub]
          have h1 : act τ (act τ (act u1 (act (τ ^ 2)⁻¹ w))) = act u3 w := by
            change (act τ * act τ * act u1 * act (τ ^ 2)⁻¹) w = act u3 w
            rw [← map_mul, ← map_mul, ← map_mul, ← sq]
          have h2 : act τ (act τ (act (τ ^ 2)⁻¹ w)) = w := by
            change (act τ * act τ * act (τ ^ 2)⁻¹) w = w
            rw [← map_mul, ← map_mul, ← sq, mul_inv_cancel, map_one]; rfl
          rw [h1, h2]
        rw [hconj]; exact hX_τ_inv _ (hX_τ_inv _ (him1_eq_X ▸ ⟨act (τ ^ 2)⁻¹ w, rfl⟩))
    have hmemV : r * v * r⁻¹ * v⁻¹ ∈ V := V.mul_mem (Subgroup.Normal.conj_mem inferInstance v hv r) (V.inv_mem hv)
    refine ⟨hmemV, ?_⟩
    have heq : Additive.ofMul (⟨r * v * r⁻¹ * v⁻¹, hmemV⟩ : V) =
        act (QuotientGroup.mk r) (Additive.ofMul ⟨v, hv⟩) - Additive.ofMul ⟨v, hv⟩ := by
      apply Additive.toMul.injective
      rw [toMul_ofMul, toMul_sub, div_eq_mul_inv, hact_mk, toMul_ofMul]; rfl
    rw [heq]; exact hTU_in_X _ hrU _
  -- Lift τ to order-3 element t_lift ∈ G and lift u1 to an involution ũ1 ∈ R!
  obtain ⟨t_lift, ht_lift_mk, ht_lift_ord⟩ := lift_odd_prime_across_2group V hVp 3 (by decide) (by norm_num) τ hτ_ord
  have ht_lift_cubed : t_lift ^ 3 = 1 := by rw [← ht_lift_ord, pow_orderOf_eq_one]
  obtain ⟨u1_0, hu1_0_mk⟩ := QuotientGroup.mk_surjective u1
  have hu1_0_sq_V : u1_0 ^ 2 ∈ V := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hu1_0_mk, hu1_sq]
  have hu1_0_sq_X : Additive.ofMul (⟨u1_0 ^ 2, hu1_0_sq_V⟩ : V) ∈ Xmod := by
    rw [← hker1_eq_X, LinearMap.mem_ker]
    change act u1 (Additive.ofMul ⟨u1_0 ^ 2, hu1_0_sq_V⟩) - Additive.ofMul ⟨u1_0 ^ 2, hu1_0_sq_V⟩ = 0
    rw [sub_eq_zero, ← hu1_0_mk]
    apply Additive.toMul.injective; rw [hact_mk, toMul_ofMul]; apply Subtype.ext; group
  rw [← him1_eq_X] at hu1_0_sq_X
  obtain ⟨v_fix_add, hv_fix_eq⟩ := hu1_0_sq_X
  let v_fix : V := Additive.toMul v_fix_add
  let ũ1 : G := u1_0 * v_fix.1
  have hũ1_mk : QuotientGroup.mk (s := V) ũ1 = u1 := by
    rw [QuotientGroup.mk_mul, hu1_0_mk, (QuotientGroup.eq_one_iff _).mpr v_fix.2, mul_one]
  have hũ1_sq : ũ1 ^ 2 = 1 := by
    have hconj_v : Additive.toMul (act u1 (Additive.ofMul v_fix)) * v_fix⁻¹ = ⟨u1_0 ^ 2, hu1_0_sq_V⟩ := by
      have h1 := congr_arg Additive.toMul hv_fix_eq
      simpa [T1, v_fix, div_eq_mul_inv] using h1
    rw [← hu1_0_mk, hact_mk] at hconj_v
    have hcv := congr_arg Subtype.val hconj_v
    change (u1_0 * v_fix.1 * u1_0⁻¹) * v_fix.1⁻¹ = u1_0 ^ 2 at hcv
    have hv_inv : v_fix.1⁻¹ = v_fix.1 := inv_eq_of_mul_eq_one_left (by rw [← sq]; exact congr_arg Subtype.val (hVexp v_fix))
    have hcv' : u1_0 * v_fix.1 * u1_0⁻¹ * v_fix.1 = u1_0 ^ 2 := by rwa [hv_inv] at hcv
    have hcomm_u1sq_v : u1_0 ^ 2 * v_fix.1 = v_fix.1 * u1_0 ^ 2 := by
      have := congr_arg Subtype.val ((IsMulCommutative.is_comm (M := V)).comm ⟨u1_0 ^ 2, hu1_0_sq_V⟩ v_fix)
      simpa [Subgroup.coe_mul] using this
    calc ũ1 ^ 2 = (u1_0 * v_fix.1) * (u1_0 * v_fix.1) := sq ũ1
      _ = (u1_0 * v_fix.1 * u1_0⁻¹) * (u1_0 ^ 2 * v_fix.1) := by group
      _ = (u1_0 * v_fix.1 * u1_0⁻¹) * (v_fix.1 * u1_0 ^ 2) := by rw [hcomm_u1sq_v]
      _ = (u1_0 * v_fix.1 * u1_0⁻¹ * v_fix.1) * u1_0 ^ 2 := by group
      _ = u1_0 ^ 2 * u1_0 ^ 2 := by rw [hcv']
      _ = 1 := by rw [← sq]; exact congr_arg Subtype.val (hVexp ⟨u1_0 ^ 2, hu1_0_sq_V⟩)
  let ũ2 : G := t_lift * ũ1 * t_lift⁻¹
  let ũ3 : G := t_lift ^ 2 * ũ1 * (t_lift ^ 2)⁻¹
  have hũ2_mk : QuotientGroup.mk (s := V) ũ2 = u2 := by
    dsimp only [ũ2, u2]; rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ht_lift_mk, hũ1_mk]
  have hũ3_mk : QuotientGroup.mk (s := V) ũ3 = u3 := by
    dsimp only [ũ3, u3]; rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, ht_lift_mk, hũ1_mk]
  have hũ2_sq : ũ2 ^ 2 = 1 := by dsimp only [ũ2]; rw [conj_pow, hũ1_sq]; group
  have hũ3_sq : ũ3 ^ 2 = 1 := by dsimp only [ũ3]; rw [conj_pow, hũ1_sq]; group
  have hũ1_inv : ũ1⁻¹ = ũ1 := inv_eq_of_mul_eq_one_left (by rwa [← sq])
  have hw_V : ũ1 * ũ2 * ũ3 ∈ V := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hũ1_mk, hũ2_mk, hũ3_mk, hu123]
  have hw_eq1 : ũ1 * ũ2 * ũ3 = 1 := by
    -- Show act τ w = act u1 w, hence w = 0 (since (τ - 1)w = (u1 - 1)w ∈ Xmod ⇒ w ∈ Xmod ⇒ u1 w = w ⇒ τ w = w ⇒ w = 0)!
    let w : V := ⟨ũ1 * ũ2 * ũ3, hw_V⟩
    have hconj_eq : t_lift * w.1 * t_lift⁻¹ = ũ1 * w.1 * ũ1⁻¹ := by
      dsimp only [w, ũ2, ũ3]
      calc t_lift * (ũ1 * (t_lift * ũ1 * t_lift⁻¹) * (t_lift ^ 2 * ũ1 * (t_lift ^ 2)⁻¹)) * t_lift⁻¹
          = (t_lift * ũ1 * t_lift⁻¹) * (t_lift ^ 2 * ũ1 * (t_lift ^ 2)⁻¹) * (t_lift ^ 3 * ũ1 * (t_lift ^ 3)⁻¹) := by
            rw [show t_lift ^ 3 = t_lift * t_lift ^ 2 from pow_succ' t_lift 2, sq]; group
        _ = (t_lift * ũ1 * t_lift⁻¹) * (t_lift ^ 2 * ũ1 * (t_lift ^ 2)⁻¹) * ũ1 := by rw [ht_lift_cubed]; group
        _ = ũ1 * (ũ1 * (t_lift * ũ1 * t_lift⁻¹) * (t_lift ^ 2 * ũ1 * (t_lift ^ 2)⁻¹)) * ũ1⁻¹ := by
            rw [hũ1_inv]; calc (t_lift * ũ1 * t_lift⁻¹) * (t_lift ^ 2 * ũ1 * (t_lift ^ 2)⁻¹) * ũ1
                = (ũ1 * ũ1) * (t_lift * ũ1 * t_lift⁻¹) * (t_lift ^ 2 * ũ1 * (t_lift ^ 2)⁻¹) * ũ1 := by rw [← sq, hũ1_sq, one_mul]
              _ = ũ1 * (ũ1 * (t_lift * ũ1 * t_lift⁻¹) * (t_lift ^ 2 * ũ1 * (t_lift ^ 2)⁻¹)) * ũ1 := by group
    have hact_eq : act τ (Additive.ofMul w) = act u1 (Additive.ofMul w) := by
      rw [← ht_lift_mk, ← hũ1_mk]; apply Additive.toMul.injective
      rw [hact_mk, hact_mk]; exact Subtype.ext hconj_eq
    have hτw_sub : act τ (Additive.ofMul w) - Additive.ofMul w ∈ Xmod := by
      rw [hact_eq, ← him1_eq_X]; exact ⟨Additive.ofMul w, rfl⟩
    -- Since Xmod is τ-invariant and (act τ - id) is injective (hence bijective on finite Xmod!), w ∈ Xmod!
    have hw_X : Additive.ofMul w ∈ Xmod := by
      let fτ : Xmod →ₗ[ZMod 2] Xmod :=
        { toFun := fun x => ⟨act τ x.1 - x.1, Xmod.sub_mem (hX_τ_inv x.1 x.2) x.2⟩
          map_add' := fun a b => Subtype.ext (by
            change act τ (a.1 + b.1) - (a.1 + b.1) = (act τ a.1 - a.1) + (act τ b.1 - b.1)
            rw [map_add]; abel)
          map_smul' := fun c a => Subtype.ext (by change act τ (c • a.1) - c • a.1 = c • (act τ a.1 - a.1); rw [map_smul, smul_sub]) }
      have hfτ_inj : Function.Injective fτ := by
        rw [injective_iff_map_eq_zero]; intro x hx
        exact Subtype.ext (hord3_nfix τ hτ_ord x.1 (sub_eq_zero.mp (congr_arg Subtype.val hx)))
      have hfτ_surj : Function.Surjective fτ := Finite.injective_iff_surjective.mp hfτ_inj
      obtain ⟨x0, hx0⟩ := hfτ_surj ⟨act τ (Additive.ofMul w) - Additive.ofMul w, hτw_sub⟩
      have hdiff0 : act τ (Additive.ofMul w - x0.1) = Additive.ofMul w - x0.1 := by
        rw [map_sub]
        have hx0' : act τ x0.1 - x0.1 = act τ (Additive.ofMul w) - Additive.ofMul w := congr_arg Subtype.val hx0
        apply sub_eq_zero.mp
        calc act τ (Additive.ofMul w) - act τ x0.1 - (Additive.ofMul w - x0.1)
            = (act τ (Additive.ofMul w) - Additive.ofMul w) - (act τ x0.1 - x0.1) := by abel
          _ = 0 := by rw [hx0', sub_self]
      have heq0 : Additive.ofMul w - x0.1 = 0 := hord3_nfix τ hτ_ord _ hdiff0
      rw [sub_eq_zero.mp heq0]; exact x0.2
    have hu1_w : act u1 (Additive.ofMul w) = Additive.ofMul w := hw_X ⟨u1, hu1⟩
    rw [hu1_w] at hact_eq
    have hw0 := hord3_nfix τ hτ_ord (Additive.ofMul w) hact_eq
    exact congr_arg Subtype.val (by simpa using congr_arg Additive.toMul hw0)
  have hũ12_comm : ũ1 * ũ2 = ũ2 * ũ1 := by
    have h1 : ũ1 * ũ2 = ũ3 := by
      calc ũ1 * ũ2 = (ũ1 * ũ2 * ũ3) * ũ3 := by rw [mul_assoc (ũ1 * ũ2) ũ3 ũ3, ← sq, hũ3_sq, mul_one]
        _ = ũ3 := by rw [hw_eq1, one_mul]
    have h2 : (ũ1 * ũ2) * (ũ1 * ũ2) = 1 := by rw [h1, ← sq, hũ3_sq]
    calc ũ1 * ũ2 = ũ1 * ((ũ1 * ũ2) * (ũ1 * ũ2)) * ũ2 := by rw [h2, mul_one]
      _ = (ũ1 * ũ1) * ũ2 * ũ1 * (ũ2 * ũ2) := by group
      _ = ũ2 * ũ1 := by rw [← sq, hũ1_sq, ← sq, hũ2_sq, one_mul, mul_one]
  -- Deduce R / Xsub is elementary abelian 2-group (every r ∈ R has r^2 ∈ Xsub and [R, R] ≤ Xsub)!
  have hR_decomp : ∀ r ∈ R, ∃ (v : V) (a b : Fin 2), r = v.1 * ũ1 ^ a.val * ũ2 ^ b.val := fun r hr => by
    letI : Fintype U := Fintype.ofFinite U
    have hU_fcard : Fintype.card U = 4 := by rwa [← Nat.card_eq_fintype_card]
    let S4 : Finset U := {1, ⟨u1, hu1⟩, ⟨u2, hu2⟩, ⟨u3, hu3⟩}
    have hS4_card : S4.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Subtype.ext_iff, Ne.symm hu3_ne_u2]
      · simp [Subtype.ext_iff, hu1_ne_u2, Ne.symm hu3_ne_u1]
      · simp [Subtype.ext_iff, Ne.symm hu1_ne, Ne.symm hu2_ne1, Ne.symm hu3_ne1]
    have hrmem : (⟨QuotientGroup.mk r, hr⟩ : U) ∈ S4 := by
      rw [Finset.eq_univ_of_card S4 (by rw [hS4_card, hU_fcard])]; exact Finset.mem_univ _
    simp only [S4, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hrmem
    rcases hrmem with h | h | h | h
    · exact ⟨⟨r, (QuotientGroup.eq_one_iff r).mp h⟩, 0, 0, by simp⟩
    · have hv : r * ũ1⁻¹ ∈ V := by rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h, hũ1_mk, mul_inv_cancel]
      exact ⟨⟨r * ũ1⁻¹, hv⟩, 1, 0, by simp⟩
    · have hv : r * ũ2⁻¹ ∈ V := by rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h, hũ2_mk, mul_inv_cancel]
      exact ⟨⟨r * ũ2⁻¹, hv⟩, 0, 1, by simp⟩
    · have hv : r * (ũ1 * ũ2)⁻¹ ∈ V := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, h, hũ1_mk, hũ2_mk]
        have heq3 : u1 * u2 = u3 := by
          calc u1 * u2 = (u1 * u2 * u3) * u3 := by rw [mul_assoc, ← sq, hu3_sq, mul_one]
            _ = u3 := by rw [hu123, one_mul]
        rw [heq3, mul_inv_cancel]
      exact ⟨⟨r * (ũ1 * ũ2)⁻¹, hv⟩, 1, 1, by simp [mul_assoc]⟩
  have hR_sq_X : ∀ r ∈ R, r ^ 2 ∈ Xsub := fun r hr => by
    obtain ⟨v, a, b, rfl⟩ := hR_decomp r hr
    set u := ũ1 ^ a.val * ũ2 ^ b.val
    have hu_R : u ∈ R := by
      have h1 : ũ1 ∈ R := by change QuotientGroup.mk ũ1 ∈ U; rw [hũ1_mk]; exact hu1
      have h2 : ũ2 ∈ R := by change QuotientGroup.mk ũ2 ∈ U; rw [hũ2_mk]; exact hu2
      exact R.mul_mem (R.pow_mem h1 _) (R.pow_mem h2 _)
    have hu_sq : u ^ 2 = 1 := by
      dsimp only [u]
      have hc : Commute (ũ1 ^ a.val) (ũ2 ^ b.val) := (Commute.pow_right (Commute.pow_left hũ12_comm _) _)
      rw [hc.mul_pow, ← pow_mul, mul_comm a.val 2, pow_mul, hũ1_sq, one_pow,
        ← pow_mul, mul_comm b.val 2, pow_mul, hũ2_sq, one_pow, one_mul]
    have hv_sq : v.1 * v.1 = 1 := by rw [← sq]; exact congr_arg Subtype.val (hVexp v)
    have hv_inv : v.1⁻¹ = v.1 := inv_eq_of_mul_eq_one_left hv_sq
    have heq : (v.1 * u) ^ 2 = v.1 * (u * v.1 * u⁻¹ * v.1⁻¹) * v.1⁻¹ := by
      have hu_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_left (by rwa [← sq])
      calc (v.1 * u) ^ 2 = v.1 * u * v.1 * u := by rw [sq]; group
        _ = v.1 * u * v.1 * u * (v.1 * v.1) := by rw [hv_sq, mul_one]
        _ = v.1 * (u * v.1 * u⁻¹ * v.1⁻¹) * v.1⁻¹ := by rw [hu_inv, hv_inv]; group
    -- Note v commutes with Xsub (since Xsub ≤ V and V is abelian!), so v * x * v⁻¹ = x!
    have hcomm_x := hRV_comm_X u hu_R v.1 v.2
    have hveq : v.1 * (u * v.1 * u⁻¹ * v.1⁻¹) * v.1⁻¹ = u * v.1 * u⁻¹ * v.1⁻¹ := by
      have hc := congr_arg Subtype.val ((IsMulCommutative.is_comm (M := V)).comm v ⟨_, hcomm_x.1⟩)
      simp only [Subgroup.coe_mul] at hc
      calc v.1 * (u * v.1 * u⁻¹ * v.1⁻¹) * v.1⁻¹ = (u * v.1 * u⁻¹ * v.1⁻¹) * v.1 * v.1⁻¹ := by rw [hc]
        _ = u * v.1 * u⁻¹ * v.1⁻¹ := by group
    rw [show v.1 * ũ1 ^ a.val * ũ2 ^ b.val = v.1 * u by dsimp only [u]; group, heq, hveq]
    exact hcomm_x
  have hXsub_norm_R : (Xsub.subgroupOf R).Normal := by
    refine ⟨fun x hx r => ?_⟩
    change r.1 * x.1 * r.1⁻¹ ∈ Xsub
    have hr_v := hRV_comm_X r.1 r.2 x.1 (hXsub_le_V hx)
    have heq : r.1 * x.1 * r.1⁻¹ = (r.1 * x.1 * r.1⁻¹ * x.1⁻¹) * x.1 := by group
    rw [heq]; exact Xsub.mul_mem hr_v hx
  have hRX_ab : ∀ x y : R ⧸ Xsub.subgroupOf R, x * y = y * x := fun x y => by
    have hsq : ∀ z : R ⧸ Xsub.subgroupOf R, z ^ 2 = 1 := fun z => by
      obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective z
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact hR_sq_X r.1 r.2
    have h1 : (x * y) * (x * y) = 1 := by rw [← sq]; exact hsq (x * y)
    have hx : x * x = 1 := by rw [← sq]; exact hsq x
    have hy : y * y = 1 := by rw [← sq]; exact hsq y
    calc x * y = x * ((x * y) * (x * y)) * y := by rw [h1, mul_one]
      _ = (x * x) * y * x * (y * y) := by group
      _ = y * x := by rw [hx, hy, one_mul, mul_one]
  -- Step 7: Split into A.index = 1 (H = A ≅ A_5) and A.index = 2 (H ≅ S_5), construct λ ∈ LinearChar V
  -- vanishing on Xsub, extend λ linearly to its inertia group J = I_G(λ), and contradict lem_2_4_inertia_proved.2!
  letI : (Xsub.subgroupOf R).Normal := hXsub_norm_R
  have hRX_exp : ∀ z : R ⧸ Xsub.subgroupOf R, z ^ 2 = 1 := fun z => by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective z
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hR_sq_X r.1 r.2
  -- Helper: from any nonzero linear functional φ : Additive V →ₗ[ZMod 2] ZMod 2 vanishing on Xmod,
  -- build λ : LinearChar V with λ(v) = (-1)^(φ v), and show I_A(λ) = U!
  have hmk_lambda : ∀ (φ : Additive V →ₗ[ZMod 2] ZMod 2), φ ≠ 0 → (∀ x ∈ Xmod, φ x = 0) →
      ∃ (θ : LinearChar V), θ ≠ 1 ∧
        (∀ v : V, θ v = if φ (Additive.ofMul v) = 0 then 1 else -1) ∧
        (∀ g : G, (∀ x : V, θ.toFunC ⟨g⁻¹ * x.1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g⟩ = θ.toFunC x) ↔
          ∀ v : Additive V, φ (act (QuotientGroup.mk g) v) = φ v) ∧
        (∀ g : G, QuotientGroup.mk (s := V) g ∈ A →
          (∀ v : Additive V, φ (act (QuotientGroup.mk g) v) = φ v) → g ∈ R) := by
    intro φ hφ_ne hφ_X
    let θ : LinearChar V :=
      { toFun := fun v => if φ (Additive.ofMul v) = 0 then 1 else -1
        map_one' := by
          have : Additive.ofMul (1 : V) = 0 := rfl
          simp [this]
        map_mul' := fun a b => by
          have hadd : φ (Additive.ofMul (a * b)) = φ (Additive.ofMul a) + φ (Additive.ofMul b) :=
            map_add φ (Additive.ofMul a) (Additive.ofMul b)
          rw [hadd]
          rcases zmod2_cases_nc (φ (Additive.ofMul a)) with ha | ha <;>
            rcases zmod2_cases_nc (φ (Additive.ofMul b)) with hb | hb <;>
            simp [ha, hb, show (1 : ZMod 2) + 1 = 0 from rfl, zmod2_one_ne_zero_nc] }
    have hθ_ne1 : θ ≠ 1 := by
      intro h1
      apply hφ_ne; ext v
      have hv := congr_arg Units.val (DFunLike.congr_fun h1 (Additive.toMul v))
      simp only [θ, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply, Units.val_one, ofMul_toMul] at hv
      rcases zmod2_cases_nc (φ v) with hfv | hfv
      · exact hfv
      · have hv' : ((if (1 : ZMod 2) = 0 then (1 : ℂˣ) else -1 : ℂˣ) : ℂ) = 1 := by simpa [hfv] using hv
        norm_num at hv'
    have hθ_stab : ∀ g : G, (∀ x : V, θ.toFunC ⟨g⁻¹ * x.1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g⟩ = θ.toFunC x) ↔
        ∀ v : Additive V, φ (act (QuotientGroup.mk g) v) = φ v := fun g => by
      constructor
      · intro hfix v
        have h1 := hfix ⟨g * (Additive.toMul v).1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ (Additive.toMul v).2 g⟩
        have hsimp : (⟨g⁻¹ * (g * (Additive.toMul v).1 * g⁻¹) * g,
            by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance _ (Subgroup.Normal.conj_mem inferInstance _ (Additive.toMul v).2 g) g⟩ : V) =
            Additive.toMul v := Subtype.ext (by group)
        rw [hsimp] at h1
        have hact : Additive.ofMul (⟨g * (Additive.toMul v).1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ (Additive.toMul v).2 g⟩ : V) =
            act (QuotientGroup.mk g) v := Additive.toMul.injective (by
              conv_rhs => rw [← ofMul_toMul v]
              rw [toMul_ofMul, hact_mk])
        change ((θ (Additive.toMul v) : ℂˣ) : ℂ) = ((θ _ : ℂˣ) : ℂ) at h1
        simp only [θ, MonoidHom.coe_mk, OneHom.coe_mk, ofMul_toMul, hact] at h1
        rcases zmod2_cases_nc (φ (act (QuotientGroup.mk g) v)) with ha | ha <;>
          rcases zmod2_cases_nc (φ v) with hb | hb <;>
          simp only [ha, hb, zmod2_one_ne_zero_nc, ↓reduceIte, Units.val_one, Units.val_neg] at h1 ⊢ <;>
          try norm_num at h1
      · intro hfix x
        have h1 := hfix (Additive.ofMul ⟨g⁻¹ * x.1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g⟩)
        have hact : act (QuotientGroup.mk g) (Additive.ofMul ⟨g⁻¹ * x.1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g⟩) =
            Additive.ofMul x := Additive.toMul.injective (by rw [hact_mk, toMul_ofMul]; apply Subtype.ext; group)
        rw [hact] at h1
        change ((θ _ : ℂˣ) : ℂ) = ((θ x : ℂˣ) : ℂ)
        simp only [θ, MonoidHom.coe_mk, OneHom.coe_mk, h1]
    -- Show I_A(φ) = U: |I_A(φ)| ∣ 60, U ≤ I_A(φ) (so 4 ∣ |I_A(φ)|), and neither 3 nor 5 divides |I_A(φ)|
    -- because ker φ has dimension 3!
    have hkerφ_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) = 3 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hrg : Module.finrank (ZMod 2) (LinearMap.range φ) = 1 := by
        have hle : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range φ); simpa using this
        have hne0 : Module.finrank (ZMod 2) (LinearMap.range φ) ≠ 0 := fun h0 =>
          hφ_ne (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0))
        omega
      omega
    have hIA_eq_U : ∀ g : G, QuotientGroup.mk (s := V) g ∈ A →
        (∀ v : Additive V, φ (act (QuotientGroup.mk g) v) = φ v) → g ∈ R := by
      let IA : Subgroup A :=
        { carrier := {a : A | ∀ v : Additive V, φ (act a.1 v) = φ v}
          one_mem' := fun v => by rw [Subgroup.coe_one, map_one]; rfl
          mul_mem' := fun {a b} ha hb v => by
            rw [Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply, ha, hb]
          inv_mem' := fun {a} ha v => by
            have := ha (act a.1⁻¹ v)
            have h1 : act a.1 (act a.1⁻¹ v) = v := by
              change (act a.1 * act a.1⁻¹) v = v; rw [← map_mul, mul_inv_cancel, map_one]; rfl
            rw [h1] at this; exact this.symm }
      have hU_le_IA : U.subgroupOf A ≤ IA := fun a ha v => by
        obtain ⟨r, hr⟩ := QuotientGroup.mk_surjective a.1
        have hrR : r ∈ R := by change QuotientGroup.mk r ∈ U; rw [hr]; exact ha
        have hdiff : act a.1 v - v ∈ Xmod := by
          rw [← hr]
          have hmem := hRV_comm_X r hrR (Additive.toMul v).1 (Additive.toMul v).2
          have heq : Additive.ofMul ⟨r * (Additive.toMul v).1 * r⁻¹ * (Additive.toMul v).1⁻¹, hmem.1⟩ =
              act (QuotientGroup.mk r) v - v := by
            apply Additive.toMul.injective
            rw [toMul_ofMul, toMul_sub, div_eq_mul_inv]
            conv_rhs => rw [← ofMul_toMul v]
            rw [hact_mk, toMul_ofMul]; rfl
          rw [← heq]; exact hmem.2
        have h0 := hφ_X _ hdiff
        rw [map_sub] at h0; exact sub_eq_zero.mp h0
      have h3_ndvd : ¬ 3 ∣ Nat.card IA := fun hd => by
        haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
        obtain ⟨a, ha_ord⟩ := exists_prime_orderOf_dvd_natCard 3 hd
        have ha_ordH : orderOf a.1.1 = 3 := by rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, ha_ord]
        have hinv : ∀ w ∈ LinearMap.ker φ, act a.1.1 w ∈ LinearMap.ker φ := fun w hw => by
          rw [LinearMap.mem_ker, a.2 w]; exact hw
        rcases hτ_inv_even a.1.1 ha_ordH (LinearMap.ker φ) hinv with ⟨k, hk⟩
        omega
      have h5_ndvd : ¬ 5 ∣ Nat.card IA := fun hd => by
        haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
        obtain ⟨a, ha_ord⟩ := exists_prime_orderOf_dvd_natCard 5 hd
        have ha_ordH : orderOf a.1.1 = 5 := by rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, ha_ord]
        have hinv : ∀ w ∈ LinearMap.ker φ, act a.1.1 w ∈ LinearMap.ker φ := fun w hw => by
          rw [LinearMap.mem_ker, a.2 w]; exact hw
        exact hord5_not_dim3 a.1.1 ha_ordH (LinearMap.ker φ) hinv hkerφ_dim
      have hIA_dvd60 : Nat.card IA ∣ 60 := by rw [← hA_card]; exact Subgroup.card_subgroup_dvd_card IA
      have h4_dvd_IA : 4 ∣ Nat.card IA := by
        have hUA_card : Nat.card (U.subgroupOf A) = 4 := by
          have eUA : U.subgroupOf A ≃ U :=
            { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, hU_le x.2⟩, x.2⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          rw [Nat.card_congr eUA, hU_card]
        rw [← hUA_card]; exact Subgroup.card_dvd_of_le hU_le_IA
      have hIA_card : Nat.card IA = 4 := by
        have hle : Nat.card IA ≤ 60 := Nat.le_of_dvd (by norm_num) hIA_dvd60
        have hpos : 0 < Nat.card IA := Nat.card_pos
        rcases h4_dvd_IA with ⟨m, hm⟩
        have hm_dvd : m ∣ 15 := by
          rw [hm] at hIA_dvd60; exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 4)).mp hIA_dvd60
        have hm3 : ¬ 3 ∣ m := fun h => h3_ndvd (hm ▸ dvd_mul_of_dvd_right h 4)
        have hm5 : ¬ 5 ∣ m := fun h => h5_ndvd (hm ▸ dvd_mul_of_dvd_right h 4)
        have hm_le : m ≤ 15 := Nat.le_of_dvd (by norm_num) hm_dvd
        have hm1 : m = 1 := by interval_cases m <;> omega
        rw [hm, hm1, mul_one]
      have hUA_eq_IA : U.subgroupOf A = IA := by
        have hUA_card : Nat.card (U.subgroupOf A) = 4 := by
          have eUA : U.subgroupOf A ≃ U :=
            { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, hU_le x.2⟩, x.2⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          rw [Nat.card_congr eUA, hU_card]
        exact Subgroup.eq_of_le_of_card_ge hU_le_IA (by rw [hUA_card, hIA_card])
      intro g hgA hgfix
      have hmem : (⟨QuotientGroup.mk g, hgA⟩ : A) ∈ U.subgroupOf A := by rw [hUA_eq_IA]; exact hgfix
      exact hmem
    exact ⟨θ, hθ_ne1, fun _ => rfl, hθ_stab, hIA_eq_U⟩
  -- Helper: given θ : LinearChar V with θ ≠ 1, J := inertia group of θ, R ≤ J, and an extension θ_ext : LinearChar J,
  -- derive False via lem_2_4_inertia_proved.2 (since U ≅ C_2^2 ≤ J/V is noncyclic)!
  have hcontra_of_ext : ∀ (θ : LinearChar V), θ ≠ 1 →
      let J : Subgroup G :=
        { carrier := {g : G | ∀ x : V,
            θ.toFunC ⟨g⁻¹ * x.1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g⟩ = θ.toFunC x}
          one_mem' := fun x => by simp
          mul_mem' := fun {a b} ha hb x => by
            have h1 := ha x
            have h2 := hb ⟨a⁻¹ * x.1 * a, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 a⟩
            simpa [mul_assoc] using h2.trans h1
          inv_mem' := fun {a} ha x => by
            have h1 := ha ⟨a * x.1 * a⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 a⟩
            simpa [mul_assoc] using h1.symm }
      (hR_le_J : R ≤ J) → (∃ θ_ext : LinearChar J, ∀ v : V, θ_ext ⟨v.1, hR_le_J (hV_le_R v.2)⟩ = θ v) → False := by
    intro θ hθ_ne1 J hR_le_J ⟨θ_ext, hθ_ext⟩
    have hV_le_J : V ≤ J := hV_le_R.trans hR_le_J
    have hθ_irr : IsIrredChar V θ.toFunC := by
      let ρ : Representation ℂ V ℂ :=
        { toFun := fun v => (θ v : ℂ) • LinearMap.id
          map_one' := by ext; simp
          map_mul' := fun a b => by ext; simp [mul_comm] }
      have hρ_irr : Representation.IsIrreducible ρ :=
        { exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ ℂ) (congrArg Subrepresentation.toSubmodule h)⟩
          eq_bot_or_eq_top := fun W => (eq_bot_or_eq_top W.toSubmodule).imp
            (fun h => Subrepresentation.toSubmodule_injective (a₂ := ⊥) h)
            (fun h => Subrepresentation.toSubmodule_injective (a₂ := ⊤) h) }
      have hch : θ.toFunC = ρ.character := by ext v; simp [ρ, LinearChar.toFunC, Representation.character]
      rw [hch]; exact isIrredChar_of_rep ρ
    have hθ_ne_triv : θ.toFunC ≠ trivChar V := fun h => hθ_ne1 (MonoidHom.ext fun v => Units.ext (congr_fun h v))
    obtain ⟨χ, hχ_irr, hmult1⟩ := exists_irred_mult_one_of_linear_ext V θ J (fun _ => Iff.rfl) hV_le_J θ_ext
      (fun v => hθ_ext v)
    have hS_cyc_all := (lem_2_4_inertia_proved 2 Nat.prime_two hloc2 V hVmin.2.1 θ.toFunC hθ_irr hθ_ne_triv).2
      ⟨χ, hχ_irr, 1, by norm_num, by simpa using hmult1⟩
    -- Embed U ≅ C_2^2 into J ⧸ V.subgroupOf J, contradicting every Sylow 2-subgroup being cyclic!
    let V_in_J : Subgroup J := V.subgroupOf J
    haveI : V_in_J.Normal := Subgroup.normal_subgroupOf
    let fUJ : U →* J ⧸ V_in_J :=
      { toFun := fun u =>
          let r := (QuotientGroup.mk_surjective u.1).choose
          have hr : r ∈ R := by
            change QuotientGroup.mk r ∈ U; rw [(QuotientGroup.mk_surjective u.1).choose_spec]; exact u.2
          QuotientGroup.mk (s := V_in_J) ⟨r, hR_le_J hr⟩
        map_one' := by
          rw [QuotientGroup.eq_one_iff]
          change (QuotientGroup.mk_surjective (1 : H)).choose ∈ V
          rw [← QuotientGroup.eq_one_iff]; exact (QuotientGroup.mk_surjective (1 : H)).choose_spec
        map_mul' := fun a b => by
          rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
          change ((QuotientGroup.mk_surjective (a.1 * b.1)).choose)⁻¹ *
            ((QuotientGroup.mk_surjective a.1).choose * (QuotientGroup.mk_surjective b.1).choose) ∈ V
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul,
            (QuotientGroup.mk_surjective (a.1 * b.1)).choose_spec,
            (QuotientGroup.mk_surjective a.1).choose_spec,
            (QuotientGroup.mk_surjective b.1).choose_spec, inv_mul_cancel] }
    have hfUJ_inj : Function.Injective fUJ := by
      rw [injective_iff_map_eq_one]; intro u hu
      change QuotientGroup.mk (s := V_in_J) _ = 1 at hu
      rw [QuotientGroup.eq_one_iff] at hu
      apply Subtype.ext
      have h1 : QuotientGroup.mk (s := V) (QuotientGroup.mk_surjective u.1).choose = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hu
      rwa [(QuotientGroup.mk_surjective u.1).choose_spec] at h1
    have hUp : IsPGroup 2 fUJ.range := by
      have h1 : IsPGroup 2 U := fun u => ⟨1, by rw [pow_one]; exact hU_exp u⟩
      exact h1.of_surjective fUJ.rangeRestrict fUJ.rangeRestrict_surjective
    obtain ⟨S, hS⟩ := hUp.exists_le_sylow
    have hS_cyc : IsCyclic S := hS_cyc_all S
    let emb : U →* S := (Subgroup.inclusion hS).comp fUJ.rangeRestrict
    have hemb_inj : Function.Injective emb :=
      (Subgroup.inclusion_injective hS).comp (fun a b h => hfUJ_inj (congr_arg Subtype.val h))
    let eUS := MulEquiv.ofBijective emb.rangeRestrict ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
    have hU_cyc : IsCyclic U := isCyclic_of_surjective eUS.symm.toMonoidHom eUS.symm.surjective
    obtain ⟨g, hg⟩ := hU_cyc.exists_generator
    have hd := orderOf_dvd_of_pow_eq_one (hU_exp g)
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hU_card] at hd
    norm_num at hd
  -- Now equip Additive (R ⧸ Xsub.subgroupOf R) as a ZMod 2-vector space!
  let RX := R ⧸ Xsub.subgroupOf R
  letI : CommGroup RX := { (inferInstance : Group RX) with mul_comm := hRX_ab }
  letI : AddCommGroup (Additive RX) := inferInstance
  letI : Module (ZMod 2) (Additive RX) :=
    { smul := fun c z => Additive.ofMul ((Additive.toMul z) ^ c.val)
      one_smul := fun z => by change Additive.ofMul ((Additive.toMul z) ^ (1 : ZMod 2).val) = z; rw [ZMod.val_one, pow_one, ofMul_toMul]
      mul_smul := fun a b z => by
        change Additive.ofMul ((Additive.toMul z) ^ (a * b).val) = Additive.ofMul (((Additive.toMul z) ^ b.val) ^ a.val)
        rw [← pow_mul, mul_comm b.val a.val, ZMod.val_mul]
        have hdiv : a.val * b.val = 2 * ((a.val * b.val) / 2) + (a.val * b.val) % 2 := (Nat.div_add_mod _ 2).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, hRX_exp, one_pow, one_mul]
      smul_zero := fun c => by change Additive.ofMul ((1 : RX) ^ c.val) = Additive.ofMul 1; rw [one_pow]
      smul_add := fun c v w => by
        change Additive.ofMul ((Additive.toMul v * Additive.toMul w) ^ c.val) =
          Additive.ofMul ((Additive.toMul v) ^ c.val * (Additive.toMul w) ^ c.val)
        rw [mul_pow]
      add_smul := fun a b z => by
        change Additive.ofMul ((Additive.toMul z) ^ (a + b).val) =
          Additive.ofMul ((Additive.toMul z) ^ a.val * (Additive.toMul z) ^ b.val)
        rw [← pow_add, ZMod.val_add]
        have hdiv : a.val + b.val = 2 * ((a.val + b.val) / 2) + (a.val + b.val) % 2 := (Nat.div_add_mod _ 2).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, hRX_exp, one_pow, one_mul]
      zero_smul := fun z => by
        change Additive.ofMul ((Additive.toMul z) ^ (0 : ZMod 2).val) = Additive.ofMul 1
        rw [ZMod.val_zero, pow_zero] }
  let ιV_RX : Additive V →ₗ[ZMod 2] Additive RX :=
    { toFun := fun v => Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) ⟨(Additive.toMul v).1, hV_le_R (Additive.toMul v).2⟩)
      map_add' := fun a b => by
        apply Additive.toMul.injective; simp only [toMul_add, toMul_ofMul, ← QuotientGroup.mk_mul]; rfl
      map_smul' := fun c a => by
        apply Additive.toMul.injective
        change QuotientGroup.mk (s := Xsub.subgroupOf R) ⟨((Additive.toMul a) ^ c.val).1, _⟩ =
          (QuotientGroup.mk (s := Xsub.subgroupOf R) ⟨(Additive.toMul a).1, _⟩) ^ c.val
        rw [← QuotientGroup.mk_pow]; congr 1 }
  have hker_ι : LinearMap.ker ιV_RX = Xmod := by
    ext v; rw [LinearMap.mem_ker]
    change Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) ⟨(Additive.toMul v).1, _⟩) = Additive.ofMul 1 ↔ v ∈ Xmod
    rw [Additive.ofMul.injective.eq_iff, QuotientGroup.eq_one_iff]
    change (Additive.toMul v).1 ∈ Xsub ↔ v ∈ Xmod
    constructor
    · rintro ⟨hv, hX⟩; convert hX using 1; apply Additive.toMul.injective; rfl
    · intro hv; exact ⟨(Additive.toMul v).2, by convert hv using 1; apply Additive.toMul.injective; rfl⟩
  -- Split on A.index = 1 vs A.index = 2!
  rcases hH_idx with hA1 | hA2
  · -- Case 1: H = A (A.index = 1)! Pick ANY nonzero φ vanishing on Xmod!
    have hA_top : A = ⊤ := Subgroup.index_eq_one.mp hA1
    -- Since Xmod ≠ ⊤, pick a linear functional φ : Additive V →ₗ[ZMod 2] ZMod 2 with φ ≠ 0 and Xmod ≤ ker φ!
    have hex_φ : ∃ φ : Additive V →ₗ[ZMod 2] ZMod 2, φ ≠ 0 ∧ ∀ x ∈ Xmod, φ x = 0 := by
      have hnt : Nontrivial (Additive V ⧸ Xmod) := Submodule.Quotient.nontrivial_iff.mpr hX_ne_top
      obtain ⟨q0, hq0⟩ := exists_ne (0 : Additive V ⧸ Xmod)
      let bQ := Module.Basis.ofVectorSpace (ZMod 2) (Additive V ⧸ Xmod)
      have hex_i : ∃ i, bQ.repr q0 i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hq0 (bQ.repr.injective (by ext i; simp [hall i]))
      obtain ⟨i0, hi0⟩ := hex_i
      let ψ : (Additive V ⧸ Xmod) →ₗ[ZMod 2] ZMod 2 := bQ.coord i0
      refine ⟨ψ.comp Xmod.mkQ, fun h0 => hi0 (by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective Xmod q0
        exact LinearMap.congr_fun h0 v), fun x hx => by
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Xmod).mpr hx, map_zero]⟩
    obtain ⟨φ, hφ_ne, hφ_X⟩ := hex_φ
    obtain ⟨θ, hθ_ne1, hθ_val, hθ_stab, hIA_eq_U⟩ := hmk_lambda φ hφ_ne hφ_X
    -- Extend φ across ιV_RX to φ_hat : Additive RX →ₗ[ZMod 2] ZMod 2!
    let V_in_RX : Submodule (ZMod 2) (Additive RX) := LinearMap.range ιV_RX
    have hφ_desc : ∃ ψ : V_in_RX →ₗ[ZMod 2] ZMod 2, ∀ v : Additive V, ψ ⟨ιV_RX v, ⟨v, rfl⟩⟩ = φ v := by
      let f_quot : (Additive V ⧸ Xmod) ≃ₗ[ZMod 2] V_in_RX :=
        (Submodule.quotEquivOfEq _ _ hker_ι.symm).trans ιV_RX.quotKerEquivRange
      let φ_q : (Additive V ⧸ Xmod) →ₗ[ZMod 2] ZMod 2 :=
        Xmod.liftQ φ (fun x hx => hφ_X x hx)
      refine ⟨φ_q.comp f_quot.symm.toLinearMap, fun v => ?_⟩
      have h1 : f_quot (Submodule.Quotient.mk v) = ⟨ιV_RX v, ⟨v, rfl⟩⟩ := rfl
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← h1, f_quot.symm_apply_apply]
      rfl
    obtain ⟨ψ, hψ⟩ := hφ_desc
    obtain ⟨φ_hat, hφ_hat⟩ := LinearMap.exists_extend (f := ψ)
    -- Convert φ_hat into a linear character θ_R : LinearChar R extending θ!
    let θ_R : LinearChar R :=
      { toFun := fun r => if φ_hat (Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) r)) = 0 then 1 else -1
        map_one' := by simp
        map_mul' := fun a b => by
          have hadd : φ_hat (Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) (a * b))) =
              φ_hat (Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) a)) +
              φ_hat (Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) b)) := by
            rw [QuotientGroup.mk_mul, ← map_add]; rfl
          rw [hadd]
          rcases zmod2_cases_nc (φ_hat (Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) a))) with ha | ha <;>
            rcases zmod2_cases_nc (φ_hat (Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) b))) with hb | hb <;>
            simp [ha, hb, show (1 : ZMod 2) + 1 = 0 from rfl, zmod2_one_ne_zero_nc] }
    have hJ_eq_R : ∀ g : G, (∀ x : V, θ.toFunC ⟨g⁻¹ * x.1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g⟩ = θ.toFunC x) ↔ g ∈ R := fun g => by
      rw [hθ_stab g]
      constructor
      · intro hfix; exact hIA_eq_U g (hA_top ▸ Subgroup.mem_top _) hfix
      · intro hgR v
        have hdiff := hRV_comm_X g hgR (Additive.toMul v).1 (Additive.toMul v).2
        have heq : Additive.ofMul ⟨g * (Additive.toMul v).1 * g⁻¹ * (Additive.toMul v).1⁻¹, hdiff.1⟩ =
            act (QuotientGroup.mk g) v - v := by
          apply Additive.toMul.injective
          rw [toMul_ofMul, toMul_sub, div_eq_mul_inv]
          conv_rhs => rw [← ofMul_toMul v]
          rw [hact_mk, toMul_ofMul]; rfl
        have h0 := hφ_X _ (heq ▸ hdiff.2)
        rw [map_sub] at h0; exact sub_eq_zero.mp h0
    apply hcontra_of_ext θ hθ_ne1 (fun g hg => (hJ_eq_R g).mpr hg)
    refine ⟨θ_R.comp (Subgroup.inclusion (fun g hg => (hJ_eq_R g).mp hg)), fun v => ?_⟩
    change (if φ_hat (ιV_RX (Additive.ofMul v)) = 0 then (1 : ℂˣ) else -1) = θ v
    have hval : φ_hat (ιV_RX (Additive.ofMul v)) = φ (Additive.ofMul v) := by
      have h1 := LinearMap.congr_fun hφ_hat ⟨ιV_RX (Additive.ofMul v), ⟨Additive.ofMul v, rfl⟩⟩
      exact h1.trans (hψ (Additive.ofMul v))
    rw [hθ_val v, hval]
  · -- Case 2: A.index = 2 (H ≅ S_5)!
    obtain ⟨σ, hσ_notA, hσ2_U, hσ_normU, hστ⟩ := hσ_if hA2
    -- Note σ stabilizes Xmod (since σ normalizes U)!
    have hX_σ_inv : ∀ x ∈ Xmod, act σ x ∈ Xmod := fun x hx u => by
      have hu' : σ⁻¹ * u.1 * σ ∈ U := by
        have h2 : σ * (σ * u.1 * σ⁻¹) * σ⁻¹ = u.1 := by
          have hc : σ ^ 2 * u.1 = u.1 * σ ^ 2 := congr_arg Subtype.val (hU_ab ⟨σ ^ 2, hσ2_U⟩ u)
          calc σ * (σ * u.1 * σ⁻¹) * σ⁻¹ = σ ^ 2 * u.1 * (σ ^ 2)⁻¹ := by rw [sq]; group
            _ = u.1 * σ ^ 2 * (σ ^ 2)⁻¹ := by rw [hc]
            _ = u.1 := by group
        have h3 : σ⁻¹ * u.1 * σ = σ * u.1 * σ⁻¹ := by
          calc σ⁻¹ * u.1 * σ = σ⁻¹ * (σ * (σ * u.1 * σ⁻¹) * σ⁻¹) * σ := by rw [h2]
            _ = σ * u.1 * σ⁻¹ := by group
        rw [h3]; exact hσ_normU u.1 u.2
      change (act u.1 * act σ) x = act σ x
      have hc : u.1 * σ = σ * (σ⁻¹ * u.1 * σ) := by group
      rw [← map_mul, hc, map_mul, LinearEquiv.mul_apply, hx ⟨_, hu'⟩]
    -- Induced action of σ on V / Xmod (2-dimensional) has order 2 (not trivial, because σ inverts τ which has order 3 on V / Xmod)!
    let σQ : (Additive V ⧸ Xmod) →ₗ[ZMod 2] (Additive V ⧸ Xmod) :=
      Xmod.mapQ Xmod (act σ : Additive V →ₗ[ZMod 2] Additive V) (fun x hx => hX_σ_inv x hx)
    let τQ : (Additive V ⧸ Xmod) →ₗ[ZMod 2] (Additive V ⧸ Xmod) :=
      Xmod.mapQ Xmod (act τ : Additive V →ₗ[ZMod 2] Additive V) (fun x hx => hX_τ_inv x hx)
    have hσQ_sq : σQ * σQ = 1 := by
      ext v
      change Submodule.Quotient.mk (act σ (act σ v)) = Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq]
      have h1 : act σ (act σ v) = act (σ ^ 2) v := by
        change (act σ * act σ) v = _; rw [← map_mul, ← sq]
      rw [h1]
      obtain ⟨r, hr⟩ := QuotientGroup.mk_surjective (σ ^ 2)
      have hrR : r ∈ R := by change QuotientGroup.mk r ∈ U; rw [hr]; exact hσ2_U
      have hdiff := hRV_comm_X r hrR (Additive.toMul v).1 (Additive.toMul v).2
      have heq : Additive.ofMul ⟨r * (Additive.toMul v).1 * r⁻¹ * (Additive.toMul v).1⁻¹, hdiff.1⟩ =
          act (σ ^ 2) v - v := by
        rw [← hr]; apply Additive.toMul.injective
        rw [toMul_ofMul, toMul_sub, div_eq_mul_inv]
        conv_rhs => rw [← ofMul_toMul v]
        rw [hact_mk, toMul_ofMul]; rfl
      rw [← heq]; exact hdiff.2
    have hσQ_ne1 : σQ ≠ 1 := by
      intro h1
      -- If σQ = 1, then τQ = σQ * τQ * σQ = τQ⁻¹ ⇒ τQ^2 = 1; combined with τQ^3 = 1 ⇒ τQ = 1!
      -- But τ fixes NO nonzero vector on V/Xmod (if act τ v - v ∈ Xmod, then v ∈ Xmod as proved in Step 6)!
      have hτQ_inv : τQ * τQ = 1 := by
        have hconj : σQ * τQ = (τQ * τQ) * σQ := by
          ext v
          change Submodule.Quotient.mk (act σ (act τ v)) = Submodule.Quotient.mk (act τ (act τ (act σ v)))
          congr 1
          change (act σ * act τ) v = (act τ * act τ * act σ) v
          rw [← map_mul, ← map_mul, ← map_mul, ← sq]
          have heq : σ * τ = τ ^ 2 * σ := by
            have hinv : τ⁻¹ = τ ^ 2 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, hτ_cubed])
            calc σ * τ = (σ * τ * σ⁻¹) * σ := by group
              _ = τ⁻¹ * σ := by rw [hστ]
              _ = τ ^ 2 * σ := by rw [hinv]
          rw [heq]
        rw [h1, mul_one, one_mul] at hconj
        have hτQ3 : τQ * (τQ * τQ) = 1 := by
          ext v
          change Submodule.Quotient.mk (act τ (act τ (act τ v))) = Submodule.Quotient.mk v
          congr 1; change (act τ * act τ * act τ) v = v
          rw [← map_mul, ← map_mul, ← sq, ← pow_succ, hτ_cubed, map_one]; rfl
        rw [← hconj] at hτQ3; exact hτQ3
      have hτQ_eq1 : τQ = 1 := by
        have hτQ3 : τQ * (τQ * τQ) = 1 := by
          ext v
          change Submodule.Quotient.mk (act τ (act τ (act τ v))) = Submodule.Quotient.mk v
          congr 1; change (act τ * act τ * act τ) v = v
          rw [← map_mul, ← map_mul, ← sq, ← pow_succ, hτ_cubed, map_one]; rfl
        rw [hτQ_inv, mul_one] at hτQ3; exact hτQ3
      -- Pick v ∉ Xmod: then act τ v - v ∈ Xmod, forcing v ∈ Xmod (contradiction)!
      have hex_notX : ∃ v : Additive V, v ∉ Xmod := by
        by_contra hall; push Not at hall
        exact hX_ne_top (eq_top_iff.mpr fun v _ => hall v)
      obtain ⟨v, hv_notX⟩ := hex_notX
      have hdiffX : act τ v - v ∈ Xmod := by
        have hq : τQ (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := by rw [hτQ_eq1]; rfl
        exact (Submodule.Quotient.eq Xmod).mp hq
      let fτ : Xmod →ₗ[ZMod 2] Xmod :=
        { toFun := fun x => ⟨act τ x.1 - x.1, Xmod.sub_mem (hX_τ_inv x.1 x.2) x.2⟩
          map_add' := fun a b => Subtype.ext (by
            change act τ (a.1 + b.1) - (a.1 + b.1) = (act τ a.1 - a.1) + (act τ b.1 - b.1)
            rw [map_add]; abel)
          map_smul' := fun c a => Subtype.ext (by change act τ (c • a.1) - c • a.1 = c • (act τ a.1 - a.1); rw [map_smul, smul_sub]) }
      have hfτ_surj : Function.Surjective fτ := Finite.injective_iff_surjective.mp (by
        rw [injective_iff_map_eq_zero]; intro x hx
        exact Subtype.ext (hord3_nfix τ hτ_ord x.1 (sub_eq_zero.mp (congr_arg Subtype.val hx))))
      obtain ⟨x0, hx0⟩ := hfτ_surj ⟨act τ v - v, hdiffX⟩
      have hdiff0 : act τ (v - x0.1) = v - x0.1 := by
        rw [map_sub]
        have hx0' : act τ x0.1 - x0.1 = act τ v - v := congr_arg Subtype.val hx0
        apply sub_eq_zero.mp
        calc act τ v - act τ x0.1 - (v - x0.1)
            = (act τ v - v) - (act τ x0.1 - x0.1) := by abel
          _ = 0 := by rw [hx0', sub_self]
      have heq0 : v - x0.1 = 0 := hord3_nfix τ hτ_ord _ hdiff0
      exact hv_notX (sub_eq_zero.mp heq0 ▸ x0.2)
    -- Therefore ker(σQ - 1) has dimension 1 in the 2-D space V / Xmod!
    have hQ_dim : Module.finrank (ZMod 2) (Additive V ⧸ Xmod) = 2 := by
      have h1 := Submodule.finrank_quotient_add_finrank Xmod; omega
    have hkerσQ_dim : Module.finrank (ZMod 2) (LinearMap.ker (σQ - LinearMap.id)) = 1 := by
      have h2q : ∀ z : Additive V ⧸ Xmod, z + z = 0 := fun z => by
        have := two_smul (ZMod 2) z; rw [show (2 : ZMod 2) = 0 from rfl, zero_smul] at this; exact this.symm
      have him_le : LinearMap.range (σQ - LinearMap.id) ≤ LinearMap.ker (σQ - LinearMap.id) := by
        rintro _ ⟨q, rfl⟩
        rw [LinearMap.mem_ker]
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
        have hsq : σQ (σQ q) = q := LinearMap.congr_fun hσQ_sq q
        rw [hsq]
        calc q - σQ q - (σQ q - q) = (q + q) - (σQ q + σQ q) := by abel
          _ = 0 := by rw [h2q, h2q, sub_self]
      have hrn := LinearMap.finrank_range_add_finrank_ker (σQ - LinearMap.id)
      have hle := Submodule.finrank_mono him_le
      have hlt2 : Module.finrank (ZMod 2) (LinearMap.ker (σQ - LinearMap.id)) < 2 := by
        by_contra hge2; push Not at hge2
        have htop : LinearMap.ker (σQ - LinearMap.id) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by have := Submodule.finrank_le (LinearMap.ker (σQ - LinearMap.id)); omega)
        exact hσQ_ne1 (LinearMap.ext fun q => sub_eq_zero.mp (by
          change (σQ - (LinearMap.id : (Additive V ⧸ Xmod) →ₗ[ZMod 2] (Additive V ⧸ Xmod))) q = 0
          rw [← LinearMap.mem_ker, htop]; trivial))
      omega
    -- Pick the unique nonzero φQ : (V / Xmod) →ₗ[ZMod 2] ZMod 2 vanishing on ker(σQ - 1), and pull back to φ : V →ₗ ZMod 2!
    have hex_φQ : ∃ φQ : (Additive V ⧸ Xmod) →ₗ[ZMod 2] ZMod 2,
        φQ ≠ 0 ∧ ∀ q ∈ LinearMap.ker (σQ - LinearMap.id), φQ q = 0 := by
      have hne_top : LinearMap.ker (σQ - LinearMap.id) ≠ ⊤ := fun ht => by
        have := congr_arg (fun S : Submodule (ZMod 2) (Additive V ⧸ Xmod) => Module.finrank (ZMod 2) S) ht
        rw [hkerσQ_dim, finrank_top, hQ_dim] at this; omega
      have hnt : Nontrivial ((Additive V ⧸ Xmod) ⧸ LinearMap.ker (σQ - LinearMap.id)) :=
        Submodule.Quotient.nontrivial_iff.mpr hne_top
      obtain ⟨q0, hq0⟩ := exists_ne (0 : (Additive V ⧸ Xmod) ⧸ LinearMap.ker (σQ - LinearMap.id))
      let bQ := Module.Basis.ofVectorSpace (ZMod 2) ((Additive V ⧸ Xmod) ⧸ LinearMap.ker (σQ - LinearMap.id))
      have hex_i : ∃ i, bQ.repr q0 i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hq0 (bQ.repr.injective (by ext i; simp [hall i]))
      obtain ⟨i0, hi0⟩ := hex_i
      let ψ : ((Additive V ⧸ Xmod) ⧸ LinearMap.ker (σQ - LinearMap.id)) →ₗ[ZMod 2] ZMod 2 := bQ.coord i0
      refine ⟨ψ.comp (LinearMap.ker (σQ - LinearMap.id)).mkQ, fun h0 => hi0 (by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q0
        exact LinearMap.congr_fun h0 x), fun q hq => by
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hq, map_zero]⟩
    obtain ⟨φQ, hφQ_ne, hφQ_ker⟩ := hex_φQ
    let φ : Additive V →ₗ[ZMod 2] ZMod 2 := φQ.comp Xmod.mkQ
    have hφ_ne : φ ≠ 0 := fun h0 => hφQ_ne (LinearMap.ext fun q => by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective Xmod q
      exact LinearMap.congr_fun h0 v)
    have hφ_X : ∀ x ∈ Xmod, φ x = 0 := fun x hx => by
      simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Xmod).mpr hx, map_zero]
    have hφ_σ_inv : ∀ v : Additive V, φ (act σ v) = φ v := fun v => by
      have h2q : ∀ z : Additive V ⧸ Xmod, z + z = 0 := fun z => by
        have := two_smul (ZMod 2) z; rw [show (2 : ZMod 2) = 0 from rfl, zero_smul] at this; exact this.symm
      have hdiff : σQ (Xmod.mkQ v) - Xmod.mkQ v ∈ LinearMap.ker (σQ - LinearMap.id) := by
        rw [LinearMap.mem_ker]; simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
        have hsq : σQ (σQ (Xmod.mkQ v)) = Xmod.mkQ v := LinearMap.congr_fun hσQ_sq (Xmod.mkQ v)
        rw [hsq]
        calc Xmod.mkQ v - σQ (Xmod.mkQ v) - (σQ (Xmod.mkQ v) - Xmod.mkQ v)
            = (Xmod.mkQ v + Xmod.mkQ v) - (σQ (Xmod.mkQ v) + σQ (Xmod.mkQ v)) := by abel
          _ = 0 := by rw [h2q, h2q, sub_self]
      have h0 := hφQ_ker _ hdiff
      rw [map_sub] at h0; exact sub_eq_zero.mp h0
    obtain ⟨θ, hθ_ne1, hθ_val, hθ_stab, hIA_eq_U⟩ := hmk_lambda φ hφ_ne hφ_X
    -- Lift σ to sigma_lift ∈ G; then J := I_G(θ) = ⟨R, sigma_lift⟩ with [J : R] = 2 and R ◁ J!
    obtain ⟨sigma_lift, hsigma_lift_mk⟩ := QuotientGroup.mk_surjective σ
    have hsigma_lift_norm_R : ∀ r ∈ R, sigma_lift * r * sigma_lift⁻¹ ∈ R := fun r hr => by
      change QuotientGroup.mk (sigma_lift * r * sigma_lift⁻¹) ∈ U
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hsigma_lift_mk]
      exact hσ_normU _ hr
    have hsigma_lift_norm_X : ∀ x ∈ Xsub, sigma_lift * x * sigma_lift⁻¹ ∈ Xsub := fun x hx => by
      have hV : sigma_lift * x * sigma_lift⁻¹ ∈ V := Subgroup.Normal.conj_mem inferInstance x hx.1 sigma_lift
      refine ⟨hV, ?_⟩
      have heq : Additive.ofMul (⟨sigma_lift * x * sigma_lift⁻¹, hV⟩ : V) = act σ (Additive.ofMul ⟨x, hx.1⟩) := by
        rw [← hsigma_lift_mk]; apply Additive.toMul.injective; rw [hact_mk, toMul_ofMul]
      rw [heq]; exact hX_σ_inv _ hx.2
    have hsigma_lift2_R : sigma_lift ^ 2 ∈ R := by
      change QuotientGroup.mk (sigma_lift ^ 2) ∈ U; rw [QuotientGroup.mk_pow, hsigma_lift_mk]; exact hσ2_U
    have hsigma_lift_not_R : sigma_lift ∉ R := fun h => hσ_notA (hU_le (by rwa [← hsigma_lift_mk]))
    -- Show J = I_G(θ) consists of R ∪ sigma_lift R!
    let J : Subgroup G :=
      { carrier := {g : G | ∀ x : V,
          θ.toFunC ⟨g⁻¹ * x.1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g⟩ = θ.toFunC x}
        one_mem' := fun x => by simp
        mul_mem' := fun {a b} ha hb x => by
          have h1 := ha x
          have h2 := hb ⟨a⁻¹ * x.1 * a, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 a⟩
          simpa [mul_assoc] using h2.trans h1
        inv_mem' := fun {a} ha x => by
          have h1 := ha ⟨a * x.1 * a⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 a⟩
          simpa [mul_assoc] using h1.symm }
    have hR_le_J : R ≤ J := fun r hr => (hθ_stab r).mpr fun v => by
      have hdiff := hRV_comm_X r hr (Additive.toMul v).1 (Additive.toMul v).2
      have heq : Additive.ofMul ⟨r * (Additive.toMul v).1 * r⁻¹ * (Additive.toMul v).1⁻¹, hdiff.1⟩ =
          act (QuotientGroup.mk r) v - v := by
        apply Additive.toMul.injective
        rw [toMul_ofMul, toMul_sub, div_eq_mul_inv]
        conv_rhs => rw [← ofMul_toMul v]
        rw [hact_mk, toMul_ofMul]; rfl
      have h0 := hφ_X _ (heq ▸ hdiff.2)
      rw [map_sub] at h0; exact sub_eq_zero.mp h0
    have hsigma_lift_J : sigma_lift ∈ J := (hθ_stab sigma_lift).mpr (by rw [hsigma_lift_mk]; exact hφ_σ_inv)
    have hJ_decomp : ∀ g ∈ J, g ∈ R ∨ sigma_lift⁻¹ * g ∈ R := fun g hg => by
      by_cases hgA : QuotientGroup.mk (s := V) g ∈ A
      · left; exact hIA_eq_U g hgA ((hθ_stab g).mp hg)
      · right
        have hqcard : Nat.card (H ⧸ A) = 2 := by rw [Subgroup.index_eq_card] at hA2; exact hA2
        have hσg_A : QuotientGroup.mk (s := V) (sigma_lift⁻¹ * g) ∈ A := by
          rw [← QuotientGroup.eq_one_iff (N := A)]
          have h1 : QuotientGroup.mk (s := A) (QuotientGroup.mk (s := V) sigma_lift) ≠ 1 := by
            rw [hsigma_lift_mk]; exact mt (QuotientGroup.eq_one_iff _).mp hσ_notA
          have h2 : QuotientGroup.mk (s := A) (QuotientGroup.mk (s := V) g) ≠ 1 :=
            mt (QuotientGroup.eq_one_iff _).mp hgA
          -- In C_2, any two non-identity elements are equal!
          letI : Fintype (H ⧸ A) := Fintype.ofFinite _
          have hfc : Fintype.card (H ⧸ A) = 2 := by rwa [← Nat.card_eq_fintype_card]
          have heq : QuotientGroup.mk (s := A) (QuotientGroup.mk (s := V) sigma_lift) =
              QuotientGroup.mk (s := A) (QuotientGroup.mk (s := V) g) := by
            by_contra hne
            have h3 : ({(1 : H ⧸ A), QuotientGroup.mk (QuotientGroup.mk sigma_lift), QuotientGroup.mk (QuotientGroup.mk g)} : Finset (H ⧸ A)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hne]
              · simp [Ne.symm h1, Ne.symm h2]
            have hle := Finset.card_le_univ ({(1 : H ⧸ A), QuotientGroup.mk (QuotientGroup.mk sigma_lift), QuotientGroup.mk (QuotientGroup.mk g)} : Finset (H ⧸ A))
            omega
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, heq, inv_mul_cancel]
        exact hIA_eq_U (sigma_lift⁻¹ * g) hσg_A ((hθ_stab _).mp (J.mul_mem (J.inv_mem hsigma_lift_J) hg))
    -- Define the linear map cσ : Additive RX →ₗ[ZMod 2] Additive RX given by conjugation by sigma_lift!
    let cσ_hom : R →* RX :=
      { toFun := fun r => QuotientGroup.mk (s := Xsub.subgroupOf R) ⟨sigma_lift * r.1 * sigma_lift⁻¹, hsigma_lift_norm_R r.1 r.2⟩
        map_one' := by
          change QuotientGroup.mk (s := Xsub.subgroupOf R) ⟨sigma_lift * 1 * sigma_lift⁻¹, _⟩ = 1
          rw [show (⟨sigma_lift * 1 * sigma_lift⁻¹, hsigma_lift_norm_R (1 : R).1 (1 : R).2⟩ : R) = 1 from Subtype.ext (by simp), QuotientGroup.mk_one]
        map_mul' := fun a b => by
          rw [← QuotientGroup.mk_mul]; congr 1; apply Subtype.ext
          change sigma_lift * (a.1 * b.1) * sigma_lift⁻¹ = (sigma_lift * a.1 * sigma_lift⁻¹) * (sigma_lift * b.1 * sigma_lift⁻¹); group }
    let cσ_mul : RX →* RX := QuotientGroup.lift (Xsub.subgroupOf R) cσ_hom (fun x hx => by
      change QuotientGroup.mk (s := Xsub.subgroupOf R) ⟨sigma_lift * x.1 * sigma_lift⁻¹, _⟩ = 1
      rw [QuotientGroup.eq_one_iff]; exact hsigma_lift_norm_X x.1 hx)
    let cσ : Additive RX →ₗ[ZMod 2] Additive RX :=
      { toFun := fun z => Additive.ofMul (cσ_mul (Additive.toMul z))
        map_add' := fun a b => Additive.toMul.injective (map_mul cσ_mul (Additive.toMul a) (Additive.toMul b))
        map_smul' := fun c a => Additive.toMul.injective (map_pow cσ_mul (Additive.toMul a) c.val) }
    have hcσ_mk : ∀ r : R, cσ (Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) r)) =
        Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) ⟨sigma_lift * r.1 * sigma_lift⁻¹, hsigma_lift_norm_R r.1 r.2⟩) := fun r => rfl
    have hcσ_sq : cσ * cσ = 1 := by
      ext z; simp only [Module.End.mul_apply, Module.End.one_apply]
      obtain ⟨r, hr⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
      have hz : z = Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) r) :=
        Additive.toMul.injective (by rw [toMul_ofMul, hr])
      rw [hz, hcσ_mk, hcσ_mk]
      apply Additive.toMul.injective; simp only [toMul_ofMul]
      -- sigma_lift^2 ∈ R and RX is abelian, so conjugation by sigma_lift^2 acts trivially on RX!
      have heq : (⟨sigma_lift * (sigma_lift * r.1 * sigma_lift⁻¹) * sigma_lift⁻¹, hsigma_lift_norm_R _ (hsigma_lift_norm_R r.1 r.2)⟩ : R) = ⟨sigma_lift ^ 2, hsigma_lift2_R⟩ * r * ⟨sigma_lift ^ 2, hsigma_lift2_R⟩⁻¹ :=
        Subtype.ext (by change sigma_lift * (sigma_lift * r.1 * sigma_lift⁻¹) * sigma_lift⁻¹ = sigma_lift ^ 2 * r.1 * (sigma_lift ^ 2)⁻¹; rw [sq]; group)
      rw [heq, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hRX_ab, ← mul_assoc, inv_mul_cancel, one_mul]
    -- Key: (cσ - 1)(Additive RX) ∩ range(ιV_RX) maps into ker(φ)!
    -- So we can extend φ to φ_hat : Additive RX →ₗ[ZMod 2] ZMod 2 vanishing on range(cσ - 1)!
    let V_in_RX : Submodule (ZMod 2) (Additive RX) := LinearMap.range ιV_RX
    let ImD : Submodule (ZMod 2) (Additive RX) := LinearMap.range (cσ - LinearMap.id)
    have hφ_desc : ∃ ψ : V_in_RX →ₗ[ZMod 2] ZMod 2, ∀ v : Additive V, ψ ⟨ιV_RX v, ⟨v, rfl⟩⟩ = φ v := by
      let f_quot : (Additive V ⧸ Xmod) ≃ₗ[ZMod 2] V_in_RX :=
        (Submodule.quotEquivOfEq _ _ hker_ι.symm).trans ιV_RX.quotKerEquivRange
      let φ_q : (Additive V ⧸ Xmod) →ₗ[ZMod 2] ZMod 2 := Xmod.liftQ φ (fun x hx => hφ_X x hx)
      refine ⟨φ_q.comp f_quot.symm.toLinearMap, fun v => ?_⟩
      have h1 : f_quot (Submodule.Quotient.mk v) = ⟨ιV_RX v, ⟨v, rfl⟩⟩ := rfl
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← h1, f_quot.symm_apply_apply]; rfl
    obtain ⟨ψ, hψ⟩ := hφ_desc
    have hψ_vanish_inter : ∀ z : Additive RX, (hzV : z ∈ V_in_RX) → z ∈ ImD → ψ ⟨z, hzV⟩ = 0 := by
      rintro z ⟨v, rfl⟩ ⟨m, hm⟩
      rw [hψ v]
      -- Since ιV_RX v = (cσ - 1) m and (cσ - 1)^2 = 0, (cσ - 1)(ιV_RX v) = 0!
      have hc0 : (cσ - (LinearMap.id : Additive RX →ₗ[ZMod 2] Additive RX)) (ιV_RX v) = 0 := by
        rw [← hm]; simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
        have hsq : cσ (cσ m) = m := LinearMap.congr_fun hcσ_sq m
        have h2rx : ∀ z : Additive RX, z + z = 0 := fun z => by
          have := two_smul (ZMod 2) z; rw [show (2 : ZMod 2) = 0 from rfl, zero_smul] at this; exact this.symm
        rw [hsq]
        calc m - cσ m - (cσ m - m) = (m + m) - (cσ m + cσ m) := by abel
          _ = 0 := by rw [h2rx, h2rx, sub_self]
      -- Note cσ (ιV_RX v) = ιV_RX (act σ v), so ιV_RX (act σ v - v) = 0 ⇒ act σ v - v ∈ Xmod!
      have hcσ_ι : cσ (ιV_RX v) = ιV_RX (act σ v) := by
        change cσ (Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) ⟨(Additive.toMul v).1, _⟩)) = _
        rw [hcσ_mk]; apply Additive.toMul.injective; simp only [toMul_ofMul]
        congr 1; apply Subtype.ext
        conv_rhs => rw [← hsigma_lift_mk, ← ofMul_toMul v]
        rw [hact_mk]
      rw [LinearMap.sub_apply, LinearMap.id_apply, hcσ_ι, ← map_sub] at hc0
      have hmemX : act σ v - v ∈ Xmod := by rw [← hker_ι, LinearMap.mem_ker]; exact hc0
      have hqker : Xmod.mkQ v ∈ LinearMap.ker (σQ - LinearMap.id) := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
        change Submodule.Quotient.mk (act σ v) - Submodule.Quotient.mk v = 0
        rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]; exact hmemX
      exact hφQ_ker _ hqker
    -- Define ψ_sup : ↥(V_in_RX ⊔ ImD) →ₗ[ZMod 2] ZMod 2 by ψ on V_in_RX and 0 on ImD, then extend to Additive RX!
    let sumMap : (V_in_RX × ImD) →ₗ[ZMod 2] Additive RX := V_in_RX.subtype.coprod ImD.subtype
    let targetMap : (V_in_RX × ImD) →ₗ[ZMod 2] ZMod 2 := ψ.comp (LinearMap.fst (ZMod 2) V_in_RX ImD)
    have hker_le : LinearMap.ker sumMap ≤ LinearMap.ker targetMap := by
      rintro ⟨x, y⟩ hxy
      rw [LinearMap.mem_ker] at hxy ⊢
      change x.1 + y.1 = 0 at hxy
      have hx_eq : x.1 = -y.1 := eq_neg_of_add_eq_zero_left hxy
      have hx_ImD : x.1 ∈ ImD := hx_eq ▸ ImD.neg_mem y.2
      exact hψ_vanish_inter x.1 x.2 hx_ImD
    have hrange_sum : LinearMap.range sumMap = V_in_RX ⊔ ImD := by
      ext z; simp only [LinearMap.mem_range, Submodule.mem_sup, sumMap, LinearMap.coprod_apply, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨x, y⟩, rfl⟩; exact ⟨x.1, x.2, y.1, y.2, rfl⟩
      · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
    let ψ_sup : ↥(V_in_RX ⊔ ImD) →ₗ[ZMod 2] ZMod 2 :=
      ((LinearMap.ker sumMap).liftQ targetMap hker_le).comp
        ((sumMap.quotKerEquivRange.symm.toLinearMap).comp (LinearEquiv.ofEq _ _ hrange_sum.symm).toLinearMap)
    obtain ⟨φ_hat, hφ_hat⟩ := LinearMap.exists_extend (f := ψ_sup)
    have hφ_hat_V : ∀ v : Additive V, φ_hat (ιV_RX v) = φ v := fun v => by
      have hmem : ιV_RX v ∈ V_in_RX ⊔ ImD := Submodule.mem_sup_left ⟨v, rfl⟩
      have h1 : φ_hat (ιV_RX v) = ψ_sup ⟨ιV_RX v, hmem⟩ := LinearMap.congr_fun hφ_hat ⟨ιV_RX v, hmem⟩
      rw [h1]
      -- Compute ψ_sup on (⟨ιV_RX v, ...⟩ + 0)!
      have hpair : sumMap (⟨ιV_RX v, ⟨v, rfl⟩⟩, 0) = ιV_RX v := by simp [sumMap]
      have heq : (sumMap.quotKerEquivRange.symm (⟨ιV_RX v, hrange_sum ▸ hmem⟩)) =
          Submodule.Quotient.mk (⟨ιV_RX v, ⟨v, rfl⟩⟩, (0 : ImD)) := by
        apply sumMap.quotKerEquivRange.injective
        rw [LinearEquiv.apply_symm_apply]; exact Subtype.ext hpair.symm
      change ((LinearMap.ker sumMap).liftQ targetMap hker_le) (sumMap.quotKerEquivRange.symm ⟨ιV_RX v, _⟩) = φ v
      rw [heq]; exact hψ v
    have hφ_hat_ImD : ∀ m : Additive RX, φ_hat (cσ m - m) = 0 := fun m => by
      have hmem : cσ m - m ∈ V_in_RX ⊔ ImD := Submodule.mem_sup_right ⟨m, rfl⟩
      have h1 : φ_hat (cσ m - m) = ψ_sup ⟨cσ m - m, hmem⟩ := LinearMap.congr_fun hφ_hat ⟨cσ m - m, hmem⟩
      rw [h1]
      have hpair : sumMap (0, ⟨cσ m - m, ⟨m, rfl⟩⟩) = cσ m - m := by simp [sumMap]
      have heq : (sumMap.quotKerEquivRange.symm (⟨cσ m - m, hrange_sum ▸ hmem⟩)) =
          Submodule.Quotient.mk ((0 : V_in_RX), ⟨cσ m - m, ⟨m, rfl⟩⟩) := by
        apply sumMap.quotKerEquivRange.injective
        rw [LinearEquiv.apply_symm_apply]; exact Subtype.ext hpair.symm
      change ((LinearMap.ker sumMap).liftQ targetMap hker_le) (sumMap.quotKerEquivRange.symm ⟨cσ m - m, _⟩) = 0
      rw [heq]; exact map_zero ψ
    -- Build sigma_lift-invariant linear character θ_R : LinearChar R from φ_hat!
    let θ_R : LinearChar R :=
      { toFun := fun r => if φ_hat (Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) r)) = 0 then 1 else -1
        map_one' := by simp
        map_mul' := fun a b => by
          have hadd : φ_hat (Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) (a * b))) =
              φ_hat (Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) a)) +
              φ_hat (Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) b)) := by
            rw [QuotientGroup.mk_mul, ← map_add]; rfl
          rw [hadd]
          rcases zmod2_cases_nc (φ_hat (Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) a))) with ha | ha <;>
            rcases zmod2_cases_nc (φ_hat (Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) b))) with hb | hb <;>
            simp [ha, hb, show (1 : ZMod 2) + 1 = 0 from rfl, zmod2_one_ne_zero_nc] }
    have hθ_R_σ : ∀ r : R, θ_R ⟨sigma_lift * r.1 * sigma_lift⁻¹, hsigma_lift_norm_R r.1 r.2⟩ = θ_R r := fun r => by
      have h0 := hφ_hat_ImD (Additive.ofMul (QuotientGroup.mk (s := Xsub.subgroupOf R) r))
      rw [map_sub, hcσ_mk] at h0
      have heq := sub_eq_zero.mp h0
      simp only [θ_R, MonoidHom.coe_mk, OneHom.coe_mk, heq]
    -- Extend θ_R from R to J = R ∪ sigma_lift R using a square root α ∈ ℂˣ of θ_R(sigma_lift^2) ∈ {1, -1}!
    let α : ℂˣ := if θ_R ⟨sigma_lift ^ 2, hsigma_lift2_R⟩ = 1 then 1 else Units.mk0 Complex.I Complex.I_ne_zero
    have hα_sq : α * α = θ_R ⟨sigma_lift ^ 2, hsigma_lift2_R⟩ := by
      dsimp only [α]
      have hval : θ_R ⟨sigma_lift ^ 2, hsigma_lift2_R⟩ = 1 ∨ θ_R ⟨sigma_lift ^ 2, hsigma_lift2_R⟩ = -1 := by
        change (if _ then (1 : ℂˣ) else -1) = 1 ∨ (if _ then (1 : ℂˣ) else -1) = -1
        split_ifs <;> simp
      rcases hval with h1 | hm1
      · rw [if_pos h1, h1, mul_one]
      · rw [if_neg (by rw [hm1]; intro h; have := congr_arg Units.val h; norm_num at this), hm1]
        apply Units.ext; simp [Complex.I_mul_I]
    let θ_J : LinearChar J :=
      { toFun := fun j => if h : j.1 ∈ R then θ_R ⟨j.1, h⟩ else
          α * θ_R ⟨sigma_lift⁻¹ * j.1, (hJ_decomp j.1 j.2).resolve_left h⟩
        map_one' := by
          change (if h : (1 : G) ∈ R then θ_R ⟨1, h⟩ else _) = 1
          rw [dif_pos R.one_mem]; exact map_one θ_R
        map_mul' := fun a b => by
          by_cases ha : a.1 ∈ R <;> by_cases hb : b.1 ∈ R
          · have hab : (a * b).1 ∈ R := R.mul_mem ha hb
            rw [dif_pos ha, dif_pos hb, dif_pos hab, ← map_mul]; rfl
          · have hab : (a * b).1 ∉ R := fun h => hb (by
              have : b.1 = a.1⁻¹ * (a * b).1 := by change b.1 = a.1⁻¹ * (a.1 * b.1); group
              rw [this]; exact R.mul_mem (R.inv_mem ha) h)
            have hrb : sigma_lift⁻¹ * b.1 ∈ R := (hJ_decomp b.1 b.2).resolve_left hb
            have hrab : sigma_lift⁻¹ * (a * b).1 ∈ R := (hJ_decomp (a * b).1 (a * b).2).resolve_left hab
            rw [dif_pos ha, dif_neg hb, dif_neg hab]
            have hconj_a : sigma_lift⁻¹ * a.1 * sigma_lift ∈ R := by
              have h1 : sigma_lift⁻¹ * a.1 * sigma_lift = (sigma_lift ^ 2)⁻¹ * (sigma_lift * a.1 * sigma_lift⁻¹) * sigma_lift ^ 2 := by rw [sq]; group
              rw [h1]; exact R.mul_mem (R.mul_mem (R.inv_mem hsigma_lift2_R) (hsigma_lift_norm_R a.1 ha)) hsigma_lift2_R
            have heq_r : (⟨sigma_lift⁻¹ * (a * b).1, hrab⟩ : R) = ⟨sigma_lift⁻¹ * a.1 * sigma_lift, hconj_a⟩ * ⟨sigma_lift⁻¹ * b.1, hrb⟩ :=
              Subtype.ext (by change sigma_lift⁻¹ * (a.1 * b.1) = (sigma_lift⁻¹ * a.1 * sigma_lift) * (sigma_lift⁻¹ * b.1); group)
            have hθ_conj : θ_R ⟨sigma_lift⁻¹ * a.1 * sigma_lift, hconj_a⟩ = θ_R ⟨a.1, ha⟩ := by
              have h1 := hθ_R_σ ⟨sigma_lift⁻¹ * a.1 * sigma_lift, hconj_a⟩
              have h2 : (⟨sigma_lift * (sigma_lift⁻¹ * a.1 * sigma_lift) * sigma_lift⁻¹, hsigma_lift_norm_R _ hconj_a⟩ : R) = ⟨a.1, ha⟩ :=
                Subtype.ext (by group)
              rw [h2] at h1; exact h1.symm
            rw [heq_r, map_mul, hθ_conj]; rw [mul_left_comm]
          · have hab : (a * b).1 ∉ R := fun h => ha (by
              have : a.1 = (a * b).1 * b.1⁻¹ := by change a.1 = (a.1 * b.1) * b.1⁻¹; group
              rw [this]; exact R.mul_mem h (R.inv_mem hb))
            have hra : sigma_lift⁻¹ * a.1 ∈ R := (hJ_decomp a.1 a.2).resolve_left ha
            have hrab : sigma_lift⁻¹ * (a * b).1 ∈ R := (hJ_decomp (a * b).1 (a * b).2).resolve_left hab
            rw [dif_neg ha, dif_pos hb, dif_neg hab]
            have heq_r : (⟨sigma_lift⁻¹ * (a * b).1, hrab⟩ : R) = ⟨sigma_lift⁻¹ * a.1, hra⟩ * ⟨b.1, hb⟩ :=
              Subtype.ext (by change sigma_lift⁻¹ * (a.1 * b.1) = (sigma_lift⁻¹ * a.1) * b.1; group)
            rw [heq_r, map_mul]; rw [mul_assoc]
          · have hra : sigma_lift⁻¹ * a.1 ∈ R := (hJ_decomp a.1 a.2).resolve_left ha
            have hrb : sigma_lift⁻¹ * b.1 ∈ R := (hJ_decomp b.1 b.2).resolve_left hb
            have hab : (a * b).1 ∈ R := by
              have h1 : (a * b).1 = sigma_lift ^ 2 * (sigma_lift⁻¹ * (sigma_lift⁻¹ * a.1) * sigma_lift) * (sigma_lift⁻¹ * b.1) := by
                change a.1 * b.1 = _; rw [sq]; group
              have hconj : sigma_lift⁻¹ * (sigma_lift⁻¹ * a.1) * sigma_lift ∈ R := by
                have h2 : sigma_lift⁻¹ * (sigma_lift⁻¹ * a.1) * sigma_lift = (sigma_lift ^ 2)⁻¹ * (sigma_lift * (sigma_lift⁻¹ * a.1) * sigma_lift⁻¹) * sigma_lift ^ 2 := by rw [sq]; group
                rw [h2]; exact R.mul_mem (R.mul_mem (R.inv_mem hsigma_lift2_R) (hsigma_lift_norm_R _ hra)) hsigma_lift2_R
              rw [h1]; exact R.mul_mem (R.mul_mem hsigma_lift2_R hconj) hrb
            rw [dif_neg ha, dif_neg hb, dif_pos hab]
            have hconj : sigma_lift⁻¹ * (sigma_lift⁻¹ * a.1) * sigma_lift ∈ R := by
              have h2 : sigma_lift⁻¹ * (sigma_lift⁻¹ * a.1) * sigma_lift = (sigma_lift ^ 2)⁻¹ * (sigma_lift * (sigma_lift⁻¹ * a.1) * sigma_lift⁻¹) * sigma_lift ^ 2 := by rw [sq]; group
              rw [h2]; exact R.mul_mem (R.mul_mem (R.inv_mem hsigma_lift2_R) (hsigma_lift_norm_R _ hra)) hsigma_lift2_R
            have heq_r : (⟨(a * b).1, hab⟩ : R) = ⟨sigma_lift ^ 2, hsigma_lift2_R⟩ * ⟨sigma_lift⁻¹ * (sigma_lift⁻¹ * a.1) * sigma_lift, hconj⟩ * ⟨sigma_lift⁻¹ * b.1, hrb⟩ :=
              Subtype.ext (by
                change a.1 * b.1 = sigma_lift ^ 2 * (sigma_lift⁻¹ * (sigma_lift⁻¹ * a.1) * sigma_lift) * (sigma_lift⁻¹ * b.1)
                rw [sq]; group)
            have hθ_conj : θ_R ⟨sigma_lift⁻¹ * (sigma_lift⁻¹ * a.1) * sigma_lift, hconj⟩ = θ_R ⟨sigma_lift⁻¹ * a.1, hra⟩ := by
              have h1 := hθ_R_σ ⟨sigma_lift⁻¹ * (sigma_lift⁻¹ * a.1) * sigma_lift, hconj⟩
              have h2 : (⟨sigma_lift * (sigma_lift⁻¹ * (sigma_lift⁻¹ * a.1) * sigma_lift) * sigma_lift⁻¹, hsigma_lift_norm_R _ hconj⟩ : R) = ⟨sigma_lift⁻¹ * a.1, hra⟩ :=
                Subtype.ext (by group)
              rw [h2] at h1; exact h1.symm
            rw [heq_r, map_mul, map_mul, hθ_conj, ← hα_sq]; apply Units.ext; push_cast; ring }
    apply hcontra_of_ext θ hθ_ne1 hR_le_J
    refine ⟨θ_J, fun v => ?_⟩
    change (if h : v.1 ∈ R then θ_R ⟨v.1, h⟩ else _) = θ v
    rw [dif_pos (hV_le_R v.2)]
    change (if φ_hat (ιV_RX (Additive.ofMul v)) = 0 then (1 : ℂˣ) else -1) = θ v
    rw [hφ_hat_V (Additive.ofMul v), hθ_val v]

/-- **Subcase 1 (`H ≃* PSL(2, 4)` or `H ≃* S_5`) Exclusion**. -/
private lemma subcase_A5_S5_false
    (G : Type) [Group G] [Finite G] (hR : HasPropertyR G)
    (V : Subgroup G) [V.Normal]
    (hVmin : IsMinimalNormal V) (hVncent : ¬ V ≤ Subgroup.center G)
    (hVp : IsPGroup 2 V) (hVab : IsMulCommutative V) (hVexp : ∀ v : V, v ^ 2 = 1)
    (hFaith : Subgroup.centralizer (V : Set G) = V)
    (hH : Nonempty ((G ⧸ V) ≃* PSL(2, GaloisField 2 2)) ∨ Nonempty ((G ⧸ V) ≃* Equiv.Perm (Fin 5))) :
    False := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases hH with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · -- H ≃* PSL(2, GaloisField 2 2): pull back A = ⊤, U = upper unitriangular, τ = diag(ω, ω⁻¹)!
    let K := GaloisField 2 2
    letI : Fintype K := Fintype.ofFinite K
    have hK_card : Nat.card K = 4 := GaloisField.card 2 2 (by norm_num)
    have hK_fcard : Fintype.card K = 4 := by rw [← Nat.card_eq_fintype_card, hK_card]
    have hKu_card : Fintype.card Kˣ = 3 := by rw [Fintype.card_units, hK_fcard]
    have hPSL_card : Nat.card (PSL(2, K)) = 60 := by
      have h1 := card_PSL2_field_nc K 2
      rw [hK_card] at h1
      have hgcd : Nat.gcd 2 (4 - 1) = 1 := by norm_num
      rw [hgcd, Nat.div_one] at h1; rw [h1]; norm_num
    let mkU : K → SL(2, K) := fun a => ⟨!![1, a; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
    let toPSLM : Multiplicative K →* PSL(2, K) :=
      { toFun := fun x => QuotientGroup.mk (mkU (Multiplicative.toAdd x))
        map_one' := by
          have h1 : mkU 0 = 1 := Subtype.ext (by
            change (!![1, (0 : K); 0, 1] : Matrix (Fin 2) (Fin 2) K) = 1
            ext i j; rcases fin2_cases_nc i with rfl | rfl <;> rcases fin2_cases_nc j with rfl | rfl <;> simp)
          change QuotientGroup.mk (mkU (Multiplicative.toAdd (1 : Multiplicative K))) = 1
          rw [show Multiplicative.toAdd (1 : Multiplicative K) = 0 from rfl, h1]; exact QuotientGroup.mk_one _
        map_mul' := fun x y => by
          rw [← QuotientGroup.mk_mul]; congr 1; apply Subtype.ext
          change (mkU (Multiplicative.toAdd (x * y))).1 = (mkU (Multiplicative.toAdd x)).1 * (mkU (Multiplicative.toAdd y)).1
          ext i j; rcases fin2_cases_nc i with rfl | rfl <;> rcases fin2_cases_nc j with rfl | rfl <;>
            simp [mkU, Matrix.mul_apply, Fin.sum_univ_two, add_comm] }
    have htoPSLM_inj : Function.Injective toPSLM := by
      rw [injective_iff_map_eq_one]; intro x hx
      change QuotientGroup.mk (mkU (Multiplicative.toAdd x)) = 1 at hx
      rw [QuotientGroup.eq_one_iff] at hx
      have hcomm := congr_arg Subtype.val ((Subgroup.mem_center_iff.mp hx) ⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩)
      change (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K) * (mkU (Multiplicative.toAdd x)).1 =
        (mkU (Multiplicative.toAdd x)).1 * !![1, 0; 1, 1] at hcomm
      have h00 := congr_fun (congr_fun hcomm 0) 0
      simp [mkU, Matrix.mul_apply, Fin.sum_univ_two] at h00
      exact Multiplicative.toAdd.injective (by simpa using h00)
    have hK_char2 : ∀ a : K, a + a = 0 := fun a => by
      have h2 : (2 : K) = 0 := by
        have := CharP.cast_eq_zero K 2; simpa using this
      calc a + a = (2 : K) * a := by ring
        _ = 0 := by rw [h2, zero_mul]
    let U0 : Subgroup (PSL(2, K)) := toPSLM.range
    have hU0_card : Nat.card U0 = 4 := by
      let eU0 := MulEquiv.ofBijective toPSLM.rangeRestrict ⟨fun a b h => htoPSLM_inj (congr_arg Subtype.val h), toPSLM.rangeRestrict_surjective⟩
      rw [Nat.card_congr eU0.symm.toEquiv, Nat.card_congr Multiplicative.toAdd, hK_card]
    have hU0_exp : ∀ u : U0, u ^ 2 = 1 := fun ⟨y, x, hx⟩ => by
      apply Subtype.ext; change y ^ 2 = 1; rw [← hx, ← map_pow]
      have hx2 : x ^ 2 = 1 := Multiplicative.toAdd.injective (by
        rw [toAdd_pow, toAdd_one, two_smul, hK_char2])
      rw [hx2, map_one]
    obtain ⟨ω, hω_ne1⟩ : ∃ ω : Kˣ, ω ≠ 1 := by
      have : Nontrivial Kˣ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      exact exists_ne 1
    have hω_cubed : ω ^ 3 = 1 := by rw [← hKu_card]; exact pow_card_eq_one
    have hω_sq_ne1 : ω ^ 2 ≠ 1 := fun h => hω_ne1 (by
      calc ω = ω ^ 3 * (ω ^ 2)⁻¹ := by group
        _ = 1 := by rw [hω_cubed, h]; group)
    let τSL : SL(2, K) := ⟨!![(ω : K), 0; 0, (ω⁻¹ : K)], by rw [Matrix.det_fin_two]; simp⟩
    let τ0 : PSL(2, K) := QuotientGroup.mk τSL
    have hτSL_inv : τSL⁻¹ = ⟨!![(ω⁻¹ : K), 0; 0, (ω : K)], by rw [Matrix.det_fin_two]; simp⟩ :=
      inv_eq_of_mul_eq_one_left (Subtype.ext (by
        change (!![(ω⁻¹ : K), 0; 0, (ω : K)]) * τSL.1 = 1
        ext i j; rcases fin2_cases_nc i with rfl | rfl <;> rcases fin2_cases_nc j with rfl | rfl <;>
          simp [τSL, Matrix.mul_apply, Fin.sum_univ_two]))
    have hτ0_conj : ∀ x : K, τ0 * toPSLM (Multiplicative.ofAdd x) * τ0⁻¹ =
        toPSLM (Multiplicative.ofAdd ((ω : K) ^ 2 * x)) := fun x => by
      change QuotientGroup.mk τSL * QuotientGroup.mk (mkU x) * (QuotientGroup.mk τSL)⁻¹ = QuotientGroup.mk (mkU ((ω : K) ^ 2 * x))
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hτSL_inv]
      congr 1; apply Subtype.ext
      change τSL.1 * (mkU x).1 * !![(ω⁻¹ : K), 0; 0, (ω : K)] = (mkU ((ω : K) ^ 2 * x)).1
      ext i j; rcases fin2_cases_nc i with rfl | rfl <;> rcases fin2_cases_nc j with rfl | rfl <;>
        simp [τSL, mkU, Matrix.mul_apply, Fin.sum_univ_two, sq] <;> ring
    have hτ0_ord : orderOf τ0 = 3 := by
      have hpow : τ0 ^ 3 = 1 := by
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        have h1 : τSL ^ 3 = 1 := Subtype.ext (by
          rw [show τSL ^ 3 = τSL * τSL * τSL by rw [pow_succ, pow_succ, pow_one]]
          change τSL.1 * τSL.1 * τSL.1 = 1
          have hω3 : (ω : K) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, hω_cubed, Units.val_one]
          have hωi3 : ((ω : K)⁻¹) ^ 3 = 1 := by rw [inv_pow, hω3, inv_one]
          ext i j; rcases fin2_cases_nc i with rfl | rfl <;> rcases fin2_cases_nc j with rfl | rfl <;>
            simp [τSL, Matrix.mul_apply, Fin.sum_univ_two]
          · simpa [pow_succ, mul_assoc] using hω3
          · simpa [pow_succ, mul_assoc] using hωi3)
        rw [h1]; exact Subgroup.one_mem _
      have hne1 : τ0 ≠ 1 := fun h => hω_sq_ne1 (by
        have hc := hτ0_conj 1
        rw [h, one_mul, inv_one, mul_one, mul_one] at hc
        have h1 := Multiplicative.ofAdd.injective (htoPSLM_inj hc.symm)
        exact Units.ext (by simpa using h1))
      exact orderOf_eq_prime hpow hne1
    let U : Subgroup (G ⧸ V) := U0.comap e.toMonoidHom
    have hU_card : Nat.card U = 4 := by
      let eU : U ≃ U0 :=
        { toFun := fun x => ⟨e x.1, x.2⟩, invFun := fun x => ⟨e.symm x.1, by simp [U, x.2]⟩,
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1),
          right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1) }
      rw [Nat.card_congr eU, hU0_card]
    have hU_exp : ∀ u : U, u ^ 2 = 1 := fun u => Subtype.ext (e.injective (by
      change e (u.1 ^ 2) = e 1
      rw [map_pow, map_one]; exact congr_arg Subtype.val (hU0_exp ⟨e u.1, u.2⟩)))
    let u1 : G ⧸ V := e.symm (toPSLM (Multiplicative.ofAdd 1))
    let τ : G ⧸ V := e.symm τ0
    have hu1_U : u1 ∈ U := by change e (e.symm _) ∈ U0; rw [e.apply_symm_apply]; exact ⟨Multiplicative.ofAdd 1, rfl⟩
    have hu1_ne : u1 ≠ 1 := fun h => one_ne_zero (α := K) (by
      have h1 := congr_arg e h; dsimp only [u1] at h1; rw [e.apply_symm_apply, map_one e] at h1
      have h2 : Multiplicative.ofAdd (1 : K) = 1 := htoPSLM_inj (h1.trans (map_one toPSLM).symm)
      exact Multiplicative.ofAdd.injective (h2.trans ofAdd_zero.symm))
    have hτ_ord : orderOf τ = 3 := by
      have : orderOf (e τ) = orderOf τ := orderOf_injective e.toMonoidHom e.injective τ
      rw [← this]; dsimp only [τ]; rw [e.apply_symm_apply]; exact hτ0_ord
    have hτ_norm : ∀ u ∈ U, τ * u * τ⁻¹ ∈ U := by
      rintro u ⟨x, hx⟩
      change toPSLM x = e u at hx
      change e (τ * u * τ⁻¹) ∈ U0
      rw [map_mul, map_mul, map_inv, show e τ = τ0 from e.apply_symm_apply τ0, ← hx]
      rw [show x = Multiplicative.ofAdd (Multiplicative.toAdd x) from rfl, hτ0_conj]
      exact ⟨_, rfl⟩
    have hτ_nfix : τ * u1 * τ⁻¹ ≠ u1 := fun h => hω_sq_ne1 (by
      have h1 := congr_arg e h
      rw [map_mul, map_mul, map_inv, e.apply_symm_apply, e.apply_symm_apply, hτ0_conj, mul_one] at h1
      exact Units.ext (by simpa using Multiplicative.ofAdd.injective (htoPSLM_inj h1)))
    exact subcase_A5_S5_abstract_false G hR V hVmin hVncent hVp hVab hVexp hFaith
      ⊤ (by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr e.toEquiv, hPSL_card])
      (Or.inl Subgroup.index_top) U (fun _ _ => Subgroup.mem_top _) hU_card hU_exp
      u1 hu1_U hu1_ne τ (Subgroup.mem_top _) hτ_ord hτ_norm hτ_nfix (fun h => by simp at h)
  · -- H ≃* Equiv.Perm (Fin 5): pull back A = alternatingGroup (Fin 5), U = {1, (0 1)(2 3), (0 2)(1 3), (0 3)(1 2)},
    -- τ = (0 1 2), σ = (0 1)!
    let A0 : Subgroup (Equiv.Perm (Fin 5)) := alternatingGroup (Fin 5)
    have hA0_card : Nat.card A0 = 60 := by
      have hsign_surj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ) := fun u => by
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, map_one _⟩
        · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
      have hq_card : Nat.card (Equiv.Perm (Fin 5) ⧸ A0) = 2 := by
        rw [show A0 = Equiv.Perm.sign.ker from rfl,
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective Equiv.Perm.sign hsign_surj).toEquiv,
          Nat.card_eq_fintype_card]; decide
      have hS5 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; norm_num
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup A0
      rw [hq_card, hS5] at h1; omega
    have hA0_idx : A0.index = 2 := by
      have hmul := Subgroup.card_mul_index A0
      have hS5 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; norm_num
      rw [hA0_card, hS5] at hmul; omega
    let p1 : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3
    let p2 : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) 2 * Equiv.swap 1 3
    let p3 : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) 3 * Equiv.swap 1 2
    let t0 : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2
    let s0 : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) 1
    let U0 : Subgroup (Equiv.Perm (Fin 5)) := Subgroup.closure ({p1, p2} : Set (Equiv.Perm (Fin 5)))
    have hp_mem : ∀ x : Equiv.Perm (Fin 5), x ∈ U0 ↔ x = 1 ∨ x = p1 ∨ x = p2 ∨ x = p3 := by
      let U0_sub : Subgroup (Equiv.Perm (Fin 5)) :=
        { carrier := {x | x = 1 ∨ x = p1 ∨ x = p2 ∨ x = p3}
          one_mem' := Or.inl rfl
          mul_mem' := by
            rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
              first | (left; decide) | (right; left; decide) | (right; right; left; decide) | (right; right; right; decide)
          inv_mem' := by
            rintro a (rfl | rfl | rfl | rfl) <;>
              first | (left; decide) | (right; left; decide) | (right; right; left; decide) | (right; right; right; decide) }
      have hU_sub : U0 ≤ U0_sub := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      intro x; constructor
      · exact fun hx => hU_sub hx
      · rintro (rfl | rfl | rfl | rfl)
        · exact U0.one_mem
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.subset_closure (by simp)
        · have hp12 : p1 * p2 = p3 := by decide
          rw [← hp12]; exact U0.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    have hU0_le : U0 ≤ A0 := by
      intro x hx; rw [hp_mem] at hx
      change Equiv.Perm.sign x = 1
      rcases hx with rfl | rfl | rfl | rfl <;> decide
    have hU0_card : Nat.card U0 = 4 := by
      rw [Nat.card_eq_fintype_card]
      have hS : (Finset.univ : Finset U0) = {1, ⟨p1, (hp_mem p1).mpr (Or.inr (Or.inl rfl))⟩,
          ⟨p2, (hp_mem p2).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩,
          ⟨p3, (hp_mem p3).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩} := by
        ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, true_iff]
        exact (hp_mem x).mp hx
      rw [← Finset.card_univ, hS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton, Subtype.ext_iff]; decide
      · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, not_or]; constructor <;> decide
      · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, not_or]; refine ⟨by decide, by decide, by decide⟩
    have hU0_exp : ∀ u : U0, u ^ 2 = 1 := fun ⟨x, hx⟩ => by
      apply Subtype.ext; change x ^ 2 = 1
      rcases (hp_mem x).mp hx with rfl | rfl | rfl | rfl <;> decide
    have ht0_A0 : t0 ∈ A0 := by change Equiv.Perm.sign t0 = 1; decide
    have ht0_ord : orderOf t0 = 3 := orderOf_eq_prime (by decide) (by decide)
    have ht0_norm : ∀ u ∈ U0, t0 * u * t0⁻¹ ∈ U0 := fun u hu => by
      rw [hp_mem] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl <;>
        first | (left; decide) | (right; left; decide) | (right; right; left; decide) | (right; right; right; decide)
    have ht0_nfix : t0 * p1 * t0⁻¹ ≠ p1 := by decide
    have hs0_notA : s0 ∉ A0 := by change Equiv.Perm.sign s0 ≠ 1; decide
    have hs0_sq : s0 ^ 2 ∈ U0 := (hp_mem _).mpr (Or.inl (by decide))
    have hs0_norm : ∀ u ∈ U0, s0 * u * s0⁻¹ ∈ U0 := fun u hu => by
      rw [hp_mem] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl <;>
        first | (left; decide) | (right; left; decide) | (right; right; left; decide) | (right; right; right; decide)
    have hs0_t0 : s0 * t0 * s0⁻¹ = t0⁻¹ := by decide
    -- Pull everything back along e : (G ⧸ V) ≃* Equiv.Perm (Fin 5)!
    let A : Subgroup (G ⧸ V) := A0.comap e.toMonoidHom
    haveI : A.Normal := Subgroup.Normal.comap (alternatingGroup.normal) e.toMonoidHom
    have hA_card : Nat.card A = 60 := by
      let eA : A ≃ A0 :=
        { toFun := fun x => ⟨e x.1, x.2⟩, invFun := fun x => ⟨e.symm x.1, by simp [A, x.2]⟩,
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1),
          right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1) }
      rw [Nat.card_congr eA, hA0_card]
    have hA_idx : A.index = 2 := by
      have hmul := Subgroup.card_mul_index A
      have hH_card : Nat.card (G ⧸ V) = 120 := by
        rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; norm_num
      rw [hA_card, hH_card] at hmul; omega
    let U : Subgroup (G ⧸ V) := U0.comap e.toMonoidHom
    have hU_le : U ≤ A := fun x hx => hU0_le hx
    have hU_card : Nat.card U = 4 := by
      let eU : U ≃ U0 :=
        { toFun := fun x => ⟨e x.1, x.2⟩, invFun := fun x => ⟨e.symm x.1, by simp [U, x.2]⟩,
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1),
          right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1) }
      rw [Nat.card_congr eU, hU0_card]
    have hU_exp : ∀ u : U, u ^ 2 = 1 := fun u => Subtype.ext (e.injective (by
      change e (u.1 ^ 2) = e 1
      rw [map_pow, map_one]; exact congr_arg Subtype.val (hU0_exp ⟨e u.1, u.2⟩)))
    exact subcase_A5_S5_abstract_false G hR V hVmin hVncent hVp hVab hVexp hFaith
      A hA_card (Or.inr hA_idx) U hU_le hU_card hU_exp
      (e.symm p1) (by change e (e.symm p1) ∈ U0; rw [e.apply_symm_apply]; exact (hp_mem p1).mpr (Or.inr (Or.inl rfl)))
      (fun h => (by decide : p1 ≠ 1) (by have := congr_arg e h; rwa [e.apply_symm_apply, map_one] at this))
      (e.symm t0) (by change e (e.symm t0) ∈ A0; rw [e.apply_symm_apply]; exact ht0_A0)
      (by rw [← orderOf_injective e.toMonoidHom e.injective, MulEquiv.coe_toMonoidHom, e.apply_symm_apply]; exact ht0_ord)
      (fun u hu => by
        change e (e.symm t0 * u * (e.symm t0)⁻¹) ∈ U0
        rw [map_mul, map_mul, map_inv, e.apply_symm_apply]; exact ht0_norm (e u) hu)
      (fun h => ht0_nfix (by have := congr_arg e h; simpa [map_mul, map_inv] using this))
      (fun _ => ⟨e.symm s0,
        fun h => hs0_notA (by change e (e.symm s0) ∈ A0 at h; rwa [e.apply_symm_apply] at h),
        by change e ((e.symm s0) ^ 2) ∈ U0; rw [map_pow, e.apply_symm_apply]; exact hs0_sq,
        fun u hu => by change e (e.symm s0 * u * (e.symm s0)⁻¹) ∈ U0; rw [map_mul, map_mul, map_inv, e.apply_symm_apply]; exact hs0_norm (e u) hu,
        e.injective (by simp [map_mul, map_inv, hs0_t0])⟩)

/-- **Closing `H ∈ {PSL_2(7), PGL_2(7)}` (Proposition 5.7 final paragraph)**:
uses `prop_5_6_split_exclusion_proved.1` (nonsplit), `hATLAS.2.2.2.2.2.1` (Dempwolff/Bell + KKK19
character `7_1`), `lem_2_4_inertia_proved.2`, and `burnside_solvable_of_cyclic_sylow2 hFT`. -/
private lemma subcase_PSL2_7_PGL2_7_false
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem)
    (hHer : HeringTransitiveTheorem) (hDick : DicksonPSL2Subgroups)
    (hBloom : BloomPSL3Maximal) (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) (hR : HasPropertyR G)
    (V : Subgroup G) [V.Normal]
    (hVmin : IsMinimalNormal V) (hVncent : ¬ V ≤ Subgroup.center G)
    (hVp : IsPGroup 2 V) (hVab : IsMulCommutative V) (hVexp : ∀ v : V, v ^ 2 = 1)
    (hH : Nonempty ((G ⧸ V) ≃* PSL(2, ZMod 7)) ∨ Nonempty ((G ⧸ V) ≃* PGL(2, ZMod 7))) :
    False := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hF : HasConditionF G := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
    (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hR) q hq hdvd))
  -- 1. V is nonsplit (else G ≃* F11SqSL2_5 of order 14520, but 7 ∣ |G| whereas 7 ∤ 14520)!
  have h7_dvd_H : 7 ∣ Nat.card (G ⧸ V) := by
    rcases hH with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · rw [Nat.card_congr e.toEquiv]
      have h1 := card_PSL2_field_nc (ZMod 7) 7
      rw [Nat.card_zmod] at h1; rw [h1]; norm_num
    · rw [Nat.card_congr e.toEquiv]
      have h1 := card_PGL2_field (ZMod 7)
      rw [Nat.card_zmod] at h1; rw [h1]; norm_num
  have h7_dvd_G : 7 ∣ Nat.card G := h7_dvd_H.trans (Subgroup.card_quotient_dvd_card V)
  have hnonsplit : ∀ K : Subgroup G, ¬ (V ⊓ K = ⊥ ∧ V ⊔ K = ⊤) := fun K ⟨hd, hs⟩ => by
    obtain ⟨eF11⟩ := (prop_5_6_split_exclusion_proved hFT hAsch hHer hDick hBloom hATLAS G hns hR).1
      ⟨2, Nat.prime_two, V, K, hVmin, hVp, hVab, hVexp, hd, hs⟩
    have hF11_card : Nat.card F11SqSL2_5 = 14520 := by
      haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
      let eP : F11SqSL2_5 ≃ (Fin 2 → ZMod 11) × SL2_5_in_SL2_11 :=
        { toFun := fun x => (Multiplicative.toAdd x.left, x.right), invFun := fun p => ⟨Multiplicative.ofAdd p.1, p.2⟩,
          left_inv := fun _ => SemidirectProduct.ext rfl rfl, right_inv := fun _ => Prod.ext rfl rfl }
      rw [Nat.card_congr eP, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, card_and_free_trans_SL2_5_in_SL2_11.1]; decide
    have hcard : Nat.card G = 14520 := by rw [Nat.card_congr eF11.toEquiv, hF11_card]
    rw [hcard] at h7_dvd_G; norm_num at h7_dvd_G
  -- 2. Apply Dempwolff/Bell + KKK19 character 7_1 from hATLAS!
  obtain ⟨hV_card8, χ, hχ_irr, hχ1, hχ_V⟩ :=
    hATLAS.2.2.2.2.2.1 G V hVmin hVncent hVp hVab hVexp hnonsplit hF hH
  -- 3. Equip Additive V with ZMod 2-vector space structure, get LinearChar V ≃ (Fin 3 → ZMod 2), and pick nontrivial θ!
  have hLC_equiv : Nonempty (LinearChar V ≃ (Fin 3 → ZMod 2)) := by
    letI : CommGroup V := { (inferInstance : Group V) with mul_comm := hVab.is_comm.comm }
    letI : AddCommGroup (Additive V) := inferInstance
    letI : Module (ZMod 2) (Additive V) :=
      { smul := fun c v => Additive.ofMul ((Additive.toMul v) ^ c.val)
        one_smul := fun v => by change Additive.ofMul ((Additive.toMul v) ^ (1 : ZMod 2).val) = v; rw [ZMod.val_one, pow_one, ofMul_toMul]
        mul_smul := fun a b v => by
          change Additive.ofMul ((Additive.toMul v) ^ (a * b).val) = Additive.ofMul (((Additive.toMul v) ^ b.val) ^ a.val)
          rw [← pow_mul, mul_comm b.val a.val, ZMod.val_mul]
          have hdiv := (Nat.div_add_mod (a.val * b.val) 2).symm
          conv_rhs => rw [hdiv, pow_add, pow_mul, hVexp, one_pow, one_mul]
        smul_zero := fun c => by change Additive.ofMul ((1 : V) ^ c.val) = Additive.ofMul 1; rw [one_pow]
        smul_add := fun c v w => by
          change Additive.ofMul ((Additive.toMul v * Additive.toMul w) ^ c.val) =
            Additive.ofMul ((Additive.toMul v) ^ c.val * (Additive.toMul w) ^ c.val)
          rw [mul_pow]
        add_smul := fun a b v => by
          change Additive.ofMul ((Additive.toMul v) ^ (a + b).val) =
            Additive.ofMul ((Additive.toMul v) ^ a.val * (Additive.toMul v) ^ b.val)
          rw [← pow_add, ZMod.val_add]
          have hdiv := (Nat.div_add_mod (a.val + b.val) 2).symm
          conv_rhs => rw [hdiv, pow_add, pow_mul, hVexp, one_pow, one_mul]
        zero_smul := fun v => by change Additive.ofMul ((Additive.toMul v) ^ (0 : ZMod 2).val) = Additive.ofMul 1; rw [ZMod.val_zero, pow_zero] }
    letI : Finite (Additive V) := Finite.of_equiv V Additive.ofMul
    letI : FiniteDimensional (ZMod 2) (Additive V) := Module.Finite.of_finite
    have hdimV : Module.finrank (ZMod 2) (Additive V) = 3 := by
      have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive V)
      rw [Nat.card_zmod, ← Nat.card_congr Additive.ofMul, hV_card8] at h1
      have : 2 ^ 3 = 2 ^ Module.finrank (ZMod 2) (Additive V) := h1
      exact (Nat.pow_right_injective (by decide : 2 ≤ 2) this).symm
    let bV := Module.finBasisOfFinrankEq (ZMod 2) (Additive V) hdimV
    have hm1_sq : (-1 : ℂˣ) ^ 2 = 1 := Units.ext (by norm_num)
    have hm1_ne1 : (-1 : ℂˣ) ≠ 1 := fun h => (by norm_num : (-1 : ℂ) ≠ 1) (congr_arg Units.val h)
    refine ⟨{
      toFun := fun μ i => if μ (Additive.toMul (bV i)) = 1 then 0 else 1
      invFun := fun f =>
        { toFun := fun v => (-1 : ℂˣ) ^ (∑ i : Fin 3, f i * bV.equivFun (Additive.ofMul v) i).val
          map_one' := by
            have : Additive.ofMul (1 : V) = 0 := rfl
            rw [this, map_zero]; simp
          map_mul' := fun a b => by
            have : Additive.ofMul (a * b) = Additive.ofMul a + Additive.ofMul b := rfl
            rw [this, map_add]
            have hsum : ∑ i : Fin 3, f i * (bV.equivFun (Additive.ofMul a) + bV.equivFun (Additive.ofMul b)) i =
                (∑ i : Fin 3, f i * bV.equivFun (Additive.ofMul a) i) + (∑ i : Fin 3, f i * bV.equivFun (Additive.ofMul b) i) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [mul_add]
            rw [hsum, ZMod.val_add, ← pow_add]
            have hdiv := (Nat.div_add_mod
              ((∑ i : Fin 3, f i * bV.equivFun (Additive.ofMul a) i).val +
                (∑ i : Fin 3, f i * bV.equivFun (Additive.ofMul b) i).val) 2).symm
            conv_rhs => rw [hdiv, pow_add, pow_mul, hm1_sq, one_pow, one_mul] }
      left_inv := fun μ => by
        apply MonoidHom.ext; intro v
        have hrepr := bV.sum_repr (Additive.ofMul v)
        have hμ_pm1 : ∀ w : V, μ w = 1 ∨ μ w = -1 := fun w => by
          have h2 : (μ w) ^ 2 = 1 := by rw [← map_pow, hVexp w, map_one]
          have h2' : ((μ w : ℂˣ) : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, h2, Units.val_one]
          rcases sq_eq_one_iff.mp h2' with h | h
          · exact Or.inl (Units.ext h)
          · exact Or.inr (Units.ext h)
        have hμ_basis : ∀ i : Fin 3, (-1 : ℂˣ) ^ (if μ (Additive.toMul (bV i)) = 1 then (0 : ZMod 2) else 1).val = μ (Additive.toMul (bV i)) := fun i => by
          rcases hμ_pm1 (Additive.toMul (bV i)) with h | h
          · simp [h]
          · simp [h, hm1_ne1, ZMod.val_one]
        have hv_prod : v = ∏ i : Fin 3, (Additive.toMul (bV i)) ^ (bV.equivFun (Additive.ofMul v) i).val := by
          apply Additive.ofMul.injective
          have h1 : Additive.ofMul (∏ i : Fin 3, (Additive.toMul (bV i)) ^ (bV.equivFun (Additive.ofMul v) i).val) =
              ∑ i : Fin 3, (bV.equivFun (Additive.ofMul v) i) • bV i := by
            rw [ofMul_prod]; refine Finset.sum_congr rfl fun i _ => rfl
          rw [h1]; exact hrepr.symm
        conv_rhs => rw [hv_prod, map_prod]
        have hprod : ∏ i : Fin 3, μ ((Additive.toMul (bV i)) ^ (bV.equivFun (Additive.ofMul v) i).val) =
            (-1 : ℂˣ) ^ (∑ i : Fin 3, (if μ (Additive.toMul (bV i)) = 1 then (0 : ZMod 2) else 1) * bV.equivFun (Additive.ofMul v) i).val := by
          have hred : ∀ n : ℕ, (-1 : ℂˣ) ^ (n % 2) = (-1 : ℂˣ) ^ n := fun n => by
            conv_rhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, hm1_sq, one_pow, one_mul]
          have hsum_val : ∀ (S : Finset (Fin 3)) (g : Fin 3 → ZMod 2),
              (-1 : ℂˣ) ^ (∑ i ∈ S, g i).val = ∏ i ∈ S, (-1 : ℂˣ) ^ (g i).val := fun S g => by
            induction S using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.prod_cons, ZMod.val_add, hred, pow_add, ih]
          rw [hsum_val]
          refine Finset.prod_congr rfl fun i _ => ?_
          conv_lhs => rw [map_pow, ← hμ_basis i, ← pow_mul]
          rw [ZMod.val_mul, hred]
        exact hprod.symm
      right_inv := fun f => by
        ext i; dsimp only
        simp only [MonoidHom.coe_mk, OneHom.coe_mk]
        have hsum : ∑ j : Fin 3, f j * bV.equivFun (Additive.ofMul (Additive.toMul (bV i))) j = f i := by
          rw [ofMul_toMul]; simp [bV.equivFun_self]
        simp only [hsum]
        rcases zmod2_cases_nc (f i) with h | h
        · simp [h]
        · simp [h, ZMod.val_one, hm1_ne1] }⟩
  obtain ⟨eLC⟩ := hLC_equiv
  haveI : Finite (LinearChar V) := Finite.of_equiv (Fin 3 → ZMod 2) eLC.symm
  have hLC_card : Nat.card (LinearChar V) = 8 := by
    rw [Nat.card_congr eLC, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; decide
  obtain ⟨θ, hθ_ne1⟩ : ∃ θ : LinearChar V, θ ≠ 1 := by
    have : Nontrivial (LinearChar V) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_ne 1
  have hθ_sum0 : letI : Fintype V := Fintype.ofFinite V; ∑ v : V, θ.toFunC v = 0 := by
    letI : Fintype V := Fintype.ofFinite V
    obtain ⟨v0, hv0⟩ : ∃ v0 : V, θ.toFunC v0 ≠ 1 := by
      by_contra hall; push Not at hall
      exact hθ_ne1 (MonoidHom.ext fun v => Units.ext (hall v))
    set S : ℂ := ∑ v : V, θ.toFunC v
    have hmul : θ.toFunC v0 * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      let e : V ≃ V := Equiv.mulLeft v0
      conv_rhs => rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun v _ => ?_
      change θ.toFunC v0 * θ.toFunC v = ((θ (v0 * v) : ℂˣ) : ℂ)
      rw [map_mul, Units.val_mul]; rfl
    exact (mul_eq_zero.mp (show (θ.toFunC v0 - 1) * S = 0 by linear_combination hmul)).resolve_left (sub_ne_zero.mpr hv0)
  have hinner1 : charInner (indChar V θ.toFunC) χ = 1 := by
    have hχ_in : χ ∈ charRing G := by rw [charRing_eq_closure_isIrredChar]; exact AddSubgroup.subset_closure hχ_irr
    rw [charInner_indChar_left V θ.toFunC (charRing_conj hχ_in)]
    letI : Fintype V := Fintype.ofFinite V
    unfold charInner resChar
    rw [hV_card8]
    have hsum : ∑ v : V, θ.toFunC v * χ (v⁻¹).1 = 8 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : V))]
      have h1 : θ.toFunC 1 * χ ((1 : V)⁻¹).1 = 7 := by
        rw [show θ.toFunC 1 = 1 from by change ((θ 1 : ℂˣ) : ℂ) = 1; rw [map_one, Units.val_one], one_mul, inv_one]
        exact hχ1
      have hrest : ∑ v ∈ Finset.univ.erase (1 : V), θ.toFunC v * χ (v⁻¹).1 = 1 := by
        have hterm : ∀ v ∈ Finset.univ.erase (1 : V), θ.toFunC v * χ (v⁻¹).1 = -θ.toFunC v := fun v hv => by
          have hvne : (v⁻¹).1 ≠ 1 := fun h => (Finset.ne_of_mem_erase hv) (inv_eq_one.mp (Subtype.ext h))
          rw [hχ_V (v⁻¹).1 (v⁻¹).2 hvne]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
        have hsum1 := Finset.add_sum_erase Finset.univ (fun v : V => θ.toFunC v) (Finset.mem_univ (1 : V))
        rw [hθ_sum0, show θ.toFunC 1 = 1 from by change ((θ 1 : ℂˣ) : ℂ) = 1; rw [map_one, Units.val_one]] at hsum1
        linear_combination -hsum1
      rw [h1, hrest]; norm_num
    rw [hsum]; norm_num
  -- 4. By lem_2_4_inertia_proved.2, every Sylow 2-subgroup of J / V is CYCLIC!
  have hloc2 : HasLocalPropertyR G 2 := (lem_2_1_basics_proved.2.2.mp hR) 2 Nat.prime_two
    (by have := Subgroup.card_subgroup_dvd_card V; rw [hV_card8] at this; exact dvd_trans (by norm_num) this)
  have hθ_irr : IsIrredChar V θ.toFunC := by
    let ρ : Representation ℂ V ℂ :=
      { toFun := fun v => (θ v : ℂ) • LinearMap.id
        map_one' := by ext; simp
        map_mul' := fun a b => by ext; simp [mul_comm] }
    have hρ_irr : Representation.IsIrreducible ρ :=
      { exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ ℂ) (congrArg Subrepresentation.toSubmodule h)⟩
        eq_bot_or_eq_top := fun W => (eq_bot_or_eq_top W.toSubmodule).imp
          (fun h => Subrepresentation.toSubmodule_injective (a₂ := ⊥) h)
          (fun h => Subrepresentation.toSubmodule_injective (a₂ := ⊤) h) }
    have hch : θ.toFunC = ρ.character := by ext v; simp [ρ, LinearChar.toFunC, Representation.character]
    rw [hch]; exact isIrredChar_of_rep ρ
  have hθ_ne_triv : θ.toFunC ≠ trivChar V := fun h => hθ_ne1 (MonoidHom.ext fun v => Units.ext (congr_fun h v))
  have hS_cyc_all := (lem_2_4_inertia_proved 2 Nat.prime_two hloc2 V hVmin.2.1 θ.toFunC hθ_irr hθ_ne_triv).2
    ⟨χ, hχ_irr, 1, by norm_num, by simpa using hinner1⟩
  -- 5. Show J / V contains a Sylow 2-subgroup of S_H ≅ PSL_2(7), which is NONCYCLIC by Burnside (hFT)!
  -- First, obtain S_H ≤ G ⧸ V with S_H ≃* PSL(2, ZMod 7)!
  have hex_SH : ∃ (S_H : Subgroup (G ⧸ V)), Nonempty (S_H ≃* PSL(2, ZMod 7)) := by
    rcases hH with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact ⟨⊤, ⟨Subgroup.topEquiv.trans e⟩⟩
    · let emb : PSL(2, ZMod 7) →* PGL(2, ZMod 7) := Matrix.ProjectiveSpecialLinearGroup.toPGL
      have hemb_inj : Function.Injective emb := by
        -- Kernel of toPGL is trivial!
        rw [injective_iff_map_eq_one]; intro x hx
        obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
        rw [QuotientGroup.eq_one_iff]
        have hA_Z : Matrix.SpecialLinearGroup.toGL A ∈ Subgroup.center (GL (Fin 2) (ZMod 7)) :=
          (QuotientGroup.eq_one_iff _).mp hx
        rw [Subgroup.mem_center_iff] at hA_Z ⊢
        intro B
        have h1 := congr_arg Units.val (hA_Z (Matrix.SpecialLinearGroup.toGL B))
        exact Subtype.ext h1
      let S_H : Subgroup (G ⧸ V) := emb.range.comap e.toMonoidHom
      let f : PSL(2, ZMod 7) →* S_H :=
        { toFun := fun x => ⟨e.symm (emb x), by change e (e.symm (emb x)) ∈ emb.range; rw [e.apply_symm_apply]; exact ⟨x, rfl⟩⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun a b => Subtype.ext (by simp) }
      have hf_bij : Function.Bijective f :=
        ⟨fun a b h => hemb_inj (e.symm.injective (congr_arg Subtype.val h)),
         fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext (e.injective (by simp [f, hx]))⟩⟩
      exact ⟨S_H, ⟨(MulEquiv.ofBijective f hf_bij).symm⟩⟩
  obtain ⟨S_H, ⟨eSH⟩⟩ := hex_SH
  have hSH_card : Nat.card S_H = 168 := by
    rw [Nat.card_congr eSH.toEquiv]
    have h1 := card_PSL2_field_nc (ZMod 7) 7; rw [Nat.card_zmod] at h1; rw [h1]; norm_num
  have hSH_simp : IsSimpleGroup S_H := by
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hpsl := (hATLAS.2.2.2.2.2.2 7 1 (by norm_num) (by norm_num)).1
    exact (eSH.trans (psl2ZModEquivGaloisField1 7)).symm.isSimpleGroup_iff.mp hpsl
  have hSH_ns : ¬ Group.IsSolvable S_H := by
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hpsl := (hATLAS.2.2.2.2.2.2 7 1 (by norm_num) (by norm_num)).2
    intro hsolv
    exact hpsl (Group.isSolvable_of_surjective (f := (eSH.trans (psl2ZModEquivGaloisField1 7)).toMonoidHom)
      (eSH.trans (psl2ZModEquivGaloisField1 7)).surjective)
  -- Action of S_H on LinearChar V (size 8, fixing 1): orbit of θ ≠ 1 has size ≤ 7!
  let J : Subgroup G :=
    { carrier := {g : G | ∀ x : V,
        θ.toFunC ⟨g⁻¹ * x.1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g⟩ = θ.toFunC x}
      one_mem' := fun x => by simp
      mul_mem' := fun {a b} ha hb x => by
        have h1 := ha x
        have h2 := hb ⟨a⁻¹ * x.1 * a, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 a⟩
        simpa [mul_assoc] using h2.trans h1
      inv_mem' := fun {a} ha x => by
        have h1 := ha ⟨a * x.1 * a⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 a⟩
        simpa [mul_assoc] using h1.symm }
  have hV_le_J : V ≤ J := fun v hv x => by
    congr 1; apply Subtype.ext
    have hc : v * x.1 = x.1 * v := by
      have := congr_arg Subtype.val ((IsMulCommutative.is_comm (M := V)).comm ⟨v, hv⟩ x)
      simpa [Subgroup.coe_mul] using this
    calc v⁻¹ * x.1 * v = v⁻¹ * (x.1 * v) := by group
      _ = v⁻¹ * (v * x.1) := by rw [← hc]
      _ = x.1 := by group
  -- Project J to J_H := J / V ≤ G / V, and intersect with S_H: K := J_H ∩ S_H ≤ S_H!
  let J_H : Subgroup (G ⧸ V) := J.map (QuotientGroup.mk' V)
  let K : Subgroup S_H := J_H.subgroupOf S_H
  have hK_idx_le7 : K.index ≤ 7 := by
    -- S_H acts on LinearChar V by conjugation (well-defined because V is abelian!), and K = stabilizer of θ!
    have hconj_wd : ∀ g₁ g₂ : G, QuotientGroup.mk (s := V) g₁ = QuotientGroup.mk g₂ →
        ∀ v : V, g₁⁻¹ * v.1 * g₁ = g₂⁻¹ * v.1 * g₂ := fun g₁ g₂ hq v => by
      have hq' : QuotientGroup.mk (s := V) g₁⁻¹ = QuotientGroup.mk g₂⁻¹ := by
        rw [QuotientGroup.mk_inv, QuotientGroup.mk_inv, hq]
      have hmem' : (g₁⁻¹)⁻¹ * g₂⁻¹ ∈ V := QuotientGroup.eq.mp hq'
      have hcomm' := congr_arg Subtype.val ((IsMulCommutative.is_comm (M := V)).comm ⟨(g₁⁻¹)⁻¹ * g₂⁻¹, hmem'⟩ v)
      change ((g₁⁻¹)⁻¹ * g₂⁻¹) * v.1 = v.1 * ((g₁⁻¹)⁻¹ * g₂⁻¹) at hcomm'
      calc g₁⁻¹ * v.1 * g₁ = g₂⁻¹ * (((g₁⁻¹)⁻¹ * g₂⁻¹)⁻¹ * (v.1 * ((g₁⁻¹)⁻¹ * g₂⁻¹))) * g₂ := by group
        _ = g₂⁻¹ * v.1 * g₂ := by rw [← hcomm']; group
    let actSH : MulAction S_H (LinearChar V) :=
      { smul := fun s μ =>
          let g := (QuotientGroup.mk_surjective s.1).choose
          { toFun := fun v => μ ⟨g⁻¹ * v.1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v.1 v.2 g⟩
            map_one' := by
              change μ ⟨g⁻¹ * 1 * g, _⟩ = 1
              rw [show (⟨g⁻¹ * 1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance (1 : V).1 (1 : V).2 g⟩ : V) = 1 from Subtype.ext (by simp), map_one]
            map_mul' := fun a b => by
              rw [← map_mul]; congr 1; apply Subtype.ext
              change g⁻¹ * (a.1 * b.1) * g = (g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g); group }
        one_smul := fun μ => MonoidHom.ext fun v => by
          change μ ⟨_, _⟩ = μ v
          congr 1; apply Subtype.ext
          set g := (QuotientGroup.mk_surjective (1 : G ⧸ V)).choose
          have hg : QuotientGroup.mk (s := V) g = QuotientGroup.mk 1 := (QuotientGroup.mk_surjective (1 : G ⧸ V)).choose_spec
          have h1 := hconj_wd g 1 hg v
          simpa using h1
        mul_smul := fun s₁ s₂ μ => MonoidHom.ext fun v => by
          change μ ⟨_, _⟩ = μ ⟨_, _⟩
          congr 1; apply Subtype.ext
          set g₁ := (QuotientGroup.mk_surjective s₁.1).choose
          set g₂ := (QuotientGroup.mk_surjective s₂.1).choose
          set g₁₂ := (QuotientGroup.mk_surjective (s₁.1 * s₂.1)).choose
          have hg : QuotientGroup.mk (s := V) g₁₂ = QuotientGroup.mk (g₁ * g₂) := by
            rw [(QuotientGroup.mk_surjective (s₁.1 * s₂.1)).choose_spec, QuotientGroup.mk_mul,
              (QuotientGroup.mk_surjective s₁.1).choose_spec, (QuotientGroup.mk_surjective s₂.1).choose_spec]
          have h1 := hconj_wd g₁₂ (g₁ * g₂) hg v
          simpa [mul_assoc] using h1 }
    -- Show stabilizer S_H θ ≤ K (actually = K, and its index = |orbit θ| ≤ 7 because 1 ∉ orbit θ)!
    have hstab_le_K : MulAction.stabilizer S_H θ ≤ K := by
      intro s hs
      set g := (QuotientGroup.mk_surjective s.1).choose
      have hg_mk : QuotientGroup.mk (s := V) g = s.1 := (QuotientGroup.mk_surjective s.1).choose_spec
      have hg_J : g ∈ J := by
        intro x
        have h1 := DFunLike.congr_fun hs x
        exact congr_arg Units.val h1
      exact ⟨g, hg_J, hg_mk⟩
    have hK_idx_le : K.index ≤ (MulAction.stabilizer S_H θ).index :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (Subgroup.index_dvd_of_le hstab_le_K)
    have horb_le7 : Nat.card (MulAction.orbit S_H θ) ≤ 7 := by
      letI : Fintype (LinearChar V) := Fintype.ofFinite _
      have h1_not : (1 : LinearChar V) ∉ MulAction.orbit S_H θ := by
        rintro ⟨s, hs⟩
        apply hθ_ne1; apply MonoidHom.ext; intro v
        set g := (QuotientGroup.mk_surjective s.1).choose
        have h1 := DFunLike.congr_fun hs ⟨g * v.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance v.1 v.2 g⟩
        have hsimp : (⟨g⁻¹ * (g * v.1 * g⁻¹) * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance _ _ g⟩ : V) = v :=
          Subtype.ext (by group)
        change θ _ = 1 at h1; rw [hsimp] at h1; exact h1
      have hsub : (MulAction.orbit S_H θ : Set (LinearChar V)) ⊆ {μ : LinearChar V | μ ≠ 1} := by
        intro μ hμ h1; rw [h1] at hμ; exact h1_not hμ
      have hcard_le : Nat.card (MulAction.orbit S_H θ) ≤ Nat.card {μ : LinearChar V // μ ≠ 1} :=
        Nat.card_le_card_of_injective (fun x : MulAction.orbit S_H θ => (⟨x.1, hsub x.2⟩ : {μ : LinearChar V // μ ≠ 1}))
          (fun a b h => Subtype.ext (by dsimp only at h; exact Subtype.mk.inj h))
      have hne1_card : Nat.card {μ : LinearChar V // μ ≠ 1} = 7 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hLC_card]
      omega
    rw [Subgroup.index_eq_card (MulAction.stabilizer S_H θ), ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer S_H θ)] at hK_idx_le
    omega
  -- Show K ≠ ⊤ (if K = ⊤, then 7 ∣ |S_H| gives an order-7 element stabilizing ker θ (order 4), hence centralizing ker θ ≅ C_2^2, violating hF)!
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have h7_dvd_SH : 7 ∣ Nat.card S_H := by rw [hSH_card]; norm_num
    obtain ⟨s7, hs7_ord⟩ := exists_prime_orderOf_dvd_natCard 7 h7_dvd_SH
    have hs7_ordH : orderOf s7.1 = 7 := by rw [Subgroup.orderOf_coe, hs7_ord]
    obtain ⟨y7, hy7_mk, hy7_ord⟩ := lift_odd_prime_across_2group V hVp 7 (by decide) (by decide) s7.1 hs7_ordH
    have hy7_J : y7 ∈ J := by
      have hs7_K : s7 ∈ K := by rw [htop]; trivial
      rcases hs7_K with ⟨g, hgJ, hgmk⟩
      have hgy : g⁻¹ * y7 ∈ V := QuotientGroup.eq.mp (hgmk.trans hy7_mk.symm)
      have heq : y7 = g * (g⁻¹ * y7) := by group
      rw [heq]; exact J.mul_mem hgJ (hV_le_J hgy)
    -- ker θ has order 4 (index 2 in V), and y7 stabilizes ker θ! Since 7 ∤ |Aut(ker θ)| = 6, y7 centralizes ker θ!
    have hker_card : Nat.card θ.ker = 4 := by
      have hmul := Subgroup.card_mul_index θ.ker
      haveI : Finite θ.range := Finite.of_surjective θ.rangeRestrict θ.rangeRestrict_surjective
      have him_card : Nat.card θ.range = 2 := by
        have hsub : ∀ z ∈ θ.range, z = 1 ∨ z = -1 := by
          rintro _ ⟨v, rfl⟩
          have h2 : (θ v) ^ 2 = 1 := by rw [← map_pow, hVexp v, map_one]
          have h2' : ((θ v : ℂˣ) : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, h2, Units.val_one]
          rcases sq_eq_one_iff.mp h2' with h1 | hm1
          · left; exact Units.ext h1
          · right; exact Units.ext hm1
        have hle2 : Nat.card θ.range ≤ 2 := by
          letI : Fintype θ.range := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card]
          have hsub' : (Finset.univ : Finset θ.range).image Subtype.val ⊆ {1, -1} := by
            intro z hz; rcases Finset.mem_image.mp hz with ⟨⟨w, hw⟩, _, rfl⟩
            rcases hsub w hw with rfl | rfl <;> simp
          have h1 := Finset.card_le_card hsub'
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ] at h1
          exact h1.trans Finset.card_le_two
        have hne1 : Nat.card θ.range ≠ 1 := fun h1 => hθ_ne1 (MonoidHom.ext fun v => by
          have : (⟨θ v, ⟨v, rfl⟩⟩ : θ.range) = 1 := (Nat.card_eq_one_iff_unique.mp h1).1.elim _ _
          exact congr_arg Subtype.val this)
        have hpos : 0 < Nat.card θ.range := Nat.card_pos
        omega
      rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange θ).toEquiv, him_card, hV_card8] at hmul
      omega
    -- y7 acts on ker θ (4 elements, fixing 1); orbits on ker θ \ {1} (size 3) have size dividing 7, hence size 1!
    have hfix_ker : ∀ v : V, v ∈ θ.ker → y7 * v.1 * y7⁻¹ = v.1 := by
      have hy7_ker : ∀ v : θ.ker, y7 * v.1.1 * y7⁻¹ ∈ V ∧ (⟨y7 * v.1.1 * y7⁻¹, Subgroup.Normal.conj_mem inferInstance v.1.1 v.1.2 y7⟩ : V) ∈ θ.ker := fun v => by
        refine ⟨Subgroup.Normal.conj_mem inferInstance v.1.1 v.1.2 y7, ?_⟩
        rw [MonoidHom.mem_ker]
        have hfix := hy7_J ⟨y7 * v.1.1 * y7⁻¹, Subgroup.Normal.conj_mem inferInstance v.1.1 v.1.2 y7⟩
        have hsimp : (⟨y7⁻¹ * (y7 * v.1.1 * y7⁻¹) * y7,
          by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance _ (Subgroup.Normal.conj_mem inferInstance v.1.1 v.1.2 y7) y7⟩ : V) = v.1 :=
          Subtype.ext (by group)
        rw [hsimp] at hfix
        exact Units.ext (hfix.symm.trans (congr_arg Units.val (MonoidHom.mem_ker.mp v.2)))
      let act7 : Subgroup.zpowers y7 →* MulAut θ.ker :=
        { toFun := fun g =>
            { toFun := fun v => ⟨⟨g.1 * v.1.1 * g.1⁻¹, Subgroup.Normal.conj_mem inferInstance v.1.1 v.1.2 g.1⟩, by
                rcases Subgroup.mem_zpowers_iff.mp g.2 with ⟨n, hn⟩
                rw [← hn]
                have hnat : ∀ k : ℕ, (⟨y7 ^ k * v.1.1 * (y7 ^ k)⁻¹, Subgroup.Normal.conj_mem inferInstance v.1.1 v.1.2 (y7 ^ k)⟩ : V) ∈ θ.ker := fun k => by
                  induction k with
                  | zero => simpa using v.2
                  | succ k ih =>
                    have hstep := (hy7_ker ⟨⟨y7 ^ k * v.1.1 * (y7 ^ k)⁻¹, _⟩, ih⟩).2
                    convert hstep using 1; apply Subtype.ext; rw [pow_succ']; group
                cases n with
                | ofNat k => exact (by simpa [zpow_natCast] using hnat k)
                | negSucc k =>
                  have heq : y7 ^ Int.negSucc k = y7 ^ (7 - ((k + 1) % 7)) := by
                    have h7 : y7 ^ 7 = 1 := by rw [← hy7_ord, pow_orderOf_eq_one]
                    have hmod : (k + 1) % 7 ≤ 7 := le_of_lt (Nat.mod_lt _ (by norm_num))
                    rw [zpow_negSucc]; apply inv_eq_of_mul_eq_one_left
                    calc y7 ^ (7 - (k + 1) % 7) * y7 ^ (k + 1)
                        = y7 ^ (7 - (k + 1) % 7 + (k + 1)) := (pow_add y7 _ _).symm
                      _ = y7 ^ (7 * (1 + (k + 1) / 7)) := by congr 1; have := Nat.div_add_mod (k + 1) 7; omega
                      _ = 1 := by rw [pow_mul, h7, one_pow]
                  simpa [heq] using hnat (7 - (k + 1) % 7)⟩
              invFun := fun v => ⟨⟨g.1⁻¹ * v.1.1 * g.1, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v.1.1 v.1.2 g.1⟩, by
                have hg_inv_z : g.1⁻¹ ∈ Subgroup.zpowers y7 := Subgroup.inv_mem _ g.2
                rcases Subgroup.mem_zpowers_iff.mp hg_inv_z with ⟨m, hm⟩
                have heq_m : y7 ^ m = y7 ^ (m % 7).toNat := by
                  have h7 : y7 ^ 7 = 1 := by rw [← hy7_ord, pow_orderOf_eq_one]
                  have hdiv : 7 * (m / 7) + m % 7 = m := Int.mul_ediv_add_emod m 7
                  have hnn : 0 ≤ m % 7 := Int.emod_nonneg m (by norm_num)
                  calc y7 ^ m = y7 ^ (7 * (m / 7) + m % 7) := by rw [hdiv]
                    _ = (y7 ^ (7 : ℤ)) ^ (m / 7) * y7 ^ (m % 7) := by rw [zpow_add, zpow_mul]
                    _ = y7 ^ (m % 7) := by rw [show (7 : ℤ) = (7 : ℕ) from rfl, zpow_natCast, h7, one_zpow, one_mul]
                    _ = y7 ^ (m % 7).toNat := by conv_lhs => rw [← Int.toNat_of_nonneg hnn]; rw [zpow_natCast]
                have hnat : ∀ k : ℕ, (⟨y7 ^ k * v.1.1 * (y7 ^ k)⁻¹, Subgroup.Normal.conj_mem inferInstance v.1.1 v.1.2 (y7 ^ k)⟩ : V) ∈ θ.ker := fun k => by
                  induction k with
                  | zero => simpa using v.2
                  | succ k ih =>
                    have hstep := (hy7_ker ⟨⟨y7 ^ k * v.1.1 * (y7 ^ k)⁻¹, _⟩, ih⟩).2
                    convert hstep using 1; apply Subtype.ext; rw [pow_succ']; group
                convert hnat (m % 7).toNat using 1; apply Subtype.ext; rw [← heq_m, hm]; group⟩
              left_inv := fun v => Subtype.ext (Subtype.ext (by change g.1⁻¹ * (g.1 * v.1.1 * g.1⁻¹) * g.1 = v.1.1; group))
              right_inv := fun v => Subtype.ext (Subtype.ext (by change g.1 * (g.1⁻¹ * v.1.1 * g.1) * g.1⁻¹ = v.1.1; group))
              map_mul' := fun a b => Subtype.ext (Subtype.ext (by
                change g.1 * (a.1.1 * b.1.1) * g.1⁻¹ = (g.1 * a.1.1 * g.1⁻¹) * (g.1 * b.1.1 * g.1⁻¹); group)) }
          map_one' := MulEquiv.ext fun v => Subtype.ext (Subtype.ext (by simp))
          map_mul' := fun a b => MulEquiv.ext fun v => Subtype.ext (Subtype.ext (by
            change (a.1 * b.1) * v.1.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * v.1.1 * b.1⁻¹) * a.1⁻¹; group)) }
      -- |MulAut θ.ker| ≤ 6, so 7 ∤ |MulAut θ.ker|, hence act7 ⟨y7, _⟩ = 1!
      have h7_ndvd_aut : ¬ 7 ∣ Nat.card (MulAut θ.ker) := by
        let emb : MulAut θ.ker → Equiv.Perm {x : θ.ker // x ≠ 1} := fun f =>
          { toFun := fun x => ⟨f x.1, fun h => x.2 (f.injective (h.trans (map_one f).symm))⟩
            invFun := fun x => ⟨f.symm x.1, fun h => x.2 (f.symm.injective (h.trans (map_one f.symm).symm))⟩
            left_inv := fun x => Subtype.ext (f.symm_apply_apply x.1)
            right_inv := fun x => Subtype.ext (f.apply_symm_apply x.1) }
        have hemb_inj : Function.Injective emb := fun a b h => MulEquiv.ext fun x => by
          by_cases hx : x = 1
          · rw [hx, map_one, map_one]
          · exact congr_arg Subtype.val (Equiv.congr_fun h ⟨x, hx⟩)
        have hle6 : Nat.card (MulAut θ.ker) ≤ 6 := by
          have h1 := Nat.card_le_card_of_injective emb hemb_inj
          letI : Fintype θ.ker := Fintype.ofFinite _
          have h2 : Nat.card (Equiv.Perm {x : θ.ker // x ≠ 1}) = 6 := by
            rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
              ← Nat.card_eq_fintype_card, hker_card]; norm_num
          omega
        intro hd; have := Nat.le_of_dvd Nat.card_pos hd; omega
      have hact7_1 : act7 ⟨y7, Subgroup.mem_zpowers y7⟩ = 1 := by
        have hd1 : orderOf (act7 ⟨y7, Subgroup.mem_zpowers y7⟩) ∣ 7 := by
          have h1 := orderOf_map_dvd act7 ⟨y7, Subgroup.mem_zpowers y7⟩
          rwa [← Subgroup.orderOf_coe, hy7_ord] at h1
        have hd2 : orderOf (act7 ⟨y7, Subgroup.mem_zpowers y7⟩) ∣ Nat.card (MulAut θ.ker) := orderOf_dvd_natCard _
        rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd1 with h1 | h7
        · exact orderOf_eq_one_iff.mp h1
        · exact absurd (h7 ▸ hd2) h7_ndvd_aut
      intro v hv
      have h1 := MulEquiv.congr_fun hact7_1 ⟨v, hv⟩
      exact congr_arg (fun z : θ.ker => z.1.1) h1
    have hfix_ge4 : 4 ≤ Nat.card {v : V // y7 * v.1 * y7⁻¹ = v.1} := by
      rw [← hker_card]
      exact Nat.card_le_card_of_injective (fun v : θ.ker => ⟨v.1, hfix_ker v.1 v.2⟩)
        (fun a b h => Subtype.ext (congr_arg (fun z : {v : V // y7 * v.1 * y7⁻¹ = v.1} => z.1) h))
    have hfix_le2 := odd_prime_fixes_le_one_dim hF V hVp hVab hVexp 7 (by decide) (by decide) y7 hy7_ord
    omega
  -- Now K < S_H is a proper subgroup of simple S_H (order 168) of index ≤ 7, so K.index = 7 and |K| = 24!
  have hK_idx_eq7 : K.index = 7 := by
    -- Simple group S_H acts faithfully on S_H ⧸ K (size K.index ≤ 7), so 168 = |S_H| ∣ (K.index)!
    let permHom : S_H →* Equiv.Perm (S_H ⧸ K) := MulAction.toPermHom S_H (S_H ⧸ K)
    have hker_ne_top : permHom.ker ≠ ⊤ := by
      intro htop
      apply hK_ne_top; rw [eq_top_iff]; intro s _
      have hs1 : permHom s = 1 := by rw [← MonoidHom.mem_ker, htop]; trivial
      have hfix := Equiv.congr_fun hs1 (QuotientGroup.mk (s := K) (1 : S_H))
      change QuotientGroup.mk (s := K) (s * 1) = QuotientGroup.mk (s := K) (1 : S_H) at hfix
      rw [mul_one] at hfix
      have hmem : s⁻¹ * 1 ∈ K := QuotientGroup.eq.mp hfix
      rw [mul_one] at hmem; exact K.inv_mem_iff.mp hmem
    have hker_bot : permHom.ker = ⊥ := by
      haveI := permHom.normal_ker
      exact (hSH_simp.eq_bot_or_eq_top_of_normal permHom.ker).resolve_right hker_ne_top
    have hinj : Function.Injective permHom := (MonoidHom.ker_eq_bot_iff permHom).mp hker_bot
    have hdvd : 168 ∣ (K.index).factorial := by
      rw [← hSH_card]
      have h1 : Nat.card S_H ∣ Nat.card (Equiv.Perm (S_H ⧸ K)) := by
        let eImg := MulEquiv.ofBijective permHom.rangeRestrict ⟨fun a b h => hinj (congr_arg Subtype.val h), permHom.rangeRestrict_surjective⟩
        rw [Nat.card_congr eImg.toEquiv]; exact Subgroup.card_subgroup_dvd_card permHom.range
      have h2 : Nat.card (Equiv.Perm (S_H ⧸ K)) = (K.index).factorial := by
        letI : Fintype (S_H ⧸ K) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
      rwa [h2] at h1
    set m := K.index
    interval_cases m <;> norm_num at hdvd <;> rfl
  have hK_card : Nat.card K = 24 := by
    have hmul := Subgroup.card_mul_index K
    rw [hK_idx_eq7, hSH_card] at hmul; omega
  -- Pick a Sylow 2-subgroup SK of K (order 8 = 2-part of |S_H| = 168), which is ALSO a Sylow 2-subgroup of S_H,
  -- hence NONCYCLIC (by Burnside hFT since S_H is nonsolvable)!
  obtain ⟨SK⟩ := (inferInstance : Nonempty (Sylow 2 K))
  have hSK_card : Nat.card SK = 8 := by
    rw [SK.card_eq_multiplicity, hK_card]
    rw [show (24 : ℕ) = 2 ^ 3 * 3 by decide, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero]; decide
  have hSK_nc : ¬ IsCyclic SK := by
    intro hSK_cyc
    let SK_SH : Subgroup S_H := (SK : Subgroup K).map K.subtype
    have hSK_SH_p : IsPGroup 2 SK_SH := SK.isPGroup'.map K.subtype
    have hSK_SH_card : Nat.card SK_SH = 8 := by
      have hcard_eq : Nat.card SK_SH = Nat.card SK := by
        refine Nat.card_congr
          { toFun := fun x => ⟨⟨x.1, (by rcases x.2 with ⟨k, hk, hkx⟩; rw [← hkx]; exact k.2)⟩, by
              rcases x.2 with ⟨k, hk, hkx⟩
              have hk' : k = ⟨x.1, by rw [← hkx]; exact k.2⟩ := Subtype.ext hkx
              rw [← hk']; exact hk⟩
            invFun := fun y => ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hcard_eq, hSK_card]
    have hSK_SH_ppart : Nat.card SK_SH = pPart 2 (Nat.card S_H) := by
      rw [hSK_SH_card, hSH_card]; unfold pPart
      rw [show (168 : ℕ) = 2 ^ 3 * 21 by decide, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 21), add_zero]; decide
    let P_SH : Sylow 2 S_H := sylowOfCardEqPPart SK_SH hSK_SH_p hSK_SH_ppart
    have hP_SH_cyc : IsCyclic P_SH := by
      let eSK : SK ≃* P_SH :=
        { toFun := fun y => ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
          invFun := fun x => ⟨⟨x.1, by rcases x.2 with ⟨k, _, hkx⟩; rw [← hkx]; exact k.2⟩, by
            rcases x.2 with ⟨k, hk, hkx⟩
            have hk' : k = ⟨x.1, by rw [← hkx]; exact k.2⟩ := Subtype.ext hkx
            rw [← hk']; exact hk⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      exact isCyclic_of_surjective eSK.toMonoidHom eSK.surjective
    exact hSH_ns (burnside_solvable_of_cyclic_sylow2 hFT (Nat.card S_H) S_H rfl fun P_SH' => by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq S_H P_SH P_SH'
      let eC : P_SH ≃* (g • P_SH : Sylow 2 S_H) :=
        { toFun := fun y => ⟨g * y.1 * g⁻¹, by rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨y.1, y.2, rfl⟩⟩
          invFun := fun y => ⟨g⁻¹ * y.1 * g, by
            have hmem : ∀ w : S_H, w ∈ ((g • P_SH : Sylow 2 S_H) : Subgroup S_H) → g⁻¹ * w * g ∈ (P_SH : Subgroup S_H) := fun w hw => by
              rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hw
              rcases hw with ⟨a, ha, hwa⟩
              have heq : g⁻¹ * w * g = a := by rw [← hwa]; simp [MulAut.conj_apply, mul_assoc]
              rw [heq]; exact ha
            exact hmem y.1 y.2⟩
          left_inv := fun _ => Subtype.ext (by group)
          right_inv := fun _ => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
      exact isCyclic_of_surjective eC.toMonoidHom eC.surjective)
  -- Embed SK into J ⧸ V.subgroupOf J (since K ≤ J_H ≅ J ⧸ V.subgroupOf J), contradicting hS_cyc_all!
  let V_in_J : Subgroup J := V.subgroupOf J
  haveI : V_in_J.Normal := Subgroup.normal_subgroupOf
  let fKJ : SK →* J ⧸ V_in_J :=
    { toFun := fun x =>
        let g := (x.1.2 : x.1.1.1 ∈ J_H).choose
        have hgJ : g ∈ J := (x.1.2 : x.1.1.1 ∈ J_H).choose_spec.1
        QuotientGroup.mk (s := V_in_J) ⟨g, hgJ⟩
      map_one' := by
        rw [QuotientGroup.eq_one_iff]
        change ((1 : SK).1.2 : (1 : G ⧸ V) ∈ J_H).choose ∈ V
        rw [← QuotientGroup.eq_one_iff]
        exact ((1 : SK).1.2 : (1 : G ⧸ V) ∈ J_H).choose_spec.2
      map_mul' := fun a b => by
        rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
        change (((a * b).1.2).choose)⁻¹ * ((a.1.2).choose * (b.1.2).choose) ∈ V
        have hab_mk : QuotientGroup.mk (s := V) ((a * b).1.2).choose = (a * b).1.1.1 := (a * b).1.2.choose_spec.2
        have ha_mk : QuotientGroup.mk (s := V) (a.1.2).choose = a.1.1.1 := a.1.2.choose_spec.2
        have hb_mk : QuotientGroup.mk (s := V) (b.1.2).choose = b.1.1.1 := b.1.2.choose_spec.2
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul,
          hab_mk, ha_mk, hb_mk]
        change (a.1.1.1 * b.1.1.1)⁻¹ * (a.1.1.1 * b.1.1.1) = 1; group }
  have hfKJ_inj : Function.Injective fKJ := by
    rw [injective_iff_map_eq_one]; intro x hx
    change QuotientGroup.mk (s := V_in_J) _ = 1 at hx
    rw [QuotientGroup.eq_one_iff] at hx
    have h1 : QuotientGroup.mk (s := V) (x.1.2).choose = 1 := (QuotientGroup.eq_one_iff _).mpr hx
    have hx_mk : QuotientGroup.mk (s := V) (x.1.2).choose = x.1.1.1 := (x.1.2).choose_spec.2
    rw [hx_mk] at h1
    exact Subtype.ext (Subtype.ext (Subtype.ext h1))
  have hImg_p : IsPGroup 2 fKJ.range := SK.isPGroup'.of_surjective fKJ.rangeRestrict fKJ.rangeRestrict_surjective
  obtain ⟨S, hS⟩ := hImg_p.exists_le_sylow
  have hS_cyc : IsCyclic S := hS_cyc_all S
  let emb : SK →* S := (Subgroup.inclusion hS).comp fKJ.rangeRestrict
  have hemb_inj : Function.Injective emb :=
    (Subgroup.inclusion_injective hS).comp (fun a b h => hfKJ_inj (congr_arg Subtype.val h))
  let eSK := MulEquiv.ofBijective emb.rangeRestrict ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
  exact hSK_nc (isCyclic_of_surjective eSK.symm.toMonoidHom eSK.symm.surjective)

end Section5NoncentralHelpers

/-! ## Proposition 5.7 (`prop_5_7_noncentral_elem_proved`) -/

set_option maxHeartbeats 1600000 in
/-- **Proposition 5.7** (Noncentral minimal normal elementary radical over almost-simple `H`;
exact signature of `Rukolaine.Paper.prop_5_7_noncentral_elem`). -/
theorem prop_5_7_noncentral_elem_proved
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem)
    (hHer : HeringTransitiveTheorem) (hDick : DicksonPSL2Subgroups)
    (hBloom : BloomPSL3Maximal) (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) (hR : HasPropertyR G)
    (r : ℕ) (hr : r.Prime) (V : Subgroup G) [V.Normal]
    (hVmin : IsMinimalNormal V) (hVncent : ¬ V ≤ Subgroup.center G)
    (hVp : IsPGroup r V) (hVab : IsMulCommutative V) (hVexp : ∀ v : V, v ^ r = 1)
    (hAS : IsAlmostSimple (G ⧸ V)) :
    False := by
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H := G ⧸ V
  have hRH : HasPropertyR H := lem_2_1_basics_proved.1 V hR
  have hF : HasConditionF G := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
    (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hR) q hq hdvd))
  have hFH : HasConditionF H := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
    (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hRH) q hq hdvd))
  obtain ⟨S, hAS_S⟩ := hAS
  have hS_norm : S.Normal := hAS_S.1
  have hS_simp : IsSimpleGroup S := hAS_S.2.1
  have hS_ns : ¬ Group.IsSolvable S := hAS_S.2.2.1
  have hS_cent : Subgroup.centralizer (S : Set H) = ⊥ := hAS_S.2.2.2
  have hH_ns : ¬ Group.IsSolvable H := fun _ => hS_ns inferInstance
  -- Step 1: C_G(V) = V (since H is almost simple so Sol(H) = ⊥, and if C_G(V) > V then S ≤ C_G(V)/V)!
  -- Actually: C_G(V) / V ◁ H! If C_G(V) ≠ V, then S ≤ C_G(V)/V;
  -- Wait: if S ≤ C_G(V)/V, then C_G(V) is a normal subgroup of G containing V centrally, and
  -- C_G(V) ◁ G, with [C_G(V), V] = 1, wait: C_G(V) / V ≥ S, so if V is noncentral, then C_G(V) < G!
  -- Could S ≤ C_G(V)/V < H (when H > S)? Wait: [C_G(V), V] = 1 and C_G(V) ◁ G, so G/C_G(V) is a quotient of H/S!
  -- Every almost-simple Rukolaine group H has SOLVABLE H/S (by prop_4_3 + almostSimple_psl2)!
  -- Even simpler: C_G(V) ◁ G is NONSOLVABLE (since S ≤ C_G(V)/V), and V ≤ center (C_G(V))!
  -- By Condition (F) on C_G(V), since V is a nontrivial central r-subgroup of nonsolvable C_G(V):
  -- - If r is odd: C_G(V) has a noncyclic Sylow 2-subgroup (by hFT), giving C_r × C_2^2 or C_r × Q_8! Contradiction!
  -- - If r = 2: C_G(V) has an odd prime element y (by hFT), and if |V| ≥ 4 then C_q × C_2^2! And if |V| = 2, V is central in G (contradicting hVncent)!
  -- WHOA!! THAT PROVES C_G(V) = V IN 15 LINES WITHOUT EVEN NEEDING LEMMA 5.1(3)!!
  have hV_nc : ¬ IsCyclic V := by
    intro hcyc
    have hV_r : Nat.card V = r := by
      obtain ⟨g, hg⟩ := hcyc.exists_generator
      have hd := orderOf_dvd_of_pow_eq_one (hVexp g)
      rw [orderOf_eq_card_of_forall_mem_zpowers hg] at hd
      rcases (Nat.dvd_prime hr).mp hd with h1 | hr_eq
      · exact absurd (Subgroup.card_eq_one.mp h1) hVmin.2.1
      · exact hr_eq
    by_cases hr2 : r = 2
    · subst hr2
      apply hVncent; intro v hv; rw [Subgroup.mem_center_iff]; intro g
      by_cases hv1 : v = 1
      · subst hv1; simp
      · have hconj_v : g * v * g⁻¹ ∈ V := Subgroup.Normal.conj_mem inferInstance v hv g
        have hne1 : g * v * g⁻¹ ≠ 1 := fun h => hv1 (by calc v = g⁻¹ * (g * v * g⁻¹) * g := by group
          _ = 1 := by rw [h]; group)
        have heq : (⟨g * v * g⁻¹, hconj_v⟩ : V) = ⟨v, hv⟩ := by
          letI : Fintype V := Fintype.ofFinite V
          have hfc : Fintype.card V = 2 := by rwa [← Nat.card_eq_fintype_card]
          by_contra hne
          have hne_val : g * v * g⁻¹ ≠ v := fun h => hne (Subtype.ext h)
          have h3 : ({(1 : V), ⟨v, hv⟩, ⟨g * v * g⁻¹, hconj_v⟩} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [Subtype.ext_iff, hv1, hne_val.symm]
            · simp [Subtype.ext_iff, hv1, hne1, Ne.symm hv1, Ne.symm hne1]
          have hle := Finset.card_le_univ ({(1 : V), ⟨v, hv⟩, ⟨g * v * g⁻¹, hconj_v⟩} : Finset V)
          omega
        have h3 : g * v * g⁻¹ = v := congr_arg Subtype.val heq
        calc g * v = (g * v * g⁻¹) * g := by group
          _ = v * g := by rw [h3]
    · exact (lem_5_1_rad_basics_12_proved hFT G hns hR).1 V inferInstance r hr hr2 hV_r
  have hFaith : Subgroup.centralizer (V : Set G) = V := by
    let C := Subgroup.centralizer (V : Set G)
    have hV_le_C : V ≤ C := fun v hv => Subgroup.mem_centralizer_iff.mpr fun w hw =>
      (congr_arg Subtype.val ((IsMulCommutative.is_comm (M := V)).comm ⟨w, hw⟩ ⟨v, hv⟩))
    have hC_norm : C.Normal := ⟨fun c hc g => Subgroup.mem_centralizer_iff.mpr fun v hv => by
      have hv' : g⁻¹ * v * g ∈ V := by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v hv g
      have hcomm := (Subgroup.mem_centralizer_iff.mp hc) (g⁻¹ * v * g) hv'
      calc v * (g * c * g⁻¹) = g * ((g⁻¹ * v * g) * c) * g⁻¹ := by group
        _ = g * (c * (g⁻¹ * v * g)) * g⁻¹ := by rw [hcomm]
        _ = (g * c * g⁻¹) * v := by group⟩
    let CH : Subgroup H := C.map (QuotientGroup.mk' V)
    have hCH_norm : CH.Normal := ⟨fun y hy g => by
      rcases hy with ⟨x, hx, rfl⟩
      obtain ⟨g0, rfl⟩ := QuotientGroup.mk'_surjective V g
      exact ⟨g0 * x * g0⁻¹, hC_norm.conj_mem x hx g0, by rw [map_mul, map_mul, map_inv]⟩⟩
    by_contra hne
    have hCH_ne_bot : CH ≠ ⊥ := by
      intro hbot
      apply hne; apply le_antisymm _ hV_le_C
      intro g hg
      have hmk : QuotientGroup.mk (s := V) g ∈ CH := ⟨g, hg, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmk
      exact (QuotientGroup.eq_one_iff g).mp hmk
    -- Since H is almost simple with socle S, every nontrivial normal subgroup CH of H contains S!
    have hS_le_CH : S ≤ CH := by
      have hinf_norm : ((CH ⊓ S).subgroupOf S).Normal := Subgroup.normal_subgroupOf
      rcases (by haveI := hinf_norm; exact hS_simp.eq_bot_or_eq_top_of_normal ((CH ⊓ S).subgroupOf S)) with hbot | htop
      · exfalso
        -- CH ⊓ S = ⊥ ⇒ CH commutes with S ⇒ CH ≤ centralizer S = ⊥!
        have hdisj : CH ⊓ S = ⊥ := by
          rw [eq_bot_iff]; intro x ⟨hxC, hxS⟩
          have : (⟨x, hxS⟩ : S) ∈ (CH ⊓ S).subgroupOf S := ⟨hxC, hxS⟩
          rw [hbot, Subgroup.mem_bot] at this
          exact congr_arg Subtype.val this
        have hle_cent : CH ≤ Subgroup.centralizer (S : Set H) := fun c hc => Subgroup.mem_centralizer_iff.mpr fun s hs => by
          have hcomm : s * c * s⁻¹ * c⁻¹ ∈ CH ⊓ S :=
            ⟨CH.mul_mem (hCH_norm.conj_mem c hc s) (CH.inv_mem hc),
             by simpa [mul_assoc] using S.mul_mem hs (hS_norm.conj_mem s⁻¹ (S.inv_mem hs) c)⟩
          rw [hdisj, Subgroup.mem_bot] at hcomm
          calc s * c = (s * c * s⁻¹ * c⁻¹) * (c * s) := by group
            _ = c * s := by rw [hcomm, one_mul]
        rw [hS_cent] at hle_cent
        exact hCH_ne_bot (le_bot_iff.mp hle_cent)
      · intro s hs
        have : (⟨s, hs⟩ : S) ∈ (CH ⊓ S).subgroupOf S := by rw [htop]; trivial
        exact this.1
    -- Therefore C is NONSOLVABLE (maps onto CH ≥ S)!
    have hC_ns : ¬ Group.IsSolvable C := fun hsolv => by
      have hCH_solv : Group.IsSolvable CH := by
        let πC : C →* CH :=
          { toFun := fun c => ⟨QuotientGroup.mk c.1, ⟨c.1, c.2, rfl⟩⟩
            map_one' := Subtype.ext (QuotientGroup.mk_one _)
            map_mul' := fun a b => Subtype.ext (by
              change QuotientGroup.mk (s := V) (a.1 * b.1) = QuotientGroup.mk a.1 * QuotientGroup.mk b.1
              rw [QuotientGroup.mk_mul]) }
        exact Group.isSolvable_of_surjective (f := πC) (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
      have hS_solv : Group.IsSolvable S := by
        let f : S →* CH := Subgroup.inclusion hS_le_CH
        let e1 := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => Subgroup.inclusion_injective hS_le_CH (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
        exact Group.isSolvable_of_surjective (f := e1.symm.toMonoidHom) e1.symm.surjective
      exact hS_ns hS_solv
    -- V is noncyclic elementary abelian r-group in center C, and C is nonsolvable with HasConditionF C!
    have hFC : HasConditionF C := hasConditionF_of_subgroup hF C
    obtain ⟨hC_nc2, q, y, hq, hq2, hy_ord⟩ := nonsolvable_has_noncyclic_sylow2_and_odd_prime hFT C hC_ns
    by_cases hr2 : r = 2
    · subst hr2
      -- y ∈ C has odd prime order q and centralizes V (order ≥ 4), violating odd_prime_fixes_le_one_dim!
      have hy_ordG : orderOf y.1 = q := (Subgroup.orderOf_coe y).trans hy_ord
      have hfix_all : Nat.card {v : V // y.1 * v.1 * y.1⁻¹ = v.1} = Nat.card V := by
        refine Nat.card_congr
          { toFun := fun v => v.1
            invFun := fun v => ⟨v, by
              have hc := (Subgroup.mem_centralizer_iff.mp y.2) v.1 v.2
              calc y.1 * v.1 * y.1⁻¹ = (v.1 * y.1) * y.1⁻¹ := by rw [hc]
                _ = v.1 := by group⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hle2 := odd_prime_fixes_le_one_dim hF V hVp hVab hVexp q hq hq2 y.1 hy_ordG
      rw [hfix_all] at hle2
      obtain ⟨k, hk⟩ := hVp.exists_card_eq
      rw [hk] at hle2
      have hk1 : k ≤ 1 := by
        by_contra hgt; push Not at hgt
        have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hgt
        omega
      interval_cases k
      · simp at hk; exact hVmin.2.1 hk
      · simp at hk; exact hV_nc (isCyclic_of_prime_card hk)
    · -- r is odd! Pick v0 ∈ V of order r (central in C) and noncyclic Sylow 2-subgroup P2 of C:
      -- violates HasLocalConditionF C 2 directly since C_C(v0) = ⊤!
      obtain ⟨v0, hv0_ne1⟩ : ∃ v0 : V, v0 ≠ 1 := by
        have : Nontrivial V := V.nontrivial_iff_ne_bot.mpr hVmin.2.1; exact exists_ne 1
      let v0C : C := ⟨v0.1, hV_le_C v0.2⟩
      have hv0C_ne1 : v0C ≠ 1 := fun h => hv0_ne1 (Subtype.ext (congr_arg (fun c : C => c.1) h))
      have hv0_ord : orderOf v0C = r := by
        rw [← Subgroup.orderOf_coe v0C, show (v0C : G) = (v0 : G) from rfl, Subgroup.orderOf_coe v0]
        exact orderOf_eq_prime (hVexp v0) hv0_ne1
      obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 C))
      have hP2_nc : ¬ IsCyclic P2 := hC_nc2 P2
      have h2_dvd_C : 2 ∣ Nat.card C := by
        have hgt1 : 1 < Nat.card P2 := Finite.one_lt_card_iff_nontrivial.mpr (by
          by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub; exact hP2_nc inferInstance)
        obtain ⟨k, hk⟩ := P2.isPGroup'.exists_card_eq
        have hk1 : 1 ≤ k := by
          by_contra h0; push Not at h0; have : k = 0 := by omega
          rw [this, pow_zero] at hk; omega
        exact (dvd_pow_self 2 (by omega)).trans (hk ▸ Subgroup.card_subgroup_dvd_card (P2 : Subgroup C))
      have hloc2C : HasLocalConditionF C 2 := (hasConditionF_tfae_proved.1.mp hFC) 2 Nat.prime_two h2_dvd_C
      have hcent_top : Subgroup.centralizer ({v0C} : Set C) = ⊤ := by
        rw [eq_top_iff]; intro c _
        rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
        exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp c.2) v0.1 v0.2)
      let P2_cent : Sylow 2 (Subgroup.centralizer ({v0C} : Set C)) := P2.subtype (by rw [hcent_top]; exact le_top)
      have hP2_cent_cyc : IsCyclic P2_cent :=
        hloc2C v0C hv0C_ne1 (by rw [hv0_ord]; exact (Nat.coprime_primes hr Nat.prime_two).mpr hr2) P2_cent
      let eP2 : P2 ≃* P2_cent :=
        { toFun := fun x => ⟨⟨x.1, by rw [hcent_top]; trivial⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
      exact hP2_nc (isCyclic_of_surjective eP2.symm.toMonoidHom eP2.symm.surjective)
  -- Step 2: r ∣ |H| (else V is a normal Sylow r-subgroup of G, so by prop_5_4_normal_sylow_nonsolv_proved,
  -- G ≃* F11SqSL2_5, impossible because H = G / V is almost simple whereas F11SqSL2_5 / F_11^2 = SL_2(5) has center C_2!)
  have hrH : r ∣ Nat.card H := by
    by_contra hndvd
    have hV_ppart : Nat.card V = pPart r (Nat.card G) := by
      have hmul := Subgroup.card_mul_index V
      rw [Subgroup.index_eq_card] at hmul
      obtain ⟨k, hk⟩ := hVp.exists_card_eq
      rw [← hmul, hk, pPart_prime_pow_mul_nc hr hndvd]
    let PV : Sylow r G := sylowOfCardEqPPart V hVp hV_ppart
    have hPV_norm : (PV : Subgroup G).Normal := show V.Normal from inferInstance
    obtain ⟨eF11⟩ := (prop_5_4_normal_sylow_nonsolv_proved hFT hHer hDick G hns).1.mp
      ⟨hR, r, hr, PV, hPV_norm, hVmin.2.1⟩
    -- Let N11 := SemidirectProduct.inl.range ≤ F11SqSL2_5 (normal Sylow 11-subgroup of order 121)!
    let N11 : Subgroup F11SqSL2_5 := (SemidirectProduct.inl : Multiplicative (Fin 2 → ZMod 11) →* F11SqSL2_5).range
    have hN11_norm : N11.Normal := by
      have hker : N11 = SemidirectProduct.rightHom.ker := by
        ext x; constructor
        · rintro ⟨v, rfl⟩; simp
        · intro hx; refine ⟨x.left, SemidirectProduct.ext rfl hx.symm⟩
      rw [hker]; exact SemidirectProduct.rightHom.normal_ker
    have hN11_card : Nat.card N11 = 121 := by
      let e11 := MulEquiv.ofBijective (SemidirectProduct.inl : Multiplicative (Fin 2 → ZMod 11) →* F11SqSL2_5).rangeRestrict
        ⟨fun a b h => SemidirectProduct.inl_injective (congr_arg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩
      rw [← Nat.card_congr e11.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_pi]
      simp [Nat.card_zmod]
    let V' : Subgroup F11SqSL2_5 := V.map eF11.toMonoidHom
    have hV'_norm : V'.Normal := ⟨fun y hy g => by
      rcases hy with ⟨x, hx, rfl⟩
      obtain ⟨g0, rfl⟩ := eF11.surjective g
      exact ⟨g0 * x * g0⁻¹, Subgroup.Normal.conj_mem inferInstance x hx g0, by simp⟩⟩
    have hV'_p : IsPGroup r V' := hVp.map eF11.toMonoidHom
    by_cases hr11 : r = 11
    · subst hr11
      -- Both V' and N11 are normal Sylow 11-subgroups of F11SqSL2_5, hence V' = N11!
      have hV'_card : Nat.card V' = 121 := by
        have h1 : Nat.card V' = Nat.card V := by
          let eV' : V ≃ V' :=
            { toFun := fun x => ⟨eF11 x.1, ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y => ⟨eF11.symm y.1, by
                rcases y.2 with ⟨x, hx, hxy⟩; rw [← hxy]; simpa using hx⟩
              left_inv := fun x => Subtype.ext (eF11.symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext (eF11.apply_symm_apply y.1) }
          exact (Nat.card_congr eV').symm
        rw [h1, hV_ppart, Nat.card_congr eF11.toEquiv, card_F11SqSL2_5_nc,
          show (14520 : ℕ) = 11 ^ 2 * 120 by norm_num,
          pPart_prime_pow_mul_nc (by decide) (by norm_num)]; norm_num
      haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
      have hN11_p : IsPGroup 11 N11 := IsPGroup.of_card (n := 2) (by rw [hN11_card]; norm_num)
      have hV'_eq_N11 : V' = N11 := by
        have hle : V' ≤ N11 := by
          let S11 : Sylow 11 F11SqSL2_5 := sylowOfCardEqPPart N11 hN11_p (by
            rw [hN11_card, card_F11SqSL2_5_nc, show (14520 : ℕ) = 11 ^ 2 * 120 by norm_num,
              pPart_prime_pow_mul_nc (by decide) (by norm_num)]; norm_num)
          obtain ⟨S', hS'⟩ := hV'_p.exists_le_sylow
          obtain ⟨g, hg⟩ := MulAction.exists_smul_eq F11SqSL2_5 S' S11
          intro x hx
          have hgx : g * x * g⁻¹ ∈ N11 := by
            have : g * x * g⁻¹ ∈ ((g • S' : Sylow 11 F11SqSL2_5) : Subgroup F11SqSL2_5) := ⟨x, hS' hx, rfl⟩
            rwa [hg] at this
          have hx' := hN11_norm.conj_mem' (g * x * g⁻¹) hgx g
          simpa [mul_assoc] using hx'
        exact Subgroup.eq_of_le_of_card_ge hle (by rw [hV'_card, hN11_card])
      -- Hence H = G ⧸ V ≃* F11SqSL2_5 ⧸ N11 ≃* SL2_5_in_SL2_11, which has nontrivial center (-1)!
      let π : G →* SL2_5_in_SL2_11 := SemidirectProduct.rightHom.comp eF11.toMonoidHom
      have hπ_surj : Function.Surjective π := SemidirectProduct.rightHom_surjective.comp eF11.surjective
      have hπ_ker : π.ker = V := by
        ext g; simp only [π, MonoidHom.mem_ker, MonoidHom.comp_apply]
        have hker : SemidirectProduct.rightHom.ker = N11 := by
          ext x; constructor
          · intro hx; exact ⟨x.left, SemidirectProduct.ext rfl hx.symm⟩
          · rintro ⟨v, rfl⟩; simp
        change eF11 g ∈ SemidirectProduct.rightHom.ker ↔ g ∈ V
        rw [hker, ← hV'_eq_N11]; simp [V', Subgroup.mem_map]
      let eHSL : H ≃* SL2_5_in_SL2_11 :=
        (QuotientGroup.quotientMulEquivOfEq hπ_ker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj)
      let zSL : SL2_5_in_SL2_11 := ⟨sl2_5_genA ^ 2, SL2_5_in_SL2_11.pow_mem (Subgroup.subset_closure (by simp)) 2⟩
      have hzSL_ne1 : zSL ≠ 1 := fun h => by
        have h00 := congr_fun (congr_fun (congr_arg (fun u : SL2_5_in_SL2_11 => u.1.1) h) 0) 0
        revert h00; decide
      have hzSL_cent : zSL ∈ Subgroup.center SL2_5_in_SL2_11 := by
        rw [Subgroup.mem_center_iff]; intro M
        apply Subtype.ext; apply Subtype.ext
        have hsq : (sl2_5_genA ^ 2).1 = -1 := sl2_5_genA_sq_nc
        change M.1.1 * (sl2_5_genA ^ 2).1 = (sl2_5_genA ^ 2).1 * M.1.1
        rw [hsq, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul]
      have hzH_cent : eHSL.symm zSL ∈ Subgroup.centralizer (S : Set H) := by
        rw [Subgroup.mem_centralizer_iff]; intro s _
        apply eHSL.injective; rw [map_mul, map_mul, eHSL.apply_symm_apply]
        exact (Subgroup.mem_center_iff.mp hzSL_cent) (eHSL s)
      rw [hS_cent, Subgroup.mem_bot] at hzH_cent
      exact hzSL_ne1 (eHSL.symm.injective (hzH_cent.trans (map_one eHSL.symm).symm))
    · -- r ≠ 11: V' and N11 are normal with coprime orders, so V' ⊓ N11 = ⊥, so V' centralizes N11,
      -- forcing every x ∈ V' to have x.right = 1, hence x ∈ N11 ⊓ V' = ⊥, contradicting V ≠ ⊥!
      haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
      have hN11_p : IsPGroup 11 N11 := IsPGroup.of_card (n := 2) (by rw [hN11_card]; norm_num)
      have hdisj : V' ⊓ N11 = ⊥ := by
        rw [eq_bot_iff]; intro x ⟨hxV, hxN⟩
        obtain ⟨a, ha⟩ := hV'_p ⟨x, hxV⟩
        obtain ⟨b, hb⟩ := hN11_p ⟨x, hxN⟩
        have hd1 : orderOf x ∣ r ^ a := orderOf_dvd_of_pow_eq_one (congr_arg Subtype.val ha)
        have hd2 : orderOf x ∣ 11 ^ b := orderOf_dvd_of_pow_eq_one (congr_arg Subtype.val hb)
        have hcop : Nat.Coprime (r ^ a) (11 ^ b) :=
          ((Nat.coprime_primes hr (by decide)).mpr hr11).pow_left a |>.pow_right b
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2))
      have hcomm : ∀ x ∈ V', ∀ y ∈ N11, x * y = y * x := fun x hx y hy => by
        have hc : x * y * x⁻¹ * y⁻¹ ∈ V' ⊓ N11 :=
          ⟨by simpa [mul_assoc] using V'.mul_mem hx (hV'_norm.conj_mem x⁻¹ (V'.inv_mem hx) y),
           by simpa [mul_assoc] using N11.mul_mem (hN11_norm.conj_mem y hy x) (N11.inv_mem hy)⟩
        rw [hdisj, Subgroup.mem_bot] at hc
        calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
          _ = y * x := by rw [hc, one_mul]
      obtain ⟨v0, hv0_ne1⟩ : ∃ v0 : V, v0 ≠ 1 := by
        have : Nontrivial V := V.nontrivial_iff_ne_bot.mpr hVmin.2.1; exact exists_ne 1
      let x0 : F11SqSL2_5 := eF11 v0.1
      have hx0_V' : x0 ∈ V' := ⟨v0.1, v0.2, rfl⟩
      have hx0_right1 : x0.right = 1 := by
        apply Subtype.ext; apply Subtype.ext
        -- Show x0.right.1.1 *ᵥ w = w for every w : Fin 2 → ZMod 11!
        have hfix : ∀ w : Fin 2 → ZMod 11, x0.right.1.1.mulVec w = w := fun w => by
          have hc := hcomm x0 hx0_V' (SemidirectProduct.inl (Multiplicative.ofAdd w)) ⟨Multiplicative.ofAdd w, rfl⟩
          have hL := congr_arg SemidirectProduct.left hc
          change x0.left * sl2_5_vecAction x0.right (Multiplicative.ofAdd w) =
            Multiplicative.ofAdd w * sl2_5_vecAction 1 x0.left at hL
          rw [map_one, MulAut.one_apply, mul_comm (Multiplicative.ofAdd w) x0.left] at hL
          have h1 : sl2_5_vecAction x0.right (Multiplicative.ofAdd w) = Multiplicative.ofAdd w :=
            mul_left_cancel hL
          exact Multiplicative.ofAdd.injective h1
        ext i j; fin_cases i <;> fin_cases j
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (hfix ![1, 0]) 0
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (hfix ![0, 1]) 0
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (hfix ![1, 0]) 1
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (hfix ![0, 1]) 1
      have hx0_N11 : x0 ∈ N11 := ⟨x0.left, SemidirectProduct.ext rfl hx0_right1.symm⟩
      have hx0_eq1 : x0 = 1 := by
        have : x0 ∈ V' ⊓ N11 := ⟨hx0_V', hx0_N11⟩
        rwa [hdisj, Subgroup.mem_bot] at this
      exact hv0_ne1 (Subtype.ext (eF11.injective (hx0_eq1.trans (map_one eF11).symm)))
  -- Step 3: If r is odd, lem_5_5_odd_as_module_proved yields an immediate contradiction!
  by_cases hr2 : r = 2
  swap
  · exact lem_5_5_odd_as_module_proved hFT hAsch hBloom hATLAS G hR r hr hr2 V hVmin hVp hVab hVexp hV_nc ⟨S, hAS_S⟩ hrH hFaith
  subst hr2
  -- Step 4: Now r = 2! Every odd Sylow subgroup of H = G ⧸ V is CYCLIC (by lem_4_1_thin_part2_proved hF on V ◁ G)!
  have hH_odd_cyc : ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ Q : Sylow q H, IsCyclic Q := by
    intro q hq hq2 Q
    haveI : Fact q.Prime := ⟨hq⟩
    have hthin : IsThinGroup G := lem_4_1_thin_part2_proved hF
    obtain ⟨QG⟩ := (inferInstance : Nonempty (Sylow q G))
    have hnorm_top : Subgroup.normalizer (V : Set G) = ⊤ := Subgroup.normalizer_eq_top_iff.mpr inferInstance
    let QG_N : Sylow q (Subgroup.normalizer (V : Set G)) :=
      QG.subtype (by rw [hnorm_top]; exact le_top)
    have hQG_N_cyc : IsCyclic QG_N := hthin V hVp hVmin.2.1 q hq hq2 QG_N
    have hQG_cyc : IsCyclic QG := by
      let e1 : QG ≃* QG_N :=
        { toFun := fun x => ⟨⟨x.1, by rw [hnorm_top]; trivial⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
      exact isCyclic_of_surjective e1.symm.toMonoidHom e1.symm.surjective
    let Q_img : Sylow q H := QG.mapSurjective (QuotientGroup.mk'_surjective V)
    have hQ_img_cyc : IsCyclic Q_img := by
      let π : QG →* Q_img :=
        { toFun := fun x => ⟨QuotientGroup.mk x.1, ⟨x.1, x.2, rfl⟩⟩
          map_one' := Subtype.ext (QuotientGroup.mk_one _)
          map_mul' := fun a b => Subtype.ext (by
            change QuotientGroup.mk (s := V) (a.1 * b.1) = QuotientGroup.mk a.1 * QuotientGroup.mk b.1
            rw [QuotientGroup.mk_mul]) }
      have hπ_surj : Function.Surjective π := by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      exact isCyclic_of_surjective π hπ_surj
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H Q_img Q
    let econj : Q_img ≃* Q :=
      { toFun := fun x => ⟨h * x.1 * h⁻¹, by
          have h1 : h * x.1 * h⁻¹ ∈ ((h • Q_img : Sylow q H) : Subgroup H) := ⟨x.1, x.2, rfl⟩
          rwa [hh] at h1⟩
        invFun := fun x => ⟨h⁻¹ * x.1 * h, by
          have hx : x.1 ∈ ((h • Q_img : Sylow q H) : Subgroup H) := by rw [hh]; exact x.2
          rcases hx with ⟨y, hy, hyx⟩
          have hyx' : h * y * h⁻¹ = x.1 := hyx
          rw [← hyx']; change h⁻¹ * (h * y * h⁻¹) * h ∈ Q_img
          simpa [mul_assoc] using hy⟩
        left_inv := fun _ => Subtype.ext (by group)
        right_inv := fun _ => Subtype.ext (by group)
        map_mul' := fun a b => Subtype.ext (by change h * (a.1 * b.1) * h⁻¹ = (h * a.1 * h⁻¹) * (h * b.1 * h⁻¹); group) }
    exact isCyclic_of_surjective econj.toMonoidHom econj.surjective
  -- Classify H via prop_4_2_thin_F_forward + prop_4_3_non_psl2_proved + almostSimple_psl2_classification!
  have hS_F : HasConditionF S := hasConditionF_of_subgroup hFH S
  have hS_list : InSimpleConditionFList S :=
    (prop_4_2_thin_F_forward hAsch hATLAS S hS_simp hS_ns).2
      ((prop_4_2_thin_F_forward hAsch hATLAS S hS_simp hS_ns).1 hS_F) hS_F
  -- Helper: equip Additive V as ZMod 2-space of dimension d and get faithful act : H ↪ (Additive V ≃ₗ[ZMod 2] Additive V)!
  letI : CommGroup V := { (inferInstance : Group V) with mul_comm := hVab.is_comm.comm }
  letI : AddCommGroup (Additive V) := inferInstance
  letI : Module (ZMod 2) (Additive V) :=
    { smul := fun c v => Additive.ofMul ((Additive.toMul v) ^ c.val)
      one_smul := fun v => by change Additive.ofMul ((Additive.toMul v) ^ (1 : ZMod 2).val) = v; rw [ZMod.val_one, pow_one, ofMul_toMul]
      mul_smul := fun a b v => by
        change Additive.ofMul ((Additive.toMul v) ^ (a * b).val) = Additive.ofMul (((Additive.toMul v) ^ b.val) ^ a.val)
        rw [← pow_mul, mul_comm b.val a.val, ZMod.val_mul]
        have hdiv : a.val * b.val = 2 * ((a.val * b.val) / 2) + (a.val * b.val) % 2 := (Nat.div_add_mod _ 2).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, hVexp, one_pow, one_mul]
      smul_zero := fun c => by change Additive.ofMul ((1 : V) ^ c.val) = Additive.ofMul 1; rw [one_pow]
      smul_add := fun c v w => by
        change Additive.ofMul ((Additive.toMul v * Additive.toMul w) ^ c.val) =
          Additive.ofMul ((Additive.toMul v) ^ c.val * (Additive.toMul w) ^ c.val); rw [mul_pow]
      add_smul := fun a b v => by
        change Additive.ofMul ((Additive.toMul v) ^ (a + b).val) =
          Additive.ofMul ((Additive.toMul v) ^ a.val * (Additive.toMul v) ^ b.val)
        rw [← pow_add, ZMod.val_add]
        have hdiv : a.val + b.val = 2 * ((a.val + b.val) / 2) + (a.val + b.val) % 2 := (Nat.div_add_mod _ 2).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, hVexp, one_pow, one_mul]
      zero_smul := fun v => by change Additive.ofMul ((Additive.toMul v) ^ (0 : ZMod 2).val) = Additive.ofMul 1; rw [ZMod.val_zero, pow_zero] }
  letI : Finite (Additive V) := Finite.of_equiv V Additive.ofMul
  letI : FiniteDimensional (ZMod 2) (Additive V) := Module.Finite.of_finite
  set d := Module.finrank (ZMod 2) (Additive V)
  have hV_card_eq : Nat.card V = 2 ^ d := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive V)
    rw [Nat.card_zmod] at h1; exact (Nat.card_congr Additive.ofMul).trans h1
  have hconj_wd : ∀ g₁ g₂ : G, QuotientGroup.mk (s := V) g₁ = QuotientGroup.mk g₂ →
      ∀ v : V, g₁ * v.1 * g₁⁻¹ = g₂ * v.1 * g₂⁻¹ := fun g₁ g₂ hq v => by
    have hmem : g₁⁻¹ * g₂ ∈ V := QuotientGroup.eq.mp hq
    have hcomm := congr_arg Subtype.val ((IsMulCommutative.is_comm (M := V)).comm ⟨g₁⁻¹ * g₂, hmem⟩ v)
    change (g₁⁻¹ * g₂) * v.1 = v.1 * (g₁⁻¹ * g₂) at hcomm
    calc g₁ * v.1 * g₁⁻¹ = g₁ * ((g₁⁻¹ * g₂) * v.1 * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ := by rw [hcomm]; group
      _ = g₂ * v.1 * g₂⁻¹ := by group
  let act : H →* (Additive V ≃ₗ[ZMod 2] Additive V) :=
    { toFun := fun h =>
        let g := (QuotientGroup.mk_surjective h).choose
        { toFun := fun v => Additive.ofMul ⟨g * (Additive.toMul v).1 * g⁻¹,
            Subgroup.Normal.conj_mem inferInstance (Additive.toMul v).1 (Additive.toMul v).2 g⟩
          invFun := fun v => Additive.ofMul ⟨g⁻¹ * (Additive.toMul v).1 * g, by
            simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance (Additive.toMul v).1 (Additive.toMul v).2 g⟩
          left_inv := fun v => by
            apply Additive.toMul.injective; apply Subtype.ext
            change g⁻¹ * (g * (Additive.toMul v).1 * g⁻¹) * g = (Additive.toMul v).1; group
          right_inv := fun v => by
            apply Additive.toMul.injective; apply Subtype.ext
            change g * (g⁻¹ * (Additive.toMul v).1 * g) * g⁻¹ = (Additive.toMul v).1; group
          map_add' := fun v w => by
            apply Additive.toMul.injective; apply Subtype.ext
            change g * ((Additive.toMul v).1 * (Additive.toMul w).1) * g⁻¹ =
              (g * (Additive.toMul v).1 * g⁻¹) * (g * (Additive.toMul w).1 * g⁻¹); group
          map_smul' := fun c v => by
            apply Additive.toMul.injective; apply Subtype.ext
            change g * ((Additive.toMul v) ^ c.val).1 * g⁻¹ =
              ((⟨g * (Additive.toMul v).1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance (Additive.toMul v).1 (Additive.toMul v).2 g⟩ : V) ^ c.val).1
            simp only [Subgroup.coe_pow, conj_pow] }
      map_one' := by
        apply LinearEquiv.ext; intro v; apply Additive.toMul.injective; apply Subtype.ext
        set g := (QuotientGroup.mk_surjective (1 : H)).choose
        exact (hconj_wd g 1 (QuotientGroup.mk_surjective (1 : H)).choose_spec (Additive.toMul v)).trans (by simp)
      map_mul' := fun h₁ h₂ => by
        apply LinearEquiv.ext; intro v; apply Additive.toMul.injective; apply Subtype.ext
        set g₁ := (QuotientGroup.mk_surjective h₁).choose
        set g₂ := (QuotientGroup.mk_surjective h₂).choose
        set g₁₂ := (QuotientGroup.mk_surjective (h₁ * h₂)).choose
        have hg : QuotientGroup.mk (s := V) g₁₂ = QuotientGroup.mk (g₁ * g₂) := by
          rw [(QuotientGroup.mk_surjective (h₁ * h₂)).choose_spec, QuotientGroup.mk_mul,
            (QuotientGroup.mk_surjective h₁).choose_spec, (QuotientGroup.mk_surjective h₂).choose_spec]
        exact (hconj_wd g₁₂ (g₁ * g₂) hg (Additive.toMul v)).trans (by
          change (g₁ * g₂) * (Additive.toMul v).1 * (g₁ * g₂)⁻¹ =
            g₁ * (g₂ * (Additive.toMul v).1 * g₂⁻¹) * g₁⁻¹; group) }
  have hact_mk : ∀ (g : G) (v : V),
      Additive.toMul (act (QuotientGroup.mk g) (Additive.ofMul v)) =
      ⟨g * v.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance v.1 v.2 g⟩ := fun g v => by
    apply Subtype.ext
    exact hconj_wd _ g (QuotientGroup.mk_surjective (QuotientGroup.mk (s := V) g)).choose_spec v
  have hact_inj : Function.Injective act := by
    rw [injective_iff_map_eq_one]; intro h hh
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective h
    rw [QuotientGroup.eq_one_iff, ← hFaith, Subgroup.mem_centralizer_iff]
    intro v hv
    have h1 := hact_mk g ⟨v, hv⟩
    have h2 : act (QuotientGroup.mk g) (Additive.ofMul ⟨v, hv⟩) = Additive.ofMul ⟨v, hv⟩ := by rw [hh]; rfl
    rw [h2, toMul_ofMul] at h1
    have h3 : v = g * v * g⁻¹ := congr_arg Subtype.val h1
    calc v * g = (g * v * g⁻¹) * g := by rw [← h3]
      _ = g * v := by group
  -- Helper for Subcase 2: whenever d ≥ 6, H acts transitively on V \ {1}, so (2^d - 1) ∣ |H|!
  have htrans_of_ge6 : 6 ≤ d → (2 ^ d - 1) ∣ Nat.card H := fun hd6 => by
    have hloc2 : HasLocalPropertyR G 2 := (lem_2_1_basics_proved.2.2.mp hR) 2 Nat.prime_two
      (by
        have hdvd := Subgroup.card_subgroup_dvd_card V; rw [hV_card_eq] at hdvd
        exact (dvd_pow_self 2 (by omega)).trans hdvd)
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
    have hP_nc : ¬ IsCyclic P := by
      intro hcyc
      have hV_le_P : V ≤ (P : Subgroup G) := hVp.le_sylow_of_normal P
      let f : V →* P := Subgroup.inclusion hV_le_P
      let eV := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => Subgroup.inclusion_injective hV_le_P (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
      exact hV_nc (isCyclic_of_surjective eV.symm.toMonoidHom eV.symm.surjective)
    -- Pick m with d ≤ 2^m and 4 * 2^m < 2^d!
    have hex_m : ∃ m : ℕ, d ≤ 2 ^ m ∧ 4 * 2 ^ m < 2 ^ d := by
      -- For d = 6,7,8: m = 3 (4 * 8 = 32 < 64 ≤ 2^d).
      -- For d ≥ 9: choose m = Nat.clog 2 d (so d ≤ 2^m < 2 * d, and 8 * d ≤ 2^d for all d ≥ 9)!
      by_cases hd8 : d ≤ 8
      · refine ⟨3, by omega, ?_⟩
        have : 2 ^ 6 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd6; omega
      · refine ⟨Nat.clog 2 d, Nat.le_pow_clog (by norm_num) d, ?_⟩
        have hlt2d : 2 ^ Nat.clog 2 d < 2 * d := by
          have hpos : 1 ≤ Nat.clog 2 d := Nat.clog_pos (by norm_num) (by omega)
          have hprev : 2 ^ (Nat.clog 2 d - 1) < d := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
          have heq : 2 ^ Nat.clog 2 d = 2 * 2 ^ (Nat.clog 2 d - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
          omega
        have h8d : 8 * d ≤ 2 ^ d := by
          have hind : ∀ n : ℕ, 9 ≤ n → 8 * n ≤ 2 ^ n := fun n hn => by
            induction n with
            | zero => omega
            | succ k ih =>
              by_cases hk9 : 9 ≤ k
              · have := ih hk9; rw [pow_succ]; omega
              · have hk8 : k = 8 := by omega
                subst hk8; norm_num
          exact hind d (by omega)
        omega
    obtain ⟨m, hm_ge, hm_lt⟩ := hex_m
    have hP_exp_le : Monoid.exponent P ≤ 2 * 2 ^ m := by
      have hpow : ∀ x : P, x ^ (2 * 2 ^ m) = 1 := fun x => by
        apply Subtype.ext
        obtain ⟨k, hk⟩ := P.isPGroup' x
        have hpow_coe : ∀ (n : ℕ) (e : Additive V ≃ₗ[ZMod 2] Additive V) (v : Additive V),
            (e.toLinearMap ^ n) v = (e ^ n) v := fun n e => by
          induction n with
          | zero => intro v; rfl
          | succ j ih =>
            intro v
            rw [pow_succ', Module.End.mul_apply, ih, pow_succ', LinearEquiv.mul_apply]; rfl
        have hxH_pow : (act (QuotientGroup.mk x.1)).toLinearMap ^ (2 ^ k) = 1 := by
          have h1 : (act (QuotientGroup.mk x.1)) ^ (2 ^ k) = 1 := by
            rw [← map_pow, ← QuotientGroup.mk_pow, ← Subgroup.coe_pow, congr_arg Subtype.val hk, Subgroup.coe_one, QuotientGroup.mk_one, map_one]
          ext v; rw [hpow_coe, h1]; rfl
        have hxm := unipotent_pow_eq_one_mod2 (act (QuotientGroup.mk x.1)).toLinearMap k m hxH_pow hm_ge
        have hact_m : act (QuotientGroup.mk (x.1 ^ (2 ^ m))) = 1 := by
          rw [QuotientGroup.mk_pow, map_pow]
          exact LinearEquiv.ext fun v => by rw [← hpow_coe, LinearMap.congr_fun hxm v]; rfl
        have hxm_V : x.1 ^ (2 ^ m) ∈ V := (QuotientGroup.eq_one_iff _).mp (hact_inj (hact_m.trans (map_one act).symm))
        have h2 := congr_arg Subtype.val (hVexp ⟨x.1 ^ (2 ^ m), hxm_V⟩)
        change (x.1 ^ (2 ^ m)) ^ 2 = 1 at h2
        rwa [← pow_mul, mul_comm] at h2
      exact Nat.le_of_dvd (by positivity) (Monoid.exponent_dvd_of_forall_pow_eq_one hpow)
    have hV_exp_le : Monoid.exponent V ≤ 2 :=
      Nat.le_of_dvd (by norm_num) (Monoid.exponent_dvd_of_forall_pow_eq_one hVexp)
    have hV_gt : Monoid.exponent V * Monoid.exponent P < Nat.card V := by
      rw [hV_card_eq]
      have h1 : Monoid.exponent V * Monoid.exponent P ≤ 2 * (2 * 2 ^ m) := Nat.mul_le_mul hV_exp_le hP_exp_le
      omega
    have htrans := ((lem_2_3_centralizer_proved 2 Nat.prime_two P hP_nc hloc2).2.2 V inferInstance hVp hVab).2.1 hV_gt |>.2
    obtain ⟨v0, hv0_ne⟩ : ∃ v0 : V, v0 ≠ 1 := by
      have : Nontrivial V := V.nontrivial_iff_ne_bot.mpr hVmin.2.1; exact exists_ne 1
    let actH : MulAction H V :=
      { smul := fun h v => Additive.toMul (act h (Additive.ofMul v))
        one_smul := fun v => by change Additive.toMul (act 1 (Additive.ofMul v)) = v; rw [map_one]; rfl
        mul_smul := fun a b v => by
          change Additive.toMul (act (a * b) (Additive.ofMul v)) = Additive.toMul (act a (Additive.ofMul (Additive.toMul (act b (Additive.ofMul v)))))
          rw [map_mul, ofMul_toMul]; rfl }
    have horb_card : Nat.card (MulAction.orbit H v0) = 2 ^ d - 1 := by
      letI : Fintype V := Fintype.ofFinite V
      have hset : (MulAction.orbit H v0 : Set V) = {v : V | v ≠ 1} := by
        ext v; constructor
        · rintro ⟨h, rfl⟩ h1
          change Additive.toMul (act h (Additive.ofMul v0)) = 1 at h1
          have h0 : act h (Additive.ofMul v0) = 0 := Additive.toMul.injective (by simpa using h1)
          exact hv0_ne (by simpa using congr_arg Additive.toMul ((act h).injective (h0.trans (map_zero _).symm)))
        · intro hv
          obtain ⟨g, hg⟩ := htrans v0.1 v.1 v0.2 v.2 (fun h => hv0_ne (Subtype.ext h)) (fun h => hv (Subtype.ext h))
          refine ⟨QuotientGroup.mk g, ?_⟩
          change Additive.toMul (act (QuotientGroup.mk g) (Additive.ofMul v0)) = v
          rw [hact_mk]; exact Subtype.ext hg
      rw [hset, Nat.card_eq_fintype_card]
      change Fintype.card {v : V // ¬ (v = 1)} = 2 ^ d - 1
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hV_card_eq]
    rw [← horb_card, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H v0)]
    exact Subgroup.card_quotient_dvd_card _
  -- Split into non-PSL_2 socle vs PSL_2 socle!
  by_cases hS_psl2 : ∃ (p f : ℕ) (_ : Fact p.Prime), 1 ≤ f ∧ 4 ≤ p ^ f ∧ Nonempty (S ≃* PSL(2, GaloisField p f))
  · rcases hS_psl2 with ⟨p, f, hpF, hf1, hq4, ⟨eS⟩⟩
    haveI : Fact p.Prime := hpF
    haveI : NeZero f := ⟨by omega⟩
    have hp_prime : p.Prime := Fact.out
    rcases (almostSimple_psl2_classification p f hq4 H S hAS_S eS).mp hRH with
      ⟨⟨eH⟩, hp_cases⟩ | ⟨hp2, ⟨eH⟩⟩ | ⟨rfl, rfl, ⟨eH⟩⟩ | ⟨rfl, hf_pr, hf5, ⟨_, ⟨eH⟩⟩⟩ | ⟨rfl, rfl, ⟨eH⟩⟩
    · -- Case A: H ≃* PSL(2, GaloisField p f) with p = 2 or (p ≠ 2 ∧ f ≤ 2)
      rcases hp_cases with rfl | ⟨hp2, hf2⟩
      · -- p = 2: H ≃* PSL(2, GaloisField 2 f) with 4 ≤ 2^f (so f ≥ 2)!
        by_cases hf3 : 3 ≤ f
        · -- f ≥ 3: lem_2_4_normal_pgroup_cor_proved gives 2^f = |P/V| ≤ exp(P/V)^2 = 4, contradicting f ≥ 3!
          have hloc2 : HasLocalPropertyR G 2 := (lem_2_1_basics_proved.2.2.mp hR) 2 Nat.prime_two
            (by have hdvd := Subgroup.card_subgroup_dvd_card V; rw [hV_card_eq] at hdvd
                have hd1 : 1 ≤ d := by
                  by_contra h0; push Not at h0; have : d = 0 := by omega
                  rw [this, pow_zero] at hV_card_eq; exact hVmin.2.1 (Subgroup.card_eq_one.mp hV_card_eq)
                exact (dvd_pow_self 2 (by omega)).trans hdvd)
          obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
          have hcor := lem_2_4_normal_pgroup_cor_proved 2 Nat.prime_two hloc2 V hVmin.2.1 hVp P
          let V_in_P : Subgroup P := V.subgroupOf (P : Subgroup G)
          haveI : V_in_P.Normal := Subgroup.normal_subgroupOf
          -- P / V_in_P ≃* Sylow 2 of H ≃* Sylow 2 of PSL(2, 2^f), which has order 2^f and exponent 2!
          let PH : Sylow 2 H := P.mapSurjective (QuotientGroup.mk'_surjective V)
          let πP : P →* PH :=
            { toFun := fun x => ⟨QuotientGroup.mk x.1, ⟨x.1, x.2, rfl⟩⟩
              map_one' := Subtype.ext (QuotientGroup.mk_one _)
              map_mul' := fun a b => Subtype.ext (by
                change QuotientGroup.mk (s := V) (a.1 * b.1) = QuotientGroup.mk a.1 * QuotientGroup.mk b.1
                rw [QuotientGroup.mk_mul]) }
          have hπP_surj : Function.Surjective πP := by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
          have hπP_ker : πP.ker = V_in_P := by
            ext x
            simp only [πP, V_in_P, MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk, Subtype.ext_iff,
              Subgroup.coe_one, Subgroup.mem_subgroupOf]
            exact QuotientGroup.eq_one_iff x.1
          let eQ : (P ⧸ V_in_P) ≃* PH := (QuotientGroup.quotientMulEquivOfEq hπP_ker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective πP hπP_surj)
          -- Construct upper unitriangular Sylow 2-subgroup U0 of PSL(2, GaloisField 2 f) (card 2^f, exponent 2)!
          let K := GaloisField 2 f
          have hK_card : Nat.card K = 2 ^ f := GaloisField.card 2 f (by omega)
          have hPSL_card : Nat.card (PSL(2, K)) = 2 ^ f * ((2 ^ f) ^ 2 - 1) := by
            have h1 := card_PSL2_field_nc K 2; rw [hK_card] at h1
            have h2f_ge : 2 ≤ 2 ^ f := le_trans (by norm_num : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hf3)
            have hgcd : Nat.gcd 2 (2 ^ f - 1) = 1 := by
              rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_two_left]
              obtain ⟨m, hm⟩ : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega)
              rw [Nat.odd_iff]; omega
            rw [hgcd, Nat.div_one] at h1; exact h1
          have hPH_card : Nat.card PH = 2 ^ f := by
            rw [PH.card_eq_multiplicity, Nat.card_congr eH.toEquiv, hPSL_card]
            have hodd : ¬ 2 ∣ ((2 ^ f) ^ 2 - 1) := by
              obtain ⟨m, hm⟩ : 2 ∣ (2 ^ f) ^ 2 := dvd_pow_self 2 (by omega) |> fun h => dvd_trans h (dvd_pow_self _ (by norm_num))
              have hge : 1 ≤ (2 ^ f) ^ 2 := Nat.one_le_pow _ _ (by positivity)
              omega
            exact pPart_prime_pow_mul_nc Nat.prime_two hodd
          have hPH_exp2 : ∀ x : PH, x ^ 2 = 1 := by
            -- Map PH along eH into PSL(2, K): conjugate to upper unitriangular subgroup U0 (exponent 2)!
            let toPSLM : Multiplicative K →* PSL(2, K) := upperSL2_hom_nc K
            have hinj : Function.Injective toPSLM := upperSL2_hom_nc_inj K
            have hK_char2 : ∀ a : K, a + a = 0 := fun a => by
              have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
              calc a + a = (2 : K) * a := by ring
                _ = 0 := by rw [h2, zero_mul]
            have hU0_exp : ∀ u : toPSLM.range, u ^ 2 = 1 := fun ⟨y, x, hx⟩ => by
              apply Subtype.ext; change y ^ 2 = 1; rw [← hx, ← map_pow]
              have hx2 : x ^ 2 = 1 := Multiplicative.toAdd.injective (by rw [toAdd_pow, toAdd_one, two_smul, hK_char2])
              rw [hx2, map_one]
            have hU0_p : IsPGroup 2 toPSLM.range := fun u => ⟨1, by rw [pow_one]; exact hU0_exp u⟩
            have hU0_card : Nat.card toPSLM.range = 2 ^ f := by
              let eU := MulEquiv.ofBijective toPSLM.rangeRestrict ⟨fun a b h => hinj (congr_arg Subtype.val h), toPSLM.rangeRestrict_surjective⟩
              rw [Nat.card_congr eU.symm.toEquiv, Nat.card_congr Multiplicative.toAdd, hK_card]
            have hU0_ppart : Nat.card toPSLM.range = pPart 2 (Nat.card (PSL(2, K))) := by
              rw [hU0_card, ← hPH_card, PH.card_eq_multiplicity, Nat.card_congr eH.toEquiv]; rfl
            let S0 : Sylow 2 (PSL(2, K)) := sylowOfCardEqPPart toPSLM.range hU0_p hU0_ppart
            let S1 : Sylow 2 (PSL(2, K)) := PH.mapSurjective (f := eH.toMonoidHom) eH.surjective
            obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (PSL(2, K)) S1 S0
            intro x
            have hx1 : eH x.1 ∈ (S1 : Subgroup (PSL(2, K))) := ⟨x.1, x.2, rfl⟩
            have hgx : g * eH x.1 * g⁻¹ ∈ toPSLM.range := by
              have : g * eH x.1 * g⁻¹ ∈ ((g • S1 : Sylow 2 (PSL(2, K))) : Subgroup (PSL(2, K))) := ⟨eH x.1, hx1, rfl⟩
              rwa [hg] at this
            have hsq : (g * eH x.1 * g⁻¹) ^ 2 = 1 := congr_arg Subtype.val (hU0_exp ⟨_, hgx⟩)
            rw [conj_pow] at hsq
            apply Subtype.ext; apply eH.injective; rw [Subgroup.coe_pow, map_pow, Subgroup.coe_one, map_one]
            calc eH x.1 ^ 2 = g⁻¹ * (g * eH x.1 ^ 2 * g⁻¹) * g := by group
              _ = 1 := by rw [hsq]; group
          have hQ_card : Nat.card (P ⧸ V_in_P) = 2 ^ f := by rw [Nat.card_congr eQ.toEquiv, hPH_card]
          have hQ_exp : Monoid.exponent (P ⧸ V_in_P) ≤ 2 :=
            Nat.le_of_dvd (by norm_num) (Monoid.exponent_dvd_of_forall_pow_eq_one fun z =>
              eQ.injective (by rw [map_pow, map_one]; exact hPH_exp2 (eQ z)))
          dsimp only at hcor
          rw [hQ_card] at hcor
          have hle4 : 2 ^ f ≤ 4 := le_trans hcor (by nlinarith)
          have hge8 : 8 ≤ 2 ^ f := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hf3)
          omega
        · -- f = 2: H ≃* PSL(2, GaloisField 2 2) — closed by subcase_A5_S5_false!
          have hf2 : f = 2 := by
            have : f = 1 ∨ f = 2 := by omega
            rcases this with rfl | rfl
            · norm_num at hq4
            · rfl
          subst hf2
          exact subcase_A5_S5_false G hR V hVmin hVncent hVp hVab hVexp hFaith (Or.inl ⟨eH⟩)
      · -- p odd, f ≤ 2: if f = 2, Sylow p-subgroup of PSL(2, p^2) is C_p^2 (noncyclic), contradicting hH_odd_cyc!
        have hf1_eq : f = 1 := by
          by_contra hfne1
          have hf2_eq : f = 2 := by omega
          subst hf2_eq
          let K := GaloisField p 2
          have hK_card : Nat.card K = p ^ 2 := GaloisField.card p 2 (by norm_num)
          let toPSLM : Multiplicative K →* PSL(2, K) := upperSL2_hom_nc K
          have hinj : Function.Injective toPSLM := upperSL2_hom_nc_inj K
          have hU_exp : ∀ x : Multiplicative K, x ^ p = 1 := fun x => Multiplicative.toAdd.injective (by
            rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul])
          let UH : Subgroup H := (toPSLM.range).comap eH.toMonoidHom
          have hUH_p : IsPGroup p UH := fun u => ⟨1, Subtype.ext (eH.injective (by
            rw [pow_one, Subgroup.coe_pow, map_pow, Subgroup.coe_one, map_one]
            rcases u.2 with ⟨x, hx⟩
            have hx' : toPSLM x = eH u.1 := hx
            rw [← hx', ← map_pow, hU_exp x, map_one]))⟩
          obtain ⟨Q, hQ⟩ := hUH_p.exists_le_sylow
          have hQ_cyc : IsCyclic Q := hH_odd_cyc p hp_prime hp2 Q
          let emb : Multiplicative K →* Q :=
            { toFun := fun x => ⟨eH.symm (toPSLM x), hQ (by change eH (eH.symm (toPSLM x)) ∈ toPSLM.range; rw [eH.apply_symm_apply]; exact ⟨x, rfl⟩)⟩
              map_one' := Subtype.ext (by simp)
              map_mul' := fun a b => Subtype.ext (by simp) }
          have hemb_inj : Function.Injective emb := fun a b h => hinj (eH.symm.injective (congr_arg Subtype.val h))
          let eK := MulEquiv.ofBijective emb.rangeRestrict ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
          have hK_cyc : IsCyclic (Multiplicative K) := isCyclic_of_surjective eK.symm.toMonoidHom eK.symm.surjective
          obtain ⟨g, hg⟩ := hK_cyc.exists_generator
          have hd := orderOf_dvd_of_pow_eq_one (hU_exp g)
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_congr Multiplicative.toAdd, hK_card] at hd
          have hle := Nat.le_of_dvd hp_prime.pos hd
          have := hp_prime.two_le; nlinarith
        subst hf1_eq
        -- Now H ≃* PSL(2, ZMod p) with p ≥ 5 prime!
        have hp5 : 5 ≤ p := by
          rw [pow_one] at hq4
          have hp3 : p ≠ 3 := by rintro rfl; norm_num at hq4
          have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp_prime (by decide)
          have := hp_prime.two_le; omega
        let eHp : H ≃* PSL(2, ZMod p) := eH.trans (psl2ZModEquivGaloisField1 p).symm
        have hp_le : p ≤ 2 * d + 1 := psl2_prime_le_two_dim_plus_one_mod2 p hp5
          (act.comp eHp.symm.toMonoidHom) (hact_inj.comp eHp.symm.injective)
        have hH_card : Nat.card H = p * (p ^ 2 - 1) / 2 := by
          rw [Nat.card_congr eHp.toEquiv]
          have h1 := card_PSL2_field_nc (ZMod p) p; rw [Nat.card_zmod] at h1
          have hgcd : Nat.gcd 2 (p - 1) = 2 := Nat.gcd_eq_left (by
            have hodd := hp_prime.odd_of_ne_two hp2; obtain ⟨m, hm⟩ := hodd; omega)
          rw [hgcd] at h1; exact h1
        by_cases hd6 : 6 ≤ d
        · have hdvd := htrans_of_ge6 hd6
          rw [hH_card] at hdvd
          -- Since 2^d - 1 is odd and 8 ∣ p^2 - 1 (p ≥ 5 odd prime), (2^d - 1) ∣ p * ((p^2 - 1) / 8)!
          have h8_dvd : 8 ∣ p ^ 2 - 1 := by
            have hodd := hp_prime.odd_of_ne_two hp2; obtain ⟨k, hk⟩ := hodd
            have h1 : p ^ 2 - 1 = 4 * k * (k + 1) := by rw [hk]; ring_nf; omega
            have h2 : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
            obtain ⟨m, hm⟩ := h2
            refine ⟨m, ?_⟩; rw [h1]; linarith
          have hodd_d : Nat.Coprime (2 ^ d - 1) 4 := by
            have hcop2 : Nat.Coprime (2 ^ d - 1) 2 := by
              rw [Nat.coprime_two_right]; obtain ⟨m, hm⟩ : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
              have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
              rw [Nat.odd_iff]; omega
            exact hcop2.pow_right 2
          have hdvd8 : (2 ^ d - 1) ∣ p * ((p ^ 2 - 1) / 8) := by
            obtain ⟨q8, hq8⟩ := h8_dvd
            have hq2 : p * (p ^ 2 - 1) / 2 = 4 * (p * q8) := by
              rw [hq8]; rw [show p * (8 * q8) = 2 * (4 * (p * q8)) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
            rw [hq2] at hdvd
            have hres := hodd_d.dvd_of_dvd_mul_left hdvd
            rwa [hq8, Nat.mul_div_cancel_left _ (by norm_num)]
          have hle8 : 2 ^ d - 1 ≤ p * ((p ^ 2 - 1) / 8) := Nat.le_of_dvd (by
            have h9 : 9 ≤ p ^ 2 := by nlinarith
            have : 8 ≤ p ^ 2 - 1 := by omega
            have : 1 ≤ (p ^ 2 - 1) / 8 := Nat.div_pos this (by norm_num)
            positivity) hdvd8
          by_cases hd11 : 11 ≤ d
          · have hbound : p * ((p ^ 2 - 1) / 8) ≤ (2 * d + 1) * d * (d + 1) / 2 := by
              have hp2_le : p ^ 2 ≤ (2 * d + 1) ^ 2 := Nat.pow_le_pow_left hp_le 2
              have h1 : p ^ 2 - 1 ≤ 4 * (d * (d + 1)) := by
                have hexp : (2 * d + 1) ^ 2 = 4 * (d * (d + 1)) + 1 := by ring
                omega
              have h2 : (p ^ 2 - 1) / 8 ≤ d * (d + 1) / 2 := by omega
              have h3 : p * ((p ^ 2 - 1) / 8) ≤ (2 * d + 1) * (d * (d + 1) / 2) := Nat.mul_le_mul hp_le h2
              have h4 : 2 ∣ d * (d + 1) := (Nat.even_mul_succ_self d).two_dvd
              obtain ⟨m, hm⟩ := h4
              rw [hm, Nat.mul_div_cancel_left _ (by norm_num)] at h3
              rw [show (2 * d + 1) * d * (d + 1) = 2 * ((2 * d + 1) * m) by rw [mul_assoc, hm]; ring,
                Nat.mul_div_cancel_left _ (by norm_num)]
              exact h3
            have hind : ∀ n : ℕ, 11 ≤ n → (2 * n + 1) * n * (n + 1) / 2 < 2 ^ n - 1 := fun n hn => by
              induction n with
              | zero => omega
              | succ k ih =>
                by_cases hk11 : 11 ≤ k
                · have hih := ih hk11
                  rw [pow_succ]
                  have hstep : (2 * (k + 1) + 1) * (k + 1) * (k + 2) ≤ 2 * ((2 * k + 1) * k * (k + 1)) := by
                    have hq : 5 * k + 6 ≤ 2 * k ^ 2 := by nlinarith
                    have hm := Nat.mul_le_mul_left (k + 1) hq
                    nlinarith
                  have hev : 2 ∣ (2 * k + 1) * k * (k + 1) := by
                    obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self k).two_dvd
                    exact ⟨(2 * k + 1) * m, by rw [mul_assoc, hm]; ring⟩
                  obtain ⟨m, hm⟩ := hev
                  rw [hm, Nat.mul_div_cancel_left _ (by norm_num)] at hih
                  rw [hm] at hstep
                  have hdiv_le : (2 * (k + 1) + 1) * (k + 1) * (k + 1 + 1) / 2 ≤ 2 * m :=
                    Nat.div_le_of_le_mul (by rw [show k + 1 + 1 = k + 2 by omega]; omega)
                  have h1k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
                  omega
                · have hk10 : k = 10 := by omega
                  subst hk10; norm_num
            have := hind d hd11; omega
          · -- 6 ≤ d ≤ 10, so p ≤ 21 and p prime ≥ 5 ⇒ p ∈ {5, 7, 11, 13, 17, 19}!
            have hp_le19 : p ≤ 19 := by
              have : p ≤ 21 := by omega
              interval_cases p <;> first | omega | (exfalso; exact absurd hp_prime (by decide))
            interval_cases d <;> interval_cases p <;>
              first | (exfalso; exact absurd hp_prime (by decide)) | omega | (norm_num at hdvd8)
        · -- d ≤ 5 ⇒ p ≤ 11 ⇒ p ∈ {5, 7, 11}!
          have hp_cases : p = 5 ∨ p = 7 ∨ p = 11 := by
            have : p ≤ 11 := by omega
            interval_cases p <;> first | omega | (exfalso; exact absurd hp_prime (by decide))
          rcases hp_cases with rfl | rfl | rfl
          · obtain ⟨e45⟩ := psl2_4_mulEquiv_psl2_5 hATLAS
            exact subcase_A5_S5_false G hR V hVmin hVncent hVp hVab hVexp hFaith
              (Or.inl ⟨eHp.trans e45.symm⟩)
          · exact subcase_PSL2_7_PGL2_7_false hFT hAsch hHer hDick hBloom hATLAS G hns hR V hVmin hVncent hVp hVab hVexp (Or.inl ⟨eHp⟩)
          · -- p = 11, d ≤ 5: impossible since 11 ∣ |GL(d, 2)| has ord_11(2) = 10 > 5!
            haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
            have h11_dvd : 11 ∣ Nat.card H := by rw [hH_card]; norm_num
            obtain ⟨g11, hg11_ord⟩ := exists_prime_orderOf_dvd_natCard 11 h11_dvd
            let G11 := Subgroup.zpowers (act g11)
            have hG11_card : Nat.card G11 = 11 := by rw [Nat.card_zpowers, orderOf_injective act hact_inj g11, hg11_ord]
            have hG11_p : IsPGroup 11 G11 := IsPGroup.of_card (by rw [hG11_card, pow_one])
            letI : MulAction G11 V :=
              { smul := fun g v => Additive.toMul (g.1 (Additive.ofMul v))
                one_smul := fun v => by change Additive.toMul ((1 : G11).1 (Additive.ofMul v)) = v; simp
                mul_smul := fun a b v => by
                  change Additive.toMul ((a * b).1 (Additive.ofMul v)) =
                    Additive.toMul (a.1 (Additive.ofMul (Additive.toMul (b.1 (Additive.ofMul v)))))
                  simp [Subgroup.coe_mul] }
            have hmod11 : Nat.card V ≡ Nat.card (MulAction.fixedPoints G11 V) [MOD 11] :=
              hG11_p.card_modEq_card_fixedPoints V
            obtain ⟨y11, hy11_mk, hy11_ord⟩ := lift_odd_prime_across_2group V hVp 11 (by decide) (by norm_num) g11 hg11_ord
            have hfix_le2 := odd_prime_fixes_le_one_dim hF V hVp hVab hVexp 11 (by decide) (by norm_num) y11 hy11_ord
            have hfix_sub : ∀ v : V, act g11 (Additive.ofMul v) = Additive.ofMul v ↔ y11 * v.1 * y11⁻¹ = v.1 := fun v => by
              rw [← hy11_mk]; constructor
              · intro h; have h1 := hact_mk y11 v; rw [h, toMul_ofMul] at h1; exact (congr_arg Subtype.val h1).symm
              · intro h; apply Additive.toMul.injective; rw [hact_mk, toMul_ofMul]; exact Subtype.ext h
            have hfix_le : Nat.card (MulAction.fixedPoints G11 V) ≤ 2 := by
              refine le_trans (Nat.card_le_card_of_injective
                (fun v : MulAction.fixedPoints G11 V => (⟨v.1, (hfix_sub v.1).mp (by
                  have hfx := v.2 ⟨act g11, Subgroup.mem_zpowers _⟩
                  change Additive.toMul (act g11 (Additive.ofMul v.1)) = v.1 at hfx
                  exact Additive.toMul.injective (by simpa using hfx))⟩ : {x : V // y11 * x.1 * y11⁻¹ = x.1}))
                (fun a b h => Subtype.ext (by dsimp only at h; exact Subtype.mk.inj h))) hfix_le2
            have hfix_pos : 1 ≤ Nat.card (MulAction.fixedPoints G11 V) := by
              have : Nonempty (MulAction.fixedPoints G11 V) := ⟨⟨1, fun g => by
                change Additive.toMul (g.1 (Additive.ofMul 1)) = 1
                have : Additive.ofMul (1 : V) = 0 := rfl
                rw [this, map_zero]; rfl⟩⟩
              exact Nat.card_pos
            set kf := Nat.card (MulAction.fixedPoints G11 V)
            rw [hV_card_eq, Nat.ModEq] at hmod11
            have hd_ge2 : 2 ≤ d := by
              by_contra hlt; push Not at hlt; interval_cases d
              · simp at hV_card_eq; exact hVmin.2.1 hV_card_eq
              · simp at hV_card_eq; exact hV_nc (isCyclic_of_prime_card hV_card_eq)
            interval_cases d <;> norm_num at hmod11 <;> omega
    · -- Case B: p odd, H ≃* PGL(2, GaloisField p f)
      have hf1_eq : f = 1 := by
        by_contra hfne1
        have hf2 : 2 ≤ f := by omega
        -- PSL(2, p^f) ≤ PGL(2, p^f) has Sylow p-subgroup ≅ (GaloisField p f)^+ ≅ C_p^f (noncyclic for f ≥ 2)!
        let K := GaloisField p f
        have hK_card : Nat.card K = p ^ f := GaloisField.card p f (by omega)
        let toPGLM : Multiplicative K →* PGL(2, K) :=
          Matrix.ProjectiveSpecialLinearGroup.toPGL.comp (upperSL2_hom_nc K)
        have hinj : Function.Injective toPGLM := by
          rw [injective_iff_map_eq_one]; intro x hx
          have hZ : Matrix.SpecialLinearGroup.toGL (upperSL2_nc K (Multiplicative.toAdd x)) ∈
              Subgroup.center (GL (Fin 2) K) := (QuotientGroup.eq_one_iff _).mp hx
          have hcomm := congr_arg Units.val ((Subgroup.mem_center_iff.mp hZ)
            (Matrix.SpecialLinearGroup.toGL (⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩ : SL(2, K))))
          have h00 := congr_fun (congr_fun hcomm 0) 0
          simp [upperSL2_nc, Matrix.SpecialLinearGroup.toGL, Matrix.mul_apply, Fin.sum_univ_two] at h00
          exact Multiplicative.toAdd.injective (by simpa using h00)
        have hU_exp : ∀ x : Multiplicative K, x ^ p = 1 := fun x => Multiplicative.toAdd.injective (by
          rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul])
        let UH : Subgroup H := (toPGLM.range).comap eH.toMonoidHom
        have hUH_p : IsPGroup p UH := fun u => ⟨1, Subtype.ext (eH.injective (by
          rw [pow_one, Subgroup.coe_pow, map_pow, Subgroup.coe_one, map_one]
          rcases u.2 with ⟨x, hx⟩
          have hx' : toPGLM x = eH u.1 := hx
          rw [← hx', ← map_pow, hU_exp x, map_one]))⟩
        obtain ⟨Q, hQ⟩ := hUH_p.exists_le_sylow
        have hQ_cyc : IsCyclic Q := hH_odd_cyc p hp_prime hp2 Q
        let emb : Multiplicative K →* Q :=
          { toFun := fun x => ⟨eH.symm (toPGLM x), hQ (by change eH (eH.symm (toPGLM x)) ∈ toPGLM.range; rw [eH.apply_symm_apply]; exact ⟨x, rfl⟩)⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun a b => Subtype.ext (by simp) }
        have hemb_inj : Function.Injective emb := fun a b h => hinj (eH.symm.injective (congr_arg Subtype.val h))
        let eK := MulEquiv.ofBijective emb.rangeRestrict ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
        have hK_cyc : IsCyclic (Multiplicative K) := isCyclic_of_surjective eK.symm.toMonoidHom eK.symm.surjective
        obtain ⟨g, hg⟩ := hK_cyc.exists_generator
        have hd := orderOf_dvd_of_pow_eq_one (hU_exp g)
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_congr Multiplicative.toAdd, hK_card] at hd
        have hle := Nat.le_of_dvd hp_prime.pos hd
        have hge : p ^ 2 ≤ p ^ f := Nat.pow_le_pow_right hp_prime.pos hf2
        have := hp_prime.two_le; nlinarith
      subst hf1_eq
      have hp5 : 5 ≤ p := by
        rw [pow_one] at hq4
        have hp3 : p ≠ 3 := by rintro rfl; norm_num at hq4
        have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp_prime (by decide)
        have := hp_prime.two_le; omega
      let eHp : H ≃* PGL(2, ZMod p) := eH.trans (pgl2ZModEquivGaloisField1 p).symm
      -- Restrict act to PSL(2, ZMod p) ↪ PGL(2, ZMod p) to get p ≤ 2 * d + 1!
      have htoPGL_inj : Function.Injective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod p)) := by
        rw [injective_iff_map_eq_one]; intro x hx
        obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
        rw [QuotientGroup.eq_one_iff]
        have hA_Z : Matrix.SpecialLinearGroup.toGL A ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := (QuotientGroup.eq_one_iff _).mp hx
        rw [Subgroup.mem_center_iff] at hA_Z ⊢; intro B
        exact Subtype.ext (congr_arg Units.val (hA_Z (Matrix.SpecialLinearGroup.toGL B)))
      have hp_le : p ≤ 2 * d + 1 := psl2_prime_le_two_dim_plus_one_mod2 p hp5
        ((act.comp eHp.symm.toMonoidHom).comp Matrix.ProjectiveSpecialLinearGroup.toPGL)
        ((hact_inj.comp eHp.symm.injective).comp htoPGL_inj)
      have hH_card : Nat.card H = p * (p ^ 2 - 1) := by
        rw [Nat.card_congr eHp.toEquiv]
        have h1 := card_PGL2_field (ZMod p); rw [Nat.card_zmod] at h1; exact h1
      by_cases hd6 : 6 ≤ d
      · have hdvd := htrans_of_ge6 hd6
        rw [hH_card] at hdvd
        have h8_dvd : 8 ∣ p ^ 2 - 1 := by
          have hodd := hp_prime.odd_of_ne_two hp2; obtain ⟨k, hk⟩ := hodd
          have h1 : p ^ 2 - 1 = 4 * k * (k + 1) := by rw [hk]; ring_nf; omega
          obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self k).two_dvd
          exact ⟨m, by rw [h1]; linarith⟩
        have hodd_d : Nat.Coprime (2 ^ d - 1) 8 := by
          have hcop2 : Nat.Coprime (2 ^ d - 1) 2 := by
            rw [Nat.coprime_two_right]; obtain ⟨m, hm⟩ : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
            have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
            rw [Nat.odd_iff]; omega
          exact hcop2.pow_right 3
        have hdvd8 : (2 ^ d - 1) ∣ p * ((p ^ 2 - 1) / 8) := by
          obtain ⟨q8, hq8⟩ := h8_dvd
          rw [hq8, show p * (8 * q8) = 8 * (p * q8) by ring] at hdvd
          have hres := hodd_d.dvd_of_dvd_mul_left hdvd
          rwa [hq8, Nat.mul_div_cancel_left _ (by norm_num)]
        have hle8 : 2 ^ d - 1 ≤ p * ((p ^ 2 - 1) / 8) := Nat.le_of_dvd (by
          have h9 : 9 ≤ p ^ 2 := by nlinarith
          have : 8 ≤ p ^ 2 - 1 := by omega
          have : 1 ≤ (p ^ 2 - 1) / 8 := Nat.div_pos this (by norm_num)
          positivity) hdvd8
        by_cases hd11 : 11 ≤ d
        · have hbound : p * ((p ^ 2 - 1) / 8) ≤ (2 * d + 1) * d * (d + 1) / 2 := by
            have hp2_le : p ^ 2 ≤ (2 * d + 1) ^ 2 := Nat.pow_le_pow_left hp_le 2
            have h1 : p ^ 2 - 1 ≤ 4 * (d * (d + 1)) := by
              have hexp : (2 * d + 1) ^ 2 = 4 * (d * (d + 1)) + 1 := by ring
              omega
            have h2 : (p ^ 2 - 1) / 8 ≤ d * (d + 1) / 2 := by omega
            have h3 : p * ((p ^ 2 - 1) / 8) ≤ (2 * d + 1) * (d * (d + 1) / 2) := Nat.mul_le_mul hp_le h2
            obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self d).two_dvd
            rw [hm, Nat.mul_div_cancel_left _ (by norm_num)] at h3
            rw [show (2 * d + 1) * d * (d + 1) = 2 * ((2 * d + 1) * m) by rw [mul_assoc, hm]; ring,
              Nat.mul_div_cancel_left _ (by norm_num)]
            exact h3
          have hind : ∀ n : ℕ, 11 ≤ n → (2 * n + 1) * n * (n + 1) / 2 < 2 ^ n - 1 := fun n hn => by
            induction n with
            | zero => omega
            | succ k ih =>
              by_cases hk11 : 11 ≤ k
              · have hih := ih hk11; rw [pow_succ]
                have hstep : (2 * (k + 1) + 1) * (k + 1) * (k + 2) ≤ 2 * ((2 * k + 1) * k * (k + 1)) := by
                  have hq : 5 * k + 6 ≤ 2 * k ^ 2 := by nlinarith
                  have hm := Nat.mul_le_mul_left (k + 1) hq
                  nlinarith
                have hev : 2 ∣ (2 * k + 1) * k * (k + 1) := by
                  obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self k).two_dvd
                  exact ⟨(2 * k + 1) * m, by rw [mul_assoc, hm]; ring⟩
                obtain ⟨m, hm⟩ := hev
                rw [hm, Nat.mul_div_cancel_left _ (by norm_num)] at hih
                rw [hm] at hstep
                have hdiv_le : (2 * (k + 1) + 1) * (k + 1) * (k + 1 + 1) / 2 ≤ 2 * m :=
                  Nat.div_le_of_le_mul (by rw [show k + 1 + 1 = k + 2 by omega]; omega)
                have h1k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
                omega
              · have hk10 : k = 10 := (by omega); subst hk10; norm_num
          have := hind d hd11; omega
        · have hp_le19 : p ≤ 19 := by
            have : p ≤ 21 := by omega
            interval_cases p <;> first | omega | (exfalso; exact absurd hp_prime (by decide))
          interval_cases d <;> interval_cases p <;>
            first | (exfalso; exact absurd hp_prime (by decide)) | omega | (norm_num at hdvd8)
      · have hp_cases : p = 5 ∨ p = 7 ∨ p = 11 := by
          have : p ≤ 11 := by omega
          interval_cases p <;> first | omega | (exfalso; exact absurd hp_prime (by decide))
        rcases hp_cases with rfl | rfl | rfl
        · obtain ⟨eS5⟩ := pgl2_5_mulEquiv_S5 hATLAS
          exact subcase_A5_S5_false G hR V hVmin hVncent hVp hVab hVexp hFaith
            (Or.inr ⟨eHp.trans eS5⟩)
        · exact subcase_PSL2_7_PGL2_7_false hFT hAsch hHer hDick hBloom hATLAS G hns hR V hVmin hVncent hVp hVab hVexp (Or.inr ⟨eHp⟩)
        · haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
          have h11_dvd : 11 ∣ Nat.card H := by rw [hH_card]; norm_num
          obtain ⟨g11, hg11_ord⟩ := exists_prime_orderOf_dvd_natCard 11 h11_dvd
          let G11 := Subgroup.zpowers (act g11)
          have hG11_card : Nat.card G11 = 11 := by rw [Nat.card_zpowers, orderOf_injective act hact_inj g11, hg11_ord]
          have hG11_p : IsPGroup 11 G11 := IsPGroup.of_card (by rw [hG11_card, pow_one])
          letI : MulAction G11 V :=
            { smul := fun g v => Additive.toMul (g.1 (Additive.ofMul v))
              one_smul := fun v => by change Additive.toMul ((1 : G11).1 (Additive.ofMul v)) = v; simp
              mul_smul := fun a b v => by
                change Additive.toMul ((a * b).1 (Additive.ofMul v)) =
                  Additive.toMul (a.1 (Additive.ofMul (Additive.toMul (b.1 (Additive.ofMul v)))))
                simp [Subgroup.coe_mul] }
          have hmod11 : Nat.card V ≡ Nat.card (MulAction.fixedPoints G11 V) [MOD 11] :=
            hG11_p.card_modEq_card_fixedPoints V
          obtain ⟨y11, hy11_mk, hy11_ord⟩ := lift_odd_prime_across_2group V hVp 11 (by decide) (by norm_num) g11 hg11_ord
          have hfix_le2 := odd_prime_fixes_le_one_dim hF V hVp hVab hVexp 11 (by decide) (by norm_num) y11 hy11_ord
          have hfix_sub : ∀ v : V, act g11 (Additive.ofMul v) = Additive.ofMul v ↔ y11 * v.1 * y11⁻¹ = v.1 := fun v => by
            rw [← hy11_mk]; constructor
            · intro h; have h1 := hact_mk y11 v; rw [h, toMul_ofMul] at h1; exact (congr_arg Subtype.val h1).symm
            · intro h; apply Additive.toMul.injective; rw [hact_mk, toMul_ofMul]; exact Subtype.ext h
          have hfix_le : Nat.card (MulAction.fixedPoints G11 V) ≤ 2 := by
            refine le_trans (Nat.card_le_card_of_injective
              (fun v : MulAction.fixedPoints G11 V => (⟨v.1, (hfix_sub v.1).mp (by
                have hfx := v.2 ⟨act g11, Subgroup.mem_zpowers _⟩
                change Additive.toMul (act g11 (Additive.ofMul v.1)) = v.1 at hfx
                exact Additive.toMul.injective (by simpa using hfx))⟩ : {x : V // y11 * x.1 * y11⁻¹ = x.1}))
              (fun a b h => Subtype.ext (by dsimp only at h; exact Subtype.mk.inj h))) hfix_le2
          have hfix_pos : 1 ≤ Nat.card (MulAction.fixedPoints G11 V) := by
            have : Nonempty (MulAction.fixedPoints G11 V) := ⟨⟨1, fun g => by
              change Additive.toMul (g.1 (Additive.ofMul 1)) = 1
              have : Additive.ofMul (1 : V) = 0 := rfl
              rw [this, map_zero]; rfl⟩⟩
            exact Nat.card_pos
          set kf := Nat.card (MulAction.fixedPoints G11 V)
          rw [hV_card_eq, Nat.ModEq] at hmod11
          have hd_ge2 : 2 ≤ d := by
            by_contra hlt; push Not at hlt; interval_cases d
            · simp at hV_card_eq; exact hVmin.2.1 hV_card_eq
            · simp at hV_card_eq; exact hV_nc (isCyclic_of_prime_card hV_card_eq)
          interval_cases d <;> norm_num at hmod11 <;> omega
    · -- Case C: p = 2, f = 2, H ≃* Equiv.Perm (Fin 5) — closed by subcase_A5_S5_false!
      exact subcase_A5_S5_false G hR V hVmin hVncent hVp hVab hVexp hFaith (Or.inr ⟨eH⟩)
    · -- Case D: p = 2, f ≥ 5 prime, H ≃* PSL2FieldExt f (odd index f over PSL_2(2^f))!
      -- Sylow 2-subgroup of H = Sylow 2-subgroup of PSL_2(2^f) has order 2^f and exponent 2; lem_2_4_normal_pgroup_cor_proved gives 2^f ≤ 4!
      have hloc2 : HasLocalPropertyR G 2 := (lem_2_1_basics_proved.2.2.mp hR) 2 Nat.prime_two
        (by have hdvd := Subgroup.card_subgroup_dvd_card V; rw [hV_card_eq] at hdvd
            have hd1 : 1 ≤ d := by
              by_contra h0; push Not at h0; have : d = 0 := by omega
              rw [this, pow_zero] at hV_card_eq; exact hVmin.2.1 (Subgroup.card_eq_one.mp hV_card_eq)
            exact (dvd_pow_self 2 (by omega)).trans hdvd)
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
      have hcor := lem_2_4_normal_pgroup_cor_proved 2 Nat.prime_two hloc2 V hVmin.2.1 hVp P
      let V_in_P : Subgroup P := V.subgroupOf (P : Subgroup G)
      haveI : V_in_P.Normal := Subgroup.normal_subgroupOf
      let PH : Sylow 2 H := P.mapSurjective (QuotientGroup.mk'_surjective V)
      let πP : P →* PH :=
        { toFun := fun x => ⟨QuotientGroup.mk x.1, ⟨x.1, x.2, rfl⟩⟩
          map_one' := Subtype.ext (QuotientGroup.mk_one _)
          map_mul' := fun a b => Subtype.ext (by
            change QuotientGroup.mk (s := V) (a.1 * b.1) = QuotientGroup.mk a.1 * QuotientGroup.mk b.1
            rw [QuotientGroup.mk_mul]) }
      have hπP_surj : Function.Surjective πP := by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      have hπP_ker : πP.ker = V_in_P := by
        ext x
        simp only [πP, V_in_P, MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk, Subtype.ext_iff,
          Subgroup.coe_one, Subgroup.mem_subgroupOf]
        exact QuotientGroup.eq_one_iff x.1
      let eQ : (P ⧸ V_in_P) ≃* PH := (QuotientGroup.quotientMulEquivOfEq hπP_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective πP hπP_surj)
      -- |PSL2FieldExt f| = f * |PSL(2, 2^f)| = f * 2^f * ((2^f)^2 - 1), and f ≥ 5 is odd!
      let K := GaloisField 2 f
      have hK_card : Nat.card K = 2 ^ f := GaloisField.card 2 f (by omega)
      have hPSL_card : Nat.card (PSL(2, K)) = 2 ^ f * ((2 ^ f) ^ 2 - 1) := by
        have h1 := card_PSL2_field_nc K 2; rw [hK_card] at h1
        have hgcd : Nat.gcd 2 (2 ^ f - 1) = 1 := by
          rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_two_left]
          obtain ⟨m, hm⟩ : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega)
          have h1' : 1 ≤ 2 ^ f := Nat.one_le_pow _ _ (by norm_num)
          rw [Nat.odd_iff]; omega
        rw [hgcd, Nat.div_one] at h1; exact h1
      have hExt_card : Nat.card (PSL2FieldExt f) = 2 ^ f * ((2 ^ f) ^ 2 - 1) * f := by
        let eP : PSL2FieldExt f ≃ PSL(2, K) × Multiplicative (ZMod f) :=
          { toFun := fun x => (x.left, x.right), invFun := fun p => ⟨p.1, p.2⟩,
            left_inv := fun _ => SemidirectProduct.ext rfl rfl, right_inv := fun _ => Prod.ext rfl rfl }
        rw [Nat.card_congr eP, Nat.card_prod, hPSL_card,
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      have hPH_card : Nat.card PH = 2 ^ f := by
        rw [PH.card_eq_multiplicity, Nat.card_congr eH.toEquiv, hExt_card]
        have hf_odd : ¬ 2 ∣ f := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hf_pr).mp h; omega
        have hodd1 : ¬ 2 ∣ ((2 ^ f) ^ 2 - 1) := by
          obtain ⟨m, hm⟩ : 2 ∣ (2 ^ f) ^ 2 := dvd_trans (dvd_pow_self 2 (by omega)) (dvd_pow_self _ (by norm_num))
          have : 1 ≤ (2 ^ f) ^ 2 := Nat.one_le_pow _ _ (by positivity); omega
        have hodd_prod : ¬ 2 ∣ (((2 ^ f) ^ 2 - 1) * f) := fun h =>
          (Nat.prime_two.dvd_mul.mp h).elim hodd1 hf_odd
        rw [mul_assoc]; exact pPart_prime_pow_mul_nc Nat.prime_two hodd_prod
      -- Sylow 2-subgroup of PSL2FieldExt f sits inside PSL(2, 2^f) (via SemidirectProduct.inl), hence has exponent 2!
      have hPH_exp2 : ∀ x : PH, x ^ 2 = 1 := by
        let toExt : Multiplicative K →* PSL2FieldExt f :=
          SemidirectProduct.inl.comp (upperSL2_hom_nc K)
        have hinj : Function.Injective toExt := SemidirectProduct.inl_injective.comp (upperSL2_hom_nc_inj K)
        have hK_char2 : ∀ a : K, a + a = 0 := fun a => by
          have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
          calc a + a = (2 : K) * a := by ring
            _ = 0 := by rw [h2, zero_mul]
        have hU0_exp : ∀ u : toExt.range, u ^ 2 = 1 := fun ⟨y, x, hx⟩ => by
          apply Subtype.ext; change y ^ 2 = 1; rw [← hx, ← map_pow]
          have hx2 : x ^ 2 = 1 := Multiplicative.toAdd.injective (by rw [toAdd_pow, toAdd_one, two_smul, hK_char2])
          rw [hx2, map_one]
        have hU0_p : IsPGroup 2 toExt.range := fun u => ⟨1, by rw [pow_one]; exact hU0_exp u⟩
        have hU0_card : Nat.card toExt.range = 2 ^ f := by
          let eU := MulEquiv.ofBijective toExt.rangeRestrict ⟨fun a b h => hinj (congr_arg Subtype.val h), toExt.rangeRestrict_surjective⟩
          rw [Nat.card_congr eU.symm.toEquiv, Nat.card_congr Multiplicative.toAdd, hK_card]
        have hU0_ppart : Nat.card toExt.range = pPart 2 (Nat.card (PSL2FieldExt f)) := by
          rw [hU0_card, ← hPH_card, PH.card_eq_multiplicity, Nat.card_congr eH.toEquiv]; rfl
        let S0 : Sylow 2 (PSL2FieldExt f) := sylowOfCardEqPPart toExt.range hU0_p hU0_ppart
        let S1 : Sylow 2 (PSL2FieldExt f) := PH.mapSurjective (f := eH.toMonoidHom) eH.surjective
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (PSL2FieldExt f) S1 S0
        intro x
        have hgx : g * eH x.1 * g⁻¹ ∈ toExt.range := by
          have : g * eH x.1 * g⁻¹ ∈ ((g • S1 : Sylow 2 (PSL2FieldExt f)) : Subgroup (PSL2FieldExt f)) := ⟨eH x.1, ⟨x.1, x.2, rfl⟩, rfl⟩
          rwa [hg] at this
        have hsq : (g * eH x.1 * g⁻¹) ^ 2 = 1 := congr_arg Subtype.val (hU0_exp ⟨_, hgx⟩)
        rw [conj_pow] at hsq
        apply Subtype.ext; apply eH.injective; rw [Subgroup.coe_pow, map_pow, Subgroup.coe_one, map_one]
        calc eH x.1 ^ 2 = g⁻¹ * (g * eH x.1 ^ 2 * g⁻¹) * g := by group
          _ = 1 := by rw [hsq]; group
      have hQ_card : Nat.card (P ⧸ V_in_P) = 2 ^ f := by rw [Nat.card_congr eQ.toEquiv, hPH_card]
      have hQ_exp : Monoid.exponent (P ⧸ V_in_P) ≤ 2 :=
        Nat.le_of_dvd (by norm_num) (Monoid.exponent_dvd_of_forall_pow_eq_one fun z =>
          eQ.injective (by rw [map_pow, map_one]; exact hPH_exp2 (eQ z)))
      dsimp only at hcor
      rw [hQ_card] at hcor
      have hle4 : 2 ^ f ≤ 4 := le_trans hcor (by nlinarith)
      have hge32 : 32 ≤ 2 ^ f := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) hf5)
      omega
    · -- Case E: p = 3, f = 2, H ≃* M10Group: socle S ≃* PSL(2, 9) has Sylow 3-subgroup C_3^2 (noncyclic), contradicting hH_odd_cyc!
      let K := GaloisField 3 2
      have hK_card : Nat.card K = 9 := GaloisField.card 3 2 (by norm_num)
      let toPSLM : Multiplicative K →* PSL(2, K) := upperSL2_hom_nc K
      have hinj : Function.Injective toPSLM := upperSL2_hom_nc_inj K
      have hU_exp : ∀ x : Multiplicative K, x ^ 3 = 1 := fun x => Multiplicative.toAdd.injective (by
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero K 3, zero_mul])
      let embH : Multiplicative K →* H := S.subtype.comp (eS.symm.toMonoidHom.comp toPSLM)
      have hembH_inj : Function.Injective embH := Subtype.val_injective.comp (eS.symm.injective.comp hinj)
      haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hImg_p : IsPGroup 3 embH.range := by
        have h1 : IsPGroup 3 (Multiplicative K) := fun x => ⟨1, by rw [pow_one]; exact hU_exp x⟩
        exact h1.of_surjective embH.rangeRestrict embH.rangeRestrict_surjective
      obtain ⟨Q, hQ⟩ := hImg_p.exists_le_sylow
      have hQ_cyc : IsCyclic Q := hH_odd_cyc 3 (by decide) (by norm_num) Q
      let emb : Multiplicative K →* Q := (Subgroup.inclusion hQ).comp embH.rangeRestrict
      have hemb_inj : Function.Injective emb :=
        (Subgroup.inclusion_injective hQ).comp (fun a b h => hembH_inj (congr_arg (fun z : embH.range => z.1) h))
      let eK := MulEquiv.ofBijective emb.rangeRestrict ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
      have hK_cyc : IsCyclic (Multiplicative K) := isCyclic_of_surjective eK.symm.toMonoidHom eK.symm.surjective
      obtain ⟨g, hg⟩ := hK_cyc.exists_generator
      have hd := orderOf_dvd_of_pow_eq_one (hU_exp g)
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_congr Multiplicative.toAdd, hK_card] at hd
      norm_num at hd
  · -- Non-PSL_2 socle: by prop_4_3_non_psl2_proved, H ∈ {PSL_3(3), M_11, J_1}!
    rcases (prop_4_3_non_psl2_proved hATLAS H S hAS_S hS_list hS_psl2).mp hRH with ⟨⟨eH⟩⟩ | ⟨⟨eH⟩⟩ | ⟨⟨eH⟩⟩
    · -- PSL_3(3): Sylow 3-subgroup is UT3 (order 27, nonabelian Heisenberg ⇒ noncyclic), contradicting hH_odd_cyc!
      haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
      -- Embed two noncommuting order-3 elements (E01(1) and E12(1)) into a 3-subgroup of PSL(3, ZMod 3) ≃* SL(3, ZMod 3)!
      let A : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
      let B : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
      let UT3 : Subgroup (SL(3, ZMod 3)) :=
        { carrier := {M | M.1 0 0 = 1 ∧ M.1 1 1 = 1 ∧ M.1 2 2 = 1 ∧ M.1 1 0 = 0 ∧ M.1 2 0 = 0 ∧ M.1 2 1 = 0}
          one_mem' := by simp
          mul_mem' := by
            rintro X Y ⟨a00, a11, a22, a10, a20, a21⟩ ⟨b00, b11, b22, b10, b20, b21⟩
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
                a00, a11, a22, a10, a20, a21, b00, b11, b22, b10, b20, b21]
          inv_mem' := by
            rintro X ⟨a00, a11, a22, a10, a20, a21⟩
            let Y : SL(3, ZMod 3) := ⟨Matrix.of ![![1, -X.1 0 1, X.1 0 1 * X.1 1 2 - X.1 0 2], ![0, 1, -X.1 1 2], ![0, 0, 1]],
              by rw [Matrix.det_fin_three]; simp⟩
            have hinv : X⁻¹ = Y := inv_eq_of_mul_eq_one_left (Subtype.ext (by
              change Y.1 * X.1 = 1; ext i j; fin_cases i <;> fin_cases j <;>
                simp [Y, Matrix.mul_apply, Fin.sum_univ_three, a00, a11, a22, a10, a20, a21] <;> ring))
            rw [hinv]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Y] }
      have hUT3_p : IsPGroup 3 UT3 := fun M => ⟨1, Subtype.ext (Subtype.ext (by
        rcases M.2 with ⟨a00, a11, a22, a10, a20, a21⟩
        change (M.1 ^ 3).1 = 1
        rw [show M.1 ^ 3 = M.1 * M.1 * M.1 by rw [pow_succ, pow_succ, pow_one]]
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, a00, a11, a22, a10, a20, a21] <;>
          (ring_nf; simp [show (3 : ZMod 3) = 0 from rfl])))⟩
      let π3 : SL(3, ZMod 3) →* PSL(3, ZMod 3) := QuotientGroup.mk' _
      let UH : Subgroup H := (UT3.map π3).comap eH.toMonoidHom
      have hUH_p : IsPGroup 3 UH := by
        have h1 : IsPGroup 3 (UT3.map π3) := hUT3_p.map π3
        intro u; obtain ⟨k, hk⟩ := h1 ⟨eH u.1, u.2⟩
        exact ⟨k, Subtype.ext (eH.injective (by rw [Subgroup.coe_pow, map_pow, Subgroup.coe_one, map_one]; exact congr_arg Subtype.val hk))⟩
      obtain ⟨Q, hQ⟩ := hUH_p.exists_le_sylow
      have hQ_cyc : IsCyclic Q := hH_odd_cyc 3 (by decide) (by norm_num) Q
      have hA_UT : A ∈ UT3 := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [A]
      have hB_UT : B ∈ UT3 := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [B]
      have hA_Q : eH.symm (π3 A) ∈ (Q : Subgroup H) := hQ (by change eH (eH.symm (π3 A)) ∈ UT3.map π3; rw [eH.apply_symm_apply]; exact ⟨A, hA_UT, rfl⟩)
      have hB_Q : eH.symm (π3 B) ∈ (Q : Subgroup H) := hQ (by change eH (eH.symm (π3 B)) ∈ UT3.map π3; rw [eH.apply_symm_apply]; exact ⟨B, hB_UT, rfl⟩)
      -- Since Q is cyclic (hence abelian!), π3 A and π3 B commute, so A * B * A⁻¹ * B⁻¹ ∈ center SL(3, ZMod 3)!
      have hcomm_Q : (⟨eH.symm (π3 A), hA_Q⟩ : Q) * ⟨eH.symm (π3 B), hB_Q⟩ = ⟨eH.symm (π3 B), hB_Q⟩ * ⟨eH.symm (π3 A), hA_Q⟩ :=
        (IsMulCommutative.is_comm (M := Q)).comm _ _
      have hcomm_π : π3 A * π3 B = π3 B * π3 A := by
        have := congr_arg (fun q : Q => eH q.1) hcomm_Q
        simpa [map_mul] using this
      have hAB_cent : (A * B) * (B * A)⁻¹ ∈ Subgroup.center (SL(3, ZMod 3)) :=
        (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul]; exact mul_inv_eq_one.mpr hcomm_π)
      exact sl3_zmod3_comm_not_center_nc hAB_cent
    · -- M_11: Sylow 3-subgroup is C_3^2 (noncyclic, by hATLAS.2.2.1.2.2.2.2.2.2.1), contradicting hH_odd_cyc!
      haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
      obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 3 H))
      have hQ_cyc : IsCyclic Q := hH_odd_cyc 3 (by decide) (by norm_num) Q
      let QM : Sylow 3 M11Group := Q.mapSurjective (f := eH.toMonoidHom) eH.surjective
      obtain ⟨⟨eC32⟩, _⟩ := hATLAS.2.2.1.2.2.2.2.2.2.1 QM
      have hQM_cyc : IsCyclic QM := by
        let f : Q →* QM :=
          { toFun := fun x => ⟨eH x.1, ⟨x.1, x.2, rfl⟩⟩, map_one' := Subtype.ext (map_one eH),
            map_mul' := fun a b => Subtype.ext (map_mul eH a.1 b.1) }
        exact isCyclic_of_surjective f (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
      have hC32_cyc : IsCyclic (Multiplicative (Fin 2 → ZMod 3)) := isCyclic_of_surjective eC32.toMonoidHom eC32.surjective
      obtain ⟨g, hg⟩ := hC32_cyc.exists_generator
      have hpow3 : g ^ 3 = 1 := Multiplicative.toAdd.injective (by
        rw [toAdd_pow, toAdd_one]; ext i
        change (3 : ℕ) • Multiplicative.toAdd g i = 0
        rw [nsmul_eq_mul, show ((3 : ℕ) : ZMod 3) = 0 from rfl, zero_mul])
      have hd := orderOf_dvd_of_pow_eq_one hpow3
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_congr Multiplicative.toAdd, Nat.card_pi] at hd
      simp [Nat.card_zmod] at hd
    · -- J_1: order 175560 = 8 * 21945, has element of order 19 ⇒ d ≥ 18 ⇒ (2^d - 1) ∣ 21945 (impossible)!
      have hJ1_card : Nat.card H = 175560 := by
        rw [Nat.card_congr eH.toEquiv, hATLAS.2.2.2.1.2.2.1]
      obtain ⟨g19_J, hg19_J⟩ := hATLAS.2.2.2.1.2.2.2.2.2.2.2.1
      let g19 : H := eH.symm g19_J
      have hg19_ord : orderOf g19 = 19 := by
        rw [← orderOf_injective eH.toMonoidHom eH.injective, MulEquiv.coe_toMonoidHom, eH.apply_symm_apply]; exact hg19_J
      -- Show d ≥ 18 (since 2^d ≡ |Fix(g19)| [MOD 19] with 1 ≤ |Fix(g19)| ≤ 2, and 2^k % 19 ∉ {1, 2} for 2 ≤ k ≤ 17)!
      have hd_ge18 : 18 ≤ d := by
        let G19 := Subgroup.zpowers (act g19)
        have hG19_card : Nat.card G19 = 19 := by rw [Nat.card_zpowers, orderOf_injective act hact_inj g19, hg19_ord]
        haveI : Fact (Nat.Prime 19) := ⟨by decide⟩
        have hG19_p : IsPGroup 19 G19 := IsPGroup.of_card (by rw [hG19_card, pow_one])
        letI : MulAction G19 V :=
          { smul := fun g v => Additive.toMul (g.1 (Additive.ofMul v))
            one_smul := fun v => by change Additive.toMul ((1 : G19).1 (Additive.ofMul v)) = v; simp
            mul_smul := fun a b v => by
              change Additive.toMul ((a * b).1 (Additive.ofMul v)) =
                Additive.toMul (a.1 (Additive.ofMul (Additive.toMul (b.1 (Additive.ofMul v)))))
              simp [Subgroup.coe_mul] }
        have hmod19 : Nat.card V ≡ Nat.card (MulAction.fixedPoints G19 V) [MOD 19] :=
          hG19_p.card_modEq_card_fixedPoints V
        obtain ⟨y19, hy19_mk, hy19_ord⟩ := lift_odd_prime_across_2group V hVp 19 (by decide) (by norm_num) g19 hg19_ord
        have hfix_le2 := odd_prime_fixes_le_one_dim hF V hVp hVab hVexp 19 (by decide) (by norm_num) y19 hy19_ord
        have hfix_sub : ∀ v : V, act g19 (Additive.ofMul v) = Additive.ofMul v ↔ y19 * v.1 * y19⁻¹ = v.1 := fun v => by
          rw [← hy19_mk]; constructor
          · intro h; have h1 := hact_mk y19 v; rw [h, toMul_ofMul] at h1; exact (congr_arg Subtype.val h1).symm
          · intro h; apply Additive.toMul.injective; rw [hact_mk, toMul_ofMul]; exact Subtype.ext h
        have hfix_le : Nat.card (MulAction.fixedPoints G19 V) ≤ 2 := by
          refine le_trans (Nat.card_le_card_of_injective
            (fun v : MulAction.fixedPoints G19 V => (⟨v.1, (hfix_sub v.1).mp (by
              have hfx := v.2 ⟨act g19, Subgroup.mem_zpowers _⟩
              change Additive.toMul (act g19 (Additive.ofMul v.1)) = v.1 at hfx
              exact Additive.toMul.injective (by simpa using hfx))⟩ : {x : V // y19 * x.1 * y19⁻¹ = x.1}))
            (fun a b h => Subtype.ext (by dsimp only at h; exact Subtype.mk.inj h))) hfix_le2
        have hfix_pos : 1 ≤ Nat.card (MulAction.fixedPoints G19 V) := by
          have : Nonempty (MulAction.fixedPoints G19 V) := ⟨⟨1, fun g => by
            change Additive.toMul (g.1 (Additive.ofMul 1)) = 1
            have : Additive.ofMul (1 : V) = 0 := rfl
            rw [this, map_zero]; rfl⟩⟩
          exact Nat.card_pos
        set kf := Nat.card (MulAction.fixedPoints G19 V)
        rw [hV_card_eq, Nat.ModEq] at hmod19
        by_contra hlt; push Not at hlt
        have hd_ge2 : 2 ≤ d := by
          by_contra hlt2; push Not at hlt2; interval_cases d
          · simp at hV_card_eq; exact hVmin.2.1 hV_card_eq
          · simp at hV_card_eq; exact hV_nc (isCyclic_of_prime_card hV_card_eq)
        interval_cases d <;> norm_num at hmod19 <;> omega
      have hdvd := htrans_of_ge6 (by omega)
      rw [hJ1_card] at hdvd
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      have hge : 2 ^ 18 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd_ge18
      omega

end Rukolaine.Proofs

