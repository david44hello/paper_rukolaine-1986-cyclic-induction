/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Defs.ExternalHypotheses
public import Rukolaine.Proofs.CentralizerInertia
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.PolyNonvanishing
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.ThinAndRadicalBasics
public import Rukolaine.Proofs.Theorem11
public import Rukolaine.Proofs.F11Frobenius
public import Rukolaine.Proofs.Section5Central
public import Rukolaine.Proofs.Section5OddModule

/-!
# Section 5.3: Split Minimal Normal Subgroup Exclusion and Frattini Reduction (Proposition 5.6)

This module proves `prop_5_6_split_exclusion_proved`:
- Part (a): any nonsolvable Rukolaine group with a complemented minimal normal elementary
  abelian `r`-subgroup `V` is isomorphic to `𝔽_{11}^2 ⋊ SL_2(5)`.
- Part (b): Frattini reduction — for every nonsolvable Rukolaine group `G`, either
  `G ≃* 𝔽_{11}^2 ⋊ SL_2(5)`, or `Sol(G) = Φ(G)` is trivial or an `r`-group and
  `G ⧸ Φ(G)` is almost simple.
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical BigOperators commutatorElement

namespace Rukolaine.Proofs

section Section5SplitHelpers

private lemma isSolvable_of_comm_sp {G : Type*} [Group G] [IsMulCommutative G] : Group.IsSolvable G := by
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  exact inferInstance

private lemma solvable_of_surjective {G₁ G₂ F : Type*} [Group G₁] [Group G₂] [FunLike F G₁ G₂]
    [MonoidHomClass F G₁ G₂] [Group.IsSolvable G₁] {f : F} (hf : Function.Surjective f) :
    Group.IsSolvable G₂ :=
  Group.isSolvable_of_surjective (f := MonoidHomClass.toMonoidHom f) hf

private lemma fin2_cases_sp (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

lemma exists_prime_orderOf_dvd_natCard {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (hdvd : p ∣ Nat.card G) : ∃ g : G, orderOf g = p := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hdvd
  exact exists_prime_orderOf_dvd_card p hdvd

lemma linearChar_orth {G : Type*} [Group G] [Finite G] (μ ν : LinearChar G) :
    charInner μ.toFunC ν.toFunC = if μ = ν then 1 else 0 := by
  rw [charInner_isIrredChar (linearChar_isIrredChar μ) (linearChar_isIrredChar ν)]
  congr 1; exact propext ⟨fun h => MonoidHom.ext fun g => Units.ext (congr_fun h g), fun h => h ▸ rfl⟩

private lemma card_quotient_eq_index_sp {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card (G ⧸ H) = H.index := rfl

private def zmodModuleOfExp {V : Type*} [CommGroup V] {r : ℕ} [Fact r.Prime]
    (hVexp : ∀ v : V, v ^ r = 1) : Module (ZMod r) (Additive V) where
  smul c v := Additive.ofMul ((Additive.toMul v) ^ c.val)
  one_smul v := by
    change Additive.ofMul ((Additive.toMul v) ^ (1 : ZMod r).val) = v
    rw [ZMod.val_one, pow_one, ofMul_toMul]
  mul_smul a b v := by
    change Additive.ofMul ((Additive.toMul v) ^ (a * b).val) =
      Additive.ofMul (((Additive.toMul v) ^ b.val) ^ a.val)
    rw [← pow_mul, mul_comm b.val a.val, ZMod.val_mul]
    congr 1; conv_rhs => rw [← Nat.div_add_mod (a.val * b.val) r]
    rw [pow_add, pow_mul, hVexp, one_pow, one_mul]
  smul_zero a := by change Additive.ofMul ((1 : V) ^ a.val) = Additive.ofMul 1; rw [one_pow]
  smul_add a u v := by
    change Additive.ofMul ((Additive.toMul u * Additive.toMul v) ^ a.val) =
      Additive.ofMul ((Additive.toMul u) ^ a.val * (Additive.toMul v) ^ a.val)
    rw [mul_pow]
  add_smul a b v := by
    change Additive.ofMul ((Additive.toMul v) ^ (a + b).val) =
      Additive.ofMul ((Additive.toMul v) ^ a.val * (Additive.toMul v) ^ b.val)
    rw [← pow_add, ZMod.val_add]
    congr 1; conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) r]
    rw [pow_add, pow_mul, hVexp, one_pow, one_mul]
  zero_smul v := by change Additive.ofMul ((Additive.toMul v) ^ (0 : ZMod r).val) = Additive.ofMul 1; simp

private lemma prime_dvd_choose_split {r k : ℕ} (hr : r.Prime) (hk0 : k ≠ 0) (hkr : k < r) :
    r ∣ r.choose k := by
  have hfac := Nat.choose_mul_factorial_mul_factorial hkr.le
  have hr_dvd_fac : r ∣ r.factorial := Nat.dvd_factorial hr.pos le_rfl
  rw [← hfac] at hr_dvd_fac
  have h1 : ¬ r ∣ k.factorial := fun h => by have := hr.dvd_factorial.mp h; omega
  have h2 : ¬ r ∣ (r - k).factorial := fun h => by have := hr.dvd_factorial.mp h; omega
  exact ((hr.dvd_mul.mp ((hr.dvd_mul.mp hr_dvd_fac).resolve_right h2)).resolve_right h1)

private lemma isCyclic_of_injective_hom_sp {G1 G2 : Type*} [Group G1] [Group G2]
    (hG2 : IsCyclic G2) (f : G1 →* G2) (hf : Function.Injective f) : IsCyclic G1 := by
  haveI : IsCyclic G2 := hG2
  haveI : IsCyclic f.range := inferInstance
  let e : G1 ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf (congr_arg (Subtype.val : f.range → G2) h), f.rangeRestrict_surjective⟩
  exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective

private lemma linearChar_mul_star_sp {G : Type*} [Group G] [Finite G] (μ : LinearChar G) (g : G) :
    μ.toFunC g * starRingEnd ℂ (μ.toFunC g) = 1 := by
  have hfin : IsOfFinOrder (μ g) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨orderOf g, orderOf_pos g, by rw [← map_pow, pow_orderOf_eq_one, map_one]⟩
  have h1 : (μ.toFunC g) ^ orderOf (μ g) = 1 := by
    change ((μ g : ℂˣ) : ℂ) ^ orderOf (μ g) = 1
    rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have hnorm : ‖μ.toFunC g‖ = 1 := by
    have hp : ‖μ.toFunC g‖ ^ orderOf (μ g) = 1 := by rw [← norm_pow, h1, norm_one]
    have hpos : 0 < orderOf (μ g) := orderOf_pos_iff.mpr hfin
    have hnn : 0 ≤ ‖μ.toFunC g‖ := norm_nonneg _
    nlinarith [pow_left_inj₀ hnn zero_le_one hpos.ne' |>.mp (hp.trans (one_pow _).symm)]
  have hsq : μ.toFunC g * starRingEnd ℂ (μ.toFunC g) = ((‖μ.toFunC g‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, hnorm]; norm_num

private lemma isIrredChar_of_mem_charRing_of_norm_one_sp {G : Type*} [Group G] [Finite G]
    {χ : G → ℂ} (hχ : χ ∈ charRing G) (hnorm : charInner χ χ = 1) (hpos : 0 < (χ 1).re) :
    IsIrredChar G χ := by
  -- Express χ as a ℤ-linear combination of irreducible characters; ⟨χ, χ⟩ = ∑ c_i^2 = 1 forces χ = ±χ_i, and (χ 1).re > 0 forces +χ_i!
  rw [charRing_eq_closure_isIrredChar] at hχ
  have hex : ∃ (S : Finset (G → ℂ)) (c : (G → ℂ) → ℤ),
      (∀ φ ∈ S, IsIrredChar G φ) ∧ χ = ∑ φ ∈ S, (c φ : ℂ) • φ := by
    clear hnorm hpos
    induction hχ using AddSubgroup.closure_induction with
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
  rcases hex with ⟨S, c, hS, hχ_eq⟩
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
        by_cases heq : ψ = φ
        · subst heq; simp
        · rw [if_neg (Ne.symm heq), if_neg heq, mul_zero]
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
      have : 1 ≤ c φ₀ ∨ c φ₀ ≤ -1 := by omega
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
    -- (φ₀ 1).re > 0 for every irreducible character φ₀!
    have hφ_pos : 0 < (φ₀ 1).re := by
      rcases hS φ₀ hφ₀ with ⟨n, ρ, hρ_irr, hρ_eq⟩
      have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
        subst h0
        have hbt : (⊥ : Subrepresentation ρ) = ⊤ :=
          le_antisymm bot_le (fun x _ => by rw [Subsingleton.elim x 0]; exact (⊥ : Subrepresentation ρ).toSubmodule.zero_mem)
        exact hρ_irr.bot_ne_top hbt
      have h1 : φ₀ 1 = (n : ℂ) := by
        rw [congr_fun hρ_eq 1]; unfold Representation.character
        rw [map_one, LinearMap.trace_one, Module.finrank_fin_fun]
      rw [h1]; exact_mod_cast hn
    have hχ1 : (χ 1).re = -(φ₀ 1).re := by rw [hχ_single, hm1]; simp
    linarith

/-- Frattini non-generator property: for any finite group `G` and `K ≤ G`, if `frattini G ⊔ K = ⊤`,
then `K = ⊤`. -/
lemma eq_top_of_frattini_sup_eq_top {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (hsup : frattini G ⊔ K = ⊤) : K = ⊤ := by
  by_contra hne
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let S : Finset (Subgroup G) := Finset.univ.filter (fun H : Subgroup G => K ≤ H ∧ H ≠ ⊤)
  have hSne : S.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hne⟩⟩
  obtain ⟨M, hM_in, hM_max⟩ := S.exists_maximal hSne
  have hM_mem := Finset.mem_filter.mp hM_in
  have hM_coat : IsCoatom M := ⟨hM_mem.2.2, fun L hlt => by
    by_contra hL; exact hlt.not_ge (hM_max (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_mem.2.1.trans hlt.le, hL⟩) hlt.le)⟩
  have hF_le : frattini G ≤ M := by unfold frattini; exact iInf₂_le M hM_coat
  have htop_le : (⊤ : Subgroup G) ≤ M := hsup ▸ sup_le hF_le hM_mem.2.1
  exact hM_mem.2.2 (eq_top_iff.mpr htop_le)

/-- Frattini argument: if `N ◁ G` and `P ∈ Syl_p(N)`, then `N ⊔ N_G(P) = ⊤`. -/
lemma frattini_argument {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (N : Subgroup G) [N.Normal] (P : Sylow p N) :
    N ⊔ Subgroup.normalizer ((P : Subgroup N).map N.subtype : Set G) = ⊤ := by
  rw [eq_top_iff]; intro g _
  -- Conjugate P by g inside N; since P and P^g are Sylow p-subgroups of N, ∃ n ∈ N with n • P = P^g!
  let αg : MulAut N :=
    { toFun := fun x => ⟨g * x.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 g⟩
      invFun := fun x => ⟨g⁻¹ * x.1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g⟩
      left_inv := fun _ => Subtype.ext (by group)
      right_inv := fun _ => Subtype.ext (by group)
      map_mul' := fun x y => Subtype.ext (by
        change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group) }
  have hPg_p : IsPGroup p ((P : Subgroup N).map αg.toMonoidHom) := P.isPGroup'.map αg.toMonoidHom
  obtain ⟨Pg, hPg_le⟩ := hPg_p.exists_le_sylow
  have hPg_eq : (Pg : Subgroup N) = (P : Subgroup N).map αg.toMonoidHom :=
    (Subgroup.eq_of_le_of_card_ge hPg_le (by
      rw [Nat.card_congr ((P : Subgroup N).equivMapOfInjective αg.toMonoidHom αg.injective).toEquiv.symm,
        Pg.card_eq_multiplicity, P.card_eq_multiplicity])).symm
  obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N P Pg
  have hng_norm : n.1⁻¹ * g ∈ Subgroup.normalizer ((P : Subgroup N).map N.subtype : Set G) := by
    rw [Subgroup.mem_normalizer_iff]; intro x
    have hconj_eq : ∀ y : N, (n.1⁻¹ * g) * y.1 * (n.1⁻¹ * g)⁻¹ = (n⁻¹ * αg y * n).1 := fun y => by
      change (n.1⁻¹ * g) * y.1 * (n.1⁻¹ * g)⁻¹ = n.1⁻¹ * (g * y.1 * g⁻¹) * n.1; group
    constructor
    · rintro ⟨y, hyP, rfl⟩
      have h1 : αg y ∈ (Pg : Subgroup N) := hPg_eq.symm ▸ ⟨y, hyP, rfl⟩
      rw [← hn, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h1
      rcases h1 with ⟨z, hzP, hzn⟩
      have hz_eq : n⁻¹ * αg y * n = z := by
        have : n * z * n⁻¹ = αg y := hzn
        rw [← this]; group
      refine ⟨z, hzP, ?_⟩
      change z.1 = (n.1⁻¹ * g) * y.1 * (n.1⁻¹ * g)⁻¹
      rw [hconj_eq y, hz_eq]
    · intro hx
      rcases hx with ⟨z, hzP, hzx⟩
      have hnz : n * z * n⁻¹ ∈ (P : Subgroup N).map αg.toMonoidHom := by
        rw [← hPg_eq, ← hn, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨z, hzP, rfl⟩
      rcases hnz with ⟨y, hyP, hyn⟩
      have hyn' : αg y = n * z * n⁻¹ := hyn
      have hx_eq : x = y.1 := by
        have h1 : (n.1⁻¹ * g) * y.1 * (n.1⁻¹ * g)⁻¹ = z.1 := by
          rw [hconj_eq y, hyn']; change n.1⁻¹ * (n.1 * z.1 * n.1⁻¹) * n.1 = z.1; group
        have h2 : (n.1⁻¹ * g) * x * (n.1⁻¹ * g)⁻¹ = (n.1⁻¹ * g) * y.1 * (n.1⁻¹ * g)⁻¹ := hzx.symm.trans h1.symm
        calc x = (n.1⁻¹ * g)⁻¹ * ((n.1⁻¹ * g) * x * (n.1⁻¹ * g)⁻¹) * (n.1⁻¹ * g) := by group
          _ = (n.1⁻¹ * g)⁻¹ * ((n.1⁻¹ * g) * y.1 * (n.1⁻¹ * g)⁻¹) * (n.1⁻¹ * g) := by rw [h2]
          _ = y.1 := by group
      exact ⟨y, hyP, hx_eq.symm⟩
  have hg_eq : g = n.1 * (n.1⁻¹ * g) := by group
  rw [hg_eq]
  exact Subgroup.mul_mem_sup n.2 hng_norm

/-- The Frattini subgroup `Φ(G)` of any finite group `G` is nilpotent. -/
lemma isNilpotent_frattini {G : Type*} [Group G] [Finite G] :
    Group.IsNilpotent (frattini G) := by
  -- Every Sylow p-subgroup of Φ(G) is normal in Φ(G) by Frattini argument + non-generator property!
  refine (Group.isNilpotent_of_finite_tfae.out 1 4 rfl rfl).mpr fun p hp P => ?_
  have hsup := frattini_argument (frattini G) P
  have hnorm_top : Subgroup.normalizer ((P : Subgroup (frattini G)).map (frattini G).subtype : Set G) = ⊤ :=
    eq_top_of_frattini_sup_eq_top _ hsup
  constructor; intro x hx y
  have hmem : y.1 * x.1 * y.1⁻¹ ∈ (P : Subgroup (frattini G)).map (frattini G).subtype := by
    have hyN : y.1 ∈ Subgroup.normalizer ((P : Subgroup (frattini G)).map (frattini G).subtype : Set G) :=
      hnorm_top.symm ▸ Subgroup.mem_top y.1
    exact (Subgroup.mem_normalizer_iff.mp hyN x.1).mp ⟨x, hx, rfl⟩
  rcases hmem with ⟨z, hz, hzx⟩
  have : y * x * y⁻¹ = z := Subtype.ext hzx.symm
  rwa [this]

/-- `frattini (G ⧸ frattini G) = ⊥` for any finite group `G`. -/
lemma frattini_quotient_frattini_bot {G : Type*} [Group G] [Finite G] :
    frattini (G ⧸ frattini G) = ⊥ := by
  rw [eq_bot_iff]; intro y hy
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  apply Subgroup.mem_bot.mpr; apply (QuotientGroup.eq_one_iff g).mpr
  -- Show g ∈ M for every maximal subgroup M of G!
  change g ∈ ⨅ (M : Subgroup G) (_ : IsCoatom M), M
  refine Subgroup.mem_iInf.mpr fun M => Subgroup.mem_iInf.mpr fun hM => ?_
  have hF_le_M : frattini G ≤ M := by unfold frattini; exact iInf₂_le M hM
  let Mbar : Subgroup (G ⧸ frattini G) := M.map (QuotientGroup.mk' (frattini G))
  have hMbar_coat : IsCoatom Mbar := by
    refine ⟨fun htop => hM.1 (eq_top_iff.mpr fun x _ => ?_), fun K hlt => ?_⟩
    · have hx : (QuotientGroup.mk x : G ⧸ frattini G) ∈ Mbar := htop.symm ▸ Subgroup.mem_top _
      rcases hx with ⟨m, hm, hmx⟩
      have hdiff : m⁻¹ * x ∈ frattini G := (QuotientGroup.eq_one_iff _).mp (by
        change (QuotientGroup.mk' (frattini G)) (m⁻¹ * x) = 1
        change (QuotientGroup.mk' (frattini G)) m = (QuotientGroup.mk' (frattini G)) x at hmx
        rw [map_mul, map_inv, hmx, inv_mul_cancel])
      have : x = m * (m⁻¹ * x) := by group
      rw [this]; exact M.mul_mem hm (hF_le_M hdiff)
    · let K' := K.comap (QuotientGroup.mk' (frattini G))
      have hM_lt_K' : M < K' := lt_of_le_of_ne (fun m hm => hlt.le ⟨m, hm, rfl⟩) (fun heq => hlt.ne (le_antisymm hlt.le (by
        intro z hz; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
        have hxM : x ∈ M := heq ▸ hz; exact ⟨x, hxM, rfl⟩)))
      have hK'_top : K' = ⊤ := hM.2 K' hM_lt_K'
      exact eq_top_iff.mpr fun z _ => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
        have hxK' : x ∈ K' := hK'_top.symm ▸ Subgroup.mem_top x
        exact hxK'
  have hy' : QuotientGroup.mk g ∈ ⨅ (M : Subgroup (G ⧸ frattini G)) (_ : IsCoatom M), M := hy
  have hg_in_Mbar : QuotientGroup.mk g ∈ Mbar := (Subgroup.mem_iInf.mp ((Subgroup.mem_iInf.mp hy') Mbar)) hMbar_coat
  rcases hg_in_Mbar with ⟨m, hm, hmg⟩
  have hdiff : m⁻¹ * g ∈ frattini G := (QuotientGroup.eq_one_iff _).mp (by
    change (QuotientGroup.mk' (frattini G)) (m⁻¹ * g) = 1
    change (QuotientGroup.mk' (frattini G)) m = (QuotientGroup.mk' (frattini G)) g at hmg
    rw [map_mul, map_inv, hmg, inv_mul_cancel])
  have : g = m * (m⁻¹ * g) := by group
  rw [this]; exact M.mul_mem hm (hF_le_M hdiff)

/-- **Step 1 (Universal split inertia obstruction)**: if `G = V ⋊ H` has `HasPropertyR G` with
minimal normal elementary abelian `r`-subgroup `V` (`V ⊓ H = ⊥`, `V ⊔ H = ⊤`), then every Sylow
`r`-subgroup `Q` of `H` is cyclic. -/
private lemma split_sylow_cyclic {G : Type*} [Group G] [Finite G]
    {r : ℕ} (hr : r.Prime) (hR : HasPropertyR G)
    (V H : Subgroup G) [V.Normal] (hVne : V ≠ ⊥) (hVp : IsPGroup r V) (hVab : IsMulCommutative V)
    (hVexp : ∀ v : V, v ^ r = 1) (hdisj : V ⊓ H = ⊥) (hsup : V ⊔ H = ⊤)
    (Q : Sylow r H) : IsCyclic Q := by
  haveI : Fact r.Prime := ⟨hr⟩
  have hr_dvd_G : r ∣ Nat.card G := by
    obtain ⟨k, hk⟩ := hVp.exists_card_eq
    have hk_pos : 1 ≤ k := by
      by_contra h0; push Not at h0
      have : k = 0 := by omega
      rw [this, pow_zero] at hk; exact hVne (Subgroup.card_eq_one.mp hk)
    exact dvd_trans (by rw [hk]; exact dvd_pow_self r (by omega)) (Subgroup.card_subgroup_dvd_card V)
  have hloc : HasLocalPropertyR G r := (lem_2_1_basics_proved.2.2.mp hR) r hr hr_dvd_G
  -- Unique decomposition g = v * h for g ∈ G (since V ◁ G, V ⊓ H = ⊥, V ⊔ H = ⊤)!
  have hdecomp : ∀ g : G, ∃! p : V × H, g = p.1.1 * p.2.1 := fun g => by
    have hVH : g ∈ V ⊔ H := hsup.symm ▸ Subgroup.mem_top g
    rw [← SetLike.mem_coe, Subgroup.normal_mul V H] at hVH
    rcases hVH with ⟨v, hv, h, hh, hvh⟩
    change v * h = g at hvh; subst hvh
    refine ⟨(⟨v, hv⟩, ⟨h, hh⟩), rfl, ?_⟩
    rintro ⟨⟨v', hv'⟩, ⟨h', hh'⟩⟩ heq
    have h1 : v'⁻¹ * v = h' * h⁻¹ := by calc v'⁻¹ * v = v'⁻¹ * (v * h) * h⁻¹ := by group
      _ = v'⁻¹ * (v' * h') * h⁻¹ := by rw [heq]
      _ = h' * h⁻¹ := by group
    have hmem : v'⁻¹ * v ∈ V ⊓ H := ⟨V.mul_mem (V.inv_mem hv') hv, h1 ▸ H.mul_mem hh' (H.inv_mem hh)⟩
    rw [hdisj, Subgroup.mem_bot] at hmem
    have hv_eq : v' = v := eq_of_inv_mul_eq_one hmem
    have hh_eq : h' = h := eq_of_mul_inv_eq_one (h1.symm.trans hmem)
    exact Prod.ext (Subtype.ext hv_eq) (Subtype.ext hh_eq)
  -- Q acts on LinearChar V (size |V| = r^d), fixing 1, so Q fixes some nontrivial θ : LinearChar V!
  letI : CommGroup V := { (inferInstance : Group V) with mul_comm := hVab.is_comm.comm }
  have hdual_card : Nat.card (LinearChar V) = Nat.card V :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity V ℂ
  have hfinite_LC : Finite (LinearChar V) := Nat.finite_of_card_ne_zero (by rw [hdual_card]; exact Nat.card_pos.ne')
  have hr_dvd_LC : r ∣ Nat.card (LinearChar V) := by
    rw [hdual_card]; obtain ⟨k, hk⟩ := hVp.exists_card_eq
    have hk_pos : 1 ≤ k := by by_contra h0; push Not at h0; have : k = 0 := (by omega); rw [this, pow_zero] at hk; exact hVne (Subgroup.card_eq_one.mp hk)
    rw [hk]; exact dvd_pow_self r (by omega)
  let actQ : MulAction Q (LinearChar V) :=
    { smul := fun q μ =>
        { toFun := fun v => μ ⟨q.1.1⁻¹ * v.1 * q.1.1, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v.1 v.2 q.1.1⟩
          map_one' := by
            have : (⟨q.1.1⁻¹ * (1 : V).1 * q.1.1, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance (1 : V).1 (1 : V).2 q.1.1⟩ : V) = 1 := Subtype.ext (by simp)
            exact (congr_arg μ this).trans (map_one μ)
          map_mul' := fun a b => by
            rw [← map_mul]; congr 1; apply Subtype.ext
            change q.1.1⁻¹ * (a.1 * b.1) * q.1.1 = (q.1.1⁻¹ * a.1 * q.1.1) * (q.1.1⁻¹ * b.1 * q.1.1); group }
      one_smul := fun μ => by
        apply MonoidHom.ext; intro v
        change μ ⟨1⁻¹ * v.1 * 1, _⟩ = μ v
        apply congr_arg μ; apply Subtype.ext; group
      mul_smul := fun a b μ => by
        apply MonoidHom.ext; intro v
        apply congr_arg μ; apply Subtype.ext
        change (a.1.1 * b.1.1)⁻¹ * v.1 * (a.1.1 * b.1.1) = b.1.1⁻¹ * (a.1.1⁻¹ * v.1 * a.1.1) * b.1.1; group }
  have h1_fix : (1 : LinearChar V) ∈ MulAction.fixedPoints Q (LinearChar V) := fun _ => by apply MonoidHom.ext; intro v; rfl
  obtain ⟨θ, hθ_fix, hθ_ne1⟩ := Q.isPGroup'.exists_fixed_point_of_prime_dvd_card_of_fixed_point (LinearChar V) hr_dvd_LC h1_fix
  -- Let J := inertia group of θ.toFunC in G; extend θ linearly to θ̃ : LinearChar J via θ̃(v * h) := θ(v)!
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
    have hc : v * x.1 = x.1 * v := congr_arg Subtype.val ((IsMulCommutative.is_comm (M := V)).comm ⟨v, hv⟩ x)
    calc v⁻¹ * x.1 * v = v⁻¹ * (x.1 * v) := by group
      _ = v⁻¹ * (v * x.1) := by rw [← hc]
      _ = x.1 := by group
  have hQ_le_J : ∀ q : Q, q.1.1 ∈ J := fun q x => by
    have h1 := DFunLike.congr_fun (hθ_fix q) x
    exact congr_arg Units.val h1
  let θ_ext : LinearChar J :=
    { toFun := fun j => θ (hdecomp j.1).choose.1
      map_one' := by
        have h1 : (hdecomp 1).choose = (1, 1) := ((hdecomp 1).choose_spec.2 (1, 1) (by simp)).symm
        change θ (hdecomp 1).choose.1 = 1; rw [h1]; exact map_one θ
      map_mul' := fun j₁ j₂ => by
        set p1 := (hdecomp j₁.1).choose; set p2 := (hdecomp j₂.1).choose
        have hj1 : j₁.1 = p1.1.1 * p1.2.1 := (hdecomp j₁.1).choose_spec.1
        have hj2 : j₂.1 = p2.1.1 * p2.2.1 := (hdecomp j₂.1).choose_spec.1
        -- j₁ * j₂ = (p1.1 * (p1.2 * p2.1 * p1.2⁻¹)) * (p1.2 * p2.2)!
        let v_prod : V := p1.1 * ⟨p1.2.1 * p2.1.1 * p1.2.1⁻¹, Subgroup.Normal.conj_mem inferInstance p2.1.1 p2.1.2 p1.2.1⟩
        let h_prod : H := p1.2 * p2.2
        have hprod_eq : (j₁ * j₂).1 = v_prod.1 * h_prod.1 := by
          change j₁.1 * j₂.1 = _; rw [hj1, hj2]; dsimp only [v_prod, h_prod]; simp only [Subgroup.coe_mul]; group
        have hch : (hdecomp (j₁ * j₂).1).choose = (v_prod, h_prod) :=
          ((hdecomp (j₁ * j₂).1).choose_spec.2 (v_prod, h_prod) hprod_eq).symm
        change θ (hdecomp (j₁ * j₂).1).choose.1 = θ p1.1 * θ p2.1
        rw [hch]; dsimp only [v_prod]; rw [map_mul]
        congr 1
        -- Since p1.2 = p1.1⁻¹ * j₁ ∈ J, p1.2 fixes θ!
        have hp12_J : p1.2.1 ∈ J := by
          have : p1.2.1 = p1.1.1⁻¹ * j₁.1 := by rw [hj1]; group
          rw [this]; exact J.mul_mem (J.inv_mem (hV_le_J p1.1.2)) j₁.2
        have hfix := hp12_J ⟨p1.2.1 * p2.1.1 * p1.2.1⁻¹, Subgroup.Normal.conj_mem inferInstance p2.1.1 p2.1.2 p1.2.1⟩
        have hsimp : (⟨p1.2.1⁻¹ * (p1.2.1 * p2.1.1 * p1.2.1⁻¹) * p1.2.1,
            by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance _ (Subgroup.Normal.conj_mem inferInstance p2.1.1 p2.1.2 p1.2.1) p1.2.1⟩ : V) = p2.1 :=
          Subtype.ext (by group)
        rw [hsimp] at hfix
        exact Units.ext hfix.symm }
  have hθ_ext_on_V : ∀ v : V, θ_ext ⟨v.1, hV_le_J v.2⟩ = θ v := fun v => by
    have h1 : (hdecomp v.1).choose = (v, 1) := ((hdecomp v.1).choose_spec.2 (v, 1) (by simp)).symm
    change θ (hdecomp v.1).choose.1 = θ v; rw [h1]
  -- Clifford theorem: χ := indChar J θ_ext.toFunC is IRREDUCIBLE and ⟨Ind_V^G(θ), χ⟩_G = 1!
  let χ : G → ℂ := indChar J θ_ext.toFunC
  have hχ_in : χ ∈ charRing G := indChar_mem_charRing J (linearChar_mem_charRing θ_ext)
  have hχ_norm : charInner χ χ = 1 := by
    rw [charInner_indChar_left J θ_ext.toFunC (charRing_conj hχ_in)]
    let _ : Fintype G := Fintype.ofFinite G
    let _ : Fintype J := Fintype.ofFinite J
    let _ : Fintype V := Fintype.ofFinite V
    unfold charInner resChar χ indChar
    simp only [Subgroup.coe_inv]
    rw [Finset.mul_sum]
    have hswap : ∑ j : J, (Nat.card J : ℂ)⁻¹ * (θ_ext.toFunC j * ((Nat.card J : ℂ)⁻¹ *
        ∑ g : G, if h : g⁻¹ * j.1⁻¹ * g ∈ J then θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, h⟩ else 0)) =
        (Nat.card J : ℂ)⁻¹ * ∑ g : G, (Nat.card J : ℂ)⁻¹ * ∑ j : J,
          if h : g⁻¹ * j.1⁻¹ * g ∈ J then θ_ext.toFunC j * θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, h⟩ else 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hgoal_eq : (∑ j : J, (Nat.card J : ℂ)⁻¹ * (θ_ext.toFunC j * ((Nat.card J : ℂ)⁻¹ *
        ∑ g : G, if h : g⁻¹ * j.1⁻¹ * g ∈ J then θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, h⟩ else 0))) = 1 := by
      rw [hswap]
      have hterm : ∀ g : G, (Nat.card J : ℂ)⁻¹ * ∑ j : J,
          (if h : g⁻¹ * j.1⁻¹ * g ∈ J then θ_ext.toFunC j * θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, h⟩ else 0) =
          if g ∈ J then 1 else 0 := fun g => by
        by_cases hg : g ∈ J
        · rw [if_pos hg]
          have hall : ∀ j : J, g⁻¹ * j.1⁻¹ * g ∈ J := fun j => J.mul_mem (J.mul_mem (J.inv_mem hg) (J.inv_mem j.2)) hg
          have hval : ∀ j : J, θ_ext.toFunC j * θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, hall j⟩ = 1 := fun j => by
            have hconj : θ_ext ⟨g⁻¹ * j.1⁻¹ * g, hall j⟩ = (θ_ext j)⁻¹ := by
              have : (⟨g⁻¹ * j.1⁻¹ * g, hall j⟩ : J) = ⟨g, hg⟩⁻¹ * j⁻¹ * ⟨g, hg⟩ := Subtype.ext rfl
              rw [this, map_mul, map_mul, map_inv, map_inv, mul_comm (θ_ext ⟨g, hg⟩)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
            change (θ_ext j : ℂ) * (θ_ext ⟨g⁻¹ * j.1⁻¹ * g, hall j⟩ : ℂ) = 1
            rw [hconj]; exact Units.mul_inv (θ_ext j)
          have hsum : ∑ j : J, (if h : g⁻¹ * j.1⁻¹ * g ∈ J then θ_ext.toFunC j * θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, h⟩ else 0) =
              (Nat.card J : ℂ) := by
            trans ∑ _j : J, (1 : ℂ)
            · refine Finset.sum_congr rfl fun j _ => by rw [dif_pos (hall j), hval j]
            · rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
          rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
        · rw [if_neg hg]
          have hex_v0 : ∃ v0 : V, θ_ext.toFunC ⟨v0.1, hV_le_J v0.2⟩ *
              θ_ext.toFunC ⟨g⁻¹ * v0.1⁻¹ * g, hV_le_J (by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v0.1⁻¹ (V.inv_mem v0.2) g)⟩ ≠ 1 := by
            by_contra hall; push Not at hall
            apply hg; intro x
            have h1 := hall x
            have hinv : (⟨g⁻¹ * x.1⁻¹ * g, hV_le_J (by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1⁻¹ (V.inv_mem x.2) g)⟩ : J) =
                ⟨g⁻¹ * x.1 * g, hV_le_J (by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g)⟩⁻¹ :=
              Subtype.ext (by change g⁻¹ * x.1⁻¹ * g = (g⁻¹ * x.1 * g)⁻¹; group)
            rw [hinv] at h1
            have h2 : θ_ext ⟨x.1, hV_le_J x.2⟩ * (θ_ext ⟨g⁻¹ * x.1 * g, hV_le_J (by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g)⟩)⁻¹ = 1 :=
              Units.ext (by simpa [LinearChar.toFunC] using h1)
            have h3 : θ_ext ⟨g⁻¹ * x.1 * g, hV_le_J (by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g)⟩ = θ_ext ⟨x.1, hV_le_J x.2⟩ :=
              (eq_of_mul_inv_eq_one h2).symm
            have h4 := congr_arg Units.val h3
            rw [hθ_ext_on_V ⟨g⁻¹ * x.1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance x.1 x.2 g⟩, hθ_ext_on_V x] at h4
            exact h4
          obtain ⟨v0, hv0_ne1⟩ := hex_v0
          set c := θ_ext.toFunC ⟨v0.1, hV_le_J v0.2⟩ *
            θ_ext.toFunC ⟨g⁻¹ * v0.1⁻¹ * g, hV_le_J (by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v0.1⁻¹ (V.inv_mem v0.2) g)⟩
          set S_sum := ∑ j : J, (if h : g⁻¹ * j.1⁻¹ * g ∈ J then θ_ext.toFunC j * θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, h⟩ else 0)
          have hscale : c * S_sum = S_sum := by
            dsimp only [S_sum]; rw [Finset.mul_sum]
            let eJ : J ≃ J := Equiv.mulLeft ⟨v0.1, hV_le_J v0.2⟩
            trans ∑ j : J, (if h : g⁻¹ * (eJ j).1⁻¹ * g ∈ J then θ_ext.toFunC (eJ j) * θ_ext.toFunC ⟨g⁻¹ * (eJ j).1⁻¹ * g, h⟩ else 0)
            · refine Finset.sum_congr rfl fun j _ => ?_
              have hiff : g⁻¹ * (v0.1 * j.1)⁻¹ * g ∈ J ↔ g⁻¹ * j.1⁻¹ * g ∈ J := by
                have hconj : g⁻¹ * (v0.1 * j.1)⁻¹ * g = (g⁻¹ * j.1⁻¹ * g) * (g⁻¹ * v0.1⁻¹ * g) := by group
                rw [hconj]
                have hgv : g⁻¹ * v0.1⁻¹ * g ∈ J := hV_le_J (by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v0.1⁻¹ (V.inv_mem v0.2) g)
                exact ⟨fun h => by have := J.mul_mem h (J.inv_mem hgv); simpa [mul_assoc] using this, fun h => J.mul_mem h hgv⟩
              by_cases hj : g⁻¹ * j.1⁻¹ * g ∈ J
              · have hj' : g⁻¹ * (v0.1 * j.1)⁻¹ * g ∈ J := hiff.mpr hj
                change c * (if h : g⁻¹ * j.1⁻¹ * g ∈ J then _ else 0) =
                  if h : g⁻¹ * (v0.1 * j.1)⁻¹ * g ∈ J then _ else 0
                rw [dif_pos hj, dif_pos hj']
                have h2 : (⟨g⁻¹ * (v0.1 * j.1)⁻¹ * g, hj'⟩ : J) =
                    ⟨g⁻¹ * j.1⁻¹ * g, hj⟩ * ⟨g⁻¹ * v0.1⁻¹ * g, hV_le_J (by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v0.1⁻¹ (V.inv_mem v0.2) g)⟩ :=
                  Subtype.ext (by change g⁻¹ * (v0.1 * j.1)⁻¹ * g = (g⁻¹ * j.1⁻¹ * g) * (g⁻¹ * v0.1⁻¹ * g); group)
                change c * (θ_ext.toFunC j * θ_ext.toFunC ⟨g⁻¹ * j.1⁻¹ * g, hj⟩) =
                  θ_ext.toFunC ((⟨v0.1, hV_le_J v0.2⟩ : J) * j) * θ_ext.toFunC ⟨g⁻¹ * (v0.1 * j.1)⁻¹ * g, hj'⟩
                rw [h2]; simp only [LinearChar.toFunC, map_mul, Units.val_mul, c]; ring
              · have hj' : ¬ g⁻¹ * (v0.1 * j.1)⁻¹ * g ∈ J := fun h => hj (hiff.mp h)
                change c * (if h : g⁻¹ * j.1⁻¹ * g ∈ J then _ else 0) =
                  if h : g⁻¹ * (v0.1 * j.1)⁻¹ * g ∈ J then _ else 0
                rw [dif_neg hj, dif_neg hj', mul_zero]
            · exact Fintype.sum_equiv eJ _ _ (fun _ => rfl)
          have hS0 : S_sum = 0 := (mul_eq_zero.mp (by linear_combination hscale : (c - 1) * S_sum = 0)).resolve_left (sub_ne_zero.mpr hv0_ne1)
          rw [hS0, mul_zero]
      simp_rw [hterm]
      have hsumJ : ∑ g : G, (if g ∈ J then (1 : ℂ) else 0) = (Nat.card J : ℂ) := by
        rw [Finset.sum_boole, Nat.card_eq_fintype_card]; congr 1
        rw [← Fintype.card_subtype]
      rw [hsumJ, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
    exact hgoal_eq
  have hχ_pos : 0 < (χ 1).re := by
    let _ : Fintype G := Fintype.ofFinite G
    unfold χ indChar
    have hall : ∀ g : G, g⁻¹ * 1 * g ∈ J := fun g => by rw [mul_one, inv_mul_cancel]; exact J.one_mem
    have h1 : ∀ g : G, θ_ext.toFunC ⟨g⁻¹ * 1 * g, hall g⟩ = 1 := fun g => by
      have : (⟨g⁻¹ * 1 * g, hall g⟩ : J) = 1 := Subtype.ext (by change g⁻¹ * 1 * g = 1; group)
      rw [this]; simp [LinearChar.toFunC]
    have hval : (Nat.card J : ℂ)⁻¹ * ∑ g : G, (if h : g⁻¹ * 1 * g ∈ J then θ_ext.toFunC ⟨g⁻¹ * 1 * g, h⟩ else 0) =
        ((Nat.card G : ℂ) / (Nat.card J : ℂ)) := by
      trans (Nat.card J : ℂ)⁻¹ * ∑ _g : G, (1 : ℂ)
      · congr 1; refine Finset.sum_congr rfl fun g _ => by rw [dif_pos (hall g), h1 g]
      · rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one, div_eq_inv_mul]
    rw [hval]
    have hre : ((Nat.card G : ℂ) / (Nat.card J : ℂ)).re = (Nat.card G : ℝ) / (Nat.card J : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre]; exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
  have hχ_irr : IsIrredChar G χ := isIrredChar_of_mem_charRing_of_norm_one_sp hχ_in hχ_norm hχ_pos
  have hmult1 : charInner (indChar V θ.toFunC) χ = (1 : ℤ) := by
    rw [charInner_indChar_left V θ.toFunC (charRing_conj hχ_in)]
    let _ : Fintype G := Fintype.ofFinite G
    let _ : Fintype V := Fintype.ofFinite V
    unfold charInner resChar χ indChar
    simp only [Finset.mul_sum, Subgroup.coe_inv]
    rw [Finset.sum_comm]
    have hswap : ∑ g : G, ∑ v : V, (Nat.card V : ℂ)⁻¹ * (θ.toFunC v *
        ((Nat.card J : ℂ)⁻¹ * (if h : g⁻¹ * v.1⁻¹ * g ∈ J then θ_ext.toFunC ⟨g⁻¹ * v.1⁻¹ * g, h⟩ else 0))) =
        (Nat.card J : ℂ)⁻¹ * ∑ g : G, (Nat.card V : ℂ)⁻¹ * ∑ v : V,
          θ.toFunC v * θ.toFunC ⟨g⁻¹ * v.1⁻¹ * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v.1⁻¹ (V.inv_mem v.2) g⟩ := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      refine Finset.sum_congr rfl fun v _ => ?_
      have hgvV : g⁻¹ * v.1⁻¹ * g ∈ V := by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v.1⁻¹ (V.inv_mem v.2) g
      have hgvJ : g⁻¹ * v.1⁻¹ * g ∈ J := hV_le_J hgvV
      rw [dif_pos hgvJ]; simp only [LinearChar.toFunC]
      rw [hθ_ext_on_V ⟨g⁻¹ * v.1⁻¹ * g, hgvV⟩]; ring
    have hgoal_eq : (∑ g : G, ∑ v : V, (Nat.card V : ℂ)⁻¹ * (θ.toFunC v *
        ((Nat.card J : ℂ)⁻¹ * (if h : g⁻¹ * v.1⁻¹ * g ∈ J then θ_ext.toFunC ⟨g⁻¹ * v.1⁻¹ * g, h⟩ else 0)))) = (1 : ℤ) := by
      rw [hswap]
      have hterm : ∀ g : G, (Nat.card V : ℂ)⁻¹ * ∑ v : V,
          θ.toFunC v * θ.toFunC ⟨g⁻¹ * v.1⁻¹ * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v.1⁻¹ (V.inv_mem v.2) g⟩ =
          if g ∈ J then 1 else 0 := fun g => by
        let θg : LinearChar V :=
          { toFun := fun v => θ ⟨g⁻¹ * v.1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v.1 v.2 g⟩
            map_one' := by
              have : (⟨g⁻¹ * (1 : V).1 * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance (1 : V).1 (1 : V).2 g⟩ : V) = 1 := Subtype.ext (by simp)
              exact (congr_arg θ this).trans (map_one θ)
            map_mul' := fun a b => by
              rw [← map_mul]; congr 1; apply Subtype.ext
              change g⁻¹ * (a.1 * b.1) * g = (g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g); group }
        have h1 : (Nat.card V : ℂ)⁻¹ * ∑ v : V,
            θ.toFunC v * θ.toFunC ⟨g⁻¹ * v.1⁻¹ * g, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v.1⁻¹ (V.inv_mem v.2) g⟩ =
            charInner θ.toFunC θg.toFunC := rfl
        rw [h1, linearChar_orth θ θg]
        have hiff : θ = θg ↔ g ∈ J := by
          constructor
          · intro heq x; exact (congr_arg Units.val (DFunLike.congr_fun heq x)).symm
          · intro hg; apply MonoidHom.ext; intro v; exact Units.ext (hg v).symm
        by_cases hg : g ∈ J
        · rw [if_pos (hiff.mpr hg), if_pos hg]
        · rw [if_neg (fun h => hg (hiff.mp h)), if_neg hg]
      simp_rw [hterm]
      have hsumJ : ∑ g : G, (if g ∈ J then (1 : ℂ) else 0) = (Nat.card J : ℂ) := by
        rw [Finset.sum_boole, Nat.card_eq_fintype_card]; congr 1; rw [← Fintype.card_subtype]
      rw [hsumJ, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]; norm_num
    convert hgoal_eq
  -- Apply lem_2_4_inertia_proved.2!
  have hθ_ne_triv : θ.toFunC ≠ trivChar V := fun h => hθ_ne1 (by
    apply MonoidHom.ext; intro v; change 1 = θ v
    exact (by simpa [LinearChar.toFunC, trivChar] using congr_fun h v : θ v = 1).symm)
  have h24 := (lem_2_4_inertia_proved r hr hloc V hVne θ.toFunC (linearChar_isIrredChar θ) hθ_ne_triv).2
    ⟨χ, hχ_irr, 1, fun hd => hr.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd)), hmult1⟩
  -- Embed Q into a Sylow r-subgroup of J ⧸ (V.subgroupOf J)!
  let embQ : Q →* (J ⧸ V.subgroupOf J) :=
    { toFun := fun q => QuotientGroup.mk ⟨q.1.1, hQ_le_J q⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hembQ_inj : Function.Injective embQ := by
    rw [injective_iff_map_eq_one]; intro q hq
    have hqV : q.1.1 ∈ V := (QuotientGroup.eq_one_iff (⟨q.1.1, hQ_le_J q⟩ : J)).mp hq
    have hq1 : q.1.1 = 1 := Subgroup.mem_bot.mp (hdisj ▸ ⟨hqV, q.1.2⟩)
    exact Subtype.ext (Subtype.ext hq1)
  have hQ_img_p : IsPGroup r embQ.range := Q.isPGroup'.of_surjective _ embQ.rangeRestrict_surjective
  obtain ⟨Sy, hSy⟩ := hQ_img_p.exists_le_sylow
  have hSy_cyc : IsCyclic Sy := h24 Sy
  exact isCyclic_of_injective_hom_sp hSy_cyc
    ⟨⟨fun q => ⟨embQ q, hSy ⟨q, rfl⟩⟩, rfl⟩, fun _ _ => rfl⟩
    (fun a b h => hembQ_inj (congr_arg Subtype.val h))

set_option maxHeartbeats 1600000 in
/-- **Step 3 (Single Jordan block and transitive `N_H(Q)` via `lem_2_5_poly_nonvanishing_proved`)**:
in a split Rukolaine group `G = V ⋊ H` with odd `r`, minimal normal elementary abelian `V`,
faithful action of `H` on `V`, and nontrivial cyclic `Q ∈ Syl_r(H)`:
(1) `dim_{𝔽_r}(V / [V, Q]) = 1` (hence `dim V ≤ |Q|`), and
(2) `N_H(Q)` acts transitively on the `r - 1` nontrivial order-`r` linear characters of `Q`
    (equivalently, `r - 1 ∣ |N_H(Q) / C_H(Q)|` and `N_H(Q)` scales a generator of `Q / Q^r`
    by all `r - 1` nonzero scalars in `(ZMod r)ˣ`). -/
private lemma split_odd_single_jordan_and_trans {G : Type*} [Group G] [Finite G]
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hR : HasPropertyR G)
    (V H : Subgroup G) [V.Normal] (hVne : V ≠ ⊥) (hVp : IsPGroup r V) (hVab : IsMulCommutative V)
    (hVexp : ∀ v : V, v ^ r = 1) (hdisj : V ⊓ H = ⊥) (hsup : V ⊔ H = ⊤)
    (Q : Sylow r H) (hQ_cyc : IsCyclic Q) (hQ_ne : (Q : Subgroup H) ≠ ⊥) :
    -- Construct the abelian elementary r-quotient V / [V, Q] and Q / Q^r!
    let VQ_comm : Subgroup V := Subgroup.closure {w : V | ∃ (v : V) (q : Q), w.1 = v.1 * q.1.1 * v.1⁻¹ * q.1.1⁻¹}
    haveI : VQ_comm.Normal := Subgroup.normal_of_comm VQ_comm
    Nat.card (V ⧸ VQ_comm) = r ∧
    -- And N_H(Q) acts transitively on nontrivial linear characters of Q of order r!
    (∀ (q0 : Q), (∀ x : Q, x ∈ Subgroup.zpowers q0) →
      ∀ c : (ZMod r)ˣ, ∃ n : Subgroup.normalizer ((Q : Subgroup H) : Set H),
        ∃ m : ℕ, (m : ZMod r) = (c : ZMod r) ∧
          n.1.1 * q0.1.1 * n.1.1⁻¹ = q0.1.1 ^ m) := by
  haveI : Fact r.Prime := ⟨hr⟩
  letI : CommGroup V := { (inferInstance : Group V) with mul_comm := hVab.is_comm.comm }
  let VQ_comm : Subgroup V := Subgroup.closure {w : V | ∃ (v : V) (q : Q), w.1 = v.1 * q.1.1 * v.1⁻¹ * q.1.1⁻¹}
  haveI : VQ_comm.Normal := Subgroup.normal_of_comm VQ_comm
  -- Build P := V ⊔ Q ≤ G (a Sylow r-subgroup of G, since |G| = |V| * |H| and |P| = |V| * |Q|)!
  let QG : Subgroup G := (Q : Subgroup H).map H.subtype
  let PG : Subgroup G := V ⊔ QG
  have hPG_card : Nat.card PG = Nat.card V * Nat.card Q := by
    let f : V × Q → PG := fun p => ⟨p.1.1 * p.2.1.1, PG.mul_mem ((le_sup_left : V ≤ PG) p.1.2) ((le_sup_right : QG ≤ PG) ⟨p.2.1, p.2.2, rfl⟩)⟩
    have hf_inj : Function.Injective f := fun ⟨v₁, q₁⟩ ⟨v₂, q₂⟩ h => by
      have h1 : v₁.1 * q₁.1.1 = v₂.1 * q₂.1.1 := congr_arg Subtype.val h
      have h2 : v₂.1⁻¹ * v₁.1 = q₂.1.1 * q₁.1.1⁻¹ := by calc v₂.1⁻¹ * v₁.1 = v₂.1⁻¹ * (v₁.1 * q₁.1.1) * q₁.1.1⁻¹ := by group
        _ = v₂.1⁻¹ * (v₂.1 * q₂.1.1) * q₁.1.1⁻¹ := by rw [h1]
        _ = q₂.1.1 * q₁.1.1⁻¹ := by group
      have hm : v₂.1⁻¹ * v₁.1 ∈ V ⊓ H := ⟨V.mul_mem (V.inv_mem v₂.2) v₁.2, h2 ▸ H.mul_mem q₂.1.2 (H.inv_mem q₁.1.2)⟩
      rw [hdisj, Subgroup.mem_bot] at hm
      exact Prod.ext (Subtype.ext (eq_of_inv_mul_eq_one hm).symm) (Subtype.ext (Subtype.ext (eq_of_mul_inv_eq_one (h2.symm.trans hm)).symm))
    have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ => by
      rw [show PG = V ⊔ QG from rfl, ← SetLike.mem_coe, Subgroup.normal_mul V QG] at hx
      rcases hx with ⟨v, hv, _, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨(⟨v, hv⟩, ⟨q, hq⟩), Subtype.ext rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_prod]
  have hG_card : Nat.card G = Nat.card V * Nat.card H := by
    let f : V × H → G := fun p => p.1.1 * p.2.1
    have hf_inj : Function.Injective f := fun ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ h => by
      have h1 : v₁.1 * h₁.1 = v₂.1 * h₂.1 := h
      have h2 : v₂.1⁻¹ * v₁.1 = h₂.1 * h₁.1⁻¹ := by calc v₂.1⁻¹ * v₁.1 = v₂.1⁻¹ * (v₁.1 * h₁.1) * h₁.1⁻¹ := by group
        _ = v₂.1⁻¹ * (v₂.1 * h₂.1) * h₁.1⁻¹ := by rw [h1]
        _ = h₂.1 * h₁.1⁻¹ := by group
      have hm : v₂.1⁻¹ * v₁.1 ∈ V ⊓ H := ⟨V.mul_mem (V.inv_mem v₂.2) v₁.2, h2 ▸ H.mul_mem h₂.2 (H.inv_mem h₁.2)⟩
      rw [hdisj, Subgroup.mem_bot] at hm
      exact Prod.ext (Subtype.ext (eq_of_inv_mul_eq_one hm).symm) (Subtype.ext (eq_of_mul_inv_eq_one (h2.symm.trans hm)).symm)
    have hf_surj : Function.Surjective f := fun g => by
      have hg : g ∈ V ⊔ H := hsup.symm ▸ Subgroup.mem_top g
      rw [← SetLike.mem_coe, Subgroup.normal_mul V H] at hg
      rcases hg with ⟨v, hv, h, hh, rfl⟩
      exact ⟨(⟨v, hv⟩, ⟨h, hh⟩), rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_prod]
  have hPG_p : IsPGroup r PG := by
    obtain ⟨a, ha⟩ := hVp.exists_card_eq; obtain ⟨b, hb⟩ := Q.isPGroup'.exists_card_eq
    exact IsPGroup.of_card (n := a + b) (by rw [hPG_card, ha, hb, pow_add])
  have hPG_ppart : Nat.card PG = pPart r (Nat.card G) := by
    rw [hPG_card, hG_card, Q.card_eq_multiplicity]
    obtain ⟨a, ha⟩ := hVp.exists_card_eq
    unfold pPart; rw [ha, Nat.factorization_mul (pow_ne_zero a hr.ne_zero) Nat.card_pos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_pow hr, Finsupp.single_eq_same, pow_add]
  obtain ⟨P, hP_le⟩ := hPG_p.exists_le_sylow
  have hP_eq : (P : Subgroup G) = PG := (Subgroup.eq_of_le_of_card_ge hP_le (by
    rw [P.card_eq_multiplicity, hPG_ppart]; unfold pPart; exact le_rfl)).symm
  -- Unique decomposition in P = V ⋊ Q!
  have hP_decomp : ∀ x : P, ∃! p : V × Q, x.1 = p.1.1 * p.2.1.1 := fun x => by
    have hx : x.1 ∈ V ⊔ QG := show x.1 ∈ PG from hP_eq ▸ x.2
    rw [← SetLike.mem_coe, Subgroup.normal_mul V QG] at hx
    rcases hx with ⟨v, hv, _, ⟨q, hq, rfl⟩, hxeq⟩
    change v * q.1 = x.1 at hxeq
    refine ⟨(⟨v, hv⟩, ⟨q, hq⟩), hxeq.symm, ?_⟩
    rintro ⟨v', q'⟩ heq
    have h1 : v'.1⁻¹ * v = q'.1.1 * q.1⁻¹ := by calc v'.1⁻¹ * v = v'.1⁻¹ * (v * q.1) * q.1⁻¹ := by group
      _ = v'.1⁻¹ * (v'.1 * q'.1.1) * q.1⁻¹ := by rw [hxeq, heq]
      _ = q'.1.1 * q.1⁻¹ := by group
    have hm : v'.1⁻¹ * v ∈ V ⊓ H := ⟨V.mul_mem (V.inv_mem v'.2) hv, h1 ▸ H.mul_mem q'.1.2 (H.inv_mem q.2)⟩
    rw [hdisj, Subgroup.mem_bot] at hm
    exact Prod.ext (Subtype.ext (eq_of_inv_mul_eq_one hm)) (Subtype.ext (Subtype.ext (eq_of_mul_inv_eq_one (h1.symm.trans hm))))
  -- Projection πQ : P →* Q and πVQ : P →* (Q ⧸ Q^r) × (V ⧸ VQ_comm)!
  let πQ : P →* Q :=
    { toFun := fun x => (hP_decomp x).choose.2
      map_one' := by
        have h1 : (hP_decomp 1).choose = (1, 1) := ((hP_decomp 1).choose_spec.2 (1, 1) (by simp)).symm
        change (hP_decomp 1).choose.2 = 1; rw [h1]
      map_mul' := fun x y => by
        set px := (hP_decomp x).choose; set py := (hP_decomp y).choose
        have hx : x.1 = px.1.1 * px.2.1.1 := (hP_decomp x).choose_spec.1
        have hy : y.1 = py.1.1 * py.2.1.1 := (hP_decomp y).choose_spec.1
        let v_prod : V := px.1 * ⟨px.2.1.1 * py.1.1 * px.2.1.1⁻¹, Subgroup.Normal.conj_mem inferInstance py.1.1 py.1.2 px.2.1.1⟩
        have hmul : (x * y).1 = v_prod.1 * (px.2 * py.2).1.1 := by
          change x.1 * y.1 = (px.1.1 * (px.2.1.1 * py.1.1 * px.2.1.1⁻¹)) * (px.2.1.1 * py.2.1.1)
          rw [hx, hy]; group
        have hch := ((hP_decomp (x * y)).choose_spec.2 (v_prod, px.2 * py.2) hmul).symm
        change (hP_decomp (x * y)).choose.2 = px.2 * py.2; rw [hch] }
  -- Quotient of Q by Q^r (order r since Q is nontrivial cyclic r-group)!
  obtain ⟨q_gen, hq_gen⟩ := hQ_cyc.exists_generator
  obtain ⟨kQ, hkQ⟩ := Q.isPGroup'.exists_card_eq
  have hkQ_pos : 1 ≤ kQ := by
    by_contra h0; push Not at h0; have : kQ = 0 := by omega
    rw [this, pow_zero] at hkQ; exact hQ_ne (Subgroup.card_eq_one.mp hkQ)
  have hq_ord : orderOf q_gen = r ^ kQ := by rw [orderOf_eq_card_of_forall_mem_zpowers hq_gen, hkQ]
  let Qr : Subgroup Q := Subgroup.zpowers (q_gen ^ r)
  haveI : Qr.Normal := Subgroup.normal_of_comm Qr
  have hQr_card : Nat.card (Q ⧸ Qr) = r := by
    have hQr_c : Nat.card Qr = r ^ (kQ - 1) := by
      rw [Nat.card_zpowers, orderOf_pow, hq_ord, Nat.gcd_eq_right (dvd_pow_self r (by omega))]
      have h1 : r ^ kQ = r * r ^ (kQ - 1) := by rw [← pow_succ', show kQ - 1 + 1 = kQ by omega]
      rw [h1, Nat.mul_div_cancel_left _ hr.pos]
    have hprod := Subgroup.card_eq_card_quotient_mul_card_subgroup Qr
    rw [hkQ, hQr_c] at hprod
    have h1 : r ^ kQ = r * r ^ (kQ - 1) := by rw [← pow_succ', show kQ - 1 + 1 = kQ by omega]
    rw [h1] at hprod
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hr.pos (kQ - 1)) hprod.symm
  -- Build surjective hom projA : P →* (Q ⧸ Qr) × (V ⧸ VQ_comm) sending (v, q) ↦ (mk q, mk v)!
  let projA : P →* (Q ⧸ Qr) × (V ⧸ VQ_comm) :=
    { toFun := fun x => (QuotientGroup.mk (hP_decomp x).choose.2, QuotientGroup.mk (hP_decomp x).choose.1)
      map_one' := by
        have h1 : (hP_decomp 1).choose = (1, 1) := ((hP_decomp 1).choose_spec.2 (1, 1) (by simp)).symm
        change (QuotientGroup.mk (hP_decomp 1).choose.2, QuotientGroup.mk (hP_decomp 1).choose.1) = (1, 1)
        rw [h1]; rfl
      map_mul' := fun x y => by
        set px := (hP_decomp x).choose; set py := (hP_decomp y).choose
        have hx : x.1 = px.1.1 * px.2.1.1 := (hP_decomp x).choose_spec.1
        have hy : y.1 = py.1.1 * py.2.1.1 := (hP_decomp y).choose_spec.1
        let v_conj : V := ⟨px.2.1.1 * py.1.1 * px.2.1.1⁻¹, Subgroup.Normal.conj_mem inferInstance py.1.1 py.1.2 px.2.1.1⟩
        let v_prod : V := px.1 * v_conj
        have hmul : (x * y).1 = v_prod.1 * (px.2 * py.2).1.1 := by
          change x.1 * y.1 = (px.1.1 * (px.2.1.1 * py.1.1 * px.2.1.1⁻¹)) * (px.2.1.1 * py.2.1.1)
          rw [hx, hy]; group
        have hch := ((hP_decomp (x * y)).choose_spec.2 (v_prod, px.2 * py.2) hmul).symm
        apply Prod.ext
        · change QuotientGroup.mk (hP_decomp (x * y)).choose.2 = QuotientGroup.mk px.2 * QuotientGroup.mk py.2
          rw [hch, QuotientGroup.mk_mul]
        · change QuotientGroup.mk (hP_decomp (x * y)).choose.1 = QuotientGroup.mk px.1 * QuotientGroup.mk py.1
          rw [hch]; dsimp only [v_prod]; rw [QuotientGroup.mk_mul]; congr 1
          -- Show v_conj ≡ py.1 (mod VQ_comm)!
          apply QuotientGroup.eq.mpr
          have hmem : v_conj⁻¹ * py.1 ∈ VQ_comm := by
            have h1 : (v_conj⁻¹ * py.1).1 = py.1.1 * px.2.1.1 * py.1.1⁻¹ * px.2.1.1⁻¹ := by
              have hc : v_conj.1⁻¹ * py.1.1 = py.1.1 * v_conj.1⁻¹ :=
                congr_arg Subtype.val ((IsMulCommutative.is_comm (M := V)).comm v_conj⁻¹ py.1)
              change v_conj.1⁻¹ * py.1.1 = _
              rw [hc]; dsimp only [v_conj]; group
            exact Subgroup.subset_closure ⟨py.1, px.2, h1⟩
          exact hmem }
  have hprojA_surj : Function.Surjective projA := fun ⟨yq, yv⟩ => by
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective yq
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective yv
    let x : P := ⟨v.1 * q.1.1, by
      change v.1 * q.1.1 ∈ (P : Subgroup G); rw [hP_eq]
      exact PG.mul_mem ((le_sup_left : V ≤ PG) v.2) ((le_sup_right : QG ≤ PG) ⟨q.1, q.2, rfl⟩)⟩
    have hch : (hP_decomp x).choose = (v, q) := ((hP_decomp x).choose_spec.2 (v, q) rfl).symm
    refine ⟨x, Prod.ext ?_ ?_⟩
    · change QuotientGroup.mk (hP_decomp x).choose.2 = QuotientGroup.mk q; rw [hch]
    · change QuotientGroup.mk (hP_decomp x).choose.1 = QuotientGroup.mk v; rw [hch]
  -- V ⧸ VQ_comm is a nontrivial elementary abelian r-group of rank a ≥ 1 (since Q is a finite r-group acting on V)!
  have hVQ_ne_top : VQ_comm ≠ ⊤ := by
    have hdual_card : Nat.card (LinearChar V) = Nat.card V := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity V ℂ
    have hfin_LC : Finite (LinearChar V) := Nat.finite_of_card_ne_zero (by rw [hdual_card]; exact Nat.card_pos.ne')
    have hr_dvd_LC : r ∣ Nat.card (LinearChar V) := by
      rw [hdual_card]; obtain ⟨k, hk⟩ := hVp.exists_card_eq
      have hk_pos : 1 ≤ k := by by_contra h0; push Not at h0; have : k = 0 := (by omega); rw [this, pow_zero] at hk; exact hVne (Subgroup.card_eq_one.mp hk)
      rw [hk]; exact dvd_pow_self r (by omega)
    let actQ : MulAction Q (LinearChar V) :=
      { smul := fun q μ =>
          { toFun := fun v => μ ⟨q.1.1⁻¹ * v.1 * q.1.1, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v.1 v.2 q.1.1⟩
            map_one' := by
              have : (⟨q.1.1⁻¹ * (1 : V).1 * q.1.1, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance (1 : V).1 (1 : V).2 q.1.1⟩ : V) = 1 := Subtype.ext (by simp)
              exact (congr_arg μ this).trans (map_one μ)
            map_mul' := fun a b => by
              rw [← map_mul]; congr 1; apply Subtype.ext
              change q.1.1⁻¹ * (a.1 * b.1) * q.1.1 = (q.1.1⁻¹ * a.1 * q.1.1) * (q.1.1⁻¹ * b.1 * q.1.1); group }
        one_smul := fun μ => by
          apply MonoidHom.ext; intro v
          change μ ⟨1⁻¹ * v.1 * 1, _⟩ = μ v
          apply congr_arg μ; apply Subtype.ext; group
        mul_smul := fun a b μ => by
          apply MonoidHom.ext; intro v
          apply congr_arg μ; apply Subtype.ext
          change (a.1.1 * b.1.1)⁻¹ * v.1 * (a.1.1 * b.1.1) = b.1.1⁻¹ * (a.1.1⁻¹ * v.1 * a.1.1) * b.1.1; group }
    have h1_fix : (1 : LinearChar V) ∈ MulAction.fixedPoints Q (LinearChar V) := fun _ => by apply MonoidHom.ext; intro v; rfl
    obtain ⟨θ, hθ_fix, hθ_ne1⟩ := Q.isPGroup'.exists_fixed_point_of_prime_dvd_card_of_fixed_point (LinearChar V) hr_dvd_LC h1_fix
    intro htop
    apply hθ_ne1; apply MonoidHom.ext; intro v
    have hv_in : v ∈ VQ_comm := htop.symm ▸ Subgroup.mem_top v
    have hle : VQ_comm ≤ θ.ker := by
      rw [Subgroup.closure_le]; rintro w ⟨u, q, hw⟩
      change θ w = 1
      have hfix := DFunLike.congr_fun (hθ_fix q⁻¹) u
      change θ ⟨(q⁻¹).1.1⁻¹ * u.1 * (q⁻¹).1.1, _⟩ = θ u at hfix
      have hw_eq : w = u * ⟨q.1.1 * u.1 * q.1.1⁻¹, Subgroup.Normal.conj_mem inferInstance u.1 u.2 q.1.1⟩⁻¹ := Subtype.ext (by
        rw [hw]; change u.1 * q.1.1 * u.1⁻¹ * q.1.1⁻¹ = u.1 * (q.1.1 * u.1 * q.1.1⁻¹)⁻¹; group)
      have hq_inv : (⟨(q⁻¹).1.1⁻¹ * u.1 * (q⁻¹).1.1, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance u.1 u.2 (q⁻¹).1.1⟩ : V) =
          ⟨q.1.1 * u.1 * q.1.1⁻¹, Subgroup.Normal.conj_mem inferInstance u.1 u.2 q.1.1⟩ := Subtype.ext (by simp)
      rw [hq_inv] at hfix
      rw [hw_eq, map_mul, map_inv, hfix, mul_inv_cancel]
    exact (MonoidHom.mem_ker.mp (hle hv_in)).symm
  -- Identify A := (Q ⧸ Qr) × (V ⧸ VQ_comm) ≃* Multiplicative (Fin (1 + a) → ZMod r) with a ≥ 1!
  have hVQ_exp : ∀ x : V ⧸ VQ_comm, x ^ r = 1 := fun x => by
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, hVexp v, QuotientGroup.mk_one]
  letI : AddCommGroup (Additive (V ⧸ VQ_comm)) := inferInstance
  letI : Module (ZMod r) (Additive (V ⧸ VQ_comm)) := zmodModuleOfExp hVQ_exp
  let a := Module.finrank (ZMod r) (Additive (V ⧸ VQ_comm))
  have hVQ_card : Nat.card (V ⧸ VQ_comm) = r ^ a := by
    let _ : Fintype (Additive (V ⧸ VQ_comm)) := Fintype.ofFinite _
    rw [Nat.card_congr Additive.ofMul, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod r) (V := Additive (V ⧸ VQ_comm)), ZMod.card]
  have ha_ge1 : 1 ≤ a := by
    by_contra h0; have ha0 : a = 0 := by omega
    rw [ha0, pow_zero] at hVQ_card
    exact hVQ_ne_top (Subgroup.index_eq_one.mp hVQ_card)
  -- Also P is NOT cyclic (since |P / ker projA| = r^(1 + a) ≥ r^2 and exponent r)!
  have hP_nc : ¬ IsCyclic P := fun hcyc => by
    have hA_cyc : IsCyclic ((Q ⧸ Qr) × (V ⧸ VQ_comm)) := isCyclic_of_surjective projA hprojA_surj
    obtain ⟨g, hg⟩ := hA_cyc.exists_generator
    have hgr : g ^ r = 1 := Prod.ext (by
      obtain ⟨q, hq_eq⟩ := QuotientGroup.mk_surjective g.1
      change g.1 ^ r = 1; rw [← hq_eq, ← QuotientGroup.mk_pow]; apply (QuotientGroup.eq_one_iff _).mpr
      rcases hq_gen q with ⟨t, rfl⟩; exact ⟨t, by dsimp only; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]⟩) (hVQ_exp g.2)
    have hd := orderOf_dvd_of_pow_eq_one hgr
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_prod, hQr_card, hVQ_card] at hd
    have hle := Nat.le_of_dvd hr.pos hd
    have : r ^ 2 ≤ r * r ^ a := by rw [sq]; exact Nat.mul_le_mul_left r (Nat.le_self_pow (by omega) r)
    have : r < r ^ 2 := by have := hr.two_le; nlinarith
    omega
  -- Build explicit coordinate isomorphism eA : (Q ⧸ Qr) × (V ⧸ VQ_comm) ≃* Multiplicative (Fin (1 + a) → ZMod r)!
  let fQr : Multiplicative (ZMod r) →* (Q ⧸ Qr) :=
    { toFun := fun t => (QuotientGroup.mk q_gen : Q ⧸ Qr) ^ (Multiplicative.toAdd t).val
      map_one' := by simp
      map_mul' := fun x y => by
        rw [toAdd_mul, ZMod.val_add, ← pow_add]
        have hq_r : (QuotientGroup.mk q_gen : Q ⧸ Qr) ^ r = 1 := by
          rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
        have hm := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) r
        conv_rhs => rw [← hm, pow_add, pow_mul, hq_r, one_pow, one_mul] }
  let eQr : (Q ⧸ Qr) ≃* Multiplicative (ZMod r) := (MulEquiv.ofBijective fQr
    (by
      let _ : Fintype (Q ⧸ Qr) := Fintype.ofFinite _
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hQr_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]⟩
      rw [injective_iff_map_eq_one]; intro t ht
      have hord : orderOf (QuotientGroup.mk q_gen : Q ⧸ Qr) = r := by
        have h1 : (QuotientGroup.mk q_gen : Q ⧸ Qr) ^ r = 1 := by
          rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
        have hne1 : (QuotientGroup.mk q_gen : Q ⧸ Qr) ≠ 1 := fun h => by
          have htop : (⊤ : Subgroup (Q ⧸ Qr)) = ⊥ := eq_bot_iff.mpr fun y _ => by
            obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective y
            rcases hq_gen q with ⟨k, rfl⟩; rw [QuotientGroup.mk_zpow, h, one_zpow]; exact Subgroup.mem_bot.mpr rfl
          have := congr_arg (fun H : Subgroup _ => Nat.card H) htop; rw [Subgroup.card_top, Subgroup.card_bot, hQr_card] at this; exact hr.ne_one this
        exact orderOf_eq_prime h1 hne1
      have hd := orderOf_dvd_of_pow_eq_one ht; rw [hord] at hd
      exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hd (Multiplicative.toAdd t).val_lt)))).symm
  have heQr_gen : eQr (QuotientGroup.mk q_gen) = Multiplicative.ofAdd (1 : ZMod r) := by
    apply eQr.symm.injective; rw [eQr.symm_apply_apply]
    symm; change (QuotientGroup.mk q_gen : Q ⧸ Qr) ^ (1 : ZMod r).val = QuotientGroup.mk q_gen
    rw [ZMod.val_one, pow_one]
  let bVQ : Module.Basis (Fin a) (ZMod r) (Additive (V ⧸ VQ_comm)) := Module.finBasis (ZMod r) _
  let eA : (Q ⧸ Qr) × (V ⧸ VQ_comm) ≃* Multiplicative (Fin (1 + a) → ZMod r) :=
    { toFun := fun p => Multiplicative.ofAdd (fun i : Fin (1 + a) =>
        if h : i.1 = 0 then Multiplicative.toAdd (eQr p.1)
        else (bVQ.equivFun (Additive.ofMul p.2)) ⟨i.1 - 1, by omega⟩)
      invFun := fun v => (eQr.symm (Multiplicative.ofAdd (Multiplicative.toAdd v ⟨0, by omega⟩)),
        Additive.toMul (bVQ.equivFun.symm (fun i : Fin a => Multiplicative.toAdd v ⟨i.1 + 1, by omega⟩)))
      left_inv := fun ⟨yq, yv⟩ => Prod.ext (by simp) (by
        apply Additive.ofMul.injective; simp only [ofMul_toMul]
        apply bVQ.equivFun.injective; simp only [LinearEquiv.apply_symm_apply]
        ext i; simp)
      right_inv := fun v => Multiplicative.toAdd.injective (by
        ext i; by_cases h : i.1 = 0
        · simp only [toAdd_ofAdd, dif_pos h, eQr.apply_symm_apply]
          exact congr_arg (Multiplicative.toAdd v) (Fin.ext h.symm)
        · simp only [toAdd_ofAdd, dif_neg h, ofMul_toMul, LinearEquiv.apply_symm_apply]
          exact congr_arg (Multiplicative.toAdd v) (Fin.ext (by dsimp only; omega)))
      map_mul' := fun x y => Multiplicative.toAdd.injective (by
        ext i; by_cases h : i.1 = 0
        · simp only [toAdd_mul, toAdd_ofAdd, Pi.add_apply, dif_pos h, Prod.fst_mul, map_mul]
        · simp only [toAdd_mul, toAdd_ofAdd, Pi.add_apply, dif_neg h, Prod.snd_mul]
          change (bVQ.equivFun (Additive.ofMul x.2 + Additive.ofMul y.2)) ⟨i.1 - 1, by omega⟩ = _
          rw [map_add]; rfl) }
  -- Now apply HasFusionCondition P to the inflation of the N_H(Q)-orbit sum of a nontrivial order-r character of Q!
  have hr_dvd_G : r ∣ Nat.card G := by
    rw [hG_card]; obtain ⟨k, hk⟩ := hVp.exists_card_eq
    have hk_pos : 1 ≤ k := by by_contra h0; push Not at h0; have : k = 0 := (by omega); rw [this, pow_zero] at hk; exact hVne (Subgroup.card_eq_one.mp hk)
    rw [hk]; exact dvd_mul_of_dvd_left (dvd_pow_self r (by omega)) _
  have hFusP : HasFusionCondition P := (thm_1_1_local_proved.2.1.mp hR r hr_dvd_G P hP_nc).2
  -- Define the set O ⊆ (ZMod r)ˣ of scalars by which N_H(Q) conjugates q_gen (mod Qr)!
  let O_set : Finset (ZMod r) := Finset.univ.filter (fun c : ZMod r => c ≠ 0 ∧
    ∃ n : Subgroup.normalizer ((Q : Subgroup H) : Set H),
      eQr (QuotientGroup.mk (conjInSubgroup (Q : Subgroup H) n q_gen)) = Multiplicative.ofAdd c)
  have h1_in_O : (1 : ZMod r) ∈ O_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_ne_zero, 1, by
    have : conjInSubgroup (Q : Subgroup H) 1 q_gen = q_gen := by simp [conjInSubgroup]
    rw [this, heQr_gen]⟩
  -- Build the N_H(Q)-invariant character θ_Q = ∑_{c ∈ O_set} μ_c ∈ charRing Q, where μ_c(q) = ζ^(c * eQr(mk q))!
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
  let ζu : ℂˣ := Units.mk0 ζ (Complex.exp_ne_zero _)
  have hζ_pow : ζ ^ r = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne_zero)]; exact Complex.exp_two_pi_mul_I
  have hζu_pow : ζu ^ r = 1 := Units.ext (by simpa [ζu] using hζ_pow)
  have hζ_ne1 : ζ ≠ 1 := fun h => by
    have him := congr_arg Complex.im h; dsimp only [ζ] at him
    have hr3 : (2 : ℝ) < r := by exact_mod_cast (show 2 < r by have := hr.two_le; omega)
    rw [show (2 * ↑Real.pi * Complex.I / (r : ℂ)) = ↑(2 * Real.pi / r : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hpos : 0 < Real.sin (2 * Real.pi / r) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ (by positivity : (0 : ℝ) < r)]; nlinarith [Real.pi_pos])
    linarith
  have hζu_ord : orderOf ζu = r := orderOf_eq_prime hζu_pow (fun h => hζ_ne1 (congr_arg Units.val h))
  let dualA (v : Fin (1 + a) → ZMod r) : LinearChar ((Q ⧸ Qr) × (V ⧸ VQ_comm)) :=
    { toFun := fun p => ζu ^ (v ⬝ᵥ Multiplicative.toAdd (eA p)).val
      map_one' := by simp [dotProduct]
      map_mul' := fun x y => by
        rw [map_mul, toAdd_mul, dotProduct_add, ZMod.val_add, ← pow_add]
        have hm := Nat.div_add_mod ((v ⬝ᵥ Multiplicative.toAdd (eA x)).val + (v ⬝ᵥ Multiplicative.toAdd (eA y)).val) r
        conv_rhs => rw [← hm, pow_add, pow_mul, hζu_pow, one_pow, one_mul] }
  have hdualA_inj : Function.Injective dualA := fun u v huv => by
    ext i
    have h1 := DFunLike.congr_fun huv (eA.symm (Multiplicative.ofAdd (Pi.single i 1)))
    change ζu ^ (u ⬝ᵥ Multiplicative.toAdd (eA (eA.symm (Multiplicative.ofAdd (Pi.single i 1))))).val =
      ζu ^ (v ⬝ᵥ Multiplicative.toAdd (eA (eA.symm (Multiplicative.ofAdd (Pi.single i 1))))).val at h1
    simp only [eA.apply_symm_apply, toAdd_ofAdd, dotProduct_single, mul_one] at h1
    have hmod := pow_eq_pow_iff_modEq.mp h1
    rw [hζu_ord, Nat.ModEq, Nat.mod_eq_of_lt (u i).val_lt, Nat.mod_eq_of_lt (v i).val_lt] at hmod
    exact ZMod.val_injective r hmod
  -- Note O_set is a subgroup of (ZMod r)ˣ (in fact closed under multiplication by any n ∈ N_H(Q))!
  let μQ (c : ZMod r) : LinearChar Q :=
    { toFun := fun q => ζu ^ (c * Multiplicative.toAdd (eQr (QuotientGroup.mk q))).val
      map_one' := by simp
      map_mul' := fun x y => by
        rw [QuotientGroup.mk_mul, map_mul, toAdd_mul, mul_add, ZMod.val_add, ← pow_add]
        have hm := Nat.div_add_mod ((c * Multiplicative.toAdd (eQr (QuotientGroup.mk x))).val + (c * Multiplicative.toAdd (eQr (QuotientGroup.mk y))).val) r
        conv_rhs => rw [← hm, pow_add, pow_mul, hζu_pow, one_pow, one_mul] }
  -- Show θ_Q := ∑ c ∈ O_set, (μQ c).toFunC is N_H(Q)-invariant, hence H-fusion invariant, so its inflation θ_P lies in fusionLattice P!
  have hconj_eQr : ∀ (n : Subgroup.normalizer ((Q : Subgroup H) : Set H)),
      ∃ cn : ZMod r, cn ≠ 0 ∧ ∀ q : Q,
        Multiplicative.toAdd (eQr (QuotientGroup.mk (conjInSubgroup (Q : Subgroup H) n q))) =
        cn * Multiplicative.toAdd (eQr (QuotientGroup.mk q)) := fun n => by
    set cn := Multiplicative.toAdd (eQr (QuotientGroup.mk (conjInSubgroup (Q : Subgroup H) n q_gen)))
    have hcn_ne : cn ≠ 0 := fun h0 => by
      have hq1 : QuotientGroup.mk (conjInSubgroup (Q : Subgroup H) n q_gen) = (1 : Q ⧸ Qr) :=
        eQr.injective (Multiplicative.toAdd.injective (by simpa [cn] using h0))
      have hin : conjInSubgroup (Q : Subgroup H) n q_gen ∈ Qr := (QuotientGroup.eq_one_iff _).mp hq1
      rcases hin with ⟨t, ht⟩
      have hord1 : orderOf (conjInSubgroup (Q : Subgroup H) n q_gen) = r ^ kQ := by
        have := orderOf_injective (normalizerConjAction (Q : Subgroup H) n).toMonoidHom
          (normalizerConjAction (Q : Subgroup H) n).injective q_gen
        exact this.trans hq_ord
      have hpow : (conjInSubgroup (Q : Subgroup H) n q_gen) ^ (r ^ (kQ - 1)) = 1 := by
        rw [← ht, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul, ← pow_succ',
          show kQ - 1 + 1 = kQ by omega, ← hq_ord, pow_orderOf_eq_one, one_zpow]
      have hd := orderOf_dvd_of_pow_eq_one hpow; rw [hord1] at hd
      have hle := Nat.le_of_dvd (pow_pos hr.pos (kQ - 1)) hd
      have hlt : r ^ (kQ - 1) < r ^ kQ := Nat.pow_lt_pow_right hr.one_lt (by omega)
      omega
    refine ⟨cn, hcn_ne, fun q => ?_⟩
    rcases hq_gen q with ⟨k, rfl⟩
    have h1 : conjInSubgroup (Q : Subgroup H) n (q_gen ^ k) = (conjInSubgroup (Q : Subgroup H) n q_gen) ^ k :=
      map_zpow (normalizerConjAction (Q : Subgroup H) n) q_gen k
    rw [h1, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, map_zpow eQr, map_zpow eQr, heQr_gen, toAdd_zpow, toAdd_zpow,
      toAdd_ofAdd, zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm]
  have hO_mul : ∀ c ∈ O_set, ∀ (n : Subgroup.normalizer ((Q : Subgroup H) : Set H)),
      ∃ cn : ZMod r, cn ≠ 0 ∧ (∀ q : Q, Multiplicative.toAdd (eQr (QuotientGroup.mk (conjInSubgroup (Q : Subgroup H) n q))) =
        cn * Multiplicative.toAdd (eQr (QuotientGroup.mk q))) ∧ c * cn ∈ O_set := fun c hc n => by
    obtain ⟨cn, hcn_ne, hcn_eq⟩ := hconj_eQr n
    rcases (Finset.mem_filter.mp hc) with ⟨_, hc_ne, n0, hn0⟩
    refine ⟨cn, hcn_ne, hcn_eq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero hc_ne hcn_ne, n * n0, ?_⟩⟩
    have hcomp : conjInSubgroup (Q : Subgroup H) (n * n0) q_gen =
        conjInSubgroup (Q : Subgroup H) n (conjInSubgroup (Q : Subgroup H) n0 q_gen) := by
      apply Subtype.ext; apply Subtype.ext
      change (n.1.1 * n0.1.1) * q_gen.1.1 * (n.1.1 * n0.1.1)⁻¹ = n.1.1 * (n0.1.1 * q_gen.1.1 * n0.1.1⁻¹) * n.1.1⁻¹; group
    apply Multiplicative.toAdd.injective
    rw [hcomp, hcn_eq, hn0, toAdd_ofAdd, toAdd_ofAdd, mul_comm]
  let θQ : Q → ℂ := fun q => ∑ c ∈ O_set, (μQ c).toFunC q
  have hθQ_in : θQ ∈ charRing Q := by
    have : θQ = ∑ c ∈ O_set, (μQ c).toFunC := funext fun q => by simp [θQ]
    rw [this]; exact AddSubgroup.sum_mem _ fun c _ => linearChar_mem_charRing (μQ c)
  have hθQ_norm_inv : ∀ (n : Subgroup.normalizer ((Q : Subgroup H) : Set H)) (q : Q),
      θQ (conjInSubgroup (Q : Subgroup H) n q) = θQ q := fun n q => by
    obtain ⟨cn, hcn_ne, hcn_eq⟩ := hconj_eQr n
    have hbij : Finset.image (fun c : ZMod r => c * cn) O_set = O_set := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy; rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
        obtain ⟨cn', _, hcn'_eq, hmem⟩ := hO_mul c hc n
        have hcn_eq' : cn = cn' := by
          have := (hcn_eq q_gen).symm.trans (hcn'_eq q_gen)
          simpa [heQr_gen] using this
        rwa [hcn_eq']
      · rw [Finset.card_image_of_injective _ (fun a b h => mul_right_cancel₀ hcn_ne h)]
    dsimp only [θQ]
    conv_rhs => rw [← hbij, Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ hcn_ne h)]
    refine Finset.sum_congr rfl fun c _ => ?_
    change ((ζu ^ (c * Multiplicative.toAdd (eQr (QuotientGroup.mk (conjInSubgroup (Q : Subgroup H) n q)))).val : ℂˣ) : ℂ) =
      ((ζu ^ ((c * cn) * Multiplicative.toAdd (eQr (QuotientGroup.mk q))).val : ℂˣ) : ℂ)
    rw [hcn_eq, mul_assoc]
  have hQ_ab : IsMulCommutative Q := inferInstance
  have hθQ_fus : ∀ (x y : Q) (h : H), h * x.1 * h⁻¹ = y.1 → θQ x = θQ y := fun x y h hh => by
    obtain ⟨n, hn⟩ := (lem_2_6_abelian_proved r hr Q).1 hQ_ab x y h hh
    have hconj : conjInSubgroup (Q : Subgroup H) n x = y := Subtype.ext hn
    rw [← hconj]; exact (hθQ_norm_inv n x).symm
  -- Inflate θQ to θP : P → ℂ (θP x := θQ (πQ x))! Show θP ∈ fusionLattice P!
  let θP : P → ℂ := fun x => θQ (πQ x)
  have hθP_in : θP ∈ charRing P := by
    have : θP = ∑ c ∈ O_set, LinearChar.toFunC ((μQ c).comp πQ) := funext fun x => by simp [θP, θQ, LinearChar.toFunC]
    rw [this]; exact AddSubgroup.sum_mem _ fun c _ => linearChar_mem_charRing ((μQ c).comp πQ)
  have hθP_fus : θP ∈ fusionLattice P := by
    refine ⟨hθP_in, fun x y g hgx => ?_⟩
    -- Project g * x * g⁻¹ = y modulo V onto H!
    have hg_decomp : ∃ (vg : V) (hg : H), g = vg.1 * hg.1 := by
      have : g ∈ V ⊔ H := hsup.symm ▸ Subgroup.mem_top g
      rw [← SetLike.mem_coe, Subgroup.normal_mul V H] at this
      rcases this with ⟨vg, hvg, hg, hhg, rfl⟩; exact ⟨⟨vg, hvg⟩, ⟨hg, hhg⟩, rfl⟩
    obtain ⟨vg, hg, rfl⟩ := hg_decomp
    set px := (hP_decomp x).choose; set py := (hP_decomp y).choose
    have hx := (hP_decomp x).choose_spec.1; have hy := (hP_decomp y).choose_spec.1
    have hconj_H : hg * px.2.1 * hg⁻¹ = py.2.1 := by
      apply Subtype.ext
      -- (vg * hg) * (px.1 * px.2) * (vg * hg)⁻¹ = (py.1 * py.2) ⇒ (hg * px.2 * hg⁻¹) * py.2⁻¹ ∈ V ⊓ H = ⊥!
      have hv_in : (vg.1 * hg.1 * px.1.1 * (vg.1 * hg.1)⁻¹) * (vg.1 * (hg.1 * px.2.1.1 * hg.1⁻¹) * vg.1⁻¹ * (hg.1 * px.2.1.1 * hg.1⁻¹)⁻¹) ∈ V := by
        have hpart : vg.1 * (hg.1 * px.2.1.1 * hg.1⁻¹) * vg.1⁻¹ * (hg.1 * px.2.1.1 * hg.1⁻¹)⁻¹ =
            vg.1 * ((hg.1 * px.2.1.1 * hg.1⁻¹) * vg.1⁻¹ * (hg.1 * px.2.1.1 * hg.1⁻¹)⁻¹) := by group
        rw [hpart]
        exact V.mul_mem (Subgroup.Normal.conj_mem inferInstance px.1.1 px.1.2 (vg.1 * hg.1))
          (V.mul_mem vg.2 (Subgroup.Normal.conj_mem inferInstance vg.1⁻¹ (V.inv_mem vg.2) (hg.1 * px.2.1.1 * hg.1⁻¹)))
      have h1 : (hg.1 * px.2.1.1 * hg.1⁻¹) * py.2.1.1⁻¹ ∈ V := by
        have heq : vg.1 * hg.1 * (px.1.1 * px.2.1.1) * (vg.1 * hg.1)⁻¹ = py.1.1 * py.2.1.1 := by rw [← hx, ← hy]; exact hgx
        have h2 : (hg.1 * px.2.1.1 * hg.1⁻¹) * py.2.1.1⁻¹ =
            ((vg.1 * hg.1 * px.1.1 * (vg.1 * hg.1)⁻¹) * (vg.1 * (hg.1 * px.2.1.1 * hg.1⁻¹) * vg.1⁻¹ * (hg.1 * px.2.1.1 * hg.1⁻¹)⁻¹))⁻¹ * py.1.1 := by
          calc (hg.1 * px.2.1.1 * hg.1⁻¹) * py.2.1.1⁻¹
              = ((vg.1 * hg.1 * px.1.1 * (vg.1 * hg.1)⁻¹) * (vg.1 * (hg.1 * px.2.1.1 * hg.1⁻¹) * vg.1⁻¹ * (hg.1 * px.2.1.1 * hg.1⁻¹)⁻¹))⁻¹ *
                  (vg.1 * hg.1 * (px.1.1 * px.2.1.1) * (vg.1 * hg.1)⁻¹) * py.2.1.1⁻¹ := by group
            _ = _ := by rw [heq]; group
        rw [h2]; exact V.mul_mem (V.inv_mem hv_in) py.1.2
      have hmem : (hg.1 * px.2.1.1 * hg.1⁻¹) * py.2.1.1⁻¹ ∈ V ⊓ H :=
        ⟨h1, H.mul_mem (H.mul_mem (H.mul_mem hg.2 px.2.1.2) (H.inv_mem hg.2)) (H.inv_mem py.2.1.2)⟩
      rw [hdisj, Subgroup.mem_bot] at hmem
      exact eq_of_mul_inv_eq_one hmem
    exact hθQ_fus px.2 py.2 hg hconj_H
  -- Apply HasFusionCondition P and deflate to A := (Q ⧸ Qr) × (V ⧸ VQ_comm) ≃* P ⧸ projA.ker!
  obtain ⟨c_0, α, hα_cyc, β, hβ_in, hθP_eq⟩ := hFusP θP hθP_fus
  let N := projA.ker
  haveI : N.Normal := projA.normal_ker
  let ePN : (P ⧸ N) ≃* (Q ⧸ Qr) × (V ⧸ VQ_comm) := QuotientGroup.quotientKerEquivOfSurjective projA hprojA_surj
  -- Deflate hθP_eq across N, then transport via ePN to A!
  have hdef_eq : deflateChar N θP = (c_0 : ℂ) • trivChar (P ⧸ N) + deflateChar N α + (r : ℂ) • deflateChar N β := by
    rw [hθP_eq, deflateChar_add, deflateChar_add, deflateChar_smul, deflateChar_smul]
    have htriv : deflateChar N (trivChar P) = trivChar (P ⧸ N) := by
      ext y; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact congr_fun (deflateChar_inflate N (trivChar (P ⧸ N))) (QuotientGroup.mk x)
    rw [htriv]
  have hα_def : deflateChar N α ∈ cyclicIndSubgroup (P ⧸ N) := deflateChar_mem_cyclicIndSubgroup N hα_cyc
  have hβ_def : deflateChar N β ∈ charRing (P ⧸ N) := deflate_mem_charRing N hβ_in
  -- Build polynomial F of totalDegree ≤ r - 1 on Fin (1 + a) → ZMod r representing deflateChar N α mod r!
  let ePN_A : (P ⧸ N) ≃* Multiplicative (Fin (1 + a) → ZMod r) := ePN.trans eA
  let dualP (v : Fin (1 + a) → ZMod r) : LinearChar (P ⧸ N) := (dualA v).comp ePN.toMonoidHom
  have hpoly : ∃ F : MvPolynomial (Fin (1 + a)) (ZMod r), F.totalDegree ≤ r - 1 ∧
      ∀ v : Fin (1 + a) → ZMod r, ∃ k : ℤ, charInner (deflateChar N α) (dualP v).toFunC = (k : ℂ) ∧
        (k : ZMod r) = MvPolynomial.eval v F := by
    generalize hα_eq : deflateChar N α = α_bar at hα_def
    clear hα_eq
    induction hα_def using AddSubgroup.closure_induction with
    | mem f hf =>
      rcases hf with ⟨C, hC_cyc, ν, rfl⟩
      obtain ⟨gC, hgC⟩ := hC_cyc.exists_generator
      let xC : Fin (1 + a) → ZMod r := Multiplicative.toAdd (ePN_A gC.1)
      have hpow : gC ^ r = 1 := Subtype.ext (ePN_A.injective (by
        change ePN_A (gC.1 ^ r) = ePN_A 1; rw [map_pow, map_one]
        apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]; ext i; simp [nsmul_eq_mul, ZMod.natCast_self]))
      have hνr : (ν gC) ^ r = 1 := by rw [← map_pow, hpow, map_one]
      have hex_b : ∃ b : ZMod r, ζu ^ b.val = ν gC := by
        let poly : Polynomial ℂ := Polynomial.X ^ r - Polynomial.C 1
        have hne0 : poly ≠ 0 := fun h0 => by have := congr_arg (Polynomial.eval 0) h0; simp [poly, zero_pow hr.ne_zero] at this
        let Sp : Finset ℂ := Finset.univ.image (fun b : ZMod r => (ζu ^ b.val : ℂ))
        have hSp_card : Sp.card = r := by
          rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => by
            have hEq : ζu ^ a₁.val = ζu ^ a₂.val := Units.ext (by
              rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; exact h)
            have hmod := pow_eq_pow_iff_modEq.mp hEq
            rw [hζu_ord, Nat.ModEq, Nat.mod_eq_of_lt a₁.val_lt, Nat.mod_eq_of_lt a₂.val_lt] at hmod
            exact ZMod.val_injective r hmod), Finset.card_univ, ZMod.card]
        have hSp_sub : Sp ⊆ poly.roots.toFinset := fun z hz => by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot]
          rcases Finset.mem_image.mp hz with ⟨b, _, rfl⟩
          simp only [poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          rw [← pow_mul, mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, hζu_pow, Units.val_one, one_pow, sub_self]
        have hEq : Sp = poly.roots.toFinset := Finset.eq_of_subset_of_card_le hSp_sub
          ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' poly).trans (le_of_eq Polynomial.natDegree_X_pow_sub_C)) |>.trans (by omega))
        have hz_in : (ν gC : ℂ) ∈ Sp := by
          rw [hEq, Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot]
          simp [poly, ← Units.val_pow_eq_pow_val, hνr]
        rcases Finset.mem_image.mp hz_in with ⟨b, _, hb⟩
        exact ⟨b, Units.ext hb⟩
      obtain ⟨b, hb⟩ := hex_b
      let lin : MvPolynomial (Fin (1 + a)) (ZMod r) := ∑ i, MvPolynomial.C (xC i) * MvPolynomial.X i
      refine ⟨1 - (lin - MvPolynomial.C b) ^ (r - 1), ?_, fun v => ?_⟩
      · have hlin : lin.totalDegree ≤ 1 := (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ => by
          grw [MvPolynomial.totalDegree_mul]; simp)
        grw [MvPolynomial.totalDegree_sub, MvPolynomial.totalDegree_pow, MvPolynomial.totalDegree_sub, hlin]; simp
      · have hf_val : charInner (indChar C ν.toFunC) (dualP v).toFunC = if ν = (dualP v).comp C.subtype then 1 else 0 := by
          rw [charInner_indChar_left C ν.toFunC (charRing_conj (linearChar_mem_charRing _))]
          exact linearChar_orth ν ((dualP v).comp C.subtype)
        have hiff : ν = (dualP v).comp C.subtype ↔ v ⬝ᵥ xC = b := by
          rw [MonoidHom.eq_iff_eq_on_generator hgC]
          change ν gC = ζu ^ (v ⬝ᵥ xC).val ↔ v ⬝ᵥ xC = b
          rw [← hb]; constructor
          · intro h1; have hmod := pow_eq_pow_iff_modEq.mp h1
            rw [hζu_ord, Nat.ModEq, Nat.mod_eq_of_lt b.val_lt, Nat.mod_eq_of_lt (v ⬝ᵥ xC).val_lt] at hmod
            exact (ZMod.val_injective r hmod).symm
          · intro h1; rw [h1]
        have hlin_eval : MvPolynomial.eval v lin = v ⬝ᵥ xC := by
          simp only [lin, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        by_cases h : v ⬝ᵥ xC = b
        · have hrm1 : r - 1 ≠ 0 := by have := hr.two_le; omega
          exact ⟨1, by simp [hf_val, hiff, h], by simp [hlin_eval, h, zero_pow hrm1]⟩
        · exact ⟨0, by simp [hf_val, hiff, h], by simp [hlin_eval, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h)]⟩
    | zero => exact ⟨0, by simp, fun _ => ⟨0, by simp [charInner], by simp⟩⟩
    | add f₁ f₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨F₁, hF₁, hv₁⟩; rcases ih₂ with ⟨F₂, hF₂, hv₂⟩
      refine ⟨F₁ + F₂, (MvPolynomial.totalDegree_add _ _).trans (max_le hF₁ hF₂), fun v => ?_⟩
      rcases hv₁ v with ⟨k₁, hk₁, he₁⟩; rcases hv₂ v with ⟨k₂, hk₂, he₂⟩
      refine ⟨k₁ + k₂, ?_, by simp [he₁, he₂]⟩
      have hadd : charInner (f₁ + f₂) (dualP v).toFunC = charInner f₁ (dualP v).toFunC + charInner f₂ (dualP v).toFunC := by
        unfold charInner; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      rw [hadd, hk₁, hk₂]; push_cast; rfl
    | neg f _ ih =>
      rcases ih with ⟨F, hF, hv⟩
      refine ⟨-F, by simpa using hF, fun v => ?_⟩
      rcases hv v with ⟨k, hk, he⟩
      refine ⟨-k, ?_, by simp [he]⟩
      have hneg : charInner (-f) (dualP v).toFunC = -charInner f (dualP v).toFunC := by
        unfold charInner; simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
      rw [hneg, hk]; push_cast; rfl
  obtain ⟨F, hF_deg, hF_eval⟩ := hpoly
  -- Compute charInner (deflateChar N θP) (dualP v) = 1 if (v i0 ∈ O_set ∧ ∀ i ≠ i0, v i = 0), else 0!
  let i0 : Fin (1 + a) := ⟨0, by omega⟩
  let e0 (c : ZMod r) : Fin (1 + a) → ZMod r := fun i => if i = i0 then c else 0
  have hdef_θP : ∀ y : P ⧸ N, deflateChar N θP y = ∑ c ∈ O_set, (dualP (e0 c)).toFunC y := fun y => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    have hinf : θP = (fun w : P ⧸ N => ∑ c ∈ O_set, (dualP (e0 c)).toFunC w) ∘ (QuotientGroup.mk' N) := by
      ext z; dsimp only [θP, θQ, Function.comp_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      change ((ζu ^ (c * Multiplicative.toAdd (eQr (QuotientGroup.mk (πQ z)))).val : ℂˣ) : ℂ) =
        ((ζu ^ (e0 c ⬝ᵥ Multiplicative.toAdd (eA (projA z))).val : ℂˣ) : ℂ)
      have hdot : e0 c ⬝ᵥ Multiplicative.toAdd (eA (projA z)) = c * Multiplicative.toAdd (eQr (QuotientGroup.mk (πQ z))) := by
        unfold dotProduct
        rw [Finset.sum_eq_single i0]
        · simp [e0, i0, eA, projA, πQ]
        · intro i _ hi; simp [e0, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdot]
    rw [hinf]; exact congr_fun (deflateChar_inflate N (fun w : P ⧸ N => ∑ c ∈ O_set, (dualP (e0 c)).toFunC w)) (QuotientGroup.mk x)
  have hinner_θ : ∀ v : Fin (1 + a) → ZMod r,
      charInner (deflateChar N θP) (dualP v).toFunC =
        if (v i0 ∈ O_set ∧ ∀ i : Fin (1 + a), i ≠ i0 → v i = 0) then 1 else 0 := fun v => by
    have hsum_eq : deflateChar N θP = ∑ c ∈ O_set, (dualP (e0 c)).toFunC := funext fun y => by simp [hdef_θP y]
    rw [hsum_eq]
    have hlin : charInner (∑ c ∈ O_set, (dualP (e0 c)).toFunC) (dualP v).toFunC =
        ∑ c ∈ O_set, charInner (dualP (e0 c)).toFunC (dualP v).toFunC := by
      unfold charInner; simp only [Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hlin]
    have hterm : ∀ c : ZMod r, charInner (dualP (e0 c)).toFunC (dualP v).toFunC =
        if e0 c = v then 1 else 0 := fun c => by
      rw [linearChar_orth]
      have hiff : dualP (e0 c) = dualP v ↔ e0 c = v :=
        ⟨fun h => hdualA_inj (by apply MonoidHom.ext; intro p; obtain ⟨y, rfl⟩ := ePN.surjective p; exact DFunLike.congr_fun h y),
         fun h => by rw [h]⟩
      by_cases heq : e0 c = v
      · rw [if_pos (hiff.mpr heq), if_pos heq]
      · rw [if_neg (fun h => heq (hiff.mp h)), if_neg heq]
    simp_rw [hterm]
    by_cases hv : v i0 ∈ O_set ∧ ∀ i : Fin (1 + a), i ≠ i0 → v i = 0
    · rw [if_pos hv]
      have hv_eq : e0 (v i0) = v := by
        ext i; by_cases h0 : i = i0
        · subst h0; simp [e0]
        · simp [e0, h0, hv.2 i h0]
      trans ∑ c ∈ O_set, if c = v i0 then (1 : ℂ) else 0
      · refine Finset.sum_congr rfl fun c _ => ?_
        have hiff : e0 c = v ↔ c = v i0 :=
          ⟨fun h => by have := congr_fun h i0; simpa [e0] using this, fun h => by rw [h, hv_eq]⟩
        by_cases hc : c = v i0
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
      · simp [hv.1]
    · rw [if_neg hv]
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [if_neg]; intro heq; apply hv
      refine ⟨by rw [← heq]; simpa [e0] using hc, fun i hi => by rw [← heq]; simp [e0, hi]⟩
  have hF_val : ∀ v : Fin (1 + a) → ZMod r,
      MvPolynomial.eval v F = (if (v i0 ∈ O_set ∧ ∀ i : Fin (1 + a), i ≠ i0 → v i = 0) then (1 : ZMod r) else 0) -
        (if v = 0 then (c_0 : ZMod r) else 0) := fun v => by
    obtain ⟨kα, hkα, heα⟩ := hF_eval v
    have hex_kβ : ∃ kβ : ℤ, charInner (deflateChar N β) (dualP v).toFunC = (kβ : ℂ) := by
      have hβ_cl := charRing_eq_closure_isIrredChar (P ⧸ N) ▸ hβ_def
      generalize hβ_eq : deflateChar N β = β_bar at hβ_cl; clear hβ_eq
      induction hβ_cl using AddSubgroup.closure_induction with
      | mem φ hφ =>
        rw [charInner_isIrredChar hφ (linearChar_isIrredChar (dualP v))]
        by_cases h : φ = (dualP v).toFunC
        · exact ⟨1, by simp [h]⟩
        · exact ⟨0, by simp [h]⟩
      | zero => exact ⟨0, by simp [charInner]⟩
      | add f₁ f₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨t₁, h1⟩; rcases ih₂ with ⟨t₂, h2⟩
        exact ⟨t₁ + t₂, by unfold charInner; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]; push_cast; exact congr_arg₂ (· + ·) h1 h2⟩
      | neg f _ ih =>
        rcases ih with ⟨t, h⟩
        exact ⟨-t, by unfold charInner; simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]; push_cast; exact congr_arg Neg.neg h⟩
    obtain ⟨kβ, hkβ⟩ := hex_kβ
    have htriv_inner : charInner (trivChar (P ⧸ N)) (dualP v).toFunC = if v = 0 then 1 else 0 := by
      have h1 : trivChar (P ⧸ N) = (dualP 0).toFunC := by ext y; simp [trivChar, dualP, dualA, LinearChar.toFunC]
      rw [h1, linearChar_orth]
      have hiff : dualP 0 = dualP v ↔ v = 0 :=
        ⟨fun h => (hdualA_inj (by apply MonoidHom.ext; intro p; obtain ⟨y, rfl⟩ := ePN.surjective p; exact DFunLike.congr_fun h y)).symm,
         fun h => by rw [h]⟩
      by_cases hv : v = 0 <;> simp [hiff, hv]
    have hlin : charInner (deflateChar N θP) (dualP v).toFunC =
        (c_0 : ℂ) * charInner (trivChar (P ⧸ N)) (dualP v).toFunC +
        charInner (deflateChar N α) (dualP v).toFunC +
        (r : ℂ) * charInner (deflateChar N β) (dualP v).toFunC := by
      rw [hdef_eq]; unfold charInner
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_add, mul_assoc, ← Finset.mul_sum]; ring
    rw [hinner_θ v, htriv_inner, hkα, hkβ] at hlin
    set lhsZ : ℤ := if (v i0 ∈ O_set ∧ ∀ i : Fin (1 + a), i ≠ i0 → v i = 0) then 1 else 0
    set trivZ : ℤ := if v = 0 then c_0 else 0
    have hZ : lhsZ = trivZ + kα + (r : ℤ) * kβ := by
      have hC : (lhsZ : ℂ) = ((trivZ + kα + (r : ℤ) * kβ : ℤ) : ℂ) := by
        dsimp only [lhsZ, trivZ]; push_cast
        by_cases hA : v i0 ∈ O_set ∧ ∀ i : Fin (1 + a), i ≠ i0 → v i = 0 <;> by_cases hB : v = 0 <;>
          simp only [hA, hB, ↓reduceIte, Int.cast_one, Int.cast_zero, mul_one, mul_zero, zero_add] at hlin ⊢ <;>
          linear_combination hlin
      exact_mod_cast hC
    have hmod : (lhsZ : ZMod r) = (trivZ : ZMod r) + (kα : ZMod r) := by
      have := congr_arg (fun z : ℤ => (z : ZMod r)) hZ
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at this
      exact this
    rw [← heα]
    have h1 : (lhsZ : ZMod r) = if (v i0 ∈ O_set ∧ ∀ i : Fin (1 + a), i ≠ i0 → v i = 0) then 1 else 0 := by dsimp only [lhsZ]; split_ifs <;> simp
    have h2 : (trivZ : ZMod r) = if v = 0 then (c_0 : ZMod r) else 0 := by dsimp only [trivZ]; split_ifs <;> simp
    rw [← h1, ← h2]; linear_combination -hmod
  -- Apply lem_2_5_poly_nonvanishing_proved!
  have hF_ne0 : F ≠ 0 := fun h0 => by
    have hv := hF_val (e0 1)
    have hne : e0 1 ≠ 0 := fun h => one_ne_zero (show (1 : ZMod r) = 0 by simpa [e0] using congr_fun h i0)
    rw [h0, map_zero, if_pos ⟨by simpa [e0] using h1_in_O, fun i hi => by simp [e0, hi]⟩, if_neg hne, sub_zero] at hv
    exact zero_ne_one hv
  have hsupp_le : Nat.card {v : Fin (1 + a) → ZMod r // MvPolynomial.eval v F ≠ 0} ≤ 1 + O_set.card := by
    let T_fin : Finset (Fin (1 + a) → ZMod r) := insert 0 (O_set.image e0)
    have hsub : Finset.univ.filter (fun v : Fin (1 + a) → ZMod r => MvPolynomial.eval v F ≠ 0) ⊆ T_fin := fun v hv => by
      have hne := (Finset.mem_filter.mp hv).2
      rw [hF_val v] at hne
      by_cases hv0 : v = 0
      · exact Finset.mem_insert_self 0 _ |> fun h => hv0 ▸ h
      · rw [if_neg hv0, sub_zero] at hne
        have hvO : v i0 ∈ O_set ∧ ∀ i : Fin (1 + a), i ≠ i0 → v i = 0 := by
          by_contra hnot; rw [if_neg hnot] at hne; exact hne rfl
        apply Finset.mem_insert_of_mem; refine Finset.mem_image.mpr ⟨v i0, hvO.1, ?_⟩
        ext i; by_cases h0 : i = i0
        · subst h0; simp [e0]
        · simp [e0, h0, hvO.2 i h0]
    have hcard_T : T_fin.card ≤ 1 + O_set.card :=
      (Finset.card_insert_le _ _).trans (by rw [add_comm]; exact Nat.add_le_add_left Finset.card_image_le 1)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (Finset.card_le_card hsub).trans hcard_T
  have hO_le : O_set.card ≤ r - 1 := by
    have hsub : O_set ⊆ Finset.univ.erase (0 : ZMod r) := fun c hc =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc).2.1, Finset.mem_univ c⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hle
    exact hle
  have hpoly_lb := lem_2_5_poly_nonvanishing_proved r (1 + a) (by omega) F hF_ne0 hF_deg
  simp only [Nat.add_sub_cancel_left] at hpoly_lb
  have hge1 : 1 ≤ r - F.totalDegree := by have := hr.two_le; omega
  have hra_le : r ^ a ≤ 1 + O_set.card :=
    (Nat.le_mul_of_pos_left (r ^ a) (by omega : 0 < r - F.totalDegree)).trans (hpoly_lb.trans hsupp_le)
  have ha_eq1 : a = 1 := by
    by_contra hne; have ha2 : 2 ≤ a := by omega
    have hr2_le : r ^ 2 ≤ r ^ a := Nat.pow_le_pow_right hr.pos ha2
    have hlt : r < r ^ 2 := by have := hr.two_le; nlinarith
    omega
  have hO_eq : O_set.card = r - 1 := by rw [ha_eq1, pow_one] at hra_le; omega
  have hO_all : ∀ c : (ZMod r)ˣ, (c : ZMod r) ∈ O_set := fun c => by
    have hsub : O_set ⊆ Finset.univ.erase (0 : ZMod r) := fun x hx =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ x⟩
    have hEq : O_set = Finset.univ.erase (0 : ZMod r) := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, hO_eq])
    rw [hEq]; exact Finset.mem_erase.mpr ⟨c.ne_zero, Finset.mem_univ _⟩
  refine ⟨by rw [hVQ_card, ha_eq1, pow_one], fun q0 hq0 c => ?_⟩
  -- Transfer transitivity from q_gen to arbitrary generator q0 of Q!
  obtain ⟨_, n, hn⟩ := (Finset.mem_filter.mp (hO_all c)).2
  -- n conjugates q_gen to q_gen^m with (m : ZMod r) = c; since q0 = q_gen^k, n also conjugates q0 to q0^m!
  rcases hq_gen (conjInSubgroup (Q : Subgroup H) n q_gen) with ⟨t, ht⟩
  let m : ℕ := (t % (r ^ kQ : ℤ)).toNat
  have hm_eq : conjInSubgroup (Q : Subgroup H) n q_gen = q_gen ^ m := by
    have h1 : q_gen ^ ((t % (r ^ kQ : ℤ)).toNat : ℤ) = q_gen ^ t := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg t (pow_ne_zero kQ (Nat.cast_ne_zero.mpr hr.ne_zero)))]
      have hdiv := Int.emod_add_mul_ediv t (r ^ kQ : ℤ)
      have hqz : q_gen ^ (r ^ kQ : ℤ) = 1 := by exact_mod_cast (hq_ord ▸ pow_orderOf_eq_one q_gen)
      conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hqz, one_zpow, mul_one]
    dsimp only at ht; rw [← zpow_natCast, h1, ht]
  have hm_mod : (m : ZMod r) = (c : ZMod r) := by
    have h1 := hn; rw [hm_eq, QuotientGroup.mk_pow, map_pow, heQr_gen] at h1
    have h2 := congr_arg Multiplicative.toAdd h1
    simpa [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] using h2
  refine ⟨n, m, hm_mod, ?_⟩
  rcases hq_gen q0 with ⟨s, rfl⟩
  have h1 : conjInSubgroup (Q : Subgroup H) n (q_gen ^ s) = (conjInSubgroup (Q : Subgroup H) n q_gen) ^ s :=
    map_zpow (normalizerConjAction (Q : Subgroup H) n) q_gen s
  rw [hm_eq, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast] at h1
  exact congr_arg (fun z : Q => z.1.1) h1

set_option maxHeartbeats 1600000 in
/-- Helper: if `Q ≤ H ≤ GL(2, ZMod r)` (`r` odd prime) is a Sylow `r`-subgroup of a nonsolvable
Rukolaine group `H` with `O_r(H) = ⊥` and `r ∣ |H|`, and `N_H(Q)` scales a generator of `Q`
by all `r - 1` nonzero scalars in `(ZMod r)ˣ`, we get a contradiction (Step 4 of Prop 5.6). -/
private lemma split_odd_dim2_false {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod r)))
    (hH_ns : ¬ Group.IsSolvable H) (hH_R : HasPropertyR H) (hrH : r ∣ Nat.card H)
    (hOr : corePSubgroup H r = ⊥)
    (hN_trans : ∀ (Q : Sylow r H) (q0 : Q), (∀ x : Q, x ∈ Subgroup.zpowers q0) →
      ∀ c : (ZMod r)ˣ, ∃ n : Subgroup.normalizer ((Q : Subgroup H) : Set H),
        ∃ m : ℕ, (m : ZMod r) = (c : ZMod r) ∧ n.1.1 * q0.1.1 * n.1.1⁻¹ = q0.1.1 ^ m) :
    False := by
  have hr : r.Prime := Fact.out
  have h2ne : (2 : ZMod r) ≠ 0 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 r).mp h))
  have hF : HasConditionF H := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
    (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hH_R) q hq hdvd))
  -- First, r ≥ 5 (since GL(2, ZMod 3) has order 48 = 2^4 * 3 and is solvable via PGL_2(3) ≃* S_4)!
  have hr5 : 5 ≤ r := by
    by_contra hlt; have hr3 : r = 3 := by
      have := hr.two_le; have hne4 : r ≠ 4 := fun h => by subst h; exact absurd hr (by decide)
      omega
    subst hr3
    have hGL3_solv : Group.IsSolvable (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
      let detH : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) →* (ZMod 3)ˣ := Matrix.GeneralLinearGroup.det
      have hSL3_solv : Group.IsSolvable detH.ker := by
        haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hSL_card : Nat.card (SL(2, ZMod 3)) = 24 := by rw [card_SL2_zmod 3]; norm_num
        let Q8 : Subgroup (SL(2, ZMod 3)) :=
          { carrier := {A | A ^ 4 = 1}
            one_mem' := one_pow 4
            mul_mem' := by decide
            inv_mem' := by decide }
        have hQ8_norm : Q8.Normal := ⟨fun A hA g => by
          change (g * A * g⁻¹) ^ 4 = 1
          have hcp := map_pow (MulAut.conj g) A 4
          change g * A ^ 4 * g⁻¹ = (g * A * g⁻¹) ^ 4 at hcp
          rw [← hcp, hA]; group⟩
        have hQ8_2 : IsPGroup 2 Q8 := fun A => ⟨2, Subtype.ext A.2⟩
        have hQ8_card : Nat.card Q8 = 8 := by
          obtain ⟨k, hk⟩ := hQ8_2.exists_card_eq
          have hdvd : 2 ^ k ∣ 24 := by rw [← hk, ← hSL_card]; exact Subgroup.card_subgroup_dvd_card Q8
          let mI : SL(2, ZMod 3) := ⟨Matrix.of ![![0, -1], ![1, 0]], by rw [Matrix.det_fin_two]; simp⟩
          let mJ : SL(2, ZMod 3) := ⟨Matrix.of ![![1, 1], ![1, -1]], by
            rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
            have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
            linear_combination -h3⟩
          have hm1_Q8 : (-1 : SL(2, ZMod 3)) ∈ Q8 := Subtype.ext (by
            change (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 4 = 1
            rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_one_sq, one_pow])
          have hmI_sq : mI * mI = -1 := Subtype.ext (by
            simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
            rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
              simp [mI, Matrix.mul_apply, Fin.sum_univ_two])
          have hmI_Q8 : mI ∈ Q8 := by
            change mI ^ 4 = 1
            rw [show mI ^ 4 = (mI * mI) * (mI * mI) by rw [pow_succ, pow_succ, pow_succ, pow_one]; group, hmI_sq]
            exact Subtype.ext (by simp [Matrix.SpecialLinearGroup.coe_mul])
          have hnmI_Q8 : -mI ∈ Q8 := by
            change (-mI) ^ 4 = 1
            have : (-mI) * (-mI) = -1 := by
              apply Subtype.ext; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, neg_mul_neg]
              exact congr_arg Subtype.val hmI_sq
            rw [show (-mI) ^ 4 = ((-mI) * (-mI)) * ((-mI) * (-mI)) by rw [pow_succ, pow_succ, pow_succ, pow_one]; group, this]
            exact Subtype.ext (by simp [Matrix.SpecialLinearGroup.coe_mul])
          have hmJ_sq : mJ * mJ = -1 := Subtype.ext (by
            simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
            rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
              (simp [mJ, Matrix.mul_apply, Fin.sum_univ_two]; try rfl))
          have hmJ_Q8 : mJ ∈ Q8 := by
            change mJ ^ 4 = 1
            rw [show mJ ^ 4 = (mJ * mJ) * (mJ * mJ) by rw [pow_succ, pow_succ, pow_succ, pow_one]; group, hmJ_sq]
            exact Subtype.ext (by simp [Matrix.SpecialLinearGroup.coe_mul])
          let f5 : Fin 5 → Q8 := ![
            ⟨1, one_pow 4⟩,
            ⟨-1, hm1_Q8⟩,
            ⟨mI, hmI_Q8⟩,
            ⟨-mI, hnmI_Q8⟩,
            ⟨mJ, hmJ_Q8⟩]
          have hm1_00 : (-1 : SL(2, ZMod 3)).1 0 0 = -1 := by change (-(1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) 0 0 = -1; simp
          have hm1_01 : (-1 : SL(2, ZMod 3)).1 0 1 = 0 := by change (-(1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) 0 1 = 0; simp
          have hnmI_00 : (-mI).1 0 0 = 0 := by change (-mI.1) 0 0 = 0; simp [mI]
          have hnmI_01 : (-mI).1 0 1 = 1 := by change (-mI.1) 0 1 = 1; simp [mI]
          have hf5_inj : Function.Injective f5 := by
            intro a b h; have h1 := congr_arg (fun z : Q8 => z.1.1) h
            have h00 := congr_fun (congr_fun h1 0) 0
            have h01 := congr_fun (congr_fun h1 0) 1
            have hm1_ne1 : (-1 : ZMod 3) ≠ 1 := fun h => by
              have h2 : (2 : ZMod 3) = 0 := by linear_combination -h
              have hv := congr_arg ZMod.val h2; change 2 = 0 at hv; omega
            have hm1_ne0 : (-1 : ZMod 3) ≠ 0 := fun h => one_ne_zero (by linear_combination -h)
            fin_cases a <;> fin_cases b <;>
              first
              | rfl
              | (exfalso
                 simp [f5] at h00 h01
                 try simp only [hm1_00, hm1_01, hnmI_00, hnmI_01] at h00 h01
                 try simp [mI, mJ] at h00 h01
                 try (first | exact hm1_ne1 h00 | exact hm1_ne1 h00.symm | exact hm1_ne1 h01 | exact hm1_ne1 h01.symm
                            | exact hm1_ne0 h00 | exact hm1_ne0 h00.symm | exact hm1_ne0 h01 | exact hm1_ne0 h01.symm
                            | exact one_ne_zero h00 | exact one_ne_zero h00.symm | exact one_ne_zero h01 | exact one_ne_zero h01.symm))
          have h5 : 5 ≤ 2 ^ k := by rw [← hk, show 5 = Nat.card (Fin 5) by simp]; exact Nat.card_le_card_of_injective f5 hf5_inj
          have hk_le : k ≤ 3 := by
            by_contra hgt; have h4 : 4 ≤ k := by omega
            have : 16 ∣ 24 := dvd_trans (Nat.pow_dvd_pow 2 h4) hdvd
            norm_num at this
          have hk_eq : k = 3 := by
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
          rw [hk, hk_eq]; rfl
        haveI : Q8.Normal := hQ8_norm
        haveI : Group.IsNilpotent Q8 := hQ8_2.isNilpotent
        have hQ8_solv : Group.IsSolvable Q8 := inferInstance
        have hquot_card : Nat.card (SL(2, ZMod 3) ⧸ Q8) = 3 := by
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup Q8
          rw [hSL_card, hQ8_card] at h1; omega
        have hquot_cyc : IsCyclic (SL(2, ZMod 3) ⧸ Q8) := isCyclic_of_prime_card (p := 3) hquot_card
        have hquot_solv : Group.IsSolvable (SL(2, ZMod 3) ⧸ Q8) := isSolvable_of_comm_sp
        have hSL_s : Group.IsSolvable (SL(2, ZMod 3)) :=
          Group.isSolvable_of_ker_le_range (f := Q8.subtype) (g := QuotientGroup.mk' Q8) (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
        let e : detH.ker ≃* SL(2, ZMod 3) :=
          { toFun := fun A => ⟨A.1.1, congr_arg Units.val A.2⟩
            invFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, Units.ext A.2⟩
            left_inv := fun _ => Subtype.ext (Units.ext rfl), right_inv := fun _ => Subtype.ext rfl
            map_mul' := fun _ _ => Subtype.ext rfl }
        exact solvable_of_surjective e.symm.surjective
      have hq_solv : Group.IsSolvable (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ⧸ detH.ker) :=
        solvable_of_surjective (QuotientGroup.quotientKerEquivRange detH).symm.surjective
      exact Group.isSolvable_of_ker_le_range (f := detH.ker.subtype) (g := QuotientGroup.mk' detH.ker) (by
        rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
    exact hH_ns inferInstance
  -- Next, show H contains ALL of SL(2, ZMod r) (from two distinct Sylow r-subgroups of order r)!
  -- First, pPart r |GL(2, ZMod r)| = r, so every Sylow r-subgroup Q of H has order r!
  have hGL_ppart : pPart r (Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod r))) = r := by
    have hGL_c : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod r)) = (r ^ 2 - 1) * (r ^ 2 - r) := by
      rw [Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]; simp
    have hfac : (r ^ 2 - 1) * (r ^ 2 - r) = r * ((r ^ 2 - 1) * (r - 1)) := by
      zify [show 1 ≤ r by omega, show 1 ≤ r ^ 2 by nlinarith, show r ≤ r ^ 2 by nlinarith]; ring
    have hndvd : ¬ r ∣ (r ^ 2 - 1) * (r - 1) := by
      intro hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have : r ∣ r ^ 2 - (r ^ 2 - 1) := Nat.dvd_sub (dvd_pow_self r two_ne_zero) h1
        rw [Nat.sub_sub_self (by nlinarith : 1 ≤ r ^ 2)] at this; exact hr.not_dvd_one this
      · exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
    have hne_rhs : (r ^ 2 - 1) * (r - 1) ≠ 0 := by
      have h1 : 0 < r ^ 2 - 1 := by
        have h4 : 4 ≤ r ^ 2 := by nlinarith
        omega
      have h2 : 0 < r - 1 := by omega
      exact Nat.mul_ne_zero h1.ne' h2.ne'
    unfold pPart; rw [hGL_c, hfac, Nat.factorization_mul hr.ne_zero hne_rhs,
      Finsupp.add_apply, hr.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero, pow_one]
  have hQ_card_r : ∀ Q : Sylow r H, Nat.card Q = r := fun Q => by
    rw [Q.card_eq_multiplicity]
    have h1 : pPart r (Nat.card H) ∣ r := by
      have h1' : pPart r (Nat.card H) ∣ pPart r (Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod r))) := by
        unfold pPart
        exact Nat.pow_dvd_pow r ((Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
          (Subgroup.card_subgroup_dvd_card H) r)
      rwa [hGL_ppart] at h1'
    have h2 : r ∣ pPart r (Nat.card H) := by
      unfold pPart; exact dvd_pow_self r (Nat.Prime.factorization_pos_of_dvd hr Nat.card_pos.ne' hrH).ne'
    exact Nat.dvd_antisymm h1 h2
  obtain ⟨Q1⟩ := (inferInstance : Nonempty (Sylow r H))
  -- Since O_r(H) = ⊥, Q1 is NOT normal in H, so ∃ Q2 : Sylow r H with Q2 ≠ Q1!
  have hex_Q2 : ∃ Q2 : Sylow r H, Q2 ≠ Q1 := by
    by_contra hall; push Not at hall
    have hQ1_norm : (Q1 : Subgroup H).Normal := by
      constructor; intro x hx g
      have hEq : g • Q1 = Q1 := hall (g • Q1)
      rw [← hEq, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨x, hx, rfl⟩
    have hQ1_le : (Q1 : Subgroup H) ≤ corePSubgroup H r := le_sSup ⟨hQ1_norm, Q1.isPGroup'⟩
    rw [hOr] at hQ1_le
    have := Subgroup.card_dvd_of_le hQ1_le; rw [hQ_card_r Q1, Subgroup.card_bot] at this; exact hr.not_dvd_one this
  obtain ⟨Q2, hQ2_ne⟩ := hex_Q2
  -- Generators u1 ∈ Q1, u2 ∈ Q2 have order r, det 1, and distinct fixed 1-D lines L1 ≠ L2 in 𝔽_r^2!
  have hunip : ∀ (Q : Sylow r H), ∃ (u : Q) (v : Fin 2 → ZMod r),
      orderOf u.1.1 = r ∧ u.1.1.det = 1 ∧ v ≠ 0 ∧ u.1.1.1.mulVec v = v ∧
      (∀ w : Fin 2 → ZMod r, u.1.1.1.mulVec w = w → ∃ c : ZMod r, w = c • v) := fun Q => by
    have hQ_cyc : IsCyclic Q := isCyclic_of_prime_card (hQ_card_r Q)
    obtain ⟨u, hu⟩ := hQ_cyc.exists_generator
    have hu_ord : orderOf u = r := by rw [orderOf_eq_card_of_forall_mem_zpowers hu, hQ_card_r Q]
    have hu_ord_G : orderOf u.1.1 = r := by rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hu_ord]
    have hu_pow_r : u.1.1 ^ r = 1 := (congr_arg (u.1.1 ^ ·) hu_ord_G).symm.trans (pow_orderOf_eq_one u.1.1)
    have hdet1 : u.1.1.det = 1 := by
      have hd1 : u.1.1.det ^ r = 1 := by rw [← map_pow, hu_pow_r, map_one]
      have hd2 : u.1.1.det ^ (r - 1) = 1 := by rw [← ZMod.card_units]; exact pow_card_eq_one
      have hcop : Nat.Coprime r (r - 1) := by
        rw [hr.coprime_iff_not_dvd]; intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hd1) (orderOf_dvd_of_pow_eq_one hd2)))
    -- (u - 1)^r = u^r - 1 = 0, so ker(u - 1) has dim = 1 (since u ≠ 1)!
    have hu_r : u.1.1.1 ^ r = 1 := by
      have hcoe : ∀ k : ℕ, (u.1.1 ^ k).1 = u.1.1.1 ^ k := fun k => by
        induction k with | zero => rfl | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, ih]
      rw [← hcoe r, hu_pow_r]; rfl
    have hnilp : (u.1.1.1 - 1) ^ r = 0 := by
      have hcomm : Commute u.1.1.1 (-1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := Commute.neg_right (Commute.one_right _)
      rw [sub_eq_add_neg, hcomm.add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Matrix.mul_one,
        Nat.sub_self, pow_zero, Matrix.mul_one, hu_r]
      have hrg : Finset.range r = Finset.range ((r - 1) + 1) := congr_arg Finset.range (Nat.sub_add_cancel hr.one_le).symm
      rw [hrg, Finset.sum_range_succ']
      simp only [pow_zero, Matrix.one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Matrix.mul_one]
      have hmid : ∑ j ∈ Finset.range (r - 1),
          u.1.1.1 ^ (j + 1) * (-1 : Matrix (Fin 2) (Fin 2) (ZMod r)) ^ (r - (j + 1)) *
            ((r.choose (j + 1) : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod r)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hdvd : r ∣ r.choose (j + 1) := prime_dvd_choose_split hr (Nat.succ_ne_zero j) (by have := Finset.mem_range.mp hj; omega)
        have hcast : ((r.choose (j + 1) : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod r)) = 0 := by
          rcases hdvd with ⟨t, ht⟩; ext i₁ j₁; simp only [Matrix.natCast_apply, Matrix.zero_apply, Matrix.diagonal_apply]
          split_ifs
          · rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]
          · simp
        rw [hcast, mul_zero]
      rw [hmid, zero_add, Odd.neg_one_pow (hr.odd_of_ne_two hr2), neg_add_cancel]
    let K1 := LinearMap.ker (Matrix.mulVecLin (u.1.1.1 - 1))
    have hK1_ne_bot : K1 ≠ ⊥ := fun hb => by
      have hker0 : ∀ k : ℕ, LinearMap.ker (Matrix.mulVecLin ((u.1.1.1 - 1) ^ k)) = ⊥ := fun k => by
        induction k with
        | zero => rw [pow_zero, eq_bot_iff]; intro v hv; change (1 : Matrix _ _ _).mulVec v = 0 at hv; simpa using hv
        | succ k ih =>
          rw [eq_bot_iff]; intro v hv; change ((u.1.1.1 - 1) ^ k * (u.1.1.1 - 1)).mulVec v = 0 at hv
          rw [← Matrix.mulVec_mulVec] at hv
          exact (Submodule.mem_bot (ZMod r)).mp (hb ▸ (Submodule.mem_bot (ZMod r)).mp (ih ▸ hv))
      have htop : LinearMap.ker (Matrix.mulVecLin ((u.1.1.1 - 1) ^ r)) = ⊤ := by rw [hnilp]; ext v; simp
      have hbt : (⊤ : Submodule (ZMod r) (Fin 2 → ZMod r)) = ⊥ := htop.symm.trans (hker0 r)
      have hmem : (Pi.single 0 (1 : ZMod r) : Fin 2 → ZMod r) ∈ (⊥ : Submodule (ZMod r) (Fin 2 → ZMod r)) := by rw [← hbt]; trivial
      exact one_ne_zero (congr_fun ((Submodule.mem_bot (ZMod r)).mp hmem) 0)
    have hK1_ne_top : K1 ≠ ⊤ := fun ht => by
      have hu1 : u.1.1 = 1 := Units.ext (by
        ext i j; have hmem : Pi.single j (1 : ZMod r) ∈ K1 := ht.symm ▸ trivial
        change (u.1.1.1 - 1).mulVec (Pi.single j 1) = 0 at hmem
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmem
        simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply] using congr_fun hmem i)
      rw [hu1, orderOf_one] at hu_ord_G; exact hr.ne_one hu_ord_G.symm
    have hK1_dim : Module.finrank (ZMod r) K1 = 1 := by
      have hpos : 0 < Module.finrank (ZMod r) K1 := Nat.pos_of_ne_zero (fun h0 => hK1_ne_bot (Submodule.finrank_eq_zero.mp h0))
      have hlt : Module.finrank (ZMod r) K1 < 2 := by
        have hle := Submodule.finrank_le K1; rw [Module.finrank_fin_fun] at hle
        by_contra hge; exact hK1_ne_top (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
      omega
    obtain ⟨v, hv_in, hv_ne⟩ : ∃ v ∈ K1, v ≠ 0 := by
      by_contra h; push Not at h; have hb : K1 = ⊥ := eq_bot_iff.mpr h; rw [hb, finrank_bot] at hK1_dim; omega
    have hsp : Submodule.span (ZMod r) {v} = K1 := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_in)) (by rw [hK1_dim, finrank_span_singleton hv_ne])
    refine ⟨u, v, hu_ord_G, hdet1, hv_ne, ?_, fun w hw => ?_⟩
    · have h1 : (u.1.1.1 - 1).mulVec v = 0 := hv_in; rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
    · have hwK : w ∈ K1 := by change (u.1.1.1 - 1).mulVec w = 0; rw [Matrix.sub_mulVec, Matrix.one_mulVec, hw, sub_self]
      rcases Submodule.mem_span_singleton.mp (hsp.symm ▸ hwK) with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  obtain ⟨u1, v1, hu1_ord, hu1_det, hv1_ne, hu1_fix, hu1_line⟩ := hunip Q1
  obtain ⟨u2, v2, hu2_ord, hu2_det, hv2_ne, hu2_fix, hu2_line⟩ := hunip Q2
  -- Show v1, v2 are linearly independent (if v2 = c • v1, then u1 and u2 both fix v1 with det 1, so they commute and generate an r-group ⇒ Q1 = Q2)!
  have hli : LinearIndependent (ZMod r) ![v1, v2] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hsum : a 0 • v1 + a 1 • v2 = 0 := by simpa [Fin.sum_univ_two] using ha
    have hnot_prop : ∀ c : ZMod r, v2 ≠ c • v1 := fun c hc => by
      -- If v2 = c • v1, then u2 also fixes v1, so both u1 and u2 lie in the upper-triangular unipotent group of order r fixing v1!
      have hc0 : c ≠ 0 := fun h0 => hv2_ne (by rw [hc, h0, zero_smul])
      have hu2_v1 : u2.1.1.1.mulVec v1 = v1 := by
        have h1 := hu2_fix; rw [hc, Matrix.mulVec_smul] at h1
        have := congr_arg (c⁻¹ • ·) h1; rwa [smul_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul, one_smul] at this
      -- Extend v1 to a basis {v1, w} of Fin 2 → ZMod r; both u1 and u2 have matrix [[1, *], [0, 1]], so u2 ∈ ⟨u1⟩, forcing Q2 = Q1!
      have hex_w : ∃ w : Fin 2 → ZMod r, v1 0 * w 1 - v1 1 * w 0 = 1 := by
        by_cases h0 : v1 0 ≠ 0
        · exact ⟨![0, (v1 0)⁻¹], by simp [mul_inv_cancel₀ h0]⟩
        · push Not at h0
          have h1 : v1 1 ≠ 0 := fun h1 => hv1_ne (by ext i; fin_cases i <;> assumption)
          exact ⟨![-(v1 1)⁻¹, 0], by simp [h0, mul_inv_cancel₀ h1]⟩
      obtain ⟨w, hw_det⟩ := hex_w
      let P_mat : Matrix.GeneralLinearGroup (Fin 2) (ZMod r) :=
        ⟨Matrix.of ![![v1 0, w 0], ![v1 1, w 1]], Matrix.of ![![w 1, -w 0], ![-v1 1, v1 0]],
          by ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination hw_det | linear_combination -hw_det | ring,
          by ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination hw_det | linear_combination -hw_det | ring⟩
      have hconj_unip : ∀ M : Matrix.GeneralLinearGroup (Fin 2) (ZMod r), M.det = 1 → M.1.mulVec v1 = v1 →
          ∃ t : ZMod r, (P_mat⁻¹ * M * P_mat).1 = Matrix.of ![![1, t], ![0, 1]] := fun M hMd hMv => by
        set N := (P_mat⁻¹ * M * P_mat).1
        have hcol0 : N.mulVec ![1, 0] = ![1, 0] := by
          have hP0 : P_mat.1.mulVec ![1, 0] = v1 := by ext i; rcases fin2_cases_sp i with rfl | rfl <;> simp [P_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          have hPi : (P_mat⁻¹).1.mulVec v1 = ![1, 0] := by
            rw [← hP0, Matrix.mulVec_mulVec, show (P_mat⁻¹).1 * P_mat.1 = 1 from congr_arg Units.val (inv_mul_cancel P_mat), Matrix.one_mulVec]
          dsimp only [N]; simp only [Units.val_mul, ← Matrix.mulVec_mulVec, hP0, hMv, hPi]
        have h00 : N 0 0 = 1 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hcol0 0
        have h10 : N 1 0 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hcol0 1
        have hdetN : N.det = 1 := by
          dsimp only [N]; simp only [Units.val_mul, Matrix.det_mul]
          have h1 : (P_mat⁻¹).1.det * P_mat.1.det = 1 := by
            rw [← Matrix.det_mul, show (P_mat⁻¹).1 * P_mat.1 = 1 from congr_arg Units.val (inv_mul_cancel P_mat), Matrix.det_one]
          have h2 : M.1.det = 1 := congr_arg Units.val hMd
          calc (P_mat⁻¹).1.det * M.1.det * P_mat.1.det = ((P_mat⁻¹).1.det * P_mat.1.det) * M.1.det := by ring
            _ = 1 := by rw [h1, h2, mul_one]
        have h11 : N 1 1 = 1 := by rw [Matrix.det_fin_two, h00, h10] at hdetN; linear_combination hdetN
        refine ⟨N 0 1, by ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp [h00, h10, h11]⟩
      obtain ⟨t1, ht1⟩ := hconj_unip u1.1.1 hu1_det hu1_fix
      obtain ⟨t2, ht2⟩ := hconj_unip u2.1.1 hu2_det hu2_v1
      have ht1_ne : t1 ≠ 0 := fun h0 => by
        rw [h0] at ht1
        have h1 : P_mat⁻¹ * u1.1.1 * P_mat = 1 := Units.ext (by rw [ht1]; ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp)
        have hu11 : u1.1.1 = 1 := by calc u1.1.1 = P_mat * (P_mat⁻¹ * u1.1.1 * P_mat) * P_mat⁻¹ := by group
          _ = 1 := by rw [h1]; group
        rw [hu11, orderOf_one] at hu1_ord; exact hr.ne_one hu1_ord.symm
      let m : ℕ := (t2 * t1⁻¹).val
      have hu2_eq : u2.1 = u1.1 ^ m := Subtype.ext (by
        have hpow : ∀ k : ℕ, (P_mat⁻¹ * u1.1.1 ^ k * P_mat).1 = Matrix.of ![![1, (k : ZMod r) * t1], ![0, 1]] := fun k => by
          induction k with
          | zero => simp; ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp
          | succ k ih =>
            have hstep : P_mat⁻¹ * u1.1.1 ^ (k + 1) * P_mat = (P_mat⁻¹ * u1.1.1 ^ k * P_mat) * (P_mat⁻¹ * u1.1.1 * P_mat) := by
              rw [pow_succ]; group
            rw [hstep, Units.val_mul, ih, ht1]; ext i j
            rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring
        have hconj_eq : P_mat⁻¹ * u2.1.1 * P_mat = P_mat⁻¹ * u1.1.1 ^ m * P_mat := Units.ext (by
          rw [ht2, hpow m]; dsimp only [m]; rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ht1_ne, mul_one])
        calc u2.1.1 = P_mat * (P_mat⁻¹ * u2.1.1 * P_mat) * P_mat⁻¹ := by group
          _ = P_mat * (P_mat⁻¹ * u1.1.1 ^ m * P_mat) * P_mat⁻¹ := by rw [hconj_eq]
          _ = u1.1.1 ^ m := by group)
      have hQ2_le_Q1 : (Q2 : Subgroup H) ≤ (Q1 : Subgroup H) := by
        have hgen2 : Subgroup.zpowers u2.1 = (Q2 : Subgroup H) := Subgroup.eq_of_le_of_card_ge
          (Subgroup.zpowers_le.mpr u2.2) (by rw [Nat.card_zpowers, ← Subgroup.orderOf_coe (H := H) u2.1, hu2_ord, hQ_card_r Q2])
        rw [← hgen2, Subgroup.zpowers_le, hu2_eq]; exact (Q1 : Subgroup H).pow_mem u1.2 m
      exact hQ2_ne (Sylow.ext (Subgroup.eq_of_le_of_card_ge hQ2_le_Q1 (by rw [hQ_card_r Q1, hQ_card_r Q2])))
    by_cases ha1 : a 1 = 0
    · rw [ha1, zero_smul, add_zero] at hsum
      have ha0 : a 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hv1_ne
      intro i; fin_cases i <;> assumption
    · exfalso; apply hnot_prop (-(a 0 / a 1))
      have h1 : a 1 • v2 = -(a 0 • v1) := eq_neg_of_add_eq_zero_right hsum
      have h2 := congr_arg ((a 1)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ ha1, one_smul, smul_neg, smul_smul] at h2
      rw [h2, ← neg_smul]; congr 1; field_simp [ha1]
  -- Conjugate H by change-of-basis matrix P = [v1, v2] ∈ GL(2, ZMod r): then H' := P⁻¹ H P contains ALL of SL(2, ZMod r)!
  let b12 : Module.Basis (Fin 2) (ZMod r) (Fin 2 → ZMod r) :=
    Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun])).ge
  let P_gl : Matrix.GeneralLinearGroup (Fin 2) (ZMod r) :=
    ⟨Matrix.of ![![v1 0, v2 0], ![v1 1, v2 1]], (Matrix.of ![![v1 0, v2 0], ![v1 1, v2 1]])⁻¹,
      Matrix.mul_nonsing_inv _ (by
        have hdet_ne : (Matrix.of ![![v1 0, v2 0], ![v1 1, v2 1]]).det ≠ 0 := by
          intro h0
          obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
          have hlin : c 0 • v1 + c 1 • v2 = 0 := by
            ext i; have := congr_fun hc0 i; rcases fin2_cases_sp i with rfl | rfl <;>
              (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at this;
               simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linear_combination this)
          have h0' := Fintype.linearIndependent_iff.mp hli c (by simpa [Fin.sum_univ_two] using hlin)
          exact hc_ne (funext h0')
        exact isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.nonsing_inv_mul _ (by
        have hdet_ne : (Matrix.of ![![v1 0, v2 0], ![v1 1, v2 1]]).det ≠ 0 := by
          intro h0
          obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
          have hlin : c 0 • v1 + c 1 • v2 = 0 := by
            ext i; have := congr_fun hc0 i; rcases fin2_cases_sp i with rfl | rfl <;>
              (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at this;
               simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linear_combination this)
          have h0' := Fintype.linearIndependent_iff.mp hli c (by simpa [Fin.sum_univ_two] using hlin)
          exact hc_ne (funext h0')
        exact isUnit_iff_ne_zero.mpr hdet_ne)⟩
  let H' : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod r)) := H.map (MulAut.conj P_gl⁻¹).toMonoidHom
  have eHH' : H ≃* H' := H.equivMapOfInjective (MulAut.conj P_gl⁻¹).toMonoidHom (MulAut.conj P_gl⁻¹).injective
  have hSL_le_H' : ∀ A : SL(2, ZMod r), Matrix.SpecialLinearGroup.toGL A ∈ H' := by
    -- P_gl⁻¹ * u1 * P_gl = [[1, t1], [0, 1]] (t1 ≠ 0) and P_gl⁻¹ * u2 * P_gl = [[1, 0], [t2, 1]] (t2 ≠ 0)!
    have hP_e0 : P_gl.1.mulVec ![1, 0] = v1 := by ext i; rcases fin2_cases_sp i with rfl | rfl <;> simp [P_gl, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hP_e1 : P_gl.1.mulVec ![0, 1] = v2 := by ext i; rcases fin2_cases_sp i with rfl | rfl <;> simp [P_gl, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hPi_v1 : (P_gl⁻¹).1.mulVec v1 = ![1, 0] := by
      rw [← hP_e0, Matrix.mulVec_mulVec, show (P_gl⁻¹).1 * P_gl.1 = 1 from congr_arg Units.val (inv_mul_cancel P_gl), Matrix.one_mulVec]
    have hPi_v2 : (P_gl⁻¹).1.mulVec v2 = ![0, 1] := by
      rw [← hP_e1, Matrix.mulVec_mulVec, show (P_gl⁻¹).1 * P_gl.1 = 1 from congr_arg Units.val (inv_mul_cancel P_gl), Matrix.one_mulVec]
    set U1 := P_gl⁻¹ * u1.1.1 * P_gl
    set U2 := P_gl⁻¹ * u2.1.1 * P_gl
    have hU1_mem : U1 ∈ H' := ⟨u1.1.1, u1.1.2, by simp [U1, MulAut.conj_apply]⟩
    have hU2_mem : U2 ∈ H' := ⟨u2.1.1, u2.1.2, by simp [U2, MulAut.conj_apply]⟩
    have hU1_form : ∃ t1 : ZMod r, t1 ≠ 0 ∧ U1.1 = Matrix.of ![![1, t1], ![0, 1]] := by
      have hcol : U1.1.mulVec ![1, 0] = ![1, 0] := by dsimp only [U1]; simp only [Units.val_mul, ← Matrix.mulVec_mulVec, hP_e0, hu1_fix, hPi_v1]
      have h00 : U1.1 0 0 = 1 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hcol 0
      have h10 : U1.1 1 0 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hcol 1
      have hdet : U1.1.det = 1 := by
        have hdet_u1 : u1.1.1.1.det = 1 := congr_arg Units.val hu1_det
        dsimp only [U1]; rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hdet_u1, mul_one,
          ← Matrix.det_mul, show (P_gl⁻¹).1 * P_gl.1 = 1 from congr_arg Units.val (inv_mul_cancel P_gl), Matrix.det_one]
      have h11 : U1.1 1 1 = 1 := by rw [Matrix.det_fin_two, h00, h10] at hdet; linear_combination hdet
      have h01 : U1.1 0 1 ≠ 0 := fun h0 => by
        have h1 : U1 = 1 := Units.ext (by ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp [h00, h10, h11, h0])
        have : u1.1.1 = 1 := by calc u1.1.1 = P_gl * U1 * P_gl⁻¹ := by dsimp only [U1]; group
          _ = 1 := by rw [h1]; group
        rw [this, orderOf_one] at hu1_ord; exact hr.ne_one hu1_ord.symm
      exact ⟨U1.1 0 1, h01, by ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp [h00, h10, h11]⟩
    have hU2_form : ∃ t2 : ZMod r, t2 ≠ 0 ∧ U2.1 = Matrix.of ![![1, 0], ![t2, 1]] := by
      have hcol : U2.1.mulVec ![0, 1] = ![0, 1] := by dsimp only [U2]; simp only [Units.val_mul, ← Matrix.mulVec_mulVec, hP_e1, hu2_fix, hPi_v2]
      have h01 : U2.1 0 1 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hcol 0
      have h11 : U2.1 1 1 = 1 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hcol 1
      have hdet : U2.1.det = 1 := by
        have hdet_u2 : u2.1.1.1.det = 1 := congr_arg Units.val hu2_det
        dsimp only [U2]; rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hdet_u2, mul_one,
          ← Matrix.det_mul, show (P_gl⁻¹).1 * P_gl.1 = 1 from congr_arg Units.val (inv_mul_cancel P_gl), Matrix.det_one]
      have h00 : U2.1 0 0 = 1 := by rw [Matrix.det_fin_two, h01, h11] at hdet; linear_combination hdet
      have h10 : U2.1 1 0 ≠ 0 := fun h0 => by
        have h1 : U2 = 1 := Units.ext (by ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp [h00, h01, h11, h0])
        have : u2.1.1 = 1 := by calc u2.1.1 = P_gl * U2 * P_gl⁻¹ := by dsimp only [U2]; group
          _ = 1 := by rw [h1]; group
        rw [this, orderOf_one] at hu2_ord; exact hr.ne_one hu2_ord.symm
      exact ⟨U2.1 1 0, h10, by ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp [h00, h01, h11]⟩
    obtain ⟨t1, ht1_ne, ht1⟩ := hU1_form
    obtain ⟨t2, ht2_ne, ht2⟩ := hU2_form
    let ep (c : ZMod r) : SL(2, ZMod r) := ⟨Matrix.of ![![1, c], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
    let em (c : ZMod r) : SL(2, ZMod r) := ⟨Matrix.of ![![1, 0], ![c, 1]], by rw [Matrix.det_fin_two]; simp⟩
    have hep_H' : ∀ c : ZMod r, Matrix.SpecialLinearGroup.toGL (ep c) ∈ H' := fun c => by
      have hpow : ∀ k : ℕ, (U1 ^ k).1 = Matrix.of ![![1, (k : ZMod r) * t1], ![0, 1]] := fun k => by
        induction k with
        | zero => ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp
        | succ k ih => rw [pow_succ, Units.val_mul, ih, ht1]; ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring
      have heq : Matrix.SpecialLinearGroup.toGL (ep c) = U1 ^ (c * t1⁻¹).val := Units.ext (by
        rw [hpow, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ht1_ne, mul_one]; rfl)
      rw [heq]; exact H'.pow_mem hU1_mem _
    have hem_H' : ∀ c : ZMod r, Matrix.SpecialLinearGroup.toGL (em c) ∈ H' := fun c => by
      have hpow : ∀ k : ℕ, (U2 ^ k).1 = Matrix.of ![![1, 0], ![(k : ZMod r) * t2, 1]] := fun k => by
        induction k with
        | zero => ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp
        | succ k ih => rw [pow_succ, Units.val_mul, ih, ht2]; ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring
      have heq : Matrix.SpecialLinearGroup.toGL (em c) = U2 ^ (c * t2⁻¹).val := Units.ext (by
        rw [hpow, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ht2_ne, mul_one]; rfl)
      rw [heq]; exact H'.pow_mem hU2_mem _
    let wMat (u : (ZMod r)ˣ) : SL(2, ZMod r) :=
      ⟨Matrix.of ![![0, (u : ZMod r)], ![-(u : ZMod r)⁻¹, 0]], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          zero_mul, zero_sub, mul_neg, neg_neg, mul_inv_cancel₀ u.ne_zero]⟩
    let dMat (u : (ZMod r)ˣ) : SL(2, ZMod r) :=
      ⟨Matrix.diagonal ![(u : ZMod r), (u : ZMod r)⁻¹], by
        rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact mul_inv_cancel₀ u.ne_zero⟩
    have hw_H' : ∀ u : (ZMod r)ˣ, Matrix.SpecialLinearGroup.toGL (wMat u) ∈ H' := fun u => by
      have heq : wMat u = ep (u : ZMod r) * em (-(u : ZMod r)⁻¹) * ep (u : ZMod r) := Subtype.ext (by
        simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
        rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
          (simp only [wMat, ep, em, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons];
           field_simp [u.ne_zero]; ring))
      rw [heq, map_mul, map_mul]; exact H'.mul_mem (H'.mul_mem (hep_H' _) (hem_H' _)) (hep_H' _)
    have hd_H' : ∀ u : (ZMod r)ˣ, Matrix.SpecialLinearGroup.toGL (dMat u) ∈ H' := fun u => by
      have heq : dMat u = wMat u * wMat (-1) := Subtype.ext (by
        simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
        rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
          simp only [dMat, wMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, zero_ne_one, one_ne_zero,
            Units.val_neg, Units.val_one, inv_neg, inv_one, neg_neg, neg_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg, neg_mul, one_mul])
      rw [heq, map_mul]; exact H'.mul_mem (hw_H' u) (hw_H' (-1))
    intro A
    by_cases h10 : A.1 1 0 = 0
    · have h00 : A.1 0 0 ≠ 0 := fun h0 => by have hd := A.2; rw [Matrix.det_fin_two, h0, h10] at hd; simp at hd
      let u := Units.mk0 (A.1 0 0) h00
      have h11 : A.1 1 1 = (u : ZMod r)⁻¹ := by
        have hd := A.2; rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
        change A.1 1 1 = (A.1 0 0)⁻¹
        apply mul_left_cancel₀ h00; rw [hd, mul_inv_cancel₀ h00]
      have heq : A = ep (A.1 0 1 * A.1 0 0) * dMat u := Subtype.ext (by
        simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
        rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl
        · simp [ep, dMat, u, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [ep, dMat, u, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [h00]
        · simp [ep, dMat, u, Matrix.mul_apply, Fin.sum_univ_two, h10]
        · simp [ep, dMat, u, Matrix.mul_apply, Fin.sum_univ_two, h11])
      rw [heq, map_mul]; exact H'.mul_mem (hep_H' _) (hd_H' u)
    · let u := (Units.mk0 (-A.1 1 0) (neg_ne_zero.mpr h10))⁻¹
      have heq : A = ep (A.1 0 0 * (A.1 1 0)⁻¹) * dMat u * wMat 1 * ep (A.1 1 1 * (A.1 1 0)⁻¹) := Subtype.ext (by
        have hdet : A.1 0 0 * A.1 1 1 = 1 + A.1 0 1 * A.1 1 0 := eq_add_of_sub_eq (by rw [← Matrix.det_fin_two]; exact A.2)
        simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
        rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl
        · simp only [ep, dMat, wMat, u, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.diagonal_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, zero_ne_one, one_ne_zero,
            Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one]
          field_simp [h10]; ring
        · simp only [ep, dMat, wMat, u, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.diagonal_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, zero_ne_one, one_ne_zero,
            Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one]
          field_simp [h10]
          trans (A.1 1 0 * (A.1 0 0 * A.1 1 1) - A.1 1 0)
          · rw [hdet]; ring
          · ring
        · simp only [ep, dMat, wMat, u, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.diagonal_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, zero_ne_one, one_ne_zero,
            Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one]
          field_simp [h10]; ring
        · simp only [ep, dMat, wMat, u, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.diagonal_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, zero_ne_one, one_ne_zero,
            Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one]
          field_simp [h10]; ring)
      rw [heq, map_mul, map_mul, map_mul]; exact H'.mul_mem (H'.mul_mem (H'.mul_mem (hep_H' _) (hd_H' u)) (hw_H' 1)) (hep_H' _)
  -- Now inspect det(H') ≤ (ZMod r)ˣ!
  have hH'_R : HasPropertyR H' := hasPropertyR_of_mulEquiv eHH'.symm hH_R
  have hH'_F : HasConditionF H' := hasConditionF_of_mulEquiv eHH'.symm hF
  let detMap : H' →* (ZMod r)ˣ := Matrix.GeneralLinearGroup.det.comp H'.subtype
  -- 1. No odd prime q divides |detMap.range| (else c • I_2 ∈ H' of order q commutes with Q_8 ≤ SL(2, r) ≤ H', violating hH'_F)!
  have hdet_2grp : IsPGroup 2 detMap.range := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [IsPGroup.iff_card]; by_contra hnot
    have hdiv := Nat.ordProj_dvd (Nat.card detMap.range) 2
    set m := Nat.card detMap.range / 2 ^ (Nat.card detMap.range).factorization 2
    have hm_ne1 : m ≠ 1 := fun h1 => hnot ⟨_, by
      have hmul := Nat.mul_div_cancel' hdiv
      change 2 ^ (Nat.card detMap.range).factorization 2 * m = Nat.card detMap.range at hmul
      rw [h1, mul_one] at hmul; exact hmul.symm⟩
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm_ne1
    have hq2 : q ≠ 2 := fun h2 => by
      subst h2; have hmul := Nat.mul_div_cancel' hdiv
      change 2 ^ (Nat.card detMap.range).factorization 2 * m = Nat.card detMap.range at hmul
      have h2p : 2 ^ ((Nat.card detMap.range).factorization 2 + 1) ∣ Nat.card detMap.range := by
        rcases hqm with ⟨s, hs⟩
        refine ⟨s, ?_⟩
        calc Nat.card detMap.range = 2 ^ (Nat.card detMap.range).factorization 2 * m := hmul.symm
          _ = 2 ^ (Nat.card detMap.range).factorization 2 * (2 * s) := by rw [hs]
          _ = 2 ^ ((Nat.card detMap.range).factorization 2 + 1) * s := by rw [pow_succ]; ring
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mp h2p; omega
    haveI : Fact q.Prime := ⟨hq⟩
    obtain ⟨d_u, hd_ord⟩ := exists_prime_orderOf_dvd_natCard q (dvd_trans hqm (Nat.div_dvd_of_dvd hdiv))
    have hd_q : d_u.1 ^ q = 1 := congr_arg Subtype.val (hd_ord ▸ pow_orderOf_eq_one d_u)
    let c_u : (ZMod r)ˣ := d_u.1 ^ ((q + 1) / 2)
    have hc_sq : c_u ^ 2 = d_u.1 := by
      dsimp only [c_u]; rw [← pow_mul, Nat.div_mul_cancel (by rcases hq.odd_of_ne_two hq2 with ⟨t, ht⟩; omega),
        pow_succ, hd_q, one_mul]
    have hc_ord : orderOf c_u = q := by
      have hq_pow : c_u ^ q = 1 := by dsimp only [c_u]; rw [← pow_mul, mul_comm, pow_mul, hd_q, one_pow]
      have hne1 : c_u ≠ 1 := fun h => by
        rw [h, one_pow] at hc_sq; have : orderOf d_u = 1 := by rw [← Subgroup.orderOf_coe, ← hc_sq, orderOf_one]
        rw [hd_ord] at this; exact hq.ne_one this
      exact orderOf_eq_prime hq_pow hne1
    have hscal_mem : Units.map (Matrix.scalar (Fin 2)).toMonoidHom c_u ∈ H' := by
      rcases d_u.2 with ⟨M, hM⟩
      have hdetM : M.1.det = c_u ^ 2 := hM.trans hc_sq.symm
      let A_sl : SL(2, ZMod r) := ⟨((c_u⁻¹ : (ZMod r)ˣ) : ZMod r) • M.1.1, by
        rw [Matrix.det_smul, Fintype.card_fin]; change ((c_u⁻¹ : (ZMod r)ˣ) : ZMod r) ^ 2 * (M.1.det : ZMod r) = 1
        rw [hdetM, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 c_u.ne_zero)]⟩
      have heq : Units.map (Matrix.scalar (Fin 2)).toMonoidHom c_u = M.1 * (Matrix.SpecialLinearGroup.toGL A_sl)⁻¹ := Units.ext (by
        have hAinv : (Matrix.SpecialLinearGroup.toGL A_sl)⁻¹.1 = (c_u : ZMod r) • (M.1⁻¹).1 := by
          have hmul : ((c_u : ZMod r) • (M.1⁻¹).1) * A_sl.1 = 1 := by
            change ((c_u : ZMod r) • (M.1⁻¹).1) * (((c_u⁻¹ : (ZMod r)ˣ) : ZMod r) • M.1.1) = 1
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
            exact congr_arg Units.val (inv_mul_cancel M.1)
          have h2 := congr_arg (· * (Matrix.SpecialLinearGroup.toGL A_sl)⁻¹.1) hmul
          rw [Matrix.mul_assoc, show A_sl.1 * (Matrix.SpecialLinearGroup.toGL A_sl)⁻¹.1 = 1 from congr_arg Units.val (mul_inv_cancel (Matrix.SpecialLinearGroup.toGL A_sl)),
            Matrix.mul_one, Matrix.one_mul] at h2; exact h2.symm
        rw [Units.val_mul, hAinv, Matrix.mul_smul, show M.1.1 * (M.1⁻¹).1 = 1 from congr_arg Units.val (mul_inv_cancel M.1)]
        ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp [Matrix.scalar_apply])
      rw [heq]; exact H'.mul_mem M.2 (H'.inv_mem (hSL_le_H' A_sl))
    -- Scalar c_u • I_2 ∈ H' (order q) commutes with Q_8 ≤ SL(2, ZMod r) ≤ H', violating hH'_F!
    -- Build Q_8 ≤ SL(2, ZMod r) via exists_q8_in_sl3 (2×2 top-left block) or directly from a^2 + b^2 = -1!
    obtain ⟨φQ3, hφQ3_inj⟩ := exists_q8_in_sl3 r hr2
    -- Even faster: SL(2, ZMod r) has noncyclic Sylow 2-subgroup Q_{2^k} (since -I is unique involution and 8 ∣ |SL_2(r)|)!
    -- Actually c_u • I_2 commutes with ALL of SL(2, ZMod r), whose Sylow 2-subgroup is noncyclic (contains Q_8 since 8 ∣ r(r^2-1) and SL_2(r) is nonsolvable? No, directly: 8 ∣ |SL_2(r)| and SL_2(r) has an element of order 4 not in a cyclic Sylow 2 — use our 2×2 Q_8 directly from a^2 + b^2 = -1)!
    let scalH' : H' := ⟨Units.map (Matrix.scalar (Fin 2)).toMonoidHom c_u, hscal_mem⟩
    have hscal_ord : orderOf scalH' = q := by
      have h1 : scalH' ^ q = 1 := Subtype.ext (Units.ext (by
        change (Units.map (Matrix.scalar (Fin 2)).toMonoidHom c_u ^ q).1 = 1
        rw [← map_pow, ← hc_ord, pow_orderOf_eq_one, map_one]; rfl))
      have hne : scalH' ≠ 1 := fun h => by
        have h00 := congr_fun (congr_fun (congr_arg (fun z : H' => z.1.1) h) 0) 0
        simp [scalH', Matrix.scalar_apply] at h00
        rw [h00, orderOf_one] at hc_ord; exact hq.ne_one hc_ord.symm
      exact orderOf_eq_prime h1 hne
    -- Every Sylow 2-subgroup of SL(2, ZMod r) embeds into C_{H'}(scalH'), so by hH'_F it must be cyclic —
    -- contradicting that SL(2, ZMod r) has two non-commuting elements of order 4 (from Q_8)!
    have hSL_in_C : ∀ A : SL(2, ZMod r), (⟨Matrix.SpecialLinearGroup.toGL A, hSL_le_H' A⟩ : H') ∈ Subgroup.centralizer ({scalH'} : Set H') := fun A =>
      Subgroup.mem_centralizer_iff.mpr fun _ h1 => h1 ▸ Subtype.ext (Units.ext (by
        change Matrix.scalar (Fin 2) (c_u : ZMod r) * A.1 = A.1 * Matrix.scalar (Fin 2) (c_u : ZMod r)
        ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
          simp [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]))
    obtain ⟨SySL⟩ := (inferInstance : Nonempty (Sylow 2 (SL(2, ZMod r))))
    let emb2 : SySL →* Subgroup.centralizer ({scalH'} : Set H') :=
      { toFun := fun A => ⟨⟨Matrix.SpecialLinearGroup.toGL A.1, hSL_le_H' A.1⟩, hSL_in_C A.1⟩
        map_one' := Subtype.ext (Subtype.ext (map_one _))
        map_mul' := fun _ _ => Subtype.ext (Subtype.ext (map_mul _ _ _)) }
    have hemb2_inj : Function.Injective emb2 := fun a b h =>
      Subtype.ext (Subtype.ext (congr_arg (fun z : Subgroup.centralizer ({scalH'} : Set H') => z.1.1.1) h))
    obtain ⟨SyC, hSyC⟩ := (SySL.isPGroup'.of_surjective _ emb2.rangeRestrict_surjective).exists_le_sylow
    have h2_dvd_H' : 2 ∣ Nat.card H' := by
      have h1 : Nat.card (SL(2, ZMod r)) ∣ Nat.card H' := by
        let fSL : SL(2, ZMod r) →* H' := { toFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, hSL_le_H' A⟩, map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
        have hinj : Function.Injective fSL := fun a b h => Subtype.ext (congr_arg (fun z : H' => z.1.1) h)
        rw [Nat.card_congr (MulEquiv.ofBijective fSL.rangeRestrict ⟨fun a b h => hinj (congr_arg Subtype.val h), fSL.rangeRestrict_surjective⟩).toEquiv]
        exact Subgroup.card_subgroup_dvd_card fSL.range
      rw [card_SL2_zmod r] at h1
      have h2_sl : 2 ∣ r * (r ^ 2 - 1) := by
        have hodd_r : ∃ t, r = 2 * t + 1 := hr.odd_of_ne_two hr2
        rcases hodd_r with ⟨t, ht⟩
        have : 2 ∣ r ^ 2 - 1 := ⟨2 * t ^ 2 + 2 * t, by rw [ht]; zify [show 1 ≤ (2 * t + 1) ^ 2 by nlinarith]; ring⟩
        exact dvd_mul_of_dvd_right this r
      exact dvd_trans h2_sl h1
    have hSyC_cyc : IsCyclic SyC := (hasConditionF_tfae_proved.1.mp hH'_F 2 Nat.prime_two h2_dvd_H') scalH'
      (fun h => by rw [h, orderOf_one] at hscal_ord; exact hq.ne_one hscal_ord.symm)
      (by rw [hscal_ord]; exact (hq.coprime_iff_not_dvd.mpr (fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)))) SyC
    have hSySL_cyc : IsCyclic SySL := isCyclic_of_injective_hom_sp hSyC_cyc
      ⟨⟨fun a => ⟨emb2 a, hSyC ⟨a, rfl⟩⟩, Subtype.ext (map_one emb2)⟩, fun _ _ => Subtype.ext (map_mul emb2 _ _)⟩
      (fun a b h => hemb2_inj (congr_arg Subtype.val h))
    -- Yet SL(2, ZMod r) is NOT cyclic-Sylow-2 (in fact SL(2, ZMod r) has P2 nonabelian: [[0, -1], [1, 0]] and [[a, b], [b, -a]] don't commute)!
    -- Even faster: SL(2, ZMod r) has 2-element [[0, -1], [1, 0]] and [[a, b], [b, -a]] both of order 4 not commuting ⇒ Sylow 2 is nonabelian!
    -- Wait: two elements of order 4 generating a subgroup of order 8 in SL(2, ZMod r) conjugate into SySL!
    obtain ⟨a, b, hab⟩ : ∃ a b : ZMod r, a ^ 2 + b ^ 2 = -1 := by
      let S_sq : Finset (ZMod r) := Finset.univ.image (fun x : ZMod r => x ^ 2)
      let T_sq : Finset (ZMod r) := Finset.univ.image (fun x : ZMod r => -1 - x ^ 2)
      have hS_c : (r + 1) / 2 ≤ S_sq.card := by
        have hle : Fintype.card (ZMod r) ≤ 2 * S_sq.card := by
          have h1 : (Finset.univ : Finset (ZMod r)) = S_sq.biUnion (fun s => Finset.univ.filter (fun x : ZMod r => x ^ 2 = s)) := by ext x; simp [S_sq]
          rw [← Finset.card_univ, h1]
          calc (S_sq.biUnion _).card ≤ ∑ s ∈ S_sq, (Finset.univ.filter (fun x : ZMod r => x ^ 2 = s)).card := Finset.card_biUnion_le
            _ ≤ ∑ _s ∈ S_sq, 2 := Finset.sum_le_sum fun s _ => by
                by_cases hne : (Finset.univ.filter (fun x : ZMod r => x ^ 2 = s)).Nonempty
                · obtain ⟨x0, hx0⟩ := hne
                  have hsub : Finset.univ.filter (fun x : ZMod r => x ^ 2 = s) ⊆ {x0, -x0} := fun x hx => by
                    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx0).2.symm) with rfl | rfl <;> simp
                  exact (Finset.card_le_card hsub).trans Finset.card_le_two
                · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
            _ = 2 * S_sq.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        rw [ZMod.card] at hle; omega
      have hT_c : T_sq.card = S_sq.card := by
        rw [show T_sq = S_sq.image (fun s => -1 - s) by ext y; simp [T_sq, S_sq],
          Finset.card_image_of_injective _ (fun u v h => by linear_combination -h)]
      have hnd : ¬ Disjoint S_sq T_sq := fun hd => by
        have h1 := Finset.card_union_of_disjoint hd; have h2 := Finset.card_le_univ (S_sq ∪ T_sq)
        rw [h1, hT_c, ZMod.card] at h2; rcases hr.odd_of_ne_two hr2 with ⟨t, ht⟩; omega
      rw [Finset.not_disjoint_iff] at hnd; rcases hnd with ⟨z, hzS, hzT⟩
      rcases Finset.mem_image.mp hzS with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp hzT with ⟨b, _, hb⟩
      exact ⟨a, b, by linear_combination -hb⟩
    let mI : SL(2, ZMod r) := ⟨Matrix.of ![![a, b], ![b, -a]], by rw [Matrix.det_fin_two]; simp; linear_combination -hab⟩
    let mJ : SL(2, ZMod r) := ⟨Matrix.of ![![0, -1], ![1, 0]], by rw [Matrix.det_fin_two]; simp⟩
    have hI2 : mI * mI = -1 := Subtype.ext (by simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp [mI, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination hab | ring)
    have hJ2 : mJ * mJ = -1 := Subtype.ext (by simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp [mJ, Matrix.mul_apply, Fin.sum_univ_two])
    have hIJ_anti : mI * mJ = -(mJ * mI) := Subtype.ext (by
      change mI.1 * mJ.1 = -(mJ.1 * mI.1)
      ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
        simp [mI, mJ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
    let Q8_sl : Subgroup (SL(2, ZMod r)) :=
      { carrier := {1, -1, mI, -mI, mJ, -mJ, mI * mJ, -(mI * mJ)}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have hm1 : (-1 : SL(2, ZMod r)) * (-1) = 1 := Subtype.ext (by simp [Matrix.SpecialLinearGroup.coe_mul])
          have hJI : mJ * mI = -(mI * mJ) := by rw [hIJ_anti]; apply Subtype.ext; simp
          have hIJI : mI * (mJ * mI) = mJ := by
            rw [hJI]; apply Subtype.ext
            simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg, ← Matrix.mul_assoc]
            have : mI.1 * mI.1 = -1 := congr_arg Subtype.val hI2
            rw [this, Matrix.neg_mul, Matrix.one_mul, neg_neg]
          have hJIJ : mJ * (mI * mJ) = mI := by
            apply Subtype.ext
            simp only [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc]
            have h1 : mJ.1 * mI.1 = -(mI.1 * mJ.1) := congr_arg Subtype.val hJI
            have h2 : mJ.1 * mJ.1 = -1 := congr_arg Subtype.val hJ2
            rw [h1, Matrix.neg_mul, Matrix.mul_assoc, h2, Matrix.mul_neg, Matrix.mul_one, neg_neg]
          have hK2 : (mI * mJ) * (mI * mJ) = -1 := by
            calc mI * mJ * (mI * mJ) = mI * (mJ * mI) * mJ := by group
              _ = mI * (-(mI * mJ)) * mJ := by rw [hJI]
              _ = -((mI * mI) * (mJ * mJ)) := by apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
              _ = -1 := by rw [hI2, hJ2]; apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul]
          have hIJ_I : mI * mJ * mI = mJ := by rw [mul_assoc, hIJI]
          have hIJ_J : mI * mJ * mJ = -mI := by rw [mul_assoc, hJ2]; apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul]
          have hI_IJ : mI * (mI * mJ) = -mJ := by rw [← mul_assoc, hI2]; apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul]
          rintro x y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mul_one, one_mul, mul_neg, neg_mul, neg_neg,
              hm1, hI2, hJ2, hJI, hK2, hIJ_I, hIJ_J, hI_IJ, hJIJ, true_or, or_true]
        inv_mem' := by
          have hIinv : mI⁻¹ = -mI := inv_eq_of_mul_eq_one_left (by
            apply Subtype.ext; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul]
            rw [show mI.1 * mI.1 = -1 from congr_arg Subtype.val hI2, neg_neg]; rfl)
          have hJinv : mJ⁻¹ = -mJ := inv_eq_of_mul_eq_one_left (by
            apply Subtype.ext; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul]
            rw [show mJ.1 * mJ.1 = -1 from congr_arg Subtype.val hJ2, neg_neg]; rfl)
          have hKinv : (mI * mJ)⁻¹ = -(mI * mJ) := inv_eq_of_mul_eq_one_left (by
            rw [neg_mul]; apply Subtype.ext; simp only [Matrix.SpecialLinearGroup.coe_neg]
            have : (mI * mJ) * (mI * mJ) = -1 := by
              calc mI * mJ * (mI * mJ) = mI * (mJ * mI) * mJ := by group
                _ = mI * (-(mI * mJ)) * mJ := by rw [hIJ_anti]; apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul]
                _ = -((mI * mI) * (mJ * mJ)) := by apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
                _ = -1 := by rw [hI2, hJ2]; apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul]
            rw [congr_arg Subtype.val this]; simp)
          rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
            simp [hIinv, hJinv, hKinv] }
    have hQ8_2 : IsPGroup 2 Q8_sl := by
      intro ⟨x, hx⟩; refine ⟨2, ?_⟩
      apply Subtype.ext; change x ^ 4 = 1
      have hm1 : (-1 : SL(2, ZMod r)) ^ 2 = 1 := Subtype.ext (by rw [sq, Matrix.SpecialLinearGroup.coe_mul]; simp)
      have h4 : ∀ A : SL(2, ZMod r), A * A = -1 → A ^ 4 = 1 := fun A hA => by
        rw [show A ^ 4 = (A * A) * (A * A) by rw [pow_succ, pow_succ, pow_succ, pow_one]; group, hA, ← sq, hm1]
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_pow 4
      · rw [show (-1 : SL(2, ZMod r)) ^ 4 = ((-1) ^ 2) ^ 2 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul], hm1, one_pow]
      · exact h4 mI hI2
      · exact h4 (-mI) (by apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, hI2])
      · exact h4 mJ hJ2
      · exact h4 (-mJ) (by apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, hJ2])
      · exact h4 (mI * mJ) (by
          have hJI : mJ * mI = -(mI * mJ) := by rw [hIJ_anti]; apply Subtype.ext; simp
          calc mI * mJ * (mI * mJ) = mI * (mJ * mI) * mJ := by group
            _ = mI * (-(mI * mJ)) * mJ := by rw [hJI]
            _ = -((mI * mI) * (mJ * mJ)) := by apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
            _ = -1 := by rw [hI2, hJ2]; apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul])
      · exact h4 (-(mI * mJ)) (by
          have hJI : mJ * mI = -(mI * mJ) := by rw [hIJ_anti]; apply Subtype.ext; simp
          have hsq : (mI * mJ) * (mI * mJ) = -1 := by
            calc mI * mJ * (mI * mJ) = mI * (mJ * mI) * mJ := by group
              _ = mI * (-(mI * mJ)) * mJ := by rw [hJI]
              _ = -((mI * mI) * (mJ * mJ)) := by apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
              _ = -1 := by rw [hI2, hJ2]; apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul]
          apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, hsq])
    obtain ⟨Sy2, hQ8_le⟩ := hQ8_2.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (SL(2, ZMod r)) SySL Sy2
    rw [← hg] at hQ8_le
    have hSy2_ab : IsMulCommutative (g • SySL : Sylow 2 (SL(2, ZMod r))) := by
      have hSy2_cyc : IsCyclic (g • SySL : Sylow 2 (SL(2, ZMod r))) := by
        let eC : SySL ≃* (g • SySL : Sylow 2 (SL(2, ZMod r))) :=
          { toFun := fun x => ⟨g * x.1 * g⁻¹, by rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨x.1, x.2, rfl⟩⟩
            invFun := fun x => ⟨g⁻¹ * x.1 * g, by
              set y := x.1
              have hx : y ∈ ((g • SySL : Sylow 2 (SL(2, ZMod r))) : Subgroup (SL(2, ZMod r))) := x.2
              rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hx
              rcases hx with ⟨a, ha, hax⟩
              have heq : g⁻¹ * y * g = a := by rw [← hax]; simp [MulAut.conj_apply, mul_assoc]
              rw [heq]; exact ha⟩
            left_inv := fun _ => Subtype.ext (by group), right_inv := fun _ => Subtype.ext (by group)
            map_mul' := fun x y => Subtype.ext (by change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group) }
        exact isCyclic_of_surjective eC.toMonoidHom eC.surjective
      exact inferInstance
    have hcomm : mI * mJ = mJ * mI := congr_arg Subtype.val (hSy2_ab.is_comm.comm
      ⟨mI, hQ8_le (Or.inr (Or.inr (Or.inl rfl)))⟩ ⟨mJ, hQ8_le (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩)
    rw [hIJ_anti] at hcomm
    have h2m : (2 : ZMod r) • (mJ * mI).1 = 0 := by
      have hcm' : -(mJ * mI).1 = (mJ * mI).1 := congr_arg Subtype.val hcomm
      ext i j; have h1 := congr_fun (congr_fun hcm' i) j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Matrix.neg_apply] at h1 ⊢
      linear_combination -h1
    have h0 : (mJ * mI).1 = 0 := (smul_eq_zero.mp h2m).resolve_left h2ne
    have hdet := (mJ * mI).2; rw [h0, Matrix.det_zero] at hdet; exact zero_ne_one hdet
  -- 2. |detMap.range| ≤ 2 (if 4 ∣ |detMap.range|, H' maps onto cyclic C_{2^k} ≥ 4, violating lem_2_5_small_support_proved.2.1)!
  have hdet_le2 : Nat.card detMap.range ≤ 2 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := hdet_2grp.exists_card_eq
    by_contra hgt
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · rw [pow_zero] at hk; omega
      · rw [pow_one] at hk; omega
    -- detMap.range is cyclic of order 2^k ≥ 4, so build LinearChar H' of order 2^k ≥ 4 on Sylow 2 of H'!
    have h2_dvd : 2 ∣ Nat.card H' := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup detMap.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange detMap).toEquiv, hk] at h1
      rw [h1]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 H'))
    have hP2_nc : ¬ IsCyclic P2 := fun hc => by
      -- SL(2, ZMod r) ≤ H' has noncyclic Sylow 2-subgroup (same as above: Q_8 ≤ SL_2(r) is nonabelian)!
      -- Even simpler: P2 cyclic ⇒ P2 abelian ⇒ every 2-subgroup of H' is abelian, contradicting mI * mJ ≠ mJ * mI!
      -- Actually just burnside_solvable_of_cyclic_sylow2? We don't have hFT here, so use mI, mJ!
      obtain ⟨a, b, hab⟩ : ∃ a b : ZMod r, a ^ 2 + b ^ 2 = -1 := by
        let S_sq : Finset (ZMod r) := Finset.univ.image (fun x : ZMod r => x ^ 2)
        let T_sq : Finset (ZMod r) := Finset.univ.image (fun x : ZMod r => -1 - x ^ 2)
        have hS_c : (r + 1) / 2 ≤ S_sq.card := by
          have hle : Fintype.card (ZMod r) ≤ 2 * S_sq.card := by
            have h1 : (Finset.univ : Finset (ZMod r)) = S_sq.biUnion (fun s => Finset.univ.filter (fun x : ZMod r => x ^ 2 = s)) := by ext x; simp [S_sq]
            rw [← Finset.card_univ, h1]
            calc (S_sq.biUnion _).card ≤ ∑ s ∈ S_sq, (Finset.univ.filter (fun x : ZMod r => x ^ 2 = s)).card := Finset.card_biUnion_le
              _ ≤ ∑ _s ∈ S_sq, 2 := Finset.sum_le_sum fun s _ => by
                  by_cases hne : (Finset.univ.filter (fun x : ZMod r => x ^ 2 = s)).Nonempty
                  · obtain ⟨x0, hx0⟩ := hne
                    have hsub : Finset.univ.filter (fun x : ZMod r => x ^ 2 = s) ⊆ ({x0, -x0} : Finset (ZMod r)) := fun x hx => by
                      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx0).2.symm) with rfl | rfl <;> simp
                    exact (Finset.card_le_card hsub).trans Finset.card_le_two
                  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
              _ = 2 * S_sq.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          rw [ZMod.card] at hle; omega
        have hT_c : T_sq.card = S_sq.card := by
          rw [show T_sq = S_sq.image (fun s => -1 - s) by ext y; simp [T_sq, S_sq],
            Finset.card_image_of_injective _ (fun u v h => by linear_combination -h)]
        have hnd : ¬ Disjoint S_sq T_sq := fun hd => by
          have h1 := Finset.card_union_of_disjoint hd; have h2 := Finset.card_le_univ (S_sq ∪ T_sq)
          rw [h1, hT_c, ZMod.card] at h2; rcases hr.odd_of_ne_two hr2 with ⟨t, ht⟩; omega
        rw [Finset.not_disjoint_iff] at hnd; rcases hnd with ⟨z, hzS, hzT⟩
        rcases Finset.mem_image.mp hzS with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp hzT with ⟨b, _, hb⟩
        exact ⟨a, b, by linear_combination -hb⟩
      obtain ⟨φQ, hφQ_inj⟩ := exists_q8_in_sl3 r hr2
      let mI : SL(2, ZMod r) := ⟨Matrix.of ![![a, b], ![b, -a]], by rw [Matrix.det_fin_two]; simp; linear_combination -hab⟩
      let mJ : SL(2, ZMod r) := ⟨Matrix.of ![![0, -1], ![1, 0]], by rw [Matrix.det_fin_two]; simp⟩
      have hI2 : mI * mI = -1 := Subtype.ext (by simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp [mI, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination hab | ring)
      have hJ2 : mJ * mJ = -1 := Subtype.ext (by simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp [mJ, Matrix.mul_apply, Fin.sum_univ_two])
      have hIJ_anti : mI * mJ = -(mJ * mI) := Subtype.ext (by
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]; ext i j
        rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
          simp [mI, mJ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
      let embSL : SL(2, ZMod r) →* H' := { toFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, hSL_le_H' A⟩, map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
      let Q8_h : Subgroup H' := Subgroup.closure {embSL mI, embSL mJ}
      have hQ8_2 : IsPGroup 2 Q8_h := by
        -- Show Q8_h ≤ image of 8-element set {±1, ±mI, ±mJ, ±mI*mJ} (every element has order ∣ 4)!
        let T8 : Subgroup (SL(2, ZMod r)) :=
          { carrier := {1, -1, mI, -mI, mJ, -mJ, mI * mJ, -(mI * mJ)}
            one_mem' := Or.inl rfl
            mul_mem' := by
              have hm1 : (-1 : SL(2, ZMod r)) * (-1) = 1 := Subtype.ext (by simp [Matrix.SpecialLinearGroup.coe_mul])
              have hJI : mJ * mI = -(mI * mJ) := by rw [hIJ_anti]; apply Subtype.ext; simp
              have hIJI : mI * (mJ * mI) = mJ := by
                rw [hJI]; apply Subtype.ext
                simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg, ← Matrix.mul_assoc]
                have : mI.1 * mI.1 = -1 := congr_arg Subtype.val hI2
                rw [this, Matrix.neg_mul, Matrix.one_mul, neg_neg]
              have hJIJ : mJ * (mI * mJ) = mI := by
                apply Subtype.ext
                simp only [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc]
                have h1 : mJ.1 * mI.1 = -(mI.1 * mJ.1) := congr_arg Subtype.val hJI
                have h2 : mJ.1 * mJ.1 = -1 := congr_arg Subtype.val hJ2
                rw [h1, Matrix.neg_mul, Matrix.mul_assoc, h2, Matrix.mul_neg, Matrix.mul_one, neg_neg]
              have hK2 : (mI * mJ) * (mI * mJ) = -1 := by
                calc mI * mJ * (mI * mJ) = mI * (mJ * mI) * mJ := by group
                  _ = mI * (-(mI * mJ)) * mJ := by rw [hJI]
                  _ = -((mI * mI) * (mJ * mJ)) := by apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
                  _ = -1 := by rw [hI2, hJ2]; apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul]
              have hIJ_I : mI * mJ * mI = mJ := by rw [mul_assoc, hIJI]
              have hIJ_J : mI * mJ * mJ = -mI := by rw [mul_assoc, hJ2]; apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul]
              have hI_IJ : mI * (mI * mJ) = -mJ := by rw [← mul_assoc, hI2]; apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul]
              rintro x y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mul_one, one_mul, mul_neg, neg_mul, neg_neg,
                  hm1, hI2, hJ2, hJI, hK2, hIJ_I, hIJ_J, hI_IJ, hJIJ, true_or, or_true]
            inv_mem' := by
              have hIinv : mI⁻¹ = -mI := inv_eq_of_mul_eq_one_left (by
                apply Subtype.ext; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul]
                rw [show mI.1 * mI.1 = -1 from congr_arg Subtype.val hI2, neg_neg]; rfl)
              have hJinv : mJ⁻¹ = -mJ := inv_eq_of_mul_eq_one_left (by
                apply Subtype.ext; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul]
                rw [show mJ.1 * mJ.1 = -1 from congr_arg Subtype.val hJ2, neg_neg]; rfl)
              have hKinv : (mI * mJ)⁻¹ = -(mI * mJ) := inv_eq_of_mul_eq_one_left (by
                rw [neg_mul]; apply Subtype.ext; simp only [Matrix.SpecialLinearGroup.coe_neg]
                have : (mI * mJ) * (mI * mJ) = -1 := by
                  calc mI * mJ * (mI * mJ) = mI * (mJ * mI) * mJ := by group
                    _ = mI * (-(mI * mJ)) * mJ := by rw [hIJ_anti]; apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul]
                    _ = -((mI * mI) * (mJ * mJ)) := by apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
                    _ = -1 := by rw [hI2, hJ2]; apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul]
                rw [congr_arg Subtype.val this]; simp)
              rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [hIinv, hJinv, hKinv] }
        have hle : Q8_h ≤ T8.map embSL := (Subgroup.closure_le (T8.map embSL)).mpr (by
          rintro x (rfl | rfl)
          · exact ⟨mI, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
          · exact ⟨mJ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩)
        intro ⟨x, hx⟩; rcases hle hx with ⟨A, hA, rfl⟩; refine ⟨2, Subtype.ext ?_⟩
        change (embSL A) ^ 4 = 1; rw [← map_pow]
        have hm1 : (-1 : SL(2, ZMod r)) ^ 2 = 1 := Subtype.ext (by rw [sq, Matrix.SpecialLinearGroup.coe_mul]; simp)
        have h4 : ∀ B : SL(2, ZMod r), B * B = -1 → B ^ 4 = 1 := fun B hB => by
          rw [show B ^ 4 = (B * B) * (B * B) by rw [pow_succ, pow_succ, pow_succ, pow_one]; group, hB, ← sq, hm1]
        have hA4 : A ^ 4 = 1 := by
          rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact one_pow 4
          · rw [show (-1 : SL(2, ZMod r)) ^ 4 = ((-1) ^ 2) ^ 2 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul], hm1, one_pow]
          · exact h4 mI hI2
          · exact h4 (-mI) (by apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, hI2])
          · exact h4 mJ hJ2
          · exact h4 (-mJ) (by apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, hJ2])
          · exact h4 (mI * mJ) (by
              have hJI : mJ * mI = -(mI * mJ) := by rw [hIJ_anti]; apply Subtype.ext; simp
              calc mI * mJ * (mI * mJ) = mI * (mJ * mI) * mJ := by group
                _ = mI * (-(mI * mJ)) * mJ := by rw [hJI]
                _ = -((mI * mI) * (mJ * mJ)) := by apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
                _ = -1 := by rw [hI2, hJ2]; apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul])
          · exact h4 (-(mI * mJ)) (by
              have hJI : mJ * mI = -(mI * mJ) := by rw [hIJ_anti]; apply Subtype.ext; simp
              have hsq : (mI * mJ) * (mI * mJ) = -1 := by
                calc mI * mJ * (mI * mJ) = mI * (mJ * mI) * mJ := by group
                  _ = mI * (-(mI * mJ)) * mJ := by rw [hJI]
                  _ = -((mI * mI) * (mJ * mJ)) := by apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
                  _ = -1 := by rw [hI2, hJ2]; apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul]
              apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, hsq])
        rw [hA4, map_one]
      obtain ⟨Sy2, hle⟩ := hQ8_2.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H' P2 Sy2
      rw [← hg] at hle
      have hSy2_cyc : IsCyclic (g • P2 : Sylow 2 H') := by
        let eC : P2 ≃* (g • P2 : Sylow 2 H') :=
          { toFun := fun x => ⟨g * x.1 * g⁻¹, by rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨x.1, x.2, rfl⟩⟩
            invFun := fun x => ⟨g⁻¹ * x.1 * g, by
              set y := x.1
              have hx : y ∈ ((g • P2 : Sylow 2 H') : Subgroup H') := x.2
              rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hx
              rcases hx with ⟨a, ha, hax⟩
              have heq : g⁻¹ * y * g = a := by rw [← hax]; simp [MulAut.conj_apply, mul_assoc]
              rw [heq]; exact ha⟩
            left_inv := fun _ => Subtype.ext (by group), right_inv := fun _ => Subtype.ext (by group)
            map_mul' := fun x y => Subtype.ext (by change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group) }
        exact isCyclic_of_surjective eC.toMonoidHom eC.surjective
      have hcomm : embSL mI * embSL mJ = embSL mJ * embSL mI := congr_arg Subtype.val ((IsMulCommutative.is_comm (M := (g • P2 : Sylow 2 H'))).comm
        ⟨embSL mI, hle (Subgroup.subset_closure (by simp))⟩ ⟨embSL mJ, hle (Subgroup.subset_closure (by simp))⟩)
      have hcm : mI * mJ = mJ * mI := Subtype.ext (congr_arg (fun z : H' => z.1.1) hcomm)
      rw [hIJ_anti] at hcm
      have h2m : (2 : ZMod r) • (mJ * mI).1 = 0 := by
        have hcm' : -(mJ * mI).1 = (mJ * mI).1 := congr_arg Subtype.val hcm
        ext i j; have h1 := congr_fun (congr_fun hcm' i) j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Matrix.neg_apply] at h1 ⊢
        linear_combination -h1
      have h0 := (smul_eq_zero.mp h2m).resolve_left h2ne
      have hd := (mJ * mI).2; rw [h0, Matrix.det_zero] at hd; exact zero_ne_one hd
    have hloc2 : HasLocalPropertyR H' 2 := (lem_2_1_basics_proved.2.2.mp hH'_R) 2 Nat.prime_two h2_dvd
    have h25 := (lem_2_5_small_support_proved 2 Nat.prime_two P2 hP2_nc hloc2).2.1
    -- Construct LinearChar H' factoring through detMap.range (order 2^k ≥ 4) and surjective on P2!
    obtain ⟨d0, hd0⟩ := (inferInstance : IsCyclic detMap.range).exists_generator
    have hd0_ord : orderOf d0 = 2 ^ k := by rw [orderOf_eq_card_of_forall_mem_zpowers hd0, hk]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 ^ k : ℕ))
    let ζu : ℂˣ := Units.mk0 ζ (Complex.exp_ne_zero _)
    have hζ_pow : ζ ^ (2 ^ k) = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]; push_cast
      rw [mul_div_cancel₀ _ (pow_ne_zero k (by norm_num : (2 : ℂ) ≠ 0))]; exact Complex.exp_two_pi_mul_I
    have hζu_pow : ζu ^ (2 ^ k) = 1 := Units.ext (by simpa [ζu] using hζ_pow)
    have hζ_half_ne1 : ζ ^ (2 ^ (k - 1)) ≠ 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]
      have harg : (2 ^ (k - 1) : ℕ) * (2 * ↑Real.pi * Complex.I / ((2 ^ k : ℕ) : ℂ)) = ↑Real.pi * Complex.I := by
        have h2k : (2 ^ k : ℕ) = 2 ^ (k - 1) * 2 := by rw [← pow_succ, show k - 1 + 1 = k by omega]
        have h2neC : (2 : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) (by norm_num)
        rw [h2k]; push_cast; field_simp [h2neC]
      rw [harg, Complex.exp_pi_mul_I]; norm_num
    have hζu_ord : orderOf ζu = 2 ^ k := by
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hζu_pow) with ⟨s, hs_le, hs_eq⟩
      by_cases hlt : s < k
      · exfalso; rcases Nat.pow_dvd_pow 2 (by omega : s ≤ k - 1) with ⟨t, ht⟩
        have h1 : ζu ^ (2 ^ (k - 1)) = 1 := by rw [ht, pow_mul, ← hs_eq, pow_orderOf_eq_one, one_pow]
        exact hζ_half_ne1 (by simpa [ζu] using congr_arg Units.val h1)
      · rw [hs_eq, show s = k by omega]
    have hex_t : ∀ b : detMap.range, ∃ t : ℕ, t < 2 ^ k ∧ d0 ^ t = b := fun b => by
      rcases hd0 b with ⟨t, rfl⟩
      have hlt_t : (t % (2 ^ k : ℤ)).toNat < 2 ^ k :=
        (Int.toNat_lt (Int.emod_nonneg t (pow_ne_zero k (by norm_num)))).mpr (Int.emod_lt_of_pos t (pow_pos (by norm_num) k))
      refine ⟨(t % (2 ^ k : ℤ)).toNat, hlt_t, ?_⟩
      have h1 : d0 ^ ((t % (2 ^ k : ℤ)).toNat : ℤ) = d0 ^ t := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg t (pow_ne_zero k (by norm_num)))]
        have hdiv := Int.emod_add_mul_ediv t (2 ^ k : ℤ)
        have hdz : d0 ^ (2 ^ k : ℤ) = 1 := by exact_mod_cast (hd0_ord ▸ pow_orderOf_eq_one d0)
        conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hdz, one_zpow, mul_one]
      rwa [zpow_natCast] at h1
    have hpow_m : ∀ a₁ a₂ : ℕ, d0 ^ a₁ = d0 ^ a₂ → ζu ^ a₁ = ζu ^ a₂ := fun a₁ a₂ h => by
      have hmod := pow_eq_pow_iff_modEq.mp h; rw [hd0_ord] at hmod
      have hred : ∀ n : ℕ, ζu ^ n = ζu ^ (n % 2 ^ k) := fun n => by
        conv_lhs => rw [← Nat.div_add_mod n (2 ^ k)]; rw [pow_add, pow_mul, hζu_pow, one_pow, one_mul]
      rw [hred a₁, hred a₂, hmod]
    let χ_det : LinearChar detMap.range :=
      { toFun := fun b => ζu ^ (hex_t b).choose
        map_one' := hpow_m _ 0 ((hex_t 1).choose_spec.2.trans (pow_zero d0).symm)
        map_mul' := fun u v => by
          rw [← pow_add]
          exact hpow_m _ _ ((hex_t (u * v)).choose_spec.2.trans
            (show d0 ^ ((hex_t u).choose + (hex_t v).choose) = u * v by rw [pow_add, (hex_t u).choose_spec.2, (hex_t v).choose_spec.2]).symm) }
    let μ : LinearChar H' := χ_det.comp detMap.rangeRestrict
    -- Since detMap.range is a 2-group, P2 maps surjectively onto detMap.range!
    have hP2_surj : Function.Surjective (detMap.rangeRestrict.comp (P2 : Subgroup H').subtype) := by
      have hidx_odd : Nat.Coprime (P2 : Subgroup H').index (2 ^ k) := by
        refine Nat.Coprime.pow_right k ?_
        rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]; intro h2i
        have hprod := Subgroup.index_mul_card (P2 : Subgroup H')
        rcases h2i with ⟨s, hs⟩
        have h2p : 2 ^ ((Nat.card H').factorization 2 + 1) ∣ Nat.card H' := ⟨s, by
          calc Nat.card H' = (P2 : Subgroup H').index * Nat.card P2 := hprod.symm
            _ = (2 * s) * 2 ^ (Nat.card H').factorization 2 := by rw [hs, P2.card_eq_multiplicity]
            _ = 2 ^ ((Nat.card H').factorization 2 + 1) * s := by rw [pow_succ]; ring⟩
        have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mp h2p; omega
      have hidx_dvd : (detMap.rangeRestrict.comp (P2 : Subgroup H').subtype).range.index ∣ (P2 : Subgroup H').index := by
        have hG1 := Subgroup.card_eq_card_quotient_mul_card_subgroup detMap.rangeRestrict.ker
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detMap.rangeRestrict detMap.rangeRestrict_surjective).toEquiv] at hG1
        have hP1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (detMap.rangeRestrict.comp (P2 : Subgroup H').subtype).ker
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv] at hP1
        let embK : (detMap.rangeRestrict.comp (P2 : Subgroup H').subtype).ker →* detMap.rangeRestrict.ker :=
          { toFun := fun g => ⟨g.1.1, g.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
        have hker_dvd : Nat.card (detMap.rangeRestrict.comp (P2 : Subgroup H').subtype).ker ∣ Nat.card detMap.rangeRestrict.ker := by
          have hker_eq : Nat.card (detMap.rangeRestrict.comp (P2 : Subgroup H').subtype).ker = Nat.card embK.range :=
            Nat.card_congr (Equiv.ofBijective embK.rangeRestrict
              ⟨fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : embK.range => z.1.1) h)),
               embK.rangeRestrict_surjective⟩)
          rw [hker_eq]; exact Subgroup.card_subgroup_dvd_card embK.range
        rcases hker_dvd with ⟨c, hc⟩
        have hB1 := Subgroup.index_mul_card (detMap.rangeRestrict.comp (P2 : Subgroup H').subtype).range
        have hG2 := Subgroup.index_mul_card (P2 : Subgroup H')
        refine ⟨c, Nat.eq_of_mul_eq_mul_right
          (Nat.mul_pos (Nat.card_pos (α := (detMap.rangeRestrict.comp (P2 : Subgroup H').subtype).range))
            (Nat.card_pos (α := (detMap.rangeRestrict.comp (P2 : Subgroup H').subtype).ker))) ?_⟩
        calc (P2 : Subgroup H').index * (Nat.card (detMap.rangeRestrict.comp (P2 : Subgroup H').subtype).range * Nat.card (detMap.rangeRestrict.comp (P2 : Subgroup H').subtype).ker)
            = (P2 : Subgroup H').index * Nat.card P2 := by rw [← hP1]
          _ = Nat.card H' := hG2
          _ = Nat.card detMap.range * Nat.card detMap.rangeRestrict.ker := hG1
          _ = ((detMap.rangeRestrict.comp (P2 : Subgroup H').subtype).range.index * Nat.card (detMap.rangeRestrict.comp (P2 : Subgroup H').subtype).range) *
              (Nat.card (detMap.rangeRestrict.comp (P2 : Subgroup H').subtype).ker * c) := by rw [← hB1, hc]
          _ = _ := by ring
      have hidx1 : (detMap.rangeRestrict.comp (P2 : Subgroup H').subtype).range.index = 1 :=
        Nat.dvd_one.mp (hidx_odd ▸ Nat.dvd_gcd hidx_dvd (hk ▸ Subgroup.index_dvd_card _))
      have htop := Subgroup.index_eq_one.mp hidx1
      intro b; rcases (htop.symm ▸ Subgroup.mem_top b) with ⟨p, hp⟩; exact ⟨p, hp⟩
    obtain ⟨p0, hp0⟩ := hP2_surj d0
    have hμp0 : μ.comp (P2 : Subgroup H').subtype p0 = ζu := by
      change χ_det (detMap.rangeRestrict p0.1) = ζu
      change detMap.rangeRestrict p0.1 = d0 at hp0
      rw [hp0]; change ζu ^ (hex_t d0).choose = ζu
      rw [hpow_m _ 1 ((hex_t d0).choose_spec.2.trans (pow_one d0).symm), pow_one]
    have hfin_μ : IsOfFinOrder (μ.comp (P2 : Subgroup H').subtype) := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨Nat.card P2, Nat.card_pos, by
        ext x; simp only [MonoidHom.pow_apply, MonoidHom.one_apply]
        have hx1 : x ^ Nat.card P2 = 1 := by
          let _ : Fintype P2 := Fintype.ofFinite P2
          rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
        rw [← map_pow, hx1, map_one]⟩
    have hdvd := orderOf_dvd_of_pow_eq_one (show (μ.comp (P2 : Subgroup H').subtype p0) ^ orderOf (μ.comp (P2 : Subgroup H').subtype) = 1 from
      DFunLike.congr_fun (pow_orderOf_eq_one (μ.comp (P2 : Subgroup H').subtype)) p0)
    rw [hμp0, hζu_ord] at hdvd
    have hle := Nat.le_of_dvd (orderOf_pos_iff.mpr hfin_μ) hdvd
    have h4 : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)
    have hlt := h25 μ; omega
  -- 3. Now det(H') ⊆ {1, -1}!
  have hdet_pm1 : ∀ M ∈ H', (M.det : ZMod r) = 1 ∨ (M.det : ZMod r) = -1 := fun M hM => by
    have hsq : detMap ⟨M, hM⟩ ^ 2 = 1 := by
      have hdvd : orderOf (⟨detMap ⟨M, hM⟩, ⟨⟨M, hM⟩, rfl⟩⟩ : detMap.range) ∣ Nat.card detMap.range := orderOf_dvd_natCard _
      have hcas : Nat.card detMap.range = 1 ∨ Nat.card detMap.range = 2 := by have := Nat.card_pos (α := detMap.range); omega
      rcases hcas with h1 | h2
      · rw [h1, Nat.dvd_one] at hdvd
        have h1' : detMap ⟨M, hM⟩ = 1 := congr_arg Subtype.val (orderOf_eq_one_iff.mp hdvd)
        rw [h1', one_pow]
      · have := pow_card_eq_one (x := (⟨detMap ⟨M, hM⟩, ⟨⟨M, hM⟩, rfl⟩⟩ : detMap.range))
        rw [Nat.card_eq_fintype_card] at h2; rw [h2] at this; exact congr_arg Subtype.val this
    exact by simpa [detMap, Units.val_pow_eq_pow_val] using congr_arg Units.val hsq
  -- Check whether det(H') ⊆ ((ZMod r)ˣ)^2 or (det(H') = {1, -1} and r ≡ 3 (4))!
  by_cases hsub_sq : ∀ M ∈ H', ∃ c : (ZMod r)ˣ, c ^ 2 = M.det
  · -- Then N_{H'}(Q_up) scales [[1, 1], [0, 1]] ONLY by squares in (ZMod r)ˣ, contradicting hN_trans!
    let ep1 : SL(2, ZMod r) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
    let Q_up_sub : Subgroup H' := Subgroup.zpowers ⟨Matrix.SpecialLinearGroup.toGL ep1, hSL_le_H' ep1⟩
    have hQ_up_ord : orderOf (⟨Matrix.SpecialLinearGroup.toGL ep1, hSL_le_H' ep1⟩ : H') = r := by
      have hpow : ∀ n : ℕ, (ep1 ^ n).1 = Matrix.of ![![1, (n : ZMod r)], ![0, 1]] := fun n => by
        induction n with
        | zero => ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp
        | succ n ih => rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]; ext i j
                       rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
                         simp [ep1, Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring
      have hr1 : (⟨Matrix.SpecialLinearGroup.toGL ep1, hSL_le_H' ep1⟩ : H') ^ r = 1 := Subtype.ext (Units.ext (by
        change (Matrix.SpecialLinearGroup.toGL (ep1 ^ r)).1 = 1
        rw [show (Matrix.SpecialLinearGroup.toGL (ep1 ^ r)).1 = (ep1 ^ r).1 from rfl, hpow r, ZMod.natCast_self]
        ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp))
      have hne : (⟨Matrix.SpecialLinearGroup.toGL ep1, hSL_le_H' ep1⟩ : H') ≠ 1 := fun h => by
        have h01 : ep1.1 0 1 = (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) 0 1 :=
          congr_fun (congr_fun (congr_arg (fun z : H' => z.1.1) h) 0) 1
        simp [ep1] at h01
      exact orderOf_eq_prime hr1 hne
    have hQ_up_p : IsPGroup r Q_up_sub := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hQ_up_ord, pow_one])
    obtain ⟨Q_up, hQ_up_le⟩ := hQ_up_p.exists_le_sylow
    have hQ_up_eq : (Q_up : Subgroup H') = Q_up_sub :=
      (Subgroup.eq_of_le_of_card_ge hQ_up_le (by rw [Q_up.card_eq_multiplicity, ← Nat.card_congr eHH'.toEquiv, ← Q1.card_eq_multiplicity, hQ_card_r Q1, Nat.card_zpowers, hQ_up_ord])).symm
    -- Pick a non-square g0 ∈ (ZMod r)ˣ; transport hN_trans via eHH' to get n ∈ N_{H'}(Q_up) scaling ep1 by g0!
    obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
    have hg0_nonsq : ¬ ∃ c : (ZMod r)ˣ, c ^ 2 = g0 := by
      rintro ⟨c, hc⟩
      have hord : orderOf g0 = r - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_eq_fintype_card, ZMod.card_units]
      have hpow : g0 ^ ((r - 1) / 2) = 1 := by
        rw [← hc, ← pow_mul, mul_comm 2, Nat.div_mul_cancel (by rcases hr.odd_of_ne_two hr2 with ⟨t, ht⟩; omega), ← ZMod.card_units]
        exact pow_card_eq_one
      have hd := orderOf_dvd_of_pow_eq_one hpow; rw [hord] at hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hQ_pre_p : IsPGroup r ((Q_up : Subgroup H').map eHH'.symm.toMonoidHom) :=
      Q_up.isPGroup'.map eHH'.symm.toMonoidHom
    obtain ⟨Q_pre, hQ_pre_le⟩ := hQ_pre_p.exists_le_sylow
    have hQ_pre_eq : (Q_pre : Subgroup H) = (Q_up : Subgroup H').map eHH'.symm.toMonoidHom :=
      (Subgroup.eq_of_le_of_card_ge hQ_pre_le (by
        rw [Q_pre.card_eq_multiplicity, Nat.card_congr eHH'.toEquiv, ← Q_up.card_eq_multiplicity,
          Nat.card_congr ((Q_up : Subgroup H').equivMapOfInjective eHH'.symm.toMonoidHom eHH'.symm.injective).toEquiv])).symm
    let q0_up : Q_up := ⟨⟨Matrix.SpecialLinearGroup.toGL ep1, hSL_le_H' ep1⟩, hQ_up_le (Subgroup.mem_zpowers _)⟩
    let q0_pre : Q_pre := ⟨eHH'.symm q0_up.1, hQ_pre_le ⟨q0_up.1, q0_up.2, rfl⟩⟩
    have hq0_gen : ∀ x : Q_pre, x ∈ Subgroup.zpowers q0_pre := fun x => by
      have hx2 : x.1 ∈ (Q_up : Subgroup H').map eHH'.symm.toMonoidHom := by rw [← hQ_pre_eq]; exact x.2
      rcases hx2 with ⟨y, hy, hyx⟩
      have hy_in : y ∈ Q_up_sub := by rw [← hQ_up_eq]; exact hy
      rcases hy_in with ⟨k, hk⟩
      refine ⟨k, Subtype.ext ?_⟩
      change (eHH'.symm q0_up.1) ^ k = x.1
      change eHH'.symm y = x.1 at hyx
      rw [← map_zpow, show q0_up.1 ^ k = y from hk, hyx]
    obtain ⟨n_pre, m, hm_mod, hn_conj⟩ := hN_trans Q_pre q0_pre hq0_gen g0
    set N_mat := (eHH' n_pre.1).1
    have hN_mem : N_mat ∈ H' := (eHH' n_pre.1).2
    have hN_conj : N_mat * Matrix.SpecialLinearGroup.toGL ep1 * N_mat⁻¹ = Matrix.SpecialLinearGroup.toGL (ep1 ^ m) := by
      have h1 : eHH' (n_pre.1 * q0_pre.1 * n_pre.1⁻¹) = eHH' (q0_pre.1 ^ m) := by
        congr 1; exact Subtype.ext hn_conj
      simp only [map_mul, map_inv, map_pow, q0_pre, eHH'.apply_symm_apply] at h1
      have h2 := congr_arg Subtype.val h1
      simpa [N_mat, q0_up, map_pow] using h2
    -- Any N_mat ∈ GL(2, ZMod r) conjugating [[1, 1], [0, 1]] to [[1, m], [0, 1]] is upper-triangular with N 0 0 / N 1 1 = m!
    have hpow_ep : (ep1 ^ m).1 = Matrix.of ![![1, (m : ZMod r)], ![0, 1]] := by
      have hpow : ∀ n : ℕ, (ep1 ^ n).1 = Matrix.of ![![1, (n : ZMod r)], ![0, 1]] := fun n => by
        induction n with
        | zero => ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp
        | succ n ih => rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]; ext i j
                       rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
                         simp [ep1, Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring
      exact hpow m
    have hN_eq : N_mat.1 * ep1.1 = (ep1 ^ m).1 * N_mat.1 := by
      have := congr_arg (· * N_mat) hN_conj
      rw [mul_assoc, inv_mul_cancel, mul_one] at this
      exact congr_arg Units.val this
    have h10 : N_mat.1 1 0 = 0 := by
      have := congr_fun (congr_fun hN_eq 1) 1
      rw [hpow_ep] at this; simp [ep1, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
    have h00_ne : N_mat.1 0 0 ≠ 0 := fun h0 => N_mat.det.ne_zero (by change N_mat.1.det = 0; rw [Matrix.det_fin_two, h0, h10]; simp)
    have h11_ne : N_mat.1 1 1 ≠ 0 := fun h0 => N_mat.det.ne_zero (by change N_mat.1.det = 0; rw [Matrix.det_fin_two, h0, h10]; simp)
    have hratio : N_mat.1 0 0 = (m : ZMod r) * N_mat.1 1 1 := by
      have := congr_fun (congr_fun hN_eq 0) 1
      rw [hpow_ep] at this; simp [ep1, Matrix.mul_apply, Fin.sum_univ_two, h10] at this; linear_combination this
    have hdetN : (N_mat.det : ZMod r) = (m : ZMod r) * (N_mat.1 1 1) ^ 2 := by
      change N_mat.1.det = _; rw [Matrix.det_fin_two, h10, mul_zero, sub_zero, hratio]; ring
    obtain ⟨c_det, hc_det⟩ := hsub_sq N_mat hN_mem
    have hc_val : (c_det : ZMod r) ^ 2 = (N_mat.det : ZMod r) := by rw [← Units.val_pow_eq_pow_val, hc_det]
    have hg0_sq : (c_det * (Units.mk0 (N_mat.1 1 1) h11_ne)⁻¹) ^ 2 = g0 := Units.ext (by
      rw [mul_pow, inv_pow, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val, Units.val_mk0, hc_val, hdetN, hm_mod]
      field_simp [h11_ne])
    exact hg0_nonsq ⟨_, hg0_sq⟩
  · -- Otherwise ∃ M ∈ H' with det M = -1 AND -1 is NOT a square in (ZMod r)ˣ (so r ≡ 3 (4), r ≥ 7)!
    push Not at hsub_sq
    obtain ⟨M0, hM0_H', hM0_nsq⟩ := hsub_sq
    have hM0_det : (M0.det : ZMod r) = -1 := (hdet_pm1 M0 hM0_H').resolve_left fun h1 => hM0_nsq 1 (Units.ext (by simpa using h1.symm))
    have hm1_nsq : ¬ ∃ c : (ZMod r)ˣ, c ^ 2 = -1 := fun ⟨c, hc⟩ => hM0_nsq c (Units.ext (by rw [hM0_det]; exact congr_arg Units.val hc))
    -- Therefore (r - 1) / 2 is ODD and ≥ 3 (since r ≥ 5 and r ≡ 3 (4) ⇒ r ≥ 7)!
    obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
    have hord_g0 : orderOf g0 = r - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_eq_fintype_card, ZMod.card_units]
    have hhalf_odd : Odd ((r - 1) / 2) := by
      by_contra hev; rw [Nat.not_odd_iff_even] at hev; rcases hev with ⟨t, ht⟩
      have hg_half : g0 ^ ((r - 1) / 2) = -1 := by
        have hsq : (g0 ^ ((r - 1) / 2)) ^ 2 = 1 := by
          rw [← pow_mul, Nat.div_mul_cancel (by rcases hr.odd_of_ne_two hr2 with ⟨s, hs⟩; omega), ← hord_g0, pow_orderOf_eq_one]
        have hne1 : g0 ^ ((r - 1) / 2) ≠ 1 := fun h => by
          have hd := orderOf_dvd_of_pow_eq_one h; rw [hord_g0] at hd; have := Nat.le_of_dvd (by omega) hd; omega
        exact Units.ext ((sq_eq_one_iff.mp (by simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val hsq)).resolve_left
          (fun h => hne1 (Units.ext h)))
      exact hm1_nsq ⟨g0 ^ t, by rw [← pow_mul, mul_comm t 2, two_mul, ← ht, hg_half]⟩
    have hr7 : 7 ≤ r := by
      rcases hhalf_odd with ⟨t, ht⟩
      have : r ≠ 5 := fun h => by rw [h] at ht; omega
      omega
    obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : (r - 1) / 2 ≠ 1)
    have hq2 : q ≠ 2 := fun h => by subst h; rcases hhalf_odd with ⟨t, ht⟩; rcases hq_dvd with ⟨s, hs⟩; omega
    -- In H', diag(-1, 1) ∈ H' (det = -1, since SL_2(r) ≤ H'!) and -I_2 ∈ H' generate C_2^2 commuting with diag(u, u⁻¹) of odd prime order q!
    let d_m1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod r) :=
      ⟨Matrix.diagonal ![-1, 1], Matrix.diagonal ![-1, 1],
        by ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    have hd_m1_H' : d_m1 ∈ H' := by
      let A_sl : SL(2, ZMod r) := ⟨(M0⁻¹).1 * d_m1.1, by
        rw [Matrix.det_mul]
        have h1 : (M0⁻¹).1.det = -1 := by
          have := congr_arg Units.val (map_inv Matrix.GeneralLinearGroup.det M0)
          change (M0⁻¹).1.det = ((M0.det⁻¹ : (ZMod r)ˣ) : ZMod r) at this
          rw [this, Units.val_inv_eq_inv_val, hM0_det, inv_neg, inv_one]
        have h2 : d_m1.1.det = -1 := by change (Matrix.diagonal ![-1, (1 : ZMod r)]).det = -1; rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp
        rw [h1, h2]; ring⟩
      have heq : d_m1 = M0 * Matrix.SpecialLinearGroup.toGL A_sl := Units.ext (by
        change d_m1.1 = M0.1 * ((M0⁻¹).1 * d_m1.1)
        rw [← Matrix.mul_assoc, show M0.1 * (M0⁻¹).1 = 1 from congr_arg Units.val (mul_inv_cancel M0), Matrix.one_mul])
      rw [heq]; exact H'.mul_mem hM0_H' (hSL_le_H' A_sl)
    let u_q : (ZMod r)ˣ := g0 ^ ((r - 1) / q)
    have hq_dvd_rm1 : q ∣ r - 1 := dvd_trans hq_dvd ⟨2, by rcases hr.odd_of_ne_two hr2 with ⟨t, ht⟩; omega⟩
    have huq_ord : orderOf u_q = q := by
      dsimp only [u_q]; rw [orderOf_pow, hord_g0, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hq_dvd_rm1)]
      exact Nat.div_div_self hq_dvd_rm1 (by omega)
    let x_sl : SL(2, ZMod r) := ⟨Matrix.diagonal ![(u_q : ZMod r), (u_q : ZMod r)⁻¹], by
      rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact mul_inv_cancel₀ u_q.ne_zero⟩
    let xH : H' := ⟨Matrix.SpecialLinearGroup.toGL x_sl, hSL_le_H' x_sl⟩
    let y1H : H' := ⟨d_m1, hd_m1_H'⟩
    let y2H : H' := ⟨Matrix.SpecialLinearGroup.toGL (-1), hSL_le_H' (-1)⟩
    haveI : Fact q.Prime := ⟨hq⟩
    have hx_ord : orderOf xH = q := by
      have hpow : ∀ n : ℕ, (xH ^ n).1.1 = Matrix.diagonal ![(u_q : ZMod r) ^ n, ((u_q : ZMod r)⁻¹) ^ n] := fun n => by
        induction n with
        | zero =>
          ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
            simp only [pow_zero, OneMemClass.coe_one, Units.val_one, Matrix.one_apply, Matrix.diagonal_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, zero_ne_one, one_ne_zero]
        | succ n ih =>
          rw [pow_succ, Subgroup.coe_mul, Units.val_mul, ih]
          change Matrix.diagonal ![(u_q : ZMod r) ^ n, ((u_q : ZMod r)⁻¹) ^ n] *
            Matrix.diagonal ![(u_q : ZMod r), (u_q : ZMod r)⁻¹] = _
          ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, zero_ne_one, one_ne_zero,
              mul_zero, zero_mul, add_zero, zero_add, pow_succ]
      have hq1 : xH ^ q = 1 := Subtype.ext (Units.ext (by
        rw [hpow q]; have hu : (u_q : ZMod r) ^ q = 1 := by rw [← Units.val_pow_eq_pow_val, ← huq_ord, pow_orderOf_eq_one, Units.val_one]
        have hui : ((u_q : ZMod r)⁻¹) ^ q = 1 := by rw [inv_pow, hu, inv_one]
        ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
          simp only [OneMemClass.coe_one, Units.val_one, Matrix.one_apply, Matrix.diagonal_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, zero_ne_one, one_ne_zero, hu, hui]))
      have hne : xH ≠ 1 := fun h => by
        have h00 : (Matrix.diagonal ![(u_q : ZMod r), (u_q : ZMod r)⁻¹]) 0 0 = (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) 0 0 :=
          congr_fun (congr_fun (congr_arg (fun z : H' => z.1.1) h) 0) 0
        have : u_q = 1 := Units.ext (by simpa only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.one_apply_eq, Units.val_one] using h00)
        rw [this, orderOf_one] at huq_ord; exact hq.ne_one huq_ord.symm
      exact orderOf_eq_prime hq1 hne
    -- Build C_q × C_2^2 ≤ H', contradicting hH'_F!
    have hy1_sq : y1H ^ 2 = 1 := Subtype.ext (Units.ext (by rw [sq, Subgroup.coe_mul, Units.val_mul]; ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp [y1H, d_m1, Matrix.mul_apply, Fin.sum_univ_two]))
    have hy2_sq : y2H ^ 2 = 1 := Subtype.ext (Units.ext (by rw [sq, Subgroup.coe_mul, Units.val_mul]; ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp [y2H, Matrix.mul_apply, Fin.sum_univ_two]))
    have hc12 : y1H * y2H = y2H * y1H := Subtype.ext (Units.ext (by ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp [y1H, y2H, d_m1, Matrix.mul_apply, Fin.sum_univ_two]))
    have hc1x : y1H * xH = xH * y1H := Subtype.ext (Units.ext (by
      change Matrix.diagonal ![-1, (1 : ZMod r)] * Matrix.diagonal ![(u_q : ZMod r), (u_q : ZMod r)⁻¹] =
        Matrix.diagonal ![(u_q : ZMod r), (u_q : ZMod r)⁻¹] * Matrix.diagonal ![-1, (1 : ZMod r)]
      ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, zero_ne_one, one_ne_zero,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_zero]))
    have hc2x : y2H * xH = xH * y2H := Subtype.ext (Units.ext (by
      change (-(1 : Matrix (Fin 2) (Fin 2) (ZMod r))) * Matrix.diagonal ![(u_q : ZMod r), (u_q : ZMod r)⁻¹] =
        Matrix.diagonal ![(u_q : ZMod r), (u_q : ZMod r)⁻¹] * (-(1 : Matrix (Fin 2) (Fin 2) (ZMod r)))
      rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one]))
    -- y1H, y2H generate C_2^2 inside C_{H'}(xH)!
    let E2 : Subgroup (Subgroup.centralizer ({xH} : Set H')) :=
      Subgroup.closure {⟨y1H, Subgroup.mem_centralizer_iff.mpr fun _ h => h ▸ hc1x.symm⟩,
                        ⟨y2H, Subgroup.mem_centralizer_iff.mpr fun _ h => h ▸ hc2x.symm⟩}
    let emb2 : Multiplicative (Fin 2 → ZMod 2) →* Subgroup.centralizer ({xH} : Set H') :=
      { toFun := fun v =>
          ⟨y1H ^ (Multiplicative.toAdd v 0).val * y2H ^ (Multiplicative.toAdd v 1).val,
            Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_centralizer_iff.mpr fun _ h => h ▸ hc1x.symm) _)
              (Subgroup.pow_mem _ (Subgroup.mem_centralizer_iff.mpr fun _ h => h ▸ hc2x.symm) _)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b => Subtype.ext (by
          simp only [toAdd_mul, Pi.add_apply, ZMod.val_add]
          have hred1 : ∀ n : ℕ, y1H ^ (n % 2) = y1H ^ n := fun n => by conv_rhs => rw [← Nat.div_add_mod n 2]; rw [pow_add, pow_mul, hy1_sq, one_pow, one_mul]
          have hred2 : ∀ n : ℕ, y2H ^ (n % 2) = y2H ^ n := fun n => by conv_rhs => rw [← Nat.div_add_mod n 2]; rw [pow_add, pow_mul, hy2_sq, one_pow, one_mul]
          rw [hred1, hred2, pow_add, pow_add]
          set a0 := (Multiplicative.toAdd a 0).val
          set a1 := (Multiplicative.toAdd a 1).val
          set b0 := (Multiplicative.toAdd b 0).val
          set b1 := (Multiplicative.toAdd b 1).val
          have hc : Commute (y1H ^ b0) (y2H ^ a1) := (Commute.pow_left hc12 b0).pow_right a1
          change y1H ^ a0 * y1H ^ b0 * (y2H ^ a1 * y2H ^ b1) = (y1H ^ a0 * y2H ^ a1) * (y1H ^ b0 * y2H ^ b1)
          calc y1H ^ a0 * y1H ^ b0 * (y2H ^ a1 * y2H ^ b1) = y1H ^ a0 * (y1H ^ b0 * y2H ^ a1) * y2H ^ b1 := by group
            _ = y1H ^ a0 * (y2H ^ a1 * y1H ^ b0) * y2H ^ b1 := by rw [hc.eq]
            _ = (y1H ^ a0 * y2H ^ a1) * (y1H ^ b0 * y2H ^ b1) := by group) }
    have hemb2_inj : Function.Injective emb2 := by
      rw [injective_iff_map_eq_one]; intro v hv
      have h1 : y1H ^ (Multiplicative.toAdd v 0).val * y2H ^ (Multiplicative.toAdd v 1).val = 1 := congr_arg Subtype.val hv
      have h00 := congr_fun (congr_fun (congr_arg (fun z : H' => z.1.1) h1) 0) 0
      have h11 := congr_fun (congr_fun (congr_arg (fun z : H' => z.1.1) h1) 1) 1
      apply Multiplicative.toAdd.injective; rw [toAdd_one]; ext i
      generalize ha : Multiplicative.toAdd v 0 = a0 at h00 h11
      generalize hb : Multiplicative.toAdd v 1 = b0 at h00 h11
      have hv0 : (0 : ZMod 2).val = 0 := rfl
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      have hab0 : a0 = 0 ∧ b0 = 0 := by
        have ha_cases : a0 = 0 ∨ a0 = 1 := fin2_cases_sp a0
        have hb_cases : b0 = 0 ∨ b0 = 1 := fin2_cases_sp b0
        rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · simp only [hv0, hv1, pow_zero, pow_one, one_mul, y2H, Matrix.SpecialLinearGroup.toGL] at h11
          change (-(1 : Matrix (Fin 2) (Fin 2) (ZMod r))) 1 1 = (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) 1 1 at h11
          simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h11
          exact absurd (by linear_combination -h11 : (2 : ZMod r) = 0) h2ne
        · simp only [hv0, hv1, pow_zero, pow_one, mul_one, y1H, d_m1] at h00
          change (Matrix.diagonal ![-1, (1 : ZMod r)]) 0 0 = (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) 0 0 at h00
          simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.one_apply_eq] at h00
          exact absurd (by linear_combination -h00 : (2 : ZMod r) = 0) h2ne
        · simp only [hv1, pow_one, Subgroup.coe_mul, Units.val_mul, y1H, y2H, d_m1, Matrix.SpecialLinearGroup.toGL] at h11
          change (Matrix.diagonal ![-1, (1 : ZMod r)] * -(1 : Matrix (Fin 2) (Fin 2) (ZMod r))) 1 1 =
            (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) 1 1 at h11
          simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_apply, Matrix.diagonal_apply_eq,
            Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, Matrix.one_apply_eq] at h11
          exact absurd (by linear_combination -h11 : (2 : ZMod r) = 0) h2ne
      rcases fin2_cases_sp i with rfl | rfl
      · rw [ha]; exact hab0.1
      · rw [hb]; exact hab0.2
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hE2_p : IsPGroup 2 emb2.range := (IsPGroup.of_card (n := 2) (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin])).of_surjective _ emb2.rangeRestrict_surjective
    obtain ⟨Sy2, hSy2⟩ := hE2_p.exists_le_sylow
    have h2_dvd_H' : 2 ∣ Nat.card H' := by
      have hy1_ne : y1H ≠ 1 := fun h => by
        have h00 : (Matrix.diagonal ![-1, (1 : ZMod r)]) 0 0 = (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) 0 0 :=
          congr_fun (congr_fun (congr_arg (fun z : H' => z.1.1) h) 0) 0
        simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.one_apply_eq] at h00
        exact h2ne (by linear_combination -h00)
      have hord : orderOf y1H = 2 := orderOf_eq_prime hy1_sq hy1_ne
      exact Nat.dvd_trans (by rw [hord]) (orderOf_dvd_natCard y1H)
    have hSy2_cyc : IsCyclic Sy2 := (hasConditionF_tfae_proved.1.mp hH'_F 2 Nat.prime_two h2_dvd_H') xH
      (fun h => by rw [h, orderOf_one] at hx_ord; exact hq.ne_one hx_ord.symm)
      (by rw [hx_ord]; exact (Nat.coprime_primes hq Nat.prime_two).mpr hq2) Sy2
    have hC22_cyc : IsCyclic (Multiplicative (Fin 2 → ZMod 2)) :=
      isCyclic_of_injective_hom_sp hSy2_cyc ⟨⟨fun v => ⟨emb2 v, hSy2 ⟨v, rfl⟩⟩, Subtype.ext (map_one emb2)⟩, fun a b => Subtype.ext (map_mul emb2 a b)⟩
        (fun a b h => hemb2_inj (congr_arg Subtype.val h))
    obtain ⟨g, hg⟩ := hC22_cyc.exists_generator
    have h2 : g ^ 2 = 1 := Multiplicative.toAdd.injective (by
      rw [toAdd_pow, toAdd_one]; ext i
      simp only [Pi.zero_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      have h2z : (2 : ZMod 2) = 0 := rfl
      rw [h2z, zero_mul])
    have hd := orderOf_dvd_of_pow_eq_one h2
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at hd
    have := Nat.le_of_dvd (by decide) hd; omega

/-- Helper: `MulAut (QuaternionGroup (2 ^ (m - 2)))` is solvable for every `m ≥ 3`. -/
private lemma isSolvable_mulAut_quaternion (m : ℕ) (hm : 3 ≤ m) :
    Group.IsSolvable (MulAut (QuaternionGroup (2 ^ (m - 2)))) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let n := 2 ^ (m - 2)
  have hn_pos : 0 < n := by positivity
  haveI : NeZero (2 * n) := ⟨by omega⟩
  have hcardQ : Nat.card (QuaternionGroup n) = 2 ^ m := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; dsimp only [n]
    rw [show 4 = 2 ^ 2 by decide, ← pow_add, show 2 + (m - 2) = m by omega]
  by_cases hm3 : m = 3
  · subst hm3
    -- Aut(Q_8) embeds into Perm (6 elements of order 4); even simpler, act on Q_8 ⧸ Z(Q_8) (order 4)!
    -- Kernel K = {α | ∀ x, α x = x ∨ α x = x * z} has exponent 2 (abelian!), and image embeds into Perm (3 nonid elements of Q_8/Z) ≃ S_3 (solvable)!
    let Q8 := QuaternionGroup (2 ^ (3 - 2))
    let Z8 : Subgroup Q8 := Subgroup.center Q8
    haveI : Z8.Normal := inferInstance
    let πA : MulAut Q8 →* MulAut (Q8 ⧸ Z8) :=
      { toFun := fun α => QuotientGroup.congr Z8 Z8 α (by
          ext x; simp only [Subgroup.mem_map, Z8, Subgroup.mem_center_iff]
          constructor
          · rintro ⟨y, hy, rfl⟩ g; have := congr_arg α (hy (α.symm g)); simpa [map_mul] using this
          · intro hx; refine ⟨α.symm x, fun g => ?_, by simp⟩; have := congr_arg α.symm (hx (α g)); simpa [map_mul] using this)
        map_one' := by ext y; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y; rfl
        map_mul' := fun α β => by ext y; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y; rfl }
    -- Kernel πA.ker is abelian (in fact a 2-group, since each of the 2 generators a 1, xa 0 has at most 2 images)!
    have hker_ab : IsMulCommutative πA.ker := by
      -- For α ∈ πA.ker, α x = x * z(x) with z(x) ∈ Z8 = {1, a 2} fixed by every α ∈ MulAut Q8!
      have hfixZ : ∀ (α : MulAut Q8) (z : Q8), z ∈ Z8 → α z = z := fun α z hz => by
        have hz_cases : z = 1 ∨ z = QuaternionGroup.a 2 := by
          revert hz; cases z with
          | a k =>
            fin_cases k
            · intro _; exact Or.inl rfl
            · intro h; exfalso; have := Subgroup.mem_center_iff.mp h (QuaternionGroup.xa 0); revert this; decide
            · intro _; exact Or.inr rfl
            · intro h; exfalso; have := Subgroup.mem_center_iff.mp h (QuaternionGroup.xa 0); revert this; decide
          | xa k =>
            fin_cases k <;> (intro h; exfalso; have := Subgroup.mem_center_iff.mp h (QuaternionGroup.a 1); revert this; decide)
        rcases hz_cases with rfl | rfl
        · exact map_one α
        · -- a 2 is the unique involution of Q8!
          have hsq : α (QuaternionGroup.a 2) ^ 2 = 1 := by rw [← map_pow]; change α (QuaternionGroup.a 2 ^ 2) = 1; rw [show (QuaternionGroup.a 2 : Q8) ^ 2 = 1 by decide, map_one]
          have hne : α (QuaternionGroup.a 2) ≠ 1 := fun h => (by decide : (QuaternionGroup.a 2 : Q8) ≠ 1) (α.injective (h.trans (map_one α).symm))
          revert hsq hne; generalize α (QuaternionGroup.a 2) = w
          cases w with | a k => fin_cases k <;> decide | xa k => fin_cases k <;> decide
      refine ⟨⟨fun α β => Subtype.ext (MulEquiv.ext fun x => ?_)⟩⟩
      have hαx : x⁻¹ * α.1 x ∈ Z8 := (QuotientGroup.eq_one_iff _).mp (by
        have h1 := MulEquiv.congr_fun α.2 (QuotientGroup.mk x)
        change QuotientGroup.mk (α.1 x) = QuotientGroup.mk x at h1
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, inv_mul_cancel])
      have hβx : x⁻¹ * β.1 x ∈ Z8 := (QuotientGroup.eq_one_iff _).mp (by
        have h1 := MulEquiv.congr_fun β.2 (QuotientGroup.mk x)
        change QuotientGroup.mk (β.1 x) = QuotientGroup.mk x at h1
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, inv_mul_cancel])
      set z1 := x⁻¹ * α.1 x; set z2 := x⁻¹ * β.1 x
      have hα_eq : α.1 x = x * z1 := by dsimp only [z1]; group
      have hβ_eq : β.1 x = x * z2 := by dsimp only [z2]; group
      have hc_z : z1 * z2 = z2 * z1 := (Subgroup.mem_center_iff.mp hαx z2).symm
      change α.1 (β.1 x) = β.1 (α.1 x)
      calc α.1 (β.1 x) = α.1 (x * z2) := by rw [hβ_eq]
        _ = α.1 x * α.1 z2 := map_mul α.1 x z2
        _ = x * z1 * z2 := by rw [hα_eq, hfixZ α.1 z2 hβx]
        _ = x * (z2 * z1) := by rw [mul_assoc, hc_z]
        _ = x * z2 * z1 := by group
        _ = β.1 x * β.1 z1 := by rw [← hβ_eq, hfixZ β.1 z1 hαx]
        _ = β.1 (x * z1) := (map_mul β.1 x z1).symm
        _ = β.1 (α.1 x) := by rw [← hα_eq]
    have hker_solv : Group.IsSolvable πA.ker := isSolvable_of_comm_sp
    -- MulAut (Q8 ⧸ Z8) has order dividing |Perm (Q8 ⧸ Z8 \ {1})| = 6 (solvable: S_3)!
    have hZ8_card : Nat.card Z8 = 2 := by
      have hZ_iff : ∀ z : Q8, z ∈ Z8 ↔ z = 1 ∨ z = QuaternionGroup.a 2 := fun z => by
        constructor
        · intro hz; cases z with
          | a k =>
            fin_cases k
            · exact Or.inl rfl
            · exfalso; have := Subgroup.mem_center_iff.mp hz (QuaternionGroup.xa 0); revert this; decide
            · exact Or.inr rfl
            · exfalso; have := Subgroup.mem_center_iff.mp hz (QuaternionGroup.xa 0); revert this; decide
          | xa k =>
            fin_cases k <;> (exfalso; have := Subgroup.mem_center_iff.mp hz (QuaternionGroup.a 1); revert this; decide)
        · rintro (rfl | rfl)
          · exact Z8.one_mem
          · rw [Subgroup.mem_center_iff]; intro g
            cases g with
            | a k => fin_cases k <;> decide
            | xa k => fin_cases k <;> decide
      let eZ2 : Fin 2 ≃ Z8 :=
        { toFun := fun i => if i = 0 then ⟨1, Z8.one_mem⟩ else ⟨QuaternionGroup.a 2, (hZ_iff _).mpr (Or.inr rfl)⟩
          invFun := fun z => if z.1 = 1 then 0 else 1
          left_inv := fun i => by fin_cases i <;> simp [show (QuaternionGroup.a 2 : Q8) ≠ 1 by decide]
          right_inv := fun z => by
            rcases (hZ_iff z.1).mp z.2 with h1 | h2
            · exact Subtype.ext (by simp [h1])
            · exact Subtype.ext (by simp [h2, show (QuaternionGroup.a 2 : Q8) ≠ 1 by decide]) }
      rw [← Nat.card_congr eZ2, Nat.card_fin]
    have hQ_card : Nat.card (Q8 ⧸ Z8) = 4 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup Z8
      rw [hcardQ, hZ8_card] at h1; omega
    let NZ := {y : Q8 ⧸ Z8 // y ≠ 1}
    have hNZ_card : Nat.card NZ = 3 := by
      let _ : Fintype (Q8 ⧸ Z8) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hQ_card]
    let act3 : MulAut (Q8 ⧸ Z8) →* Equiv.Perm NZ :=
      { toFun := fun α =>
          { toFun := fun y => ⟨α y.1, fun h => y.2 (α.injective (h.trans (map_one α).symm))⟩
            invFun := fun y => ⟨α.symm y.1, fun h => y.2 (α.symm.injective (h.trans (map_one α.symm).symm))⟩
            left_inv := fun _ => Subtype.ext (α.symm_apply_apply _)
            right_inv := fun _ => Subtype.ext (α.apply_symm_apply _) }
        map_one' := by ext y; rfl
        map_mul' := fun _ _ => by ext y; rfl }
    have hact3_inj : Function.Injective act3 := fun α β h => MulEquiv.ext fun y => by
      by_cases hy : y = 1
      · rw [hy, map_one, map_one]
      · exact congr_arg Subtype.val (Equiv.Perm.congr_fun h ⟨y, hy⟩)
    -- Equiv.Perm NZ ≃* Equiv.Perm (Fin 3) is solvable (order 6: index-2 cyclic A_3)!
    have hS3_solv : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
      have hsign_surj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) := fun u => by
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, map_one _⟩
        · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
      have hq_card : Nat.card (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 := by
        rw [show alternatingGroup (Fin 3) = Equiv.Perm.sign.ker from rfl,
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective Equiv.Perm.sign hsign_surj).toEquiv,
          Nat.card_eq_fintype_card]; decide
      have hA3_card : Nat.card (alternatingGroup (Fin 3)) = 3 := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (alternatingGroup (Fin 3))
        have hS : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
        rw [hq_card, hS] at h1; omega
      have hA3_ab : IsMulCommutative (alternatingGroup (Fin 3)) := by
        have : IsCyclic (alternatingGroup (Fin 3)) := isCyclic_of_prime_card (p := 3) hA3_card
        exact inferInstance
      have hA3_solv : Group.IsSolvable (alternatingGroup (Fin 3)) := isSolvable_of_comm_sp
      have hq_solv : Group.IsSolvable (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) := by
        have : IsCyclic (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) := isCyclic_of_prime_card (p := 2) hq_card
        exact isSolvable_of_comm_sp
      exact Group.isSolvable_of_ker_le_range (f := (alternatingGroup (Fin 3)).subtype) (g := QuotientGroup.mk' (alternatingGroup (Fin 3))) (by
        rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
    let e3 : NZ ≃ Fin 3 := Finite.equivFinOfCardEq hNZ_card
    let ePerm : Equiv.Perm NZ ≃* Equiv.Perm (Fin 3) :=
      { toEquiv := Equiv.permCongr e3
        map_mul' := fun σ τ => by ext i; simp [Equiv.permCongr_apply] }
    let emb3 : MulAut (Q8 ⧸ Z8) →* Equiv.Perm (Fin 3) := ePerm.toMonoidHom.comp act3
    have hemb3_inj : Function.Injective emb3 := ePerm.injective.comp hact3_inj
    have hAutQ_solv : Group.IsSolvable (MulAut (Q8 ⧸ Z8)) := by
      let eR : MulAut (Q8 ⧸ Z8) ≃* emb3.range := MulEquiv.ofBijective emb3.rangeRestrict
        ⟨fun a b h => hemb3_inj (congr_arg Subtype.val h), emb3.rangeRestrict_surjective⟩
      exact solvable_of_surjective eR.symm.surjective
    have hq_solv : Group.IsSolvable (MulAut Q8 ⧸ πA.ker) :=
      solvable_of_surjective (QuotientGroup.quotientKerEquivRange πA).symm.surjective
    exact Group.isSolvable_of_ker_le_range (f := πA.ker.subtype) (g := QuotientGroup.mk' πA.ker) (by
      rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
  · -- m ≥ 4: C := ⟨a 1⟩ (order 2^(m-1) ≥ 8) is characteristic in Q_{2^m} (since all xa k have order 4)!
    have hm4 : 4 ≤ m := by omega
    have h2n_ge8 : 8 ≤ 2 * n := by
      dsimp only [n]; have : 4 ≤ 2 ^ (m - 2) := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)); omega
    let C : Subgroup (QuaternionGroup n) := Subgroup.zpowers (QuaternionGroup.a (1 : ZMod (2 * n)))
    have ha_pow : ∀ (k : ZMod (2 * n)) (t : ℕ), (QuaternionGroup.a k : QuaternionGroup n) ^ t = QuaternionGroup.a (t • k) := fun k t => by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, ih, succ_nsmul]; rfl
    have ha_zpow : ∀ (k : ZMod (2 * n)) (t : ℤ), (QuaternionGroup.a k : QuaternionGroup n) ^ t = QuaternionGroup.a (t • k) := fun k t => by
      cases t with
      | ofNat s => rw [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul]; exact ha_pow k s
      | negSucc s =>
        rw [zpow_negSucc, ha_pow, negSucc_zsmul]
        change (QuaternionGroup.a ((s + 1) • k) : QuaternionGroup n)⁻¹ = QuaternionGroup.a (-((s + 1) • k)); rfl
    have hC_char : ∀ α : MulAut (QuaternionGroup n), C.map α.toMonoidHom = C := fun α => by
      -- Every element of C has order ∣ 2^(m-1), and a 1 has order 2^(m-1) ≥ 8; every xa k has order 4!
      have ha1_ord : orderOf (QuaternionGroup.a (1 : ZMod (2 * n)) : QuaternionGroup n) = 2 * n := by
        have h1 : (QuaternionGroup.a (1 : ZMod (2 * n)) : QuaternionGroup n) ^ (2 * n) = 1 := by
          rw [ha_pow]; change QuaternionGroup.a ((2 * n : ℕ) • (1 : ZMod (2 * n))) = QuaternionGroup.a 0
          simp [nsmul_eq_mul, ZMod.natCast_self]
        apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h1)
        have h2 := pow_orderOf_eq_one (QuaternionGroup.a (1 : ZMod (2 * n)) : QuaternionGroup n)
        rw [ha_pow] at h2
        have h3 : ((orderOf (QuaternionGroup.a (1 : ZMod (2 * n)) : QuaternionGroup n) : ℕ) : ZMod (2 * n)) = 0 := by
          have := QuaternionGroup.a.inj h2; simpa [nsmul_eq_mul] using this
        exact (ZMod.natCast_eq_zero_iff _ _).mp h3
      have hαa1_inC : α (QuaternionGroup.a (1 : ZMod (2 * n))) ∈ C := by
        have hord : orderOf (α (QuaternionGroup.a (1 : ZMod (2 * n)))) = 2 * n :=
          (orderOf_injective α.toMonoidHom α.injective _).trans ha1_ord
        cases h : α (QuaternionGroup.a (1 : ZMod (2 * n))) with
        | a k =>
          refine ⟨k.val, ?_⟩; change (QuaternionGroup.a (1 : ZMod (2 * n)) : QuaternionGroup n) ^ (k.val : ℤ) = QuaternionGroup.a k
          rw [zpow_natCast, ha_pow]; congr 1; simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
        | xa k =>
          exfalso; rw [h] at hord
          have h4 : (QuaternionGroup.xa k : QuaternionGroup n) ^ 4 = 1 := by
            have h2 : (QuaternionGroup.xa k : QuaternionGroup n) ^ 2 = QuaternionGroup.a (n : ZMod (2 * n)) := by
              rw [sq, QuaternionGroup.xa_mul_xa]; simp
            rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h2, ha_pow]
            change QuaternionGroup.a (2 • (n : ZMod (2 * n))) = QuaternionGroup.a 0
            congr 1; rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_self]
          have hd := orderOf_dvd_of_pow_eq_one h4; rw [hord] at hd
          have := Nat.le_of_dvd (by decide) hd; omega
      have hle : C.map α.toMonoidHom ≤ C := by
        rintro _ ⟨x, ⟨k, rfl⟩, rfl⟩; rw [map_zpow]; exact C.zpow_mem hαa1_inC k
      exact Subgroup.eq_of_le_of_card_ge hle (by rw [← Nat.card_congr (C.equivMapOfInjective α.toMonoidHom α.injective).toEquiv])
    let resC : MulAut (QuaternionGroup n) →* MulAut C :=
      { toFun := fun α => (C.equivMapOfInjective α.toMonoidHom α.injective).trans (MulEquiv.subgroupCongr (hC_char α))
        map_one' := by ext x; rfl
        map_mul' := fun _ _ => by ext x; rfl }
    have hAutC_ab : IsMulCommutative (MulAut C) := isMulCommutative_mulAut_of_isCyclic
    have hAutC_solv : Group.IsSolvable (MulAut C) := isSolvable_of_comm_sp
    have hker_2grp : IsPGroup 2 resC.ker := by
      let φK : resC.ker →* Multiplicative (ZMod (2 * n)) :=
        { toFun := fun α =>
            match α.1 (QuaternionGroup.xa 0) with
            | QuaternionGroup.a _ => 1
            | QuaternionGroup.xa k => Multiplicative.ofAdd k
          map_one' := by simp
          map_mul' := fun α β => by
            have hxa : ∀ γ : resC.ker, ∃ k : ZMod (2 * n), γ.1 (QuaternionGroup.xa 0) = QuaternionGroup.xa k := fun γ => by
              cases h : γ.1 (QuaternionGroup.xa 0) with
              | a k =>
                exfalso
                have hin : QuaternionGroup.a k ∈ C := ⟨k.val, by
                  change (QuaternionGroup.a 1 : QuaternionGroup n) ^ (k.val : ℤ) = QuaternionGroup.a k
                  rw [zpow_natCast, ha_pow]; congr 1; simp [nsmul_eq_mul, ZMod.natCast_zmod_val]⟩
                have hxa_in : (QuaternionGroup.xa 0 : QuaternionGroup n) ∈ C := by
                  have h1 : γ.1.symm (QuaternionGroup.a k) ∈ C :=
                    (hC_char γ.1.symm).le ⟨QuaternionGroup.a k, hin, rfl⟩
                  rwa [← h, γ.1.symm_apply_apply] at h1
                rcases hxa_in with ⟨t, ht⟩
                dsimp only at ht
                have hpow_t : (QuaternionGroup.a 1 : QuaternionGroup n) ^ t = QuaternionGroup.a (t : ZMod (2 * n)) := by
                  rw [ha_zpow]; simp [zsmul_eq_mul]
                rw [hpow_t] at ht; cases ht
              | xa k => exact ⟨k, rfl⟩
            have hfix_a : ∀ (γ : resC.ker) (j : ZMod (2 * n)), γ.1 (QuaternionGroup.a j) = QuaternionGroup.a j := fun γ j => by
              have hin : QuaternionGroup.a j ∈ C := ⟨j.val, by
                change (QuaternionGroup.a 1 : QuaternionGroup n) ^ (j.val : ℤ) = QuaternionGroup.a j
                rw [zpow_natCast, ha_pow]; congr 1; simp [nsmul_eq_mul, ZMod.natCast_zmod_val]⟩
              have h1 := MulEquiv.congr_fun γ.2 ⟨QuaternionGroup.a j, hin⟩
              exact congr_arg Subtype.val h1
            obtain ⟨kα, hkα⟩ := hxa α; obtain ⟨kβ, hkβ⟩ := hxa β
            have hcomp : (α * β).1 (QuaternionGroup.xa 0) = QuaternionGroup.xa (kα + kβ) := by
              change α.1 (β.1 (QuaternionGroup.xa 0)) = _
              rw [hkβ, show QuaternionGroup.xa kβ = QuaternionGroup.xa 0 * QuaternionGroup.a kβ by simp,
                map_mul, hkα, hfix_a α kβ]; simp
            change (match (α * β).1 (QuaternionGroup.xa 0) with | QuaternionGroup.a _ => 1 | QuaternionGroup.xa k => Multiplicative.ofAdd k) =
              (match α.1 (QuaternionGroup.xa 0) with | QuaternionGroup.a _ => 1 | QuaternionGroup.xa k => Multiplicative.ofAdd k) *
              (match β.1 (QuaternionGroup.xa 0) with | QuaternionGroup.a _ => 1 | QuaternionGroup.xa k => Multiplicative.ofAdd k)
            rw [hcomp, hkα, hkβ]; rfl }
      have hφK_inj : Function.Injective φK := by
        rw [injective_iff_map_eq_one]; intro α hα
        have hfix_a : ∀ j : ZMod (2 * n), α.1 (QuaternionGroup.a j) = QuaternionGroup.a j := fun j => by
          have hin : QuaternionGroup.a j ∈ C := ⟨j.val, by
            change (QuaternionGroup.a 1 : QuaternionGroup n) ^ (j.val : ℤ) = QuaternionGroup.a j
            rw [zpow_natCast, ha_pow]; congr 1; simp [nsmul_eq_mul, ZMod.natCast_zmod_val]⟩
          exact congr_arg Subtype.val (MulEquiv.congr_fun α.2 ⟨QuaternionGroup.a j, hin⟩)
        have hxa0 : α.1 (QuaternionGroup.xa 0) = QuaternionGroup.xa 0 := by
          cases h : α.1 (QuaternionGroup.xa 0) with
          | a k =>
            exfalso
            have hin : QuaternionGroup.a k ∈ C := ⟨k.val, by
              change (QuaternionGroup.a 1 : QuaternionGroup n) ^ (k.val : ℤ) = QuaternionGroup.a k
              rw [zpow_natCast, ha_pow]; congr 1; simp [nsmul_eq_mul, ZMod.natCast_zmod_val]⟩
            have hxa_in : (QuaternionGroup.xa 0 : QuaternionGroup n) ∈ C := by
              have h1 : α.1.symm (QuaternionGroup.a k) ∈ C :=
                (hC_char α.1.symm).le ⟨QuaternionGroup.a k, hin, rfl⟩
              rwa [← h, α.1.symm_apply_apply] at h1
            rcases hxa_in with ⟨t, ht⟩
            dsimp only at ht
            rw [show (QuaternionGroup.a 1 : QuaternionGroup n) ^ t = QuaternionGroup.a (t : ZMod (2 * n)) by
              rw [ha_zpow]; simp [zsmul_eq_mul]] at ht; cases ht
          | xa k =>
            have hk0 : k = 0 := by
              change (match α.1 (QuaternionGroup.xa 0) with | QuaternionGroup.a _ => 1 | QuaternionGroup.xa j => Multiplicative.ofAdd j) = 1 at hα
              rw [h] at hα
              exact Multiplicative.ofAdd.injective (hα.trans ofAdd_zero.symm)
            rw [hk0]
        apply Subtype.ext; ext x; cases x with
        | a j => exact hfix_a j
        | xa j => rw [show QuaternionGroup.xa j = QuaternionGroup.xa 0 * QuaternionGroup.a j by simp, map_mul, hxa0, hfix_a j]; simp
      have hZ_2grp : IsPGroup 2 (Multiplicative (ZMod (2 * n))) := IsPGroup.of_card (n := m - 1) (by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; dsimp only [n]
        rw [← pow_succ', show m - 2 + 1 = m - 1 by omega])
      exact hZ_2grp.of_injective φK hφK_inj
    have hker_solv : Group.IsSolvable resC.ker := by haveI := hker_2grp.isNilpotent; infer_instance
    have hq_solv : Group.IsSolvable (MulAut (QuaternionGroup n) ⧸ resC.ker) :=
      solvable_of_surjective (QuotientGroup.quotientKerEquivRange resC).symm.surjective
    exact Group.isSolvable_of_ker_le_range (f := resC.ker.subtype) (g := QuotientGroup.mk' resC.ker) (by
      rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

private lemma pow3_gt_poly_sp : ∀ k : ℕ, 6 ≤ k → 8 * k * (2 * k + 1) < 3 ^ k - 1 := fun k hk => by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk6 : k = 5
    · subst hk6; decide
    · have hk6' : 6 ≤ k := by omega
      have h1 := ih hk6'
      have h3k : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
      have hstep : 8 * (k + 1) * (2 * (k + 1) + 1) < 3 * (8 * k * (2 * k + 1)) := by nlinarith
      have h3ge : 729 ≤ 3 ^ k := le_trans (by decide : 729 ≤ 3 ^ 6) (Nat.pow_le_pow_right (by decide) hk6')
      omega

set_option maxHeartbeats 3200000 in
/-- **Steps 5 & 6 (Closing all nonsolvable faithful irreducible split `G = V ⋊ H` with `r ∣ |H|`)**. -/
private lemma split_faithful_irred_false
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem)
    (hBloom : BloomPSL3Maximal) (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) (hR : HasPropertyR G)
    (r : ℕ) (hr : r.Prime) (V H : Subgroup G) [V.Normal]
    (hVmin : IsMinimalNormal V) (hVp : IsPGroup r V) (hVab : IsMulCommutative V)
    (hVexp : ∀ v : V, v ^ r = 1) (hVnc : ¬ IsCyclic V)
    (hdisj : V ⊓ H = ⊥) (hsup : V ⊔ H = ⊤)
    (hFaith : Subgroup.centralizer (V : Set G) = V)
    (hrH : r ∣ Nat.card H) :
    False := by
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Step 1: Every Sylow r-subgroup Q of H is cyclic!
  have hQ_cyc_all : ∀ Q : Sylow r H, IsCyclic Q := fun Q =>
    split_sylow_cyclic hr hR V H hVmin.2.1 hVp hVab hVexp hdisj hsup Q
  -- H ≃* G ⧸ V is nonsolvable and satisfies HasPropertyR H and HasConditionF H!
  let eHV : H ≃* (G ⧸ V) :=
    MulEquiv.ofBijective ((QuotientGroup.mk' V).comp H.subtype) ⟨by
      rw [injective_iff_map_eq_one]; intro h hh
      have hV : h.1 ∈ V := (QuotientGroup.eq_one_iff h.1).mp hh
      exact Subtype.ext (Subgroup.mem_bot.mp (hdisj ▸ ⟨hV, h.2⟩)), fun y => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      have hg : g ∈ V ⊔ H := hsup.symm ▸ Subgroup.mem_top g
      rw [← SetLike.mem_coe, Subgroup.normal_mul V H] at hg; rcases hg with ⟨v, hv, h, hh, rfl⟩
      refine ⟨⟨h, hh⟩, ?_⟩
      change QuotientGroup.mk h = QuotientGroup.mk (v * h)
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff v).mpr hv, one_mul]⟩
  have hH_R : HasPropertyR H := hasPropertyR_of_mulEquiv eHV (lem_2_1_basics_proved.1 V hR)
  have hH_ns : ¬ Group.IsSolvable H := fun hs => hns (by
    have hV_solv : Group.IsSolvable V := isSolvable_of_comm_sp
    have hQ_solv : Group.IsSolvable (G ⧸ V) := solvable_of_surjective eHV.surjective
    exact Group.isSolvable_of_ker_le_range (f := V.subtype) (g := QuotientGroup.mk' V) (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
  have hF : HasConditionF G := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
    (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hR) q hq hdvd))
  have hH_F : HasConditionF H := hasConditionF_of_subgroup hF H
  -- Step 2: r ≠ 2 (if r = 2, Syl_2(H) is cyclic ⇒ H solvable by burnside_solvable_of_cyclic_sylow2)!
  have hr2 : r ≠ 2 := by
    intro h2; subst h2
    obtain ⟨Q2⟩ := (inferInstance : Nonempty (Sylow 2 H))
    exact hH_ns (burnside_solvable_of_cyclic_sylow2 hFT (Nat.card H) H rfl hQ_cyc_all)
  have h2ne : (2 : ZMod r) ≠ 0 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 r).mp h))
  -- Build faithful irreducible linear representation ρ : H ↪ GL(d, ZMod r) on Additive V!
  letI : CommGroup V := { (inferInstance : Group V) with mul_comm := hVab.is_comm.comm }
  letI : AddCommGroup (Additive V) := inferInstance
  letI : Module (ZMod r) (Additive V) := zmodModuleOfExp hVexp
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ, Module.finrank (ZMod r) (Additive V) = d := ⟨_, rfl⟩
  let bV : Module.Basis (Fin d) (ZMod r) (Additive V) := Module.finBasisOfFinrankEq (ZMod r) (Additive V) hd_def
  let eV : Additive V ≃ₗ[ZMod r] (Fin d → ZMod r) := bV.equivFun
  have hV_card : Nat.card V = r ^ d := by
    let _ : Fintype (Additive V) := Fintype.ofFinite _
    rw [Nat.card_congr Additive.ofMul, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod r) (V := Additive V), hd_def, ZMod.card]
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt; have : d = 0 ∨ d = 1 := by omega
    rcases this with hd0 | hd1
    · rw [hd0, pow_zero] at hV_card; exact hVmin.2.1 (Subgroup.card_eq_one.mp hV_card)
    · rw [hd1, pow_one] at hV_card; exact hVnc (isCyclic_of_prime_card hV_card)
  let hActV (h : H) : Additive V →ₗ[ZMod r] Additive V :=
    { toFun := fun v => Additive.ofMul ⟨h.1 * (Additive.toMul v).1 * h.1⁻¹, hVmin.1.conj_mem _ (Additive.toMul v).2 h.1⟩
      map_add' := fun u w => congr_arg Additive.ofMul (Subtype.ext (by
        change h.1 * ((Additive.toMul u).1 * (Additive.toMul w).1) * h.1⁻¹ =
          (h.1 * (Additive.toMul u).1 * h.1⁻¹) * (h.1 * (Additive.toMul w).1 * h.1⁻¹); group))
      map_smul' := fun c v => congr_arg Additive.ofMul (Subtype.ext (by
        change h.1 * ((Additive.toMul v).1 ^ c.val) * h.1⁻¹ = (h.1 * (Additive.toMul v).1 * h.1⁻¹) ^ c.val
        exact map_pow (MulAut.conj h.1) (Additive.toMul v).1 c.val)) }
  have hActV_one : hActV 1 = LinearMap.id := LinearMap.ext fun v => by
    apply Additive.toMul.injective; apply Subtype.ext
    change 1 * (Additive.toMul v).1 * 1⁻¹ = (Additive.toMul v).1; group
  have hActV_mul : ∀ h₁ h₂ : H, hActV (h₁ * h₂) = (hActV h₁).comp (hActV h₂) := fun h₁ h₂ =>
    LinearMap.ext fun v => congr_arg Additive.ofMul (Subtype.ext (by
      change (h₁.1 * h₂.1) * (Additive.toMul v).1 * (h₁.1 * h₂.1)⁻¹ =
        h₁.1 * (h₂.1 * (Additive.toMul v).1 * h₂.1⁻¹) * h₁.1⁻¹; group))
  let ρ : H →* Matrix.GeneralLinearGroup (Fin d) (ZMod r) :=
    { toFun := fun h =>
        ⟨LinearMap.toMatrix bV bV (hActV h), LinearMap.toMatrix bV bV (hActV h⁻¹),
          by rw [← LinearMap.toMatrix_comp bV bV bV, ← hActV_mul, mul_inv_cancel, hActV_one, LinearMap.toMatrix_id bV],
          by rw [← LinearMap.toMatrix_comp bV bV bV, ← hActV_mul, inv_mul_cancel, hActV_one, LinearMap.toMatrix_id bV]⟩
      map_one' := Units.ext (by change LinearMap.toMatrix bV bV (hActV 1) = 1; rw [hActV_one, LinearMap.toMatrix_id bV])
      map_mul' := fun h₁ h₂ => Units.ext (by
        change LinearMap.toMatrix bV bV (hActV (h₁ * h₂)) = LinearMap.toMatrix bV bV (hActV h₁) * LinearMap.toMatrix bV bV (hActV h₂)
        rw [hActV_mul, LinearMap.toMatrix_comp bV bV bV]) }
  have hρ_mulVec : ∀ (h : H) (v : Additive V), (ρ h).1.mulVec (eV v) = eV (hActV h v) := fun h v =>
    LinearMap.toMatrix_mulVec_repr bV bV (hActV h) v
  have hρ_inj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]; intro h hh
    have hlin : hActV h = LinearMap.id := (LinearMap.toMatrix bV bV).injective (by
      rw [LinearMap.toMatrix_id bV]; exact congr_arg Units.val hh)
    have hhC : h.1 ∈ Subgroup.centralizer (V : Set G) := Subgroup.mem_centralizer_iff.mpr fun v hv => by
      have h1 : h.1 * v * h.1⁻¹ = v := congr_arg Subtype.val (Additive.ofMul.injective (LinearMap.congr_fun hlin (Additive.ofMul ⟨v, hv⟩)))
      calc v * h.1 = (h.1 * v * h.1⁻¹) * h.1 := by rw [h1]
        _ = h.1 * v := by group
    rw [hFaith] at hhC
    exact Subtype.ext (Subgroup.mem_bot.mp (hdisj ▸ ⟨hhC, h.2⟩))
  have hρ_irred : ∀ W : Submodule (ZMod r) (Fin d → ZMod r),
      (∀ h : H, ∀ w ∈ W, (ρ h).1.mulVec w ∈ W) → W = ⊥ ∨ W = ⊤ := fun W hW_inv => by
    let K : Subgroup G :=
      { carrier := {g | ∃ hV : g ∈ V, eV (Additive.ofMul ⟨g, hV⟩) ∈ W}
        one_mem' := ⟨V.one_mem, by change eV 0 ∈ W; rw [map_zero]; exact W.zero_mem⟩
        mul_mem' := by rintro a b ⟨ha, hWa⟩ ⟨hb, hWb⟩; exact ⟨V.mul_mem ha hb, by
          have : Additive.ofMul (⟨a * b, V.mul_mem ha hb⟩ : V) = Additive.ofMul ⟨a, ha⟩ + Additive.ofMul ⟨b, hb⟩ := rfl
          rw [this, map_add]; exact W.add_mem hWa hWb⟩
        inv_mem' := by rintro a ⟨ha, hWa⟩; exact ⟨V.inv_mem ha, by
          have : Additive.ofMul (⟨a⁻¹, V.inv_mem ha⟩ : V) = -Additive.ofMul ⟨a, ha⟩ := rfl
          rw [this, map_neg]; exact W.neg_mem hWa⟩ }
    have hK_norm : K.Normal := by
      constructor; rintro a ⟨ha, hWa⟩ g
      refine ⟨hVmin.1.conj_mem a ha g, ?_⟩
      have hg : g ∈ V ⊔ H := hsup.symm ▸ Subgroup.mem_top g
      rw [← SetLike.mem_coe, Subgroup.normal_mul V H] at hg; rcases hg with ⟨vg, hvg, hg', hhg', rfl⟩
      have hconj : vg * hg' * a * (vg * hg')⁻¹ = hg' * a * hg'⁻¹ := by
        have h1 : hg' * a * hg'⁻¹ ∈ V := hVmin.1.conj_mem a ha hg'
        have hc : vg * (hg' * a * hg'⁻¹) = (hg' * a * hg'⁻¹) * vg :=
          congr_arg Subtype.val ((IsMulCommutative.is_comm (M := V)).comm ⟨vg, hvg⟩ ⟨hg' * a * hg'⁻¹, h1⟩)
        calc vg * hg' * a * (vg * hg')⁻¹ = vg * (hg' * a * hg'⁻¹) * vg⁻¹ := by group
          _ = (hg' * a * hg'⁻¹) * vg * vg⁻¹ := by rw [hc]
          _ = hg' * a * hg'⁻¹ := by group
      have h1 := hρ_mulVec ⟨hg', hhg'⟩ (Additive.ofMul ⟨a, ha⟩)
      have h2 : (⟨vg * hg' * a * (vg * hg')⁻¹, hVmin.1.conj_mem a ha (vg * hg')⟩ : V) =
          ⟨hg' * a * hg'⁻¹, hVmin.1.conj_mem a ha hg'⟩ := Subtype.ext hconj
      rw [h2]; change eV (hActV ⟨hg', hhg'⟩ (Additive.ofMul ⟨a, ha⟩)) ∈ W; rw [← h1]; exact hW_inv ⟨hg', hhg'⟩ _ hWa
    rcases hVmin.2.2 K hK_norm (fun _ h => h.1) with hb | ht
    · left; rw [eq_bot_iff]; intro w hw; obtain ⟨v, rfl⟩ := eV.surjective w
      have hv1 : (Additive.toMul v).1 = 1 := Subgroup.mem_bot.mp (hb ▸ ⟨(Additive.toMul v).2, by simpa using hw⟩)
      rw [show v = 0 from Additive.toMul.injective (Subtype.ext hv1), map_zero]; exact Submodule.zero_mem _
    · right; rw [eq_top_iff]; intro w _; obtain ⟨v, rfl⟩ := eV.surjective w
      exact by simpa using (ht.symm ▸ (Additive.toMul v).2 : (Additive.toMul v).1 ∈ K).2
  -- Show O_r(H) = ⊥ (any normal r-subgroup of H fixes a nonzero vector in V, hence fixes ALL of V by irreducibility, hence = ⊥)!
  have hOr_H : corePSubgroup H r = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    let O := corePSubgroup H r
    have hO_p : IsPGroup r O := by
      obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow r H))
      have hle : O ≤ (Q : Subgroup H) := sSup_le fun N hN => by haveI : N.Normal := hN.1; exact hN.2.le_sylow_of_normal Q
      exact Q.isPGroup'.of_injective ⟨⟨fun y => ⟨y.1, hle y.2⟩, rfl⟩, fun _ _ => rfl⟩ (fun a b h => Subtype.ext (congr_arg (fun z : Q => z.1) h))
    -- Fixed-point subspace W := {w | ∀ y ∈ O, (ρ y).1 *ᵥ w = w} is nonzero and H-invariant ⇒ W = ⊤ ⇒ O = ⊥!
    let W : Submodule (ZMod r) (Fin d → ZMod r) :=
      { carrier := {w | ∀ y : O, (ρ y.1).1.mulVec w = w}
        add_mem' := fun ha hb y => by rw [Matrix.mulVec_add, ha y, hb y]
        zero_mem' := fun y => Matrix.mulVec_zero _
        smul_mem' := fun c _ hw y => by rw [Matrix.mulVec_smul, hw y] }
    have hW_ne : W ≠ ⊥ := by
      letI : MulAction O (Fin d → ZMod r) :=
        { smul := fun y w => (ρ y.1).1.mulVec w
          one_smul := fun w => by change (ρ (1 : O).1).1.mulVec w = w; rw [OneMemClass.coe_one, map_one]; exact Matrix.one_mulVec w
          mul_smul := fun y₁ y₂ w => by change (ρ (y₁ * y₂).1).1.mulVec w = (ρ y₁.1).1.mulVec ((ρ y₂.1).1.mulVec w); rw [Subgroup.coe_mul, map_mul, Units.val_mul, Matrix.mulVec_mulVec] }
      have h0_fix : (0 : Fin d → ZMod r) ∈ MulAction.fixedPoints O (Fin d → ZMod r) := fun y => Matrix.mulVec_zero _
      have hr_dvd : r ∣ Nat.card (Fin d → ZMod r) := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]; exact dvd_pow_self r (by omega)
      obtain ⟨w, hw_fix, hw_ne⟩ := hO_p.exists_fixed_point_of_prime_dvd_card_of_fixed_point (Fin d → ZMod r) hr_dvd h0_fix
      intro hb; exact hw_ne.symm ((Submodule.mem_bot (ZMod r)).mp (hb ▸ (fun y => hw_fix y)))
    have hW_inv : ∀ h : H, ∀ w ∈ W, (ρ h).1.mulVec w ∈ W := fun h w hw y => by
      have hconj : h⁻¹ * y.1 * h ∈ O := by simpa [mul_assoc] using (corePSubgroup_normal H r).conj_mem' y.1 y.2 h
      have h1 := hw ⟨h⁻¹ * y.1 * h, hconj⟩
      rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
      have h2 := congr_arg ((ρ h).1.mulVec ·) h1
      rw [Matrix.mulVec_mulVec, show (ρ h).1 * ((ρ h)⁻¹).1 = 1 from congr_arg Units.val (mul_inv_cancel _), Matrix.one_mulVec] at h2
      exact h2
    have hW_top : W = ⊤ := (hρ_irred W hW_inv).resolve_left hW_ne
    have hρx1 : ρ x = 1 := Units.ext (by
      ext i j; have hmem : Pi.single j (1 : ZMod r) ∈ W := hW_top.symm ▸ trivial
      have h1 := congr_fun (hmem ⟨x, hx⟩) i
      simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply] using h1)
    exact Subgroup.mem_bot.mpr (hρ_inj (hρx1.trans (map_one ρ).symm))
  -- Step 3: Apply split_odd_single_jordan_and_trans to every Sylow r-subgroup Q of H!
  have hStep3 : ∀ Q : Sylow r H, d ≤ Nat.card Q ∧
      (∀ (q0 : Q), (∀ x : Q, x ∈ Subgroup.zpowers q0) →
        ∀ c : (ZMod r)ˣ, ∃ n : Subgroup.normalizer ((Q : Subgroup H) : Set H),
          ∃ m : ℕ, (m : ZMod r) = (c : ZMod r) ∧ n.1.1 * q0.1.1 * n.1.1⁻¹ = q0.1.1 ^ m) := fun Q => by
    have hQ_ne : (Q : Subgroup H) ≠ ⊥ := fun hb => by
      have h1 := Q.card_eq_multiplicity; rw [hb, Subgroup.card_bot] at h1
      have h2 : r ∣ pPart r (Nat.card H) := dvd_pow_self r (Nat.Prime.factorization_pos_of_dvd hr Nat.card_pos.ne' hrH).ne'
      unfold pPart at h2; rw [← h1] at h2; exact hr.not_dvd_one h2
    obtain ⟨hVQ_r, htrans⟩ := split_odd_single_jordan_and_trans hr hr2 hR V H hVmin.2.1 hVp hVab hVexp hdisj hsup Q (hQ_cyc_all Q) hQ_ne
    refine ⟨?_, htrans⟩
    -- Prove d ≤ |Q| from |V / [V, Q]| = r (so dim im(ρ q0 - 1) = d - 1, dim ker(ρ q0 - 1) = 1, and (ρ q0 - 1)^|Q| = 0)!
    obtain ⟨q0, hq0⟩ := (hQ_cyc_all Q).exists_generator
    let N_mat : Matrix (Fin d) (Fin d) (ZMod r) := (ρ q0.1).1 - 1
    -- Show im(N_mat) = eV([V, Q]), hence finrank(ker N_mat) = 1!
    let VQ_comm : Subgroup V := Subgroup.closure {w : V | ∃ (v : V) (q : Q), w.1 = v.1 * q.1.1 * v.1⁻¹ * q.1.1⁻¹}
    haveI : VQ_comm.Normal := Subgroup.normal_of_comm VQ_comm
    have hker_dim : Module.finrank (ZMod r) (LinearMap.ker (Matrix.mulVecLin N_mat)) = 1 := by
      have hrange_le : LinearMap.range (Matrix.mulVecLin N_mat) ≤
          Submodule.span (ZMod r) {w : Fin d → ZMod r | ∃ v : V, v ∈ VQ_comm ∧ w = eV (Additive.ofMul v)} := by
        rintro _ ⟨w, rfl⟩
        obtain ⟨v, rfl⟩ := eV.surjective w
        change ((ρ q0.1).1 - 1).mulVec (eV v) ∈ _
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hρ_mulVec]
        -- eV(hActV q0 v) - eV(v) = eV(q0 * v * q0⁻¹ * v⁻¹) = -eV(v * q0 * v⁻¹ * q0⁻¹) ∈ eV(VQ_comm)!
        let c_elt : V := ⟨(Additive.toMul v).1 * q0.1.1 * (Additive.toMul v).1⁻¹ * q0.1.1⁻¹, by
          have : (Additive.toMul v).1 * q0.1.1 * (Additive.toMul v).1⁻¹ * q0.1.1⁻¹ =
              (Additive.toMul v).1 * (q0.1.1 * (Additive.toMul v).1⁻¹ * q0.1.1⁻¹) := by group
          rw [this]; exact V.mul_mem (Additive.toMul v).2 (hVmin.1.conj_mem _ (V.inv_mem (Additive.toMul v).2) q0.1.1)⟩
        have hc_mem : c_elt ∈ VQ_comm := Subgroup.subset_closure ⟨Additive.toMul v, q0, rfl⟩
        have heq : eV (hActV q0.1 v) - eV v = -(eV (Additive.ofMul c_elt)) := by
          rw [← map_sub, ← map_neg]; congr 1
          change Additive.ofMul ⟨q0.1.1 * (Additive.toMul v).1 * q0.1.1⁻¹, _⟩ - v = -Additive.ofMul c_elt
          apply Additive.toMul.injective
          rw [toMul_sub, toMul_neg, toMul_ofMul, toMul_ofMul, div_eq_mul_inv]
          apply Subtype.ext
          change (q0.1.1 * (Additive.toMul v).1 * q0.1.1⁻¹) * (Additive.toMul v).1⁻¹ = c_elt.1⁻¹
          dsimp only [c_elt]; group
        rw [heq]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨c_elt, hc_mem, rfl⟩)
      have hspan_card : Nat.card (Submodule.span (ZMod r) {w : Fin d → ZMod r | ∃ v : V, v ∈ VQ_comm ∧ w = eV (Additive.ofMul v)}) ≤ Nat.card VQ_comm := by
        -- Notice {eV(v) | v ∈ VQ_comm} is ALREADY a submodule (since VQ_comm is a subgroup of V)!
        let Ssub : Submodule (ZMod r) (Fin d → ZMod r) :=
          { carrier := {w | ∃ v : V, v ∈ VQ_comm ∧ w = eV (Additive.ofMul v)}
            add_mem' := by rintro _ _ ⟨v₁, h₁, rfl⟩ ⟨v₂, h₂, rfl⟩; exact ⟨v₁ * v₂, VQ_comm.mul_mem h₁ h₂, by rw [← map_add]; rfl⟩
            zero_mem' := ⟨1, VQ_comm.one_mem, by change 0 = eV 0; rw [map_zero]⟩
            smul_mem' := by rintro c _ ⟨v, hv, rfl⟩; exact ⟨v ^ c.val, VQ_comm.pow_mem hv c.val, by rw [← map_smul]; rfl⟩ }
        have hsp_eq : Submodule.span (ZMod r) {w : Fin d → ZMod r | ∃ v : V, v ∈ VQ_comm ∧ w = eV (Additive.ofMul v)} = Ssub :=
          Submodule.span_eq Ssub
        rw [hsp_eq]
        let f : VQ_comm → Ssub := fun v => ⟨eV (Additive.ofMul v.1), ⟨v.1, v.2, rfl⟩⟩
        have hsurj : Function.Surjective f := by rintro ⟨_, v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
        exact Nat.card_le_card_of_surjective f hsurj
      have hVQ_c : Nat.card VQ_comm = r ^ (d - 1) := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup VQ_comm
        rw [hV_card, hVQ_r] at h1
        have h2 : r ^ d = r * r ^ (d - 1) := by rw [← pow_succ', show d - 1 + 1 = d by omega]
        rw [h2] at h1; exact Nat.eq_of_mul_eq_mul_left hr.pos h1.symm
      have hrg_le : Module.finrank (ZMod r) (LinearMap.range (Matrix.mulVecLin N_mat)) ≤ d - 1 := by
        have hcard1 : r ^ Module.finrank (ZMod r) (LinearMap.range (Matrix.mulVecLin N_mat)) ≤ r ^ (d - 1) := by
          let _ : Fintype (LinearMap.range (Matrix.mulVecLin N_mat)) := Fintype.ofFinite _
          have h1 := Module.card_eq_pow_finrank (K := ZMod r) (V := LinearMap.range (Matrix.mulVecLin N_mat))
          rw [← Nat.card_eq_fintype_card, ZMod.card] at h1; rw [← h1, ← hVQ_c]
          exact (Nat.card_le_card_of_injective (Submodule.inclusion hrange_le) (Submodule.inclusion_injective hrange_le)).trans hspan_card
        exact (Nat.pow_le_pow_iff_right hr.one_lt).mp hcard1
      have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin N_mat)
      rw [Module.finrank_fin_fun] at hrk
      -- Also show finrank (ker N_mat) ≤ 1: actually im(N_mat) = eV(VQ_comm) since q0 generates Q!
      have hge_im : ∀ v : V, v ∈ VQ_comm → eV (Additive.ofMul v) ∈ LinearMap.range (Matrix.mulVecLin N_mat) := fun v hv => by
        induction hv using Subgroup.closure_induction with
        | mem w hw =>
          rcases hw with ⟨u, q, hw⟩
          -- w = u * q * u⁻¹ * q⁻¹; since q = q0^k, eV(u * q * u⁻¹ * q⁻¹) = (1 - (ρ q0)^k) (eV u) ∈ range(N_mat)!
          rcases hq0 q with ⟨k, rfl⟩
          have hpos : ∃ n : ℕ, q0 ^ n = q0 ^ k := by
            refine ⟨(k % (Nat.card Q : ℤ)).toNat, ?_⟩
            have h1 : q0 ^ ((k % (Nat.card Q : ℤ)).toNat : ℤ) = q0 ^ k := by
              rw [Int.toNat_of_nonneg (Int.emod_nonneg k (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))]
              have hdiv := Int.emod_add_mul_ediv k (Nat.card Q : ℤ)
              have hqz : q0 ^ (Nat.card Q : ℤ) = 1 := by exact_mod_cast (by rw [← orderOf_eq_card_of_forall_mem_zpowers hq0]; exact pow_orderOf_eq_one q0)
              conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hqz, one_zpow, mul_one]
            rwa [zpow_natCast] at h1
          rcases hpos with ⟨n, hn⟩
          have hmem_n : ∀ m : ℕ, ((1 : Matrix (Fin d) (Fin d) (ZMod r)) - (ρ (q0.1 ^ m)).1).mulVec (eV (Additive.ofMul u)) ∈
              LinearMap.range (Matrix.mulVecLin N_mat) := fun m => by
            induction m with
            | zero => simp
            | succ m ih =>
              have h1 : (1 - (ρ (q0.1 ^ (m + 1))).1) = (1 - (ρ (q0.1 ^ m)).1) - N_mat * (ρ (q0.1 ^ m)).1 := by
                dsimp only [N_mat]; rw [pow_succ', map_mul, Units.val_mul, sub_mul, Matrix.one_mul]; abel
              rw [h1, Matrix.sub_mulVec]
              exact Submodule.sub_mem _ ih ⟨(ρ (q0.1 ^ m)).1.mulVec (eV (Additive.ofMul u)), by
                change N_mat.mulVec ((ρ (q0.1 ^ m)).1.mulVec (eV (Additive.ofMul u))) = (N_mat * (ρ (q0.1 ^ m)).1).mulVec (eV (Additive.ofMul u))
                exact Matrix.mulVec_mulVec _ _ _⟩
          have hw_eq : eV (Additive.ofMul w) = ((1 : Matrix (Fin d) (Fin d) (ZMod r)) - (ρ (q0.1 ^ n)).1).mulVec (eV (Additive.ofMul u)) := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, hρ_mulVec, ← map_sub]
            congr 1; apply Additive.toMul.injective
            rw [toMul_sub, toMul_ofMul, toMul_ofMul, div_eq_mul_inv]; apply Subtype.ext
            change w.1 = u.1 * ((q0.1 ^ n).1 * u.1 * (q0.1 ^ n).1⁻¹)⁻¹
            rw [hw]; change u.1 * (q0 ^ k).1.1 * u.1⁻¹ * (q0 ^ k).1.1⁻¹ = _
            rw [← hn]; change u.1 * (q0.1 ^ n).1 * u.1⁻¹ * (q0.1 ^ n).1⁻¹ = _; group
          rw [hw_eq]; exact hmem_n n
        | one => change eV 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
        | mul a b _ _ iha ihb =>
          have : Additive.ofMul (a * b) = Additive.ofMul a + Additive.ofMul b := rfl
          rw [this, map_add]; exact Submodule.add_mem _ iha ihb
        | inv a _ iha =>
          have : Additive.ofMul a⁻¹ = -Additive.ofMul a := rfl
          rw [this, map_neg]; exact Submodule.neg_mem _ iha
      have hcard_ge : Nat.card VQ_comm ≤ Nat.card (LinearMap.range (Matrix.mulVecLin N_mat)) :=
        Nat.card_le_card_of_injective (fun v : VQ_comm => (⟨eV (Additive.ofMul v.1), hge_im v.1 v.2⟩ : LinearMap.range (Matrix.mulVecLin N_mat)))
          (fun a b h => Subtype.ext (Additive.ofMul.injective (eV.injective (congr_arg Subtype.val h))))
      have hrg_ge : d - 1 ≤ Module.finrank (ZMod r) (LinearMap.range (Matrix.mulVecLin N_mat)) := by
        let _ : Fintype (LinearMap.range (Matrix.mulVecLin N_mat)) := Fintype.ofFinite _
        have h1 := Module.card_eq_pow_finrank (K := ZMod r) (V := LinearMap.range (Matrix.mulVecLin N_mat))
        rw [← Nat.card_eq_fintype_card, ZMod.card] at h1; rw [hVQ_c, h1] at hcard_ge
        exact (Nat.pow_le_pow_iff_right hr.one_lt).mp hcard_ge
      omega
    -- By induction on k, dim(ker(N_mat^k)) ≤ k * dim(ker N_mat) = k!
    have hker_pow_le : ∀ k : ℕ, Module.finrank (ZMod r) (LinearMap.ker (Matrix.mulVecLin (N_mat ^ k))) ≤ k := fun k => by
      induction k with
      | zero =>
        rw [pow_zero]; have hb : LinearMap.ker (Matrix.mulVecLin (1 : Matrix (Fin d) (Fin d) (ZMod r))) = ⊥ := by
          rw [eq_bot_iff]; intro v hv; change (1 : Matrix _ _ _).mulVec v = 0 at hv; simpa using hv
        rw [hb, finrank_bot]
      | succ k ih =>
        -- Restriction of N_mat to ker(N_mat^(k+1)) lands in ker(N_mat^k) with kernel ≤ ker(N_mat)!
        let f : LinearMap.ker (Matrix.mulVecLin (N_mat ^ (k + 1))) →ₗ[ZMod r] LinearMap.ker (Matrix.mulVecLin (N_mat ^ k)) :=
          { toFun := fun v => ⟨N_mat.mulVec v.1, by
              change (N_mat ^ k).mulVec (N_mat.mulVec v.1) = 0
              rw [Matrix.mulVec_mulVec, ← pow_succ]; exact v.2⟩
            map_add' := fun a b => Subtype.ext (by simpa using Matrix.mulVec_add N_mat a.1 b.1)
            map_smul' := fun c a => Subtype.ext (by simpa using Matrix.mulVec_smul N_mat c a.1) }
        have hrk := LinearMap.finrank_range_add_finrank_ker f
        have hrg_le : Module.finrank (ZMod r) (LinearMap.range f) ≤ k := (Submodule.finrank_le _).trans ih
        have hkf_le : Module.finrank (ZMod r) (LinearMap.ker f) ≤ 1 := by
          let emb : LinearMap.ker f →ₗ[ZMod r] LinearMap.ker (Matrix.mulVecLin N_mat) :=
            { toFun := fun v => ⟨v.1.1, congr_arg Subtype.val v.2⟩
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          have hinj : Function.Injective emb := fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : LinearMap.ker (Matrix.mulVecLin N_mat) => z.1) h))
          exact (LinearMap.finrank_le_finrank_of_injective hinj).trans hker_dim.le
        omega
    -- Finally, N_mat ^ |Q| = ((ρ q0) - 1) ^ (r^kQ) = (ρ q0)^(r^kQ) - 1 = 0!
    obtain ⟨kQ, hkQ⟩ := Q.isPGroup'.exists_card_eq
    have hN_pow0 : N_mat ^ (Nat.card Q) = 0 := by
      have hpow_add : ∀ t : ℕ, ∀ A : Matrix (Fin d) (Fin d) (ZMod r), (A - 1) ^ (r ^ t) = A ^ (r ^ t) - 1 := fun t => by
        induction t with
        | zero => intro A; simp
        | succ t ih =>
          intro A; rw [pow_succ, pow_mul, ih A]
          -- (B - 1)^r = B^r - 1 in char r!
          have h1 : ∀ B : Matrix (Fin d) (Fin d) (ZMod r), (B - 1) ^ r = B ^ r - 1 := fun B => by
            have hcomm : Commute B (-1 : Matrix (Fin d) (Fin d) (ZMod r)) := Commute.neg_right (Commute.one_right _)
            rw [sub_eq_add_neg, hcomm.add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Matrix.mul_one,
              Nat.sub_self, pow_zero, Matrix.mul_one]
            have hrg : Finset.range r = Finset.range ((r - 1) + 1) := congr_arg Finset.range (Nat.sub_add_cancel hr.one_le).symm
            rw [hrg, Finset.sum_range_succ']
            simp only [pow_zero, Matrix.one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Matrix.mul_one]
            have hmid : ∑ j ∈ Finset.range (r - 1),
                B ^ (j + 1) * (-1 : Matrix (Fin d) (Fin d) (ZMod r)) ^ (r - (j + 1)) *
                  ((r.choose (j + 1) : ℕ) : Matrix (Fin d) (Fin d) (ZMod r)) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hdvd : r ∣ r.choose (j + 1) := prime_dvd_choose_split hr (Nat.succ_ne_zero j) (by have := Finset.mem_range.mp hj; omega)
              have hcast : ((r.choose (j + 1) : ℕ) : Matrix (Fin d) (Fin d) (ZMod r)) = 0 := by
                rcases hdvd with ⟨s, hs⟩; ext i₁ j₁; simp only [Matrix.natCast_apply, Matrix.zero_apply, Matrix.diagonal_apply]
                split_ifs
                · rw [hs, Nat.cast_mul, ZMod.natCast_self, zero_mul]
                · simp
              rw [hcast, mul_zero]
            rw [hmid, zero_add, Odd.neg_one_pow (hr.odd_of_ne_two hr2), add_comm, sub_eq_add_neg]
          rw [h1, ← pow_mul]
      rw [hkQ, hpow_add kQ (ρ q0.1).1]
      have hM_pow : (ρ q0.1).1 ^ (r ^ kQ) = 1 := by
        let _ : Fintype Q := Fintype.ofFinite Q
        have hcoe : ∀ k : ℕ, ((ρ q0.1) ^ k).1 = (ρ q0.1).1 ^ k := fun k => by
          induction k with | zero => rfl | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, ih]
        rw [← hcoe (r ^ kQ), ← map_pow, ← hkQ, show q0.1 ^ Nat.card Q = 1 from by
          have := pow_card_eq_one (x := q0); rw [← Nat.card_eq_fintype_card] at this; exact congr_arg Subtype.val this, map_one]; rfl
      rw [hM_pow, sub_self]
    have hker_top : LinearMap.ker (Matrix.mulVecLin (N_mat ^ Nat.card Q)) = ⊤ := by rw [hN_pow0]; ext v; simp
    have hle := hker_pow_le (Nat.card Q)
    rw [hker_top, finrank_top, Module.finrank_fin_fun] at hle; exact hle
  -- Step 4: d ≥ 3 (if d = 2, split_odd_dim2_false gives immediate contradiction)!
  have hd_ge3 : 3 ≤ d := by
    by_contra hlt; have hd2 : d = 2 := by omega
    subst hd2
    let eHρ : H ≃* ρ.range := MulEquiv.ofBijective ρ.rangeRestrict
      ⟨fun a b h => hρ_inj (congr_arg Subtype.val h), ρ.rangeRestrict_surjective⟩
    have hOr_ρ : corePSubgroup ρ.range r = ⊥ := by
      rw [eq_bot_iff]; intro y hy
      obtain ⟨h, rfl⟩ := eHρ.surjective y
      have hle : (corePSubgroup ρ.range r).comap eHρ.toMonoidHom ≤ corePSubgroup H r := by
        refine le_sSup ⟨Subgroup.Normal.comap inferInstance eHρ.toMonoidHom, ?_⟩
        obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow r ρ.range))
        have hQp : IsPGroup r (corePSubgroup ρ.range r) := by
          have h1 : corePSubgroup ρ.range r ≤ (Q : Subgroup ρ.range) := sSup_le fun N hN => by haveI : N.Normal := hN.1; exact hN.2.le_sylow_of_normal Q
          exact Q.isPGroup'.of_injective ⟨⟨fun z => ⟨z.1, h1 z.2⟩, rfl⟩, fun _ _ => rfl⟩ (fun a b h => Subtype.ext (congr_arg (fun z : Q => z.1) h))
        exact hQp.of_injective ⟨⟨fun z => ⟨eHρ z.1, z.2⟩, Subtype.ext (map_one eHρ)⟩, fun _ _ => Subtype.ext (map_mul eHρ _ _)⟩
          (fun a b h => Subtype.ext (eHρ.injective (congr_arg (fun z : corePSubgroup ρ.range r => z.1) h)))
      have hh1 : h = 1 := Subgroup.mem_bot.mp (hOr_H ▸ hle hy)
      rw [hh1, map_one]; exact Subgroup.mem_bot.mpr rfl
    exact split_odd_dim2_false hr2 ρ.range (fun hs => hH_ns (solvable_of_surjective eHρ.symm.surjective))
      (hasPropertyR_of_mulEquiv eHρ.symm hH_R) (by rwa [← Nat.card_congr eHρ.toEquiv]) hOr_ρ (fun Q q0 hq0 c => by
        obtain ⟨Q_H, hQH_le⟩ := (Q.isPGroup'.map eHρ.symm.toMonoidHom).exists_le_sylow
        have hQH_eq : (Q_H : Subgroup H) = (Q : Subgroup ρ.range).map eHρ.symm.toMonoidHom :=
          (Subgroup.eq_of_le_of_card_ge hQH_le (by
            rw [Nat.card_congr ((Q : Subgroup ρ.range).equivMapOfInjective eHρ.symm.toMonoidHom eHρ.symm.injective).toEquiv.symm,
              Q_H.card_eq_multiplicity, Q.card_eq_multiplicity, Nat.card_congr eHρ.toEquiv])).symm
        let q0_H : Q_H := ⟨eHρ.symm q0.1, by change eHρ.symm q0.1 ∈ (Q_H : Subgroup H); rw [hQH_eq]; exact ⟨q0.1, q0.2, rfl⟩⟩
        have hgen : ∀ x : Q_H, x ∈ Subgroup.zpowers q0_H := fun x => by
          have hx_map : x.1 ∈ (Q : Subgroup ρ.range).map eHρ.symm.toMonoidHom := hQH_eq ▸ x.2
          rcases hx_map with ⟨y, hy, hyx⟩; rcases hq0 ⟨y, hy⟩ with ⟨t, ht⟩
          change eHρ.symm y = x.1 at hyx
          refine ⟨t, Subtype.ext ?_⟩; change (eHρ.symm q0.1) ^ t = x.1
          rw [← map_zpow, show q0.1 ^ t = y from congr_arg Subtype.val ht, hyx]
        obtain ⟨n_H, m, hm_mod, hn_conj⟩ := (hStep3 Q_H).2 q0_H hgen c
        have hn_norm : eHρ n_H.1 ∈ Subgroup.normalizer ((Q : Subgroup ρ.range) : Set ρ.range) := by
          rw [Subgroup.mem_normalizer_iff]; intro y
          have h1 := Subgroup.mem_normalizer_iff.mp n_H.2 (eHρ.symm y)
          constructor
          · intro hy
            have h2 : n_H.1 * eHρ.symm y * n_H.1⁻¹ ∈ (Q_H : Subgroup H) := h1.mp (by rw [hQH_eq]; exact ⟨y, hy, rfl⟩)
            rcases (hQH_eq ▸ h2 : n_H.1 * eHρ.symm y * n_H.1⁻¹ ∈ (Q : Subgroup ρ.range).map eHρ.symm.toMonoidHom) with ⟨z, hz, hz_eq⟩
            have : eHρ n_H.1 * y * (eHρ n_H.1)⁻¹ = z := by
              have := congr_arg eHρ hz_eq; simpa [map_mul, map_inv] using this.symm
            rwa [this]
          · intro hy
            have h2 : n_H.1 * eHρ.symm y * n_H.1⁻¹ ∈ (Q_H : Subgroup H) :=
              hQH_eq.ge ⟨eHρ n_H.1 * y * (eHρ n_H.1)⁻¹, hy, by simp [map_mul, map_inv]⟩
            rcases hQH_eq.le (h1.mpr h2) with ⟨z, hz, hz_eq⟩
            have : y = z := eHρ.symm.injective hz_eq.symm
            rwa [this]
        refine ⟨⟨eHρ n_H.1, hn_norm⟩, m, hm_mod, ?_⟩
        have h1 : eHρ (n_H.1 * q0_H.1 * n_H.1⁻¹) = eHρ (q0_H.1 ^ m) := by congr 1; exact Subtype.ext hn_conj
        have h2 := congr_arg Subtype.val h1
        simpa [q0_H, map_mul, map_inv, map_pow] using h2)
  -- Step 5: Split on Sol(H)!
  by_cases hSolH : solvableRadical H = ⊥
  · -- H is almost simple (lem_4_1_thin_part1_proved), so lem_5_5_odd_as_module_proved gives immediate False!
    have hH_nt : Nontrivial H := by by_contra h; rw [not_nontrivial_iff_subsingleton] at h; exact hH_ns isSolvable_of_comm_sp
    have hAS_H : IsAlmostSimple H := lem_4_1_thin_part1_proved hFT H hH_F hSolH
    have hAS_GV : IsAlmostSimple (G ⧸ V) := by
      rcases hAS_H with ⟨S, hS⟩
      refine ⟨S.map eHV.toMonoidHom, ?_, ?_, ?_, ?_⟩
      · constructor; rintro _ ⟨s, hs, rfl⟩ y; obtain ⟨h, rfl⟩ := eHV.surjective y
        exact ⟨h * s * h⁻¹, hS.1.conj_mem s hs h, by simp [map_mul, map_inv]⟩
      · exact (S.equivMapOfInjective eHV.toMonoidHom eHV.injective).symm.isSimpleGroup_iff.mpr hS.2.1
      · exact fun hs => hS.2.2.1 (solvable_of_surjective (S.equivMapOfInjective eHV.toMonoidHom eHV.injective).symm.surjective)
      · rw [eq_bot_iff]; intro y hy; obtain ⟨h, rfl⟩ := eHV.surjective y
        have hhC : h ∈ Subgroup.centralizer (S : Set H) := Subgroup.mem_centralizer_iff.mpr fun s hs =>
          eHV.injective (by rw [map_mul, map_mul]; exact Subgroup.mem_centralizer_iff.mp hy (eHV s) ⟨s, hs, rfl⟩)
        rw [hS.2.2.2, Subgroup.mem_bot] at hhC; rw [hhC, map_one]; exact Subgroup.mem_bot.mpr rfl
    exact lem_5_5_odd_as_module_proved hFT hAsch hBloom hATLAS G hR r hr hr2 V hVmin hVp hVab hVexp hVnc
      hAS_GV (by rwa [← Nat.card_congr eHV.toEquiv]) hFaith
  · -- Sol(H) ≠ ⊥: pick minimal normal B ≤ Sol(H) (elementary abelian t-group with t ≠ r)!
    have hSol_nt : Nontrivial (solvableRadical H) := (solvableRadical H).nontrivial_iff_ne_bot.mpr hSolH
    -- Pick minimal normal subgroup B of H contained in Sol(H)!
    have hex_B : ∃ (B : Subgroup H) (t : ℕ), t.Prime ∧ t ≠ r ∧ B ≤ solvableRadical H ∧
        IsMinimalNormal B ∧ IsPGroup t B ∧ IsMulCommutative B ∧ (∀ b : B, b ^ t = 1) := by
      let _ : Fintype (Subgroup H) := Fintype.ofFinite _
      let S_norm : Finset (Subgroup H) := Finset.univ.filter (fun K : Subgroup H => K.Normal ∧ K ≠ ⊥ ∧ K ≤ solvableRadical H)
      have hSne : S_norm.Nonempty := ⟨solvableRadical H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, solvableRadical_normal H, hSolH, le_rfl⟩⟩
      obtain ⟨B, hB_in, hB_min⟩ := S_norm.exists_minimal hSne
      rcases Finset.mem_filter.mp hB_in with ⟨_, hB_norm, hB_ne, hB_le⟩
      have hB_min' : IsMinimalNormal B := ⟨hB_norm, hB_ne, fun K hKn hKle => by
        by_cases hKb : K = ⊥; · exact Or.inl hKb
        · right; exact le_antisymm hKle (hB_min (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKn, hKb, hKle.trans hB_le⟩) hKle)⟩
      -- Since B ≤ Sol(H) is solvable and minimal normal, B is abelian (B' < B is normal in H ⇒ B' = ⊥)!
      have hB_solv : Group.IsSolvable B := by
        have hS_solv : Group.IsSolvable (solvableRadical H) := isSolvable_solvableRadical
        let emb : B →* solvableRadical H := { toFun := fun b => ⟨b.1, hB_le b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
        let e : B ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict ⟨fun a b h => Subtype.ext (congr_arg (fun z : emb.range => z.1.1) h), emb.rangeRestrict_surjective⟩
        exact solvable_of_surjective e.symm.surjective
      have hB_ab : IsMulCommutative B := by
        haveI : B.Normal := hB_norm
        have hcomm_lt : ⁅B, B⁆ < B := lt_of_le_of_ne (Subgroup.commutator_le.mpr fun a ha b hb =>
            B.mul_mem (B.mul_mem (B.mul_mem ha hb) (B.inv_mem ha)) (B.inv_mem hb))
          (fun heq => by
            have hnt : Nontrivial B := B.nontrivial_iff_ne_bot.mpr hB_ne
            have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial B
            apply hlt.ne; rw [eq_top_iff]; rintro ⟨b, hb⟩ _
            have hb' : b ∈ ⁅B, B⁆ := heq.symm ▸ hb
            have hmap : ⁅B, B⁆ ≤ (commutator B).map B.subtype := by
              rw [Subgroup.commutator_le]; intro a ha b' hb'
              exact ⟨⁅⟨a, ha⟩, ⟨b', hb'⟩⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
            rcases hmap hb' with ⟨x, hx, hxb⟩; exact (Subtype.ext hxb : x = ⟨b, hb⟩) ▸ hx)
        have hcomm_bot : ⁅B, B⁆ = ⊥ := (hB_min'.2.2 ⁅B, B⁆ inferInstance hcomm_lt.le).resolve_right hcomm_lt.ne
        refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
        have h1 : a.1 * b.1 * a.1⁻¹ * b.1⁻¹ = 1 := Subgroup.mem_bot.mp (hcomm_bot ▸ Subgroup.commutator_mem_commutator a.2 b.2)
        calc a.1 * b.1 = (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) * (b.1 * a.1) := by group
          _ = b.1 * a.1 := by rw [h1, one_mul]
      -- Pick a prime t ∣ |B|; the t-torsion subgroup B[t] is characteristic in B ◁ H, hence = B!
      have hB_ne1 : Nat.card B ≠ 1 := fun h1 => hB_ne (Subgroup.card_eq_one.mp h1)
      obtain ⟨t, ht, ht_dvd⟩ := Nat.exists_prime_and_dvd hB_ne1
      haveI : Fact t.Prime := ⟨ht⟩
      let Bt : Subgroup H :=
        { carrier := {x | x ∈ B ∧ x ^ t = 1}
          one_mem' := ⟨B.one_mem, one_pow t⟩
          mul_mem' := fun {a b} ⟨ha, hat⟩ ⟨hb, hbt⟩ => ⟨B.mul_mem ha hb, by
            have hc : Commute a b := congr_arg Subtype.val (hB_ab.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
            rw [hc.mul_pow, hat, hbt, mul_one]⟩
          inv_mem' := fun {a} ⟨ha, hat⟩ => ⟨B.inv_mem ha, by rw [inv_pow, hat, inv_one]⟩ }
      have hBt_norm : Bt.Normal := ⟨fun x ⟨hxB, hxt⟩ h => ⟨hB_norm.conj_mem x hxB h, by
        have hcp := map_pow (MulAut.conj h) x t; change h * x ^ t * h⁻¹ = (h * x * h⁻¹) ^ t at hcp
        rw [← hcp, hxt]; group⟩⟩
      have hBt_ne : Bt ≠ ⊥ := by
        obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_natCard t ht_dvd
        intro hbot
        have hbt : b.1 ^ t = 1 := congr_arg Subtype.val ((congr_arg (b ^ ·) hb).symm.trans (pow_orderOf_eq_one b))
        have hb_mem : b.1 ∈ Bt := ⟨b.2, hbt⟩
        have hb1 : b.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ hb_mem)
        have hb_eq1 : b = 1 := Subtype.ext hb1
        rw [hb_eq1, orderOf_one] at hb; exact ht.ne_one hb.symm
      have hBt_eq : Bt = B := (hB_min'.2.2 Bt hBt_norm (fun _ h => h.1)).resolve_left hBt_ne
      have hB_exp : ∀ b : B, b ^ t = 1 := fun b => Subtype.ext (by
        have hb : b.1 ∈ Bt := by rw [hBt_eq]; exact b.2
        exact hb.2)
      have hB_tp : IsPGroup t B := fun b => ⟨1, by rw [pow_one]; exact hB_exp b⟩
      have ht_ne_r : t ≠ r := fun htr => by
        subst htr; have hle : B ≤ corePSubgroup H t := le_sSup ⟨hB_norm, hB_tp⟩
        rw [hOr_H] at hle; exact hB_ne (le_bot_iff.mp hle)
      exact ⟨B, t, ht, ht_ne_r, hB_le, hB_min', hB_tp, hB_ab, hB_exp⟩
    obtain ⟨B, t, ht, ht_ne_r, hB_le_Sol, hB_min, hB_tp, hB_ab, hB_exp⟩ := hex_B
    haveI : Fact t.Prime := ⟨ht⟩
    -- Show |B| = 2 (B = ⟨z⟩ ≅ C_2 ≤ Z(H)): rule out |B| ≥ t^3, |B| = t^2, and |B| = t (odd)!
    -- First, Condition (F) in G = V ⋊ H says: any 1 ≠ b ∈ B has dim C_V(b) ≤ 1, and NO noncyclic B' ≤ B fixes a nonzero vector in V!
    have hb_fix_le1 : ∀ b : B, b ≠ 1 → Module.finrank (ZMod r) (LinearMap.ker (Matrix.mulVecLin ((ρ b.1).1 - 1))) ≤ 1 := fun b hb1 => by
      by_contra hgt; have hge2 : 2 ≤ Module.finrank (ZMod r) (LinearMap.ker (Matrix.mulVecLin ((ρ b.1).1 - 1))) := by omega
      have hb_ord : orderOf b.1.1 = t := by
        rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]; exact orderOf_eq_prime (hB_exp b) hb1
      let CV : Subgroup G :=
        { carrier := {v | ∃ hv : v ∈ V, eV (Additive.ofMul ⟨v, hv⟩) ∈ LinearMap.ker (Matrix.mulVecLin ((ρ b.1).1 - 1))}
          one_mem' := ⟨V.one_mem, by change eV 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _⟩
          mul_mem' := by rintro x y ⟨hx, h1⟩ ⟨hy, h2⟩; exact ⟨V.mul_mem hx hy, by
            have : Additive.ofMul (⟨x * y, V.mul_mem hx hy⟩ : V) = Additive.ofMul ⟨x, hx⟩ + Additive.ofMul ⟨y, hy⟩ := rfl
            rw [this, map_add]; exact Submodule.add_mem _ h1 h2⟩
          inv_mem' := by rintro x ⟨hx, h1⟩; exact ⟨V.inv_mem hx, by
            have : Additive.ofMul (⟨x⁻¹, V.inv_mem hx⟩ : V) = -Additive.ofMul ⟨x, hx⟩ := rfl
            rw [this, map_neg]; exact Submodule.neg_mem _ h1⟩ }
      have hCV_le : CV ≤ Subgroup.centralizer ({b.1.1} : Set G) := by
        rintro v ⟨hv, hker⟩; rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
        change ((ρ b.1).1 - 1).mulVec (eV (Additive.ofMul ⟨v, hv⟩)) = 0 at hker
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, hρ_mulVec] at hker
        have h1 : b.1.1 * v * b.1.1⁻¹ = v := congr_arg Subtype.val (Additive.ofMul.injective (eV.injective hker))
        calc b.1.1 * v = (b.1.1 * v * b.1.1⁻¹) * b.1.1 := by group
          _ = v * b.1.1 := by rw [h1]
      have hCV_p : IsPGroup r CV := hVp.of_injective ⟨⟨fun x => ⟨x.1, x.2.1⟩, rfl⟩, fun _ _ => rfl⟩ (fun a b h => Subtype.ext (congr_arg (fun z : V => z.1) h))
      have hCV_nc : ¬ IsCyclic CV := fun hc => by
        obtain ⟨g, hg⟩ := hc.exists_generator
        have hgr : g ^ r = 1 := Subtype.ext (by change g.1 ^ r = 1; exact congr_arg Subtype.val (hVexp ⟨g.1, g.2.1⟩))
        have hd := orderOf_dvd_of_pow_eq_one hgr; rw [orderOf_eq_card_of_forall_mem_zpowers hg] at hd
        have hCV_c : r ^ 2 ≤ Nat.card CV := by
          let W := LinearMap.ker (Matrix.mulVecLin ((ρ b.1).1 - 1))
          let eCW : CV ≃ W :=
            { toFun := fun x => ⟨eV (Additive.ofMul ⟨x.1, x.2.1⟩), x.2.2⟩
              invFun := fun w => ⟨(Additive.toMul (eV.symm w.1)).1, (Additive.toMul (eV.symm w.1)).2, by
                change ((ρ b.1).1 - 1).mulVec (eV (Additive.ofMul ⟨(Additive.toMul (eV.symm w.1)).1, (Additive.toMul (eV.symm w.1)).2⟩)) = 0
                simp only [Subtype.coe_eta, ofMul_toMul, LinearEquiv.apply_symm_apply]; exact w.2⟩
              left_inv := fun _ => Subtype.ext (by simp)
              right_inv := fun _ => Subtype.ext (by simp) }
          let _ : Fintype W := Fintype.ofFinite W
          rw [Nat.card_congr eCW, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod r) (V := W), ZMod.card]
          exact Nat.pow_le_pow_right hr.pos hge2
        have hle := Nat.le_of_dvd hr.pos hd; have : r < r ^ 2 := by have := hr.two_le; nlinarith
        omega
      have hr_dvd_G : r ∣ Nat.card G := dvd_trans (by rw [hV_card]; exact dvd_pow_self r (by omega)) (Subgroup.card_subgroup_dvd_card V)
      obtain ⟨Sy, hSy⟩ := (hCV_p.of_injective ⟨⟨fun x => ⟨x.1.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩
        (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : CV => z.1) h))) :
        IsPGroup r (CV.subgroupOf (Subgroup.centralizer ({b.1.1} : Set G)))).exists_le_sylow
      have hSy_cyc : IsCyclic Sy := (hasConditionF_tfae_proved.1.mp hF r hr hr_dvd_G) b.1.1
        (fun h => hb1 (Subtype.ext (Subtype.ext h)))
        (by rw [hb_ord]; exact ht.coprime_iff_not_dvd.mpr fun hd => ht_ne_r ((Nat.prime_dvd_prime_iff_eq ht hr).mp hd)) Sy
      exact hCV_nc (isCyclic_of_injective_hom_sp hSy_cyc ⟨⟨fun x => ⟨⟨x.1, hCV_le x.2⟩, hSy x.2⟩, rfl⟩, fun _ _ => rfl⟩
        (fun a b h => Subtype.ext (congr_arg (fun z : Sy => z.1.1) h)))
    have hB_sub_no_fix : ∀ (B' : Subgroup B), ¬ IsCyclic B' → ∀ w : Fin d → ZMod r, w ≠ 0 →
        (∀ b : B', (ρ b.1.1).1.mulVec w = w) → False := fun B' hB'nc w hw_ne hfix => by
      let vV : V := Additive.toMul (eV.symm w)
      have hv_ne : vV ≠ 1 := fun h1 => hw_ne (eV.symm.injective ((Additive.toMul.injective h1).trans (map_zero _).symm))
      have hv_ord : orderOf vV.1 = r := by rw [Subgroup.orderOf_coe]; exact orderOf_eq_prime (hVexp vV) hv_ne
      let embB' : B' →* Subgroup.centralizer ({vV.1} : Set G) :=
        { toFun := fun b => ⟨b.1.1.1, Subgroup.mem_centralizer_iff.mpr fun _ h1 => h1 ▸ (by
            have hf := hfix b
            rw [show w = eV (Additive.ofMul vV) by simp [vV], hρ_mulVec] at hf
            have hc : b.1.1.1 * vV.1 * b.1.1.1⁻¹ = vV.1 := congr_arg Subtype.val (Additive.ofMul.injective (eV.injective hf))
            calc vV.1 * b.1.1.1 = (b.1.1.1 * vV.1 * b.1.1.1⁻¹) * b.1.1.1 := by rw [hc]
              _ = b.1.1.1 * vV.1 := by group)⟩
          map_one' := rfl, map_mul' := fun _ _ => rfl }
      have hemb_inj : Function.Injective embB' := fun a b h => Subtype.ext (Subtype.ext (Subtype.ext (congr_arg (fun z : Subgroup.centralizer ({vV.1} : Set G) => z.1) h)))
      have hB'_tp : IsPGroup t B' := hB_tp.of_injective B'.subtype Subtype.val_injective
      obtain ⟨Sy, hSy⟩ := (hB'_tp.of_surjective _ embB'.rangeRestrict_surjective).exists_le_sylow
      have ht_dvd_G : t ∣ Nat.card G := by
        obtain ⟨k, hk⟩ := hB_tp.exists_card_eq
        have hk1 : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, pow_zero] at hk; exact hB_min.2.1 (Subgroup.card_eq_one.mp hk)
        have h1 : t ∣ Nat.card B := by rw [hk]; exact dvd_pow_self t (by omega)
        exact dvd_trans (dvd_trans h1 (Subgroup.card_subgroup_dvd_card B)) (Subgroup.card_subgroup_dvd_card H)
      have hSy_cyc : IsCyclic Sy := (hasConditionF_tfae_proved.1.mp hF t ht ht_dvd_G) vV.1
        (fun h => hv_ne (Subtype.ext h))
        (by rw [hv_ord]; exact hr.coprime_iff_not_dvd.mpr fun hd => ht_ne_r.symm ((Nat.prime_dvd_prime_iff_eq hr ht).mp hd)) Sy
      exact hB'nc (isCyclic_of_injective_hom_sp hSy_cyc ⟨⟨fun b => ⟨embB' b, hSy ⟨b, rfl⟩⟩, rfl⟩, fun _ _ => rfl⟩
        (fun a b h => hemb_inj (congr_arg Subtype.val h)))
    -- Pick a minimal nonzero B-invariant subspace W ≤ Fin d → ZMod r!
    have hB_card_eq2 : Nat.card B = 2 := by
      let _ : Fintype (Submodule (ZMod r) (Fin d → ZMod r)) := Fintype.ofFinite _
      let Inv : Finset (Submodule (ZMod r) (Fin d → ZMod r)) :=
        Finset.univ.filter (fun W => W ≠ ⊥ ∧ ∀ b : B, ∀ w ∈ W, (ρ b.1).1.mulVec w ∈ W)
      have htop_ne : (⊤ : Submodule (ZMod r) (Fin d → ZMod r)) ≠ ⊥ := fun h => by
        let i0 : Fin d := ⟨0, by omega⟩
        have hmem : (Pi.single i0 (1 : ZMod r) : Fin d → ZMod r) ∈ (⊥ : Submodule (ZMod r) (Fin d → ZMod r)) := by
          rw [← h]; exact Submodule.mem_top
        rw [Submodule.mem_bot] at hmem
        have h1 : (1 : ZMod r) = 0 := by simpa [Pi.single_eq_same] using congr_fun hmem i0
        exact one_ne_zero h1
      have hInv_ne : Inv.Nonempty := ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop_ne, fun _ _ _ => trivial⟩⟩
      obtain ⟨W, hW_in, hW_min⟩ := Inv.exists_minimal hInv_ne
      rcases Finset.mem_filter.mp hW_in with ⟨_, hW_ne, hW_inv⟩
      -- Look at kernel K_B := {b : B | ∀ w ∈ W, (ρ b).1 *ᵥ w = w} of B acting on irreducible W!
      let KB : Subgroup B :=
        { carrier := {b | ∀ w ∈ W, (ρ b.1).1.mulVec w = w}
          one_mem' := fun w _ => by rw [show (1 : B).1 = 1 from rfl, map_one]; exact Matrix.one_mulVec w
          mul_mem' := fun ha hb w hw => by
            rw [show (_ * _ : B).1 = _ * _ from rfl, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hb w hw, ha w hw]
          inv_mem' := fun {a} ha w hw => by
            have h1 := congr_arg ((ρ a⁻¹.1).1.mulVec ·) (ha w hw)
            rw [Matrix.mulVec_mulVec, show (ρ a⁻¹.1).1 * (ρ a.1).1 = 1 from by rw [← Units.val_mul, ← map_mul ρ, show a⁻¹.1 * a.1 = 1 from inv_mul_cancel a.1, map_one, Units.val_one],
              Matrix.one_mulVec] at h1; exact h1.symm }
      -- B / KB acts faithfully and irreducibly on W and is abelian ⇒ B / KB embeds in (End_B(W))ˣ (a finite field!), hence B / KB is CYCLIC!
      have hB_quot_cyc : IsCyclic (B ⧸ KB) := by
        let actW (b : B) : W →ₗ[ZMod r] W :=
          { toFun := fun w => ⟨(ρ b.1).1.mulVec w.1, hW_inv b w.1 w.2⟩
            map_add' := fun u v => Subtype.ext (by simpa using Matrix.mulVec_add _ u.1 v.1)
            map_smul' := fun c v => Subtype.ext (by simpa using Matrix.mulVec_smul _ c v.1) }
        have hactW_comm : ∀ b₁ b₂ : B, actW b₁ * actW b₂ = actW b₂ * actW b₁ := fun b₁ b₂ => by
          apply LinearMap.ext; intro w; apply Subtype.ext
          change (ρ b₁.1).1.mulVec ((ρ b₂.1).1.mulVec w.1) = (ρ b₂.1).1.mulVec ((ρ b₁.1).1.mulVec w.1)
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
          congr 3; exact congr_arg Subtype.val (hB_ab.is_comm.comm b₁ b₂)
        letI : Ring (Module.End (ZMod r) W) :=
          { (inferInstance : Semiring (Module.End (ZMod r) W)),
            (inferInstance : AddCommGroup (Module.End (ZMod r) W)) with
            intCast := Int.castDef
            intCast_ofNat := fun _ => rfl
            intCast_negSucc := fun _ => rfl }
        let S_alg : Subalgebra (ZMod r) (Module.End (ZMod r) W) := Algebra.adjoin (ZMod r) (Set.range actW)
        have hS_comm : ∀ x ∈ S_alg, ∀ y ∈ S_alg, x * y = y * x := by
          have h1 : ∀ y ∈ S_alg, ∀ b : B, y * actW b = actW b * y := fun y hy b => by
            induction hy using Algebra.adjoin_induction with
            | mem z hz => rcases hz with ⟨b', rfl⟩; exact hactW_comm b' b
            | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
            | add u v _ _ ihu ihv => rw [add_mul, mul_add, ihu, ihv]
            | mul u v _ _ ihu ihv => rw [mul_assoc, ihv, ← mul_assoc, ihu, mul_assoc]
          intro x hx; induction hx using Algebra.adjoin_induction with
          | mem z hz => rcases hz with ⟨b, rfl⟩; intro y hy; exact (h1 y hy b).symm
          | algebraMap c => intro y _; simp [Algebra.algebraMap_eq_smul_one]
          | add u v _ _ ihu ihv => intro y hy; rw [add_mul, mul_add, ihu y hy, ihv y hy]
          | mul u v _ _ ihu ihv => intro y hy; rw [mul_assoc, ihv y hy, ← mul_assoc, ihu y hy, mul_assoc]
        letI : CommRing S_alg := { S_alg.toRing with mul_comm := fun a b => Subtype.ext (hS_comm a.1 a.2 b.1 b.2) }
        have hW_nt : Nontrivial W := by
          by_contra h; rw [not_nontrivial_iff_subsingleton] at h
          exact hW_ne (eq_bot_iff.mpr fun w hw => congr_arg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : W) 0))
        haveI : Nontrivial S_alg := ⟨⟨1, 0, fun h => by
          obtain ⟨w, hw⟩ := exists_ne (0 : W)
          have := LinearMap.congr_fun (congr_arg Subtype.val h) w; exact hw this⟩⟩
        have hdom : ∀ a b : S_alg, a * b = 0 → a = 0 ∨ b = 0 := fun a b hab => by
          by_cases ha : a = 0; · exact Or.inl ha
          · right
            -- ker(a) is a proper B-invariant submodule of minimal W ⇒ ker(a) = ⊥!
            let K_a : Submodule (ZMod r) (Fin d → ZMod r) := (LinearMap.ker a.1).map W.subtype
            have hKa_inv : ∀ c : B, ∀ w ∈ K_a, (ρ c.1).1.mulVec w ∈ K_a := by
              rintro c _ ⟨u, hu, rfl⟩
              refine ⟨actW c u, ?_, rfl⟩
              change a.1 (actW c u) = 0
              have hc := hS_comm a.1 a.2 (actW c) (Algebra.subset_adjoin ⟨c, rfl⟩)
              have h1 := LinearMap.congr_fun hc u
              change a.1 (actW c u) = actW c (a.1 u) at h1
              rw [h1, hu, map_zero]
            have hKa_ne_W : K_a ≠ W := fun hEq => ha (Subtype.ext (LinearMap.ext fun u => by
              have hu : u.1 ∈ K_a := hEq.symm ▸ u.2
              rcases hu with ⟨v, hv, hvu⟩
              have : u = v := Subtype.ext hvu.symm; rw [this]; exact hv))
            have hKa_bot : K_a = ⊥ := by
              by_contra hne
              have hle : K_a ≤ W := fun _ ⟨u, _, hu⟩ => hu ▸ u.2
              exact hKa_ne_W (le_antisymm hle (hW_min (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hKa_inv⟩) hle))
            apply Subtype.ext; apply LinearMap.ext; intro u
            have hbu : b.1 u ∈ LinearMap.ker a.1 := LinearMap.congr_fun (congr_arg Subtype.val hab) u
            have hmem : (b.1 u).1 ∈ K_a := ⟨b.1 u, hbu, rfl⟩
            exact Subtype.ext ((Submodule.mem_bot (ZMod r)).mp (hKa_bot ▸ hmem))
        haveI : NoZeroDivisors S_alg := ⟨fun {a b} h => hdom a b h⟩
        haveI : IsDomain S_alg := NoZeroDivisors.to_isDomain S_alg
        haveI : Finite (Module.End (ZMod r) W) :=
          Finite.of_injective (fun f : Module.End (ZMod r) W => (f : W → W)) DFunLike.coe_injective
        letI : Field S_alg := (Finite.isField_of_domain S_alg).toField
        let embS : B →* S_algˣ :=
          { toFun := fun b =>
              ⟨⟨actW b, Algebra.subset_adjoin ⟨b, rfl⟩⟩, ⟨actW b⁻¹, Algebra.subset_adjoin ⟨b⁻¹, rfl⟩⟩,
                Subtype.ext (LinearMap.ext fun w => Subtype.ext (by
                  change (ρ b.1).1.mulVec ((ρ b⁻¹.1).1.mulVec w.1) = w.1
                  rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, show b.1 * b⁻¹.1 = 1 from mul_inv_cancel b.1, map_one]; exact Matrix.one_mulVec w.1)),
                Subtype.ext (LinearMap.ext fun w => Subtype.ext (by
                  change (ρ b⁻¹.1).1.mulVec ((ρ b.1).1.mulVec w.1) = w.1
                  rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, show b⁻¹.1 * b.1 = 1 from inv_mul_cancel b.1, map_one]; exact Matrix.one_mulVec w.1))⟩
            map_one' := Units.ext (Subtype.ext (LinearMap.ext fun w => Subtype.ext (by
              change (ρ 1).1.mulVec w.1 = w.1; rw [map_one]; exact Matrix.one_mulVec w.1)))
            map_mul' := fun b₁ b₂ => Units.ext (Subtype.ext (LinearMap.ext fun w => Subtype.ext (by
              change (ρ (b₁.1 * b₂.1)).1.mulVec w.1 = (ρ b₁.1).1.mulVec ((ρ b₂.1).1.mulVec w.1)
              rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]))) }
        have hker_eq : embS.ker = KB := by
          ext b; constructor
          · intro hb w hw; exact congr_arg Subtype.val (LinearMap.congr_fun (congr_arg (fun z : S_algˣ => z.1.1) hb) ⟨w, hw⟩)
          · intro hb; exact Units.ext (Subtype.ext (LinearMap.ext fun w => Subtype.ext (hb w.1 w.2)))
        haveI : KB.Normal := Subgroup.normal_of_comm KB
        let eQ := (QuotientGroup.quotientMulEquivOfEq hker_eq.symm).trans (QuotientGroup.quotientKerEquivRange embS)
        exact isCyclic_of_injective_hom_sp (inferInstance : IsCyclic S_algˣ)
          (embS.range.subtype.comp eQ.toMonoidHom) (Subtype.val_injective.comp eQ.injective)
      -- Since B has exponent t and B / KB is cyclic, |B / KB| ∣ t!
      haveI : KB.Normal := Subgroup.normal_of_comm KB
      have hQ_dvd_t : Nat.card (B ⧸ KB) ∣ t := by
        obtain ⟨g, hg⟩ := hB_quot_cyc.exists_generator
        have hgt : g ^ t = 1 := by obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective g; rw [← QuotientGroup.mk_pow, hB_exp b, QuotientGroup.mk_one]
        rw [← orderOf_eq_card_of_forall_mem_zpowers hg]; exact orderOf_dvd_of_pow_eq_one hgt
      -- Since KB fixes EVERY nonzero vector in W ≠ ⊥, KB MUST be cyclic (by hB_sub_no_fix!), hence |KB| ∣ t!
      have hKB_cyc : IsCyclic KB := by
        by_contra hnc
        obtain ⟨w, hw_in, hw_ne⟩ : ∃ w ∈ W, w ≠ 0 := by
          by_contra h; push Not at h; exact hW_ne (eq_bot_iff.mpr h)
        exact hB_sub_no_fix KB hnc w hw_ne (fun b => b.2 w hw_in)
      have hKB_dvd_t : Nat.card KB ∣ t := by
        obtain ⟨g, hg⟩ := hKB_cyc.exists_generator
        have hgt : g ^ t = 1 := Subtype.ext (hB_exp g.1)
        rw [← orderOf_eq_card_of_forall_mem_zpowers hg]; exact orderOf_dvd_of_pow_eq_one hgt
      -- Therefore |B| = |B / KB| * |KB| ∣ t^2!
      obtain ⟨kB, hkB⟩ := hB_tp.exists_card_eq
      have hB_prod := Subgroup.card_eq_card_quotient_mul_card_subgroup KB
      have hB_dvd_t2 : Nat.card B ∣ t ^ 2 := by rw [hB_prod, sq]; exact mul_dvd_mul hQ_dvd_t hKB_dvd_t
      have hkB_le2 : kB ≤ 2 := by
        rw [hkB] at hB_dvd_t2; exact (Nat.pow_dvd_pow_iff_le_right ht.one_lt).mp hB_dvd_t2
      have hkB_pos : 1 ≤ kB := by
        by_contra h0; have : kB = 0 := (by omega); rw [this, pow_zero] at hkB; exact hB_min.2.1 (Subgroup.card_eq_one.mp hkB)
      rcases (show kB = 1 ∨ kB = 2 by omega) with hk1 | hk2
      · -- |B| = t: by lem_5_1_rad_basics_12_proved.1 on H, t = 2!
        have hB_t : Nat.card B = t := by rw [hkB, hk1, pow_one]
        by_cases ht2 : t = 2
        · rwa [ht2] at hB_t
        · exact absurd hB_t ((lem_5_1_rad_basics_12_proved hFT H hH_ns hH_R).1 B hB_min.1 t ht ht2)
      · -- |B| = t^2 (noncyclic C_t^2): KB has order t (so ∃ 1 ≠ b ∈ KB fixing W ⇒ dim W = 1 ⇒ t ∣ r - 1),
        -- AND by lem_5_1_rad_basics_3_proved, C_H(B) is a t-group, so H / C_H(B) ↪ GL_2(t) ⇒ r ∣ t(t-1)^2(t+1), contradiction!
        exfalso
        have hB_t2 : Nat.card B = t ^ 2 := by rw [hkB, hk2]
        have hKB_t : Nat.card KB = t := by
          have h1 := Nat.le_of_dvd ht.pos hQ_dvd_t; have h2 := Nat.le_of_dvd ht.pos hKB_dvd_t
          rw [hB_t2, sq] at hB_prod; nlinarith
        have hQ_t : Nat.card (B ⧸ KB) = t := by
          rw [hB_t2, hKB_t, sq] at hB_prod; exact Nat.eq_of_mul_eq_mul_right ht.pos hB_prod.symm
        -- Pick 1 ≠ b0 ∈ KB: W ≤ ker(ρ b0 - 1) has dim ≤ 1 ⇒ dim W = 1 ⇒ t ∣ r - 1!
        obtain ⟨b0, hb0_ord⟩ := exists_prime_orderOf_dvd_natCard t (by rw [hKB_t])
        have hb0_ne1 : b0.1 ≠ 1 := fun h => by
          have hb0_eq1 : b0 = 1 := Subtype.ext h
          rw [hb0_eq1, orderOf_one] at hb0_ord; exact ht.ne_one hb0_ord.symm
        have hW_le_ker : W ≤ LinearMap.ker (Matrix.mulVecLin ((ρ b0.1.1).1 - 1)) := fun w hw => by
          change ((ρ b0.1.1).1 - 1).mulVec w = 0; rw [Matrix.sub_mulVec, Matrix.one_mulVec, b0.2 w hw, sub_self]
        have hW_dim1 : Module.finrank (ZMod r) W = 1 := by
          have hpos : 0 < Module.finrank (ZMod r) W := Nat.pos_of_ne_zero (fun h0 => hW_ne (Submodule.finrank_eq_zero.mp h0))
          have hle := (Submodule.finrank_mono hW_le_ker).trans (hb_fix_le1 b0.1 hb0_ne1)
          omega
        have ht_dvd_rm1 : t ∣ r - 1 := by
          obtain ⟨w0, hw0_in, hw0_ne⟩ : ∃ w0 ∈ W, w0 ≠ 0 := by by_contra h; push Not at h; exact hW_ne (eq_bot_iff.mpr h)
          have hspW : ∀ w ∈ W, ∃ c : ZMod r, w = c • w0 := fun w hw => by
            have hsp := Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw0_in))
              (by rw [hW_dim1, finrank_span_singleton hw0_ne])
            rcases Submodule.mem_span_singleton.mp (hsp.symm ▸ hw) with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
          let lam (b : B) : ZMod r := (hspW ((ρ b.1).1.mulVec w0) (hW_inv b w0 hw0_in)).choose
          have hlam : ∀ b : B, (ρ b.1).1.mulVec w0 = lam b • w0 := fun b =>
            (hspW ((ρ b.1).1.mulVec w0) (hW_inv b w0 hw0_in)).choose_spec
          let χW : B →* (ZMod r)ˣ :=
            { toFun := fun b =>
                Units.mk0 (lam b) (fun h0 => hw0_ne (by
                  have h1 := hlam b; rw [h0, zero_smul] at h1
                  have h2 := congr_arg ((ρ b.1⁻¹).1.mulVec ·) h1
                  rw [Matrix.mulVec_mulVec, show (ρ b.1⁻¹).1 * (ρ b.1).1 = 1 from by rw [← Units.val_mul, ← map_mul ρ, inv_mul_cancel, map_one, Units.val_one],
                    Matrix.one_mulVec, Matrix.mulVec_zero] at h2; exact h2))
              map_one' := Units.ext (by
                have h1 := hlam 1
                rw [show (1 : B).1 = 1 from rfl, map_one, Units.val_one, Matrix.one_mulVec] at h1
                have h0 : (lam 1 - 1) • w0 = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
                exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hw0_ne))
              map_mul' := fun b₁ b₂ => Units.ext (by
                have h1 := hlam (b₁ * b₂)
                have h2 := hlam b₁
                have h3 := hlam b₂
                rw [show (b₁ * b₂).1 = b₁.1 * b₂.1 from rfl, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_smul, h2, smul_smul] at h1
                have h0 : (lam (b₁ * b₂) - lam b₁ * lam b₂) • w0 = 0 := by rw [sub_smul, ← h1, mul_comm (lam b₂), sub_self]
                exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hw0_ne)) }
          have hker_W : χW.ker = KB := by
            ext b; constructor
            · intro hb w hw; obtain ⟨c, rfl⟩ := hspW w hw
              have h1 := hlam b
              have hc1 : lam b = 1 := congr_arg Units.val hb
              rw [hc1, one_smul] at h1; rw [Matrix.mulVec_smul, h1]
            · intro hb; apply Units.ext
              have h1 := hlam b
              rw [hb w0 hw0_in] at h1
              have h0 : (lam b - 1) • w0 = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
              exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hw0_ne)
          have hdvd := Subgroup.card_subgroup_dvd_card χW.range
          rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange χW).toEquiv, hker_W, hQ_t,
            Nat.card_eq_fintype_card, ZMod.card_units] at hdvd; exact hdvd
        have hB_nc : ¬ IsCyclic B := fun hc => by
          obtain ⟨g, hg⟩ := hc.exists_generator; have hd := orderOf_dvd_of_pow_eq_one (hB_exp g)
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, hB_t2] at hd
          have := Nat.le_of_dvd ht.pos hd; have := ht.two_le; nlinarith
        have hCB_tp : IsPGroup t (Subgroup.centralizer (B : Set H)) :=
          lem_5_1_rad_basics_3_proved hH_F t ht B hB_min hB_tp hB_ab hB_nc
        let conjB : H →* MulAut B :=
          { toFun := fun h =>
              { toFun := fun b => ⟨h * b.1 * h⁻¹, hB_min.1.conj_mem b.1 b.2 h⟩
                invFun := fun b => ⟨h⁻¹ * b.1 * h, by simpa [mul_assoc] using hB_min.1.conj_mem' b.1 b.2 h⟩
                left_inv := fun _ => Subtype.ext (by group), right_inv := fun _ => Subtype.ext (by group)
                map_mul' := fun x y => Subtype.ext (by change h * (x.1 * y.1) * h⁻¹ = (h * x.1 * h⁻¹) * (h * y.1 * h⁻¹); group) }
            map_one' := by ext b; simp
            map_mul' := fun h₁ h₂ => MulEquiv.ext fun b => Subtype.ext (by
              change (h₁ * h₂) * b.1 * (h₁ * h₂)⁻¹ = h₁ * (h₂ * b.1 * h₂⁻¹) * h₁⁻¹; group) }
        have hker_CB : conjB.ker = Subgroup.centralizer (B : Set H) := by
          ext h; rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]; constructor
          · intro hh b hb; have h1 := congr_arg Subtype.val (MulEquiv.congr_fun hh ⟨b, hb⟩)
            change h * b * h⁻¹ = b at h1; calc b * h = (h * b * h⁻¹) * h := by rw [h1]
              _ = h * b := by group
          · intro hh; exact MulEquiv.ext fun ⟨b, hb⟩ => Subtype.ext (by change h * b * h⁻¹ = b; rw [← hh b hb]; group)
        have hAutB_card : Nat.card (MulAut B) = (t ^ 2 - 1) * (t ^ 2 - t) := by
          letI : CommGroup B := { (inferInstance : Group B) with mul_comm := hB_ab.is_comm.comm }
          letI : AddCommGroup (Additive B) := inferInstance
          letI : Module (ZMod t) (Additive B) := zmodModuleOfExp hB_exp
          have hdimB : Module.finrank (ZMod t) (Additive B) = 2 := by
            let _ : Fintype (Additive B) := Fintype.ofFinite _
            have h1 := Module.card_eq_pow_finrank (K := ZMod t) (V := Additive B)
            rw [← Nat.card_eq_fintype_card, Nat.card_congr Additive.toMul, hB_t2, ZMod.card] at h1
            exact Nat.pow_right_injective ht.two_le h1.symm
          let bB : Module.Basis (Fin 2) (ZMod t) (Additive B) := Module.finBasisOfFinrankEq (ZMod t) _ hdimB
          let eGL : MulAut B ≃ Matrix.GeneralLinearGroup (Fin 2) (ZMod t) :=
            { toFun := fun α =>
                let f : Additive B →ₗ[ZMod t] Additive B :=
                  { toFun := fun v => Additive.ofMul (α (Additive.toMul v))
                    map_add' := fun u v => congr_arg Additive.ofMul (map_mul α _ _)
                    map_smul' := fun c v => congr_arg Additive.ofMul (map_pow α _ c.val) }
                let fi : Additive B →ₗ[ZMod t] Additive B :=
                  { toFun := fun v => Additive.ofMul (α.symm (Additive.toMul v))
                    map_add' := fun u v => congr_arg Additive.ofMul (map_mul α.symm _ _)
                    map_smul' := fun c v => congr_arg Additive.ofMul (map_pow α.symm _ c.val) }
                ⟨LinearMap.toMatrix bB bB f, LinearMap.toMatrix bB bB fi,
                  by rw [← LinearMap.toMatrix_comp bB bB bB, show f.comp fi = LinearMap.id by
                      exact LinearMap.ext fun v => by
                        change Additive.ofMul (α (Additive.toMul (Additive.ofMul (α.symm (Additive.toMul v))))) = v
                        rw [toMul_ofMul, α.apply_symm_apply, ofMul_toMul], LinearMap.toMatrix_id bB],
                  by rw [← LinearMap.toMatrix_comp bB bB bB, show fi.comp f = LinearMap.id by
                      exact LinearMap.ext fun v => by
                        change Additive.ofMul (α.symm (Additive.toMul (Additive.ofMul (α (Additive.toMul v))))) = v
                        rw [toMul_ofMul, α.symm_apply_apply, ofMul_toMul], LinearMap.toMatrix_id bB]⟩
              invFun := fun M =>
                { toFun := fun b => Additive.toMul (bB.equivFun.symm (M.1.mulVec (bB.equivFun (Additive.ofMul b))))
                  invFun := fun b => Additive.toMul (bB.equivFun.symm ((M⁻¹).1.mulVec (bB.equivFun (Additive.ofMul b))))
                  left_inv := fun b => by
                    dsimp only; rw [ofMul_toMul, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
                      show (M⁻¹).1 * M.1 = 1 from congr_arg Units.val (inv_mul_cancel M), Matrix.one_mulVec,
                      LinearEquiv.symm_apply_apply, toMul_ofMul]
                  right_inv := fun b => by
                    dsimp only; rw [ofMul_toMul, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
                      show M.1 * (M⁻¹).1 = 1 from congr_arg Units.val (mul_inv_cancel M), Matrix.one_mulVec,
                      LinearEquiv.symm_apply_apply, toMul_ofMul]
                  map_mul' := fun x y => by
                    have h1 : Additive.ofMul (x * y) = Additive.ofMul x + Additive.ofMul y := rfl
                    rw [h1, map_add, Matrix.mulVec_add, map_add]; rfl }
              left_inv := fun α => MulEquiv.ext fun b => by
                dsimp only
                have h1 := LinearMap.toMatrix_mulVec_repr bB bB
                  ({ toFun := fun v => Additive.ofMul (α (Additive.toMul v)), map_add' := fun _ _ => congr_arg Additive.ofMul (map_mul α _ _),
                     map_smul' := fun c _ => congr_arg Additive.ofMul (map_pow α _ c.val) } : Additive B →ₗ[ZMod t] Additive B) (Additive.ofMul b)
                change Additive.toMul (bB.equivFun.symm _) = α b
                rw [show ((LinearMap.toMatrix bB bB _).mulVec (bB.equivFun (Additive.ofMul b))) = bB.equivFun (Additive.ofMul (α b)) from h1,
                  bB.equivFun.symm_apply_apply, toMul_ofMul]
              right_inv := fun M => Units.ext (by
                ext i j
                change LinearMap.toMatrix bB bB _ i j = M.1 i j
                rw [LinearMap.toMatrix_apply]
                change (bB.equivFun (Additive.ofMul (Additive.toMul (bB.equivFun.symm (M.1.mulVec (bB.equivFun (Additive.ofMul (Additive.toMul (bB j))))))))) i = M.1 i j
                rw [ofMul_toMul, ofMul_toMul, LinearEquiv.apply_symm_apply, Matrix.mulVec, dotProduct]
                simp [bB.equivFun_self]) }
          rw [Nat.card_congr eGL, Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]; simp
        by_cases hr3 : r = 3
        · -- r = 3: t ∣ 2 ⇒ t = 2 ⇒ GL_2(2) has order 6 (solvable!), C_H(B) is a 2-group (solvable!) ⇒ H solvable!
          subst hr3
          have ht2 : t = 2 := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp ht_dvd_rm1
          have hAut_6 : Nat.card (MulAut B) = 6 := by rw [hAutB_card, ht2]; decide
          have hCB_solv : Group.IsSolvable conjB.ker := hker_CB ▸ (by haveI := hCB_tp.isNilpotent; infer_instance)
          -- Any group of order dividing 6 is solvable (|conjB.range| ∈ {1, 2, 3, 6}, all solvable: C_1, C_2, C_3, C_6, S_3)!
          have hIm_solv : Group.IsSolvable conjB.range := by
            have hd6 : Nat.card conjB.range ∣ 6 := hAut_6 ▸ Subgroup.card_subgroup_dvd_card conjB.range
            have h6_cases : Nat.card conjB.range = 1 ∨ Nat.card conjB.range = 2 ∨ Nat.card conjB.range = 3 ∨ Nat.card conjB.range = 6 := by
              have hle := Nat.le_of_dvd (by decide) hd6; have hpos := Nat.card_pos (α := conjB.range)
              interval_cases h : Nat.card conjB.range <;> simp_all
            rcases h6_cases with hc | hc | hc | hc
            · haveI : Subsingleton conjB.range := (Nat.card_eq_one_iff_unique.mp hc).1; exact isSolvable_of_comm_sp
            · haveI : IsCyclic conjB.range := isCyclic_of_prime_card (p := 2) hc; exact isSolvable_of_comm_sp
            · haveI : IsCyclic conjB.range := isCyclic_of_prime_card (p := 3) hc; exact isSolvable_of_comm_sp
            · -- Order 6: Sylow 3-subgroup has index 2, hence normal (cyclic of order 3), quotient C_2!
              obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 conjB.range))
              have hP3_c : Nat.card P3 = 3 := by
                rw [P3.card_eq_multiplicity, hc, show (6 : ℕ) = 2 * 3 from rfl,
                  Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
                  Nat.Prime.factorization_self Nat.prime_three,
                  Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add, pow_one]
              have hP3_idx : (P3 : Subgroup conjB.range).index = 2 := by
                have h1 := Subgroup.index_mul_card (P3 : Subgroup conjB.range); rw [hP3_c, hc] at h1; omega
              haveI : (P3 : Subgroup conjB.range).Normal := Subgroup.normal_of_index_eq_two hP3_idx
              have hP3_s : Group.IsSolvable P3 := by haveI : IsCyclic P3 := isCyclic_of_prime_card (p := 3) hP3_c; exact isSolvable_of_comm_sp
              have hq_s : Group.IsSolvable (conjB.range ⧸ (P3 : Subgroup conjB.range)) := by
                haveI : IsCyclic (conjB.range ⧸ (P3 : Subgroup conjB.range)) := isCyclic_of_prime_card (p := 2) hP3_idx; exact isSolvable_of_comm_sp
              exact Group.isSolvable_of_ker_le_range (f := (P3 : Subgroup conjB.range).subtype) (g := QuotientGroup.mk' (P3 : Subgroup conjB.range)) (by
                rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
          have hq_solv : Group.IsSolvable (H ⧸ conjB.ker) :=
            solvable_of_surjective (QuotientGroup.quotientKerEquivRange conjB).symm.surjective
          exact hH_ns (Group.isSolvable_of_ker_le_range (f := conjB.ker.subtype) (g := QuotientGroup.mk' conjB.ker) (by
            rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
        · -- r ≥ 5: r ∣ |H| = |H/C_H(B)| * |C_H(B)| and gcd(r, |C_H(B)|) = 1 ⇒ r ∣ |Aut B| = (t^2-1)(t^2-t), impossible since t ∣ r - 1!
          have hr5 : 5 ≤ r := by
            have := hr.two_le; have hne4 : r ≠ 4 := fun h => by subst h; exact absurd hr (by decide)
            omega
          have hcop : Nat.Coprime r (Nat.card conjB.ker) := by
            rw [hker_CB]; obtain ⟨k, hk⟩ := hCB_tp.exists_card_eq; rw [hk]
            exact ((Nat.coprime_primes hr ht).mpr ht_ne_r.symm).pow_right k
          have hr_dvd_im : r ∣ Nat.card conjB.range := by
            have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup conjB.ker
            rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange conjB).toEquiv] at h1
            exact hcop.dvd_of_dvd_mul_right (h1 ▸ hrH)
          have hr_dvd_gl : r ∣ (t ^ 2 - 1) * (t ^ 2 - t) :=
            dvd_trans hr_dvd_im (hAutB_card ▸ Subgroup.card_subgroup_dvd_card conjB.range)
          have hfac : (t ^ 2 - 1) * (t ^ 2 - t) = (t + 1) * (t - 1) * (t * (t - 1)) := by
            have ht2_ge : 1 ≤ t ^ 2 := by have := ht.two_le; nlinarith
            have htle : t ≤ t ^ 2 := by have := ht.two_le; nlinarith
            zify [ht.one_le, ht2_ge, htle]; ring
          rw [hfac] at hr_dvd_gl
          have ht_le : t + 1 < r := by
            by_cases ht2 : t = 2
            · omega
            · rcases ht_dvd_rm1 with ⟨m, hm⟩
              have hm2 : 2 ≤ m := by
                have hev : Even (r - 1) := by rcases hr.odd_of_ne_two hr2 with ⟨s, hs⟩; exact ⟨s, by omega⟩
                have ht_odd : Odd t := ht.odd_of_ne_two ht2
                by_contra hlt; have : m = 0 ∨ m = 1 := by omega
                rcases this with rfl | rfl; · omega
                · rw [mul_one] at hm; rcases hev with ⟨s, hs⟩; rcases ht_odd with ⟨u, hu⟩; omega
              have h2t : 2 * t ≤ t * m := by rw [mul_comm 2 t]; exact Nat.mul_le_mul_left t hm2
              rw [← hm] at h2t; omega
          rcases hr.dvd_mul.mp hr_dvd_gl with h1 | h2
          · rcases hr.dvd_mul.mp h1 with h11 | h12
            · exact absurd (Nat.le_of_dvd (by omega) h11) (by omega)
            · exact absurd (Nat.le_of_dvd (by have := ht.two_le; omega) h12) (by omega)
          · rcases hr.dvd_mul.mp h2 with h21 | h22
            · exact absurd (Nat.le_of_dvd ht.pos h21) (by omega)
            · exact absurd (Nat.le_of_dvd (by have := ht.two_le; omega) h22) (by omega)
    -- Now B = ⟨z⟩ ≅ C_2 ≤ Z(H), acting as -I_V on irreducible V, and z is the UNIQUE involution of H!
    obtain ⟨z_sub, hz_ord⟩ := exists_prime_orderOf_dvd_natCard 2 (by rw [hB_card_eq2])
    set z : H := z_sub.1
    have hz_inB : z ∈ B := z_sub.2
    have hz_ord2 : orderOf z = 2 := by rw [Subgroup.orderOf_coe, hz_ord]
    have hz_sq : z ^ 2 = 1 := hz_ord2 ▸ pow_orderOf_eq_one z
    have hz_ne1 : z ≠ 1 := fun h => by rw [h, orderOf_one] at hz_ord2; omega
    have hz_cent : z ∈ Subgroup.center H := by
      rw [Subgroup.mem_center_iff]; intro h
      have hconj : h * z * h⁻¹ ∈ B := hB_min.1.conj_mem z hz_inB h
      have hconj_ne : h * z * h⁻¹ ≠ 1 := fun h0 => hz_ne1 (by calc z = h⁻¹ * (h * z * h⁻¹) * h := by group
        _ = 1 := by rw [h0]; group)
      have hconj_eq : h * z * h⁻¹ = z := by
        let _ : Fintype B := Fintype.ofFinite B
        have hfc : Fintype.card B = 2 := by rw [← Nat.card_eq_fintype_card, hB_card_eq2]
        by_contra hne
        have h3 : ({(1 : B), z_sub, ⟨h * z * h⁻¹, hconj⟩} : Finset B).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Subtype.ext_iff, z, Ne.symm hne]
          · simp [Subtype.ext_iff, z, Ne.symm hz_ne1, Ne.symm hconj_ne]
        have := Finset.card_le_univ ({(1 : B), z_sub, ⟨h * z * h⁻¹, hconj⟩} : Finset B)
        rw [h3, hfc] at this; omega
      calc h * z = (h * z * h⁻¹) * h := by group
        _ = z * h := by rw [hconj_eq]
    have hρz_neg1 : (ρ z).1 = -1 := by
      let Vneg := LinearMap.ker (Matrix.mulVecLin ((ρ z).1 + 1))
      have hVneg_inv : ∀ h : H, ∀ w ∈ Vneg, (ρ h).1.mulVec w ∈ Vneg := fun h w hw => by
        have hcomm : (ρ z).1 * (ρ h).1 = (ρ h).1 * (ρ z).1 := by
          rw [← Units.val_mul, ← Units.val_mul, ← map_mul ρ, ← map_mul ρ, Subgroup.mem_center_iff.mp hz_cent h]
        change ((ρ z).1 + 1).mulVec ((ρ h).1.mulVec w) = 0
        rw [Matrix.mulVec_mulVec, add_mul, Matrix.one_mul, hcomm,
          show (ρ h).1 * (ρ z).1 + (ρ h).1 = (ρ h).1 * ((ρ z).1 + 1) by rw [Matrix.mul_add, Matrix.mul_one],
          ← Matrix.mulVec_mulVec]
        change ((ρ z).1 + 1).mulVec w = 0 at hw; rw [hw, Matrix.mulVec_zero]
      have hVneg_ne : Vneg ≠ ⊥ := fun hb => hz_ne1 (hρ_inj (Units.ext (by
        ext i j
        have hmem : ((ρ z).1 - 1).mulVec (Pi.single j 1) ∈ Vneg := by
          change ((ρ z).1 + 1).mulVec (((ρ z).1 - 1).mulVec _) = 0
          rw [Matrix.mulVec_mulVec, show ((ρ z).1 + 1) * ((ρ z).1 - 1) = (ρ z).1 * (ρ z).1 - 1 by noncomm_ring,
            show (ρ z).1 * (ρ z).1 = 1 from by rw [← Units.val_mul, ← map_mul ρ, ← sq, hz_sq, map_one, Units.val_one], sub_self, Matrix.zero_mulVec]
        have h0 : ((ρ z).1 - 1).mulVec (Pi.single j 1) = 0 := (Submodule.mem_bot (ZMod r)).mp (hb ▸ hmem)
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
        simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply] using congr_fun h0 i)))
      have hVneg_top : Vneg = ⊤ := (hρ_irred Vneg hVneg_inv).resolve_left hVneg_ne
      ext i j
      have h0 : ((ρ z).1 + 1).mulVec (Pi.single j 1) = 0 := by
        change Pi.single j (1 : ZMod r) ∈ Vneg; rw [hVneg_top]; trivial
      rw [Matrix.add_mulVec, Matrix.one_mulVec] at h0
      have hi := congr_fun h0 i
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Pi.single_apply, Matrix.one_apply, Pi.add_apply, Pi.zero_apply,
        Matrix.neg_apply, mul_one] at hi ⊢
      exact eq_neg_of_add_eq_zero_left hi
    have hz_uniq_inv : ∀ u : H, u ^ 2 = 1 → u ≠ 1 → u = z := fun u hu2 hu1 => by
      by_contra hne
      have hu_ord : orderOf u = 2 := orderOf_eq_prime hu2 hu1
      have huz_sq : (u * z) ^ 2 = 1 := by
        rw [sq]; calc u * z * (u * z) = u * (z * u) * z := by group
          _ = (u * u) * (z * z) := by rw [← Subgroup.mem_center_iff.mp hz_cent u]; group
          _ = 1 := by rw [← sq, ← sq, hu2, hz_sq, mul_one]
      have huz_ne1 : u * z ≠ 1 := fun h => hne (by calc u = (u * z) * z := by rw [mul_assoc, ← sq, hz_sq, mul_one]
        _ = z := by rw [h, one_mul])
      have huz_ord : orderOf (u * z) = 2 := orderOf_eq_prime huz_sq huz_ne1
      -- Show dim C_V(u) ≤ 1 and dim C_V(u * z) ≤ 1 via Condition (F) in G!
      have hfix_le : ∀ x : H, orderOf x = 2 → Module.finrank (ZMod r) (LinearMap.ker (Matrix.mulVecLin ((ρ x).1 - 1))) ≤ 1 := fun x hx_ord => by
        by_contra hgt; have hge2 : 2 ≤ Module.finrank (ZMod r) (LinearMap.ker (Matrix.mulVecLin ((ρ x).1 - 1))) := by omega
        have hx_ord_G : orderOf x.1 = 2 := by rw [Subgroup.orderOf_coe, hx_ord]
        let CV : Subgroup G :=
          { carrier := {v | ∃ hv : v ∈ V, eV (Additive.ofMul ⟨v, hv⟩) ∈ LinearMap.ker (Matrix.mulVecLin ((ρ x).1 - 1))}
            one_mem' := ⟨V.one_mem, by change eV 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _⟩
            mul_mem' := by rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩; exact ⟨V.mul_mem ha hb, by
              have : Additive.ofMul (⟨a * b, V.mul_mem ha hb⟩ : V) = Additive.ofMul ⟨a, ha⟩ + Additive.ofMul ⟨b, hb⟩ := rfl
              rw [this, map_add]; exact Submodule.add_mem _ h1 h2⟩
            inv_mem' := by rintro a ⟨ha, h1⟩; exact ⟨V.inv_mem ha, by
              have : Additive.ofMul (⟨a⁻¹, V.inv_mem ha⟩ : V) = -Additive.ofMul ⟨a, ha⟩ := rfl
              rw [this, map_neg]; exact Submodule.neg_mem _ h1⟩ }
        have hCV_le : CV ≤ Subgroup.centralizer ({x.1} : Set G) := by
          rintro v ⟨hv, hker⟩; rw [Subgroup.mem_centralizer_iff]; rintro _ rfl
          change ((ρ x).1 - 1).mulVec (eV (Additive.ofMul ⟨v, hv⟩)) = 0 at hker
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, hρ_mulVec] at hker
          have h1 : x.1 * v * x.1⁻¹ = v := congr_arg Subtype.val (Additive.ofMul.injective (eV.injective hker))
          calc x.1 * v = (x.1 * v * x.1⁻¹) * x.1 := by group
            _ = v * x.1 := by rw [h1]
        have hCV_p : IsPGroup r CV := hVp.of_injective ⟨⟨fun y => ⟨y.1, y.2.1⟩, rfl⟩, fun _ _ => rfl⟩ (fun a b h => Subtype.ext (congr_arg (fun z : V => z.1) h))
        have hCV_nc : ¬ IsCyclic CV := fun hc => by
          obtain ⟨g, hg⟩ := hc.exists_generator
          have hgr : g ^ r = 1 := Subtype.ext (by change g.1 ^ r = 1; exact congr_arg Subtype.val (hVexp ⟨g.1, g.2.1⟩))
          have hd := orderOf_dvd_of_pow_eq_one hgr
          rw [orderOf_eq_card_of_forall_mem_zpowers hg] at hd
          have hCV_c : r ^ 2 ≤ Nat.card CV := by
            let W := LinearMap.ker (Matrix.mulVecLin ((ρ x).1 - 1))
            let eCW : CV ≃ W :=
              { toFun := fun y => ⟨eV (Additive.ofMul ⟨y.1, y.2.1⟩), y.2.2⟩
                invFun := fun w => ⟨(Additive.toMul (eV.symm w.1)).1, (Additive.toMul (eV.symm w.1)).2, by
                  change ((ρ x).1 - 1).mulVec (eV (Additive.ofMul ⟨(Additive.toMul (eV.symm w.1)).1, (Additive.toMul (eV.symm w.1)).2⟩)) = 0
                  simp only [Subtype.coe_eta, ofMul_toMul, LinearEquiv.apply_symm_apply]; exact w.2⟩
                left_inv := fun _ => Subtype.ext (by simp)
                right_inv := fun _ => Subtype.ext (by simp) }
            let _ : Fintype W := Fintype.ofFinite W
            rw [Nat.card_congr eCW, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod r) (V := W), ZMod.card]
            exact Nat.pow_le_pow_right hr.pos hge2
          have hle := Nat.le_of_dvd hr.pos hd
          have hr2_gt : r < r ^ 2 := by have := hr.two_le; nlinarith
          omega
        have hr_dvd_G : r ∣ Nat.card G := dvd_trans (by rw [hV_card]; exact dvd_pow_self r (by omega)) (Subgroup.card_subgroup_dvd_card V)
        obtain ⟨Sy, hSy⟩ := (hCV_p.of_injective ⟨⟨fun y => ⟨y.1.1, y.2⟩, rfl⟩, fun _ _ => rfl⟩
          (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : CV => z.1) h))) :
          IsPGroup r (CV.subgroupOf (Subgroup.centralizer ({x.1} : Set G)))).exists_le_sylow
        have hSy_cyc : IsCyclic Sy := (hasConditionF_tfae_proved.1.mp hF r hr hr_dvd_G) x.1
          (fun h => by rw [h, orderOf_one] at hx_ord_G; omega)
          (by rw [hx_ord_G]; exact Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hd).symm) Sy
        exact hCV_nc (isCyclic_of_injective_hom_sp hSy_cyc ⟨⟨fun y => ⟨⟨y.1, hCV_le y.2⟩, hSy y.2⟩, rfl⟩, fun _ _ => rfl⟩
          (fun a b h => Subtype.ext (congr_arg (fun y : Sy => y.1.1) h)))
      let Wp := LinearMap.ker (Matrix.mulVecLin ((ρ u).1 - 1))
      let Wn := LinearMap.ker (Matrix.mulVecLin ((ρ (u * z)).1 - 1))
      have hsup_top : Wp ⊔ Wn = ⊤ := by
        rw [eq_top_iff]; intro v _
        have hM2 : (ρ u).1 * (ρ u).1 = 1 := congr_arg Units.val (show ρ u * ρ u = 1 by rw [← map_mul, ← sq, hu2, map_one])
        have hMuz : (ρ (u * z)).1 = -((ρ u).1) := by rw [map_mul, Units.val_mul, hρz_neg1, Matrix.mul_neg, Matrix.mul_one]
        rw [Submodule.mem_sup]
        refine ⟨(2 : ZMod r)⁻¹ • (v + (ρ u).1.mulVec v), ?_, (2 : ZMod r)⁻¹ • (v - (ρ u).1.mulVec v), ?_, ?_⟩
        · change ((ρ u).1 - 1).mulVec _ = 0
          rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, hM2, Matrix.one_mulVec]
          simp [add_comm]
        · change ((ρ (u * z)).1 - 1).mulVec _ = 0
          rw [hMuz, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hM2, Matrix.one_mulVec]
          rw [show -((ρ u).1.mulVec v - v) - (v - (ρ u).1.mulVec v) = 0 by abel, smul_zero]
        · rw [← smul_add]; ext k; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; field_simp [h2ne]; ring
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq Wp Wn
      rw [hsup_top, finrank_top, Module.finrank_fin_fun] at h1
      have h2 : Module.finrank (ZMod r) Wp ≤ 1 := hfix_le u hu_ord
      have h3 : Module.finrank (ZMod r) Wn ≤ 1 := hfix_le (u * z) huz_ord
      omega
    -- Hence z ∈ commutator H (since commutator H is nonsolvable ⇒ even order by hFT ⇒ contains an involution = z), so det(ρ z) = (-1)^d = 1 ⇒ d even ≥ 4!
    have hz_in_comm : z ∈ commutator H := by
      have hcomm_ns : ¬ Group.IsSolvable (commutator H) := fun hs => hH_ns (by
        have hq_ab : IsMulCommutative (H ⧸ commutator H) := inferInstance
        have hq_s : Group.IsSolvable (H ⧸ commutator H) := isSolvable_of_comm_sp
        exact Group.isSolvable_of_ker_le_range (f := (commutator H).subtype) (g := QuotientGroup.mk' (commutator H)) (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
      have h2_dvd : 2 ∣ Nat.card (commutator H) := by
        by_contra hnd; exact hcomm_ns (hFT (commutator H) (Nat.odd_iff.mpr (by omega)))
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_natCard 2 h2_dvd
      have hu2 : u.1 ^ 2 = 1 := by rw [← hu, ← Subgroup.orderOf_coe]; exact pow_orderOf_eq_one u.1
      have hu1 : u.1 ≠ 1 := fun h => by have hu_eq : u = 1 := Subtype.ext h; rw [hu_eq, orderOf_one] at hu; omega
      exact (hz_uniq_inv u.1 hu2 hu1) ▸ u.2
    have hd_even : Even d := by
      have hdet1 : (ρ z).det = 1 := Abelianization.commutator_subset_ker (Matrix.GeneralLinearGroup.det.comp ρ) hz_in_comm
      have hdet_val : (ρ z).1.det = (-1 : ZMod r) ^ d := by rw [hρz_neg1, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin]
      have h1 : (-1 : ZMod r) ^ d = 1 := hdet_val.symm.trans (congr_arg Units.val hdet1)
      rcases Nat.even_or_odd d with he | ho
      · exact he
      · exfalso; rw [Odd.neg_one_pow ho] at h1; exact h2ne (by linear_combination -h1)
    have hd_ge4 : 4 ≤ d := by rcases hd_even with ⟨t, ht⟩; omega
    -- Show F(H) is cyclic (F(H) is a nontrivial 2-group with unique involution z; if Q_{2^m}, Aut(F(H)) is solvable ⇒ C_H(F(H)) nonsolvable ⇒ odd element commuting with Q_8)!
    have hFH_ne : fittingSubgroup H ≠ ⊥ := fun hb => hz_ne1 (Subgroup.mem_bot.mp (hb ▸ (le_sSup ⟨hB_min.1, hB_tp.isNilpotent⟩ : B ≤ fittingSubgroup H) hz_inB))
    have hFH_2grp : IsPGroup 2 (fittingSubgroup H) := by
      obtain ⟨t', ht', hEq⟩ := (lem_5_1_rad_basics_12_proved hFT H hH_ns hH_R).2 hSolH
      have ht'2 : t' = 2 := by
        by_contra hne
        have hzF : z ∈ corePSubgroup H t' := hEq ▸ (le_sSup ⟨hB_min.1, hB_tp.isNilpotent⟩ : B ≤ fittingSubgroup H) hz_inB
        haveI : Fact t'.Prime := ⟨ht'⟩
        obtain ⟨Pt⟩ := (inferInstance : Nonempty (Sylow t' H))
        have hle : corePSubgroup H t' ≤ (Pt : Subgroup H) := sSup_le fun N hN => by haveI : N.Normal := hN.1; exact hN.2.le_sylow_of_normal Pt
        obtain ⟨k, hk⟩ := Pt.isPGroup'.exists_orderOf_eq_pow ⟨z, hle hzF⟩
        have hk' : orderOf z = t' ^ k := (Subgroup.orderOf_coe (⟨z, hle hzF⟩ : Pt)).trans hk
        rw [hz_ord2] at hk'
        have : t' ∣ 2 := by
          have hk0 : k ≠ 0 := fun h0 => by rw [h0, pow_zero] at hk'; omega
          exact hk' ▸ dvd_pow_self t' hk0
        exact hne ((Nat.prime_dvd_prime_iff_eq ht' Nat.prime_two).mp this)
      subst ht'2; rw [hEq]
      obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 H))
      have hle : corePSubgroup H 2 ≤ (P2 : Subgroup H) := sSup_le fun N hN => by haveI : N.Normal := hN.1; exact hN.2.le_sylow_of_normal P2
      exact P2.isPGroup'.of_injective ⟨⟨fun x => ⟨x.1, hle x.2⟩, rfl⟩, fun _ _ => rfl⟩ (fun a b h => Subtype.ext (congr_arg (fun z : P2 => z.1) h))
    have hFH_cyc : IsCyclic (fittingSubgroup H) := by
      by_contra hnc
      rcases noncyclic_pgroup_contains_elem_sq_or_quaternion Nat.prime_two hFH_2grp hnc with ⟨E, ⟨eE⟩⟩ | ⟨_, m, hm, ⟨eQ⟩⟩
      · -- Two distinct involutions in H, contradicting hz_uniq_inv!
        let x1 := (eE.symm (Multiplicative.ofAdd ![1, 0])).1.1
        let x2 := (eE.symm (Multiplicative.ofAdd ![0, 1])).1.1
        have hx1_sq : x1 ^ 2 = 1 := congr_arg (fun w : E => w.1.1) (show (eE.symm (Multiplicative.ofAdd ![1, 0])) ^ 2 = 1 from
          eE.injective (by
            rw [map_pow, map_one, eE.apply_symm_apply]; apply Multiplicative.toAdd.injective
            rw [toAdd_pow, toAdd_ofAdd, toAdd_one]; ext i
            rcases fin2_cases_sp i with rfl | rfl <;>
              (simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
               rw [show (2 : ZMod 2) = 0 from rfl, zero_mul])))
        have hx2_sq : x2 ^ 2 = 1 := congr_arg (fun w : E => w.1.1) (show (eE.symm (Multiplicative.ofAdd ![0, 1])) ^ 2 = 1 from
          eE.injective (by
            rw [map_pow, map_one, eE.apply_symm_apply]; apply Multiplicative.toAdd.injective
            rw [toAdd_pow, toAdd_ofAdd, toAdd_one]; ext i
            rcases fin2_cases_sp i with rfl | rfl <;>
              (simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
               rw [show (2 : ZMod 2) = 0 from rfl, zero_mul])))
        have hx1_ne : x1 ≠ 1 := fun h => by
          have := eE.symm.injective (Subtype.ext (Subtype.ext h) |>.trans (map_one _).symm)
          have := congr_fun (Multiplicative.ofAdd.injective this) 0; simp at this
        have hx2_ne : x2 ≠ 1 := fun h => by
          have := eE.symm.injective (Subtype.ext (Subtype.ext h) |>.trans (map_one _).symm)
          have := congr_fun (Multiplicative.ofAdd.injective this) 1; simp at this
        have := eE.symm.injective (Subtype.ext (Subtype.ext ((hz_uniq_inv x1 hx1_sq hx1_ne).trans (hz_uniq_inv x2 hx2_sq hx2_ne).symm)))
        have := congr_fun (Multiplicative.ofAdd.injective this) 0; simp at this
      · -- F(H) ≃* QuaternionGroup (2^(m-1)) (order 2^(m+1), m ≥ 2 ⇒ m + 1 ≥ 3): Aut(F(H)) is solvable!
        have hAut_solv : Group.IsSolvable (MulAut (fittingSubgroup H)) := by
          have heq : m + 1 - 2 = m - 1 := by omega
          have hS := isSolvable_mulAut_quaternion (m + 1) (by omega)
          rw [heq] at hS
          let eAut : MulAut (fittingSubgroup H) ≃* MulAut (QuaternionGroup (2 ^ (m - 1))) :=
            { toFun := fun α => (eQ.symm.trans α).trans eQ, invFun := fun β => (eQ.trans β).trans eQ.symm,
              left_inv := fun α => by ext x; simp, right_inv := fun β => by ext x; simp,
              map_mul' := fun α β => by ext x; simp }
          exact solvable_of_surjective eAut.symm.surjective
        let conjF : H →* MulAut (fittingSubgroup H) :=
          { toFun := fun h =>
              { toFun := fun a => ⟨h * a.1 * h⁻¹, (fittingSubgroup_normal H).conj_mem a.1 a.2 h⟩
                invFun := fun a => ⟨h⁻¹ * a.1 * h, by simpa [mul_assoc] using (fittingSubgroup_normal H).conj_mem' a.1 a.2 h⟩
                left_inv := fun _ => Subtype.ext (by group), right_inv := fun _ => Subtype.ext (by group)
                map_mul' := fun x y => Subtype.ext (by change h * (x.1 * y.1) * h⁻¹ = (h * x.1 * h⁻¹) * (h * y.1 * h⁻¹); group) }
            map_one' := by ext a; simp
            map_mul' := fun h₁ h₂ => MulEquiv.ext fun a => Subtype.ext (by change (h₁ * h₂) * a.1 * (h₁ * h₂)⁻¹ = h₁ * (h₂ * a.1 * h₂⁻¹) * h₁⁻¹; group) }
        have hker_ns : ¬ Group.IsSolvable conjF.ker := fun hs => hH_ns (by
          have hq_s : Group.IsSolvable (H ⧸ conjF.ker) :=
            solvable_of_surjective (QuotientGroup.quotientKerEquivRange conjF).symm.surjective
          exact Group.isSolvable_of_ker_le_range (f := conjF.ker.subtype) (g := QuotientGroup.mk' conjF.ker) (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
        obtain ⟨_, q, x, hq, hq2, hx_ord⟩ := nonsolvable_has_noncyclic_sylow2_and_odd_prime hFT conjF.ker hker_ns
        haveI : Fact q.Prime := ⟨hq⟩
        have hx_ord_H : orderOf x.1 = q := by rw [Subgroup.orderOf_coe, hx_ord]
        -- F(H) ≤ C_H(x.1) is a noncyclic 2-group commuting with odd prime-order x.1, violating hH_F!
        have hF_le : fittingSubgroup H ≤ Subgroup.centralizer ({x.1} : Set H) := fun f hf =>
          Subgroup.mem_centralizer_iff.mpr fun _ h1 => h1 ▸ (by
            have h2 := congr_arg Subtype.val (MulEquiv.congr_fun x.2 ⟨f, hf⟩)
            change x.1 * f * x.1⁻¹ = f at h2
            calc x.1 * f = (x.1 * f * x.1⁻¹) * x.1 := by group
              _ = f * x.1 := by rw [h2])
        obtain ⟨Sy, hSy⟩ := (hFH_2grp.of_injective ⟨⟨fun a => ⟨a.1.1, a.2⟩, rfl⟩, fun _ _ => rfl⟩
          (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : fittingSubgroup H => z.1) h))) :
          IsPGroup 2 ((fittingSubgroup H).subgroupOf (Subgroup.centralizer ({x.1} : Set H)))).exists_le_sylow
        have h2_dvd_H : 2 ∣ Nat.card H := hz_ord2 ▸ orderOf_dvd_natCard z
        have hSy_cyc : IsCyclic Sy := (hasConditionF_tfae_proved.1.mp hH_F 2 Nat.prime_two h2_dvd_H) x.1
          (fun h => by rw [h, orderOf_one] at hx_ord_H; exact hq.ne_one hx_ord_H.symm)
          (by rw [hx_ord_H]; exact (Nat.coprime_primes hq Nat.prime_two).mpr hq2) Sy
        exact hnc (isCyclic_of_injective_hom_sp hSy_cyc ⟨⟨fun a => ⟨⟨a.1, hF_le a.2⟩, hSy a.2⟩, rfl⟩, fun _ _ => rfl⟩
          (fun a b h => Subtype.ext (congr_arg (fun z : Sy => z.1.1) h)))
    -- By Corollary 5.3 + Proposition 5.2, H ≃* SL(2, ZMod p) or H ≃* TwoMinusPGL2 p for a prime p ≥ 5!
    have h53 := cor_5_3_cyclic_fitting_proved hFT hAsch hATLAS H hH_ns hH_R hFH_ne hFH_cyc
    obtain ⟨p, hpF, hp5, hH_iso⟩ :=
      (prop_5_2_central_radical_proved hFT hAsch hATLAS H hH_ns).1 hH_R hSolH h53.2.2
    -- Step 6: Close H ∈ {SL_2(p), 2^- · PGL_2(p)} with even d ≥ 4!
    -- 6a. Show H acts TRANSITIVELY on V \ {0} via lem_2_3_centralizer_proved!
    have hH_trans : ∀ u w : Fin d → ZMod r, u ≠ 0 → w ≠ 0 → ∃ h : H, (ρ h).1.mulVec u = w := by
      obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow r H))
      -- Build P = V ⋊ Q ∈ Syl_r(G) and show Monoid.exponent P ∣ r ^ (d - 2) (since r^(d-2) ≥ d + 1)!
      let QG : Subgroup G := (Q : Subgroup H).map H.subtype
      let PG : Subgroup G := V ⊔ QG
      have hPG_p : IsPGroup r PG := by
        obtain ⟨a, ha⟩ := hVp.exists_card_eq; obtain ⟨b, hb⟩ := Q.isPGroup'.exists_card_eq
        have hPG_c : Nat.card PG = Nat.card V * Nat.card Q := by
          let f : V × Q → PG := fun x => ⟨x.1.1 * x.2.1.1, PG.mul_mem ((le_sup_left : V ≤ PG) x.1.2) ((le_sup_right : QG ≤ PG) ⟨x.2.1, x.2.2, rfl⟩)⟩
          have hf_inj : Function.Injective f := fun ⟨v₁, q₁⟩ ⟨v₂, q₂⟩ h => by
            have h1 : v₁.1 * q₁.1.1 = v₂.1 * q₂.1.1 := congr_arg Subtype.val h
            have h2 : v₂.1⁻¹ * v₁.1 = q₂.1.1 * q₁.1.1⁻¹ := by calc v₂.1⁻¹ * v₁.1 = v₂.1⁻¹ * (v₁.1 * q₁.1.1) * q₁.1.1⁻¹ := by group
              _ = v₂.1⁻¹ * (v₂.1 * q₂.1.1) * q₁.1.1⁻¹ := by rw [h1]
              _ = q₂.1.1 * q₁.1.1⁻¹ := by group
            have hm : v₂.1⁻¹ * v₁.1 ∈ V ⊓ H := ⟨V.mul_mem (V.inv_mem v₂.2) v₁.2, h2 ▸ H.mul_mem q₂.1.2 (H.inv_mem q₁.1.2)⟩
            rw [hdisj, Subgroup.mem_bot] at hm
            exact Prod.ext (Subtype.ext (eq_of_inv_mul_eq_one hm).symm) (Subtype.ext (Subtype.ext (eq_of_mul_inv_eq_one (h2.symm.trans hm)).symm))
          have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ => by
            rw [show PG = V ⊔ QG from rfl, ← SetLike.mem_coe, Subgroup.normal_mul V QG] at hx
            rcases hx with ⟨v, hv, _, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨(⟨v, hv⟩, ⟨q, hq⟩), rfl⟩
          rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_prod]
        exact IsPGroup.of_card (n := a + b) (by rw [hPG_c, ha, hb, pow_add])
      have hG_card : Nat.card G = Nat.card V * Nat.card H := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup V
        rw [← Nat.card_congr eHV.toEquiv, mul_comm] at h1; exact h1
      have hPG_ppart : Nat.card PG = pPart r (Nat.card G) := by
        have hPG_c : Nat.card PG = Nat.card V * Nat.card Q := by
          let f : V × Q → PG := fun x => ⟨x.1.1 * x.2.1.1, PG.mul_mem ((le_sup_left : V ≤ PG) x.1.2) ((le_sup_right : QG ≤ PG) ⟨x.2.1, x.2.2, rfl⟩)⟩
          have hf_inj : Function.Injective f := fun ⟨v₁, q₁⟩ ⟨v₂, q₂⟩ h => by
            have h1 : v₁.1 * q₁.1.1 = v₂.1 * q₂.1.1 := congr_arg Subtype.val h
            have h2 : v₂.1⁻¹ * v₁.1 = q₂.1.1 * q₁.1.1⁻¹ := by calc v₂.1⁻¹ * v₁.1 = v₂.1⁻¹ * (v₁.1 * q₁.1.1) * q₁.1.1⁻¹ := by group
              _ = v₂.1⁻¹ * (v₂.1 * q₂.1.1) * q₁.1.1⁻¹ := by rw [h1]
              _ = q₂.1.1 * q₁.1.1⁻¹ := by group
            have hm : v₂.1⁻¹ * v₁.1 ∈ V ⊓ H := ⟨V.mul_mem (V.inv_mem v₂.2) v₁.2, h2 ▸ H.mul_mem q₂.1.2 (H.inv_mem q₁.1.2)⟩
            rw [hdisj, Subgroup.mem_bot] at hm
            exact Prod.ext (Subtype.ext (eq_of_inv_mul_eq_one hm).symm) (Subtype.ext (Subtype.ext (eq_of_mul_inv_eq_one (h2.symm.trans hm)).symm))
          have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ => by
            rw [show PG = V ⊔ QG from rfl, ← SetLike.mem_coe, Subgroup.normal_mul V QG] at hx
            rcases hx with ⟨v, hv, _, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨(⟨v, hv⟩, ⟨q, hq⟩), rfl⟩
          rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_prod]
        rw [hPG_c, hG_card, Q.card_eq_multiplicity]
        obtain ⟨a, ha⟩ := hVp.exists_card_eq; unfold pPart
        rw [ha, Nat.factorization_mul (pow_ne_zero a hr.ne_zero) Nat.card_pos.ne', Finsupp.add_apply,
          Nat.Prime.factorization_pow hr, Finsupp.single_eq_same, pow_add]
      obtain ⟨P, hP_le⟩ := hPG_p.exists_le_sylow
      have hP_eq : (P : Subgroup G) = PG := (Subgroup.eq_of_le_of_card_ge hP_le (by rw [P.card_eq_multiplicity, hPG_ppart]; unfold pPart; exact le_rfl)).symm
      -- Show r^(d - 2) ≥ d + 1 for odd r ≥ 3 and d ≥ 4!
      have hpow_ge : d + 1 ≤ r ^ (d - 2) := by
        have hr3 : 3 ≤ r := by have := hr.two_le; omega
        have hind : ∀ k : ℕ, 4 ≤ k → k + 1 ≤ 3 ^ (k - 2) := fun k hk => by
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk4 : k = 3
            · subst hk4; decide
            · have hk4' : 4 ≤ k := by omega
              have h1 := ih hk4'
              have h2 : 3 ^ (k + 1 - 2) = 3 * 3 ^ (k - 2) := by rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ']
              omega
        exact (hind d hd_ge4).trans (Nat.pow_le_pow_left hr3 (d - 2))
      -- Every x ∈ P satisfies x ^ (r ^ (d - 2)) = 1!
      have hP_exp_le : Monoid.exponent P ≤ r ^ (d - 2) := by
        refine Nat.le_of_dvd (pow_pos hr.pos (d - 2)) (Monoid.exponent_dvd_of_forall_pow_eq_one fun x => ?_)
        have hx : x.1 ∈ V ⊔ QG := hP_eq.le x.2
        rw [← SetLike.mem_coe, Subgroup.normal_mul V QG] at hx
        rcases hx with ⟨v, hv, _, ⟨q, hq, rfl⟩, hxeq⟩
        apply Subtype.ext; change x.1 ^ (r ^ (d - 2)) = 1; rw [← hxeq]
        -- Let M := (ρ q).1; since q ∈ Q is an r-element, N := M - 1 is nilpotent ⇒ N^d = 0!
        let M := (ρ q).1
        let N := M - 1
        have hN_d : N ^ d = 0 := by
          obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow ⟨q, hq⟩
          have hN_nilp : N ^ (r ^ k) = 0 := by
            have hpow_add : ∀ t : ℕ, ∀ A : Matrix (Fin d) (Fin d) (ZMod r), (A - 1) ^ (r ^ t) = A ^ (r ^ t) - 1 := fun t => by
              induction t with
              | zero => intro A; simp
              | succ t ih =>
                intro A; rw [pow_succ, pow_mul, ih A]
                have h1 : ∀ B : Matrix (Fin d) (Fin d) (ZMod r), (B - 1) ^ r = B ^ r - 1 := fun B => by
                  have hcomm : Commute B (-1 : Matrix (Fin d) (Fin d) (ZMod r)) := Commute.neg_right (Commute.one_right _)
                  rw [sub_eq_add_neg, hcomm.add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Matrix.mul_one,
                    Nat.sub_self, pow_zero, Matrix.mul_one]
                  have hrg : Finset.range r = Finset.range ((r - 1) + 1) := congr_arg Finset.range (Nat.sub_add_cancel hr.one_le).symm
                  rw [hrg, Finset.sum_range_succ']
                  simp only [pow_zero, Matrix.one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Matrix.mul_one]
                  have hmid : ∑ j ∈ Finset.range (r - 1),
                      B ^ (j + 1) * (-1 : Matrix (Fin d) (Fin d) (ZMod r)) ^ (r - (j + 1)) *
                        ((r.choose (j + 1) : ℕ) : Matrix (Fin d) (Fin d) (ZMod r)) = 0 := by
                    refine Finset.sum_eq_zero fun j hj => ?_
                    have hdvd : r ∣ r.choose (j + 1) := prime_dvd_choose_split hr (Nat.succ_ne_zero j) (by have := Finset.mem_range.mp hj; omega)
                    have hcast : ((r.choose (j + 1) : ℕ) : Matrix (Fin d) (Fin d) (ZMod r)) = 0 := by
                      rcases hdvd with ⟨s, hs⟩; ext i₁ j₁; simp only [Matrix.natCast_apply, Matrix.zero_apply, Matrix.diagonal_apply]
                      split_ifs <;> simp [hs]
                    rw [hcast, mul_zero]
                  rw [hmid, zero_add, Odd.neg_one_pow (hr.odd_of_ne_two hr2), add_comm, sub_eq_add_neg]
                rw [h1, ← pow_mul]
            rw [hpow_add k M]
            have hM_pow : M ^ (r ^ k) = 1 := by
              have hcoe : ∀ t : ℕ, ((ρ q) ^ t).1 = M ^ t := fun t => by induction t with | zero => rfl | succ t ih => rw [pow_succ, pow_succ, Units.val_mul, ih]
              rw [← hcoe, ← map_pow, show q ^ (r ^ k) = 1 from by rw [← hk]; exact congr_arg Subtype.val (pow_orderOf_eq_one (⟨q, hq⟩ : Q)), map_one]; rfl
            rw [hM_pow, sub_self]
          -- Any nilpotent matrix N on 𝔽_r^d satisfies N^d = 0 (since ker(N^j) strictly ascends until stabilization)!
          have hker_stab : ∀ j : ℕ, LinearMap.ker (Matrix.mulVecLin (N ^ j)) = LinearMap.ker (Matrix.mulVecLin (N ^ (j + 1))) →
              ∀ m : ℕ, LinearMap.ker (Matrix.mulVecLin (N ^ (j + m))) = LinearMap.ker (Matrix.mulVecLin (N ^ j)) := fun j hj m => by
            induction m with
            | zero => simp
            | succ m ih =>
              apply le_antisymm
              · intro w hw
                have h1 : N.mulVec w ∈ LinearMap.ker (Matrix.mulVecLin (N ^ (j + m))) := by
                  change (N ^ (j + m)).mulVec (N.mulVec w) = 0
                  rw [Matrix.mulVec_mulVec, ← pow_succ]; exact hw
                rw [ih] at h1
                have h2 : w ∈ LinearMap.ker (Matrix.mulVecLin (N ^ (j + 1))) := by
                  change (N ^ (j + 1)).mulVec w = 0; rw [pow_succ, ← Matrix.mulVec_mulVec]; exact h1
                rwa [← hj] at h2
              · intro w hw; change (N ^ (j + (m + 1))).mulVec w = 0
                change (N ^ j).mulVec w = 0 at hw
                rw [show j + (m + 1) = (m + 1) + j by omega, pow_add, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
          have hker_d : LinearMap.ker (Matrix.mulVecLin (N ^ d)) = ⊤ := by
            by_cases hex : ∃ j ≤ d, LinearMap.ker (Matrix.mulVecLin (N ^ j)) = LinearMap.ker (Matrix.mulVecLin (N ^ (j + 1)))
            · rcases hex with ⟨j, hj_le, hj_eq⟩
              have htop_k : LinearMap.ker (Matrix.mulVecLin (N ^ (j + r ^ k))) = ⊤ := by
                ext w; simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
                change (N ^ (j + r ^ k)).mulVec w = 0; rw [pow_add, hN_nilp, Matrix.mul_zero, Matrix.zero_mulVec]
              have hj_top : LinearMap.ker (Matrix.mulVecLin (N ^ j)) = ⊤ := (hker_stab j hj_eq (r ^ k)).symm.trans htop_k
              have hsub : d = j + (d - j) := by omega
              have hst := hker_stab j hj_eq (d - j); rw [hj_top] at hst
              exact (congr_arg (fun n => LinearMap.ker (Matrix.mulVecLin (N ^ n))) hsub).trans hst
            · push Not at hex
              have hstrict : ∀ j ≤ d, j ≤ Module.finrank (ZMod r) (LinearMap.ker (Matrix.mulVecLin (N ^ j))) := fun j => by
                induction j with
                | zero => intro _; omega
                | succ j ih =>
                  intro hle
                  have hlt : LinearMap.ker (Matrix.mulVecLin (N ^ j)) < LinearMap.ker (Matrix.mulVecLin (N ^ (j + 1))) :=
                    lt_of_le_of_ne (fun w hw => by
                      change (N ^ j).mulVec w = 0 at hw
                      change (N ^ (j + 1)).mulVec w = 0; rw [pow_succ', ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]) (hex j (by omega))
                  have hfl := Submodule.finrank_lt_finrank_of_lt hlt
                  have := ih (by omega); omega
              exact Submodule.eq_top_of_finrank_eq (le_antisymm ((Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun]))
                (by rw [Module.finrank_fin_fun]; exact hstrict d le_rfl))
          ext i j; have hmem : Pi.single j (1 : ZMod r) ∈ LinearMap.ker (Matrix.mulVecLin (N ^ d)) := hker_d.symm ▸ trivial
          change (N ^ d).mulVec (Pi.single j 1) = 0 at hmem
          simpa [Matrix.mulVec_single] using congr_fun hmem i
        -- Compute (v * q)^E = (∑_{j=0}^{E-1} M^j · v) * q^E!
        set E := r ^ (d - 2)
        have hM_E : M ^ E = 1 := by
          have hpow_add : ∀ t : ℕ, (M - 1) ^ (r ^ t) = M ^ (r ^ t) - 1 := fun t => by
            induction t with
            | zero => simp
            | succ t ih =>
              rw [pow_succ, pow_mul, ih]
              have h1 : ∀ B : Matrix (Fin d) (Fin d) (ZMod r), (B - 1) ^ r = B ^ r - 1 := fun B => by
                have hcomm : Commute B (-1 : Matrix (Fin d) (Fin d) (ZMod r)) := Commute.neg_right (Commute.one_right _)
                rw [sub_eq_add_neg, hcomm.add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Matrix.mul_one,
                  Nat.sub_self, pow_zero, Matrix.mul_one]
                have hrg : Finset.range r = Finset.range ((r - 1) + 1) := congr_arg Finset.range (Nat.sub_add_cancel hr.one_le).symm
                rw [hrg, Finset.sum_range_succ']
                simp only [pow_zero, Matrix.one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Matrix.mul_one]
                have hmid : ∑ j ∈ Finset.range (r - 1),
                    B ^ (j + 1) * (-1 : Matrix (Fin d) (Fin d) (ZMod r)) ^ (r - (j + 1)) *
                      ((r.choose (j + 1) : ℕ) : Matrix (Fin d) (Fin d) (ZMod r)) = 0 := by
                  refine Finset.sum_eq_zero fun j hj => ?_
                  have hdvd : r ∣ r.choose (j + 1) := prime_dvd_choose_split hr (Nat.succ_ne_zero j) (by have := Finset.mem_range.mp hj; omega)
                  have hcast : ((r.choose (j + 1) : ℕ) : Matrix (Fin d) (Fin d) (ZMod r)) = 0 := by
                    rcases hdvd with ⟨s, hs⟩; ext i₁ j₁; simp only [Matrix.natCast_apply, Matrix.zero_apply, Matrix.diagonal_apply]
                    split_ifs <;> simp [hs]
                  rw [hcast, mul_zero]
                rw [hmid, zero_add, Odd.neg_one_pow (hr.odd_of_ne_two hr2), add_comm, sub_eq_add_neg]
              rw [h1, ← pow_mul]
          have hNE : N ^ E = 0 := by rw [show E = d + (E - d) by omega, pow_add, hN_d, zero_mul]
          have h1 := hpow_add (d - 2); change N ^ E = M ^ E - 1 at h1; rw [hNE] at h1
          exact (sub_eq_zero.mp h1.symm)
        have hqE : q ^ E = 1 := hρ_inj (Units.ext (by
          rw [map_pow, map_one]; have hcoe : ∀ t : ℕ, ((ρ q) ^ t).1 = M ^ t := fun t => by induction t with | zero => rfl | succ t ih => rw [pow_succ, pow_succ, Units.val_mul, ih]
          rw [hcoe E, hM_E]; rfl))
        have hsum_M : ∑ j ∈ Finset.range E, M ^ j = 0 := by
          -- In (ZMod r)[X], (X - 1) * (∑_{j < E} X^j) = X^E - 1 = (X - 1)^E ⇒ ∑_{j < E} X^j = (X - 1)^(E - 1)!
          let polyS : Polynomial (ZMod r) := ∑ j ∈ Finset.range E, Polynomial.X ^ j
          have hpoly_eq : polyS = (Polynomial.X - 1) ^ (E - 1) := by
            have hX_ne : (Polynomial.X - 1 : Polynomial (ZMod r)) ≠ 0 := fun h0 => by
              have := congr_arg (Polynomial.eval 0) h0; simp at this
            apply mul_left_cancel₀ hX_ne
            have hLHS : (Polynomial.X - 1) * polyS = Polynomial.X ^ E - 1 := by
              dsimp only [polyS]; rw [mul_comm]; exact geom_sum_mul Polynomial.X E
            have hRHS : (Polynomial.X - 1 : Polynomial (ZMod r)) * (Polynomial.X - 1 : Polynomial (ZMod r)) ^ (E - 1) = (Polynomial.X - 1 : Polynomial (ZMod r)) ^ E := by
              rw [← pow_succ', show E - 1 + 1 = E by omega]
            have hchar : (Polynomial.X - 1 : Polynomial (ZMod r)) ^ E = Polynomial.X ^ E - 1 := by
              have hind : ∀ t : ℕ, (Polynomial.X - 1 : Polynomial (ZMod r)) ^ (r ^ t) = Polynomial.X ^ (r ^ t) - 1 := fun t => by
                induction t with
                | zero => simp
                | succ t ih => rw [pow_succ, pow_mul, ih, sub_pow_char, one_pow, ← pow_mul]
              exact hind (d - 2)
            rw [hLHS, hRHS, hchar]
          have heval := congr_arg (Polynomial.aeval M) hpoly_eq
          simp only [polyS, map_sum, map_pow, Polynomial.aeval_X, map_sub, map_one] at heval
          rw [heval, show E - 1 = d + (E - 1 - d) by omega, pow_add, hN_d, zero_mul]
        have hpow_vq : ∀ n : ℕ, ∃ w : V, (v * q.1) ^ n = w.1 * q.1 ^ n ∧
            eV (Additive.ofMul w) = (∑ j ∈ Finset.range n, M ^ j).mulVec (eV (Additive.ofMul ⟨v, hv⟩)) := fun n => by
          induction n with
          | zero => exact ⟨1, by simp, by change eV 0 = _; simp⟩
          | succ n ih =>
            rcases ih with ⟨w, hw_eq, hw_eV⟩
            let wn : V := ⟨v * (q.1 * w.1 * q.1⁻¹), V.mul_mem hv (hVmin.1.conj_mem w.1 w.2 q.1)⟩
            refine ⟨wn, ?_, ?_⟩
            · rw [pow_succ', hw_eq]; dsimp only [wn]; rw [pow_succ']; group
            · have heq : Additive.ofMul wn = Additive.ofMul ⟨v, hv⟩ + hActV q (Additive.ofMul w) := rfl
              rw [heq, map_add, ← hρ_mulVec, hw_eV]
              change eV (Additive.ofMul ⟨v, hv⟩) + M.mulVec ((∑ i ∈ Finset.range n, M ^ i).mulVec (eV (Additive.ofMul ⟨v, hv⟩))) = _
              rw [Matrix.mulVec_mulVec, Finset.mul_sum, Finset.sum_range_succ']
              simp only [pow_zero, pow_succ', Matrix.add_mulVec, Matrix.one_mulVec, add_comm]
        rcases hpow_vq E with ⟨w, hw_eq, hw_eV⟩
        rw [hsum_M, Matrix.zero_mulVec] at hw_eV
        have hw1 : w = 1 := Additive.ofMul.injective (eV.injective (hw_eV.trans (map_zero eV).symm))
        change (v * q.1) ^ E = 1
        rw [hw_eq, hw1, OneMemClass.coe_one, one_mul, show q.1 ^ E = 1 from congr_arg Subtype.val hqE]
      -- Apply lem_2_3_centralizer_proved.2.2.2.1 to R = V!
      have hr_dvd_G : r ∣ Nat.card G := by rw [hG_card, hV_card]; exact dvd_mul_of_dvd_left (dvd_pow_self r (by omega)) _
      have hP_nc : ¬ IsCyclic P := fun hc => hVnc (isCyclic_of_injective_hom_sp hc
        ⟨⟨fun v => ⟨v.1, hP_eq.ge ((le_sup_left : V ≤ PG) v.2)⟩, rfl⟩, fun _ _ => rfl⟩ (fun a b h => Subtype.ext (congr_arg (fun z : P => z.1) h)))
      have hloc_r : HasLocalPropertyR G r := (lem_2_1_basics_proved.2.2.mp hR) r hr hr_dvd_G
      have h23 := (lem_2_3_centralizer_proved r hr P hP_nc hloc_r).2.2 V hVmin.1 hVp hVab
      have he0_le : Monoid.exponent V ≤ r := Nat.le_of_dvd hr.pos (Monoid.exponent_dvd_of_forall_pow_eq_one hVexp)
      have hstrict : Monoid.exponent V * Monoid.exponent P < Nat.card V := by
        calc Monoid.exponent V * Monoid.exponent P ≤ r * r ^ (d - 2) := Nat.mul_le_mul he0_le hP_exp_le
          _ = r ^ (d - 1) := by rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
          _ < r ^ d := Nat.pow_lt_pow_right hr.one_lt (by omega)
          _ = Nat.card V := hV_card.symm
      have hG_trans := (h23.2.1 hstrict).2
      intro u w hu hw
      let vu : V := Additive.toMul (eV.symm u); let vw : V := Additive.toMul (eV.symm w)
      have hvu_ne : vu.1 ≠ 1 := fun h1 => hu (eV.symm.injective ((Additive.toMul.injective (Subtype.ext h1)).trans (map_zero _).symm))
      have hvw_ne : vw.1 ≠ 1 := fun h1 => hw (eV.symm.injective ((Additive.toMul.injective (Subtype.ext h1)).trans (map_zero _).symm))
      obtain ⟨g, hg⟩ := hG_trans vu.1 vw.1 vu.2 vw.2 hvu_ne hvw_ne
      have hg_dec : g ∈ V ⊔ H := hsup.symm ▸ Subgroup.mem_top g
      rw [← SetLike.mem_coe, Subgroup.normal_mul V H] at hg_dec; rcases hg_dec with ⟨vg, hvg, hg', hhg', rfl⟩
      refine ⟨⟨hg', hhg'⟩, ?_⟩
      have hconj : hg' * vu.1 * hg'⁻¹ = vw.1 := by
        have h1 : hg' * vu.1 * hg'⁻¹ ∈ V := hVmin.1.conj_mem vu.1 vu.2 hg'
        have hc : vg * (hg' * vu.1 * hg'⁻¹) = (hg' * vu.1 * hg'⁻¹) * vg :=
          congr_arg Subtype.val ((IsMulCommutative.is_comm (M := V)).comm ⟨vg, hvg⟩ ⟨hg' * vu.1 * hg'⁻¹, h1⟩)
        calc hg' * vu.1 * hg'⁻¹ = vg * (hg' * vu.1 * hg'⁻¹) * vg⁻¹ := by rw [hc]; group
          _ = vg * hg' * vu.1 * (vg * hg')⁻¹ := by group
          _ = vw.1 := hg
      rw [show u = eV (Additive.ofMul vu) by simp [vu], hρ_mulVec]
      change eV (Additive.ofMul ⟨hg' * vu.1 * hg'⁻¹, _⟩) = w
      have : (⟨hg' * vu.1 * hg'⁻¹, hVmin.1.conj_mem vu.1 vu.2 hg'⟩ : V) = vw := Subtype.ext hconj
      rw [this]; simp [vw]
    -- Compute |H| ≤ 2 * p * (p^2 - 1), and embed H into SL(2, GaloisField p 2)!
    have hH_card_le : Nat.card H ≤ 2 * p * (p ^ 2 - 1) := by
      rcases hH_iso with ⟨⟨eSL⟩⟩ | ⟨⟨eTM⟩⟩
      · rw [Nat.card_congr eSL.toEquiv, card_SL2_zmod p]; nlinarith
      · -- |TwoMinusPGL2 p| ≤ 2 * p * (p^2 - 1) (index 2 over SL_2(p), or via PGL_2(p) × 2)!
        have hTM_card : Nat.card (TwoMinusPGL2 p) ≤ 2 * p * (p ^ 2 - 1) := by
          -- TwoMinusPGL2 p →* gl2ToPGL2Sq.range has kernel ≤ {±1} (size ≤ 2) and image ≃* PGL(2, ZMod p) (order p*(p^2 - 1))!
          let f : TwoMinusPGL2 p →* Subgroup.map (gl2ToPGL2Sq p) ⊤ :=
            { toFun := fun M => ⟨Matrix.SpecialLinearGroup.toPGL M.1, M.2⟩, map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
          have hker_le : Nat.card f.ker ≤ 2 := by
            have hchar2 : (2 : GaloisField p 2) ≠ 0 := fun h => by
              have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff (GaloisField p 2) p 2).mp (by simpa using h)); omega
            have hsub : ∀ x : f.ker, x.1.1 = 1 ∨ x.1.1 = -1 := fun x => by
              have hcent := Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff _).mp (congr_arg Subtype.val x.2))
              let E01 : Matrix.GeneralLinearGroup (Fin 2) (GaloisField p 2) :=
                ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]],
                  by ext r s; rcases fin2_cases_sp r with rfl | rfl <;> rcases fin2_cases_sp s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
                  by ext r s; rcases fin2_cases_sp r with rfl | rfl <;> rcases fin2_cases_sp s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
              let E10 : Matrix.GeneralLinearGroup (Fin 2) (GaloisField p 2) :=
                ⟨Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![1, 0], ![-1, 1]],
                  by ext r s; rcases fin2_cases_sp r with rfl | rfl <;> rcases fin2_cases_sp s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
                  by ext r s; rcases fin2_cases_sp r with rfl | rfl <;> rcases fin2_cases_sp s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
              have h1 := congr_arg Units.val (hcent E01); have h2 := congr_arg Units.val (hcent E10)
              have h10 : x.1.1.1 1 0 = 0 := by have := congr_fun (congr_fun h1 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
              have h01 : x.1.1.1 0 1 = 0 := by have := congr_fun (congr_fun h2 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
              have hdiag : x.1.1.1 0 0 = x.1.1.1 1 1 := by have := congr_fun (congr_fun h1 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; exact this.symm
              have hsq : x.1.1.1 0 0 ^ 2 = 1 := by have hd := x.1.1.2; rw [Matrix.det_fin_two, h01, h10, ← hdiag] at hd; linear_combination hd
              rcases sq_eq_one_iff.mp hsq with h00 | h00
              · left; apply Subtype.ext; ext r s; rcases fin2_cases_sp r with rfl | rfl <;> rcases fin2_cases_sp s with rfl | rfl <;> simp [h01, h10, ← hdiag, h00]
              · right; apply Subtype.ext; ext r s; rcases fin2_cases_sp r with rfl | rfl <;> rcases fin2_cases_sp s with rfl | rfl <;> simp [h01, h10, ← hdiag, h00]
            let g2 : f.ker → Fin 2 := fun x => if x.1.1 = 1 then 0 else 1
            have hg2_inj : Function.Injective g2 := fun a b hab => by
              rcases hsub a with ha | ha <;> rcases hsub b with hb | hb
              · exact Subtype.ext (Subtype.ext (ha.trans hb.symm))
              · exfalso; dsimp only [g2] at hab; rw [if_pos ha, if_neg (fun h => hchar2 (by have := congr_fun (congr_fun (congr_arg Subtype.val (hb.symm.trans h)) 0) 0; simp at this; linear_combination -this))] at hab; exact absurd hab (by decide)
              · exfalso; dsimp only [g2] at hab; rw [if_neg (fun h => hchar2 (by have := congr_fun (congr_fun (congr_arg Subtype.val (ha.symm.trans h)) 0) 0; simp at this; linear_combination -this)), if_pos hb] at hab; exact absurd hab (by decide)
              · exact Subtype.ext (Subtype.ext (ha.trans hb.symm))
            exact (Nat.card_le_card_of_injective g2 hg2_inj).trans (by rw [Nat.card_fin])
          have hmap_le : Nat.card (Subgroup.map (gl2ToPGL2Sq p) ⊤) ≤ p * (p ^ 2 - 1) := by
            have hker_le : Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) ≤ (gl2ToPGL2Sq p).ker := fun M hM => by
              obtain ⟨c, rfl⟩ := gl2_center_eq_scalar M hM
              exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_center_iff.mpr fun X => Units.ext (by
                ext r s; rcases fin2_cases_sp r with rfl | rfl <;> rcases fin2_cases_sp s with rfl | rfl <;>
                  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, RingHom.mapMatrix_apply, mul_comm]))
            rw [← MonoidHom.range_eq_map, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange (gl2ToPGL2Sq p)).toEquiv]
            have hsurj : Function.Surjective (QuotientGroup.map (Subgroup.center _) (gl2ToPGL2Sq p).ker (MonoidHom.id _) (by simpa using hker_le)) :=
              fun y => by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y; exact ⟨QuotientGroup.mk x, rfl⟩
            have hle := Nat.card_le_card_of_surjective _ hsurj
            change Nat.card _ ≤ Nat.card PGL(2, ZMod p) at hle
            rw [Nat.card_congr (pgl2ZModEquivGaloisField1 p).toEquiv, card_PGL2_field (GaloisField p 1), GaloisField.card p 1 (by decide), pow_one] at hle
            exact hle
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
          rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv] at h1
          have hrg_le : Nat.card f.range ≤ p * (p ^ 2 - 1) :=
            (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card f.range)).trans hmap_le
          rw [h1]; nlinarith
        rw [Nat.card_congr eTM.toEquiv]; exact hTM_card
    -- 6b. Case r = p: |H| ≤ 2p(p^2 - 1) < p^4 - 1 ≤ p^d - 1 = |V \ {0}|, contradicting transitivity!
    by_cases hrp : r = p
    · subst hrp
      let NZ := {v : Fin d → ZMod r // v ≠ 0}
      have hNZ_card : Nat.card NZ = r ^ d - 1 := by
        let _ : Fintype (Fin d → ZMod r) := inferInstance
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          Fintype.card_fun, Fintype.card_fin, ZMod.card]
      let e0 : Fin d → ZMod r := Pi.single ⟨0, by omega⟩ 1
      have he0_ne : e0 ≠ 0 := fun h => (one_ne_zero : (1 : ZMod r) ≠ 0) (by simpa [e0] using congr_fun h ⟨0, by omega⟩)
      let orb : H → NZ := fun h => ⟨(ρ h).1.mulVec e0, fun h0 => he0_ne (by
        have := congr_arg ((ρ h⁻¹).1.mulVec ·) h0
        rw [Matrix.mulVec_mulVec, show (ρ h⁻¹).1 * (ρ h).1 = 1 from congr_arg Units.val (show ρ h⁻¹ * ρ h = 1 by rw [← map_mul, inv_mul_cancel, map_one]),
          Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this)⟩
      have horb_surj : Function.Surjective orb := fun ⟨w, hw⟩ => by
        obtain ⟨h, hh⟩ := hH_trans e0 w he0_ne hw; exact ⟨h, Subtype.ext hh⟩
      have hle := Nat.card_le_card_of_surjective orb horb_surj
      rw [hNZ_card] at hle
      have hr4_le : r ^ 4 ≤ r ^ d := Nat.pow_le_pow_right hr.pos hd_ge4
      have hlt : 2 * r * (r ^ 2 - 1) < r ^ 4 - 1 := by
        have h25 : 25 ≤ r ^ 2 := by nlinarith [hp5]
        have h625 : 625 ≤ r ^ 4 := by
          have : r ^ 4 = (r ^ 2) ^ 2 := by ring
          nlinarith
        zify [show 1 ≤ r ^ 2 by omega, show 1 ≤ r ^ 4 by omega]
        have hfac : (r : ℤ) ^ 4 - 1 - 2 * (r : ℤ) * ((r : ℤ) ^ 2 - 1) = ((r : ℤ) ^ 2 - 1) * ((r : ℤ) - 1) ^ 2 := by ring
        have hpos : (0 : ℤ) < ((r : ℤ) ^ 2 - 1) * ((r : ℤ) - 1) ^ 2 := by
          have hr5 : (5 : ℤ) ≤ r := by exact_mod_cast hp5
          exact mul_pos (by nlinarith) (by nlinarith)
        linarith
      omega
    · -- 6c. Case r ≠ p: trace conjugation argument in SL(2, GaloisField p 2) forces r = 3!
      -- Embed H into SL(2, GaloisField p 2)!
      let K2 := GaloisField p 2
      have hEmb_SL2 : ∃ embH : H →* SL(2, K2), Function.Injective embH := by
        rcases hH_iso with ⟨⟨eSL⟩⟩ | ⟨⟨eTM⟩⟩
        · refine ⟨(Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) K2)).comp eSL.toMonoidHom, fun a b h => eSL.injective (Subtype.ext (by
            ext i j; apply (algebraMap (ZMod p) K2).injective
            exact congr_fun (congr_fun (congr_arg Subtype.val h) i) j))⟩
        · exact ⟨(TwoMinusPGL2 p).subtype.comp eTM.toMonoidHom, Subtype.val_injective.comp eTM.injective⟩
      obtain ⟨embH, hembH_inj⟩ := hEmb_SL2
      obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow r H))
      obtain ⟨hd_le_Q, htrans_Q⟩ := hStep3 Q
      obtain ⟨q0, hq0⟩ := (hQ_cyc_all Q).exists_generator
      have hq0_ord_ge : r ≤ orderOf q0 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hq0]
        exact Nat.le_of_dvd Nat.card_pos (by rw [Q.card_eq_multiplicity]; exact dvd_pow_self r (Nat.Prime.factorization_pos_of_dvd hr Nat.card_pos.ne' hrH).ne')
      -- Show for any n ∈ N_H(Q) and m with n * q0 * n⁻¹ = q0^m, (m : ZMod r) ∈ {1, -1} (via trace in SplittingField)!
      have hm_pm1 : ∀ (n : Subgroup.normalizer ((Q : Subgroup H) : Set H)) (m : ℕ),
          n.1.1 * q0.1.1 * n.1.1⁻¹ = q0.1.1 ^ m → (m : ZMod r) = 1 ∨ (m : ZMod r) = -1 := fun n m hnm => by
        have hconj_H : n.1 * q0.1 * n.1⁻¹ = q0.1 ^ m := Subtype.ext hnm
        set M : SL(2, K2) := embH q0.1
        set N_m : SL(2, K2) := embH n.1
        have hconj_M : N_m * M * N_m⁻¹ = M ^ m := by
          dsimp only [M, N_m]; rw [← map_inv, ← map_mul, ← map_mul, hconj_H, map_pow]
        have htr_eq : (M ^ m).1.trace = M.1.trace := by
          have h1 : (M ^ m).1 = N_m.1 * M.1 * N_m⁻¹.1 := congr_arg Subtype.val hconj_M.symm
          rw [h1, Matrix.trace_mul_cycle,
            show N_m⁻¹.1 * N_m.1 = 1 from congr_arg Subtype.val (inv_mul_cancel N_m), Matrix.one_mul]
        -- Over L := SplittingField (charpoly M.1), M.1 has roots lam, lam⁻¹ with lam^2 ≠ 1 (since r odd and r ∣ orderOf M)!
        let L := Polynomial.SplittingField (M.1.charpoly)
        let ιL : K2 →+* L := algebraMap K2 L
        have hsplits : (M.1.charpoly.map ιL).Splits := Polynomial.SplittingField.splits _
        have hdeg : (M.1.charpoly.map ιL).natDegree = 2 := by
          rw [Polynomial.natDegree_map_eq_of_injective ιL.injective, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        have hroots_card : (M.1.charpoly.map ιL).roots.card = 2 := (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm.trans hdeg
        obtain ⟨lam, hlam_mem⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (M.1.charpoly.map ιL).roots.card)
        have hlam_root : Polynomial.aeval lam M.1.charpoly = 0 := by
          have hne : M.1.charpoly.map ιL ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by rw [hdeg]; decide : 0 < (M.1.charpoly.map ιL).natDegree)
          have hr' := (Polynomial.mem_roots hne).mp hlam_mem
          rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hr'
        -- M.1.charpoly = X^2 - tr(M) X + 1, so lam^2 - ιL(tr M) * lam + 1 = 0!
        have hcp_eq : M.1.charpoly = Polynomial.X ^ 2 - Polynomial.C M.1.trace * Polynomial.X + 1 := by
          -- Direct computation of charpoly for 2×2 matrix of det 1!
          have hdet1 : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
          rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
          simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
            ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, map_add, map_mul, map_sub]
          have h1 : Polynomial.C (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0) = 1 := by rw [hdet1, map_one]
          simp only [map_sub, map_mul] at h1
          linear_combination h1
        have hlam_root' : Polynomial.aeval lam (Polynomial.X ^ 2 - Polynomial.C M.1.trace * Polynomial.X + 1) = 0 :=
          (congr_arg (Polynomial.aeval lam) hcp_eq).symm.trans hlam_root
        simp only [map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C] at hlam_root'
        have hlam_ne : lam ≠ 0 := fun h0 => by rw [h0] at hlam_root'; simp at hlam_root'
        have htr_lam : ιL M.1.trace = lam + lam⁻¹ := by
          apply mul_left_cancel₀ hlam_ne; rw [mul_add, mul_inv_cancel₀ hlam_ne]; linear_combination -hlam_root'
        -- Check lam^2 ≠ 1 (if lam^2 = 1, then tr M = ±2, so (M ∓ I)^2 = 0 ⇒ (M ∓ I) = 0 since p ∤ orderOf M, impossible since orderOf M ≥ r ≥ 3)!
        have hlam_sq_ne : lam ^ 2 ≠ 1 := fun hsq => by
          have hlam_pm : lam = 1 ∨ lam = -1 := sq_eq_one_iff.mp hsq
          have htr_pm : M.1.trace = 2 ∨ M.1.trace = -2 := by
            rcases hlam_pm with rfl | rfl
            · left; apply ιL.injective; rw [htr_lam, inv_one, map_ofNat]; ring
            · right; apply ιL.injective; rw [htr_lam, inv_neg, inv_one, map_neg, map_ofNat]; ring
          -- By Cayley-Hamilton, (M.1 - s • 1)^2 = 0 for s ∈ {1, -1}, hence M.1 = s • 1 since M^(r^k) = 1 and p ≠ r!
          obtain ⟨kQ, hkQ⟩ := Q.isPGroup'.exists_orderOf_eq_pow q0
          have hMrk : M.1 ^ (r ^ kQ) = 1 := by
            have hcoe : ∀ t : ℕ, (M ^ t).1 = M.1 ^ t := fun t => by induction t with | zero => rfl | succ t ih => rw [pow_succ, pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
            rw [← hcoe, show M ^ (r ^ kQ) = 1 by dsimp only [M]; rw [← map_pow, show q0.1 ^ (r ^ kQ) = 1 from by rw [← hkQ]; exact congr_arg Subtype.val (pow_orderOf_eq_one q0), map_one]]; rfl
          have hkill_s : ∀ s : K2, s ^ 2 = 1 → M.1.trace = 2 * s → False := fun s hs2 htrs => by
            have hCH : (M.1 - s • 1) * (M.1 - s • 1) = 0 := by
              have hdet1 : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
              have htr' : M.1 0 0 + M.1 1 1 = 2 * s := by simpa [Matrix.trace, Fin.sum_univ_two] using htrs
              ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two]
              · linear_combination -hdet1 + M.1 0 0 * htr' + hs2
              · linear_combination M.1 0 1 * htr'
              · linear_combination M.1 1 0 * htr'
              · linear_combination -hdet1 + M.1 1 1 * htr' + hs2
            -- (s • 1 + N_s)^n = s^n • 1 + n * s^(n-1) • N_s whenever N_s^2 = 0!
            set Ns := M.1 - s • 1
            have hpow_ns : ∀ n : ℕ, M.1 ^ n = (s ^ n) • 1 + ((n : K2) * s ^ (n - 1)) • Ns := fun n => by
              induction n with
              | zero => simp
              | succ n ih =>
                rw [pow_succ, ih, show M.1 = s • 1 + Ns by dsimp only [Ns]; abel]
                simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hCH, smul_zero, add_zero]
                rw [smul_smul, smul_smul, ← pow_succ', add_assoc, ← add_smul, Nat.cast_succ]
                congr 1; congr 1
                by_cases hn0 : n = 0
                · subst hn0; simp
                · rw [show n + 1 - 1 = n by omega, show s * ((n : K2) * s ^ (n - 1)) = (n : K2) * (s * s ^ (n - 1)) by ring,
                    ← pow_succ', show n - 1 + 1 = n by omega]; ring
            have h1 := hpow_ns (r ^ kQ)
            rw [hMrk] at h1
            have hsrk : s ^ (r ^ kQ) = s := by
              have hodd_rk : Odd (r ^ kQ) := (hr.odd_of_ne_two hr2).pow
              rcases hodd_rk with ⟨t, ht⟩; rw [ht, pow_succ, pow_mul, hs2, one_pow, one_mul]
            have hsrk1 : s ^ (r ^ kQ - 1) = 1 := by
              have hev : Even (r ^ kQ - 1) := by rcases (hr.odd_of_ne_two hr2).pow (n := kQ) with ⟨t, ht⟩; exact ⟨t, by omega⟩
              rcases hev with ⟨t, ht⟩; rw [ht, ← two_mul, pow_mul, hs2, one_pow]
            rw [hsrk, hsrk1, mul_one] at h1
            -- Also (1 - s) • 1 = r^kQ • Ns ⇒ squaring gives (1 - s)^2 = 0 ⇒ s = 1 ⇒ r^kQ • Ns = 0 ⇒ Ns = 0 (since p ≠ r)!
            have hdiff_sq : ((1 - s) • (1 : Matrix (Fin 2) (Fin 2) K2)) * ((1 - s) • 1) = 0 := by
              have h2 : (1 - s) • (1 : Matrix (Fin 2) (Fin 2) K2) = ((r ^ kQ : ℕ) : K2) • Ns := by
                rw [sub_smul, one_smul]; exact (eq_sub_of_add_eq' h1.symm).symm
              rw [h2, Matrix.smul_mul, Matrix.mul_smul, hCH, smul_zero, smul_zero]
            have hs1 : s = 1 := by
              have h00 := congr_fun (congr_fun hdiff_sq 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
              exact (sub_eq_zero.mp h00).symm
            rw [hs1, one_smul] at h1
            have hNs0 : ((r ^ kQ : ℕ) : K2) • Ns = 0 := by
              have := congr_arg (· - (1 : Matrix (Fin 2) (Fin 2) K2)) h1; simpa using this.symm
            have hrk_ne : ((r ^ kQ : ℕ) : K2) ≠ 0 := by
              intro h0
              have hd := (CharP.cast_eq_zero_iff K2 p (r ^ kQ)).mp h0
              exact hrp ((Nat.prime_dvd_prime_iff_eq hpF.out hr).mp (hpF.out.dvd_of_dvd_pow hd)).symm
            have hNs_zero : Ns = 0 := (smul_eq_zero.mp hNs0).resolve_left hrk_ne
            have hM1 : M.1 = 1 := sub_eq_zero.mp (by dsimp only [Ns] at hNs_zero; rw [hs1, one_smul] at hNs_zero; exact hNs_zero)
            have hq1 : q0 = 1 := Subtype.ext (hembH_inj (Subtype.ext hM1 |>.trans (map_one embH).symm))
            rw [hq1, orderOf_one] at hq0_ord_ge; have := hr.two_le; omega
          rcases htr_pm with h2 | hm2
          · exact hkill_s 1 (one_pow 2) (by rw [mul_one]; exact h2)
          · exact hkill_s (-1) (by ring) (by rw [mul_neg, mul_one]; exact hm2)
        -- Now compute ιL((M^m).1.trace) = lam^m + lam^(-m) by 2-term recurrence M^(k+2) = tr(M) M^(k+1) - M^k!
        have htr_pow : ∀ k : ℕ, ιL (M ^ k).1.trace = lam ^ k + (lam⁻¹) ^ k := fun k => by
          -- Strong induction on k (base k = 0: 2; k = 1: lam + lam⁻¹; step: M^(k+2) = tr(M)*M^(k+1) - M^k)!
          have hCH : M.1 * M.1 = M.1.trace • M.1 - 1 := by
            have hdet1 : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
            ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace] <;> first | linear_combination -hdet1 | ring
          have hrec : ∀ t : ℕ, (M ^ (t + 2)).1.trace = M.1.trace * (M ^ (t + 1)).1.trace - (M ^ t).1.trace := fun t => by
            have hmat : (M ^ (t + 2)).1 = M.1.trace • (M ^ (t + 1)).1 - (M ^ t).1 := by
              rw [show t + 2 = t + 1 + 1 by omega, pow_succ, pow_succ, Matrix.SpecialLinearGroup.coe_mul,
                Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, hCH, Matrix.mul_sub, Matrix.mul_smul,
                Matrix.mul_one, ← Matrix.SpecialLinearGroup.coe_mul, ← pow_succ]
            rw [hmat, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
          have h2 : ∀ t : ℕ, ιL (M ^ t).1.trace = lam ^ t + (lam⁻¹) ^ t ∧
              ιL (M ^ (t + 1)).1.trace = lam ^ (t + 1) + (lam⁻¹) ^ (t + 1) := fun t => by
            induction t with
            | zero =>
              refine ⟨by simp [Matrix.trace, Fin.sum_univ_two, map_ofNat, one_add_one_eq_two], by simpa [pow_one] using htr_lam⟩
            | succ t ih =>
              refine ⟨ih.2, ?_⟩
              rw [hrec t, map_sub, map_mul, htr_lam, ih.2, ih.1]
              have hinv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam_ne
              calc (lam + lam⁻¹) * (lam ^ (t + 1) + (lam⁻¹) ^ (t + 1)) - (lam ^ t + (lam⁻¹) ^ t)
                  = lam ^ (t + 2) + (lam⁻¹) ^ (t + 2) + (lam * lam⁻¹ - 1) * (lam ^ t + (lam⁻¹) ^ t) := by
                      simp only [pow_succ]; ring
                _ = lam ^ (t + 2) + (lam⁻¹) ^ (t + 2) := by rw [hinv, sub_self, zero_mul, add_zero]
          exact (h2 k).1
        have htr_m : lam ^ m + (lam⁻¹) ^ m = lam + lam⁻¹ := by
          rw [← htr_pow m, htr_eq, htr_lam]
        have hfac : (lam ^ m - lam) * (lam ^ m - lam⁻¹) = 0 := by
          have h1 := congr_arg (· * lam ^ m) htr_m
          rw [add_mul, show (lam⁻¹) ^ m * lam ^ m = 1 by rw [← mul_pow, inv_mul_cancel₀ hlam_ne, one_pow]] at h1
          have h2 : lam ^ m * lam ^ m = (lam + lam⁻¹) * lam ^ m - 1 := by linear_combination h1
          have h3 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam_ne
          linear_combination h2 + h3
        -- Show r ∣ orderOf (Units.mk0 lam hlam_ne) (in fact lam^(r^kQ) = 1 and lam^(r^(kQ-1)) ≠ 1? Even simpler: lam^r = 1 ⇒ M^r = 1, wait if lam has order d_l ∣ r^kQ and d_l ≠ 1, then r ∣ d_l!!)!
        have hlam_ne1 : lam ≠ 1 := fun h => hlam_sq_ne (by rw [h, one_pow])
        obtain ⟨kQ, hkQ⟩ := Q.isPGroup'.exists_orderOf_eq_pow q0
        have hlam_rk : lam ^ (r ^ kQ) = 1 := by
          have h1 := htr_pow (r ^ kQ)
          have hM1 : M ^ (r ^ kQ) = 1 := by
            dsimp only [M]; rw [← map_pow, show q0.1 ^ (r ^ kQ) = 1 from by rw [← hkQ]; exact congr_arg Subtype.val (pow_orderOf_eq_one q0), map_one]
          rw [hM1] at h1
          have htr1 : ιL (1 : SL(2, K2)).1.trace = 2 := by simp [Matrix.trace, Fin.sum_univ_two, map_ofNat]
          rw [htr1] at h1
          have h2 := congr_arg (· * lam ^ (r ^ kQ)) h1.symm
          rw [add_mul, show (lam⁻¹) ^ (r ^ kQ) * lam ^ (r ^ kQ) = 1 by rw [← mul_pow, inv_mul_cancel₀ hlam_ne, one_pow]] at h2
          have hsq : (lam ^ (r ^ kQ) - 1) ^ 2 = 0 := by linear_combination h2
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
        have hr_dvd_ord : r ∣ orderOf (Units.mk0 lam hlam_ne) := by
          have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hlam_rk) : (Units.mk0 lam hlam_ne) ^ (r ^ kQ) = 1)
          rcases (Nat.dvd_prime_pow hr).mp hdvd with ⟨s, _, hs⟩
          have hs_pos : 1 ≤ s := by
            by_contra h0; have : s = 0 := (by omega); rw [this, pow_zero] at hs
            exact hlam_ne1 (congr_arg Units.val (orderOf_eq_one_iff.mp hs))
          rw [hs]; exact dvd_pow_self r (by omega)
        rcases mul_eq_zero.mp hfac with hm1 | hmm1
        · left
          have h1 : lam ^ m = lam := sub_eq_zero.mp hm1
          have h2 : (Units.mk0 lam hlam_ne) ^ m = (Units.mk0 lam hlam_ne) ^ 1 := Units.ext (by rw [pow_one, Units.val_pow_eq_pow_val]; exact h1)
          have hmod := pow_eq_pow_iff_modEq.mp h2
          have hmod_r : m % r = 1 % r := Nat.ModEq.of_dvd hr_dvd_ord hmod
          rw [← ZMod.natCast_mod, hmod_r, ZMod.natCast_mod, Nat.cast_one]
        · right
          have h1 : lam ^ (m + 1) = 1 := by
            rw [pow_succ]; have := congr_arg (· * lam) (sub_eq_zero.mp hmm1)
            rwa [inv_mul_cancel₀ hlam_ne] at this
          have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact h1) : (Units.mk0 lam hlam_ne) ^ (m + 1) = 1)
          have hr_dvd : r ∣ m + 1 := dvd_trans hr_dvd_ord hdvd
          have h0 : ((m + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff (m + 1) r).mpr hr_dvd
          rw [Nat.cast_add, Nat.cast_one] at h0; exact eq_neg_of_add_eq_zero_left h0
      have hr3 : r = 3 := by
        by_contra hne3
        have hr5 : 5 ≤ r := by
          have := hr.two_le; have hne4 : r ≠ 4 := fun h => by subst h; exact absurd hr (by decide)
          omega
        have h2_ne0 : (2 : ZMod r) ≠ 0 := h2ne
        obtain ⟨n, m, hm_mod, hnm⟩ := htrans_Q q0 hq0 (Units.mk0 (2 : ZMod r) h2_ne0)
        rcases hm_pm1 n m hnm with h1 | hm1
        · rw [hm_mod, Units.val_mk0] at h1; exact one_ne_zero (by linear_combination h1 : (1 : ZMod r) = 0)
        · rw [hm_mod, Units.val_mk0] at hm1
          have h3 : ((3 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination hm1
          have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 r).mp h3); omega
      subst hr3
      -- 6d. Now r = 3, p ≥ 5 prime, d ≥ 4 even, d ≤ |Q| = pPart 3 |H|, H transitive on 𝔽_3^d \ {0}!
      -- First prove p ≤ 2 * d + 1 via eigenvalues of order-p element x ∈ SL_2(p) ≤ H!
      have hp_le : p ≤ 2 * d + 1 := by
        -- Pick x ∈ H of order p such that x is conjugate in H to x^(s^2) for every s ∈ (ZMod p)ˣ!
        have hex_x : ∃ x : H, orderOf x = p ∧ ∀ s : (ZMod p)ˣ, ∃ h : H, h * x * h⁻¹ = x ^ ((s ^ 2 : (ZMod p)ˣ).val.val) := by
          let ep1 : SL(2, ZMod p) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
          have hep_pow : ∀ k : ℕ, (ep1 ^ k).1 = Matrix.of ![![1, (k : ZMod p)], ![0, 1]] := fun k => by
            induction k with
            | zero => ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp
            | succ k ih => rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]; ext i j
                           rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
                             simp [ep1, Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring
          have hep_ord : orderOf ep1 = p := by
            have hp1 : ep1 ^ p = 1 := Subtype.ext (by rw [hep_pow p, ZMod.natCast_self]; ext i j; rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;> simp)
            have hne : ep1 ≠ 1 := fun h => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [ep1] using congr_fun (congr_fun (congr_arg Subtype.val h) 0) 1)
            exact orderOf_eq_prime hp1 hne
          have hep_conj : ∀ s : (ZMod p)ˣ, ∃ D : SL(2, ZMod p), D * ep1 * D⁻¹ = ep1 ^ ((s ^ 2 : (ZMod p)ˣ).val.val) := fun s => by
            let D : SL(2, ZMod p) := ⟨Matrix.diagonal ![(s : ZMod p), (s : ZMod p)⁻¹], by rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact mul_inv_cancel₀ s.ne_zero⟩
            have hs_ne : (s : ZMod p) ≠ 0 := s.ne_zero
            let Dinv : SL(2, ZMod p) := ⟨Matrix.diagonal ![(s : ZMod p)⁻¹, (s : ZMod p)], by rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact inv_mul_cancel₀ hs_ne⟩
            have hDi : D⁻¹ = Dinv :=
              inv_eq_of_mul_eq_one_left (Subtype.ext (by
                change Dinv.1 * D.1 = 1
                ext i j
                rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
                  (simp only [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.one_apply,
                    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte,
                    zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add];
                   try field_simp [hs_ne])))
            refine ⟨D, Subtype.ext (by
              rw [hDi, hep_pow, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
              change D.1 * ep1.1 * Dinv.1 = Matrix.of ![![1, (s : ZMod p) ^ 2], ![0, 1]]
              ext i j
              rcases fin2_cases_sp i with rfl | rfl <;> rcases fin2_cases_sp j with rfl | rfl <;>
                (simp only [D, Dinv, ep1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte,
                  zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul];
                 try (field_simp [hs_ne]; try ring)))⟩
          rcases hH_iso with ⟨⟨eSL⟩⟩ | ⟨⟨eTM⟩⟩
          · refine ⟨eSL.symm ep1, (orderOf_injective eSL.symm.toMonoidHom eSL.symm.injective ep1).trans hep_ord, fun s => ?_⟩
            obtain ⟨D, hD⟩ := hep_conj s
            exact ⟨eSL.symm D, by rw [← map_inv, ← map_mul, ← map_mul, hD, map_pow]⟩
          · let ιSL : SL(2, ZMod p) →* TwoMinusPGL2 p :=
              { toFun := fun A => ⟨Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) (GaloisField p 2)) A,
                  ⟨Matrix.SpecialLinearGroup.toGL A, Subgroup.mem_top _, congr_arg Matrix.ProjGenLinGroup.mk (Units.ext rfl)⟩⟩
                map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
            have hι_inj : Function.Injective ιSL := fun A B h => Subtype.ext (by
              ext i j; apply (algebraMap (ZMod p) (GaloisField p 2)).injective
              exact congr_fun (congr_fun (congr_arg (fun z : TwoMinusPGL2 p => z.1.1) h) i) j)
            refine ⟨eTM.symm (ιSL ep1), ((orderOf_injective eTM.symm.toMonoidHom eTM.symm.injective _).trans
              (orderOf_injective ιSL hι_inj ep1)).trans hep_ord, fun s => ?_⟩
            obtain ⟨D, hD⟩ := hep_conj s
            exact ⟨eTM.symm (ιSL D), by rw [← map_inv, ← map_mul, ← map_mul, ← map_inv ιSL, ← map_mul ιSL, ← map_mul ιSL, hD, map_pow, map_pow]⟩
        obtain ⟨x, hx_ord, hx_conj⟩ := hex_x
        -- Over L := SplittingField ((ρ x).1.charpoly), (ρ x).1 has a root ζ ≠ 1 of order p (since ρ x ≠ 1 and (ρ x)^p = 1, p ≠ 3)!
        let M := (ρ x).1
        let L := Polynomial.SplittingField M.charpoly
        let ιL : ZMod 3 →+* L := algebraMap (ZMod 3) L
        have hsplits : (M.charpoly.map ιL).Splits := Polynomial.SplittingField.splits _
        have hMp : M ^ p = 1 := by
          have hcoe : ∀ t : ℕ, ((ρ x) ^ t).1 = M ^ t := fun t => by induction t with | zero => rfl | succ t ih => rw [pow_succ, pow_succ, Units.val_mul, ih]
          rw [← hcoe, ← map_pow, ← hx_ord, pow_orderOf_eq_one, map_one]; rfl
        have hM_ne1 : M ≠ 1 := fun h => by
          have : x = 1 := hρ_inj (Units.ext (by change (ρ x).1 = (ρ 1).1; rw [map_one]; exact h))
          rw [this, orderOf_one] at hx_ord; exact hpF.out.ne_one hx_ord.symm
        -- Pick a root ζ ≠ 1 of M.charpoly.map ιL (cannot have all roots = 1 since M^p = 1 and char = 3 ≠ p)!
        have hex_ζ : ∃ ζ : L, ζ ≠ 1 ∧ ζ ∈ (M.charpoly.map ιL).roots := by
          by_contra hall; push Not at hall
          have hdeg : (M.charpoly.map ιL).natDegree = d := by
            rw [Polynomial.natDegree_map_eq_of_injective ιL.injective, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
          -- All roots of M.charpoly.map ιL are 1, so M.charpoly.map ιL = (X - 1)^d!
          have hmonic : (M.charpoly.map ιL).Monic := (Matrix.charpoly_monic M).map ιL
          have hprod := Polynomial.Splits.eq_prod_roots_of_monic hsplits hmonic
          have hroots_eq : (M.charpoly.map ιL).roots = Multiset.replicate d (1 : L) := by
            apply Multiset.eq_replicate.mpr
            exact ⟨(Polynomial.Splits.natDegree_eq_card_roots hsplits).symm.trans hdeg, fun a ha => by
              by_contra hne; exact hall a hne ha⟩
          rw [hroots_eq, Multiset.map_replicate, Multiset.prod_replicate] at hprod
          -- By Cayley-Hamilton over L, (ιL.mapMatrix M - 1)^d = 0!
          have hCH_L : (ιL.mapMatrix M - 1) ^ d = 0 := by
            have h1 := Matrix.aeval_self_charpoly (ιL.mapMatrix M)
            have hcp_map : (ιL.mapMatrix M).charpoly = M.charpoly.map ιL := Matrix.charpoly_map M ιL
            rw [hcp_map, hprod, map_pow, map_sub, Polynomial.aeval_X, map_one] at h1
            simpa only [map_one] using h1
          -- Yet M^p = 1 and p ≠ 3, so N := ιL.mapMatrix M - 1 satisfies (1 + N)^p = 1 with N nilpotent ⇒ N = 0!
          set ML := ιL.mapMatrix M; set NL := ML - 1
          have hML_p : ML ^ p = 1 := by rw [← map_pow, hMp, map_one]
          -- Prove by induction on k that if NL^k = 0 and (1 + NL)^p = 1 (p ≠ 3), then NL = 0!
          have hNL0 : ∀ k : ℕ, NL ^ k = 0 → NL = 0 := fun k => by
            induction k with
            | zero => intro h0; simp at h0; have := congr_fun (congr_fun h0 ⟨0, by omega⟩) ⟨0, by omega⟩; simp at this
            | succ k ih =>
              intro hk1
              -- If k = 0: NL = 0; if k ≥ 1: multiply (1 + NL)^p - 1 = p • NL + NL^2 * (...) = 0 by NL^(k-1) ⇒ p • NL^k = 0 ⇒ NL^k = 0!
              by_cases hk0 : k = 0
              · subst hk0; simpa using hk1
              · have hbin : ∑ j ∈ Finset.range p, NL ^ (j + 1) * ((p.choose (j + 1) : ℕ) : Matrix (Fin d) (Fin d) L) = 0 := by
                  have hcomm : Commute NL (1 : Matrix (Fin d) (Fin d) L) := Commute.one_right _
                  have h1 : (NL + 1) ^ p = 1 := by rw [show NL + 1 = ML by dsimp only [NL]; abel, hML_p]
                  rw [hcomm.add_pow, Finset.sum_range_succ'] at h1
                  simp only [pow_zero, Matrix.one_mul, Nat.choose_zero_right, Nat.cast_one, Matrix.mul_one, one_pow] at h1
                  have h2 := congr_arg (· - (1 : Matrix (Fin d) (Fin d) L)) h1
                  simpa using h2
                -- Multiply hbin on left by NL^(k - 1): all terms j ≥ 1 have NL^(k - 1 + j + 1) = NL^(k + 1) * ... = 0!
                have hmul0 := congr_arg (NL ^ (k - 1) * ·) hbin
                rw [Matrix.mul_zero, Finset.mul_sum] at hmul0
                have hrg : Finset.range p = Finset.range ((p - 1) + 1) := congr_arg Finset.range (Nat.sub_add_cancel hpF.out.one_le).symm
                rw [hrg, Finset.sum_range_succ'] at hmul0
                have htail0 : ∑ j ∈ Finset.range (p - 1),
                    NL ^ (k - 1) * (NL ^ (j + 1 + 1) * ((p.choose (j + 1 + 1) : ℕ) : Matrix (Fin d) (Fin d) L)) = 0 := by
                  refine Finset.sum_eq_zero fun j _ => ?_
                  rw [← Matrix.mul_assoc, ← pow_add, show k - 1 + (j + 1 + 1) = (k + 1) + j by omega, pow_add, hk1, zero_mul, zero_mul]
                rw [htail0, zero_add, Nat.choose_one_right, pow_one, ← Matrix.mul_assoc, ← pow_succ, show k - 1 + 1 = k by omega] at hmul0
                have hp_ne : (p : L) ≠ 0 := by
                  have h3p : (p : ZMod 3) ≠ 0 := fun h0 => by
                    have hd := (ZMod.natCast_eq_zero_iff p 3).mp h0
                    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hpF.out).mp hd; omega
                  intro h0; exact h3p (ιL.injective (by rw [map_natCast, map_zero]; exact h0))
                have hNk : NL ^ k = 0 := by
                  ext i j; have h0 := congr_fun (congr_fun hmul0 i) j
                  simp only [Matrix.mul_apply, Matrix.natCast_apply, Matrix.diagonal_apply, Matrix.zero_apply,
                    Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
                  exact (mul_eq_zero.mp h0).resolve_right hp_ne
                exact ih hNk
          have hNL_zero : NL = 0 := hNL0 d hCH_L
          apply hM_ne1; ext i j; apply ιL.injective
          have h0 := congr_fun (congr_fun hNL_zero i) j
          simp only [NL, ML, Matrix.sub_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply] at h0
          rw [sub_eq_zero.mp h0, Matrix.one_apply]; split_ifs <;> simp
        obtain ⟨ζ, hζ_ne1, hζ_root⟩ := hex_ζ
        -- ζ has order p (since M^p = 1 and ζ ≠ 1), and for EVERY square s^2 ∈ ((ZMod p)ˣ)^2, ζ^((s^2).val) is ALSO a root of M.charpoly.map ιL!
        have hζ_eig : ∃ v : Fin d → L, v ≠ 0 ∧ (ιL.mapMatrix M).mulVec v = ζ • v := by
          have hne : M.charpoly.map ιL ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by
            rw [Polynomial.natDegree_map_eq_of_injective ιL.injective, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega :
            0 < (M.charpoly.map ιL).natDegree)
          have hr' := (Polynomial.mem_roots hne).mp hζ_root
          rw [Polynomial.IsRoot.def, ← Matrix.charpoly_map M ιL, Matrix.eval_charpoly] at hr'
          -- det(ζ • 1 - ιL.mapMatrix M) = 0 ⇒ ∃ v ≠ 0 with (ζ • 1 - ιL.mapMatrix M) *ᵥ v = 0!
          have hdet0 : (Matrix.scalar (Fin d) ζ - ιL.mapMatrix M).det = 0 := by
            simpa [Matrix.charmatrix] using hr'
          obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
          refine ⟨v, hv_ne, ?_⟩
          rw [Matrix.sub_mulVec, sub_eq_zero] at hv0
          have hsc : (Matrix.scalar (Fin d) ζ).mulVec v = ζ • v := by
            ext i; simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
          exact hv0.symm.trans hsc
        obtain ⟨v_ζ, hvζ_ne, hvζ_eig⟩ := hζ_eig
        have hζ_pow_p : ζ ^ p = 1 := by
          have hpow : ∀ k : ℕ, ((ιL.mapMatrix M) ^ k).mulVec v_ζ = (ζ ^ k) • v_ζ := fun k => by
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hvζ_eig, smul_smul, ← pow_succ]
          have h1 := hpow p; rw [← map_pow, hMp, map_one, Matrix.one_mulVec] at h1
          have h0 : (ζ ^ p - 1) • v_ζ = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hvζ_ne)
        have hζ_ne0 : ζ ≠ 0 := fun h0 => by rw [h0, zero_pow hpF.out.ne_zero] at hζ_pow_p; exact zero_ne_one hζ_pow_p
        have hζ_ord : orderOf (Units.mk0 ζ hζ_ne0) = p := orderOf_eq_prime
          (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hζ_pow_p))
          (fun h => hζ_ne1 (congr_arg Units.val h))
        -- For every s ∈ (ZMod p)ˣ, ζ^((s^2).val) is an eigenvalue of M^((s^2).val) which is conjugate to M, hence a root of M.charpoly.map ιL!
        have hsq_root : ∀ s : (ZMod p)ˣ, ζ ^ ((s ^ 2 : (ZMod p)ˣ).val.val) ∈ (M.charpoly.map ιL).roots.toFinset := fun s => by
          obtain ⟨h, hh⟩ := hx_conj s
          set k := ((s ^ 2 : (ZMod p)ˣ).val.val)
          have hconj_M : (ρ h).1 * M * ((ρ h)⁻¹).1 = M ^ k := by
            have h1 : ρ h * ρ x * (ρ h)⁻¹ = (ρ x) ^ k := by rw [← map_inv, ← map_mul, ← map_mul, hh, map_pow]
            have hcoe : ∀ t : ℕ, ((ρ x) ^ t).1 = M ^ t := fun t => by induction t with | zero => rfl | succ t ih => rw [pow_succ, pow_succ, Units.val_mul, ih]
            simpa [hcoe k] using congr_arg Units.val h1
          have hpow_eig : ((ιL.mapMatrix M) ^ k).mulVec v_ζ = (ζ ^ k) • v_ζ := by
            have hpow : ∀ t : ℕ, ((ιL.mapMatrix M) ^ t).mulVec v_ζ = (ζ ^ t) • v_ζ := fun t => by
              induction t with | zero => simp | succ t ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hvζ_eig, smul_smul, ← pow_succ]
            exact hpow k
          -- Since M^k is conjugate to M, they have the SAME charpoly!
          have hcp_eq : (ιL.mapMatrix (M ^ k)).charpoly = M.charpoly.map ιL := by
            rw [← Matrix.charpoly_map M ιL]
            have h1 : ιL.mapMatrix (M ^ k) = (ιL.mapMatrix (ρ h).1) * (ιL.mapMatrix M) * (ιL.mapMatrix ((ρ h)⁻¹).1) := by
              rw [← hconj_M, map_mul, map_mul]
            rw [h1, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
              show ιL.mapMatrix ((ρ h)⁻¹).1 * ιL.mapMatrix (ρ h).1 = 1 by
                rw [← map_mul, show ((ρ h)⁻¹).1 * (ρ h).1 = 1 from congr_arg Units.val (inv_mul_cancel _), map_one],
              Matrix.one_mul]; rfl
          have hne : M.charpoly.map ιL ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by
            rw [Polynomial.natDegree_map_eq_of_injective ιL.injective, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega :
            0 < (M.charpoly.map ιL).natDegree)
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, ← hcp_eq, Matrix.eval_charpoly]
          apply Matrix.exists_mulVec_eq_zero_iff.mp
          refine ⟨v_ζ, hvζ_ne, ?_⟩
          rw [Matrix.sub_mulVec, show (Matrix.scalar (Fin d) (ζ ^ k)).mulVec v_ζ = (ζ ^ k) • v_ζ by
              ext i; simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply],
            map_pow, hpow_eig, sub_self]
        -- Number of distinct squares in (ZMod p)ˣ is (p - 1) / 2, and ζ^k is injective on ZMod p, so (p - 1) / 2 ≤ d!
        let Sq : Finset (ZMod p)ˣ := Finset.univ.image (fun s : (ZMod p)ˣ => s ^ 2)
        have hSq_card : (p - 1) / 2 ≤ Sq.card := by
          have hle : Fintype.card (ZMod p)ˣ ≤ 2 * Sq.card := by
            have h1 : (Finset.univ : Finset (ZMod p)ˣ) = Sq.biUnion (fun q => Finset.univ.filter (fun s : (ZMod p)ˣ => s ^ 2 = q)) := by ext s; simp [Sq]
            rw [← Finset.card_univ, h1]
            calc (Sq.biUnion _).card ≤ ∑ q ∈ Sq, (Finset.univ.filter (fun s : (ZMod p)ˣ => s ^ 2 = q)).card := Finset.card_biUnion_le
              _ ≤ ∑ _q ∈ Sq, 2 := Finset.sum_le_sum fun q _ => by
                  by_cases hne : (Finset.univ.filter (fun s : (ZMod p)ˣ => s ^ 2 = q)).Nonempty
                  · obtain ⟨s0, hs0⟩ := hne
                    have hsub : Finset.univ.filter (fun s : (ZMod p)ˣ => s ^ 2 = q) ⊆ {s0, -s0} := fun s hs => by
                      have hsq : (s : ZMod p) ^ 2 = (s0 : ZMod p) ^ 2 := by
                        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, (Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp hs0).2]
                      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
                      · simp [Units.ext h]
                      · simp [Units.ext (show (s : ZMod p) = ((-s0 : (ZMod p)ˣ) : ZMod p) by simpa using h)]
                    exact (Finset.card_le_card hsub).trans Finset.card_le_two
                  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
              _ = 2 * Sq.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          rw [ZMod.card_units] at hle; omega
        have himg_sub : Sq.image (fun q : (ZMod p)ˣ => ζ ^ q.val.val) ⊆ (M.charpoly.map ιL).roots.toFinset := by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
          rcases Finset.mem_image.mp hq with ⟨s, _, rfl⟩; exact hsq_root s
        have himg_inj : Set.InjOn (fun q : (ZMod p)ˣ => ζ ^ q.val.val) Sq := fun q₁ _ q₂ _ h => by
          have h1 : (Units.mk0 ζ hζ_ne0) ^ q₁.val.val = (Units.mk0 ζ hζ_ne0) ^ q₂.val.val := Units.ext (by
            simpa [Units.val_pow_eq_pow_val] using h)
          have hmod := pow_eq_pow_iff_modEq.mp h1
          rw [hζ_ord, Nat.ModEq, Nat.mod_eq_of_lt q₁.val.val_lt, Nat.mod_eq_of_lt q₂.val.val_lt] at hmod
          exact Units.ext (ZMod.val_injective p hmod)
        have hcard_le : (p - 1) / 2 ≤ d := by
          calc (p - 1) / 2 ≤ Sq.card := hSq_card
            _ = (Sq.image (fun q : (ZMod p)ˣ => ζ ^ q.val.val)).card := (Finset.card_image_of_injOn himg_inj).symm
            _ ≤ (M.charpoly.map ιL).roots.toFinset.card := Finset.card_le_card himg_sub
            _ ≤ (M.charpoly.map ιL).roots.card := Multiset.toFinset_card_le _
            _ ≤ (M.charpoly.map ιL).natDegree := Polynomial.card_roots' _
            _ = d := by rw [Polynomial.natDegree_map_eq_of_injective ιL.injective, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        rcases hpF.out.odd_of_ne_two (by omega) with ⟨t, ht⟩; omega
      -- Now close d = 4 (p ∈ {5, 7} ⇒ |Q| = 3 < 4 = d) and even d ≥ 6 (3^d - 1 ≤ |H| / |Q| ≤ 8d(2d+1), impossible)!
      have h3d_le_HdivQ : (3 ^ d - 1) * Nat.card Q ≤ Nat.card H := by
        -- Q fixes a nonzero vector v0 ∈ 𝔽_3^d \ {0}, and H is transitive on 𝔽_3^d \ {0} (size 3^d - 1)!
        letI : MulAction Q (Fin d → ZMod 3) :=
          { smul := fun q w => (ρ q.1).1.mulVec w
            one_smul := fun w => by change (ρ (1 : Q).1).1.mulVec w = w; rw [OneMemClass.coe_one, map_one]; exact Matrix.one_mulVec w
            mul_smul := fun q₁ q₂ w => by change (ρ (q₁ * q₂).1).1.mulVec w = (ρ q₁.1).1.mulVec ((ρ q₂.1).1.mulVec w); rw [Subgroup.coe_mul, map_mul, Units.val_mul, Matrix.mulVec_mulVec] }
        have h0_fix : (0 : Fin d → ZMod 3) ∈ MulAction.fixedPoints Q (Fin d → ZMod 3) := fun q => Matrix.mulVec_zero _
        have h3_dvd : 3 ∣ Nat.card (Fin d → ZMod 3) := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]; exact dvd_pow_self 3 (by omega)
        obtain ⟨v0, hv0_fix, hv0_ne⟩ := Q.isPGroup'.exists_fixed_point_of_prime_dvd_card_of_fixed_point (Fin d → ZMod 3) h3_dvd h0_fix
        let Stab : Subgroup H :=
          { carrier := {h | (ρ h).1.mulVec v0 = v0}
            one_mem' := by change (ρ 1).1.mulVec v0 = v0; rw [map_one]; exact Matrix.one_mulVec v0
            mul_mem' := fun {a b} ha hb => by change (ρ (a * b)).1.mulVec v0 = v0; rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hb, ha]
            inv_mem' := fun {a} ha => by
              have h1 := congr_arg ((ρ a⁻¹).1.mulVec ·) ha
              rw [Matrix.mulVec_mulVec, show (ρ a⁻¹).1 * (ρ a).1 = 1 from congr_arg Units.val (show ρ a⁻¹ * ρ a = 1 by rw [← map_mul, inv_mul_cancel, map_one]),
                Matrix.one_mulVec] at h1; exact h1.symm }
        have hQ_le_Stab : (Q : Subgroup H) ≤ Stab := fun q hq => hv0_fix ⟨q, hq⟩
        have hQ_le_card : Nat.card Q ≤ Nat.card Stab := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hQ_le_Stab)
        -- Bijection H ⧸ Stab ≃ {w : Fin d → ZMod 3 // w ≠ 0} (size 3^d - 1)!
        let NZ := {w : Fin d → ZMod 3 // w ≠ 0}
        have hNZ_card : Nat.card NZ = 3 ^ d - 1 := by
          let _ : Fintype (Fin d → ZMod 3) := inferInstance
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
            Fintype.card_fun, Fintype.card_fin, ZMod.card]
        have hidx_eq : Stab.index = 3 ^ d - 1 := by
          let f : H ⧸ Stab → NZ := Quotient.lift (fun h => ⟨(ρ h).1.mulVec v0, fun h0 => hv0_ne.symm (by
            have := congr_arg ((ρ h⁻¹).1.mulVec ·) h0
            rw [Matrix.mulVec_mulVec, show (ρ h⁻¹).1 * (ρ h).1 = 1 from congr_arg Units.val (show ρ h⁻¹ * ρ h = 1 by rw [← map_mul, inv_mul_cancel, map_one]),
              Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this)⟩) (fun h₁ h₂ hrel => Subtype.ext (by
            have hm : h₁⁻¹ * h₂ ∈ Stab := QuotientGroup.leftRel_apply.mp hrel
            have h1 : (ρ h₁⁻¹).1.mulVec ((ρ h₂).1.mulVec v0) = v0 := by
              rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul]; exact hm
            have h2 := congr_arg ((ρ h₁).1.mulVec ·) h1
            rw [Matrix.mulVec_mulVec, show (ρ h₁).1 * (ρ h₁⁻¹).1 = 1 from congr_arg Units.val (show ρ h₁ * ρ h₁⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one]),
              Matrix.one_mulVec] at h2; exact h2.symm))
          have hf_bij : Function.Bijective f := ⟨fun y₁ y₂ h => by
            obtain ⟨h₁, rfl⟩ := QuotientGroup.mk_surjective y₁; obtain ⟨h₂, rfl⟩ := QuotientGroup.mk_surjective y₂
            apply QuotientGroup.eq.mpr
            change (ρ (h₁⁻¹ * h₂)).1.mulVec v0 = v0
            rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, show (ρ h₂).1.mulVec v0 = (ρ h₁).1.mulVec v0 from (congr_arg Subtype.val h).symm,
              Matrix.mulVec_mulVec, show (ρ h₁⁻¹).1 * (ρ h₁).1 = 1 from congr_arg Units.val (show ρ h₁⁻¹ * ρ h₁ = 1 by rw [← map_mul, inv_mul_cancel, map_one]),
              Matrix.one_mulVec], fun ⟨w, hw⟩ => by
            obtain ⟨h, hh⟩ := hH_trans v0 w hv0_ne.symm hw
            exact ⟨QuotientGroup.mk h, Subtype.ext hh⟩⟩
          rw [← card_quotient_eq_index_sp, Nat.card_congr (Equiv.ofBijective f hf_bij), hNZ_card]
        have h1 := Subgroup.index_mul_card Stab
        rw [hidx_eq] at h1; rw [← h1]; exact Nat.mul_le_mul_left _ hQ_le_card
      by_cases hd4 : d = 4
      · subst hd4
        -- p ∈ {5, 7, 9} with p prime ⇒ p = 5 or p = 7; |Q| is a power of 3 with |Q| ≥ 4 ⇒ |Q| ≥ 9 ⇒ 80 * 9 = 720 ≤ |H| ≤ 672!
        have hp_cases : p = 5 ∨ p = 7 := by
          have hp_pr := hpF.out
          have hne6 : p ≠ 6 := fun h => by rw [h] at hp_pr; exact absurd hp_pr (by decide)
          have hne8 : p ≠ 8 := fun h => by rw [h] at hp_pr; exact absurd hp_pr (by decide)
          have hne9 : p ≠ 9 := fun h => by rw [h] at hp_pr; exact absurd hp_pr (by decide)
          omega
        obtain ⟨kQ, hkQ⟩ := Q.isPGroup'.exists_card_eq
        have hQ_ge9 : 9 ≤ Nat.card Q := by
          have hk2 : 2 ≤ kQ := by
            by_contra hlt; have : kQ = 0 ∨ kQ = 1 := by omega
            rcases this with rfl | rfl <;> (rw [hkQ] at hd_le_Q; norm_num at hd_le_Q)
          rw [hkQ]; exact le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)
        have hH_le_672 : Nat.card H ≤ 672 := by
          rcases hp_cases with rfl | rfl <;> norm_num at hH_card_le <;> omega
        have : 80 * 9 ≤ (3 ^ 4 - 1) * Nat.card Q := Nat.mul_le_mul_left 80 hQ_ge9
        omega
      · -- Even d ≥ 6: |Q| is a power of 3 (odd) ≥ d (even) ⇒ |Q| ≥ d + 1, so (3^d - 1)*(d + 1) ≤ |H| ≤ 2(2d+1)((2d+1)^2 - 1) = 8d(d+1)(2d+1)!
        have hd_ge6 : 6 ≤ d := by rcases hd_even with ⟨t, ht⟩; omega
        have hQ_ge_d1 : d + 1 ≤ Nat.card Q := by
          obtain ⟨kQ, hkQ⟩ := Q.isPGroup'.exists_card_eq
          have hQ_odd : Odd (Nat.card Q) := by rw [hkQ]; exact (by decide : Odd 3).pow
          have hne : Nat.card Q ≠ d := fun h => by
            rcases hd_even with ⟨s, hs⟩; rcases hQ_odd with ⟨u, hu⟩; omega
          omega
        have hbound1 : (3 ^ d - 1) * (d + 1) ≤ 8 * d * (d + 1) * (2 * d + 1) := by
          have h1 : (3 ^ d - 1) * (d + 1) ≤ (3 ^ d - 1) * Nat.card Q := Nat.mul_le_mul_left _ hQ_ge_d1
          have h2 : 2 * p * (p ^ 2 - 1) ≤ 2 * (2 * d + 1) * ((2 * d + 1) ^ 2 - 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp_le) (Nat.sub_le_sub_right (Nat.pow_le_pow_left hp_le 2) 1)
          have h3 : 2 * (2 * d + 1) * ((2 * d + 1) ^ 2 - 1) = 8 * d * (d + 1) * (2 * d + 1) := by
            zify [show 1 ≤ (2 * d + 1) ^ 2 by nlinarith]; ring
          omega
        have hbound2 : 3 ^ d - 1 ≤ 8 * d * (2 * d + 1) :=
          Nat.le_of_mul_le_mul_right (by linarith : (3 ^ d - 1) * (d + 1) ≤ (8 * d * (2 * d + 1)) * (d + 1)) (by omega)
        exact absurd hbound2 (not_le.mpr (pow3_gt_poly_sp d hd_ge6))

/-- **Proposition 5.6** (Exclusion of all other split minimal normal subgroups — Frattini
reduction; exact signature of `Rukolaine.Paper.prop_5_6_split_exclusion`). -/
theorem prop_5_6_split_exclusion_proved
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem)
    (hHer : HeringTransitiveTheorem) (hDick : DicksonPSL2Subgroups)
    (hBloom : BloomPSL3Maximal) (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) (hR : HasPropertyR G) :
    ((∃ (r : ℕ) (_ : r.Prime) (V K : Subgroup G),
        IsMinimalNormal V ∧ IsPGroup r V ∧ IsMulCommutative V ∧
        (∀ v : V, v ^ r = 1) ∧ V ⊓ K = ⊥ ∧ V ⊔ K = ⊤) →
      Nonempty (G ≃* F11SqSL2_5)) ∧
    (Nonempty (G ≃* F11SqSL2_5) ∨
      (solvableRadical G = frattini G ∧
        (solvableRadical G = ⊥ ∨ ∃ r : ℕ, r.Prime ∧ IsPGroup r (solvableRadical G)) ∧
        IsAlmostSimple (G ⧸ frattini G))) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Part (a) generalized to any nonsolvable Rukolaine group G'!
  have hPartA : ∀ (G' : Type) [Group G'] [Finite G'], ¬ Group.IsSolvable G' → HasPropertyR G' →
      (∃ (r : ℕ) (_ : r.Prime) (V K : Subgroup G'),
        IsMinimalNormal V ∧ IsPGroup r V ∧ IsMulCommutative V ∧
        (∀ v : V, v ^ r = 1) ∧ V ⊓ K = ⊥ ∧ V ⊔ K = ⊤) →
      Nonempty (G' ≃* F11SqSL2_5) := by
    intro G' _ _ hns' hR' hEx
    rcases hEx with ⟨r, hr, V, K, hVmin, hVp, hVab, hVexp, hdisj, hsup⟩
    haveI : Fact r.Prime := ⟨hr⟩
    haveI : V.Normal := hVmin.1
    have hF' : HasConditionF G' := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
      (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hR') q hq hdvd))
    -- 1. V is NOT cyclic (if |V| = r: odd r violates lem_5_1_rad_basics_12_proved.1; r = 2 gives G' ≃* K × C_2 violating lem_2_5_small_support_proved.2.2)!
    have hVnc : ¬ IsCyclic V := by
      intro hVcyc
      have hV_r : Nat.card V = r := by
        obtain ⟨g, hg⟩ := hVcyc.exists_generator
        have hd := orderOf_dvd_of_pow_eq_one (hVexp g)
        rw [orderOf_eq_card_of_forall_mem_zpowers hg] at hd
        rcases (Nat.dvd_prime hr).mp hd with h1 | hr_eq
        · exact absurd (Subgroup.card_eq_one.mp h1) hVmin.2.1
        · exact hr_eq
      by_cases hr2 : r = 2
      · subst hr2
        -- G' = V × K with V ≅ C_2, so G' maps onto C_2 and Syl_2(G') = C_2 × Syl_2(K) maps onto C_2^3!
        have hK_ns : ¬ Group.IsSolvable K := fun hKs => hns' (by
          have hV_solv : Group.IsSolvable V := isSolvable_of_comm_sp
          let eKV : K ≃* (G' ⧸ V) := MulEquiv.ofBijective ((QuotientGroup.mk' V).comp K.subtype) ⟨by
            rw [injective_iff_map_eq_one]; intro k hk; exact Subtype.ext (Subgroup.mem_bot.mp (hdisj ▸ ⟨(QuotientGroup.eq_one_iff k.1).mp hk, k.2⟩)),
            fun y => by obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
                        have hg : g ∈ V ⊔ K := hsup.symm ▸ Subgroup.mem_top g; rw [← SetLike.mem_coe, Subgroup.normal_mul V K] at hg
                        rcases hg with ⟨v, hv, k, hk, rfl⟩; refine ⟨⟨k, hk⟩, ?_⟩
                        change QuotientGroup.mk k = QuotientGroup.mk (v * k); rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff v).mpr hv, one_mul]⟩
          have hQ_solv : Group.IsSolvable (G' ⧸ V) := solvable_of_surjective eKV.surjective
          exact Group.isSolvable_of_ker_le_range (f := V.subtype) (g := QuotientGroup.mk' V) (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
        -- V is central in G' (normal of order 2), so K is normal of index 2 in G' and G' →* G' ⧸ K ≃* C_2 is surjective!
        have hV_cent : V ≤ Subgroup.center G' := by
          intro v hv; rw [Subgroup.mem_center_iff]; intro g
          by_cases hv1 : v = 1; · rw [hv1, mul_one, one_mul]
          · have hconj : g * v * g⁻¹ ∈ V := hVmin.1.conj_mem v hv g
            have hconj_ne : g * v * g⁻¹ ≠ 1 := fun h => hv1 (by calc v = g⁻¹ * (g * v * g⁻¹) * g := by group
              _ = 1 := by rw [h]; group)
            have hconj_eq : g * v * g⁻¹ = v := by
              let _ : Fintype V := Fintype.ofFinite V
              have hfc : Fintype.card V = 2 := by rw [← Nat.card_eq_fintype_card, hV_r]
              by_contra hne
              have h3 : ({(1 : V), ⟨v, hv⟩, ⟨g * v * g⁻¹, hconj⟩} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [Subtype.ext_iff, Ne.symm hne]
                · simp [Subtype.ext_iff, Ne.symm hv1, Ne.symm hconj_ne]
              have := Finset.card_le_univ ({(1 : V), ⟨v, hv⟩, ⟨g * v * g⁻¹, hconj⟩} : Finset V)
              rw [h3, hfc] at this; omega
            calc g * v = (g * v * g⁻¹) * g := by group
              _ = v * g := by rw [hconj_eq]
        have hK_norm : K.Normal := ⟨fun k hk g => by
          have hg : g ∈ V ⊔ K := hsup.symm ▸ Subgroup.mem_top g; rw [← SetLike.mem_coe, Subgroup.normal_mul V K] at hg
          rcases hg with ⟨v, hv, k', hk', rfl⟩
          have hc : v * (k' * k * k'⁻¹) = (k' * k * k'⁻¹) * v := (Subgroup.mem_center_iff.mp (hV_cent hv) _).symm
          have hconj : (v * k') * k * (v * k')⁻¹ = k' * k * k'⁻¹ := by
            calc (v * k') * k * (v * k')⁻¹ = (v * (k' * k * k'⁻¹)) * v⁻¹ := by group
              _ = k' * k * k'⁻¹ := by rw [hc]; group
          rw [hconj]; exact K.mul_mem (K.mul_mem hk' hk) (K.inv_mem hk')⟩
        haveI : K.Normal := hK_norm
        have hK_idx2 : K.index = 2 := by
          let eVK : V ≃* (G' ⧸ K) := MulEquiv.ofBijective ((QuotientGroup.mk' K).comp V.subtype) ⟨by
            rw [injective_iff_map_eq_one]; intro v hv; exact Subtype.ext (Subgroup.mem_bot.mp (hdisj ▸ ⟨v.2, (QuotientGroup.eq_one_iff v.1).mp hv⟩)),
            fun y => by obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
                        have hg : g ∈ V ⊔ K := hsup.symm ▸ Subgroup.mem_top g; rw [← SetLike.mem_coe, Subgroup.normal_mul V K] at hg
                        rcases hg with ⟨v, hv, k, hk, rfl⟩; refine ⟨⟨v, hv⟩, ?_⟩
                        change QuotientGroup.mk v = QuotientGroup.mk (v * k); rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff k).mpr hk, mul_one]⟩
          rw [← card_quotient_eq_index_sp, ← Nat.card_congr eVK.toEquiv, hV_r]
        -- Build φ : G' →* C_2 (ker K) and Sylow 2 P of G' with P ⧸ (V ∩ P) noncyclic ⇒ genRank 2 P ≥ 3!
        obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G'))
        have hP_nc : ¬ IsCyclic P := fun hc => hns' (burnside_solvable_of_cyclic_sylow2 hFT (Nat.card G') G' rfl fun P' => by
          obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G' P P'
          let eC : P ≃* (g • P : Sylow 2 G') :=
            { toFun := fun y => ⟨g * y.1 * g⁻¹, by rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨y.1, y.2, rfl⟩⟩
              invFun := fun y => ⟨g⁻¹ * y.1 * g, by
                have hmem : ∀ w : G', w ∈ ((g • P : Sylow 2 G') : Subgroup G') → g⁻¹ * w * g ∈ (P : Subgroup G') := fun w hw => by
                  rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hw
                  rcases hw with ⟨a, ha, hwa⟩
                  have heq : g⁻¹ * w * g = a := by rw [← hwa]; simp [MulAut.conj_apply, mul_assoc]
                  rw [heq]; exact ha
                exact hmem y.1 y.2⟩
              left_inv := fun _ => Subtype.ext (by group)
              right_inv := fun _ => Subtype.ext (by group)
              map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
          exact isCyclic_of_surjective eC.toMonoidHom eC.surjective)
        have h2_dvd : 2 ∣ Nat.card G' := dvd_trans (hV_r ▸ dvd_rfl) (Subgroup.card_subgroup_dvd_card V)
        have h25 := (lem_2_5_small_support_proved 2 Nat.prime_two P hP_nc ((lem_2_1_basics_proved.2.2.mp hR') 2 Nat.prime_two h2_dvd)).2.2
        have hV_le_P : V ≤ (P : Subgroup G') := hVp.le_sylow_of_normal P
        obtain ⟨v0, hv0_ord⟩ := exists_prime_orderOf_dvd_natCard 2 (by rw [hV_r])
        have hv0_sq : v0 ^ 2 = 1 := hv0_ord ▸ pow_orderOf_eq_one v0
        have hv0_ne1 : v0 ≠ 1 := fun h => by rw [h, orderOf_one] at hv0_ord; omega
        let fV2 : Multiplicative (ZMod 2) →* (G' ⧸ K) :=
          { toFun := fun t => (QuotientGroup.mk v0.1 : G' ⧸ K) ^ (Multiplicative.toAdd t).val
            map_one' := by simp
            map_mul' := fun a b => by
              rw [toAdd_mul, ZMod.val_add, ← pow_add]
              have h2 : (QuotientGroup.mk v0.1 : G' ⧸ K) ^ 2 = 1 := by
                rw [← QuotientGroup.mk_pow, show v0.1 ^ 2 = 1 from congr_arg Subtype.val hv0_sq, QuotientGroup.mk_one]
              have hm := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) 2
              conv_rhs => rw [← hm, pow_add, pow_mul, h2, one_pow, one_mul] }
        let eV2 : Multiplicative (ZMod 2) ≃* (G' ⧸ K) := MulEquiv.ofBijective fV2
          (by
            let _ : Fintype (G' ⧸ K) := Fintype.ofFinite _
            refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
              rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_quotient_eq_index_sp, hK_idx2,
                Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]⟩
            rw [injective_iff_map_eq_one]; intro t ht
            have hne : (QuotientGroup.mk v0.1 : G' ⧸ K) ≠ 1 := fun h => hv0_ne1 (Subtype.ext (Subgroup.mem_bot.mp (hdisj ▸ ⟨v0.2, (QuotientGroup.eq_one_iff v0.1).mp h⟩)))
            have h2 : (QuotientGroup.mk v0.1 : G' ⧸ K) ^ 2 = 1 := by
              rw [← QuotientGroup.mk_pow, show v0.1 ^ 2 = 1 from congr_arg Subtype.val hv0_sq, QuotientGroup.mk_one]
            have hd := orderOf_dvd_of_pow_eq_one ht; rw [orderOf_eq_prime h2 hne] at hd
            exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hd (Multiplicative.toAdd t).val_lt)))
        let φ : G' →* Multiplicative (ZMod 2) := eV2.symm.toMonoidHom.comp (QuotientGroup.mk' K)
        have hφ_surj : Function.Surjective φ := eV2.symm.surjective.comp (QuotientGroup.mk'_surjective K)
        have hgen2 : genRank 2 P = 2 := (h25 ⟨φ, hφ_surj⟩).2
        -- Yet P ⧸ (V ∩ P) ≃* Sylow 2 of K is noncyclic, so P maps onto C_2^2 × C_2 ≃* C_2^3 ⇒ 3 ≤ genRank 2 P!
        let VP : Subgroup P := V.subgroupOf P
        haveI : VP.Normal := Subgroup.Normal.comap inferInstance (P : Subgroup G').subtype
        have hPV_nc : ¬ IsCyclic (P ⧸ VP) := by
          intro hcyc
          let fPK : (P ⧸ VP) →* (G' ⧸ V) := QuotientGroup.lift VP ((QuotientGroup.mk' V).comp (P : Subgroup G').subtype)
            (fun y hy => (QuotientGroup.eq_one_iff y.1).mpr hy)
          have hf_inj : Function.Injective fPK := by
            rw [injective_iff_map_eq_one]; intro y hy; obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective y
            exact (QuotientGroup.eq_one_iff p).mpr ((QuotientGroup.eq_one_iff p.1).mp hy)
          have hf_card : Nat.card fPK.range = pPart 2 (Nat.card (G' ⧸ V)) := by
            have h1 : Nat.card fPK.range = Nat.card (P ⧸ VP) :=
              (Nat.card_congr (MulEquiv.ofBijective fPK.rangeRestrict ⟨fun a b h => hf_inj (congr_arg Subtype.val h), fPK.rangeRestrict_surjective⟩).toEquiv).symm
            have hVP_c : Nat.card VP = 2 :=
              (Nat.card_congr ({ toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun v => ⟨⟨v.1, hV_le_P v.2⟩, v.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl } : VP ≃ V)).trans hV_r
            have hP_p := Subgroup.card_eq_card_quotient_mul_card_subgroup VP
            have hG_p := Subgroup.card_eq_card_quotient_mul_card_subgroup V
            rw [← h1, P.card_eq_multiplicity, hVP_c] at hP_p; rw [hV_r] at hG_p
            have hpp : pPart 2 (Nat.card G') = pPart 2 (Nat.card (G' ⧸ V)) * 2 := by
              unfold pPart; rw [hG_p, Nat.factorization_mul Nat.card_pos.ne' (by decide), Finsupp.add_apply,
                Nat.Prime.factorization_self Nat.prime_two, pow_succ]
            unfold pPart at hpp; rw [hpp] at hP_p; exact Nat.eq_of_mul_eq_mul_right (by decide) hP_p.symm
          obtain ⟨SyQ, hSyQ⟩ := ((P.isPGroup'.to_quotient VP).of_surjective _ fPK.rangeRestrict_surjective).exists_le_sylow
          have hSyQ_eq : (SyQ : Subgroup (G' ⧸ V)) = fPK.range :=
            (Subgroup.eq_of_le_of_card_ge hSyQ (by rw [SyQ.card_eq_multiplicity, hf_card]; unfold pPart; exact le_rfl)).symm
          have hSyQ_cyc : IsCyclic SyQ := isCyclic_of_surjective ((MulEquiv.ofBijective fPK.rangeRestrict
            ⟨fun a b h => hf_inj (congr_arg Subtype.val h), fPK.rangeRestrict_surjective⟩).trans (MulEquiv.subgroupCongr hSyQ_eq.symm)).toMonoidHom
            ((MulEquiv.ofBijective fPK.rangeRestrict ⟨fun a b h => hf_inj (congr_arg Subtype.val h), fPK.rangeRestrict_surjective⟩).trans (MulEquiv.subgroupCongr hSyQ_eq.symm)).surjective
          have hQ_solv : Group.IsSolvable (G' ⧸ V) := burnside_solvable_of_cyclic_sylow2 hFT (Nat.card (G' ⧸ V)) (G' ⧸ V) rfl fun SyQ' => by
            obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (G' ⧸ V) SyQ SyQ'
            let eC : SyQ ≃* (g • SyQ : Sylow 2 (G' ⧸ V)) :=
              { toFun := fun y => ⟨g * y.1 * g⁻¹, by rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨y.1, y.2, rfl⟩⟩
                invFun := fun y => ⟨g⁻¹ * y.1 * g, by
                  have hmem : ∀ w : G' ⧸ V, w ∈ ((g • SyQ : Sylow 2 (G' ⧸ V)) : Subgroup (G' ⧸ V)) → g⁻¹ * w * g ∈ (SyQ : Subgroup (G' ⧸ V)) := fun w hw => by
                    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hw
                    rcases hw with ⟨a, ha, hwa⟩
                    have heq : g⁻¹ * w * g = a := by rw [← hwa]; simp [MulAut.conj_apply, mul_assoc]
                    rw [heq]; exact ha
                  exact hmem y.1 y.2⟩
                left_inv := fun _ => Subtype.ext (by group)
                right_inv := fun _ => Subtype.ext (by group)
                map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
            exact isCyclic_of_surjective eC.toMonoidHom eC.surjective
          let eKV : K ≃* (G' ⧸ V) := MulEquiv.ofBijective ((QuotientGroup.mk' V).comp K.subtype) ⟨by
            rw [injective_iff_map_eq_one]; intro k hk; exact Subtype.ext (Subgroup.mem_bot.mp (hdisj ▸ ⟨(QuotientGroup.eq_one_iff k.1).mp hk, k.2⟩)),
            fun y => by obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
                        have hg : g ∈ V ⊔ K := hsup.symm ▸ Subgroup.mem_top g; rw [← SetLike.mem_coe, Subgroup.normal_mul V K] at hg
                        rcases hg with ⟨v, hv, k, hk, rfl⟩; refine ⟨⟨k, hk⟩, ?_⟩
                        change QuotientGroup.mk k = QuotientGroup.mk (v * k); rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff v).mpr hv, one_mul]⟩
          exact hK_ns (Group.isSolvable_of_surjective (f := eKV.symm.toMonoidHom) eKV.symm.surjective)
        -- Use P ⧸ VP noncyclic ⇒ ∃ ρ0 : P ⧸ VP →* C_2^2 surjective, combine with φ|_P to get P →* C_2^3 surjective!
        -- Build ρ0 directly via two distinct maximal subgroups of P ⧸ VP (or reuse our helper)!
        -- Wait: we can define `exists_surj_c2sq_of_noncyclic_2group`? It was private in Section5Central; let's check P ⧸ VP has ≥ 2 maximal subgroups directly!
        have h3_le : 3 ≤ genRank 2 P := by
          -- Directly: P ⧸ (P ∩ K) ≃* C_2 (via φ) and (P ∩ K) ∈ Syl_2(K) is noncyclic!
          -- In fact, P ≃* V × (P ∩ K) (since V ≤ Z(G')), so frattini P = frattini (P ∩ K) and P ⧸ frattini P ≃* C_2 × ((P ∩ K) ⧸ frattini (P ∩ K))!
          -- Even simpler: P ∩ K is a noncyclic 2-group, so P ∩ K has at least two distinct maximal subgroups M1, M2 (index 2)!
          -- Then V ⊔ M1, V ⊔ M2, and P ∩ K are 3 index-2 maximal subgroups of P whose intersection has index 8 in P!
          let PK : Subgroup P := K.subgroupOf P
          haveI : PK.Normal := Subgroup.Normal.comap hK_norm (P : Subgroup G').subtype
          have hPK_nc : ¬ IsCyclic PK := fun hc => hPV_nc (by
            let f : PK →* (P ⧸ VP) := (QuotientGroup.mk' VP).comp PK.subtype
            have hf_inj : Function.Injective f := by
              rw [injective_iff_map_eq_one]; intro x hx
              have hxV : x.1.1 ∈ V := (QuotientGroup.eq_one_iff x.1).mp hx
              exact Subtype.ext (Subtype.ext (Subgroup.mem_bot.mp (hdisj ▸ ⟨hxV, x.2⟩)))
            have hf_surj : Function.Surjective f := fun y => by
              obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective y
              have hp : p.1 ∈ V ⊔ K := hsup.symm ▸ Subgroup.mem_top p.1; rw [← SetLike.mem_coe, Subgroup.normal_mul V K] at hp
              rcases hp with ⟨v, hv, k, hk, hpk⟩
              have hkP : k ∈ (P : Subgroup G') := by
                have : k = v⁻¹ * p.1 := by rw [← hpk]; group
                rw [this]; exact (P : Subgroup G').mul_mem ((P : Subgroup G').inv_mem (hV_le_P hv)) p.2
              refine ⟨⟨⟨k, hkP⟩, hk⟩, ?_⟩
              apply QuotientGroup.eq.mpr
              change (⟨k, hkP⟩ : P)⁻¹ * p ∈ VP; change k⁻¹ * p.1 ∈ V
              have : k⁻¹ * p.1 = v := by
                have hc := Subgroup.mem_center_iff.mp (hV_cent hv) k
                calc k⁻¹ * p.1 = k⁻¹ * (v * k) := by rw [← hpk]
                  _ = k⁻¹ * (k * v) := by rw [← hc]
                  _ = v := by group
              rw [this]; exact hv
            exact isCyclic_of_surjective f hf_surj)
          -- Pick 2 distinct maximal subgroups M1, M2 of the noncyclic 2-group PK (each normal of index 2 in PK)!
          have hPK2 : IsPGroup 2 PK := P.isPGroup'.of_injective PK.subtype Subtype.val_injective
          have hmax_PK : ∀ M : Subgroup PK, IsCoatom M → M.Normal ∧ M.index = 2 := fun M hM => by
            haveI : Group.IsNilpotent PK := hPK2.isNilpotent
            have hnc_c : NormalizerCondition PK := Group.normalizerCondition_of_isNilpotent
            have hnorm_top : Subgroup.normalizer (M : Set PK) = ⊤ := hM.2 _ (hnc_c M hM.1.lt_top)
            have hMn : M.Normal := Subgroup.normalizer_eq_top_iff.mp hnorm_top
            haveI : M.Normal := hMn
            obtain ⟨k, hk⟩ := (hPK2.to_quotient M).exists_card_eq
            have hk1 : k = 1 := by
              by_contra hne; have hk2 : 2 ≤ k := by
                have : k ≠ 0 := fun h0 => by rw [h0, pow_zero] at hk; exact hM.1 (Subgroup.index_eq_one.mp hk)
                omega
              obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_natCard 2 (by rw [hk]; exact dvd_pow_self 2 (by omega))
              let L := (Subgroup.zpowers y).comap (QuotientGroup.mk' M)
              have hML : M < L := lt_of_le_of_ne (fun x hx => by change QuotientGroup.mk x ∈ Subgroup.zpowers y; rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact Subgroup.one_mem _)
                (fun heq => by obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective y
                               have hgM : g ∈ M := heq ▸ (by change QuotientGroup.mk g ∈ Subgroup.zpowers y; rw [hg]; exact Subgroup.mem_zpowers y)
                               rw [← hg, (QuotientGroup.eq_one_iff g).mpr hgM, orderOf_one] at hy; omega)
              have hLtop : L = ⊤ := hM.2 L hML
              have hzp : Subgroup.zpowers y = ⊤ := eq_top_iff.mpr fun z _ => by
                obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
                have hgL : g ∈ L := hLtop.symm ▸ Subgroup.mem_top g
                exact hgL
              have hc := Nat.card_zpowers y; rw [hy, hzp, Subgroup.card_top, hk] at hc
              have : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2); omega
            exact ⟨hMn, by rw [← card_quotient_eq_index_sp, hk, hk1, pow_one]⟩
          have hex_M12 : ∃ M1 M2 : Subgroup PK, IsCoatom M1 ∧ IsCoatom M2 ∧ M1 ≠ M2 := by
            let _ : Fintype (Subgroup PK) := Fintype.ofFinite _
            have hnt : Nontrivial PK := by by_contra h; rw [not_nontrivial_iff_subsingleton] at h; exact hPK_nc isCyclic_of_subsingleton
            let Props := Finset.univ.filter (fun H : Subgroup PK => H ≠ ⊤)
            obtain ⟨M1, hM1_in, hM1_max⟩ := Props.exists_maximal ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_ne_top⟩⟩
            have hM1 : IsCoatom M1 := ⟨(Finset.mem_filter.mp hM1_in).2, fun L hlt => by
              by_contra hL; exact hlt.not_ge (hM1_max (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩) hlt.le)⟩
            by_contra hall; push Not at hall
            obtain ⟨x, hx⟩ : ∃ x : PK, x ∉ M1 := by by_contra h; push Not at h; exact hM1.1 (eq_top_iff.mpr fun g _ => h g)
            have htop : Subgroup.zpowers x = ⊤ := by
              by_contra hne
              let S := Finset.univ.filter (fun H : Subgroup PK => Subgroup.zpowers x ≤ H ∧ H ≠ ⊤)
              obtain ⟨M2, hM2_in, hM2_max⟩ := S.exists_maximal ⟨Subgroup.zpowers x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hne⟩⟩
              have hM2_m := Finset.mem_filter.mp hM2_in
              have hM2 : IsCoatom M2 := ⟨hM2_m.2.2, fun L hlt => by
                by_contra hL; exact hlt.not_ge (hM2_max (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM2_m.2.1.trans hlt.le, hL⟩) hlt.le)⟩
              exact hx (hall M1 M2 hM1 hM2 ▸ hM2_m.2.1 (Subgroup.mem_zpowers x))
            exact hPK_nc ⟨x, fun g => by show g ∈ Subgroup.zpowers x; rw [htop]; exact Subgroup.mem_top g⟩
          obtain ⟨M1, M2, hM1, hM2, hM12_ne⟩ := hex_M12
          obtain ⟨hM1_n, hM1_idx⟩ := hmax_PK M1 hM1; obtain ⟨hM2_n, hM2_idx⟩ := hmax_PK M2 hM2
          -- Lift M1, M2 to maximal subgroups N1 := VP ⊔ M1, N2 := VP ⊔ M2 of P (index 2 each!), plus PK (index 2 in P)!
          -- Their intersection N1 ⊓ N2 ⊓ PK = M1 ⊓ M2 has index 8 in P, and frattini P ≤ N1 ⊓ N2 ⊓ PK!
          let N1 : Subgroup P := VP ⊔ M1.map PK.subtype
          let N2 : Subgroup P := VP ⊔ M2.map PK.subtype
          have hN_idx2 : ∀ (M : Subgroup PK), M.index = 2 → (VP ⊔ M.map PK.subtype).index = 2 := fun M hMidx => by
            -- P ≃* VP × PK (direct product), so |VP ⊔ M| = 2 * |M| = |P| / 2!
            have hP_c : Nat.card P = 2 * Nat.card PK := by
              have h1 := Subgroup.index_mul_card PK
              have hPK_idx : PK.index = 2 := by
                have hφP_surj : Function.Surjective (φ.comp (P : Subgroup G').subtype) := fun y => by
                  have h01 : Multiplicative.toAdd y = 0 ∨ Multiplicative.toAdd y = 1 := by
                    have hlt := (Multiplicative.toAdd y).val_lt
                    rcases (show (Multiplicative.toAdd y).val = 0 ∨ (Multiplicative.toAdd y).val = 1 by omega) with h0 | h1
                    · exact Or.inl ((ZMod.val_eq_zero _).mp h0)
                    · exact Or.inr (ZMod.val_injective 2 (h1.trans (ZMod.val_one 2).symm))
                  rcases h01 with h0 | h1'
                  · exact ⟨1, by rw [map_one]; exact Multiplicative.toAdd.injective (by rw [toAdd_one, h0])⟩
                  · refine ⟨⟨v0.1, hV_le_P v0.2⟩, Multiplicative.toAdd.injective ?_⟩
                    rw [h1']; have hne : φ v0.1 ≠ 1 := fun h => by
                      have h1'' : (QuotientGroup.mk v0.1 : G' ⧸ K) = 1 := eV2.symm.injective (h.trans (map_one _).symm)
                      exact hv0_ne1 (Subtype.ext (Subgroup.mem_bot.mp (hdisj ▸ ⟨v0.2, (QuotientGroup.eq_one_iff v0.1).mp h1''⟩)))
                    have hv := (Multiplicative.toAdd (φ v0.1)).val_lt
                    have hne0 : (Multiplicative.toAdd (φ v0.1)).val ≠ 0 := fun h0 => hne (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h0))
                    have h1v : (1 : ZMod 2).val = 1 := rfl
                    exact ZMod.val_injective 2 (by omega : (Multiplicative.toAdd (φ v0.1)).val = (1 : ZMod 2).val)
                have hker : (φ.comp (P : Subgroup G').subtype).ker = PK := by
                  ext p; change φ p.1 = 1 ↔ p.1 ∈ K
                  rw [show φ p.1 = 1 ↔ (QuotientGroup.mk p.1 : G' ⧸ K) = 1 from ⟨fun h => eV2.symm.injective (h.trans (map_one _).symm), fun h => by change eV2.symm (QuotientGroup.mk p.1) = 1; rw [h, map_one]⟩]
                  exact QuotientGroup.eq_one_iff p.1
                rw [← card_quotient_eq_index_sp, ← hker,
                  Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hφP_surj).toEquiv,
                  Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
              rw [hPK_idx] at h1; exact h1.symm
            have hVM_c : Nat.card (VP ⊔ M.map PK.subtype : Subgroup P) = 2 * Nat.card M := by
              let f : VP × M → ↥(VP ⊔ M.map PK.subtype : Subgroup P) := fun x =>
                ⟨x.1.1 * x.2.1.1, Subgroup.mul_mem _ ((le_sup_left : VP ≤ VP ⊔ M.map PK.subtype) x.1.2) ((le_sup_right : M.map PK.subtype ≤ VP ⊔ M.map PK.subtype) ⟨x.2.1, x.2.2, rfl⟩)⟩
              have hf_inj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
                have h1 : a₁.1.1 * b₁.1.1.1 = a₂.1.1 * b₂.1.1.1 := congr_arg (fun z => z.1.1) h
                have h2 : a₂.1.1⁻¹ * a₁.1.1 = b₂.1.1.1 * b₁.1.1.1⁻¹ := by calc _ = a₂.1.1⁻¹ * (a₁.1.1 * b₁.1.1.1) * b₁.1.1.1⁻¹ := by group
                  _ = a₂.1.1⁻¹ * (a₂.1.1 * b₂.1.1.1) * b₁.1.1.1⁻¹ := by rw [h1]
                  _ = _ := by group
                have hm : a₂.1.1⁻¹ * a₁.1.1 ∈ V ⊓ K := ⟨V.mul_mem (V.inv_mem a₂.2) a₁.2, h2 ▸ K.mul_mem b₂.1.2 (K.inv_mem b₁.1.2)⟩
                rw [hdisj, Subgroup.mem_bot] at hm
                exact Prod.ext (Subtype.ext (Subtype.ext (eq_of_inv_mul_eq_one hm).symm))
                  (Subtype.ext (Subtype.ext (Subtype.ext (eq_of_mul_inv_eq_one (h2.symm.trans hm)).symm)))
              have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ => by
                rw [← SetLike.mem_coe, Subgroup.normal_mul VP (M.map PK.subtype)] at hx
                rcases hx with ⟨v, hv, _, ⟨m, hm, rfl⟩, rfl⟩; exact ⟨(⟨v, hv⟩, ⟨m, hm⟩), Subtype.ext rfl⟩
              have hVP_c : Nat.card VP = 2 :=
                (Nat.card_congr ({ toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun v => ⟨⟨v.1, hV_le_P v.2⟩, v.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl } : VP ≃ V)).trans hV_r
              rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_prod, hVP_c]
            have h1 := Subgroup.index_mul_card (VP ⊔ M.map PK.subtype)
            have h2 := Subgroup.index_mul_card M
            rw [hP_c, hVM_c, ← h2, hMidx] at h1
            have hpos : 0 < 2 * Nat.card M := Nat.mul_pos (by decide) Nat.card_pos
            have hEq : (VP ⊔ M.map PK.subtype).index * (2 * Nat.card M) = 2 * (2 * Nat.card M) := by linarith
            exact Nat.eq_of_mul_eq_mul_right hpos hEq
          have hcoat_of_idx2 : ∀ L : Subgroup P, L.index = 2 → IsCoatom L := fun L hL =>
            ⟨fun ht => by rw [ht, Subgroup.index_top] at hL; omega, fun K' hlt => by
              have hd := Subgroup.index_dvd_of_le hlt.le; rw [hL] at hd
              rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
              · exact Subgroup.index_eq_one.mp h1
              · exfalso; have h1 := Subgroup.index_mul_card K'; have h2' := Subgroup.index_mul_card L
                rw [h2] at h1; rw [hL] at h2'
                exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le (by omega))⟩
          have hPK_idx2 : PK.index = 2 := by
            have hφP_surj : Function.Surjective (φ.comp (P : Subgroup G').subtype) := fun y => by
              have h01 : Multiplicative.toAdd y = 0 ∨ Multiplicative.toAdd y = 1 := by
                have hlt := (Multiplicative.toAdd y).val_lt
                rcases (show (Multiplicative.toAdd y).val = 0 ∨ (Multiplicative.toAdd y).val = 1 by omega) with h0 | h1
                · exact Or.inl ((ZMod.val_eq_zero _).mp h0)
                · exact Or.inr (ZMod.val_injective 2 (h1.trans (ZMod.val_one 2).symm))
              rcases h01 with h0 | h1'
              · exact ⟨1, by rw [map_one]; exact Multiplicative.toAdd.injective (by rw [toAdd_one, h0])⟩
              · refine ⟨⟨v0.1, hV_le_P v0.2⟩, Multiplicative.toAdd.injective ?_⟩
                rw [h1']; have hne : φ v0.1 ≠ 1 := fun h => hv0_ne1 (Subtype.ext (Subgroup.mem_bot.mp (hdisj ▸ ⟨v0.2, (QuotientGroup.eq_one_iff v0.1).mp (eV2.symm.injective (h.trans (map_one _).symm))⟩)))
                have hv := (Multiplicative.toAdd (φ v0.1)).val_lt
                have hne0 : (Multiplicative.toAdd (φ v0.1)).val ≠ 0 := fun h0 => hne (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h0))
                have h1v : (1 : ZMod 2).val = 1 := rfl
                exact ZMod.val_injective 2 (by omega : (Multiplicative.toAdd (φ v0.1)).val = (1 : ZMod 2).val)
            have hker : (φ.comp (P : Subgroup G').subtype).ker = PK := by
              ext p; change φ p.1 = 1 ↔ p.1 ∈ K
              rw [show φ p.1 = 1 ↔ (QuotientGroup.mk p.1 : G' ⧸ K) = 1 from ⟨fun h => eV2.symm.injective (h.trans (map_one _).symm), fun h => by change eV2.symm (QuotientGroup.mk p.1) = 1; rw [h, map_one]⟩]
              exact QuotientGroup.eq_one_iff p.1
            rw [← card_quotient_eq_index_sp, ← hker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hφP_surj).toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
          have hfrat_le : frattini P ≤ N1 ⊓ N2 ⊓ PK := by
            unfold frattini
            exact le_inf (le_inf (iInf₂_le N1 (hcoat_of_idx2 N1 (hN_idx2 M1 hM1_idx))) (iInf₂_le N2 (hcoat_of_idx2 N2 (hN_idx2 M2 hM2_idx))))
              (iInf₂_le PK (hcoat_of_idx2 PK hPK_idx2))
          -- Show (N1 ⊓ N2 ⊓ PK).index = 8 (since M1 ⊓ M2 has index 4 in PK and PK has index 2 in P)!
          have hM12_idx4 : (M1 ⊓ M2).index = 4 := by
            have hM12_lt : M1 ⊓ M2 < M1 := lt_of_le_of_ne inf_le_left (fun heq => by
              have hle : M1 ≤ M2 := heq ▸ inf_le_right
              exact hM12_ne (le_antisymm hle (by by_contra hnot; exact hM2.1 (hM1.2 M2 (lt_of_le_of_ne hle hM12_ne)))))
            have hM1_sub : (M1 ⊓ M2).subgroupOf M1 < ⊤ := lt_top_iff_ne_top.mpr fun ht => hM12_lt.ne (le_antisymm inf_le_left fun x hx => by
              have hmem : (⟨x, hx⟩ : M1) ∈ (M1 ⊓ M2).subgroupOf M1 := ht.symm ▸ Subgroup.mem_top _
              exact hmem)
            -- M1 / (M1 ⊓ M2) embeds into PK / M2 (order 2), so [M1 : M1 ⊓ M2] = 2!
            haveI : M2.Normal := hM2_n
            let f1 : M1 →* (PK ⧸ M2) := (QuotientGroup.mk' M2).comp M1.subtype
            have hker1 : f1.ker = (M1 ⊓ M2).subgroupOf M1 := by
              ext x; change QuotientGroup.mk x.1 = (1 : PK ⧸ M2) ↔ x.1 ∈ M1 ⊓ M2
              rw [QuotientGroup.eq_one_iff]; exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
            have hf1_card : Nat.card f1.range = 2 := by
              have hd := Subgroup.card_subgroup_dvd_card f1.range
              rw [card_quotient_eq_index_sp, hM2_idx] at hd
              rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
              · exfalso; have hb : f1.range = ⊥ := Subgroup.card_eq_one.mp h1
                have hle : M1 ≤ M2 := fun x hx => (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp (hb ▸ ⟨⟨x, hx⟩, rfl⟩))
                exact hM12_lt.ne (le_antisymm inf_le_left (le_inf le_rfl hle))
              · exact h2
            have hM1_prod := Subgroup.card_eq_card_quotient_mul_card_subgroup f1.ker
            rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f1).toEquiv, hf1_card, hker1] at hM1_prod
            have hsub_c : Nat.card ((M1 ⊓ M2).subgroupOf M1) = Nat.card (M1 ⊓ M2 : Subgroup PK) := Nat.card_congr
              { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
            rw [hsub_c] at hM1_prod
            have h1 := Subgroup.index_mul_card (M1 ⊓ M2); have h2 := Subgroup.index_mul_card M1
            rw [hM1_idx, hM1_prod] at h2
            have h4 : (M1 ⊓ M2).index * Nat.card (M1 ⊓ M2 : Subgroup PK) = 4 * Nat.card (M1 ⊓ M2 : Subgroup PK) := by
              rw [h1, ← h2]; ring
            exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h4
          have hInt_eq : N1 ⊓ N2 ⊓ PK = (M1 ⊓ M2).map PK.subtype := by
            apply le_antisymm
            · rintro x ⟨⟨hx1, hx2⟩, hxK⟩
              change x ∈ VP ⊔ M1.map PK.subtype at hx1
              change x ∈ VP ⊔ M2.map PK.subtype at hx2
              rw [← SetLike.mem_coe, Subgroup.normal_mul VP (M1.map PK.subtype)] at hx1
              rw [← SetLike.mem_coe, Subgroup.normal_mul VP (M2.map PK.subtype)] at hx2
              rcases hx1 with ⟨v1, hv1, _, ⟨m1, hm1, rfl⟩, hx1_eq⟩
              rcases hx2 with ⟨v2, hv2, _, ⟨m2, hm2, rfl⟩, hx2_eq⟩
              change v1 * m1.1 = x at hx1_eq
              change v2 * m2.1 = x at hx2_eq
              have hx1_val : v1.1 * m1.1.1 = x.1 := congr_arg Subtype.val hx1_eq
              have hx2_val : v2.1 * m2.1.1 = x.1 := congr_arg Subtype.val hx2_eq
              have hv1_1 : v1.1 = 1 := Subgroup.mem_bot.mp (hdisj ▸ ⟨hv1, by
                have : v1.1 = x.1 * m1.1.1⁻¹ := by rw [← hx1_val]; group
                rw [this]; exact K.mul_mem hxK (K.inv_mem m1.2)⟩)
              have hv2_1 : v2.1 = 1 := Subgroup.mem_bot.mp (hdisj ▸ ⟨hv2, by
                have : v2.1 = x.1 * m2.1.1⁻¹ := by rw [← hx2_val]; group
                rw [this]; exact K.mul_mem hxK (K.inv_mem m2.2)⟩)
              have hm1x : m1 = ⟨x, hxK⟩ := Subtype.ext (Subtype.ext (by rw [hv1_1, one_mul] at hx1_val; exact hx1_val))
              have hm2x : m2 = ⟨x, hxK⟩ := Subtype.ext (Subtype.ext (by rw [hv2_1, one_mul] at hx2_val; exact hx2_val))
              exact ⟨⟨x, hxK⟩, ⟨hm1x ▸ hm1, hm2x ▸ hm2⟩, rfl⟩
            · rintro _ ⟨m, ⟨hm1, hm2⟩, rfl⟩
              exact ⟨⟨(le_sup_right : M1.map PK.subtype ≤ N1) ⟨m, hm1, rfl⟩, (le_sup_right : M2.map PK.subtype ≤ N2) ⟨m, hm2, rfl⟩⟩, m.2⟩
          have hInt_idx8 : (N1 ⊓ N2 ⊓ PK).index = 8 := by
            have h1 := Subgroup.index_mul_card (N1 ⊓ N2 ⊓ PK)
            have h2 := Subgroup.index_mul_card PK
            have h3 := Subgroup.index_mul_card (M1 ⊓ M2)
            have hcard_eq : Nat.card (N1 ⊓ N2 ⊓ PK : Subgroup P) = Nat.card (M1 ⊓ M2 : Subgroup PK) := by
              rw [hInt_eq, ← Nat.card_congr ((M1 ⊓ M2).equivMapOfInjective PK.subtype Subtype.val_injective).toEquiv]
            rw [hcard_eq] at h1
            rw [hPK_idx2] at h2; rw [hM12_idx4] at h3
            have h8 : (N1 ⊓ N2 ⊓ PK).index * Nat.card (M1 ⊓ M2 : Subgroup PK) = 8 * Nat.card (M1 ⊓ M2 : Subgroup PK) := by
              rw [h1, ← h2, ← h3]; ring
            exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h8
          have hdvd8 : 2 ^ 3 ∣ Nat.card (P ⧸ frattini P) := by
            rw [card_quotient_eq_index_sp, show 2 ^ 3 = (N1 ⊓ N2 ⊓ PK).index by rw [hInt_idx8]; rfl]
            exact Subgroup.index_dvd_of_le hfrat_le
          unfold genRank
          exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mp hdvd8
        omega
      · exact absurd hV_r ((lem_5_1_rad_basics_12_proved hFT G' hns' hR').1 V hVmin.1 r hr hr2)
    -- 2. By Lemma 5.1(3), C_{G'}(V) is an r-group; set T := K ⊓ C_{G'}(V) (normal r-subgroup of G')!
    have hCV_p : IsPGroup r (Subgroup.centralizer (V : Set G')) :=
      lem_5_1_rad_basics_3_proved hF' r hr V hVmin hVp hVab hVnc
    let T : Subgroup G' := K ⊓ Subgroup.centralizer (V : Set G')
    have hT_norm : T.Normal := ⟨fun x ⟨hxK, hxC⟩ g => by
      have hg : g ∈ V ⊔ K := hsup.symm ▸ Subgroup.mem_top g; rw [← SetLike.mem_coe, Subgroup.normal_mul V K] at hg
      rcases hg with ⟨v, hv, k, hk, rfl⟩
      have hxv : v * (k * x * k⁻¹) = (k * x * k⁻¹) * v := by
        have hkxC : k * x * k⁻¹ ∈ Subgroup.centralizer (V : Set G') := by
          rw [Subgroup.mem_centralizer_iff]; intro w hw
          have h1 := Subgroup.mem_centralizer_iff.mp hxC (k⁻¹ * w * k) (by simpa [mul_assoc] using hVmin.1.conj_mem' w hw k)
          calc w * (k * x * k⁻¹) = k * ((k⁻¹ * w * k) * x) * k⁻¹ := by group
            _ = k * (x * (k⁻¹ * w * k)) * k⁻¹ := by rw [h1]
            _ = k * x * k⁻¹ * w := by group
        exact Subgroup.mem_centralizer_iff.mp hkxC v hv
      have hconj : (v * k) * x * (v * k)⁻¹ = k * x * k⁻¹ := by
        calc (v * k) * x * (v * k)⁻¹ = (v * (k * x * k⁻¹)) * v⁻¹ := by group
          _ = k * x * k⁻¹ := by rw [hxv]; group
      rw [hconj]
      refine ⟨K.mul_mem (K.mul_mem hk hxK) (K.inv_mem hk), Subgroup.mem_centralizer_iff.mpr fun w hw => ?_⟩
      have h1 := Subgroup.mem_centralizer_iff.mp hxC (k⁻¹ * w * k) (by simpa [mul_assoc] using hVmin.1.conj_mem' w hw k)
      calc w * (k * x * k⁻¹) = k * ((k⁻¹ * w * k) * x) * k⁻¹ := by group
        _ = k * (x * (k⁻¹ * w * k)) * k⁻¹ := by rw [h1]
        _ = k * x * k⁻¹ * w := by group⟩
    haveI : T.Normal := hT_norm
    have hT_p : IsPGroup r T := hCV_p.of_injective ⟨⟨fun x => ⟨x.1, x.2.2⟩, rfl⟩, fun _ _ => rfl⟩
      (fun a b h => Subtype.ext (congr_arg (fun z : Subgroup.centralizer (V : Set G') => z.1) h))
    -- Quotient by T: Gbar := G' ⧸ T = Vbar ⋊ Kbar with FAITHFUL action of Kbar on Vbar!
    let Gbar := G' ⧸ T
    have hGbar_R : HasPropertyR Gbar := lem_2_1_basics_proved.1 T hR'
    have hGbar_ns : ¬ Group.IsSolvable Gbar := fun hs => hns' (by
      have hT_solv : Group.IsSolvable T := by haveI := hT_p.isNilpotent; infer_instance
      exact Group.isSolvable_of_ker_le_range (f := T.subtype) (g := QuotientGroup.mk' T) (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
    let Vbar : Subgroup Gbar := V.map (QuotientGroup.mk' T)
    let Kbar : Subgroup Gbar := K.map (QuotientGroup.mk' T)
    have hVbar_norm : Vbar.Normal := ⟨fun _ ⟨v, hv, hvy⟩ y => by
      subst hvy; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨g * v * g⁻¹, hVmin.1.conj_mem v hv g, by rw [map_mul, map_mul, map_inv]; rfl⟩⟩
    haveI : Vbar.Normal := hVbar_norm
    have hVT_disj : V ⊓ T = ⊥ := eq_bot_iff.mpr fun x ⟨hxV, hxT⟩ => hdisj ▸ ⟨hxV, hxT.1⟩
    let fV : V →* Gbar := (QuotientGroup.mk' T).comp V.subtype
    have hfV_range : fV.range = Vbar := by
      ext y; constructor
      · rintro ⟨⟨v, hv⟩, rfl⟩; exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
    let eVV : V ≃* Vbar := (MulEquiv.ofBijective fV.rangeRestrict
      ⟨fun a b h => Subtype.ext (eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp (hVT_disj ▸
        ⟨V.mul_mem (V.inv_mem a.2) b.2, (QuotientGroup.eq_one_iff _).mp (by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv,
            show (QuotientGroup.mk b.1 : Gbar) = QuotientGroup.mk a.1 from (congr_arg Subtype.val h).symm, inv_mul_cancel])⟩))),
       fV.rangeRestrict_surjective⟩).trans (MulEquiv.subgroupCongr hfV_range)
    have hVbar_min : IsMinimalNormal Vbar := ⟨hVbar_norm, fun hb => hVmin.2.1 (by
      have := congr_arg (fun H : Subgroup _ => Nat.card H) hb; rw [← Nat.card_congr eVV.toEquiv, Subgroup.card_bot] at this; exact Subgroup.card_eq_one.mp this),
      fun L hLn hLle => by
        let L' := V ⊓ L.comap (QuotientGroup.mk' T)
        have hL'_norm : L'.Normal := by
          haveI : (L.comap (QuotientGroup.mk' T)).Normal := Subgroup.Normal.comap hLn (QuotientGroup.mk' T)
          exact inferInstance
        rcases hVmin.2.2 L' hL'_norm inf_le_left with hb | ht
        · left; rw [eq_bot_iff]; intro y hy
          rcases hLle hy with ⟨v, hv, rfl⟩
          have hv1 : v = 1 := Subgroup.mem_bot.mp (hb ▸ ⟨hv, hy⟩)
          rw [hv1, map_one]; exact Subgroup.mem_bot.mpr rfl
        · right; apply le_antisymm hLle; rintro _ ⟨v, hv, rfl⟩
          exact (ht.symm ▸ hv : v ∈ L').2⟩
    have hVbar_p : IsPGroup r Vbar := hVp.of_surjective eVV.toMonoidHom eVV.surjective
    have hVbar_ab : IsMulCommutative Vbar := ⟨⟨fun a b => eVV.symm.injective (by rw [map_mul, map_mul]; exact hVab.is_comm.comm _ _)⟩⟩
    have hVbar_exp : ∀ v : Vbar, v ^ r = 1 := fun v => eVV.symm.injective (by rw [map_pow, map_one]; exact hVexp (eVV.symm v))
    have hVbar_nc : ¬ IsCyclic Vbar := fun hc => hVnc (isCyclic_of_surjective eVV.symm.toMonoidHom eVV.symm.surjective)
    have hbar_disj : Vbar ⊓ Kbar = ⊥ := by
      rw [eq_bot_iff]; rintro y ⟨⟨v, hv, rfl⟩, ⟨k, hk, hkv⟩⟩
      change (QuotientGroup.mk' T) k = (QuotientGroup.mk' T) v at hkv
      have hdiff : v⁻¹ * k ∈ T := (QuotientGroup.eq_one_iff _).mp (by
        change (QuotientGroup.mk' T) (v⁻¹ * k) = 1
        rw [map_mul, map_inv, hkv, inv_mul_cancel])
      have hvK : v ∈ K := by
        have : v = k * (v⁻¹ * k)⁻¹ := by group
        rw [this]; exact K.mul_mem hk (K.inv_mem hdiff.1)
      have hv1 : v = 1 := Subgroup.mem_bot.mp (hdisj ▸ ⟨hv, hvK⟩)
      rw [hv1, map_one]; exact Subgroup.mem_bot.mpr rfl
    have hbar_sup : Vbar ⊔ Kbar = ⊤ := by
      rw [eq_top_iff]; intro y _; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      have hg : g ∈ V ⊔ K := hsup.symm ▸ Subgroup.mem_top g; rw [← SetLike.mem_coe, Subgroup.normal_mul V K] at hg
      rcases hg with ⟨v, hv, k, hk, rfl⟩; rw [QuotientGroup.mk_mul]
      exact Subgroup.mul_mem_sup ⟨v, hv, rfl⟩ ⟨k, hk, rfl⟩
    have hbar_faith : Subgroup.centralizer (Vbar : Set Gbar) = Vbar := by
      apply le_antisymm _ (fun v hv => Subgroup.mem_centralizer_iff.mpr fun w hw => congr_arg Subtype.val (hVbar_ab.is_comm.comm ⟨w, hw⟩ ⟨v, hv⟩))
      intro y hy; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      have hg : g ∈ V ⊔ K := hsup.symm ▸ Subgroup.mem_top g; rw [← SetLike.mem_coe, Subgroup.normal_mul V K] at hg
      rcases hg with ⟨v, hv, k, hk, rfl⟩
      have hkT : k ∈ T := ⟨hk, Subgroup.mem_centralizer_iff.mpr fun w hw => by
        have hc := Subgroup.mem_centralizer_iff.mp hy (QuotientGroup.mk w) ⟨w, hw, rfl⟩
        have hmk : (QuotientGroup.mk (w * k * w⁻¹ * k⁻¹) : Gbar) = 1 := by
          have hv_c : (QuotientGroup.mk w : Gbar) * QuotientGroup.mk v = QuotientGroup.mk v * QuotientGroup.mk w :=
            congr_arg Subtype.val (hVbar_ab.is_comm.comm ⟨_, ⟨w, hw, rfl⟩⟩ ⟨_, ⟨v, hv, rfl⟩⟩)
          have h1 : (QuotientGroup.mk w : Gbar) * QuotientGroup.mk k = QuotientGroup.mk k * QuotientGroup.mk w := by
            rw [QuotientGroup.mk_mul] at hc
            calc QuotientGroup.mk w * QuotientGroup.mk k = (QuotientGroup.mk v)⁻¹ * (QuotientGroup.mk v * QuotientGroup.mk w) * QuotientGroup.mk k := by group
              _ = (QuotientGroup.mk v)⁻¹ * (QuotientGroup.mk w * (QuotientGroup.mk v * QuotientGroup.mk k)) := by rw [← hv_c]; group
              _ = (QuotientGroup.mk v)⁻¹ * (QuotientGroup.mk v * QuotientGroup.mk k * QuotientGroup.mk w) := by rw [hc]
              _ = QuotientGroup.mk k * QuotientGroup.mk w := by group
          simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]; rw [h1]; group
        have hmemT : w * k * w⁻¹ * k⁻¹ ∈ T := (QuotientGroup.eq_one_iff _).mp hmk
        have hmemV : w * k * w⁻¹ * k⁻¹ ∈ V := by
          have : w * k * w⁻¹ * k⁻¹ = w * (k * w⁻¹ * k⁻¹) := by group
          rw [this]; exact V.mul_mem hw (hVmin.1.conj_mem _ (V.inv_mem hw) k)
        have h1 : w * k * w⁻¹ * k⁻¹ = 1 := Subgroup.mem_bot.mp (hVT_disj ▸ ⟨hmemV, hmemT⟩)
        calc w * k = (w * k * w⁻¹ * k⁻¹) * (k * w) := by group
          _ = k * w := by rw [h1, one_mul]⟩
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff k).mpr hkT, mul_one]; exact ⟨v, hv, rfl⟩
    by_cases hrK : r ∣ Nat.card Kbar
    · exfalso
      exact split_faithful_irred_false hFT hAsch hBloom hATLAS Gbar hGbar_ns hGbar_R r hr Vbar Kbar
        hVbar_min hVbar_p hVbar_ab hVbar_exp hVbar_nc hbar_disj hbar_sup hbar_faith hrK
    · -- r ∤ |Kbar|, so V ⊔ T is a nontrivial NORMAL Sylow r-subgroup of G'! Apply prop_5_4_normal_sylow_nonsolv_proved!
      let VT : Subgroup G' := V ⊔ T
      have hVT_norm : VT.Normal := Subgroup.sup_normal V T
      have hVT_p : IsPGroup r VT := by
        let f : V × T → VT := fun x => ⟨x.1.1 * x.2.1, VT.mul_mem ((le_sup_left : V ≤ VT) x.1.2) ((le_sup_right : T ≤ VT) x.2.2)⟩
        have hf_bij : Function.Bijective f := ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
          have h1 : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congr_arg Subtype.val h
          have h2 : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by calc _ = a₂.1⁻¹ * (a₁.1 * b₁.1) * b₁.1⁻¹ := by group
            _ = a₂.1⁻¹ * (a₂.1 * b₂.1) * b₁.1⁻¹ := by rw [h1]
            _ = _ := by group
          have hm : a₂.1⁻¹ * a₁.1 ∈ V ⊓ T := ⟨V.mul_mem (V.inv_mem a₂.2) a₁.2, h2 ▸ T.mul_mem b₂.2 (T.inv_mem b₁.2)⟩
          rw [hVT_disj, Subgroup.mem_bot] at hm
          exact Prod.ext (Subtype.ext (eq_of_inv_mul_eq_one hm).symm) (Subtype.ext (eq_of_mul_inv_eq_one (h2.symm.trans hm)).symm),
          fun ⟨x, hx⟩ => by rw [show VT = V ⊔ T from rfl, ← SetLike.mem_coe, Subgroup.normal_mul V T] at hx; rcases hx with ⟨v, hv, t, ht, rfl⟩; exact ⟨(⟨v, hv⟩, ⟨t, ht⟩), rfl⟩⟩
        obtain ⟨a, ha⟩ := hVp.exists_card_eq; obtain ⟨b, hb⟩ := hT_p.exists_card_eq
        exact IsPGroup.of_card (n := a + b) (by rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, ha, hb, pow_add])
      have hVT_idx : VT.index = Nat.card Kbar := by
        let eK : (Gbar ⧸ Vbar) ≃* Kbar := (MulEquiv.ofBijective ((QuotientGroup.mk' Vbar).comp Kbar.subtype) ⟨by
          rw [injective_iff_map_eq_one]; intro k hk; exact Subtype.ext (Subgroup.mem_bot.mp (hbar_disj ▸ ⟨(QuotientGroup.eq_one_iff k.1).mp hk, k.2⟩)),
          fun y => by obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
                      have hg : g ∈ Vbar ⊔ Kbar := hbar_sup.symm ▸ Subgroup.mem_top g; rw [← SetLike.mem_coe, Subgroup.normal_mul Vbar Kbar] at hg
                      rcases hg with ⟨v, hv, k, hk, rfl⟩; refine ⟨⟨k, hk⟩, ?_⟩
                      change QuotientGroup.mk k = QuotientGroup.mk (v * k); rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff v).mpr hv, one_mul]⟩).symm
        let f : G' →* Kbar := eK.toMonoidHom.comp ((QuotientGroup.mk' Vbar).comp (QuotientGroup.mk' T))
        have hf_surj : Function.Surjective f := eK.surjective.comp ((QuotientGroup.mk'_surjective Vbar).comp (QuotientGroup.mk'_surjective T))
        have hf_ker : f.ker = VT := by
          ext g; constructor
          · intro hg
            have h1 : (QuotientGroup.mk g : Gbar) ∈ Vbar := (QuotientGroup.eq_one_iff _).mp (by
              exact eK.injective (hg.trans (map_one _).symm))
            rcases h1 with ⟨v, hv, hvg⟩
            have hdiff : v⁻¹ * g ∈ T := (QuotientGroup.eq_one_iff _).mp (by
              change (QuotientGroup.mk' T) (v⁻¹ * g) = 1
              change (QuotientGroup.mk' T) v = (QuotientGroup.mk' T) g at hvg
              rw [map_mul, map_inv, hvg, inv_mul_cancel])
            have : g = v * (v⁻¹ * g) := by group
            rw [this]; exact Subgroup.mul_mem_sup hv hdiff
          · intro hg; rw [show VT = V ⊔ T from rfl, ← SetLike.mem_coe, Subgroup.normal_mul V T] at hg
            rcases hg with ⟨v, hv, t, ht, rfl⟩
            change eK (QuotientGroup.mk (QuotientGroup.mk (v * t) : Gbar)) = 1
            rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff t).mpr ht, mul_one,
              (QuotientGroup.eq_one_iff (QuotientGroup.mk v : Gbar)).mpr (⟨v, hv, rfl⟩ : (QuotientGroup.mk v : Gbar) ∈ Vbar), map_one]
        rw [← card_quotient_eq_index_sp, ← hf_ker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv]
      obtain ⟨P_r, hVT_le⟩ := hVT_p.exists_le_sylow
      have hPr_eq : (P_r : Subgroup G') = VT := by
        have h1 := Subgroup.index_mul_card VT; rw [hVT_idx] at h1
        have hpp : pPart r (Nat.card G') = Nat.card VT := by
          obtain ⟨a, ha⟩ := hVT_p.exists_card_eq; unfold pPart
          rw [← h1, ha, Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero a hr.ne_zero), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hrK, zero_add, Nat.Prime.factorization_pow hr, Finsupp.single_eq_same]
        unfold pPart at hpp
        exact (Subgroup.eq_of_le_of_card_ge hVT_le (by rw [P_r.card_eq_multiplicity, hpp])).symm
      have hPr_norm : (P_r : Subgroup G').Normal := hPr_eq.symm ▸ hVT_norm
      have hPr_ne : (P_r : Subgroup G') ≠ ⊥ := fun hb => hVmin.2.1 (le_bot_iff.mp (hb ▸ hPr_eq.symm ▸ le_sup_left))
      exact ((prop_5_4_normal_sylow_nonsolv_proved hFT hHer hDick G' hns').1).mp ⟨hR', r, hr, P_r, hPr_norm, hPr_ne⟩
  refine ⟨hPartA G hns hR, ?_⟩
  -- Part (b): Frattini reduction! Pass to Gbar := G ⧸ frattini G!
  let Φ := frattini G
  haveI : Φ.Normal := inferInstance
  have hΦ_nilp : Group.IsNilpotent Φ := isNilpotent_frattini
  have hΦ_solv : Group.IsSolvable Φ := inferInstance
  let Gbar := G ⧸ Φ
  have hGbar_R : HasPropertyR Gbar := lem_2_1_basics_proved.1 Φ hR
  have hGbar_ns : ¬ Group.IsSolvable Gbar := fun hs => hns (Group.isSolvable_of_ker_le_range (f := Φ.subtype) (g := QuotientGroup.mk' Φ) (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
  have hGbar_F : HasConditionF Gbar := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
    (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hGbar_R) q hq hdvd))
  by_cases hSolBar : solvableRadical Gbar = ⊥
  · right
    have hSol_eq_Φ : solvableRadical G = Φ := by
      apply le_antisymm
      · intro g hg
        have hmap : (solvableRadical G).map (QuotientGroup.mk' Φ) ≤ solvableRadical Gbar := by
          refine le_solvableRadical ⟨fun _ ⟨x, hx, hxy⟩ y => by
            subst hxy; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
            exact ⟨u * x * u⁻¹, (solvableRadical_normal G).conj_mem x hx u, by rw [map_mul, map_mul, map_inv]; rfl⟩⟩ ?_
          have hS_solv : Group.IsSolvable (solvableRadical G) := isSolvable_solvableRadical
          let φS : solvableRadical G →* ((solvableRadical G).map (QuotientGroup.mk' Φ)) :=
            { toFun := fun x => ⟨QuotientGroup.mk x.1, ⟨x.1, x.2, rfl⟩⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
          exact solvable_of_surjective (f := φS) (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
        have h1 : (QuotientGroup.mk g : Gbar) ∈ solvableRadical Gbar := hmap ⟨g, hg, rfl⟩
        rw [hSolBar, Subgroup.mem_bot] at h1
        exact (QuotientGroup.eq_one_iff g).mp h1
      · exact le_solvableRadical inferInstance hΦ_solv
    have hGbar_nt : Nontrivial Gbar := by by_contra h; rw [not_nontrivial_iff_subsingleton] at h; exact hGbar_ns isSolvable_of_comm_sp
    refine ⟨hSol_eq_Φ, ?_, lem_4_1_thin_part1_proved hFT Gbar hGbar_F hSolBar⟩
    by_cases hSolBot : solvableRadical G = ⊥
    · exact Or.inl hSolBot
    · right
      obtain ⟨r, hr, hF_eq⟩ := (lem_5_1_rad_basics_12_proved hFT G hns hR).2 hSolBot
      haveI : Fact r.Prime := ⟨hr⟩
      have hF_nilp : Group.IsNilpotent (fittingSubgroup G) := by
        rw [hF_eq]; obtain ⟨Pr⟩ := (inferInstance : Nonempty (Sylow r G))
        have hle : corePSubgroup G r ≤ (Pr : Subgroup G) := sSup_le fun N hN => by haveI : N.Normal := hN.1; exact hN.2.le_sylow_of_normal Pr
        exact (Pr.isPGroup'.of_injective ⟨⟨fun x : corePSubgroup G r => ⟨x.1, hle x.2⟩, rfl⟩, fun _ _ => rfl⟩
          (fun a b h => Subtype.ext (congr_arg (fun z : Pr => z.1) h))).isNilpotent
      have hF_solv : Group.IsSolvable (fittingSubgroup G) := inferInstance
      have hSol_eq_F : solvableRadical G = fittingSubgroup G := le_antisymm
        (le_sSup ⟨solvableRadical_normal G, hSol_eq_Φ.symm ▸ hΦ_nilp⟩)
        (le_solvableRadical inferInstance hF_solv)
      refine ⟨r, hr, ?_⟩
      rw [hSol_eq_F, hF_eq]; obtain ⟨Pr⟩ := (inferInstance : Nonempty (Sylow r G))
      have hle : corePSubgroup G r ≤ (Pr : Subgroup G) := sSup_le fun N hN => by haveI : N.Normal := hN.1; exact hN.2.le_sylow_of_normal Pr
      exact Pr.isPGroup'.of_injective ⟨⟨fun x => ⟨x.1, hle x.2⟩, rfl⟩, fun _ _ => rfl⟩
        (fun a b h => Subtype.ext (congr_arg (fun z : Pr => z.1) h))
  · -- Sol(Gbar) ≠ ⊥: pick minimal normal V ≤ Sol(Gbar); since Φ(Gbar) = ⊥, some maximal K complements V!
    -- By Part (a) on Gbar, Gbar ≃* F11SqSL2_5, whose normal Sylow 11-subgroup lifts to a normal Sylow 11-subgroup of G by Frattini argument!
    left
    let _ : Fintype (Subgroup Gbar) := Fintype.ofFinite _
    let S_norm := Finset.univ.filter (fun K : Subgroup Gbar => K.Normal ∧ K ≠ ⊥ ∧ K ≤ solvableRadical Gbar)
    obtain ⟨V, hV_in, hV_min_f⟩ := S_norm.exists_minimal ⟨solvableRadical Gbar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, solvableRadical_normal Gbar, hSolBar, le_rfl⟩⟩
    rcases Finset.mem_filter.mp hV_in with ⟨_, hV_norm, hV_ne, hV_le⟩
    have hV_min : IsMinimalNormal V := ⟨hV_norm, hV_ne, fun K hKn hKle => by
      by_cases hKb : K = ⊥; · exact Or.inl hKb
      · right; exact le_antisymm hKle (hV_min_f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKn, hKb, hKle.trans hV_le⟩) hKle)⟩
    -- V is elementary abelian r-group (same as hex_B above)!
    haveI : V.Normal := hV_norm
    have hV_solv : Group.IsSolvable V := by
      have hS_s : Group.IsSolvable (solvableRadical Gbar) := isSolvable_solvableRadical
      let emb : V →* solvableRadical Gbar := { toFun := fun v => ⟨v.1, hV_le v.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
      let e : V ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict ⟨fun a b h => Subtype.ext (congr_arg (fun z : emb.range => z.1.1) h), emb.rangeRestrict_surjective⟩
      exact solvable_of_surjective e.symm.surjective
    have hV_ab : IsMulCommutative V := by
      have hcomm_lt : ⁅V, V⁆ < V := lt_of_le_of_ne (Subgroup.commutator_le.mpr fun a ha b hb =>
          V.mul_mem (V.mul_mem (V.mul_mem ha hb) (V.inv_mem ha)) (V.inv_mem hb))
        (fun heq => by
          have hnt : Nontrivial V := V.nontrivial_iff_ne_bot.mpr hV_ne
          apply (Group.IsSolvable.commutator_lt_top_of_nontrivial V).ne
          rw [eq_top_iff]; rintro ⟨v, hv⟩ _
          have hmap : ⁅V, V⁆ ≤ (commutator V).map V.subtype := by
            rw [Subgroup.commutator_le]; intro a ha b hb; exact ⟨⁅⟨a, ha⟩, ⟨b, hb⟩⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
          rcases hmap (heq.symm ▸ hv) with ⟨x, hx, hxv⟩; exact (Subtype.ext hxv : x = ⟨v, hv⟩) ▸ hx)
      have hbot : ⁅V, V⁆ = ⊥ := (hV_min.2.2 ⁅V, V⁆ inferInstance hcomm_lt.le).resolve_right hcomm_lt.ne
      refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
      have h1 : a.1 * b.1 * a.1⁻¹ * b.1⁻¹ = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.commutator_mem_commutator a.2 b.2)
      calc a.1 * b.1 = (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) * (b.1 * a.1) := by group
        _ = b.1 * a.1 := by rw [h1, one_mul]
    obtain ⟨r, hr, hr_dvd⟩ := Nat.exists_prime_and_dvd (fun h1 => hV_ne (Subgroup.card_eq_one.mp h1))
    haveI : Fact r.Prime := ⟨hr⟩
    let Vr : Subgroup Gbar :=
      { carrier := {x | x ∈ V ∧ x ^ r = 1}
        one_mem' := ⟨V.one_mem, one_pow r⟩
        mul_mem' := fun {a b} ⟨ha, har⟩ ⟨hb, hbr⟩ => ⟨V.mul_mem ha hb, by
          have hc : Commute a b := congr_arg Subtype.val (hV_ab.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
          rw [hc.mul_pow, har, hbr, mul_one]⟩
        inv_mem' := fun {a} ⟨ha, har⟩ => ⟨V.inv_mem ha, by rw [inv_pow, har, inv_one]⟩ }
    have hVr_norm : Vr.Normal := ⟨fun x ⟨hxV, hxr⟩ g => ⟨hV_norm.conj_mem x hxV g, by
      have hcp := map_pow (MulAut.conj g) x r; change g * x ^ r * g⁻¹ = (g * x * g⁻¹) ^ r at hcp
      rw [← hcp, hxr]; group⟩⟩
    have hVr_ne : Vr ≠ ⊥ := by
      obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_natCard r hr_dvd
      intro hb
      have hvr : v.1 ^ r = 1 := congr_arg Subtype.val ((congr_arg (v ^ ·) hv).symm.trans (pow_orderOf_eq_one v))
      have hv_mem : v.1 ∈ Vr := ⟨v.2, hvr⟩
      have hv1 : v.1 = 1 := Subgroup.mem_bot.mp (hb ▸ hv_mem)
      have hv_eq1 : v = 1 := Subtype.ext hv1
      rw [hv_eq1, orderOf_one] at hv; exact hr.ne_one hv.symm
    have hVr_eq : Vr = V := (hV_min.2.2 Vr hVr_norm (fun _ h => h.1)).resolve_left hVr_ne
    have hV_exp : ∀ v : V, v ^ r = 1 := fun v => Subtype.ext (by have hv : v.1 ∈ Vr := hVr_eq.ge v.2; exact hv.2)
    have hV_rp : IsPGroup r V := fun v => ⟨1, by rw [pow_one]; exact hV_exp v⟩
    -- Since Φ(Gbar) = ⊥ and V ≠ ⊥, ∃ maximal subgroup K of Gbar with ¬ V ≤ K!
    have hex_K : ∃ K : Subgroup Gbar, V ⊓ K = ⊥ ∧ V ⊔ K = ⊤ := by
      have hex_max : ∃ K : Subgroup Gbar, IsCoatom K ∧ ¬ V ≤ K := by
        by_contra hall; push Not at hall
        have hle : V ≤ frattini Gbar := by unfold frattini; exact le_iInf₂ hall
        rw [frattini_quotient_frattini_bot] at hle; exact hV_ne (le_bot_iff.mp hle)
      obtain ⟨K, hK_coat, hV_not_le⟩ := hex_max
      have hsup_top : V ⊔ K = ⊤ := hK_coat.2 (V ⊔ K) (lt_of_le_of_ne le_sup_right fun h => hV_not_le (h ▸ le_sup_left))
      have hint_norm : (V ⊓ K).Normal := ⟨fun x ⟨hxV, hxK⟩ g => by
        have hg : g ∈ V ⊔ K := hsup_top.symm ▸ Subgroup.mem_top g; rw [← SetLike.mem_coe, Subgroup.normal_mul V K] at hg
        rcases hg with ⟨v, hv, k, hk, rfl⟩
        have hkxV : k * x * k⁻¹ ∈ V := hV_norm.conj_mem x hxV k
        have hvc : v * (k * x * k⁻¹) = (k * x * k⁻¹) * v := congr_arg Subtype.val (hV_ab.is_comm.comm ⟨v, hv⟩ ⟨k * x * k⁻¹, hkxV⟩)
        have hconj : (v * k) * x * (v * k)⁻¹ = k * x * k⁻¹ := by
          calc (v * k) * x * (v * k)⁻¹ = (v * (k * x * k⁻¹)) * v⁻¹ := by group
            _ = k * x * k⁻¹ := by rw [hvc]; group
        rw [hconj]; exact ⟨hkxV, K.mul_mem (K.mul_mem hk hxK) (K.inv_mem hk)⟩⟩
      have hint_bot : V ⊓ K = ⊥ := (hV_min.2.2 (V ⊓ K) hint_norm inf_le_left).resolve_right (fun hEq => hV_not_le (hEq ▸ inf_le_right))
      exact ⟨K, hint_bot, hsup_top⟩
    obtain ⟨K, hVK_disj, hVK_sup⟩ := hex_K
    obtain ⟨eF11⟩ := hPartA Gbar hGbar_ns hGbar_R ⟨r, hr, V, K, hV_min, hV_rp, hV_ab, hV_exp, hVK_disj, hVK_sup⟩
    -- Gbar ≃* F11SqSL2_5 has a nontrivial NORMAL Sylow 11-subgroup Nbar; pull back to M ◁ G and apply Frattini argument!
    haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hF11_card : Nat.card F11SqSL2_5 = 14520 := by
      let e : F11SqSL2_5 ≃ (Fin 2 → ZMod 11) × SL2_5_in_SL2_11 :=
        { toFun := fun x => (Multiplicative.toAdd x.left, x.right), invFun := fun p => ⟨Multiplicative.ofAdd p.1, p.2⟩,
          left_inv := fun _ => SemidirectProduct.ext rfl rfl, right_inv := fun _ => Prod.ext rfl rfl }
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, card_and_free_trans_SL2_5_in_SL2_11.1]; decide
    let N11_F : Subgroup F11SqSL2_5 := SemidirectProduct.inl.range
    have hN11_card : Nat.card N11_F = 121 := by
      let e : (Fin 2 → ZMod 11) ≃ N11_F :=
        Equiv.ofBijective (fun v => SemidirectProduct.inl.rangeRestrict (Multiplicative.ofAdd v))
          ⟨fun a b h => Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective (congr_arg Subtype.val h)),
           fun y => by rcases SemidirectProduct.inl.rangeRestrict_surjective y with ⟨x, hx⟩; exact ⟨Multiplicative.toAdd x, by simpa using hx⟩⟩
      rw [← Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; decide
    have hN11_norm : N11_F.Normal := by
      have hker : N11_F = SemidirectProduct.rightHom.ker := by
        ext x; simp only [N11_F, MonoidHom.mem_ker, SemidirectProduct.rightHom_eq_right, MonoidHom.mem_range]
        constructor
        · rintro ⟨a, rfl⟩; rfl
        · intro hx; exact ⟨x.left, SemidirectProduct.ext rfl hx.symm⟩
      rw [hker]; exact SemidirectProduct.rightHom.normal_ker
    let Nbar : Subgroup Gbar := N11_F.comap eF11.toMonoidHom
    have hNbar_norm : Nbar.Normal := Subgroup.Normal.comap hN11_norm eF11.toMonoidHom
    have hNbar_card : Nat.card Nbar = 121 := by
      have e : Nbar ≃ N11_F :=
        { toFun := fun x => ⟨eF11 x.1, x.2⟩
          invFun := fun y => ⟨eF11.symm y.1, by change eF11 (eF11.symm y.1) ∈ N11_F; simpa using y.2⟩
          left_inv := fun _ => Subtype.ext (eF11.symm_apply_apply _)
          right_inv := fun _ => Subtype.ext (eF11.apply_symm_apply _) }
      rw [Nat.card_congr e, hN11_card]
    let M : Subgroup G := Nbar.comap (QuotientGroup.mk' Φ)
    have hM_norm : M.Normal := Subgroup.Normal.comap hNbar_norm (QuotientGroup.mk' Φ)
    haveI : M.Normal := hM_norm
    obtain ⟨P11_M⟩ := (inferInstance : Nonempty (Sylow 11 M))
    let P11 : Subgroup G := (P11_M : Subgroup M).map M.subtype
    -- By Frattini argument: G = M ⊔ N_G(P11); wait: M / Φ = Nbar (11-group) and M = Φ * P11!
    -- Since P11_M ∈ Syl_11(M) and M / Φ has order 121 = 11^2, Φ ⊔ P11 = M!
    have hM_eq : Φ ⊔ P11 = M := by
      apply le_antisymm (sup_le (fun x hx => by change QuotientGroup.mk x ∈ Nbar; rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact Nbar.one_mem)
        (by rintro _ ⟨m, _, rfl⟩; exact m.2))
      -- |M| = |Φ| * 121, and |P11| = pPart 11 |M| = 121 * pPart 11 |Φ|, so [M : Φ ⊔ P11] divides both |M / Φ| = 121 AND [M : P11] (coprime to 11)!
      have hM_c : Nat.card M = 121 * Nat.card Φ := by
        let πM : M →* Nbar := { toFun := fun m => ⟨QuotientGroup.mk m.1, m.2⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
        have hsurj : Function.Surjective πM := by rintro ⟨y, hy⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y; exact ⟨⟨g, hy⟩, Subtype.ext rfl⟩
        have hker : Nat.card πM.ker = Nat.card Φ := Nat.card_congr
          { toFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff _).mp (congr_arg Subtype.val x.2)⟩
            invFun := fun x => ⟨⟨x.1, by change QuotientGroup.mk x.1 ∈ Nbar; rw [(QuotientGroup.eq_one_iff x.1).mpr x.2]; exact Nbar.one_mem⟩, Subtype.ext ((QuotientGroup.eq_one_iff x.1).mpr x.2)⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup πM.ker
        rwa [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πM hsurj).toEquiv, hNbar_card, hker] at h1
      have hidx_M : ((Φ ⊔ P11).subgroupOf M).index = 1 := by
        have hle_M : Φ ⊔ P11 ≤ M := sup_le (fun x hx => by change QuotientGroup.mk x ∈ Nbar; rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact Nbar.one_mem)
          (by rintro _ ⟨m, _, rfl⟩; exact m.2)
        have hd1 : ((Φ ⊔ P11).subgroupOf M).index ∣ 121 := by
          have hΦM : Φ.subgroupOf M ≤ (Φ ⊔ P11).subgroupOf M := fun m hm => (le_sup_left : Φ ≤ Φ ⊔ P11) hm
          have h1 := Subgroup.index_dvd_of_le hΦM
          have hΦM_idx : (Φ.subgroupOf M).index = 121 := by
            have h2 := Subgroup.index_mul_card (Φ.subgroupOf M)
            have h3 : Nat.card (Φ.subgroupOf M) = Nat.card Φ := Nat.card_congr
              { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, by change QuotientGroup.mk x.1 ∈ Nbar; rw [(QuotientGroup.eq_one_iff x.1).mpr x.2]; exact Nbar.one_mem⟩, x.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
            rw [hM_c, h3] at h2; exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h2
          rwa [hΦM_idx] at h1
        have hd2 : Nat.Coprime ((Φ ⊔ P11).subgroupOf M).index 11 := by
          have hPM : (P11_M : Subgroup M) ≤ (Φ ⊔ P11).subgroupOf M := fun m hm => (le_sup_right : P11 ≤ Φ ⊔ P11) ⟨m, hm, rfl⟩
          have h1 := Subgroup.index_dvd_of_le hPM
          have hcop : Nat.Coprime (P11_M : Subgroup M).index 11 := by
            rw [Nat.coprime_comm, (by decide : Nat.Prime 11).coprime_iff_not_dvd]; intro h11
            have h2 := Subgroup.index_mul_card (P11_M : Subgroup M)
            rcases h11 with ⟨s, hs⟩
            have h11p : 11 ^ ((Nat.card M).factorization 11 + 1) ∣ Nat.card M := ⟨s, by
              calc Nat.card M = (P11_M : Subgroup M).index * Nat.card P11_M := h2.symm
                _ = (11 * s) * 11 ^ (Nat.card M).factorization 11 := by rw [hs, P11_M.card_eq_multiplicity]
                _ = 11 ^ ((Nat.card M).factorization 11 + 1) * s := by rw [pow_succ]; ring⟩
            have := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 11) Nat.card_pos.ne').mp h11p; omega
          exact hcop.coprime_dvd_left h1
        have hcop121 : Nat.Coprime ((Φ ⊔ P11).subgroupOf M).index 121 := by rw [show 121 = 11 ^ 2 by decide]; exact hd2.pow_right 2
        exact Nat.dvd_one.mp (hcop121 ▸ Nat.dvd_gcd dvd_rfl hd1)
      have htop_M : (Φ ⊔ P11).subgroupOf M = ⊤ := Subgroup.index_eq_one.mp hidx_M
      intro m hm; have hmem : (⟨m, hm⟩ : M) ∈ (Φ ⊔ P11).subgroupOf M := htop_M.symm ▸ Subgroup.mem_top _; exact hmem
    have hN_top : Subgroup.normalizer (P11 : Set G) = ⊤ := by
      have hfr := frattini_argument M P11_M
      change M ⊔ Subgroup.normalizer (P11 : Set G) = ⊤ at hfr
      rw [← hM_eq, sup_assoc] at hfr
      have hP11_le_N : P11 ≤ Subgroup.normalizer (P11 : Set G) := Subgroup.le_normalizer
      rw [sup_eq_right.mpr hP11_le_N] at hfr
      exact eq_top_of_frattini_sup_eq_top _ hfr
    have hP11_norm : P11.Normal := Subgroup.normalizer_eq_top_iff.mp hN_top
    -- Also P11 IS a Sylow 11-subgroup of G (since [G : M] = [Gbar : Nbar] = 120, coprime to 11!) and P11 ≠ ⊥ (121 ∣ |M|)!
    have hP11_p : IsPGroup 11 P11 := P11_M.isPGroup'.map M.subtype
    have hP11_ppart : Nat.card P11 = pPart 11 (Nat.card G) := by
      rw [← Nat.card_congr ((P11_M : Subgroup M).equivMapOfInjective M.subtype Subtype.val_injective).toEquiv, P11_M.card_eq_multiplicity]
      have hM_idx : M.index = 120 := by
        have h1 := Subgroup.index_mul_card Nbar
        rw [Nat.card_congr eF11.toEquiv, hF11_card, hNbar_card] at h1
        have hNbar_idx : Nbar.index = 120 := by omega
        -- M.index = Nbar.index!
        let f : (G ⧸ M) ≃* (Gbar ⧸ Nbar) :=
          -- Directly compare cardinalities via |G| = |Gbar| * |Φ| and |M| = |Nbar| * |Φ|!
          QuotientGroup.quotientKerEquivOfSurjective ((QuotientGroup.mk' Nbar).comp (QuotientGroup.mk' Φ))
            ((QuotientGroup.mk'_surjective Nbar).comp (QuotientGroup.mk'_surjective Φ)) |> fun e =>
            (QuotientGroup.quotientMulEquivOfEq (by
              ext g
              change (QuotientGroup.mk g : Gbar) ∈ Nbar ↔ (QuotientGroup.mk (QuotientGroup.mk g : Gbar) : Gbar ⧸ Nbar) = 1
              exact (QuotientGroup.eq_one_iff (QuotientGroup.mk g : Gbar)).symm)).trans e
        rw [← card_quotient_eq_index_sp, Nat.card_congr f.toEquiv, card_quotient_eq_index_sp, hNbar_idx]
      have hG_m := Subgroup.index_mul_card M; rw [hM_idx] at hG_m
      unfold pPart; rw [← hG_m, Nat.factorization_mul (by decide) Nat.card_pos.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 120), zero_add]
    obtain ⟨Sy11, hP11_le⟩ := hP11_p.exists_le_sylow
    have hSy11_eq : (Sy11 : Subgroup G) = P11 := (Subgroup.eq_of_le_of_card_ge hP11_le (by rw [Sy11.card_eq_multiplicity, hP11_ppart]; unfold pPart; exact le_rfl)).symm
    have hSy11_ne : (Sy11 : Subgroup G) ≠ ⊥ := fun hb => by
      have h1 := Sy11.card_eq_multiplicity; rw [hb, Subgroup.card_bot] at h1
      have h11_dvd : 11 ∣ Nat.card G := by
        have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup Φ
        rw [h2, Nat.card_congr eF11.toEquiv, hF11_card]; exact dvd_mul_of_dvd_left (by decide : 11 ∣ 14520) _
      have h2 : 11 ∣ pPart 11 (Nat.card G) := dvd_pow_self 11 (Nat.Prime.factorization_pos_of_dvd (by decide) Nat.card_pos.ne' h11_dvd).ne'
      unfold pPart at h2; rw [← h1] at h2; exact (by decide : ¬ 11 ∣ 1) h2
    exact ((prop_5_4_normal_sylow_nonsolv_proved hFT hHer hDick G hns).1).mp ⟨hR, 11, by decide, Sy11, hSy11_eq.symm ▸ hP11_norm, hSy11_ne⟩

end Section5SplitHelpers

end Rukolaine.Proofs
