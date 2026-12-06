/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Defs.SolvableDefs
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.CoprimeReduction
public import Rukolaine.Proofs.NormalSylow
public import Rukolaine.Proofs.PGroupDichotomy
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.SolvableBaseGroups
public import Rukolaine.Proofs.SolvableProp35Helpers
public import Rukolaine.Proofs.TausskyMaxClass
public import Rukolaine.Proofs.TausskyTheorem

/-!
# Proposition 3.5: Nonnormal Sylow 2-Subgroup (`X ∈ {S_4, GL_2(3), 2^- · S_4}`)

This module proves Proposition 3.5 of the paper (CFSG-free, zero external hypotheses):
if `G` is a finite solvable Rukolaine group and `X = G / O_{2'}(G)` has a nonnormal Sylow
`2`-subgroup, then `X` is isomorphic to `S_4`, `GL_2(3)`, or `TwoMinusPGL2 3` (all three of
which satisfy `(R)`).

## Main Export
- `prop_3_5_p_eq_2_proved`: exact signature matching `Rukolaine.Paper.prop_3_5_p_eq_2`.
-/

@[expose] public section

noncomputable section

open scoped Classical MatrixGroups

namespace Rukolaine.Proofs

private lemma pPart_two_48_35 : pPart 2 48 = 16 := by
  unfold pPart
  rw [show (48 : ℕ) = 3 * 2 ^ 4 by norm_num, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.Prime.factorization Nat.prime_three,
    Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3),
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, zero_add]; decide

private lemma pPart_three_24_35 : pPart 3 24 = 3 := by
  unfold pPart
  rw [show (24 : ℕ) = 3 * 2 ^ 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_three,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2),
    add_zero, pow_one]

private lemma pPart_two_12_35 : pPart 2 12 = 4 := by
  unfold pPart
  rw [show (12 : ℕ) = 3 * 2 ^ 2 by norm_num, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.Prime.factorization Nat.prime_three,
    Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3),
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, zero_add]; decide

private lemma commutator_le_frattini_35 {P : Type*} [Group P] [Finite P] {p : ℕ} [Fact p.Prime]
    (hP : IsPGroup p P) : commutator P ≤ frattini P := by
  have := hP.isNilpotent
  unfold frattini Order.radical
  apply le_iInf; intro K
  apply le_iInf; intro hK
  have hn := Subgroup.NormalizerCondition.normal_of_coatom K Group.normalizerCondition_of_isNilpotent hK
  have hc := isCyclic_of_prime_card (K.index_eq_card.symm.trans (hP.isCoatom_iff_index_eq_prime.mp hK))
  rw [← QuotientGroup.ker_mk' K]
  exact Abelianization.commutator_subset_ker (QuotientGroup.mk' K)

private lemma normal_map_mk'_35 {G : Type*} [Group G] (N K : Subgroup G) [N.Normal] [K.Normal] :
    (K.map (QuotientGroup.mk' N)).Normal := by
  constructor; intro x hx g
  rcases hx with ⟨k, hk, rfl⟩
  induction g using QuotientGroup.induction_on with
  | H y => exact ⟨y * k * y⁻¹, Subgroup.Normal.conj_mem inferInstance k hk y, rfl⟩

/-- If `K ◁ Q` is a normal subgroup of a finite `2`-group `Q` such that `Q / K` has exponent
dividing `2`, then `frattini Q ≤ K`. -/
private lemma frattini_le_of_quot_exp2 {Q : Type*} [Group Q] [Finite Q]
    (hQp : IsPGroup 2 Q) (K : Subgroup Q) [K.Normal]
    (hexp : ∀ q : Q ⧸ K, q ^ 2 = 1) : frattini Q ≤ K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ_quot_p : IsPGroup 2 (Q ⧸ K) := hQp.to_quotient K
  have hQ_quot_ab : IsMulCommutative (Q ⧸ K) := ⟨⟨fun a b => by
    have ha : a⁻¹ = a := (eq_inv_of_mul_eq_one_left (by simpa [sq] using hexp a)).symm
    have hb : b⁻¹ = b := (eq_inv_of_mul_eq_one_left (by simpa [sq] using hexp b)).symm
    have hab : (a * b)⁻¹ = a * b := (eq_inv_of_mul_eq_one_left (by simpa [sq] using hexp (a * b))).symm
    calc a * b = (a * b)⁻¹ := hab.symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [ha, hb]⟩⟩
  obtain ⟨k, hk⟩ := hQ_quot_p.exists_card_eq
  obtain ⟨eQ⟩ := elemAb_iso_fin_35 2 k hQ_quot_ab hexp hk
  intro x hx
  rw [← QuotientGroup.eq_one_iff]
  apply eQ.injective; apply Multiplicative.toAdd.injective; ext i
  let proj_i : Q →* Multiplicative (ZMod 2) :=
    { toFun := fun y => Multiplicative.ofAdd (Multiplicative.toAdd (eQ (QuotientGroup.mk y)) i)
      map_one' := by simp
      map_mul' := fun a b => by simp [← ofAdd_add] }
  have hproj_surj : Function.Surjective proj_i := fun u => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (eQ.symm (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd u))))
    refine ⟨y, ?_⟩; change Multiplicative.ofAdd (Multiplicative.toAdd (eQ (QuotientGroup.mk y)) i) = u
    rw [hy, eQ.apply_symm_apply]; simp
  have hker_max : IsCoatom proj_i.ker := by
    have hidx2 : proj_i.ker.index = 2 := by
      rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective proj_i hproj_surj).toEquiv,
        Nat.card_eq_fintype_card]; simp [ZMod.card]
    refine ⟨fun htop => by rw [htop, Subgroup.index_top] at hidx2; omega, fun M hM => ?_⟩
    have hdvd : M.index ∣ 2 := hidx2 ▸ Subgroup.index_dvd_of_le (le_of_lt hM)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact Subgroup.index_eq_one.mp h1
    · exfalso
      have hcard_eq : Nat.card proj_i.ker = Nat.card M := by
        have hm1 := Subgroup.card_mul_index proj_i.ker
        have hm2 := Subgroup.card_mul_index M
        rw [hidx2] at hm1; rw [h2] at hm2; omega
      exact (ne_of_lt hM) (Subgroup.eq_of_le_of_card_ge (le_of_lt hM) (le_of_eq hcard_eq.symm))
  have hx_ker : x ∈ proj_i.ker := (Subgroup.mem_iInf.mp hx proj_i.ker |> fun h => Subgroup.mem_iInf.mp h hker_max)
  have h1 : Multiplicative.toAdd (proj_i x) = 0 := congr_arg Multiplicative.toAdd (show proj_i x = 1 from hx_ker)
  simpa [proj_i] using h1

/-- `genRank` is invariant under `MulEquiv`. -/
private lemma genRank_eq_of_mulEquiv {P₁ P₂ : Type*} [Group P₁] [Finite P₁] [Group P₂] [Finite P₂]
    (p : ℕ) (e : P₁ ≃* P₂) : genRank p P₁ = genRank p P₂ := by
  unfold genRank
  have hfrat_map : (frattini P₁).map e.toMonoidHom = frattini P₂ := by
    ext y; simp only [Subgroup.mem_map, frattini, Order.radical, Subgroup.mem_iInf]
    constructor
    · rintro ⟨x, hx, rfl⟩ M hM
      have hM' : IsCoatom (M.comap e.toMonoidHom) := by
        refine ⟨fun htop => hM.1 (eq_top_iff.mpr fun z _ => by
          have := htop ▸ Subgroup.mem_top (e.symm z); simpa using this), fun K hK => ?_⟩
        have hlt : M < K.map e.toMonoidHom := lt_of_le_of_ne
          (fun z hz => ⟨e.symm z, (le_of_lt hK) (by simpa using hz), by simp⟩)
          (fun heq => (ne_of_lt hK) (le_antisymm (le_of_lt hK) fun z hz => by
            have : e z ∈ M := heq ▸ ⟨z, hz, rfl⟩; exact this))
        have htop := hM.2 _ hlt
        rw [eq_top_iff]; intro z _
        rcases (htop ▸ Subgroup.mem_top (e z) : e z ∈ K.map e.toMonoidHom) with ⟨w, hw, hwe⟩
        exact (e.injective hwe) ▸ hw
      exact hx _ hM'
    · intro hy; refine ⟨e.symm y, fun M hM => ?_, e.apply_symm_apply y⟩
      have hM' : IsCoatom (M.map e.toMonoidHom) := by
        refine ⟨fun htop => hM.1 (eq_top_iff.mpr fun z _ => by
          rcases (htop ▸ Subgroup.mem_top (e z) : e z ∈ M.map e.toMonoidHom) with ⟨w, hw, hwe⟩
          exact (e.injective hwe) ▸ hw), fun K hK => ?_⟩
        have hlt : M < K.comap e.toMonoidHom := lt_of_le_of_ne
          (fun z hz => (le_of_lt hK) ⟨z, hz, rfl⟩)
          (fun heq => (ne_of_lt hK) (le_antisymm (le_of_lt hK) fun z hz => by
            exact ⟨e.symm z, heq ▸ (by simpa using hz : e.symm z ∈ K.comap e.toMonoidHom), e.apply_symm_apply z⟩))
        have htop := hM.2 _ hlt
        rw [eq_top_iff]; intro z _
        have : e.symm z ∈ K.comap e.toMonoidHom := htop ▸ Subgroup.mem_top (e.symm z)
        simpa using this
      rcases hy _ hM' with ⟨w, hw, hwe⟩
      exact (e.injective (hwe.trans (e.apply_symm_apply y).symm)) ▸ hw
  let π : (P₁ ⧸ frattini P₁) →* (P₂ ⧸ frattini P₂) :=
    QuotientGroup.lift (frattini P₁) ((QuotientGroup.mk' (frattini P₂)).comp e.toMonoidHom)
      (fun x hx => by change QuotientGroup.mk (e x) = 1; rw [QuotientGroup.eq_one_iff, ← hfrat_map]; exact ⟨x, hx, rfl⟩)
  have hπ_bij : Function.Bijective π := by
    refine ⟨?_, fun q => by obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨QuotientGroup.mk (e.symm y), by simp [π]⟩⟩
    rw [injective_iff_map_eq_one]; intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hx : e x ∈ frattini P₂ := (QuotientGroup.eq_one_iff _).mp hq
    rw [← hfrat_map] at hx; rcases hx with ⟨w, hw, hwe⟩
    exact (QuotientGroup.eq_one_iff x).mpr ((e.injective hwe) ▸ hw)
  rw [Nat.card_congr (MulEquiv.ofBijective π hπ_bij).toEquiv]

/-- Every nonidentity element of a finite abelian group admits a `LinearChar` taking a value `≠ 1` on it. -/
private lemma exists_linearChar_ne_one_of_comm.{u} {A : Type u} [Group A] [Finite A]
    (hAab : IsMulCommutative A) (x : A) (hx : x ≠ 1) : ∃ μ : LinearChar A, μ x ≠ 1 := by
  suffices h : ∀ (n : ℕ) (B : Type u) [Group B] [Finite B], Nat.card B = n →
      IsMulCommutative B → ∀ y : B, y ≠ 1 → ∃ μ : LinearChar B, μ y ≠ 1 by
    exact h (Nat.card A) A rfl hAab x hx
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B _ _ hcard hBab y hy
    by_cases hcyc : IsCyclic B
    · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := B)
      have hord : orderOf g = n := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
      have hn_pos : 0 < n := hcard ▸ Nat.card_pos
      have : NeZero n := ⟨hn_pos.ne'⟩
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
      let ζu : ℂˣ := Units.mk0 ζ (Complex.exp_ne_zero _)
      have hζ_pow : ζ ^ n = 1 := by
        dsimp only [ζ]; rw [← Complex.exp_nat_mul]; push_cast
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn_pos.ne')]; exact Complex.exp_two_pi_mul_I
      have hζu_pow : ζu ^ n = 1 := Units.ext (by simpa [ζu] using hζ_pow)
      have hζu_ord : orderOf ζu = n := by
        apply orderOf_eq_of_pow_and_pow_div_prime hn_pos hζu_pow
        intro p hp hpd h1
        have h1c : ζ ^ (n / p) = 1 := congr_arg Units.val h1
        dsimp only [ζ] at h1c; rw [← Complex.exp_nat_mul] at h1c
        have heq : ((n / p : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / ↑n) =
            ↑(2 * Real.pi * ((n / p : ℕ) : ℝ) / (n : ℝ)) * Complex.I := by push_cast; ring
        rw [heq, Complex.exp_eq_one_iff] at h1c
        rcases h1c with ⟨k, hk⟩
        have him := congr_arg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
          mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im] at him
        have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hpd) hp.pos
        have hdiv_lt : n / p < n := Nat.div_lt_self hn_pos hp.one_lt
        have hk_eq : (k : ℝ) = ((n / p : ℕ) : ℝ) / (n : ℝ) := by
          have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          apply mul_left_cancel₀ hpi_ne
          have him' : 2 * Real.pi * ((n / p : ℕ) : ℝ) / (n : ℝ) = (k : ℝ) * (2 * Real.pi) := by simpa [mul_assoc] using him
          linear_combination -him'
        have hk0 : (0 : ℤ) < k := by
          have : (0 : ℝ) < k := by rw [hk_eq]; positivity
          exact_mod_cast this
        have hk1 : k < 1 := by
          have : (k : ℝ) < 1 := by
            rw [hk_eq]; exact (div_lt_one (Nat.cast_pos.mpr hn_pos)).mpr (Nat.cast_lt.mpr hdiv_lt)
          exact_mod_cast this
        omega
      let eC : Multiplicative (ZMod n) ≃* B :=
        MulEquiv.ofBijective
          ({ toFun := fun k => g ^ (Multiplicative.toAdd k).val
             map_one' := by simp
             map_mul' := fun a b => by
               change g ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val = _
               rw [ZMod.val_add, ← pow_add]
               have hmod := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) n
               have hgn : g ^ n = 1 := hord ▸ pow_orderOf_eq_one g
               conv_rhs => rw [← hmod, pow_add, pow_mul, hgn, one_pow, one_mul] } :
            Multiplicative (ZMod n) →* B)
          (bijective_of_injective_of_card_eq
            (fun a b hab => by
              have hmod := pow_eq_pow_iff_modEq.mp hab
              rw [hord, Nat.ModEq, Nat.mod_eq_of_lt (Multiplicative.toAdd a).val_lt,
                Nat.mod_eq_of_lt (Multiplicative.toAdd b).val_lt] at hmod
              exact Multiplicative.toAdd.injective (ZMod.val_injective n hmod))
            (by rw [Nat.card_eq_fintype_card, hcard]; simp [ZMod.card]))
      let μ : LinearChar B :=
        { toFun := fun a => ζu ^ (Multiplicative.toAdd (eC.symm a)).val
          map_one' := by simp
          map_mul' := fun a b => by
            simp only [map_mul, toAdd_mul, ZMod.val_add, ← pow_add]
            have hmod := Nat.div_add_mod ((Multiplicative.toAdd (eC.symm a)).val + (Multiplicative.toAdd (eC.symm b)).val) n
            conv_rhs => rw [← hmod, pow_add, pow_mul, hζu_pow, one_pow, one_mul] }
      refine ⟨μ, fun h1 => hy (eC.symm.injective (by
        have h1' : ζu ^ (Multiplicative.toAdd (eC.symm y)).val = 1 := h1
        have hdvd : n ∣ (Multiplicative.toAdd (eC.symm y)).val := by
          have hd := orderOf_dvd_of_pow_eq_one h1'; rwa [hζu_ord] at hd
        have h0 : (Multiplicative.toAdd (eC.symm y)).val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd (eC.symm y)).val_lt
        rw [map_one]; exact Multiplicative.toAdd.injective (by rw [toAdd_one]; exact ZMod.val_injective n (h0.trans ZMod.val_zero.symm))))⟩
    · have hex_M : ∃ M : Subgroup B, y ∉ M ∧ ∀ K : Subgroup B, M < K → y ∈ K := by
        let S := {M : Subgroup B | y ∉ M}
        obtain ⟨M, hM_in, hM_max⟩ := (Set.toFinite S).exists_maximal ⟨⊥, hy⟩
        exact ⟨M, hM_in, fun K hMK => by by_contra hyK; exact (ne_of_lt hMK) (le_antisymm (le_of_lt hMK) (hM_max hyK (le_of_lt hMK)))⟩
      obtain ⟨M, hyM, hM_max⟩ := hex_M
      have : M.Normal := ⟨fun a ha g => by rw [hBab.is_comm.comm g a]; simpa using ha⟩
      have hBM_ab : IsMulCommutative (B ⧸ M) := ⟨⟨fun a b => by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a; obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective b
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hBab.is_comm.comm u v]⟩⟩
      have hBM_cyc : IsCyclic (B ⧸ M) := by
        have hybar_ne : (QuotientGroup.mk y : B ⧸ M) ≠ 1 := fun h => hyM ((QuotientGroup.eq_one_iff y).mp h)
        have hybar_in : ∀ K : Subgroup (B ⧸ M), K ≠ ⊥ → (QuotientGroup.mk y : B ⧸ M) ∈ K := fun K hK => by
          let K' := K.comap (QuotientGroup.mk' M)
          have hMK : M < K' := lt_of_le_of_ne (fun a ha => by
            change QuotientGroup.mk a ∈ K; rw [(QuotientGroup.eq_one_iff a).mpr ha]; exact K.one_mem)
            (fun heq => hK (eq_bot_iff.mpr fun q hq => by
              obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
              exact (QuotientGroup.eq_one_iff a).mpr (heq ▸ hq)))
          exact hM_max K' hMK
        let _ : CommGroup (B ⧸ M) := { (inferInstance : Group (B ⧸ M)) with mul_comm := hBM_ab.is_comm.comm }
        apply isCyclic_of_nilpotent_sylows_cyclic inferInstance
        intro p hp P
        by_contra hPnc
        rcases noncyclic_pgroup_contains_elem_sq_or_quaternion hp.out P.isPGroup' hPnc with ⟨E, ⟨eE⟩⟩ | ⟨rfl, m, hm, ⟨eQ⟩⟩
        · let g1 : B ⧸ M := (eE.symm (Multiplicative.ofAdd ![1, 0])).1.1
          let g2 : B ⧸ M := (eE.symm (Multiplicative.ofAdd ![0, 1])).1.1
          have hg1_ne : g1 ≠ 1 := fun h => by
            have : eE.symm (Multiplicative.ofAdd ![1, 0]) = 1 := Subtype.ext (Subtype.ext h)
            have h1 := congr_arg (fun u => Multiplicative.toAdd (eE u) 0) this; simp at h1
          have hg2_ne : g2 ≠ 1 := fun h => by
            have : eE.symm (Multiplicative.ofAdd ![0, 1]) = 1 := Subtype.ext (Subtype.ext h)
            have h1 := congr_arg (fun u => Multiplicative.toAdd (eE u) 1) this; simp at h1
          have h1 : (QuotientGroup.mk y : B ⧸ M) ∈ Subgroup.zpowers g1 :=
            hybar_in _ (fun hb => hg1_ne (by have := Subgroup.mem_zpowers g1; rw [hb, Subgroup.mem_bot] at this; exact this))
          have h2 : (QuotientGroup.mk y : B ⧸ M) ∈ Subgroup.zpowers g2 :=
            hybar_in _ (fun hb => hg2_ne (by have := Subgroup.mem_zpowers g2; rw [hb, Subgroup.mem_bot] at this; exact this))
          rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
          have heq : (eE.symm (Multiplicative.ofAdd ![1, 0])) ^ k1 = (eE.symm (Multiplicative.ofAdd ![0, 1])) ^ k2 :=
            Subtype.ext (Subtype.ext (hk1.trans hk2.symm))
          have heq' := congr_arg (fun u => Multiplicative.toAdd (eE u) 0) heq
          simp only [map_zpow, eE.apply_symm_apply, toAdd_zpow, toAdd_ofAdd, Pi.smul_apply,
            Matrix.cons_val_zero, zsmul_eq_mul, mul_one, mul_zero] at heq'
          have hpd : (p : ℤ) ∣ k1 := (ZMod.intCast_zmod_eq_zero_iff_dvd k1 p).mp heq'
          have hp_pow : g1 ^ p = 1 := by
            have h1' : (eE.symm (Multiplicative.ofAdd ![1, 0])) ^ p = 1 := by
              rw [← map_pow]; convert map_one eE.symm; apply Multiplicative.toAdd.injective
              ext i; simp [toAdd_pow, nsmul_eq_mul]
            exact congr_arg (fun u : E => u.1.1) h1'
          rcases hpd with ⟨t, rfl⟩
          have hk1' : g1 ^ ((p : ℤ) * t) = QuotientGroup.mk y := hk1
          exact hybar_ne (by rw [← hk1', zpow_mul, zpow_natCast, hp_pow, one_zpow])
        · have : NeZero (2 * 2 ^ (m - 1)) := ⟨by positivity⟩
          have hcomm : QuaternionGroup.a (1 : ZMod (2 * 2 ^ (m - 1))) * QuaternionGroup.xa 0 =
              QuaternionGroup.xa 0 * QuaternionGroup.a 1 :=
            eQ.symm.injective (by rw [map_mul, map_mul]; exact Subtype.ext (hBM_ab.is_comm.comm _ _))
          change QuaternionGroup.xa (0 - (1 : ZMod (2 * 2 ^ (m - 1)))) = QuaternionGroup.xa (0 + 1) at hcomm
          have h2 : (2 : ZMod (2 * 2 ^ (m - 1))) = 0 := by
            have := QuaternionGroup.xa.inj hcomm; linear_combination -this
          have hdvd : 2 * 2 ^ (m - 1) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp h2
          have h4 : 4 ≤ 2 * 2 ^ (m - 1) := by have : 2 ≤ 2 ^ (m - 1) := Nat.le_self_pow (by omega) 2; omega
          have := Nat.le_of_dvd (by decide) hdvd; omega
      have hM_ne_bot : M ≠ ⊥ := fun hb => hcyc (by
        have e : B ≃* (B ⧸ M) := (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hb.symm)
        exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective)
      have hBM_lt : Nat.card (B ⧸ M) < n := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup M
        have hM_gt1 : 1 < Nat.card M := Finite.one_lt_card_iff_nontrivial.mpr (by
          rw [nontrivial_iff_exists_ne (1 : M)]
          by_contra hall; push Not at hall
          exact hM_ne_bot (eq_bot_iff.mpr fun a ha => congr_arg Subtype.val (hall ⟨a, ha⟩)))
        rw [hcard] at h1; have hpos : 0 < Nat.card (B ⧸ M) := Nat.card_pos; nlinarith
      obtain ⟨μ, hμ⟩ := ih _ hBM_lt (B ⧸ M) rfl hBM_ab (QuotientGroup.mk y) (fun h => hyM ((QuotientGroup.eq_one_iff y).mp h))
      exact ⟨μ.comp (QuotientGroup.mk' M), hμ⟩


private lemma prop35_step5_no_V0_eq2
    (Xbar : Type) [Group Xbar] [Finite Xbar] (hRXbar : HasPropertyR Xbar)
    (V : Subgroup Xbar) [hV_norm : V.Normal] (hV_ab : IsMulCommutative V) (hV_exp : ∀ v : V, v ^ 2 = 1)
    (H : Type) [Group H] [Finite H] (eXbarV_H : (Xbar ⧸ V) ≃* H)
    (D : Subgroup H) [hD_norm : D.Normal] (hH_eq6 : Nat.card H = 6) (hD_eq3 : Nat.card D = 3)
    (actH : H →* MulAut V)
    (hactH_Xbar : ∀ (g : Xbar) (v : V), (actH (eXbarV_H (QuotientGroup.mk g)) v).1 = g * v.1 * g⁻¹)
    (V0 V1 : Subgroup V)
    (hV0_iff : ∀ v : V, v ∈ V0 ↔ ∀ b : D, actH b.1 v = v)
    (hV01_bot : V0 ⊓ V1 = ⊥) (hV01_top : V0 ⊔ V1 = ⊤)
    (hV0_eq2 : Nat.card V0 = 2) (hV1_eq4 : Nat.card V1 = 4)
    (hV0_triv : ∀ (h : H) (v : V), v ∈ V0 → actH h v = v)
    (hV1_H_inv : ∀ (h : H) (v : V), v ∈ V1 → actH h v ∈ V1) :
    False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : CommGroup V := { (inferInstance : Group V) with mul_comm := hV_ab.is_comm.comm }
  let V0_bar : Subgroup Xbar := V0.map V.subtype
  have hV0_bar_norm : V0_bar.Normal := by
    constructor; intro x hx g; rcases hx with ⟨v, hv0, rfl⟩
    refine ⟨actH (eXbarV_H (QuotientGroup.mk g)) v, ?_, hactH_Xbar g v⟩
    rw [hV0_triv _ v hv0]; exact hv0
  let V1_Xbar : Subgroup Xbar := V1.map V.subtype
  have hV1_Xbar_norm : V1_Xbar.Normal := by
    constructor; intro x hx g; rcases hx with ⟨v, hv1, rfl⟩
    exact ⟨actH (eXbarV_H (QuotientGroup.mk g)) v, hV1_H_inv _ v hv1, hactH_Xbar g v⟩
  have hV_eq8 : Nat.card V = 8 := by
    let f : V0 × V1 → V := fun p => p.1.1 * p.2.1
    have hf_bij : Function.Bijective f := by
      refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => ?_, fun v => ?_⟩
      · change a₁.1 * b₁.1 = a₂.1 * b₂.1 at h
        have hmem : a₂.1⁻¹ * a₁.1 ∈ V0 ⊓ V1 := ⟨V0.mul_mem (inv_mem a₂.2) a₁.2, by
          rw [show a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ from eq_mul_inv_of_mul_eq (by
            calc a₂.1⁻¹ * a₁.1 * b₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) := by group
              _ = a₂.1⁻¹ * (a₂.1 * b₂.1) := by rw [h]
              _ = b₂.1 := by group)]
          exact V1.mul_mem b₂.2 (inv_mem b₁.2)⟩
        rw [hV01_bot, Subgroup.mem_bot] at hmem
        have ha : a₁ = a₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
        subst ha; exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
      · have hmem : v ∈ ((V0 ⊔ V1 : Subgroup V) : Set V) := hV01_top ▸ Subgroup.mem_top v
        rw [Subgroup.normal_mul V0 V1] at hmem; rcases Set.mem_mul.mp hmem with ⟨a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, hV0_eq2, hV1_eq4]
  have hXbar_card : Nat.card Xbar = 48 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup V
    rw [Nat.card_congr eXbarV_H.toEquiv, hH_eq6, hV_eq8] at h1; omega
  -- Pick x3 ∈ Xbar of order 3; S3 := normalizer ⟨x3⟩ is a complement to V1_Xbar in Xbar of order 12!
  obtain ⟨x3, hx3_ord⟩ := exists_prime_orderOf_dvd_card' 3 (by rw [hXbar_card]; decide)
  have hx3_pow3 : x3 ^ 3 = 1 := hx3_ord ▸ pow_orderOf_eq_one x3
  have hx3_notV : x3 ∉ V := fun h => by
    have h2 : x3 ^ 2 = 1 := congr_arg Subtype.val (hV_exp ⟨x3, h⟩)
    have : 3 ∣ 2 := hx3_ord ▸ orderOf_dvd_of_pow_eq_one h2; revert this; decide
  have hx3_in_D : eXbarV_H (QuotientGroup.mk x3) ∈ D := by
    -- Unique subgroup of order 3 in H (card 6) is D (card 3)!
    have hord_H : orderOf (eXbarV_H (QuotientGroup.mk x3)) = 3 := by
      have hdvd : orderOf (eXbarV_H (QuotientGroup.mk x3)) ∣ 3 :=
        orderOf_dvd_of_pow_eq_one (by rw [← map_pow, ← QuotientGroup.mk_pow, hx3_pow3]; simp)
      exact (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left (fun h =>
        hx3_notV ((QuotientGroup.eq_one_iff x3).mp (eXbarV_H.injective ((orderOf_eq_one_iff.mp h).trans (map_one _).symm))))
    have hzp_card : Nat.card (Subgroup.zpowers (eXbarV_H (QuotientGroup.mk x3))) = 3 := by rw [Nat.card_zpowers, hord_H]
    -- If zpowers ∉ D, then D ⊔ zpowers has card ≥ 9 > 6!
    by_contra hnotD
    have hdisj : D ⊓ Subgroup.zpowers (eXbarV_H (QuotientGroup.mk x3)) = ⊥ := by
      rw [eq_bot_iff]; intro h ⟨hD, ⟨k, hk⟩⟩
      change (eXbarV_H (QuotientGroup.mk x3)) ^ k = h at hk
      by_contra hne
      have hord_h : orderOf h = 3 := by
        have hdvd : orderOf h ∣ 3 := by
          let _ : Fintype D := Fintype.ofFinite D
          have h1 := orderOf_dvd_card (x := (⟨h, hD⟩ : D))
          rwa [← orderOf_injective D.subtype Subtype.val_injective ⟨h, hD⟩, ← Nat.card_eq_fintype_card, hD_eq3] at h1
        exact (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left (fun h0 => hne (orderOf_eq_one_iff.mp h0))
      have hle : Subgroup.zpowers h ≤ Subgroup.zpowers (eXbarV_H (QuotientGroup.mk x3)) := Subgroup.zpowers_le.mpr ⟨k, hk⟩
      have heq : Subgroup.zpowers h = Subgroup.zpowers (eXbarV_H (QuotientGroup.mk x3)) :=
        Subgroup.eq_of_le_of_card_ge hle (by rw [hzp_card, Nat.card_zpowers, hord_h])
      have hleD : Subgroup.zpowers (eXbarV_H (QuotientGroup.mk x3)) ≤ D := heq ▸ Subgroup.zpowers_le.mpr hD
      exact hnotD (hleD (Subgroup.mem_zpowers _))
    let f : D × Subgroup.zpowers (eXbarV_H (QuotientGroup.mk x3)) → H := fun p => p.1.1 * p.2.1
    have hf_inj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
      change a₁.1 * b₁.1 = a₂.1 * b₂.1 at h
      have hmem : a₂.1⁻¹ * a₁.1 ∈ D ⊓ Subgroup.zpowers (eXbarV_H (QuotientGroup.mk x3)) :=
        ⟨D.mul_mem (inv_mem a₂.2) a₁.2, by
          rw [show a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ from eq_mul_inv_of_mul_eq (by
            calc a₂.1⁻¹ * a₁.1 * b₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) := by group
              _ = a₂.1⁻¹ * (a₂.1 * b₂.1) := by rw [h]
              _ = b₂.1 := by group)]
          exact Subgroup.mul_mem _ b₂.2 (inv_mem b₁.2)⟩
      rw [hdisj, Subgroup.mem_bot] at hmem
      have ha : a₁ = a₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
      subst ha; exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
    have h9 := Nat.card_le_card_of_injective f hf_inj
    rw [Nat.card_prod, hD_eq3, hzp_card, hH_eq6] at h9; omega
  -- Show x3 fixes no nonidentity element of V1_Xbar!
  have hx3_fpf_V1 : ∀ v : V1_Xbar, x3 * v.1 * x3⁻¹ = v.1 → v = 1 := fun ⟨x, ⟨v, hv1, hvx⟩⟩ hv => by
    subst hvx
    have hgen : Subgroup.zpowers (eXbarV_H (QuotientGroup.mk x3)) = D := by
      have hord_H : orderOf (eXbarV_H (QuotientGroup.mk x3)) = 3 := by
        have hdvd : orderOf (eXbarV_H (QuotientGroup.mk x3)) ∣ 3 :=
          orderOf_dvd_of_pow_eq_one (by rw [← map_pow, ← QuotientGroup.mk_pow, hx3_pow3]; simp)
        exact (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left (fun h =>
          hx3_notV ((QuotientGroup.eq_one_iff x3).mp (eXbarV_H.injective ((orderOf_eq_one_iff.mp h).trans (map_one _).symm))))
      exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx3_in_D) (by rw [Nat.card_zpowers, hord_H, hD_eq3])
    have hv_fix_x3 : actH (eXbarV_H (QuotientGroup.mk x3)) v = v := Subtype.ext (by rw [hactH_Xbar]; exact hv)
    have hv_fix_D : ∀ b : D, actH b.1 v = v := fun b => by
      have hb : b.1 ∈ Subgroup.zpowers (eXbarV_H (QuotientGroup.mk x3)) := hgen.symm ▸ b.2
      rcases hb with ⟨k, hk⟩
      have hpow : ∀ n : ℤ, actH ((eXbarV_H (QuotientGroup.mk x3)) ^ n) v = v := fun n => by
        rw [map_zpow]
        have h1 : ∀ m : ℕ, (actH (eXbarV_H (QuotientGroup.mk x3)) ^ m) v = v := fun m => by
          induction m with
          | zero => rfl
          | succ m ih => rw [pow_succ', MulAut.mul_apply, ih, hv_fix_x3]
        cases n with
        | ofNat m => exact h1 m
        | negSucc m =>
          have hin : (actH (eXbarV_H (QuotientGroup.mk x3)))⁻¹ v = v :=
            (actH (eXbarV_H (QuotientGroup.mk x3))).symm_apply_eq.mpr hv_fix_x3.symm
          rw [zpow_negSucc, ← inv_pow]
          induction (m + 1) with
          | zero => rfl
          | succ r ih => rw [pow_succ', MulAut.mul_apply, ih, hin]
      rw [← hk]; exact hpow k
    have hv_bot : v ∈ V0 ⊓ V1 := ⟨(hV0_iff v).mpr hv_fix_D, hv1⟩
    rw [hV01_bot, Subgroup.mem_bot] at hv_bot
    exact Subtype.ext (by change v.1 = 1; exact congr_arg Subtype.val hv_bot)
  let P3 : Subgroup Xbar := Subgroup.zpowers x3
  let S3 : Subgroup Xbar := Subgroup.normalizer (P3 : Set Xbar)
  have hV1S3_bot : V1_Xbar ⊓ S3 = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hv1, hvS3⟩
    have hcomm : x3 * v * x3⁻¹ * v⁻¹ ∈ V1_Xbar ⊓ P3 := by
      refine ⟨V1_Xbar.mul_mem (hV1_Xbar_norm.conj_mem v hv1 x3) (inv_mem hv1), ?_⟩
      have h1 : v * x3⁻¹ * v⁻¹ ∈ P3 := (Subgroup.mem_normalizer_iff.mp hvS3 x3⁻¹).mp (inv_mem (Subgroup.mem_zpowers x3))
      simpa [mul_assoc] using P3.mul_mem (Subgroup.mem_zpowers x3) h1
    have hV1P3_bot : V1_Xbar ⊓ P3 = ⊥ := by
      rw [eq_bot_iff]; intro u ⟨hu1, hu3⟩
      have hu2 : u ^ 2 = 1 := by rcases hu1 with ⟨w, _, rfl⟩; exact congr_arg Subtype.val (hV_exp w)
      have hu3' : u ^ 3 = 1 := by rcases hu3 with ⟨k, rfl⟩; change (x3 ^ k) ^ 3 = 1; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx3_pow3, one_zpow]
      calc u = u ^ 3 * (u ^ 2)⁻¹ := by rw [pow_succ]; group
        _ = 1 := by rw [hu3', hu2]; simp
    rw [hV1P3_bot, Subgroup.mem_bot] at hcomm
    have hfix : x3 * v * x3⁻¹ = v := by calc x3 * v * x3⁻¹ = (x3 * v * x3⁻¹ * v⁻¹) * v := by group
      _ = v := by rw [hcomm, one_mul]
    exact congr_arg Subtype.val (hx3_fpf_V1 ⟨v, hv1⟩ hfix)
  -- Show V1_Xbar ⊔ S3 = ⊤ via Sylow 3 conjugacy in K_bar := preimage(D) (card 24)!
  let K_bar : Subgroup Xbar := (D.map eXbarV_H.symm.toMonoidHom).comap (QuotientGroup.mk' V)
  have hKbar_norm : K_bar.Normal := by
    have : (D.map eXbarV_H.symm.toMonoidHom).Normal := by
      constructor; intro q hq r; rcases hq with ⟨d, hd, rfl⟩
      exact ⟨eXbarV_H r * d * (eXbarV_H r)⁻¹, hD_norm.conj_mem d hd (eXbarV_H r), by simp⟩
    exact Subgroup.Normal.comap inferInstance _
  have hKbar_card : Nat.card K_bar = 24 := by
    let f : K_bar →* D :=
      { toFun := fun g => ⟨eXbarV_H (QuotientGroup.mk g.1), by
          rcases g.2 with ⟨d, hd, heq⟩
          have hEq : eXbarV_H (QuotientGroup.mk g.1) = d := by
            change eXbarV_H ((QuotientGroup.mk' V) g.1) = d; rw [← heq]; exact eXbarV_H.apply_symm_apply d
          exact hEq ▸ hd⟩
        map_one' := Subtype.ext (by simp), map_mul' := fun _ _ => Subtype.ext (by simp) }
    have hf_surj : Function.Surjective f := fun ⟨d, hd⟩ => by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (eXbarV_H.symm d)
      exact ⟨⟨g, ⟨d, hd, hg.symm⟩⟩, Subtype.ext (by change eXbarV_H (QuotientGroup.mk g) = d; rw [hg, eXbarV_H.apply_symm_apply])⟩
    have hf_ker_card : Nat.card f.ker = 8 := by
      let e : f.ker ≃ V :=
        { toFun := fun ⟨⟨g, _⟩, hg⟩ => ⟨g, (QuotientGroup.eq_one_iff g).mp (eXbarV_H.injective ((congr_arg Subtype.val hg).trans (map_one _).symm))⟩
          invFun := fun ⟨g, hg⟩ => ⟨⟨g, ⟨1, D.one_mem, by
            change eXbarV_H.symm 1 = QuotientGroup.mk g
            rw [map_one, (QuotientGroup.eq_one_iff g).mpr hg]⟩⟩,
            Subtype.ext (by change eXbarV_H (QuotientGroup.mk g) = 1; rw [(QuotientGroup.eq_one_iff g).mpr hg, map_one])⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Nat.card_congr e, hV_eq8]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv, hD_eq3, hf_ker_card] at h1; omega
  have hV0_le_S3 : V0_bar ≤ S3 := by
    rintro _ ⟨v, hv0, rfl⟩
    rw [Subgroup.mem_normalizer_iff]; intro g
    have hcent : v.1 * x3 * v.1⁻¹ = x3 := by
      have h1 := hV0_triv (eXbarV_H (QuotientGroup.mk x3)) v hv0
      have h2 : x3 * v.1 * x3⁻¹ = v.1 := (hactH_Xbar x3 v).symm.trans (congr_arg Subtype.val h1)
      calc v.1 * x3 * v.1⁻¹ = (x3 * v.1 * x3⁻¹) * x3 * v.1⁻¹ := by rw [h2]
        _ = x3 := by group
    constructor
    · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩; change x3 ^ k = v.1 * x3 ^ k * v.1⁻¹; rw [← conj_zpow, hcent]
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; change x3 ^ k = g
      have hk' : x3 ^ k = v.1 * g * v.1⁻¹ := hk
      calc x3 ^ k = v.1⁻¹ * (v.1 * x3 ^ k * v.1⁻¹) * v.1 := by group
        _ = v.1⁻¹ * (v.1 * g * v.1⁻¹) * v.1 := by rw [← conj_zpow, hcent, hk']
        _ = g := by group
  have hV1S3_top : V1_Xbar ⊔ S3 = ⊤ := by
    rw [eq_top_iff]; intro g _
    have hx3_Kbar : x3 ∈ K_bar := ⟨eXbarV_H (QuotientGroup.mk x3), hx3_in_D, eXbarV_H.symm_apply_apply (QuotientGroup.mk x3)⟩
    have hgx3_Kbar : g * x3 * g⁻¹ ∈ K_bar := hKbar_norm.conj_mem x3 hx3_Kbar g
    let P3_K : Subgroup K_bar := P3.subgroupOf K_bar
    let gP3_K : Subgroup K_bar := (Subgroup.zpowers (g * x3 * g⁻¹)).subgroupOf K_bar
    have hP3K_card : Nat.card P3_K = 3 := by
      let e : P3_K ≃ P3 :=
        { toFun := fun y => ⟨y.1.1, y.2⟩
          invFun := fun y => ⟨⟨y.1, by rcases y.2 with ⟨k, hk⟩; change x3 ^ k = y.1 at hk; rw [← hk]; exact K_bar.zpow_mem hx3_Kbar k⟩, y.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_zpowers, hx3_ord]
    have hgP3K_card : Nat.card gP3_K = 3 := by
      let e : gP3_K ≃ Subgroup.zpowers (g * x3 * g⁻¹) :=
        { toFun := fun y => ⟨y.1.1, y.2⟩
          invFun := fun y => ⟨⟨y.1, by rcases y.2 with ⟨k, hk⟩; change (g * x3 * g⁻¹) ^ k = y.1 at hk; rw [← hk]; exact K_bar.zpow_mem hgx3_Kbar k⟩, y.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hord_conj : orderOf (g * x3 * g⁻¹) = orderOf x3 :=
        orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x3
      rw [Nat.card_congr e, Nat.card_zpowers, hord_conj, hx3_ord]
    let Syl1 : Sylow 3 K_bar := sylowOfCardEqPPart P3_K (IsPGroup.of_card (n := 1) hP3K_card) (by rw [hP3K_card, hKbar_card, pPart_three_24_35])
    let Syl2 : Sylow 3 K_bar := sylowOfCardEqPPart gP3_K (IsPGroup.of_card (n := 1) hgP3K_card) (by rw [hgP3K_card, hKbar_card, pPart_three_24_35])
    obtain ⟨k, hk_conj⟩ := MulAction.exists_smul_eq K_bar Syl2 Syl1
    have hkg_S3 : k.1 * g ∈ S3 := by
      rw [Subgroup.mem_normalizer_iff]; intro z
      have hconj_eq : ∀ u : Xbar, u ∈ P3 ↔ (k.1 * g) * u * (k.1 * g)⁻¹ ∈ P3 := fun u => by
        have hkg_x : (k.1 * g) * x3 * (k.1 * g)⁻¹ ∈ P3 := by
          have hmem : (⟨(k.1 * g) * x3 * (k.1 * g)⁻¹, hKbar_norm.conj_mem x3 hx3_Kbar (k.1 * g)⟩ : K_bar) ∈ (Syl1 : Subgroup K_bar) := by
            rw [← hk_conj, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
            refine ⟨⟨g * x3 * g⁻¹, hgx3_Kbar⟩, Subgroup.mem_zpowers _, Subtype.ext ?_⟩
            change k.1 * (g * x3 * g⁻¹) * k.1⁻¹ = (k.1 * g) * x3 * (k.1 * g)⁻¹; group
          exact hmem
        have hkg_inv_x : (k.1 * g)⁻¹ * x3 * (k.1 * g) ∈ P3 := by
          have hle : Subgroup.zpowers ((k.1 * g) * x3 * (k.1 * g)⁻¹) ≤ P3 := Subgroup.zpowers_le.mpr hkg_x
          have hord_kg : orderOf ((k.1 * g) * x3 * (k.1 * g)⁻¹) = orderOf x3 :=
            orderOf_injective (MulAut.conj (k.1 * g)).toMonoidHom (MulAut.conj (k.1 * g)).injective x3
          have heq : Subgroup.zpowers ((k.1 * g) * x3 * (k.1 * g)⁻¹) = P3 :=
            Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hord_kg])
          have hx_in : x3 ∈ Subgroup.zpowers ((k.1 * g) * x3 * (k.1 * g)⁻¹) := heq.symm ▸ Subgroup.mem_zpowers x3
          rcases hx_in with ⟨r, hr⟩
          change ((k.1 * g) * x3 * (k.1 * g)⁻¹) ^ r = x3 at hr
          rw [conj_zpow] at hr
          refine ⟨r, ?_⟩; change x3 ^ r = (k.1 * g)⁻¹ * x3 * (k.1 * g)
          calc x3 ^ r = (k.1 * g)⁻¹ * ((k.1 * g) * x3 ^ r * (k.1 * g)⁻¹) * (k.1 * g) := by group
            _ = (k.1 * g)⁻¹ * x3 * (k.1 * g) := by rw [hr]
        constructor
        · rintro ⟨r, rfl⟩; change (k.1 * g) * x3 ^ r * (k.1 * g)⁻¹ ∈ P3; rw [← conj_zpow]; exact P3.zpow_mem hkg_x r
        · intro hu
          have hu_eq : u = (k.1 * g)⁻¹ * ((k.1 * g) * u * (k.1 * g)⁻¹) * (k.1 * g) := by group
          rcases hu with ⟨r, hr⟩; change x3 ^ r = (k.1 * g) * u * (k.1 * g)⁻¹ at hr
          have hpow : (k.1 * g)⁻¹ * x3 ^ r * (k.1 * g) = ((k.1 * g)⁻¹ * x3 * (k.1 * g)) ^ r := by
            have h1 : (((k.1 * g)⁻¹ * x3 * ((k.1 * g)⁻¹)⁻¹) ^ r) = (k.1 * g)⁻¹ * x3 ^ r * ((k.1 * g)⁻¹)⁻¹ := conj_zpow
            rw [inv_inv] at h1; exact h1.symm
          rw [hu_eq, ← hr, hpow]
          exact P3.zpow_mem hkg_inv_x r
      exact hconj_eq z
    -- Also k.1 ∈ K_bar = V1_Xbar ⊔ (V0_bar ⊔ P3) ≤ V1_Xbar ⊔ S3!
    have hk_in : k.1 ∈ V1_Xbar ⊔ S3 := by
      have hV0P3_le : V0_bar ⊔ P3 ≤ S3 := sup_le hV0_le_S3 (fun z hz => by
        rw [Subgroup.mem_normalizer_iff]; intro u; constructor
        · intro hu; exact P3.mul_mem (P3.mul_mem hz hu) (inv_mem hz)
        · intro hu
          have hu_eq : u = z⁻¹ * (z * u * z⁻¹) * z := by group
          rw [hu_eq]; exact P3.mul_mem (P3.mul_mem (inv_mem hz) hu) hz)
      -- Show K_bar = V1_Xbar ⊔ (V0_bar ⊔ P3) by cardinality (both = 24)!
      have hle_Kbar : V1_Xbar ⊔ (V0_bar ⊔ P3) ≤ K_bar := by
        refine sup_le (fun z ⟨v, _, hvz⟩ => ?_) (sup_le (fun z ⟨v, _, hvz⟩ => ?_) (Subgroup.zpowers_le.mpr hx3_Kbar))
        · subst hvz; exact ⟨1, D.one_mem, by change eXbarV_H.symm 1 = QuotientGroup.mk v.1; rw [map_one, (QuotientGroup.eq_one_iff v.1).mpr v.2]⟩
        · subst hvz; exact ⟨1, D.one_mem, by change eXbarV_H.symm 1 = QuotientGroup.mk v.1; rw [map_one, (QuotientGroup.eq_one_iff v.1).mpr v.2]⟩
      have hV0P3_card : Nat.card (V0_bar ⊔ P3 : Subgroup Xbar) = 6 := by
        have hdisj : V0_bar ⊓ P3 = ⊥ := by
          rw [eq_bot_iff]; intro u ⟨⟨w, _, hwu⟩, hu3⟩; subst hwu
          have h2 : w.1 ^ 2 = 1 := congr_arg Subtype.val (hV_exp w)
          have h3 : w.1 ^ 3 = 1 := by
            rcases hu3 with ⟨r, hr⟩; change x3 ^ r = w.1 at hr; rw [← hr]
            change (x3 ^ r) ^ 3 = 1; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx3_pow3, one_zpow]
          calc w.1 = w.1 ^ 3 * (w.1 ^ 2)⁻¹ := by rw [pow_succ]; group
            _ = 1 := by rw [h3, h2]; simp
        let f : V0_bar × P3 → (V0_bar ⊔ P3 : Subgroup Xbar) := fun p => ⟨p.1.1 * p.2.1, Subgroup.mul_mem_sup p.1.2 p.2.2⟩
        have hf_bij : Function.Bijective f := by
          refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => ?_, fun ⟨u, hu⟩ => ?_⟩
          · have h1 : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congr_arg Subtype.val h
            have hmem : a₂.1⁻¹ * a₁.1 ∈ V0_bar ⊓ P3 := ⟨V0_bar.mul_mem (inv_mem a₂.2) a₁.2, by
              rw [show a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ from eq_mul_inv_of_mul_eq (by
                calc a₂.1⁻¹ * a₁.1 * b₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) := by group
                  _ = a₂.1⁻¹ * (a₂.1 * b₂.1) := by rw [h1]
                  _ = b₂.1 := by group)]
              exact P3.mul_mem b₂.2 (inv_mem b₁.2)⟩
            rw [hdisj, Subgroup.mem_bot] at hmem
            have ha : a₁ = a₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
            subst ha; exact Prod.ext rfl (Subtype.ext (mul_left_cancel h1))
          · change _ ∈ ((V0_bar ⊔ P3 : Subgroup Xbar) : Set Xbar) at hu
            rw [Subgroup.normal_mul V0_bar P3] at hu; rcases Set.mem_mul.mp hu with ⟨a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
        rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod,
          ← Nat.card_congr (V0.equivMapOfInjective V.subtype Subtype.val_injective).toEquiv, hV0_eq2, Nat.card_zpowers, hx3_ord]
      have hLHS_card : Nat.card (V1_Xbar ⊔ (V0_bar ⊔ P3) : Subgroup Xbar) = 24 := by
        have hdisj : V1_Xbar ⊓ (V0_bar ⊔ P3) = ⊥ :=
          le_bot_iff.mp ((inf_le_inf_left V1_Xbar hV0P3_le).trans (le_of_eq hV1S3_bot))
        let f : V1_Xbar × (V0_bar ⊔ P3 : Subgroup Xbar) → (V1_Xbar ⊔ (V0_bar ⊔ P3) : Subgroup Xbar) :=
          fun p => ⟨p.1.1 * p.2.1, Subgroup.mul_mem_sup p.1.2 p.2.2⟩
        have hf_bij : Function.Bijective f := by
          refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => ?_, fun ⟨u, hu⟩ => ?_⟩
          · have h1 : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congr_arg Subtype.val h
            have hmem : a₂.1⁻¹ * a₁.1 ∈ V1_Xbar ⊓ (V0_bar ⊔ P3) := ⟨V1_Xbar.mul_mem (inv_mem a₂.2) a₁.2, by
              rw [show a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ from eq_mul_inv_of_mul_eq (by
                calc a₂.1⁻¹ * a₁.1 * b₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) := by group
                  _ = a₂.1⁻¹ * (a₂.1 * b₂.1) := by rw [h1]
                  _ = b₂.1 := by group)]
              exact Subgroup.mul_mem _ b₂.2 (inv_mem b₁.2)⟩
            rw [hdisj, Subgroup.mem_bot] at hmem
            have ha : a₁ = a₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
            subst ha; exact Prod.ext rfl (Subtype.ext (mul_left_cancel h1))
          · change _ ∈ ((V1_Xbar ⊔ (V0_bar ⊔ P3) : Subgroup Xbar) : Set Xbar) at hu
            rw [Subgroup.normal_mul V1_Xbar (V0_bar ⊔ P3)] at hu; rcases Set.mem_mul.mp hu with ⟨a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
        rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod,
          ← Nat.card_congr (V1.equivMapOfInjective V.subtype Subtype.val_injective).toEquiv, hV1_eq4, hV0P3_card]
      have hEq_K : V1_Xbar ⊔ (V0_bar ⊔ P3) = K_bar := Subgroup.eq_of_le_of_card_ge hle_Kbar (by rw [hLHS_card, hKbar_card])
      exact (sup_le_sup_left hV0P3_le V1_Xbar) (hEq_K.symm ▸ k.2)
    rw [show g = k.1⁻¹ * (k.1 * g) by group]
    exact Subgroup.mul_mem _ (inv_mem hk_in) (Subgroup.mem_sup_right hkg_S3)
  -- Now S3 has card 12, P3 ◁ S3, S3/P3 is a quotient of Xbar of order 4 -> elem abelian C_2^2!
  have hS3_card : Nat.card S3 = 12 := by
    let f : V1_Xbar × S3 → Xbar := fun p => p.1.1 * p.2.1
    have hf_bij : Function.Bijective f := by
      refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => ?_, fun u => ?_⟩
      · change a₁.1 * b₁.1 = a₂.1 * b₂.1 at h
        have hmem : a₂.1⁻¹ * a₁.1 ∈ V1_Xbar ⊓ S3 := ⟨V1_Xbar.mul_mem (inv_mem a₂.2) a₁.2, by
          rw [show a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ from eq_mul_inv_of_mul_eq (by
            calc a₂.1⁻¹ * a₁.1 * b₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) := by group
              _ = a₂.1⁻¹ * (a₂.1 * b₂.1) := by rw [h]
              _ = b₂.1 := by group)]
          exact S3.mul_mem b₂.2 (inv_mem b₁.2)⟩
        rw [hV1S3_bot, Subgroup.mem_bot] at hmem
        have ha : a₁ = a₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
        subst ha; exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
      · have hmem : u ∈ ((V1_Xbar ⊔ S3 : Subgroup Xbar) : Set Xbar) := hV1S3_top ▸ Subgroup.mem_top u
        rw [Subgroup.normal_mul V1_Xbar S3] at hmem; rcases Set.mem_mul.mp hmem with ⟨a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    have hprod : Nat.card V1_Xbar * Nat.card S3 = 48 := by
      rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective f hf_bij), hXbar_card]
    rw [← Nat.card_congr (V1.equivMapOfInjective V.subtype Subtype.val_injective).toEquiv, hV1_eq4] at hprod; omega
  let P3_S : Subgroup S3 := P3.subgroupOf S3
  have hP3S_norm : P3_S.Normal := ⟨fun x hx g => (Subgroup.mem_normalizer_iff.mp g.2 x.1).mp hx⟩
  have hP3S_card : Nat.card P3_S = 3 := by
    let e : P3_S ≃ P3 :=
      { toFun := fun y => ⟨y.1.1, y.2⟩, invFun := fun y => ⟨⟨y.1, by
        rw [Subgroup.mem_normalizer_iff]; intro u; constructor
        · intro hu; exact P3.mul_mem (P3.mul_mem y.2 hu) (inv_mem y.2)
        · intro hu
          have hu_eq : u = y.1⁻¹ * (y.1 * u * y.1⁻¹) * y.1 := by group
          rw [hu_eq]; exact P3.mul_mem (P3.mul_mem (inv_mem y.2) hu) y.2⟩, y.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_zpowers, hx3_ord]
  have hS3P3_card : Nat.card (S3 ⧸ P3_S) = 4 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup P3_S; rw [hS3_card, hP3S_card] at h1; omega
  -- Build surjective hom Xbar →* S3 ⧸ P3_S (via Xbar → Xbar/V1_Xbar ≃ S3 → S3/P3_S)!
  let πS3 : S3 →* (Xbar ⧸ V1_Xbar) := (QuotientGroup.mk' V1_Xbar).comp S3.subtype
  have hπS3_bij : Function.Bijective πS3 := by
    refine ⟨?_, fun q => ?_⟩
    · rw [injective_iff_map_eq_one]; intro s hs
      have : s.1 ∈ V1_Xbar ⊓ S3 := ⟨(QuotientGroup.eq_one_iff s.1).mp hs, s.2⟩
      rw [hV1S3_bot, Subgroup.mem_bot] at this; exact Subtype.ext this
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hmem : g ∈ ((V1_Xbar ⊔ S3 : Subgroup Xbar) : Set Xbar) := hV1S3_top ▸ Subgroup.mem_top g
      rw [Subgroup.normal_mul V1_Xbar S3] at hmem; rcases Set.mem_mul.mp hmem with ⟨v, hv, s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, by change QuotientGroup.mk s = QuotientGroup.mk (v * s); rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff v).mpr hv, one_mul]⟩
  let eXS3 : (Xbar ⧸ V1_Xbar) ≃* S3 := (MulEquiv.ofBijective πS3 hπS3_bij).symm
  let πXbar_S3P3 : Xbar →* (S3 ⧸ P3_S) := (QuotientGroup.mk' P3_S).comp (eXS3.toMonoidHom.comp (QuotientGroup.mk' V1_Xbar))
  have hπXbar_surj : Function.Surjective πXbar_S3P3 :=
    (QuotientGroup.mk'_surjective P3_S).comp (eXS3.surjective.comp (QuotientGroup.mk'_surjective V1_Xbar))
  -- Pick S2 : Sylow 2 S3 (card 4), so S2 ≃* S3/P3_S is elementary abelian (since Xbar has no C_4 quotient!),
  -- and Pbar := V1_Xbar ⊔ S2 is a Sylow 2-subgroup of Xbar (card 16) with genRank 2 Pbar ≥ 3, contradicting genRank = 2!
  obtain ⟨S2⟩ := (inferInstance : Nonempty (Sylow 2 S3))
  have hS2_card : Nat.card S2 = 4 := by
    have h1 := S2.card_eq_multiplicity; change Nat.card S2 = pPart 2 (Nat.card S3) at h1
    rw [h1, hS3_card, pPart_two_12_35]
  let S2_X : Subgroup Xbar := (S2 : Subgroup S3).map S3.subtype
  let Pbar_X : Subgroup Xbar := V1_Xbar ⊔ S2_X
  have hPbar_card : Nat.card Pbar_X = 16 := by
    have hdisj : V1_Xbar ⊓ S2_X = ⊥ := le_bot_iff.mp ((inf_le_inf_left V1_Xbar (by rintro _ ⟨s, _, rfl⟩; exact s.2)).trans (le_of_eq hV1S3_bot))
    let f : V1_Xbar × S2_X → Pbar_X := fun p => ⟨p.1.1 * p.2.1, Subgroup.mul_mem_sup p.1.2 p.2.2⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => ?_, fun ⟨u, hu⟩ => ?_⟩
      · have h1 : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congr_arg Subtype.val h
        have hmem : a₂.1⁻¹ * a₁.1 ∈ V1_Xbar ⊓ S2_X := ⟨V1_Xbar.mul_mem (inv_mem a₂.2) a₁.2, by
          rw [show a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ from eq_mul_inv_of_mul_eq (by
            calc a₂.1⁻¹ * a₁.1 * b₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) := by group
              _ = a₂.1⁻¹ * (a₂.1 * b₂.1) := by rw [h1]
              _ = b₂.1 := by group)]
          exact S2_X.mul_mem b₂.2 (inv_mem b₁.2)⟩
        rw [hdisj, Subgroup.mem_bot] at hmem
        have ha : a₁ = a₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
        subst ha; exact Prod.ext rfl (Subtype.ext (mul_left_cancel h1))
      · change _ ∈ ((V1_Xbar ⊔ S2_X : Subgroup Xbar) : Set Xbar) at hu
        rw [Subgroup.normal_mul V1_Xbar S2_X] at hu; rcases Set.mem_mul.mp hu with ⟨a, ha, b, hb, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod,
      ← Nat.card_congr (V1.equivMapOfInjective V.subtype Subtype.val_injective).toEquiv, hV1_eq4,
      ← Nat.card_congr ((S2 : Subgroup S3).equivMapOfInjective S3.subtype Subtype.val_injective).toEquiv, hS2_card]
  have hPbar_p : IsPGroup 2 Pbar_X := IsPGroup.of_card (n := 4) hPbar_card
  obtain ⟨Pbar, hPbar_eq⟩ : ∃ Pbar : Sylow 2 Xbar, (Pbar : Subgroup Xbar) = Pbar_X :=
    ⟨sylowOfCardEqPPart Pbar_X hPbar_p (by rw [hPbar_card, hXbar_card, pPart_two_48_35]), rfl⟩
  have hPbar_nc : ¬ IsCyclic Pbar := fun hcyc => by
    have hV1_le : V1_Xbar ≤ (Pbar : Subgroup Xbar) := hPbar_eq.symm ▸ le_sup_left
    have hV1_cyc : IsCyclic V1_Xbar := by
      let f : V1_Xbar →* Pbar := { toFun := fun v => ⟨v.1, hV1_le v.2⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
      have hf_inj : Function.Injective f := fun a b h => Subtype.ext (congr_arg (fun z : Pbar => z.1) h)
      let eImg : V1_Xbar ≃* f.range := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
      exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := V1_Xbar)
    have hg2 : g ^ 2 = 1 := Subtype.ext (by rcases g.2 with ⟨w, _, hw⟩; change g.1 ^ 2 = 1; rw [← hw]; exact congr_arg Subtype.val (hV_exp w))
    have hdvd : Nat.card V1_Xbar ∣ 2 := (orderOf_eq_card_of_forall_mem_zpowers hg) ▸ orderOf_dvd_of_pow_eq_one hg2
    rw [← Nat.card_congr (V1.equivMapOfInjective V.subtype Subtype.val_injective).toEquiv, hV1_eq4] at hdvd
    revert hdvd; decide
  have hS3P3_exp2 : ∀ q : S3 ⧸ P3_S, q ^ 2 = 1 := fun q => by
    by_contra hne
    have hq4 : q ^ 4 = 1 := by
      let _ : Fintype (S3 ⧸ P3_S) := Fintype.ofFinite _
      have h1 := pow_card_eq_one (x := q); rwa [← Nat.card_eq_fintype_card, hS3P3_card] at h1
    have hq_ord : orderOf q = 4 := by
      have hdvd := orderOf_dvd_of_pow_eq_one hq4
      have hne1 : orderOf q ≠ 1 := fun h => hne (by rw [orderOf_eq_one_iff.mp h, one_pow])
      have hne2 : orderOf q ≠ 2 := fun h => hne (by have hp := pow_orderOf_eq_one q; rw [h] at hp; exact hp)
      have hdvd' : orderOf q ∣ 2 ^ 2 := hdvd
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd' with ⟨j, hj2, hj⟩
      interval_cases j
      · exact absurd hj hne1
      · exact absurd hj hne2
      · exact hj
    let e4 : Multiplicative (ZMod 4) ≃* (S3 ⧸ P3_S) :=
      MulEquiv.ofBijective
        ({ toFun := fun a => q ^ (Multiplicative.toAdd a).val
           map_one' := by simp
           map_mul' := fun a b => by
             change q ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val = _
             rw [ZMod.val_add, ← pow_add]
             have hmod := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) 4
             conv_rhs => rw [← hmod, pow_add, pow_mul, hq4, one_pow, one_mul] } : Multiplicative (ZMod 4) →* (S3 ⧸ P3_S))
        (bijective_of_injective_of_card_eq
          (fun a b hab => by
            have hmod := pow_eq_pow_iff_modEq.mp hab
            rw [hq_ord, Nat.ModEq, Nat.mod_eq_of_lt (Multiplicative.toAdd a).val_lt,
              Nat.mod_eq_of_lt (Multiplicative.toAdd b).val_lt] at hmod
            exact Multiplicative.toAdd.injective (ZMod.val_injective 4 hmod))
          (by rw [hS3P3_card, Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]))
    exact no_C4_quotient_of_hasPropertyR_noncyclic_sylow2 hRXbar Pbar hPbar_nc
      (e4.symm.toMonoidHom.comp πXbar_S3P3) (e4.symm.surjective.comp hπXbar_surj)
  have hS2_exp2 : ∀ s : S2_X, s ^ 2 = 1 := fun ⟨x, s, hs, hsx⟩ => by
    subst hsx
    let f : S2 →* (S3 ⧸ P3_S) := (QuotientGroup.mk' P3_S).comp (S2 : Subgroup S3).subtype
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_one]; intro u hu
      have hu3 : u.1.1 ^ 3 = 1 := by
        rcases (QuotientGroup.eq_one_iff u.1).mp hu with ⟨k, hk⟩
        change x3 ^ k = u.1.1 at hk
        rw [← hk]; change (x3 ^ k) ^ 3 = 1; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx3_pow3, one_zpow]
      obtain ⟨k, hk⟩ := S2.isPGroup'.exists_orderOf_eq_pow u
      have h3 : 2 ^ k ∣ 3 := hk ▸ orderOf_dvd_of_pow_eq_one (Subtype.ext (Subtype.ext hu3))
      have hk0 : k = 0 := by by_contra hne; have := (dvd_pow_self 2 hne).trans h3; omega
      rw [hk0, pow_zero] at hk; exact orderOf_eq_one_iff.mp hk
    have h1 : (⟨s, hs⟩ : S2) ^ 2 = 1 := hf_inj (by rw [map_pow, map_one]; exact hS3P3_exp2 _)
    exact Subtype.ext (congr_arg (fun u : S2 => u.1.1) h1)
  -- Show V0_bar ≤ S2_X (V0_bar is normal of order 2 in S3 -> lies in every Sylow 2-subgroup S2 of S3!)
  have hV0_le_S2 : V0_bar ≤ S2_X := by
    have hV0S3_norm : (V0_bar.subgroupOf S3).Normal := ⟨fun a ha g => hV0_bar_norm.conj_mem a.1 ha g.1⟩
    have hV0S3_p : IsPGroup 2 (V0_bar.subgroupOf S3) := by
      have hc : Nat.card (V0_bar.subgroupOf S3) = 2 := by
        let e : V0_bar.subgroupOf S3 ≃ V0_bar :=
          { toFun := fun a => ⟨a.1.1, a.2⟩, invFun := fun b => ⟨⟨b.1, hV0_le_S3 b.2⟩, b.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Nat.card_congr e, ← Nat.card_congr (V0.equivMapOfInjective V.subtype Subtype.val_injective).toEquiv, hV0_eq2]
      exact IsPGroup.of_card (n := 1) hc
    have hle : V0_bar.subgroupOf S3 ≤ (S2 : Subgroup S3) := hV0S3_p.le_sylow_of_normal S2
    intro z hz; exact ⟨⟨z, hV0_le_S3 hz⟩, hle hz, rfl⟩
  -- Pick t ∈ S2_X \ V0_bar; then [S2_X, V1_Xbar] = im(v ↦ t v t⁻¹ v⁻¹) has order ≤ 2, while frattini Pbar_X ≤ [S2_X, V1_Xbar]!
  have hex_t : ∃ t : S2_X, t.1 ∉ V0_bar := by
    by_contra hall; push Not at hall
    have hle : S2_X ≤ V0_bar := fun x hx => hall ⟨x, hx⟩
    have hcard_le : Nat.card S2_X ≤ Nat.card V0_bar := Subgroup.card_le_of_le hle
    rw [← Nat.card_congr ((S2 : Subgroup S3).equivMapOfInjective S3.subtype Subtype.val_injective).toEquiv, hS2_card,
      ← Nat.card_congr (V0.equivMapOfInjective V.subtype Subtype.val_injective).toEquiv, hV0_eq2] at hcard_le; omega
  obtain ⟨t, ht_notV0⟩ := hex_t
  have hS2_decomp : ∀ s : S2_X, s.1 ∈ V0_bar ∨ s.1 * t.1⁻¹ ∈ V0_bar := fun s => by
    by_cases h0 : s.1 ∈ V0_bar
    · exact Or.inl h0
    · right
      have hV0bar_card : Nat.card V0_bar = 2 := by
        rw [← Nat.card_congr (V0.equivMapOfInjective V.subtype Subtype.val_injective).toEquiv, hV0_eq2]
      have hS2X_card : Nat.card S2_X = 4 := by
        rw [← Nat.card_congr ((S2 : Subgroup S3).equivMapOfInjective S3.subtype Subtype.val_injective).toEquiv, hS2_card]
      have : Nontrivial V0_bar := Finite.one_lt_card_iff_nontrivial.mp (by omega : 1 < Nat.card V0_bar)
      obtain ⟨v0, hv0_ne1⟩ := exists_ne (1 : V0_bar)
      have hv0_S2 : v0.1 ∈ S2_X := hV0_le_S2 v0.2
      by_contra hnot
      let f : Fin 5 → S2_X := ![1, ⟨v0.1, hv0_S2⟩, t, ⟨v0.1 * t.1, S2_X.mul_mem hv0_S2 t.2⟩, s]
      have hf_inj : Function.Injective f := by
        have hv0_ne_1 : v0.1 ≠ 1 := fun h => hv0_ne1 (Subtype.ext h)
        have h1_not_t : t.1 ≠ 1 := fun h => ht_notV0 (h.symm ▸ V0_bar.one_mem)
        have hv0_not_t : v0.1 ≠ t.1 := fun h => ht_notV0 (h ▸ v0.2)
        have hv0t_not_V0 : v0.1 * t.1 ∉ V0_bar := fun h => ht_notV0 (by
          have := V0_bar.mul_mem (inv_mem v0.2) h; simpa [mul_assoc] using this)
        have hvt_ne_1 : v0.1 * t.1 ≠ 1 := fun h => hv0t_not_V0 (h.symm ▸ V0_bar.one_mem)
        have hvt_ne_v0 : v0.1 * t.1 ≠ v0.1 := fun h => h1_not_t (mul_left_cancel (h.trans (mul_one v0.1).symm))
        have hvt_ne_t : v0.1 * t.1 ≠ t.1 := fun h => hv0_ne_1 (mul_right_cancel (h.trans (one_mul t.1).symm))
        have hs_ne_1 : s.1 ≠ 1 := fun h => h0 (h.symm ▸ V0_bar.one_mem)
        have hs_ne_v0 : s.1 ≠ v0.1 := fun h => h0 (h ▸ v0.2)
        have hs_ne_t : s.1 ≠ t.1 := fun h => hnot (by rw [h, mul_inv_cancel]; exact V0_bar.one_mem)
        have hs_ne_vt : s.1 ≠ v0.1 * t.1 := fun h => hnot (by rw [h]; simpa [mul_assoc] using v0.2)
        intro i j hij
        have hf5 : ∀ a : Fin 5, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide
        have hval := congr_arg Subtype.val hij
        rcases hf5 i with rfl | rfl | rfl | rfl | rfl <;> rcases hf5 j with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [f, Subgroup.coe_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hval;
            first | rfl | exact absurd hval (by assumption) | exact absurd hval.symm (by assumption))
      have := Nat.card_le_card_of_injective f hf_inj
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hS2X_card] at this; omega
  letI : CommGroup V1_Xbar :=
    { (inferInstance : Group V1_Xbar) with
      mul_comm := fun ⟨_, ⟨a, _, ha⟩⟩ ⟨_, ⟨b, _, hb⟩⟩ => by
        subst ha; subst hb
        have hab : a.1 * b.1 = b.1 * a.1 := congr_arg Subtype.val (mul_comm a b)
        exact Subtype.ext (by change a.1 * b.1 = b.1 * a.1; exact hab) }
  let φt : V1_Xbar →* V1_Xbar :=
    { toFun := fun v => ⟨t.1 * v.1 * t.1⁻¹ * v.1⁻¹, V1_Xbar.mul_mem (hV1_Xbar_norm.conj_mem v.1 v.2 t.1) (inv_mem v.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by
        change t.1 * (a.1 * b.1) * t.1⁻¹ * (a.1 * b.1)⁻¹ = (t.1 * a.1 * t.1⁻¹ * a.1⁻¹) * (t.1 * b.1 * t.1⁻¹ * b.1⁻¹)
        have h1 : (⟨t.1 * a.1 * t.1⁻¹, hV1_Xbar_norm.conj_mem a.1 a.2 t.1⟩ : V1_Xbar) *
            ⟨t.1 * b.1 * t.1⁻¹, hV1_Xbar_norm.conj_mem b.1 b.2 t.1⟩ * (a⁻¹ * b⁻¹) =
            (⟨t.1 * a.1 * t.1⁻¹, hV1_Xbar_norm.conj_mem a.1 a.2 t.1⟩ * a⁻¹) *
            (⟨t.1 * b.1 * t.1⁻¹, hV1_Xbar_norm.conj_mem b.1 b.2 t.1⟩ * b⁻¹) := by ac_rfl
        have hba' : (a.1 * b.1)⁻¹ = a.1⁻¹ * b.1⁻¹ := congr_arg Subtype.val (by rw [mul_inv_rev, mul_comm] : (a * b)⁻¹ = a⁻¹ * b⁻¹)
        rw [hba']; simpa [mul_assoc] using congr_arg Subtype.val h1) }
  let W_X : Subgroup Xbar := φt.range.map V1_Xbar.subtype
  have hWX_le_V1 : W_X ≤ V1_Xbar := by rintro _ ⟨v, _, rfl⟩; exact v.2
  have hWX_le2 : Nat.card W_X ≤ 2 := by
    have hrange_le_ker : φt.range ≤ φt.ker := by
      rintro _ ⟨v, rfl⟩; change φt (φt v) = 1; apply Subtype.ext
      have ht2 : t.1 * t.1 = 1 := by simpa [sq] using congr_arg Subtype.val (hS2_exp2 t)
      have ht_inv : t.1⁻¹ = t.1 := (eq_inv_of_mul_eq_one_left ht2).symm
      have hv_inv : v.1⁻¹ = v.1 := by
        rcases v.2 with ⟨w, _, hw⟩
        exact (eq_inv_of_mul_eq_one_left (by rw [← hw, ← sq]; exact congr_arg Subtype.val (hV_exp w))).symm
      have hcomm : v.1 * (t.1 * v.1 * t.1⁻¹) = (t.1 * v.1 * t.1⁻¹) * v.1 :=
        congr_arg Subtype.val (mul_comm v ⟨t.1 * v.1 * t.1⁻¹, hV1_Xbar_norm.conj_mem v.1 v.2 t.1⟩)
      change t.1 * (t.1 * v.1 * t.1⁻¹ * v.1⁻¹) * t.1⁻¹ * (t.1 * v.1 * t.1⁻¹ * v.1⁻¹)⁻¹ = 1
      rw [ht_inv, hv_inv]
      calc t.1 * (t.1 * v.1 * t.1 * v.1) * t.1 * (t.1 * v.1 * t.1 * v.1)⁻¹
          = (t.1 * t.1) * v.1 * (t.1 * v.1 * t.1) * (t.1 * v.1 * t.1 * v.1)⁻¹ := by group
        _ = (v.1 * (t.1 * v.1 * t.1)) * (t.1 * v.1 * t.1 * v.1)⁻¹ := by rw [ht2, one_mul, mul_assoc]
        _ = ((t.1 * v.1 * t.1) * v.1) * (t.1 * v.1 * t.1 * v.1)⁻¹ := by rw [ht_inv] at hcomm; rw [hcomm]
        _ = 1 := by group
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φt.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φt).toEquiv,
      ← Nat.card_congr (V1.equivMapOfInjective V.subtype Subtype.val_injective).toEquiv, hV1_eq4] at h1
    have hle : Nat.card φt.range ≤ Nat.card φt.ker := Subgroup.card_le_of_le hrange_le_ker
    have hr_le2 : Nat.card φt.range ≤ 2 := by nlinarith
    rwa [Nat.card_congr (φt.range.equivMapOfInjective V1_Xbar.subtype Subtype.val_injective).toEquiv] at hr_le2
  -- W_X is normal in Pbar_X and Pbar_X / W_X has exponent 2 -> frattini Pbar_X ≤ W_X -> |Pbar_X / frattini Pbar_X| ≥ 8!
  have hV0_comm_V1 : ∀ (u : Xbar) (v : V1_Xbar), u ∈ V0_bar → u * v.1 * u⁻¹ = v.1 := fun u ⟨_, ⟨v, _, hv⟩⟩ ⟨w, _, hw⟩ => by
    subst hv; change w.1 = u at hw; rw [← hw]
    have h1 : w.1 * v.1 = v.1 * w.1 := congr_arg Subtype.val (mul_comm w v)
    change w.1 * v.1 * w.1⁻¹ = v.1; rw [h1]; group
  have hS2_conj_V1 : ∀ (s : S2_X) (v : V1_Xbar), s.1 * v.1 * s.1⁻¹ * v.1⁻¹ ∈ W_X := fun s v => by
    rcases hS2_decomp s with hs0 | hst0
    · rw [hV0_comm_V1 s.1 v hs0, mul_inv_cancel]; exact W_X.one_mem
    · have h1 : s.1 * v.1 * s.1⁻¹ = t.1 * v.1 * t.1⁻¹ := by
        calc s.1 * v.1 * s.1⁻¹ = (s.1 * t.1⁻¹) * (t.1 * v.1 * t.1⁻¹) * (s.1 * t.1⁻¹)⁻¹ := by group
          _ = t.1 * v.1 * t.1⁻¹ := hV0_comm_V1 (s.1 * t.1⁻¹) ⟨_, hV1_Xbar_norm.conj_mem v.1 v.2 t.1⟩ hst0
      rw [h1]; exact ⟨φt v, ⟨v, rfl⟩, rfl⟩
  have hWX_norm_Pbar : (W_X.subgroupOf Pbar_X).Normal := by
    constructor; intro x hx q
    have hq_mem : q.1 ∈ ((V1_Xbar ⊔ S2_X : Subgroup Xbar) : Set Xbar) := q.2; rw [Subgroup.normal_mul V1_Xbar S2_X] at hq_mem
    rcases Set.mem_mul.mp hq_mem with ⟨v0, hv0, s0, hs0, hq_eq⟩
    change q.1 * x.1 * q.1⁻¹ ∈ W_X; rw [← hq_eq]
    have hstep : (v0 * s0) * x.1 * (v0 * s0)⁻¹ = s0 * x.1 * s0⁻¹ := by
      have hv0_comm : ∀ w ∈ V1_Xbar, v0 * w * v0⁻¹ = w := fun w hw => by
        have h1 : v0 * w = w * v0 := congr_arg Subtype.val (mul_comm (⟨v0, hv0⟩ : V1_Xbar) ⟨w, hw⟩)
        rw [h1]; group
      calc (v0 * s0) * x.1 * (v0 * s0)⁻¹ = v0 * (s0 * x.1 * s0⁻¹) * v0⁻¹ := by group
        _ = s0 * x.1 * s0⁻¹ := hv0_comm _ (hV1_Xbar_norm.conj_mem x.1 (hWX_le_V1 hx) s0)
    rw [hstep]
    have hcomm : s0 * x.1 * s0⁻¹ * x.1⁻¹ ∈ W_X := hS2_conj_V1 ⟨s0, hs0⟩ ⟨x.1, hWX_le_V1 hx⟩
    rw [show s0 * x.1 * s0⁻¹ = (s0 * x.1 * s0⁻¹ * x.1⁻¹) * x.1 by group]; exact W_X.mul_mem hcomm hx
  have hPbar_W_exp2 : ∀ q : Pbar_X ⧸ W_X.subgroupOf Pbar_X, q ^ 2 = 1 := fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    change x.1 ^ 2 ∈ W_X
    have hx_mem : x.1 ∈ ((V1_Xbar ⊔ S2_X : Subgroup Xbar) : Set Xbar) := x.2; rw [Subgroup.normal_mul V1_Xbar S2_X] at hx_mem
    rcases Set.mem_mul.mp hx_mem with ⟨v, hv, s, hs, hvs⟩
    rw [← hvs]
    have hv2 : v * v = 1 := by rcases hv with ⟨w, _, hw⟩; subst hw; simpa [sq] using congr_arg Subtype.val (hV_exp w)
    have hs2 : s * s = 1 := by simpa [sq] using congr_arg Subtype.val (hS2_exp2 ⟨s, hs⟩)
    have hv_inv : v⁻¹ = v := (eq_inv_of_mul_eq_one_left hv2).symm
    have hcomm : v * (s * v * s⁻¹) = (s * v * s⁻¹) * v :=
      congr_arg Subtype.val (mul_comm (⟨v, hv⟩ : V1_Xbar) ⟨s * v * s⁻¹, hV1_Xbar_norm.conj_mem v hv s⟩)
    rw [show (v * s) ^ 2 = s * v * s⁻¹ * v⁻¹ by
      rw [sq]; calc v * s * (v * s) = v * (s * v * s⁻¹) * (s * s) := by group
        _ = (s * v * s⁻¹) * v * 1 := by rw [hcomm, hs2]
        _ = s * v * s⁻¹ * v⁻¹ := by rw [mul_one, hv_inv]]
    exact hS2_conj_V1 ⟨s, hs⟩ ⟨v, hv⟩
  have hfrat_le_WX : frattini Pbar_X ≤ W_X.subgroupOf Pbar_X := frattini_le_of_quot_exp2 hPbar_p _ hPbar_W_exp2
  have hgen_ge3 : 3 ≤ genRank 2 Pbar_X := by
    have hle_card : Nat.card (frattini Pbar_X) ≤ 2 := by
      have h1 : Nat.card (W_X.subgroupOf Pbar_X) = Nat.card W_X := Nat.card_congr
        { toFun := fun a => ⟨a.1.1, a.2⟩, invFun := fun b => ⟨⟨b.1, Subgroup.mem_sup_left (hWX_le_V1 b.2)⟩, b.2⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact (Subgroup.card_le_of_le hfrat_le_WX).trans (h1 ▸ hWX_le2)
    have hq_ge8 : 8 ≤ Nat.card (Pbar_X ⧸ frattini Pbar_X) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini Pbar_X)
      rw [hPbar_card] at h1; nlinarith
    obtain ⟨k, hk⟩ := (hPbar_p.to_quotient (frattini Pbar_X)).exists_card_eq
    have hgr : genRank 2 Pbar_X = k := by
      dsimp only [genRank]; rw [hk, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    rw [hgr]; by_contra hlt; push Not at hlt; rw [hk] at hq_ge8; interval_cases k <;> omega
  -- Yet Xbar has a C_2 quotient (via Xbar → H → H/D ≃ C_2), so lem_2_5_small_support gives genRank 2 Pbar = 2!
  have hHD_card2 : Nat.card (H ⧸ D) = 2 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup D; rw [hH_eq6, hD_eq3] at h1; omega
  haveI : IsCyclic (H ⧸ D) := isCyclic_of_prime_card hHD_card2
  obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := H ⧸ D)
  have hg0_ord : orderOf g0 = 2 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg0, hHD_card2]
  let eHD2 : (H ⧸ D) ≃* Multiplicative (ZMod 2) :=
    (MulEquiv.ofBijective
      ({ toFun := fun a : Multiplicative (ZMod 2) => g0 ^ (Multiplicative.toAdd a).val
         map_one' := by simp
         map_mul' := fun a b => by
           change g0 ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val = _
           rw [ZMod.val_add, ← pow_add]
           have hmod := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) 2
           have hg02 : g0 ^ 2 = 1 := hg0_ord ▸ pow_orderOf_eq_one g0
           conv_rhs => rw [← hmod, pow_add, pow_mul, hg02, one_pow, one_mul] } : Multiplicative (ZMod 2) →* (H ⧸ D))
      (bijective_of_injective_of_card_eq
        (fun a b hab => by
          have hmod := pow_eq_pow_iff_modEq.mp hab
          rw [hg0_ord, Nat.ModEq, Nat.mod_eq_of_lt (Multiplicative.toAdd a).val_lt,
            Nat.mod_eq_of_lt (Multiplicative.toAdd b).val_lt] at hmod
          exact Multiplicative.toAdd.injective (ZMod.val_injective 2 hmod))
        (by rw [Nat.card_eq_fintype_card, hHD_card2]; simp [ZMod.card]))).symm
  have hloc2Xbar : HasLocalPropertyR Xbar 2 := (lem_2_1_basics_proved.2.2.mp hRXbar) 2 Nat.prime_two (by rw [hXbar_card]; decide)
  have hgen_eq2 : genRank 2 Pbar = 2 := ((lem_2_5_small_support_proved 2 Nat.prime_two Pbar hPbar_nc hloc2Xbar).2.2
    ⟨eHD2.toMonoidHom.comp ((QuotientGroup.mk' D).comp (eXbarV_H.toMonoidHom.comp (QuotientGroup.mk' V))),
      eHD2.surjective.comp ((QuotientGroup.mk'_surjective D).comp (eXbarV_H.surjective.comp (QuotientGroup.mk'_surjective V)))⟩).2
  have hgr_eq := genRank_eq_of_mulEquiv 2 (MulEquiv.subgroupCongr hPbar_eq)
  omega


private lemma prop35_step6_7_from_xbar_s4
    (X : Type) [Group X] [Finite X] (hRX : HasPropertyR X)
    (hH_eq6 : Nat.card (X ⧸ corePSubgroup X 2) = 6)
    (hH_na : ¬ IsMulCommutative (X ⧸ corePSubgroup X 2))
    (hH_faith : ∀ g : X, (∀ n : corePSubgroup X 2,
      g * n.1 * g⁻¹ * n.1⁻¹ ∈ (frattini (corePSubgroup X 2)).map (corePSubgroup X 2).subtype) →
      g ∈ corePSubgroup X 2)
    (hV_eq4 : Nat.card (corePSubgroup X 2 ⧸ frattini (corePSubgroup X 2)) = 4)
    (hXbar_iso_S4 : Nonempty ((X ⧸ (frattini (corePSubgroup X 2)).map (corePSubgroup X 2).subtype) ≃*
      Equiv.Perm (Fin 4)))
    (hD_fpf : ∀ (h : X ⧸ corePSubgroup X 2), orderOf h = 3 →
      ∀ (x : X), h = QuotientGroup.mk x →
      ∀ (n : corePSubgroup X 2), x * n.1 * x⁻¹ * n.1⁻¹ ∈ (frattini (corePSubgroup X 2)).map (corePSubgroup X 2).subtype →
      n.1 ∈ (frattini (corePSubgroup X 2)).map (corePSubgroup X 2).subtype) :
    Nonempty (X ≃* Equiv.Perm (Fin 4)) ∨
    Nonempty (X ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) ∨
    Nonempty (X ≃* TwoMinusPGL2 3) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N := corePSubgroup X 2
  let H := X ⧸ N
  let ΦN : Subgroup X := (frattini N).map N.subtype
  have hΦN_norm : ΦN.Normal := by
    constructor; intro x hx g; rcases hx with ⟨u, hu, rfl⟩
    let φ : MulAut N :=
      { toFun := fun n => ⟨g * n.1 * g⁻¹, (corePSubgroup_normal X 2).conj_mem n.1 n.2 g⟩
        invFun := fun n => ⟨g⁻¹ * n.1 * g, by simpa [mul_assoc] using (corePSubgroup_normal X 2).conj_mem' n.1 n.2 g⟩
        left_inv := fun n => Subtype.ext (by group)
        right_inv := fun n => Subtype.ext (by group)
        map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
    have hchar : (frattini N).Characteristic := inferInstance
    exact ⟨φ u, (Subgroup.characteristic_iff_map_le.mp hchar φ) ⟨u, hu, rfl⟩, rfl⟩
  let Xbar := X ⧸ ΦN
  let V : Subgroup Xbar := N.map (QuotientGroup.mk' ΦN)
  have hV_norm : V.Normal := normal_map_mk'_35 ΦN N
  have hN_p : IsPGroup 2 N := isPGroup_corePSubgroup 2
  let πΦ : N →* V := { toFun := fun n => ⟨QuotientGroup.mk n.1, ⟨n.1, n.2, rfl⟩⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
  have hπΦ_surj : Function.Surjective πΦ := by rintro ⟨_, n, hn, rfl⟩; exact ⟨⟨n, hn⟩, rfl⟩
  have hπΦ_ker : πΦ.ker = frattini N := by
    ext ⟨n, hn⟩
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, πΦ, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_one]
    rw [QuotientGroup.eq_one_iff]
    change n ∈ (frattini N).map N.subtype ↔ ⟨n, hn⟩ ∈ frattini N
    simp only [Subgroup.mem_map, Subgroup.coe_subtype]
    constructor
    · rintro ⟨u, hu, heq⟩; exact (Subtype.ext heq : u = ⟨n, hn⟩) ▸ hu
    · intro h; exact ⟨⟨n, hn⟩, h, rfl⟩
  let eVN : (N ⧸ frattini N) ≃* V :=
    (QuotientGroup.quotientMulEquivOfEq hπΦ_ker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective πΦ hπΦ_surj)
  have hV_ab : IsMulCommutative V := by
    have hcomm_q : IsMulCommutative (N ⧸ frattini N) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (commutator_le_frattini_35 hN_p)
    exact ⟨⟨fun a b => by
      obtain ⟨x, rfl⟩ := eVN.surjective a; obtain ⟨y, rfl⟩ := eVN.surjective b
      rw [← map_mul, ← map_mul, hcomm_q.is_comm.comm x y]⟩⟩
  have hV_exp : ∀ v : V, v ^ 2 = 1 := fun v => by
    obtain ⟨q, rfl⟩ := eVN.surjective v; rw [← map_pow]
    suffices hq : q ^ 2 = 1 by rw [hq, map_one]
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact power_subgroup_le_frattini hN_p (Subgroup.subset_closure ⟨x, rfl⟩)
  have hV_eq4 : Nat.card V = 4 := (Nat.card_congr eVN.toEquiv).symm.trans hV_eq4
  let πXV : Xbar →* H := QuotientGroup.lift ΦN (QuotientGroup.mk' N) (fun x hx => by
    rcases hx with ⟨u, _, rfl⟩; exact (QuotientGroup.eq_one_iff u.1).mpr u.2)
  have hπXV_surj : Function.Surjective πXV := fun h => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h; exact ⟨QuotientGroup.mk x, rfl⟩
  have hπXV_ker : πXV.ker = V := by
    ext q; induction q using QuotientGroup.induction_on with | H x =>
    change (QuotientGroup.mk x : H) = 1 ↔ (QuotientGroup.mk x : Xbar) ∈ N.map (QuotientGroup.mk' ΦN)
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_map]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨n, hn, heq⟩
      rcases QuotientGroup.eq.mp heq with ⟨u, _, hu⟩
      change u.1 = n⁻¹ * x at hu
      rw [show x = n * u.1 by rw [hu]; group]; exact N.mul_mem hn u.2
  let eXbarV_H : (Xbar ⧸ V) ≃* H :=
    (QuotientGroup.quotientMulEquivOfEq hπXV_ker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective πXV hπXV_surj)
  have hconj_Xbar_mem : ∀ (g : Xbar) (v : V), g * v.1 * g⁻¹ ∈ V := fun g v => hV_norm.conj_mem v.1 v.2 g
  have hconj_V_triv : ∀ (v₁ v₂ : V), v₁.1 * v₂.1 * v₁.1⁻¹ = v₂.1 := fun v₁ v₂ =>
    congr_arg Subtype.val (show v₁ * v₂ * v₁⁻¹ = v₂ by rw [hV_ab.is_comm.comm v₁ v₂]; group)
  let actXbar : Xbar →* MulAut V :=
    { toFun := fun g =>
        { toFun := fun v => ⟨g * v.1 * g⁻¹, hconj_Xbar_mem g v⟩
          invFun := fun v => ⟨g⁻¹ * v.1 * g, by simpa [mul_assoc] using hV_norm.conj_mem' v.1 v.2 g⟩
          left_inv := fun v => Subtype.ext (by group)
          right_inv := fun v => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
      map_one' := MulEquiv.ext fun v => Subtype.ext (by simp)
      map_mul' := fun a b => MulEquiv.ext fun v => Subtype.ext (by
        change (a * b) * v.1 * (a * b)⁻¹ = a * (b * v.1 * b⁻¹) * a⁻¹; group) }
  let actH : H →* MulAut V :=
    (QuotientGroup.lift V actXbar (fun x hx => MulEquiv.ext fun v => Subtype.ext (hconj_V_triv ⟨x, hx⟩ v))).comp eXbarV_H.symm.toMonoidHom
  have hactH_mk : ∀ (x : X) (v : V),
      (actH (QuotientGroup.mk x : H) v).1 = (QuotientGroup.mk x : Xbar) * v.1 * (QuotientGroup.mk x : Xbar)⁻¹ := fun x v => by
    have hmk : (QuotientGroup.mk x : H) = eXbarV_H (QuotientGroup.mk (QuotientGroup.mk x : Xbar)) := rfl
    rw [hmk]; dsimp only [actH, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [eXbarV_H.symm_apply_apply]; rfl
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
  have hD_fpf : ∀ (h : H), orderOf h = 3 → ∀ v : V, actH h v = v → v = 1 := fun h hord v hv => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h
    rcases v with ⟨_, ⟨n, hn, rfl⟩⟩
    apply Subtype.ext; change (QuotientGroup.mk n : Xbar) = 1; rw [QuotientGroup.eq_one_iff]
    apply hD_fpf (QuotientGroup.mk x) hord x rfl ⟨n, hn⟩
    have h1 := congr_arg Subtype.val hv; rw [hactH_mk] at h1
    change (QuotientGroup.mk (x * n * x⁻¹) : Xbar) = QuotientGroup.mk n at h1
    exact (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, mul_inv_cancel])
  -- Step 6: Prove Nat.card (Abelianization N) = 4 (rule out exp(N/N') ≥ 4 via exp4_C4sq_exclusion)!
  let N'_X : Subgroup X := (commutator N).map N.subtype
  have hN'X_norm : N'_X.Normal := by
    constructor; intro x hx g; rcases hx with ⟨u, hu, rfl⟩
    let φ : MulAut N :=
      { toFun := fun n => ⟨g * n.1 * g⁻¹, (corePSubgroup_normal X 2).conj_mem n.1 n.2 g⟩
        invFun := fun n => ⟨g⁻¹ * n.1 * g, by simpa [mul_assoc] using (corePSubgroup_normal X 2).conj_mem' n.1 n.2 g⟩
        left_inv := fun n => by ext; simp [mul_assoc], right_inv := fun n => by ext; simp [mul_assoc]
        map_mul' := fun a b => by ext; simp [mul_assoc] }
    have hchar : (commutator N).Characteristic := inferInstance
    exact ⟨φ u, (Subgroup.characteristic_iff_map_le.mp hchar φ) ⟨u, hu, rfl⟩, rfl⟩
  let Y2 := X ⧸ N'_X
  have hRY2 : HasPropertyR Y2 := lem_2_1_basics_proved.1 N'_X hRX
  let A : Subgroup Y2 := N.map (QuotientGroup.mk' N'_X)
  have hA_norm : A.Normal := normal_map_mk'_35 N'_X N
  -- A ≃* Abelianization N is a finite abelian 2-group!
  let πN' : N →* A := { toFun := fun n => ⟨QuotientGroup.mk n.1, ⟨n.1, n.2, rfl⟩⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
  have hπN'_surj : Function.Surjective πN' := by rintro ⟨_, n, hn, rfl⟩; exact ⟨⟨n, hn⟩, rfl⟩
  have hπN'_ker : πN'.ker = commutator N := by
    ext ⟨n, hn⟩
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change (QuotientGroup.mk n : Y2) = 1 ↔ (⟨n, hn⟩ : N) ∈ commutator N
    rw [QuotientGroup.eq_one_iff]
    change n ∈ (commutator N).map N.subtype ↔ _
    simp only [Subgroup.mem_map, Subgroup.coe_subtype]
    constructor
    · rintro ⟨u, hu, heq⟩; exact (Subtype.ext heq : u = ⟨n, hn⟩) ▸ hu
    · intro h; exact ⟨⟨n, hn⟩, h, rfl⟩
  let eAbN_A : Abelianization N ≃* A :=
    (QuotientGroup.quotientMulEquivOfEq hπN'_ker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective πN' hπN'_surj)
  have hA_ab : IsMulCommutative A := ⟨⟨fun a b => by
    obtain ⟨x, rfl⟩ := eAbN_A.surjective a; obtain ⟨y, rfl⟩ := eAbN_A.surjective b
    rw [← map_mul, ← map_mul, mul_comm]⟩⟩
  have hA_p : IsPGroup 2 A := (hN_p.to_quotient (commutator N)).of_surjective eAbN_A.toMonoidHom eAbN_A.surjective
  -- Quotient by A^4 to get Z := Y2 ⧸ A4 and AZ := A / A^4!
  let A4_inA : Subgroup A := Subgroup.closure {y : A | ∃ a : A, y = a ^ 4}
  let A4 : Subgroup Y2 := A4_inA.map A.subtype
  have hA4_norm : A4.Normal := by
    constructor; intro x hx g; rcases hx with ⟨a, ha, rfl⟩
    refine ⟨⟨g * a.1 * g⁻¹, hA_norm.conj_mem a.1 a.2 g⟩, ?_, rfl⟩
    induction ha using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with ⟨b, rfl⟩
      exact Subgroup.subset_closure ⟨⟨g * b.1 * g⁻¹, hA_norm.conj_mem b.1 b.2 g⟩, Subtype.ext (by change g * b.1 ^ 4 * g⁻¹ = (g * b.1 * g⁻¹) ^ 4; rw [conj_pow])⟩
    | one =>
      have h1 : (⟨g * (1 : A).1 * g⁻¹, hA_norm.conj_mem _ A.one_mem g⟩ : A) = 1 := Subtype.ext (by simp)
      rw [h1]; exact A4_inA.one_mem
    | mul u v _ _ ihu ihv =>
      have hmul : (⟨g * (u * v).1 * g⁻¹, hA_norm.conj_mem _ (A.mul_mem u.2 v.2) g⟩ : A) =
          ⟨g * u.1 * g⁻¹, hA_norm.conj_mem u.1 u.2 g⟩ * ⟨g * v.1 * g⁻¹, hA_norm.conj_mem v.1 v.2 g⟩ :=
        Subtype.ext (by change g * (u.1 * v.1) * g⁻¹ = (g * u.1 * g⁻¹) * (g * v.1 * g⁻¹); group)
      rw [hmul]; exact A4_inA.mul_mem ihu ihv
    | inv u _ ihu =>
      have hinv : (⟨g * u⁻¹.1 * g⁻¹, hA_norm.conj_mem _ (inv_mem u.2) g⟩ : A) =
          (⟨g * u.1 * g⁻¹, hA_norm.conj_mem u.1 u.2 g⟩ : A)⁻¹ :=
        Subtype.ext (by change g * u.1⁻¹ * g⁻¹ = (g * u.1 * g⁻¹)⁻¹; group)
      rw [hinv]; exact A4_inA.inv_mem ihu
  let Z := Y2 ⧸ A4
  have hRZ : HasPropertyR Z := lem_2_1_basics_proved.1 A4 hRY2
  let AZ : Subgroup Z := A.map (QuotientGroup.mk' A4)
  have hAZ_norm : AZ.Normal := normal_map_mk'_35 A4 A
  have hAZ_ab : IsMulCommutative AZ := ⟨⟨fun ⟨_, a, ha, hae⟩ ⟨_, b, hb, hbe⟩ => by
    subst hae; subst hbe
    exact Subtype.ext (by
      have hcomm : a * b = b * a := congr_arg Subtype.val (hA_ab.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
      change QuotientGroup.mk (a * b) = QuotientGroup.mk (b * a)
      rw [hcomm])⟩⟩
  have hAZ_exp4 : ∀ a : AZ, a ^ 4 = 1 := fun ⟨_, a, ha, hae⟩ => by
    subst hae
    exact Subtype.ext (by
      change (QuotientGroup.mk a : Z) ^ 4 = 1
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨⟨a, ha⟩ ^ 4, Subgroup.subset_closure ⟨⟨a, ha⟩, rfl⟩, rfl⟩)
  -- Z ⧸ AZ ≃* H (card 6), and AZ ⧸ U ≃* V (card 4) where U := AZ^2!
  let πY2H : Y2 →* H := QuotientGroup.lift N'_X (QuotientGroup.mk' N) (fun x hx => by
    rcases hx with ⟨u, _, rfl⟩; exact (QuotientGroup.eq_one_iff u.1).mpr u.2)
  let πZH : Z →* H := QuotientGroup.lift A4 πY2H (fun y hy => by
    rcases hy with ⟨a, _, rfl⟩; rcases a.2 with ⟨n, hn, hna⟩
    change πY2H a.1 = 1; rw [← hna]
    change (QuotientGroup.mk n : H) = 1; exact (QuotientGroup.eq_one_iff n).mpr hn)
  have hπZH_surj : Function.Surjective πZH := fun h => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h; exact ⟨QuotientGroup.mk (QuotientGroup.mk x), rfl⟩
  have hπZH_ker : πZH.ker = AZ := by
    ext q; induction q using QuotientGroup.induction_on with | H y =>
    induction y using QuotientGroup.induction_on with | H x =>
    change (QuotientGroup.mk x : H) = 1 ↔ (QuotientGroup.mk (QuotientGroup.mk x) : Z) ∈ AZ
    rw [QuotientGroup.eq_one_iff]
    constructor
    · intro hx; exact ⟨QuotientGroup.mk x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨n, hn, rfl⟩, heq⟩
      rcases QuotientGroup.eq.mp heq with ⟨a, _, ha_eq⟩
      rcases a.2 with ⟨m, hm, hm_eq⟩
      change a.1 = (QuotientGroup.mk n : Y2)⁻¹ * QuotientGroup.mk x at ha_eq
      have hdiff : (QuotientGroup.mk (n⁻¹ * x) : Y2) = QuotientGroup.mk m := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← ha_eq, ← hm_eq]; rfl
      rcases QuotientGroup.eq.mp hdiff.symm with ⟨u, _, hu⟩
      rw [show x = n * m * u.1 by
        have : m⁻¹ * (n⁻¹ * x) = u.1 := hu.symm
        calc x = n * m * (m⁻¹ * (n⁻¹ * x)) := by group
          _ = n * m * u.1 := by rw [this]]
      exact N.mul_mem (N.mul_mem hn hm) u.2
  have hZ_card_eq : Nat.card Z = Nat.card AZ * 6 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup AZ
    rw [Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hπZH_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective πZH hπZH_surj)).toEquiv, hH_eq6, mul_comm] at h1; exact h1
  -- Map AZ →* V via X → Xbar, showing ker = U := AZ^2, so AZ / U ≃* V (card 4)!
  let U_AZ : Subgroup AZ := Subgroup.closure {y : AZ | ∃ a : AZ, y = a ^ 2}
  -- Define the canonical surjection `πZXbar : Z →* Xbar` directly since N'_X ≤ ΦN and A4 maps into ΦN!
  have hN'_le_ΦN : N'_X ≤ ΦN := by
    rintro _ ⟨u, hu, rfl⟩; exact ⟨u, commutator_le_frattini_35 hN_p hu, rfl⟩
  let πY2Xbar : Y2 →* Xbar := QuotientGroup.lift N'_X (QuotientGroup.mk' ΦN) (fun x hx => (QuotientGroup.eq_one_iff x).mpr (hN'_le_ΦN hx))
  have hA4_le_ker : A4 ≤ πY2Xbar.ker := by
    rintro _ ⟨a, ha, rfl⟩
    induction ha using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with ⟨b, rfl⟩; rcases b.2 with ⟨n, hn, hnb⟩
      change πY2Xbar (b.1 ^ 4) = 1; rw [map_pow, ← hnb]
      change (QuotientGroup.mk n : Xbar) ^ 4 = 1
      have h2 : (⟨QuotientGroup.mk n, ⟨n, hn, rfl⟩⟩ : V) ^ 2 = 1 := hV_exp _
      have h2' : (QuotientGroup.mk n : Xbar) ^ 2 = 1 := congr_arg Subtype.val h2
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2', one_pow]
    | one => simp
    | mul u v _ _ ihu ihv => exact πY2Xbar.ker.mul_mem ihu ihv
    | inv u _ ihu => exact πY2Xbar.ker.inv_mem ihu
  let πZXbar : Z →* Xbar := QuotientGroup.lift A4 πY2Xbar hA4_le_ker
  have hπZXbar_surj : Function.Surjective πZXbar := fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨QuotientGroup.mk (QuotientGroup.mk x), rfl⟩
  let fAZV : AZ →* V :=
    { toFun := fun a => ⟨πZXbar a.1, by
        rcases a with ⟨z, y, ⟨n, hn, hny⟩, hyz⟩; subst hyz; subst hny; exact ⟨n, hn, rfl⟩⟩
      map_one' := Subtype.ext (map_one πZXbar), map_mul' := fun a b => Subtype.ext (map_mul πZXbar a.1 b.1) }
  have hfAZV_surj : Function.Surjective fAZV := by
    rintro ⟨_, n, hn, rfl⟩; exact ⟨⟨QuotientGroup.mk (QuotientGroup.mk n), ⟨QuotientGroup.mk n, ⟨n, hn, rfl⟩, rfl⟩⟩, rfl⟩
  have hfAZV_ker : fAZV.ker = U_AZ := by
    apply le_antisymm
    · intro a ha
      -- If a ∈ ker fAZV, then a lifts to n ∈ frattini N! Since N/N' is abelian 2-group, frattini N / N' = (N/N')^2!
      -- Prove via frattini_le_of_quot_exp2 on N with kernel (fAZV.ker pulled back to N)!
      -- Even simpler: U_AZ ◁ AZ and AZ / U_AZ has exponent 2, so pullback of U_AZ to N has quotient of exponent 2,
      -- hence contains frattini N (by frattini_le_of_quot_exp2 hN_p)!
      let πNAZ : N →* AZ :=
        { toFun := fun n => ⟨QuotientGroup.mk (QuotientGroup.mk n.1), ⟨QuotientGroup.mk n.1, ⟨n.1, n.2, rfl⟩, rfl⟩⟩,
          map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
      have hπNAZ_surj : Function.Surjective πNAZ := by
        rintro ⟨_, _, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨⟨n, hn⟩, rfl⟩
      have hU_norm_AZ : U_AZ.Normal := ⟨fun u hu g => by rw [hAZ_ab.is_comm.comm g u]; simpa using hu⟩
      have hK_norm : (U_AZ.comap πNAZ).Normal := hU_norm_AZ.comap πNAZ
      have hfrat_le : frattini N ≤ U_AZ.comap πNAZ := frattini_le_of_quot_exp2 hN_p _ (fun q => by
        obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q; rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        change πNAZ (n ^ 2) ∈ U_AZ; rw [map_pow]; exact Subgroup.subset_closure ⟨πNAZ n, rfl⟩)
      obtain ⟨n, rfl⟩ := hπNAZ_surj a
      have hn_frat : n ∈ frattini N := by
        have h1 : (QuotientGroup.mk n.1 : Xbar) = 1 := congr_arg Subtype.val ha
        rcases (QuotientGroup.eq_one_iff n.1).mp h1 with ⟨u, hu, heq⟩
        exact (Subtype.ext heq : u = n) ▸ hu
      exact hfrat_le hn_frat
    · rw [Subgroup.closure_le]; rintro _ ⟨b, rfl⟩
      change fAZV (b ^ 2) = 1; rw [map_pow]; exact hV_exp (fAZV b)
  have hAZU_card : Nat.card (AZ ⧸ U_AZ) = 4 := by
    have : U_AZ.Normal := ⟨fun u hu g => by rw [hAZ_ab.is_comm.comm g u]; simpa using hu⟩
    rw [Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hfAZV_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective fAZV hfAZV_surj)).toEquiv, hV_eq4]
  -- Prove U_AZ = ⊥ (else |U_AZ| = 4, |AZ| = 16, |Z| = 96, ruled out by exp4_C4sq_exclusion)!
  have hUAZ_bot : U_AZ = ⊥ := by
    by_contra hU_ne
    let : CommGroup AZ := { (inferInstance : Group AZ) with mul_comm := hAZ_ab.is_comm.comm }
    let sqAZ : AZ →* AZ := { toFun := fun a => a ^ 2, map_one' := one_pow 2, map_mul' := fun a b => mul_pow a b 2 }
    have hU_eq_range : U_AZ = sqAZ.range := le_antisymm
      (by rw [Subgroup.closure_le]; rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩)
      (by rintro _ ⟨a, rfl⟩; exact Subgroup.subset_closure ⟨a, rfl⟩)
    -- Pick x3 ∈ Z of order 3!
    obtain ⟨x3, hx3_ord⟩ := exists_prime_orderOf_dvd_card' 3 (by rw [hZ_card_eq]; exact dvd_mul_of_dvd_right (by decide) _)
    have hx3_pow3 : x3 ^ 3 = 1 := hx3_ord ▸ pow_orderOf_eq_one x3
    -- x3 maps to a nontrivial element of H (of order 3), hence acts fixed-point-freely on V ≃* AZ/U_AZ!
    have hx3_fpf_V : ∀ v : V, actH (πZH x3) v = v → v = 1 := fun v hv => by
      have hord3 : orderOf (πZH x3) = 3 := by
        have hdvd : orderOf (πZH x3) ∣ 3 := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hx3_pow3, map_one])
        refine (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left fun h1 => ?_
        have hx3_AZ : x3 ∈ AZ := hπZH_ker ▸ orderOf_eq_one_iff.mp h1
        have h4 : x3 ^ 4 = 1 := congr_arg Subtype.val (hAZ_exp4 ⟨x3, hx3_AZ⟩)
        have : 3 ∣ 4 := hx3_ord ▸ orderOf_dvd_of_pow_eq_one h4; revert this; decide
      exact hD_fpf (πZH x3) hord3 v hv
    -- Conjugation by Z on AZ commutes with fAZV and acts via actH (πZH g) on V!
    have hfAZV_conj : ∀ (g : Z) (a : AZ),
        fAZV ⟨g * a.1 * g⁻¹, hAZ_norm.conj_mem a.1 a.2 g⟩ = actH (πZH g) (fAZV a) := fun g a => by
      induction g using QuotientGroup.induction_on with | H y =>
      induction y using QuotientGroup.induction_on with | H z =>
      rcases a with ⟨_, y0, ⟨n, hn, hny⟩, hya⟩; subst hya; subst hny
      apply Subtype.ext
      change (QuotientGroup.mk (z * n * z⁻¹) : Xbar) = (actH (QuotientGroup.mk z : H) ⟨QuotientGroup.mk n, ⟨n, hn, rfl⟩⟩).1
      rw [hactH_mk]; rfl
    -- Show |U_AZ| = 4: sqAZ factors through V (order 4) with x3-invariant kernel ≠ ⊤ (since U_AZ ≠ ⊥),
    -- and V has no proper nontrivial x3-invariant subgroup!
    have hU_card4 : Nat.card U_AZ = 4 := by
      have : U_AZ.Normal := ⟨fun u hu g => by rw [mul_comm g u]; simpa using hu⟩
      have hU_le_ker : U_AZ ≤ sqAZ.ker := by
        rw [hU_eq_range]; rintro _ ⟨a, rfl⟩; change (a ^ 2) ^ 2 = 1; rw [← pow_mul]; exact hAZ_exp4 a
      let sqBar : V →* U_AZ :=
        (MulEquiv.subgroupCongr hU_eq_range.symm).toMonoidHom.comp
          ((QuotientGroup.lift U_AZ sqAZ.rangeRestrict (fun a ha => by
            change sqAZ.rangeRestrict a = 1; exact Subtype.ext (hU_le_ker ha))).comp
            (((QuotientGroup.quotientMulEquivOfEq hfAZV_ker.symm).trans
              (QuotientGroup.quotientKerEquivOfSurjective fAZV hfAZV_surj)).symm.toMonoidHom))
      have hsqBar_apply : ∀ a : AZ, sqBar (fAZV a) = ⟨a ^ 2, Subgroup.subset_closure ⟨a, rfl⟩⟩ := fun a => by
        dsimp only [sqBar, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        have h1 : (((QuotientGroup.quotientMulEquivOfEq hfAZV_ker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective fAZV hfAZV_surj)).symm) (fAZV a) = QuotientGroup.mk a := by
          apply ((QuotientGroup.quotientMulEquivOfEq hfAZV_ker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective fAZV hfAZV_surj)).injective
          rw [MulEquiv.apply_symm_apply]; rfl
        rw [h1]; rfl
      have hsqBar_surj : Function.Surjective sqBar := fun ⟨u, hu⟩ => by
        rw [hU_eq_range] at hu; rcases hu with ⟨a, rfl⟩
        exact ⟨fAZV a, hsqBar_apply a⟩
      have hker_card : Nat.card sqBar.ker = 1 := by
        have hdvd4 : Nat.card sqBar.ker ∣ 4 := hV_eq4 ▸ Subgroup.card_subgroup_dvd_card sqBar.ker
        have hne4 : Nat.card sqBar.ker ≠ 4 := fun h4 => hU_ne (by
          have htop : sqBar.ker = ⊤ := Subgroup.eq_of_le_of_card_ge le_top (by rw [h4, Nat.card_congr Subgroup.topEquiv.toEquiv, hV_eq4])
          rw [eq_bot_iff]; intro u hu
          obtain ⟨v, hv⟩ := hsqBar_surj ⟨u, hu⟩
          have hv1 : sqBar v = 1 := (SetLike.ext_iff.mp htop v).mpr (Subgroup.mem_top v)
          exact congr_arg Subtype.val (hv.symm.trans hv1))
        have hne2 : Nat.card sqBar.ker ≠ 2 := fun h2 => by
          -- If |ker sqBar| = 2, its unique nonidentity element is fixed by actH (πZH x3) (since ker sqBar is x3-invariant!), contradicting hx3_fpf_V!
          have hker_x3 : ∀ v : V, v ∈ sqBar.ker → actH (πZH x3) v ∈ sqBar.ker := fun v hv => by
            obtain ⟨a, rfl⟩ := hfAZV_surj v
            rw [← hfAZV_conj x3 a]
            have h1 : sqBar (fAZV a) = 1 := hv
            have h1' : a ^ 2 = 1 := congr_arg Subtype.val ((hsqBar_apply a).symm.trans h1)
            have h1'' : a.1 ^ 2 = 1 := congr_arg Subtype.val h1'
            change sqBar (fAZV ⟨x3 * a.1 * x3⁻¹, hAZ_norm.conj_mem a.1 a.2 x3⟩) = 1
            rw [hsqBar_apply]; apply Subtype.ext; apply Subtype.ext
            change (x3 * a.1 * x3⁻¹) ^ 2 = 1; rw [conj_pow, h1'']; group
          have : Nontrivial sqBar.ker := Finite.one_lt_card_iff_nontrivial.mp (by omega : 1 < Nat.card sqBar.ker)
          obtain ⟨v0, hv0_ne1⟩ := exists_ne (1 : sqBar.ker)
          have hcv_ne1 : (⟨actH (πZH x3) v0.1, hker_x3 v0.1 v0.2⟩ : sqBar.ker) ≠ 1 := fun h =>
            hv0_ne1 (Subtype.ext ((actH (πZH x3)).injective ((congr_arg Subtype.val h).trans (map_one _).symm)))
          have hcv_eq : (⟨actH (πZH x3) v0.1, hker_x3 v0.1 v0.2⟩ : sqBar.ker) = v0 := by
            by_contra hne
            let emb : Fin 3 → sqBar.ker := ![1, v0, ⟨actH (πZH x3) v0.1, hker_x3 v0.1 v0.2⟩]
            have hemb_inj : Function.Injective emb := by
              intro i j hij; have hf3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
              rcases hf3 i with rfl | rfl | rfl <;> rcases hf3 j with rfl | rfl | rfl
              · rfl
              · exact absurd hij.symm hv0_ne1
              · exact absurd hij.symm hcv_ne1
              · exact absurd hij hv0_ne1
              · rfl
              · exact absurd hij.symm hne
              · exact absurd hij hcv_ne1
              · exact absurd hij hne
              · rfl
            have := Nat.card_le_card_of_injective emb hemb_inj
            rw [Nat.card_eq_fintype_card, Fintype.card_fin, h2] at this; omega
          exact hv0_ne1 (Subtype.ext (hx3_fpf_V v0.1 (congr_arg Subtype.val hcv_eq)))
        have hdvd4' : Nat.card sqBar.ker ∣ 2 ^ 2 := hdvd4
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd4' with ⟨j, hj2, hj⟩
        interval_cases j
        · exact hj
        · exact absurd hj hne2
        · exact absurd hj hne4
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup sqBar.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective sqBar hsqBar_surj).toEquiv, hker_card, mul_one, hV_eq4] at h1
      exact h1.symm
    have hAZ_card16 : Nat.card AZ = 16 := by
      have : U_AZ.Normal := ⟨fun u hu g => by rw [mul_comm g u]; simpa using hu⟩
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup U_AZ; rw [hAZU_card, hU_card4] at h1; omega
    have hZ_card96 : Nat.card Z = 96 := by rw [hZ_card_eq, hAZ_card16]
    have hx3_fpf_AZ : ∀ a : AZ, x3 * a.1 * x3⁻¹ = a.1 → a = 1 := fun a ha => by
      have hfa : fAZV a = 1 := hx3_fpf_V (fAZV a) (by
        rw [← hfAZV_conj x3 a]; congr 1; exact Subtype.ext ha)
      have haU : a ∈ U_AZ := hfAZV_ker ▸ hfa
      rw [hU_eq_range] at haU; rcases haU with ⟨b, rfl⟩
      -- Since b^2 = a is fixed by x3, fAZV (conj x3 b * b⁻¹) lies in ker(sqBar) = ⊥!
      have hsq_eq : (⟨x3 * b.1 * x3⁻¹, hAZ_norm.conj_mem b.1 b.2 x3⟩ * b⁻¹) ^ 2 = 1 := by
        rw [mul_pow, inv_pow]; apply Subtype.ext
        change (x3 * b.1 * x3⁻¹) ^ 2 * (b.1 ^ 2)⁻¹ = 1
        rw [conj_pow, show x3 * b.1 ^ 2 * x3⁻¹ = b.1 ^ 2 from ha, mul_inv_cancel]
      have hker_eq : U_AZ = sqAZ.ker := Subgroup.eq_of_le_of_card_ge
        (by rw [hU_eq_range]; rintro _ ⟨u, rfl⟩; change (u ^ 2) ^ 2 = 1; rw [← pow_mul]; exact hAZ_exp4 u)
        (by have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup sqAZ.ker
            rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange sqAZ).toEquiv, ← hU_eq_range, hU_card4, hAZ_card16] at h1; omega)
      have hdiffU : ⟨x3 * b.1 * x3⁻¹, hAZ_norm.conj_mem b.1 b.2 x3⟩ * b⁻¹ ∈ U_AZ :=
        (SetLike.ext_iff.mp hker_eq _).mpr hsq_eq
      have hfb_fix : actH (πZH x3) (fAZV b) = fAZV b := by
        rw [← hfAZV_conj x3 b]
        have h1 : fAZV (⟨x3 * b.1 * x3⁻¹, hAZ_norm.conj_mem b.1 b.2 x3⟩ * b⁻¹) = 1 :=
          (SetLike.ext_iff.mp hfAZV_ker _).mpr hdiffU
        rw [map_mul, map_inv] at h1; exact eq_of_mul_inv_eq_one h1
      have hfb1 : fAZV b = 1 := hx3_fpf_V (fAZV b) hfb_fix
      have hbU : b ∈ U_AZ := (SetLike.ext_iff.mp hfAZV_ker _).mp hfb1
      exact (SetLike.ext_iff.mp hker_eq _).mp hbU
    obtain ⟨PZ⟩ := (inferInstance : Nonempty (Sylow 2 Z))
    have hAZ_le_PZ : AZ ≤ (PZ : Subgroup Z) := (IsPGroup.of_card (n := 4) hAZ_card16).le_sylow_of_normal PZ
    have hPZ_card32 : Nat.card PZ = 32 := by
      have h1 := PZ.card_eq_multiplicity; change Nat.card PZ = pPart 2 (Nat.card Z) at h1
      rw [h1, hZ_card96]; unfold pPart
      have : (96 : ℕ) = 2 ^ 5 * 3 := by decide
      rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero]; rfl
    have hex_t : ∃ t : Z, t ∈ (PZ : Subgroup Z) ∧ t ∉ AZ := by
      by_contra hall; push Not at hall
      have hle : (PZ : Subgroup Z) ≤ AZ := fun z hz => hall z hz
      have := Subgroup.card_le_of_le hle; rw [hPZ_card32, hAZ_card16] at this; omega
    obtain ⟨t, ht_PZ, ht_notAZ⟩ := hex_t
    have ht_nt : ∃ a : AZ, ⟨t * a.1 * t⁻¹ * a.1⁻¹, AZ.mul_mem (hAZ_norm.conj_mem a.1 a.2 t) (inv_mem a.2)⟩ ∉ U_AZ := by
      by_contra hall; push Not at hall
      have hπt_ne1 : πZH t ≠ 1 := fun h => ht_notAZ (hπZH_ker ▸ h)
      apply hπt_ne1; apply hactH_inj; ext v
      obtain ⟨a, rfl⟩ := hfAZV_surj v
      rw [map_one]; change (actH (πZH t) (fAZV a)).1 = (fAZV a).1
      rw [← hfAZV_conj t a]
      have h1 : fAZV ⟨t * a.1 * t⁻¹ * a.1⁻¹, AZ.mul_mem (hAZ_norm.conj_mem a.1 a.2 t) (inv_mem a.2)⟩ = 1 :=
        (SetLike.ext_iff.mp hfAZV_ker _).mpr (hall a)
      have h2 : (⟨t * a.1 * t⁻¹ * a.1⁻¹, AZ.mul_mem (hAZ_norm.conj_mem a.1 a.2 t) (inv_mem a.2)⟩ : AZ) =
          ⟨t * a.1 * t⁻¹, hAZ_norm.conj_mem a.1 a.2 t⟩ * a⁻¹ := Subtype.ext rfl
      rw [h2, map_mul, map_inv] at h1
      exact congr_arg Subtype.val (eq_of_mul_inv_eq_one h1)
    exact exp4_C4sq_exclusion hRZ AZ hAZ_ab hAZ_exp4 hAZ_card16 hU_card4 hZ_card96 x3 hx3_ord hx3_fpf_AZ PZ hAZ_le_PZ t ht_PZ ht_notAZ ht_nt
  -- From U_AZ = ⊥, A^2 = A^4 in the finite abelian 2-group A, hence A^2 = ⊥, so Nat.card (Abelianization N) = 4!
  have hA_exp2 : ∀ a : A, a ^ 2 = 1 := by
    let : CommGroup A := { (inferInstance : Group A) with mul_comm := hA_ab.is_comm.comm }
    have hsq_in_A4 : ∀ a : A, a ^ 2 ∈ A4_inA := fun a => by
      have hu : (⟨QuotientGroup.mk a.1, ⟨a.1, a.2, rfl⟩⟩ : AZ) ^ 2 ∈ U_AZ :=
        Subgroup.subset_closure ⟨⟨QuotientGroup.mk a.1, ⟨a.1, a.2, rfl⟩⟩, rfl⟩
      rw [hUAZ_bot, Subgroup.mem_bot] at hu
      have h1 : (QuotientGroup.mk (a.1 ^ 2) : Z) = 1 := by
        rw [QuotientGroup.mk_pow]; exact congr_arg Subtype.val hu
      rcases (QuotientGroup.eq_one_iff (a.1 ^ 2)).mp h1 with ⟨b, hb, hba⟩
      exact (Subtype.ext hba : b = a ^ 2) ▸ hb
    -- Every element of A^2 is a square of an element of A^2! Since A is a finite 2-group, A^2 = ⊥!
    have hpow_step : ∀ (k : ℕ) (a : A), ∃ b : A, a ^ 2 = b ^ (2 ^ (k + 1)) := fun k => by
      induction k with
      | zero => intro a; exact ⟨a, by simp⟩
      | succ k ih =>
        intro a; obtain ⟨b, hb⟩ := ih a
        have hb4 : b ^ 2 ∈ A4_inA := hsq_in_A4 b
        have hA4_eq : ∀ u ∈ A4_inA, ∃ c : A, u = c ^ 4 := fun u hu => by
          induction hu using Subgroup.closure_induction with
          | mem x hx => exact hx
          | one => exact ⟨1, by simp⟩
          | mul x y _ _ hx hy =>
            rcases hx with ⟨c₁, rfl⟩; rcases hy with ⟨c₂, rfl⟩
            exact ⟨c₁ * c₂, (mul_pow c₁ c₂ 4).symm⟩
          | inv x _ hx =>
            rcases hx with ⟨c, rfl⟩
            exact ⟨c⁻¹, (inv_pow c 4).symm⟩
        obtain ⟨c, hc⟩ := hA4_eq (b ^ 2) hb4
        refine ⟨c, ?_⟩
        rw [hb, show 2 ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ'], pow_mul, hc, ← pow_mul,
          show 4 * 2 ^ k = 2 ^ (k + 1 + 1) by rw [pow_succ', pow_succ']; ring]
    obtain ⟨m, hm⟩ := hA_p.exists_card_eq
    intro a
    obtain ⟨b, hb⟩ := hpow_step m a
    have hb_pow : b ^ (2 ^ m) = 1 := by
      let _ : Fintype A := Fintype.ofFinite A
      have h1 := pow_card_eq_one (x := b); rwa [← Nat.card_eq_fintype_card, hm] at h1
    rw [hb, pow_succ, pow_mul, hb_pow, one_pow]
  have hAbN_card4 : Nat.card (Abelianization N) = 4 := by
    have hfrat_eq_comm : frattini N = commutator N := le_antisymm
      (frattini_le_of_quot_exp2 hN_p (commutator N) (fun q => by
        obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        have h1 : (Abelianization.of n) ^ 2 = 1 :=
          eAbN_A.injective (by rw [map_pow, map_one]; exact hA_exp2 (eAbN_A (Abelianization.of n)))
        rw [← map_pow] at h1
        exact (QuotientGroup.eq_one_iff (n ^ 2)).mp h1))
      (commutator_le_frattini_35 hN_p)
    change Nat.card (N ⧸ commutator N) = 4
    rw [← Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hfrat_eq_comm).toEquiv, Nat.card_congr eVN.toEquiv, hV_eq4]
  -- Step 7: Final trichotomy!
  by_cases hN_ab : IsMulCommutative N
  · -- N is abelian => commutator N = ⊥ => frattini N = ⊥ => ΦN = ⊥ => X ≃* Xbar ≃* S_4!
    left
    have hcomm_bot : commutator N = ⊥ := by
      rw [eq_bot_iff]; intro u hu
      have hle : commutator N ≤ ⊥ := by
        rw [← QuotientGroup.ker_mk' (⊥ : Subgroup N)]
        have : IsMulCommutative (N ⧸ (⊥ : Subgroup N)) := ⟨⟨fun a b => by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hN_ab.is_comm.comm x y]⟩⟩
        exact Abelianization.commutator_subset_ker (QuotientGroup.mk' (⊥ : Subgroup N))
      exact hle hu
    have hfrat_bot : frattini N = ⊥ := (le_antisymm
      (frattini_le_of_quot_exp2 hN_p (commutator N) (fun q => by
        obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        have h1 : (Abelianization.of n) ^ 2 = 1 :=
          eAbN_A.injective (by rw [map_pow, map_one]; exact hA_exp2 (eAbN_A (Abelianization.of n)))
        rw [← map_pow] at h1
        exact (QuotientGroup.eq_one_iff (n ^ 2)).mp h1))
      (commutator_le_frattini_35 hN_p)).trans hcomm_bot
    have hΦN_bot : ΦN = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨u, hu, hu_eq⟩
      have hu1 : u = 1 := (SetLike.ext_iff.mp hfrat_bot u).mp hu
      change u.1 = _ at hu_eq; rw [← hu_eq, hu1]; rfl
    obtain ⟨eS4⟩ := hXbar_iso_S4
    exact ⟨((QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hΦN_bot.symm)).trans eS4⟩
  · -- N is nonabelian with |N/N'| = 4! By Taussky's theorem, N is D, Q, or SD; only Q_8 admits an order-3 automorphism!
    right
    -- Pick x3 ∈ X of order 3 (since 6 = |H| ∣ |X|)!
    have h3_dvd_X : 3 ∣ Nat.card X := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
      rw [hH_eq6] at h1; exact (by decide : 3 ∣ 6).trans ⟨Nat.card N, h1⟩
    obtain ⟨x3, hx3_ord⟩ := exists_prime_orderOf_dvd_card' 3 h3_dvd_X
    have hx3_pow3 : x3 ^ 3 = 1 := hx3_ord ▸ pow_orderOf_eq_one x3
    have hx3_notN : x3 ∉ N := fun h => by
      obtain ⟨k, hk⟩ := hN_p.exists_orderOf_eq_pow ⟨x3, h⟩
      have h3 : 3 = 2 ^ k := by
        have h1 := orderOf_injective N.subtype Subtype.val_injective ⟨x3, h⟩
        change orderOf x3 = orderOf (⟨x3, h⟩ : N) at h1; rw [← hx3_ord, h1, hk]
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (show 3 ∣ 2 ^ k by rw [h3]); omega
    let αN : MulAut N :=
      { toFun := fun n => ⟨x3 * n.1 * x3⁻¹, (corePSubgroup_normal X 2).conj_mem n.1 n.2 x3⟩
        invFun := fun n => ⟨x3⁻¹ * n.1 * x3, by simpa [mul_assoc] using (corePSubgroup_normal X 2).conj_mem' n.1 n.2 x3⟩
        left_inv := fun n => Subtype.ext (by group), right_inv := fun n => Subtype.ext (by group)
        map_mul' := fun a b => Subtype.ext (by change x3 * (a.1 * b.1) * x3⁻¹ = (x3 * a.1 * x3⁻¹) * (x3 * b.1 * x3⁻¹); group) }
    have hαN3 : αN ^ 3 = 1 := by
      have hpow : ∀ k : ℕ, ∀ n : N, ((αN ^ k) n).1 = x3 ^ k * n.1 * (x3 ^ k)⁻¹ := fun k => by
        induction k with
        | zero => intro n; simp
        | succ k ih =>
          intro n; rw [pow_succ', MulAut.mul_apply, pow_succ']
          change x3 * ((αN ^ k) n).1 * x3⁻¹ = (x3 * x3 ^ k) * n.1 * (x3 * x3 ^ k)⁻¹
          rw [ih]; group
      apply MulEquiv.ext; intro n; apply Subtype.ext; change ((αN ^ 3) n).1 = n.1
      exact (hpow 3 n).trans (by rw [hx3_pow3]; group)
    have hαN_nt_ab : ∃ n : N, Abelianization.of (αN n) ≠ Abelianization.of n := by
      by_contra hall; push Not at hall
      apply hx3_notN; apply hH_faith x3; intro n
      have hcomm : n⁻¹ * αN n ∈ commutator N := QuotientGroup.eq.mp (hall n).symm
      have hcomm' : αN n * n⁻¹ ∈ commutator N := by
        have h1 : αN n * n⁻¹ = n * (n⁻¹ * αN n) * n⁻¹ := by group
        rw [h1]; exact Subgroup.Normal.conj_mem inferInstance _ hcomm n
      exact ⟨αN n * n⁻¹, commutator_le_frattini_35 hN_p hcomm', rfl⟩
    have hN_iso_Q8 : Nonempty (N ≃* QuaternionGroup 2) := by
      rcases taussky_theorem hN_p hN_ab hAbN_card4 with ⟨n, hn3, ⟨eD⟩⟩ | ⟨n, hn3, ⟨eQ⟩⟩ | ⟨n, hn4, ⟨eSD⟩⟩
      · exfalso
        let β : MulAut (DihedralGroup (2 ^ (n - 1))) := eD.symm.trans (αN.trans eD)
        have hβ3 : β ^ 3 = 1 := by
          have hpow : ∀ k : ℕ, β ^ k = eD.symm.trans ((αN ^ k).trans eD) := fun k => by
            induction k with | zero => ext z; simp | succ k ih => rw [pow_succ', ih, pow_succ']; ext z; simp [β]
          rw [hpow 3, hαN3]; ext z; simp
        obtain ⟨u, hu⟩ := hαN_nt_ab
        refine no_order3_aut_dihedral hn3 β hβ3 ⟨eD u, fun h => hu ?_⟩
        change QuotientGroup.mk (β (eD u)) = QuotientGroup.mk (eD u) at h
        change QuotientGroup.mk (αN u) = QuotientGroup.mk u
        rw [QuotientGroup.eq] at h ⊢
        have hchar : (commutator (DihedralGroup (2 ^ (n - 1)))).comap eD.toMonoidHom = commutator N := le_antisymm
          (fun z hz => by
            have h1 : Abelianization.of (eD z) = 1 := (QuotientGroup.eq_one_iff (eD z)).mpr hz
            have h2 := congr_arg (Abelianization.map eD.symm.toMonoidHom) h1
            rw [Abelianization.map_of, map_one] at h2
            have h3 : Abelianization.of z = 1 := by simpa using h2
            exact (QuotientGroup.eq_one_iff z).mp h3)
          (fun z hz => by
            have h1 : Abelianization.of z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
            have h2 := congr_arg (Abelianization.map eD.toMonoidHom) h1
            rw [Abelianization.map_of, map_one] at h2
            exact (QuotientGroup.eq_one_iff (eD z)).mp h2)
        have hmem : (β (eD u))⁻¹ * eD u ∈ commutator (DihedralGroup (2 ^ (n - 1))) := h
        have hmem' : eD ((αN u)⁻¹ * u) ∈ commutator (DihedralGroup (2 ^ (n - 1))) := by
          simpa [β, map_mul, map_inv] using hmem
        exact (SetLike.ext_iff.mp hchar ((αN u)⁻¹ * u)).mp hmem'
      · have hαN_ne1 : αN ≠ 1 := fun h1 => by
          obtain ⟨u, hu⟩ := hαN_nt_ab; exact hu (by rw [h1]; rfl)
        have hm2 : 2 ≤ n - 1 := by omega
        have heq_sub : n - 2 = (n - 1) - 1 := by omega
        let eQ' : N ≃* QuaternionGroup (2 ^ ((n - 1) - 1)) := heq_sub ▸ eQ
        have hm := (quaternion_odd_aut_forces_Q8 hm2 Nat.prime_three (by decide) eQ' αN hαN_ne1 hαN3).2
        have hn_eq3 : n = 3 := by omega
        subst hn_eq3; exact ⟨eQ⟩
      · exfalso
        let β : MulAut (SemidihedralGroup n hn4) := eSD.symm.trans (αN.trans eSD)
        have hβ3 : β ^ 3 = 1 := by
          have hpow : ∀ k : ℕ, β ^ k = eSD.symm.trans ((αN ^ k).trans eSD) := fun k => by
            induction k with
            | zero => apply MulEquiv.ext; intro z; simp
            | succ k ih =>
              rw [pow_succ', ih, pow_succ']; apply MulEquiv.ext; intro z
              change eSD (αN (eSD.symm (eSD ((αN ^ k) (eSD.symm z))))) = eSD ((αN * αN ^ k) (eSD.symm z))
              rw [eSD.symm_apply_apply]; rfl
          rw [hpow 3, hαN3]; apply MulEquiv.ext; intro z; simp
        obtain ⟨u, hu⟩ := hαN_nt_ab
        refine no_order3_aut_semidihedral hn4 β hβ3 ⟨eSD u, fun h => hu ?_⟩
        change QuotientGroup.mk (β (eSD u)) = QuotientGroup.mk (eSD u) at h
        change QuotientGroup.mk (αN u) = QuotientGroup.mk u
        rw [QuotientGroup.eq] at h ⊢
        have hchar : (commutator (SemidihedralGroup n hn4)).comap eSD.toMonoidHom = commutator N := le_antisymm
          (fun z hz => by
            have h1 : Abelianization.of (eSD z) = 1 := (QuotientGroup.eq_one_iff (eSD z)).mpr hz
            have h2 := congr_arg (Abelianization.map eSD.symm.toMonoidHom) h1
            rw [Abelianization.map_of, map_one] at h2
            have h3 : Abelianization.of z = 1 := by simpa using h2
            exact (QuotientGroup.eq_one_iff z).mp h3)
          (fun z hz => by
            have h1 : Abelianization.of z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
            have h2 := congr_arg (Abelianization.map eSD.toMonoidHom) h1
            rw [Abelianization.map_of, map_one] at h2
            exact (QuotientGroup.eq_one_iff (eSD z)).mp h2)
        have hmem : (β (eSD u))⁻¹ * eSD u ∈ commutator (SemidihedralGroup n hn4) := h
        have hmem' : eSD ((αN u)⁻¹ * u) ∈ commutator (SemidihedralGroup n hn4) := by
          simpa [β, map_mul, map_inv] using hmem
        exact (SetLike.ext_iff.mp hchar ((αN u)⁻¹ * u)).mp hmem'
    obtain ⟨eQ8⟩ := hN_iso_Q8
    have hX_card48 : Nat.card X = 48 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
      have hN8 : Nat.card N = 8 := by rw [Nat.card_congr eQ8.toEquiv, Nat.card_eq_fintype_card]; decide
      rw [hH_eq6, hN8] at h1; omega
    exact q8_by_s3_iso_gl2_or_2m hX_card48 N eQ8 hH_na (fun g hg => hH_faith g fun n => by
      rw [hg n, mul_inv_cancel]; exact ΦN.one_mem)

set_option maxHeartbeats 800000 in
/-- Modular Step 4–5 of Proposition 3.5: given opaque `Xbar` with normal elementary abelian
2-subgroup `V = V₀ ⊕ V₁` and quotient `H ≃* Xbar / V` acting via `actH`, proves `|V| = 4`,
`|H| = 6`, `|D| = 3`, `H` nonabelian, `V₀ = ⊥`, and `Xbar ≃* S₄`. -/
private lemma prop35_step4_V1_and_H_iso
    (Xbar : Type) [Group Xbar] [Finite Xbar] (hRXbar : HasPropertyR Xbar)
    (V : Subgroup Xbar) [hV_norm : V.Normal] (hV_p : IsPGroup 2 V)
    (hV_ab : IsMulCommutative V) (hV_exp : ∀ v : V, v ^ 2 = 1)
    (H : Type) [Group H] [Finite H] (eXbarV_H : (Xbar ⧸ V) ≃* H) (h2_dvd_H : 2 ∣ Nat.card H)
    (D : Subgroup H) [hD_norm : D.Normal] (hD_odd : Nat.Coprime (Nat.card D) 2) (hD_ne_bot : D ≠ ⊥)
    (B : Subgroup H) [hB_norm : B.Normal] (hB_odd : Nat.Coprime (Nat.card B) 2)
    (hHB_ab : IsMulCommutative (H ⧸ B)) (hHB_2p : IsPGroup 2 (H ⧸ B)) (hHB_nt : Nontrivial (H ⧸ B))
    (actH : H →* MulAut V)
    (hactH_Xbar : ∀ (g : Xbar) (v : V), (actH (eXbarV_H (QuotientGroup.mk g)) v).1 = g * v.1 * g⁻¹)
    (V0 V1 : Subgroup V)
    (hV0_iff : ∀ v : V, v ∈ V0 ↔ ∀ b : D, actH b.1 v = v)
    (hV01_bot : V0 ⊓ V1 = ⊥) (hV01_top : V0 ⊔ V1 = ⊤) (hV0_le2 : Nat.card V0 ≤ 2)
    (hV0_H_inv : ∀ (h : H) (v : V), v ∈ V0 → actH h v ∈ V0)
    (hV0_triv : ∀ (h : H) (v : V), v ∈ V0 → actH h v = v)
    (hV1_H_inv : ∀ (h : H) (v : V), v ∈ V1 → actH h v ∈ V1)
    (hH_faith_V1 : ∀ h : H, (∀ v : V1, actH h v.1 = v.1) → h = 1)
    (hV1_ge4 : 4 ≤ Nat.card V1) :
    Nat.card V = 4 ∧ Nat.card H = 6 ∧ Nat.card D = 3 ∧ ¬ IsMulCommutative H ∧
      V0 = ⊥ ∧ Nonempty (Xbar ≃* Equiv.Perm (Fin 4)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : CommGroup V := { (inferInstance : Group V) with mul_comm := hV_ab.is_comm.comm }
  let V0_bar : Subgroup Xbar := V0.map V.subtype
  have hV0_bar_norm : V0_bar.Normal := by
    constructor; intro x hx g; rcases hx with ⟨v, hv0, rfl⟩
    exact ⟨actH (eXbarV_H (QuotientGroup.mk g)) v, hV0_H_inv _ v hv0, hactH_Xbar g v⟩
  let V1_Xbar : Subgroup Xbar := V1.map V.subtype
  have hV1_Xbar_norm : V1_Xbar.Normal := by
    constructor; intro x hx g; rcases hx with ⟨v, hv1, rfl⟩
    exact ⟨actH (eXbarV_H (QuotientGroup.mk g)) v, hV1_H_inv _ v hv1, hactH_Xbar g v⟩
  let Y := Xbar ⧸ V0_bar
  have hRY : HasPropertyR Y := lem_2_1_basics_proved.1 V0_bar hRXbar
  let V1_bar : Subgroup Y := V1_Xbar.map (QuotientGroup.mk' V0_bar)
  have hV1_bar_norm : V1_bar.Normal := normal_map_mk'_35 V0_bar V1_Xbar
  let fV1 : V1 →* V1_bar :=
    { toFun := fun v => ⟨QuotientGroup.mk v.1.1, ⟨v.1.1, ⟨v.1, v.2, rfl⟩, rfl⟩⟩
      map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
  have hfV1_bij : Function.Bijective fV1 := by
    refine ⟨?_, by rintro ⟨_, _, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩⟩
    rw [injective_iff_map_eq_one]; intro v hv
    rcases (QuotientGroup.eq_one_iff v.1.1).mp (congr_arg Subtype.val hv) with ⟨u, hu0, hu_eq⟩
    have hbot : v.1 ∈ V0 ⊓ V1 := ⟨(Subtype.ext hu_eq.symm : v.1 = u) ▸ hu0, v.2⟩
    rw [hV01_bot, Subgroup.mem_bot] at hbot; exact Subtype.ext hbot
  let eV1 : V1 ≃* V1_bar := MulEquiv.ofBijective fV1 hfV1_bij
  let πYH : Y →* H := QuotientGroup.lift V0_bar (eXbarV_H.toMonoidHom.comp (QuotientGroup.mk' V)) (fun x hx => by
    rcases hx with ⟨v, _, rfl⟩; change eXbarV_H (QuotientGroup.mk v.1) = 1
    rw [(QuotientGroup.eq_one_iff v.1).mpr v.2, map_one])
  have hπYH_surj : Function.Surjective πYH := fun h => by
    obtain ⟨q, rfl⟩ := eXbarV_H.surjective h; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨QuotientGroup.mk g, rfl⟩
  have hπYH_ker : πYH.ker = V1_bar := by
    ext q; induction q using QuotientGroup.induction_on with
    | H g =>
      simp only [MonoidHom.mem_ker, πYH, V1_bar, V1_Xbar, Subgroup.mem_map]
      constructor
      · intro hg
        have hgV : g ∈ V := (QuotientGroup.eq_one_iff g).mp (eXbarV_H.injective (hg.trans (map_one eXbarV_H).symm))
        have hmem : (⟨g, hgV⟩ : V) ∈ ((V0 ⊔ V1 : Subgroup V) : Set V) := hV01_top ▸ Subgroup.mem_top _
        rw [Subgroup.normal_mul V0 V1] at hmem
        rcases Set.mem_mul.mp hmem with ⟨u, hu0, w, hw1, huw⟩
        refine ⟨w.1, ⟨w, hw1, rfl⟩, QuotientGroup.eq.mpr ?_⟩
        have hdiff : w.1⁻¹ * g = u.1 := by
          have h1 : u.1 * w.1 = g := by simpa using congr_arg Subtype.val huw
          have hcomm : u.1 * w.1 = w.1 * u.1 := by simpa using congr_arg Subtype.val (mul_comm u w)
          rw [← h1, hcomm]; group
        rw [hdiff]; exact ⟨u, hu0, rfl⟩
      · rintro ⟨_, ⟨v, _, rfl⟩, heq⟩
        rcases QuotientGroup.eq.mp heq with ⟨u, _, hu⟩
        change u.1 = v.1⁻¹ * g at hu
        have hgV : g ∈ V := by rw [show g = v.1 * u.1 by rw [hu]; group]; exact V.mul_mem v.2 u.2
        change eXbarV_H (QuotientGroup.mk g) = 1
        rw [show (QuotientGroup.mk g : Xbar ⧸ V) = 1 from (QuotientGroup.eq_one_iff g).mpr hgV, map_one]
  let eYV1_H : (Y ⧸ V1_bar) ≃* H :=
    (QuotientGroup.quotientMulEquivOfEq hπYH_ker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective πYH hπYH_surj)
  -- Split Y = V1_bar ⋊ L via Schur-Zassenhaus + Frattini on preD := πYH⁻¹(D)!
  let preD : Subgroup Y := D.comap πYH
  have hpreD_norm : preD.Normal := hD_norm.comap πYH
  have hV1_le_preD : V1_bar ≤ preD := by rw [← hπYH_ker]; intro y hy; change πYH y ∈ D; rw [hy]; exact D.one_mem
  let V1_in_preD : Subgroup preD := V1_bar.subgroupOf preD
  have : V1_in_preD.Normal := Subgroup.normal_subgroupOf
  have : IsMulCommutative V1_in_preD := by
    let e : V1_in_preD ≃* V1_bar :=
      { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun y => ⟨⟨y.1, hV1_le_preD y.2⟩, y.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
    have hV1_ab : IsMulCommutative V1 := ⟨⟨fun a b => Subtype.ext (hV_ab.is_comm.comm a.1 b.1)⟩⟩
    have hV1bar_ab : IsMulCommutative V1_bar := ⟨⟨fun a b => eV1.symm.injective (by rw [map_mul, map_mul]; exact hV1_ab.is_comm.comm _ _)⟩⟩
    exact ⟨⟨fun a b => e.injective (by rw [map_mul, map_mul]; exact hV1bar_ab.is_comm.comm _ _)⟩⟩
  have hV1_in_preD_card : Nat.card V1_in_preD = Nat.card V1 := by
    let e : V1_in_preD ≃ V1_bar :=
      { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun y => ⟨⟨y.1, hV1_le_preD y.2⟩, y.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr e, ← Nat.card_congr eV1.toEquiv]
  have hV1_in_preD_idx : V1_in_preD.index = Nat.card D := by
    let f : preD →* D := { toFun := fun y => ⟨πYH y.1, y.2⟩, map_one' := Subtype.ext (map_one _), map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
    have hf_surj : Function.Surjective f := fun ⟨d, hd⟩ => by
      obtain ⟨y, hy⟩ := hπYH_surj d
      exact ⟨⟨y, by change πYH y ∈ D; rwa [hy]⟩, Subtype.ext hy⟩
    have hf_ker : f.ker = V1_in_preD := by
      ext y; simp only [MonoidHom.mem_ker, Subtype.ext_iff, f, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_one,
        V1_in_preD, Subgroup.mem_subgroupOf, ← hπYH_ker]
    rw [Subgroup.index_eq_card, Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)).toEquiv]
  have hcop_preD : Nat.Coprime (Nat.card V1_in_preD) V1_in_preD.index := by
    rw [hV1_in_preD_card, hV1_in_preD_idx]
    obtain ⟨k, hk⟩ := (hV_p.to_subgroup V1).exists_card_eq; rw [hk]; exact hD_odd.symm.pow_left k
  obtain ⟨D0, hD0_comp⟩ := Subgroup.exists_right_complement'_of_coprime hcop_preD
  let Dtilde : Subgroup Y := D0.map preD.subtype
  let L : Subgroup Y := Subgroup.normalizer (Dtilde : Set Y)
  have hconj_Y : ∀ (g : Y) (v : V1), eV1 ⟨actH (πYH g) v.1, hV1_H_inv (πYH g) v.1 v.2⟩ =
      ⟨g * (eV1 v).1 * g⁻¹, hV1_bar_norm.conj_mem (eV1 v).1 (eV1 v).2 g⟩ := fun g v => by
    induction g using QuotientGroup.induction_on with | H x =>
    apply Subtype.ext
    change (QuotientGroup.mk ((actH (eXbarV_H (QuotientGroup.mk x)) v.1).1) : Y) =
      QuotientGroup.mk (x * v.1.1 * x⁻¹)
    rw [hactH_Xbar]
  have hV1L_bot : V1_bar ⊓ L = ⊥ := by
    rw [eq_bot_iff]; intro y ⟨hyV1, hyL⟩
    have hV1D_bot : V1_bar ⊓ Dtilde = ⊥ := by
      rw [eq_bot_iff]; rintro z ⟨hz1, ⟨w, hw0, hwz⟩⟩
      change w.1 = z at hwz; subst hwz
      have hbot := hD0_comp.disjoint.eq_bot
      have : w ∈ V1_in_preD ⊓ D0 := ⟨hz1, hw0⟩; rw [hbot, Subgroup.mem_bot] at this; exact congr_arg Subtype.val this
    have hy_cent : ∀ d : Dtilde, d.1 * y * d.1⁻¹ = y := fun d => by
      have hcomm : d.1 * y * d.1⁻¹ * y⁻¹ ∈ V1_bar ⊓ Dtilde := by
        refine ⟨V1_bar.mul_mem (hV1_bar_norm.conj_mem y hyV1 d.1) (V1_bar.inv_mem hyV1), ?_⟩
        have h1 : y * d.1⁻¹ * y⁻¹ ∈ Dtilde := (Subgroup.mem_normalizer_iff.mp hyL d.1⁻¹).mp (inv_mem d.2)
        simpa [mul_assoc] using Dtilde.mul_mem d.2 h1
      rw [hV1D_bot, Subgroup.mem_bot] at hcomm
      calc d.1 * y * d.1⁻¹ = (d.1 * y * d.1⁻¹ * y⁻¹) * y := by group
        _ = y := by rw [hcomm, one_mul]
    have hπD_surj : ∀ b : D, ∃ d : Dtilde, πYH d.1 = b.1 := fun b => by
      obtain ⟨u, hu⟩ := hπYH_surj b.1
      have hu_preD : u ∈ preD := by change πYH u ∈ D; rw [hu]; exact b.2
      have hmem : (⟨u, hu_preD⟩ : preD) ∈ ((V1_in_preD ⊔ D0 : Subgroup preD) : Set preD) := by
        rw [hD0_comp.sup_eq_top]; trivial
      rw [Subgroup.normal_mul V1_in_preD D0] at hmem
      rcases Set.mem_mul.mp hmem with ⟨v, hv, w, hw, hvw⟩
      refine ⟨⟨w.1, ⟨w, hw, rfl⟩⟩, ?_⟩
      have h1 := congr_arg (fun z : preD => πYH z.1) hvw
      have hv1 : πYH v.1 = 1 := (SetLike.ext_iff.mp hπYH_ker v.1).mpr hv
      rw [Subgroup.coe_mul, map_mul, hv1, one_mul] at h1; exact h1.trans hu
    let v := eV1.symm ⟨y, hyV1⟩
    have hv_fix : ∀ b : D, actH b.1 v.1 = v.1 := fun b => by
      obtain ⟨d, hd⟩ := hπD_surj b
      have h1 : eV1 ⟨actH b.1 v.1, hV1_H_inv b.1 v.1 v.2⟩ =
          eV1 ⟨actH (πYH d.1) v.1, hV1_H_inv (πYH d.1) v.1 v.2⟩ := by
        congr 1; exact Subtype.ext (by rw [hd])
      have h2 : (eV1 ⟨actH b.1 v.1, hV1_H_inv b.1 v.1 v.2⟩).1 = y := by
        rw [h1, hconj_Y d.1 v]
        change d.1 * (eV1 (eV1.symm ⟨y, hyV1⟩)).1 * d.1⁻¹ = y
        rw [eV1.apply_symm_apply]; exact hy_cent d
      exact congr_arg Subtype.val (eV1.injective ((Subtype.ext h2).trans (eV1.apply_symm_apply ⟨y, hyV1⟩).symm))
    have hv_bot : v.1 ∈ V0 ⊓ V1 := ⟨(hV0_iff v.1).mpr hv_fix, v.2⟩
    rw [hV01_bot, Subgroup.mem_bot] at hv_bot
    have hv_eq1 : v = 1 := Subtype.ext hv_bot
    have : (⟨y, hyV1⟩ : V1_bar) = 1 := by
      rw [← eV1.apply_symm_apply ⟨y, hyV1⟩]; change eV1 v = 1; rw [hv_eq1, map_one]
    exact congr_arg Subtype.val this
  have hV1L_top : V1_bar ⊔ L = ⊤ := by
    rw [eq_top_iff]; intro g _
    let D1' : Subgroup preD := (Dtilde.map (MulAut.conj g).toMonoidHom).subgroupOf preD
    have hD1'_comp : V1_in_preD.IsComplement' D1' := by
      have hdisj : Disjoint V1_in_preD D1' := by
        rw [Subgroup.disjoint_def]; intro x hx1 hxD
        rcases hxD with ⟨z, ⟨w, hw0, rfl⟩, hgw⟩
        have hzg : w.1 = g⁻¹ * x.1 * g := by change g * w.1 * g⁻¹ = x.1 at hgw; rw [← hgw]; group
        have hwV1 : w.1 ∈ V1_bar := hzg ▸ (by simpa [mul_assoc] using hV1_bar_norm.conj_mem' x.1 hx1 g)
        have hbot := hD0_comp.disjoint.eq_bot
        have : w ∈ V1_in_preD ⊓ D0 := ⟨hwV1, hw0⟩; rw [hbot, Subgroup.mem_bot] at this
        have hw1 : w.1 = 1 := congr_arg Subtype.val this
        have hgx1 : g * w.1 * g⁻¹ = x.1 := hgw
        exact Subtype.ext (by change x.1 = 1; rw [← hgx1, hw1]; group)
      rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
      refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => ?_, fun x => ?_⟩
      · change a₁.1 * b₁.1 = a₂.1 * b₂.1 at h
        have hmem : a₂.1⁻¹ * a₁.1 ∈ V1_in_preD ⊓ D1' := ⟨V1_in_preD.mul_mem (inv_mem a₂.2) a₁.2, by
          rw [show a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ from eq_mul_inv_of_mul_eq (by
            calc a₂.1⁻¹ * a₁.1 * b₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) := by group
              _ = a₂.1⁻¹ * (a₂.1 * b₂.1) := by rw [h]
              _ = b₂.1 := by group)]
          exact D1'.mul_mem b₂.2 (inv_mem b₁.2)⟩
        rw [hdisj.eq_bot, Subgroup.mem_bot] at hmem
        have ha : a₁ = a₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
        subst ha; exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
      · have hgx : g⁻¹ * x.1 * g ∈ preD := by simpa [mul_assoc] using hpreD_norm.conj_mem' x.1 x.2 g
        have hmem : (⟨g⁻¹ * x.1 * g, hgx⟩ : preD) ∈ ((V1_in_preD ⊔ D0 : Subgroup preD) : Set preD) :=
          hD0_comp.sup_eq_top ▸ Subgroup.mem_top _
        rw [Subgroup.normal_mul V1_in_preD D0] at hmem
        rcases Set.mem_mul.mp hmem with ⟨v, hv, w, hw, hvw⟩
        have hx_eq : x.1 = (g * v.1 * g⁻¹) * (g * w.1 * g⁻¹) := by
          have := congr_arg Subtype.val hvw; change v.1 * w.1 = g⁻¹ * x.1 * g at this
          calc x.1 = g * (g⁻¹ * x.1 * g) * g⁻¹ := by group
            _ = g * (v.1 * w.1) * g⁻¹ := by rw [← this]
            _ = (g * v.1 * g⁻¹) * (g * w.1 * g⁻¹) := by group
        exact ⟨(⟨⟨g * v.1 * g⁻¹, hpreD_norm.conj_mem v.1 v.2 g⟩, hV1_bar_norm.conj_mem v.1 hv g⟩,
          ⟨⟨g * w.1 * g⁻¹, hpreD_norm.conj_mem w.1 w.2 g⟩, ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩⟩), Subtype.ext hx_eq.symm⟩
    obtain ⟨v, hv_conj⟩ := exists_conj_complement_of_abelian_coprime V1_in_preD hcop_preD D0 D1' hD0_comp hD1'_comp
    have hvg_L : v.1.1⁻¹ * g ∈ L := by
      rw [Subgroup.mem_normalizer_iff]; intro z
      constructor
      · rintro ⟨w, hw0, rfl⟩
        have hmem : (⟨g * w.1 * g⁻¹, hpreD_norm.conj_mem w.1 w.2 g⟩ : preD) ∈ D1' := ⟨w.1, ⟨w, hw0, rfl⟩, rfl⟩
        rw [← hv_conj] at hmem; rcases hmem with ⟨w2, hw2, heq⟩
        have h2 : v.1.1⁻¹ * g * w.1 * (v.1.1⁻¹ * g)⁻¹ = w2.1 := by
          have := congr_arg Subtype.val heq; change v.1.1 * w2.1 * v.1.1⁻¹ = g * w.1 * g⁻¹ at this
          have hinv : (v.1.1⁻¹ * g)⁻¹ = g⁻¹ * v.1.1 :=
            (eq_inv_of_mul_eq_one_left (show (g⁻¹ * v.1.1) * (v.1.1⁻¹ * g) = 1 by group)).symm
          rw [hinv]
          calc v.1.1⁻¹ * g * w.1 * (g⁻¹ * v.1.1) = v.1.1⁻¹ * (g * w.1 * g⁻¹) * v.1.1 := by group
            _ = v.1.1⁻¹ * (v.1.1 * w2.1 * v.1.1⁻¹) * v.1.1 := by rw [← this]
            _ = w2.1 := by group
        change v.1.1⁻¹ * g * w.1 * (v.1.1⁻¹ * g)⁻¹ ∈ Dtilde
        rw [h2]; exact ⟨w2, hw2, rfl⟩
      · rintro ⟨w2, hw2, h2⟩
        have h1 : (⟨v.1.1 * w2.1 * v.1.1⁻¹, hpreD_norm.conj_mem w2.1 w2.2 v.1.1⟩ : preD) ∈ D1' := hv_conj ▸ ⟨w2, hw2, rfl⟩
        rcases h1 with ⟨_, ⟨w, hw0, rfl⟩, hu⟩
        have hz_eq : z = w.1 := by
          change g * w.1 * g⁻¹ = v.1.1 * w2.1 * v.1.1⁻¹ at hu
          change w2.1 = v.1.1⁻¹ * g * z * (v.1.1⁻¹ * g)⁻¹ at h2
          have hinv : (v.1.1⁻¹ * g)⁻¹ = g⁻¹ * v.1.1 :=
            (eq_inv_of_mul_eq_one_left (show (g⁻¹ * v.1.1) * (v.1.1⁻¹ * g) = 1 by group)).symm
          rw [hinv] at h2
          calc z = g⁻¹ * v.1.1 * (v.1.1⁻¹ * g * z * (g⁻¹ * v.1.1)) * v.1.1⁻¹ * g := by group
            _ = g⁻¹ * v.1.1 * w2.1 * v.1.1⁻¹ * g := by rw [← h2]
            _ = g⁻¹ * (v.1.1 * w2.1 * v.1.1⁻¹) * g := by group
            _ = g⁻¹ * (g * w.1 * g⁻¹) * g := by rw [← hu]
            _ = w.1 := by group
        rw [hz_eq]; exact ⟨w, hw0, rfl⟩
    rw [show g = v.1.1 * (v.1.1⁻¹ * g) by group]; exact Subgroup.mul_mem_sup v.2 hvg_L
  let πLH : L →* H := πYH.comp L.subtype
  have hπLH_bij : Function.Bijective πLH := by
    refine ⟨?_, fun h => ?_⟩
    · rw [injective_iff_map_eq_one]; intro l hl
      have : l.1 ∈ V1_bar ⊓ L := ⟨hπYH_ker ▸ hl, l.2⟩
      rw [hV1L_bot, Subgroup.mem_bot] at this; exact Subtype.ext this
    · obtain ⟨y, hy⟩ := hπYH_surj h
      have hmem : y ∈ ((V1_bar ⊔ L : Subgroup Y) : Set Y) := hV1L_top ▸ Subgroup.mem_top y
      rw [Subgroup.normal_mul V1_bar L] at hmem; rcases Set.mem_mul.mp hmem with ⟨v, hv, l, hl, rfl⟩
      refine ⟨⟨l, hl⟩, ?_⟩
      have hv1 : πYH v = 1 := (SetLike.ext_iff.mp hπYH_ker v).mpr hv
      change πYH l = h; rw [← hy, map_mul, hv1, one_mul]
  let eLH : L ≃* H := MulEquiv.ofBijective πLH hπLH_bij
  obtain ⟨T⟩ := (inferInstance : Nonempty (Sylow 2 L))
  let T_Y : Subgroup Y := (T : Subgroup L).map L.subtype
  let Q_Y : Subgroup Y := V1_bar ⊔ T_Y
  have hQY_card : Nat.card Q_Y = Nat.card V1 * Nat.card T := by
    have hV1T_bot : V1_bar ⊓ T_Y = ⊥ := le_bot_iff.mp ((inf_le_inf_left V1_bar (by rintro _ ⟨l, _, rfl⟩; exact l.2)).trans (le_of_eq hV1L_bot))
    let f : V1_bar × T_Y → Q_Y := fun p => ⟨p.1.1 * p.2.1, Subgroup.mul_mem_sup p.1.2 p.2.2⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun ⟨v₁, t₁⟩ ⟨v₂, t₂⟩ h => ?_, fun ⟨y, hy⟩ => ?_⟩
      · have h1 : v₁.1 * t₁.1 = v₂.1 * t₂.1 := congr_arg Subtype.val h
        have hmem : v₂.1⁻¹ * v₁.1 ∈ V1_bar ⊓ T_Y := ⟨V1_bar.mul_mem (inv_mem v₂.2) v₁.2, by
          rw [show v₂.1⁻¹ * v₁.1 = t₂.1 * t₁.1⁻¹ from eq_mul_inv_of_mul_eq (by
            calc v₂.1⁻¹ * v₁.1 * t₁.1 = v₂.1⁻¹ * (v₁.1 * t₁.1) := by group
              _ = v₂.1⁻¹ * (v₂.1 * t₂.1) := by rw [h1]
              _ = t₂.1 := by group)]
          exact T_Y.mul_mem t₂.2 (inv_mem t₁.2)⟩
        rw [hV1T_bot, Subgroup.mem_bot] at hmem
        have hv : v₁ = v₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
        subst hv; exact Prod.ext rfl (Subtype.ext (mul_left_cancel h1))
      · change _ ∈ ((V1_bar ⊔ T_Y : Subgroup Y) : Set Y) at hy
        rw [Subgroup.normal_mul V1_bar T_Y] at hy; rcases Set.mem_mul.mp hy with ⟨v, hv, t, ht, rfl⟩; exact ⟨(⟨v, hv⟩, ⟨t, ht⟩), rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, ← Nat.card_congr eV1.toEquiv,
      ← Nat.card_congr ((T : Subgroup L).equivMapOfInjective L.subtype Subtype.val_injective).toEquiv]
  have hQY_p : IsPGroup 2 Q_Y := by
    obtain ⟨a, ha⟩ := (hV_p.to_subgroup V1).exists_card_eq; obtain ⟨b, hb⟩ := T.isPGroup'.exists_card_eq
    exact IsPGroup.of_card (n := a + b) (by rw [hQY_card, ha, hb, pow_add])
  have hY_card : Nat.card Y = Nat.card V1 * Nat.card H := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup V1_bar
    rw [Nat.card_congr eYV1_H.toEquiv, ← Nat.card_congr eV1.toEquiv, mul_comm] at h1; exact h1
  have hQY_is_syl : Nat.card Q_Y = pPart 2 (Nat.card Y) := by
    have hT_card : Nat.card T = pPart 2 (Nat.card H) := by
      have h1 := T.card_eq_multiplicity; change Nat.card T = pPart 2 (Nat.card L) at h1; rw [h1, Nat.card_congr eLH.toEquiv]
    obtain ⟨a, ha⟩ := (hV_p.to_subgroup V1).exists_card_eq
    rw [hQY_card, hT_card, hY_card, ha]; unfold pPart
    rw [Nat.factorization_mul (pow_ne_zero a (by decide)) Nat.card_pos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, pow_add]
  obtain ⟨Q_syl, hQsyl_eq⟩ : ∃ Q_syl : Sylow 2 Y, (Q_syl : Subgroup Y) = Q_Y :=
    ⟨sylowOfCardEqPPart Q_Y hQY_p hQY_is_syl, rfl⟩
  let fTHB : T →* (H ⧸ B) := (QuotientGroup.mk' B).comp (eLH.toMonoidHom.comp (T : Subgroup L).subtype)
  have hfTHB_bij : Function.Bijective fTHB := by
    have hf_inj : Function.Injective fTHB := by
      rw [injective_iff_map_eq_one]; intro x hx
      have hxB : eLH x.1 ∈ B := (QuotientGroup.eq_one_iff _).mp hx
      obtain ⟨k, hk⟩ := T.isPGroup'.exists_orderOf_eq_pow x
      have hord : orderOf (eLH x.1) = 2 ^ k := by
        have h1 := orderOf_injective eLH.toMonoidHom eLH.injective x.1
        change orderOf (eLH x.1) = orderOf x.1 at h1
        rw [h1, Subgroup.orderOf_coe x, hk]
      have hdvd : 2 ^ k ∣ Nat.card B := by
        let _ : Fintype B := Fintype.ofFinite B
        have hordB := Subgroup.orderOf_coe (⟨eLH x.1, hxB⟩ : B)
        change orderOf (eLH x.1) = orderOf (⟨eLH x.1, hxB⟩ : B) at hordB
        rw [← hord, hordB, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
      have hk0 : k = 0 := by by_contra hne; exact (Nat.prime_two.coprime_iff_not_dvd.mp hB_odd.symm) ((dvd_pow_self 2 hne).trans hdvd)
      rw [hk0, pow_zero] at hk; exact orderOf_eq_one_iff.mp hk
    have hT_card : Nat.card T = Nat.card (H ⧸ B) := by
      have h1 := T.card_eq_multiplicity; change Nat.card T = pPart 2 (Nat.card L) at h1
      rw [h1, Nat.card_congr eLH.toEquiv]
      have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup B
      obtain ⟨m, hm⟩ := hHB_2p.exists_card_eq; rw [h2, hm]; unfold pPart
      rw [Nat.factorization_mul (pow_ne_zero m (by decide)) Nat.card_pos.ne', Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hB_odd.symm), add_zero]
    exact bijective_of_injective_of_card_eq hf_inj hT_card
  let eTHB : T ≃* (H ⧸ B) := MulEquiv.ofBijective fTHB hfTHB_bij
  have hQ_syl_nc : ¬ IsCyclic Q_syl := fun hcyc => by
    have hV1_le : V1_bar ≤ (Q_syl : Subgroup Y) := hQsyl_eq.symm ▸ le_sup_left
    have hV1_cyc : IsCyclic V1_bar := by
      let f : V1_bar →* Q_syl := { toFun := fun v => ⟨v.1, hV1_le v.2⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
      have hf_inj : Function.Injective f := fun a b h => Subtype.ext (congr_arg (fun z : Q_syl => z.1) h)
      let eImg : V1_bar ≃* f.range := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
      exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := V1_bar)
    have hord : orderOf g = Nat.card V1_bar := orderOf_eq_card_of_forall_mem_zpowers hg
    have hg2 : g ^ 2 = 1 := eV1.symm.injective (by rw [map_pow, map_one]; exact Subtype.ext (hV_exp _))
    have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg2
    rw [hord, ← Nat.card_congr eV1.toEquiv] at hdvd
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have hloc2Y : HasLocalPropertyR Y 2 := (lem_2_1_basics_proved.2.2.mp hRY) 2 Nat.prime_two (by
    rw [hY_card]; obtain ⟨k, hk⟩ := (hV_p.to_subgroup V1).exists_card_eq
    have hk2 : 2 ≤ k := by
      by_contra hlt; push Not at hlt
      have : Nat.card V1 ≤ 2 := by rw [hk]; interval_cases k <;> decide
      omega
    exact (by decide : 2 ∣ 4).trans ((Nat.pow_dvd_pow 2 hk2).trans (hk ▸ dvd_mul_right _ _)))
  have hHB_exp2 : ∀ q : H ⧸ B, q ^ 2 = 1 := by
    by_contra hne; push Not at hne; obtain ⟨q₀, hq₀⟩ := hne
    obtain ⟨μ0, hμ0⟩ := exists_linearChar_ne_one_of_comm hHB_ab (q₀ ^ 2) hq₀
    let μY : LinearChar Y := μ0.comp ((QuotientGroup.mk' B).comp πYH)
    have hlt4 := (lem_2_5_small_support_proved 2 Nat.prime_two Q_syl hQ_syl_nc hloc2Y).2.1 μY
    let t0_T : T := eTHB.symm q₀
    have ht0_Q : t0_T.1.1 ∈ (Q_syl : Subgroup Y) := hQsyl_eq.symm ▸ Subgroup.mem_sup_right ⟨t0_T.1, t0_T.2, rfl⟩
    have hμY_t0 : μY t0_T.1.1 = μ0 q₀ := by
      have hq0 : eTHB t0_T = q₀ := eTHB.apply_symm_apply q₀
      change μ0 (eTHB t0_T) = μ0 q₀; exact congr_arg μ0 hq0
    have hord_dvd : orderOf (μY t0_T.1.1) ∣ orderOf (μY.comp (Q_syl : Subgroup Y).subtype) :=
      orderOf_dvd_of_pow_eq_one (by
        have h1 := DFunLike.congr_fun (pow_orderOf_eq_one (μY.comp (Q_syl : Subgroup Y).subtype)) ⟨t0_T.1.1, ht0_Q⟩
        rw [MonoidHom.pow_apply, MonoidHom.one_apply] at h1; exact h1)
    obtain ⟨r, hr⟩ := hHB_2p.exists_orderOf_eq_pow q₀
    obtain ⟨k, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one
      (show (μY t0_T.1.1) ^ (2 ^ r) = 1 by rw [hμY_t0, ← map_pow, ← hr, pow_orderOf_eq_one, map_one]))
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt; push Not at hlt
      have h2 : (μ0 q₀) ^ 2 = 1 := by
        rw [← hμY_t0]; exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hk.2]; interval_cases k <;> decide)
      rw [← map_pow] at h2; exact hμ0 h2
    have hge4 : 4 ≤ orderOf (μY t0_T.1.1) := by rw [hk.2]; exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk_ge2)
    have hord_pos : 0 < orderOf (μY.comp (Q_syl : Subgroup Y).subtype) := by
      refine orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card Q_syl, Nat.card_pos, ?_⟩)
      ext x; rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow]
      have hx1 : x ^ Nat.card Q_syl = 1 := by
        let _ : Fintype Q_syl := Fintype.ofFinite Q_syl; rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      rw [hx1, map_one]
    have hle := Nat.le_of_dvd hord_pos hord_dvd; omega
  have hgenRank_QY : genRank 2 Q_Y ≤ 2 := by
    obtain ⟨r, hr⟩ := hHB_2p.exists_card_eq
    have hr1 : 1 ≤ r := by
      have hgt := Finite.one_lt_card_iff_nontrivial.mpr hHB_nt
      rw [hr] at hgt; by_contra h0; have hr0 : r = 0 := by omega
      rw [hr0, pow_zero] at hgt; exact lt_irrefl 1 hgt
    obtain ⟨eHB⟩ := elemAb_iso_fin_35 2 r hHB_ab hHB_exp2 hr
    let proj : (H ⧸ B) →* Multiplicative (ZMod 2) :=
      { toFun := fun q => Multiplicative.ofAdd (Multiplicative.toAdd (eHB q) ⟨0, hr1⟩)
        map_one' := by simp, map_mul' := fun a b => by simp [← ofAdd_add] }
    have hproj_surj : Function.Surjective proj := fun u =>
      ⟨eHB.symm (Multiplicative.ofAdd (Pi.single ⟨0, hr1⟩ (Multiplicative.toAdd u))), by simp [proj]⟩
    have hgr := ((lem_2_5_small_support_proved 2 Nat.prime_two Q_syl hQ_syl_nc hloc2Y).2.2
      ⟨proj.comp ((QuotientGroup.mk' B).comp πYH), hproj_surj.comp ((QuotientGroup.mk'_surjective B).comp hπYH_surj)⟩).2
    have hgr_eq := genRank_eq_of_mulEquiv 2 (MulEquiv.subgroupCongr hQsyl_eq)
    omega
  -- Commutator subgroup W_Y := [T_Y, V1_bar] ≤ V1_bar gives |T| = 2 and |V₁| = 4!
  let W_Y : Subgroup Y := Subgroup.closure {z : Y | ∃ (t : T_Y) (v : V1_bar), z = t.1 * v.1 * t.1⁻¹ * v.1⁻¹}
  have hWY_le_V1 : W_Y ≤ V1_bar := by
    rw [Subgroup.closure_le]; rintro _ ⟨t, v, rfl⟩
    exact V1_bar.mul_mem (hV1_bar_norm.conj_mem v.1 v.2 t.1) (inv_mem v.2)
  have hWY_norm_QY : (W_Y.subgroupOf Q_Y).Normal := by
    constructor; intro x hx q
    have hq_mem : q.1 ∈ ((V1_bar ⊔ T_Y : Subgroup Y) : Set Y) := q.2; rw [Subgroup.normal_mul V1_bar T_Y] at hq_mem
    rcases Set.mem_mul.mp hq_mem with ⟨v0, hv0, t0, ht0, hq_eq⟩
    have hconj_v : ∀ w ∈ V1_bar, v0 * w * v0⁻¹ = w := fun w hw => by
      have h1 := congr_arg (fun u => (eV1 u).1) (show eV1.symm ⟨v0, hv0⟩ * eV1.symm ⟨w, hw⟩ = eV1.symm ⟨w, hw⟩ * eV1.symm ⟨v0, hv0⟩ from Subtype.ext (mul_comm _ _))
      have h1' : v0 * w = w * v0 := by simpa [map_mul, eV1.apply_symm_apply] using h1
      rw [h1']; group
    change q.1 * x.1 * q.1⁻¹ ∈ W_Y; rw [← hq_eq]
    rw [show (v0 * t0) * x.1 * (v0 * t0)⁻¹ = t0 * x.1 * t0⁻¹ by
      calc (v0 * t0) * x.1 * (v0 * t0)⁻¹ = v0 * (t0 * x.1 * t0⁻¹) * v0⁻¹ := by group
        _ = t0 * x.1 * t0⁻¹ := hconj_v _ (hV1_bar_norm.conj_mem x.1 (hWY_le_V1 hx) t0)]
    have hxW : x.1 ∈ W_Y := hx
    generalize x.1 = y at hxW ⊢
    induction hxW using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with ⟨t, v, rfl⟩
      have ht_comm : t0 * t.1 * t0⁻¹ = t.1 := by
        rcases ht0 with ⟨l0, hl0, hl0_eq⟩; subst hl0_eq; rcases t.2 with ⟨l1, hl1, hl1_eq⟩
        have hc : l0.1 * l1.1 = l1.1 * l0.1 := congr_arg (fun a : T => a.1.1)
          (eTHB.injective (by
            change eTHB ((⟨l0, hl0⟩ : T) * ⟨l1, hl1⟩) = eTHB ((⟨l1, hl1⟩ : T) * ⟨l0, hl0⟩)
            rw [map_mul, map_mul]; exact hHB_ab.is_comm.comm _ _))
        change l0.1 * t.1 * l0.1⁻¹ = t.1; rw [← hl1_eq]
        change l0.1 * l1.1 * l0.1⁻¹ = l1.1; rw [hc]; group
      have hv' : t0 * v.1 * t0⁻¹ ∈ V1_bar := hV1_bar_norm.conj_mem v.1 v.2 t0
      rw [show t0 * (t.1 * v.1 * t.1⁻¹ * v.1⁻¹) * t0⁻¹ = t.1 * (t0 * v.1 * t0⁻¹) * t.1⁻¹ * (t0 * v.1 * t0⁻¹)⁻¹ by
        calc t0 * (t.1 * v.1 * t.1⁻¹ * v.1⁻¹) * t0⁻¹
            = (t0 * t.1 * t0⁻¹) * (t0 * v.1 * t0⁻¹) * (t0 * t.1 * t0⁻¹)⁻¹ * (t0 * v.1 * t0⁻¹)⁻¹ := by group
          _ = _ := by rw [ht_comm]]
      exact Subgroup.subset_closure ⟨t, ⟨_, hv'⟩, rfl⟩
    | one => simp
    | mul a b _ _ iha ihb => rw [show t0 * (a * b) * t0⁻¹ = (t0 * a * t0⁻¹) * (t0 * b * t0⁻¹) by group]; exact W_Y.mul_mem iha ihb
    | inv a _ iha => rw [show t0 * a⁻¹ * t0⁻¹ = (t0 * a * t0⁻¹)⁻¹ by group]; exact W_Y.inv_mem iha
  have hQY_W_exp2 : ∀ q : Q_Y ⧸ W_Y.subgroupOf Q_Y, q ^ 2 = 1 := fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    change x.1 ^ 2 ∈ W_Y
    have hx_mem : x.1 ∈ ((V1_bar ⊔ T_Y : Subgroup Y) : Set Y) := x.2; rw [Subgroup.normal_mul V1_bar T_Y] at hx_mem
    rcases Set.mem_mul.mp hx_mem with ⟨v, hv, t, ht, hvt⟩
    rw [← hvt]
    have hv2 : v * v = 1 := by
      have : (eV1.symm ⟨v, hv⟩) ^ 2 = 1 := Subtype.ext (hV_exp _)
      simpa [sq, map_pow, eV1.apply_symm_apply] using congr_arg (fun u => (eV1 u).1) this
    have ht2 : t * t = 1 := by
      rcases ht with ⟨l, hl, hl_eq⟩; subst hl_eq
      have hsq : (⟨l, hl⟩ : T) ^ 2 = 1 := eTHB.injective (by rw [map_pow, map_one]; exact hHB_exp2 _)
      simpa [sq] using congr_arg (fun u : T => u.1.1) hsq
    have hv_inv : v⁻¹ = v := (eq_inv_of_mul_eq_one_left hv2).symm
    have hcomm : v * (t * v * t⁻¹) = (t * v * t⁻¹) * v := by
      have h1 := congr_arg (fun u => (eV1 u).1) (show eV1.symm ⟨v, hv⟩ * eV1.symm ⟨t * v * t⁻¹, hV1_bar_norm.conj_mem v hv t⟩ =
        eV1.symm ⟨t * v * t⁻¹, hV1_bar_norm.conj_mem v hv t⟩ * eV1.symm ⟨v, hv⟩ from Subtype.ext (mul_comm _ _))
      simpa [map_mul, eV1.apply_symm_apply] using h1
    rw [show (v * t) ^ 2 = t * v * t⁻¹ * v⁻¹ by
      rw [sq]; calc v * t * (v * t) = v * (t * v * t⁻¹) * (t * t) := by group
        _ = (t * v * t⁻¹) * v * 1 := by rw [hcomm, ht2]
        _ = t * v * t⁻¹ * v⁻¹ := by rw [mul_one, hv_inv]]
    exact Subgroup.subset_closure ⟨⟨t, ht⟩, ⟨v, hv⟩, rfl⟩
  have hfrat_le_WY : frattini Q_Y ≤ W_Y.subgroupOf Q_Y := frattini_le_of_quot_exp2 hQY_p _ hQY_W_exp2
  have hQW_le4 : Nat.card (Q_Y ⧸ W_Y.subgroupOf Q_Y) ≤ 4 := by
    have hcard_frat : Nat.card (Q_Y ⧸ frattini Q_Y) ≤ 4 := by
      obtain ⟨k, hk⟩ := (hQY_p.to_quotient (frattini Q_Y)).exists_card_eq
      have hkle : k ≤ 2 := by
        have hkeq : k = genRank 2 Q_Y := by dsimp only [genRank]; rw [hk, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
        omega
      rw [hk]; exact (Nat.pow_le_pow_right (by decide) hkle).trans_eq (by decide)
    let π : (Q_Y ⧸ frattini Q_Y) →* (Q_Y ⧸ W_Y.subgroupOf Q_Y) :=
      QuotientGroup.lift (frattini Q_Y) (QuotientGroup.mk' (W_Y.subgroupOf Q_Y)) (fun x hx => (QuotientGroup.eq_one_iff x).mpr (hfrat_le_WY hx))
    have hπ_surj : Function.Surjective π := fun q => by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨QuotientGroup.mk x, rfl⟩
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv] at h1
    exact (Nat.le_of_dvd Nat.card_pos ⟨Nat.card π.ker, h1⟩).trans hcard_frat
  have hQW_prod : Nat.card (Q_Y ⧸ W_Y.subgroupOf Q_Y) * Nat.card W_Y = Nat.card V1 * Nat.card T := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (W_Y.subgroupOf Q_Y)
    have h2 : Nat.card (W_Y.subgroupOf Q_Y) = Nat.card W_Y := Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun y => ⟨⟨y.1, Subgroup.mem_sup_left (hWY_le_V1 y.2)⟩, y.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [h2, hQY_card] at h1; exact h1.symm
  have hWY_lt_V1 : Nat.card W_Y < Nat.card V1 := by
    by_contra hge; push Not at hge
    have hWY_eq : W_Y = V1_bar := Subgroup.eq_of_le_of_card_ge hWY_le_V1 (by rw [← Nat.card_congr eV1.toEquiv]; exact hge)
    have hWY_le_frat : W_Y.subgroupOf Q_Y ≤ frattini Q_Y := by
      have hcomm_le := commutator_le_frattini_35 hQY_p
      have hsub : W_Y ≤ (commutator Q_Y).map Q_Y.subtype := by
        rw [Subgroup.closure_le]; rintro _ ⟨t, v, rfl⟩
        let tQ : Q_Y := ⟨t.1, Subgroup.mem_sup_right t.2⟩
        let vQ : Q_Y := ⟨v.1, Subgroup.mem_sup_left v.2⟩
        refine ⟨tQ * vQ * tQ⁻¹ * vQ⁻¹, ?_, rfl⟩
        have hmem := Subgroup.commutator_mem_commutator (Subgroup.mem_top tQ) (Subgroup.mem_top vQ)
        rw [commutatorElement_def] at hmem
        exact hmem
      intro x hx; rcases hsub hx with ⟨y, hyc, hy_eq⟩; exact hcomm_le ((Subtype.ext hy_eq) ▸ hyc)
    have hsup : T_Y.subgroupOf Q_Y ⊔ frattini Q_Y = ⊤ := by
      rw [eq_top_iff]; intro q _
      have hq_mem : q.1 ∈ ((V1_bar ⊔ T_Y : Subgroup Y) : Set Y) := q.2; rw [Subgroup.normal_mul V1_bar T_Y] at hq_mem
      rcases Set.mem_mul.mp hq_mem with ⟨v, hv, t, ht, hvt⟩
      rw [show q = ⟨v, Subgroup.mem_sup_left hv⟩ * ⟨t, Subgroup.mem_sup_right ht⟩ from Subtype.ext hvt.symm, sup_comm]
      exact Subgroup.mul_mem_sup (hWY_le_frat (hWY_eq.symm ▸ hv)) ht
    have hTY_top : T_Y.subgroupOf Q_Y = ⊤ := frattini_nongenerating hsup
    have hcard_TY : Nat.card (T_Y.subgroupOf Q_Y) = Nat.card T := (Nat.card_congr
      { toFun := fun t : T => (⟨⟨t.1.1, Subgroup.mem_sup_right ⟨t.1, t.2, rfl⟩⟩, ⟨t.1, t.2, rfl⟩⟩ : T_Y.subgroupOf Q_Y)
        invFun := fun u => ⟨u.2.choose, u.2.choose_spec.1⟩
        left_inv := fun t => Subtype.ext (Subtype.ext (⟨t.1, t.2, rfl⟩ : t.1.1 ∈ T_Y).choose_spec.2)
        right_inv := fun u => Subtype.ext (Subtype.ext u.2.choose_spec.2) }).symm
    rw [hTY_top, Nat.card_congr Subgroup.topEquiv.toEquiv, hQY_card] at hcard_TY
    have hT_pos : 0 < Nat.card T := Nat.card_pos
    have h1 := Nat.mul_le_mul_right (Nat.card T) hV1_ge4
    omega
  have hT_ge2 : 2 ≤ Nat.card T := by rw [Nat.card_congr eTHB.toEquiv]; exact Finite.one_lt_card_iff_nontrivial.mpr hHB_nt
  have hWY_dvd_V1 : Nat.card W_Y ∣ Nat.card V1 := by
    have h1 := Subgroup.card_subgroup_dvd_card (W_Y.subgroupOf V1_bar)
    have h2 : Nat.card (W_Y.subgroupOf V1_bar) = Nat.card W_Y := Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun y => ⟨⟨y.1, hWY_le_V1 y.2⟩, y.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [h2, ← Nat.card_congr eV1.toEquiv] at h1; exact h1
  have hT_eq2 : Nat.card T = 2 := by
    rcases hWY_dvd_V1 with ⟨m, hm⟩
    have hpos : 0 < Nat.card W_Y := Nat.card_pos
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt; push Not at hlt
      have hm1 : m ≤ 1 := by omega
      have := Nat.mul_le_mul_left (Nat.card W_Y) hm1; omega
    have hprod : Nat.card (Q_Y ⧸ W_Y.subgroupOf Q_Y) = m * Nat.card T := by
      rw [hm] at hQW_prod
      exact Nat.eq_of_mul_eq_mul_right hpos (by rw [hQW_prod]; ring)
    have hle4 : 2 * Nat.card T ≤ 4 := (Nat.mul_le_mul_right (Nat.card T) hm_ge2).trans (hprod ▸ hQW_le4)
    omega
  have hV1_eq_2W : Nat.card V1 = 2 * Nat.card W_Y := by
    rcases hWY_dvd_V1 with ⟨m, hm⟩
    have hpos : 0 < Nat.card W_Y := Nat.card_pos
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt; push Not at hlt
      have hm1 : m ≤ 1 := by omega
      have := Nat.mul_le_mul_left (Nat.card W_Y) hm1; omega
    have hprod : Nat.card (Q_Y ⧸ W_Y.subgroupOf Q_Y) = m * Nat.card T := by
      rw [hm] at hQW_prod
      exact Nat.eq_of_mul_eq_mul_right hpos (by rw [hQW_prod]; ring)
    have hm_eq2 : m = 2 := by rw [hT_eq2] at hprod; omega
    rw [hm, hm_eq2, mul_comm]
  have hV1_eq4 : Nat.card V1 = 4 := by
    have : Nontrivial T := Finite.one_lt_card_iff_nontrivial.mp (by omega : 1 < Nat.card T)
    obtain ⟨t0, ht0_ne1⟩ := exists_ne (1 : T)
    have ht0_sq : t0.1.1 * t0.1.1 = 1 := by
      have hsq : t0 ^ 2 = 1 := eTHB.injective (by rw [map_pow, map_one]; exact hHB_exp2 _)
      simpa [sq] using congr_arg (fun u : T => u.1.1) hsq
    have hT_eq_pair : ∀ t : T_Y, t.1 = 1 ∨ t.1 = t0.1.1 := by
      rintro ⟨y, l, hl, hly⟩; subst hly
      by_cases hl1 : (⟨l, hl⟩ : T) = 1
      · left; exact congr_arg (fun u : T => u.1.1) hl1
      · right; by_contra hne
        let emb : Fin 3 → T := ![1, t0, ⟨l, hl⟩]
        have hemb_inj : Function.Injective emb := by
          intro i j hij; have hf3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
          rcases hf3 i with rfl | rfl | rfl <;> rcases hf3 j with rfl | rfl | rfl
          · rfl
          · exact absurd hij.symm ht0_ne1
          · exact absurd hij.symm hl1
          · exact absurd hij ht0_ne1
          · rfl
          · exact absurd (congr_arg (fun u : T => u.1.1) hij).symm hne
          · exact absurd hij hl1
          · exact absurd (congr_arg (fun u : T => u.1.1) hij) hne
          · rfl
        have h3le := Nat.card_le_card_of_injective emb hemb_inj
        rw [Nat.card_fin] at h3le
        change 3 ≤ Nat.card T at h3le
        omega
    let : CommGroup V1_bar :=
      { (inferInstance : Group V1_bar) with
        mul_comm := fun a b => eV1.symm.injective (by rw [map_mul, map_mul]; exact Subtype.ext (mul_comm _ _)) }
    let φt : V1_bar →* V1_bar :=
      { toFun := fun v => ⟨t0.1.1 * v.1 * t0.1.1⁻¹ * v.1⁻¹, V1_bar.mul_mem (hV1_bar_norm.conj_mem v.1 v.2 t0.1.1) (inv_mem v.2)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b => Subtype.ext (by
          change t0.1.1 * (a.1 * b.1) * t0.1.1⁻¹ * (a.1 * b.1)⁻¹ =
            (t0.1.1 * a.1 * t0.1.1⁻¹ * a.1⁻¹) * (t0.1.1 * b.1 * t0.1.1⁻¹ * b.1⁻¹)
          have h1 : (⟨t0.1.1 * a.1 * t0.1.1⁻¹, hV1_bar_norm.conj_mem a.1 a.2 t0.1.1⟩ : V1_bar) *
              ⟨t0.1.1 * b.1 * t0.1.1⁻¹, hV1_bar_norm.conj_mem b.1 b.2 t0.1.1⟩ * (a⁻¹ * b⁻¹) =
              (⟨t0.1.1 * a.1 * t0.1.1⁻¹, hV1_bar_norm.conj_mem a.1 a.2 t0.1.1⟩ * a⁻¹) *
              (⟨t0.1.1 * b.1 * t0.1.1⁻¹, hV1_bar_norm.conj_mem b.1 b.2 t0.1.1⟩ * b⁻¹) := by ac_rfl
          have hba' : (a.1 * b.1)⁻¹ = a.1⁻¹ * b.1⁻¹ := congr_arg Subtype.val (by rw [mul_inv_rev, mul_comm] : (a * b)⁻¹ = a⁻¹ * b⁻¹)
          rw [hba']; simpa [mul_assoc] using congr_arg Subtype.val h1) }
    have hrange_eq_W : φt.range.map V1_bar.subtype = W_Y := by
      apply le_antisymm
      · rintro _ ⟨v, ⟨u, rfl⟩, rfl⟩; exact Subgroup.subset_closure ⟨⟨t0.1.1, ⟨t0.1, t0.2, rfl⟩⟩, u, rfl⟩
      · rw [Subgroup.closure_le]; rintro _ ⟨t, v, rfl⟩
        rcases hT_eq_pair t with ht1 | htt0
        · rw [ht1]; have : 1 * v.1 * 1⁻¹ * v.1⁻¹ = 1 := by group
          rw [this]; exact Subgroup.one_mem _
        · rw [htt0]; exact ⟨φt v, ⟨v, rfl⟩, rfl⟩
    have hrange_le_ker : φt.range ≤ φt.ker := by
      rintro _ ⟨v, rfl⟩; change φt (φt v) = 1; apply Subtype.ext
      have ht0_inv : t0.1.1⁻¹ = t0.1.1 := (eq_inv_of_mul_eq_one_left ht0_sq).symm
      have hv_inv : v.1⁻¹ = v.1 := by
        have h2 : v.1 * v.1 = 1 := by
          simpa [sq, map_pow, eV1.apply_symm_apply] using congr_arg (fun w => (eV1 w).1) (show (eV1.symm v) ^ 2 = 1 from Subtype.ext (hV_exp _))
        exact (eq_inv_of_mul_eq_one_left h2).symm
      have hcomm : v.1 * (t0.1.1 * v.1 * t0.1.1⁻¹) = (t0.1.1 * v.1 * t0.1.1⁻¹) * v.1 :=
        congr_arg Subtype.val (mul_comm v ⟨t0.1.1 * v.1 * t0.1.1⁻¹, hV1_bar_norm.conj_mem v.1 v.2 t0.1.1⟩)
      change t0.1.1 * (t0.1.1 * v.1 * t0.1.1⁻¹ * v.1⁻¹) * t0.1.1⁻¹ * (t0.1.1 * v.1 * t0.1.1⁻¹ * v.1⁻¹)⁻¹ = 1
      rw [ht0_inv, hv_inv]
      calc t0.1.1 * (t0.1.1 * v.1 * t0.1.1 * v.1) * t0.1.1 * (t0.1.1 * v.1 * t0.1.1 * v.1)⁻¹
          = (t0.1.1 * t0.1.1) * v.1 * (t0.1.1 * v.1 * t0.1.1) * (t0.1.1 * v.1 * t0.1.1 * v.1)⁻¹ := by group
        _ = (v.1 * (t0.1.1 * v.1 * t0.1.1)) * (t0.1.1 * v.1 * t0.1.1 * v.1)⁻¹ := by rw [ht0_sq, one_mul, mul_assoc]
        _ = ((t0.1.1 * v.1 * t0.1.1) * v.1) * (t0.1.1 * v.1 * t0.1.1 * v.1)⁻¹ := by rw [ht0_inv] at hcomm; rw [hcomm]
        _ = 1 := by group
    have hrange_card : Nat.card φt.range = Nat.card W_Y := by
      rw [← hrange_eq_W, Nat.card_congr (φt.range.equivMapOfInjective V1_bar.subtype Subtype.val_injective).toEquiv]
    have hker_card : Nat.card φt.ker = 2 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φt.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φt).toEquiv, hrange_card,
        ← Nat.card_congr eV1.toEquiv, hV1_eq_2W] at h1
      have hpos : 0 < Nat.card W_Y := Nat.card_pos; nlinarith
    have hW_le2 : Nat.card W_Y ≤ 2 := by rw [← hrange_card, ← hker_card]; exact Subgroup.card_le_of_le hrange_le_ker
    omega
  -- Now |V₁| = 4! Embed H ↪ Perm (V₁ \ {1}) (card 6), forcing H ≃* S_3 (|H| = 6, |D| = 3, nonabelian)!
  let NZ1 := {v : V1 // v ≠ 1}
  have hNZ1_card : Nat.card NZ1 = 3 := by
    let _ : Fintype V1 := Fintype.ofFinite V1
    rw [Nat.card_eq_fintype_card]
    have h1 := Fintype.card_subtype_compl (fun v : V1 => v = 1)
    have h2 : Fintype.card V1 = 4 := by rw [← Nat.card_eq_fintype_card, hV1_eq4]
    rw [Fintype.card_subtype_eq, h2] at h1; exact h1
  let permH : H →* Equiv.Perm NZ1 :=
    { toFun := fun h =>
        { toFun := fun v => ⟨⟨actH h v.1.1, hV1_H_inv h v.1.1 v.1.2⟩, fun h1 => v.2 (Subtype.ext ((actH h).injective ((congr_arg Subtype.val h1).trans (map_one _).symm)))⟩
          invFun := fun v => ⟨⟨actH h⁻¹ v.1.1, hV1_H_inv h⁻¹ v.1.1 v.1.2⟩, fun h1 => v.2 (Subtype.ext ((actH h⁻¹).injective ((congr_arg Subtype.val h1).trans (map_one _).symm)))⟩
          left_inv := fun v => Subtype.ext (Subtype.ext (by
            change (actH h⁻¹ (actH h v.1.1)) = v.1.1
            rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl))
          right_inv := fun v => Subtype.ext (Subtype.ext (by
            change (actH h (actH h⁻¹ v.1.1)) = v.1.1
            rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)) }
      map_one' := by ext v; simp
      map_mul' := fun h₁ h₂ => by ext v; change (actH (h₁ * h₂) v.1.1).1 = (actH h₁ (actH h₂ v.1.1)).1; rw [map_mul, MulAut.mul_apply] }
  have hpermH_inj : Function.Injective permH := by
    rw [injective_iff_map_eq_one]; intro h hh
    apply hH_faith_V1; intro v
    by_cases hv : v = 1
    · rw [hv]; change actH h 1 = 1; exact map_one _
    · exact congr_arg (fun z : NZ1 => z.1.1) (Equiv.congr_fun hh ⟨v, hv⟩)
  have hH_dvd6 : Nat.card H ∣ 6 := by
    have h1 := Subgroup.card_subgroup_dvd_card permH.range
    have h2 : Nat.card permH.range = Nat.card H :=
      (Nat.card_congr (Equiv.ofBijective (fun h : H => (⟨permH h, h, rfl⟩ : permH.range))
        ⟨fun a b h => hpermH_inj (congr_arg Subtype.val h), fun ⟨_, h, rfl⟩ => ⟨h, rfl⟩⟩)).symm
    have h3 : Nat.card (Equiv.Perm NZ1) = 6 := by
      let _ : Fintype NZ1 := Fintype.ofFinite NZ1
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hNZ1_card]; decide
    rwa [h2, h3] at h1
  have hD_gt1 : 1 < Nat.card D := Finite.one_lt_card_iff_nontrivial.mpr (by
    rw [nontrivial_iff_exists_ne (1 : D)]; by_contra hall; push Not at hall
    exact hD_ne_bot (eq_bot_iff.mpr fun a ha => congr_arg Subtype.val (hall ⟨a, ha⟩)))
  have hD_dvd6 : Nat.card D ∣ 6 := (Subgroup.card_subgroup_dvd_card D).trans hH_dvd6
  have hD_eq3 : Nat.card D = 3 := by
    have hle6 := Nat.le_of_dvd (by decide) hD_dvd6
    have hnd2 := Nat.prime_two.coprime_iff_not_dvd.mp hD_odd.symm
    rcases (show Nat.card D = 2 ∨ Nat.card D = 3 ∨ Nat.card D = 4 ∨ Nat.card D = 5 ∨ Nat.card D = 6 by omega) with h | h | h | h | h
    · rw [h] at hnd2; exact absurd (by decide) hnd2
    · exact h
    · rw [h] at hD_dvd6; exact absurd hD_dvd6 (by decide)
    · rw [h] at hD_dvd6; exact absurd hD_dvd6 (by decide)
    · rw [h] at hnd2; exact absurd (by decide) hnd2
  have hH_eq6 : Nat.card H = 6 := by
    have h3H : 3 ∣ Nat.card H := hD_eq3 ▸ Subgroup.card_subgroup_dvd_card D
    have h6H : 6 ∣ Nat.card H := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2_dvd_H h3H
    exact Nat.dvd_antisymm hH_dvd6 h6H
  have hH_na : ¬ IsMulCommutative H := by
    let _ : Fintype NZ1 := Fintype.ofFinite NZ1
    have hperm_bij : Function.Bijective permH := bijective_of_injective_of_card_eq hpermH_inj (by
      rw [hH_eq6, Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hNZ1_card]; decide)
    let eNZ : NZ1 ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hNZ1_card])
    let eNZ_perm : Equiv.Perm NZ1 ≃* Equiv.Perm (Fin 3) :=
      { toEquiv := eNZ.permCongr
        map_mul' := fun σ τ => by ext x; simp [Equiv.permCongr_apply] }
    let eHS3 : H ≃* Equiv.Perm (Fin 3) := (MulEquiv.ofBijective permH hperm_bij).trans eNZ_perm
    intro hcomm
    have h1 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 :=
      eHS3.symm.injective (by rw [map_mul, map_mul]; exact hcomm.is_comm.comm _ _)
    exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1) h1
  -- Step 5: Rule out |V₀| = 2 via prop35_step5_no_V0_eq2!
  have hV0_bot : V0 = ⊥ := by
    by_contra hV0_ne
    have hV0_eq2 : Nat.card V0 = 2 := by
      have hgt1 : 1 < Nat.card V0 := Finite.one_lt_card_iff_nontrivial.mpr (by
        rw [nontrivial_iff_exists_ne (1 : V0)]; by_contra hall; push Not at hall
        exact hV0_ne (eq_bot_iff.mpr fun a ha => congr_arg Subtype.val (hall ⟨a, ha⟩)))
      omega
    exact prop35_step5_no_V0_eq2 Xbar hRXbar V hV_ab hV_exp H eXbarV_H D hH_eq6 hD_eq3
      actH hactH_Xbar V0 V1 hV0_iff hV01_bot hV01_top hV0_eq2 hV1_eq4 hV0_triv hV1_H_inv
  have hV_eq4 : Nat.card V = 4 := by
    have hV1_top : V1 = ⊤ := by rw [← bot_sup_eq V1, ← hV0_bot, hV01_top]
    rw [← Nat.card_congr Subgroup.topEquiv.toEquiv, ← hV1_top, hV1_eq4]
  have hXbar_card24 : Nat.card Xbar = 24 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup V
    rw [Nat.card_congr eXbarV_H.toEquiv, hH_eq6, hV_eq4] at h1; omega
  have hXbar_iso_S4 : Nonempty (Xbar ≃* Equiv.Perm (Fin 4)) := by
    have hV0bar_bot : V0_bar = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨v, hv0, rfl⟩
      have hv1 : v = 1 := Subgroup.mem_bot.mp (hV0_bot ▸ hv0)
      rw [hv1]; exact Subgroup.one_mem _
    let eXY : Xbar ≃* Y := (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hV0bar_bot.symm)
    have hY_card24 : Nat.card Y = 24 := (Nat.card_congr eXY.toEquiv).symm.trans hXbar_card24
    have hL_card6 : Nat.card L = 6 := (Nat.card_congr eLH.toEquiv).trans hH_eq6
    have hYL_card4 : Nat.card (Y ⧸ L) = 4 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup L; rw [hY_card24, hL_card6] at h1; omega
    let actL : Y →* Equiv.Perm (Y ⧸ L) := MulAction.toPermHom Y (Y ⧸ L)
    have hactL_inj : Function.Injective actL := by
      rw [injective_iff_map_eq_one]; intro g hg
      have hgL : g ∈ L := by
        have h1 := Equiv.congr_fun hg (QuotientGroup.mk 1)
        change QuotientGroup.mk (g * 1) = QuotientGroup.mk (1 : Y) at h1
        rw [mul_one] at h1
        have hinvL : g⁻¹ * 1 ∈ L := QuotientGroup.eq.mp h1
        rw [mul_one] at hinvL
        exact inv_inv g ▸ L.inv_mem hinvL
      have hg_cent_V1 : ∀ v : V1_bar, g * v.1 * g⁻¹ = v.1 := fun v => by
        have h1 := Equiv.congr_fun hg (QuotientGroup.mk v.1)
        change QuotientGroup.mk (g * v.1) = QuotientGroup.mk v.1 at h1
        have hmemL : v.1⁻¹ * (g * v.1) ∈ L := QuotientGroup.eq.mp h1.symm
        have hcomm : v.1⁻¹ * g * v.1 * g⁻¹ ∈ V1_bar ⊓ L :=
          ⟨by rw [show v.1⁻¹ * g * v.1 * g⁻¹ = v.1⁻¹ * (g * v.1 * g⁻¹) by group]
              exact V1_bar.mul_mem (V1_bar.inv_mem v.2) (hV1_bar_norm.conj_mem v.1 v.2 g),
           L.mul_mem (by simpa [mul_assoc] using hmemL) (L.inv_mem hgL)⟩
        rw [hV1L_bot, Subgroup.mem_bot] at hcomm
        calc g * v.1 * g⁻¹ = v.1 * (v.1⁻¹ * g * v.1 * g⁻¹) := by group
          _ = v.1 := by rw [hcomm, mul_one]
      have htriv : πLH ⟨g, hgL⟩ = 1 := hH_faith_V1 _ fun v => by
        have hconj := hconj_Y g v
        rw [show (⟨g * (eV1 v).1 * g⁻¹, _⟩ : V1_bar) = eV1 v from Subtype.ext (hg_cent_V1 (eV1 v))] at hconj
        exact congr_arg Subtype.val (eV1.injective hconj)
      exact congr_arg Subtype.val (eLH.injective (htriv.trans (map_one eLH).symm))
    let _ : Fintype (Y ⧸ L) := Fintype.ofFinite (Y ⧸ L)
    let eYL4 : (Y ⧸ L) ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hYL_card4])
    have hactL_bij : Function.Bijective actL := bijective_of_injective_of_card_eq hactL_inj (by
      rw [hY_card24, Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hYL_card4]; decide)
    let eYL4_perm : Equiv.Perm (Y ⧸ L) ≃* Equiv.Perm (Fin 4) :=
      { toEquiv := eYL4.permCongr
        map_mul' := fun σ τ => by ext x; simp [Equiv.permCongr_apply] }
    exact ⟨eXY.trans ((MulEquiv.ofBijective actL hactL_bij).trans eYL4_perm)⟩
  exact ⟨hV_eq4, hH_eq6, hD_eq3, hH_na, hV0_bot, hXbar_iso_S4⟩


/-- **Proposition 3.5** (`p = 2`: unique nonnormal `X = G / O_{2'}(G)` are `S_4`, `GL_2(3)`,
and `2^- · S_4`, all three of which satisfy `(R)`; exact signature matching
`Rukolaine.Paper.prop_3_5_p_eq_2`). -/
theorem prop_3_5_p_eq_2_proved (G : Type) [Group G] [Finite G]
    (hSolv : Group.IsSolvable G) (hR : HasPropertyR G)
    (P : Sylow 2 (G ⧸ corePPrimeSubgroup G 2))
    (hnn : ¬ (P : Subgroup (G ⧸ corePPrimeSubgroup G 2)).Normal) :
    (Nonempty ((G ⧸ corePPrimeSubgroup G 2) ≃* Equiv.Perm (Fin 4)) ∨
     Nonempty ((G ⧸ corePPrimeSubgroup G 2) ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) ∨
     Nonempty ((G ⧸ corePPrimeSubgroup G 2) ≃* TwoMinusPGL2 3)) ∧
    HasPropertyR (Equiv.Perm (Fin 4)) ∧
    HasPropertyR (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) ∧
    HasPropertyR (TwoMinusPGL2 3) := by
  refine ⟨?_, hasPropertyR_S4, hasPropertyR_GL2_3, hasPropertyR_TwoMinusPGL2_3⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- Step 1: 2 ∣ |G| and Lemma 3.2 setup at p = 2.
  have hdvd2 : 2 ∣ Nat.card G := by
    by_contra hndvd
    have hndvdX : ¬ 2 ∣ Nat.card (G ⧸ corePPrimeSubgroup G 2) := fun h =>
      hndvd (h.trans ⟨Nat.card (corePPrimeSubgroup G 2),
        Subgroup.card_eq_card_quotient_mul_card_subgroup (corePPrimeSubgroup G 2)⟩)
    have hP_card : Nat.card P = 1 := by
      have h1 := P.card_eq_multiplicity
      change Nat.card P = pPart 2 (Nat.card (G ⧸ corePPrimeSubgroup G 2)) at h1
      rw [h1]; unfold pPart; rw [Nat.factorization_eq_zero_of_not_dvd hndvdX, pow_zero]
    exact hnn ((Subgroup.eq_bot_of_card_eq _ hP_card) ▸ Subgroup.normal_bot)
  have h32 := lem_3_2_coprime_reduction_proved hSolv hR 2 Nat.prime_two hdvd2
  let X := G ⧸ corePPrimeSubgroup G 2
  let N := corePSubgroup X 2
  let H := X ⧸ N
  let ΦN : Subgroup X := (frattini N).map N.subtype
  have hΦN_norm : ΦN.Normal := by
    constructor; intro x hx g; rcases hx with ⟨u, hu, rfl⟩
    let φ : MulAut N :=
      { toFun := fun n => ⟨g * n.1 * g⁻¹, (corePSubgroup_normal X 2).conj_mem n.1 n.2 g⟩
        invFun := fun n => ⟨g⁻¹ * n.1 * g, by simpa [mul_assoc] using (corePSubgroup_normal X 2).conj_mem' n.1 n.2 g⟩
        left_inv := fun n => by ext; simp [mul_assoc]
        right_inv := fun n => by ext; simp [mul_assoc]
        map_mul' := fun a b => by ext; simp [mul_assoc] }
    have hchar : (frattini N).Characteristic := inferInstance
    exact ⟨φ u, (Subgroup.characteristic_iff_map_le.mp hchar φ) ⟨u, hu, rfl⟩, rfl⟩
  let Xbar := X ⧸ ΦN
  let V : Subgroup Xbar := N.map (QuotientGroup.mk' ΦN)
  let d := genRank 2 N
  have hRX : HasPropertyR X := h32.1
  have hO2H : corePSubgroup H 2 = ⊥ := h32.2.2.1
  have hH_faith : ∀ g : X, (∀ n : N, g * n.1 * g⁻¹ * n.1⁻¹ ∈ ΦN) → g ∈ N := h32.2.2.2.1
  have hH_2_d2 : 2 ∣ Nat.card H ∧ 2 ≤ d := h32.2.2.2.2.2.1 P hnn
  have h2_dvd_H : 2 ∣ Nat.card H := hH_2_d2.1
  have hd_ge2 : 2 ≤ d := hH_2_d2.2
  have hSolvX : Group.IsSolvable X := inferInstance
  have hSolvH : Group.IsSolvable H := inferInstance
  have hRXbar : HasPropertyR Xbar := lem_2_1_basics_proved.1 ΦN hRX
  have hFXbar : HasConditionF Xbar := hasConditionF_tfae_proved.1.mpr (fun q hq hdq =>
    (lem_2_2_brauer_proved q hq hdq (Classical.arbitrary _)).2.1
      ((lem_2_1_basics_proved.2.2.mp hRXbar) q hq hdq))
  have hV_norm : V.Normal := normal_map_mk'_35 ΦN N
  have hN_p : IsPGroup 2 N := isPGroup_corePSubgroup 2
  let πΦ : N →* V :=
    { toFun := fun n => ⟨QuotientGroup.mk' ΦN n.1, ⟨n.1, n.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
  have hπΦ_surj : Function.Surjective πΦ := by rintro ⟨v, n, hn, rfl⟩; exact ⟨⟨n, hn⟩, rfl⟩
  have hπΦ_ker : πΦ.ker = frattini N := by
    ext ⟨n, hn⟩
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, πΦ, MonoidHom.coe_mk, OneHom.coe_mk,
      Subgroup.coe_one, QuotientGroup.mk'_apply]
    rw [QuotientGroup.eq_one_iff]
    change n ∈ (frattini N).map N.subtype ↔ ⟨n, hn⟩ ∈ frattini N
    simp only [Subgroup.mem_map, Subgroup.coe_subtype]
    constructor
    · rintro ⟨u, hu, heq⟩; exact (Subtype.ext heq : u = ⟨n, hn⟩) ▸ hu
    · intro h; exact ⟨⟨n, hn⟩, h, rfl⟩
  let eVN : (N ⧸ frattini N) ≃* V :=
    (QuotientGroup.quotientMulEquivOfEq hπΦ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective πΦ hπΦ_surj)
  have hV_p : IsPGroup 2 V := (hN_p.to_quotient (frattini N)).of_surjective eVN.toMonoidHom eVN.surjective
  have hV_ab : IsMulCommutative V := by
    have hcomm_q : IsMulCommutative (N ⧸ frattini N) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (commutator_le_frattini_35 hN_p)
    exact ⟨⟨fun a b => by
      obtain ⟨x, rfl⟩ := eVN.surjective a; obtain ⟨y, rfl⟩ := eVN.surjective b
      rw [← map_mul, ← map_mul, hcomm_q.is_comm.comm x y]⟩⟩
  have hV_exp : ∀ v : V, v ^ 2 = 1 := fun v => by
    obtain ⟨q, rfl⟩ := eVN.surjective v; rw [← map_pow]
    suffices hq : q ^ 2 = 1 by rw [hq, map_one]
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact power_subgroup_le_frattini hN_p (Subgroup.subset_closure ⟨x, rfl⟩)
  have hV_card : Nat.card V = 2 ^ d := by
    rw [← Nat.card_congr eVN.toEquiv]
    obtain ⟨k, hk⟩ := (hN_p.to_quotient (frattini N)).exists_card_eq
    have hdk : d = k := by
      dsimp only [d, genRank]; rw [hk, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    rw [hdk, hk]
  -- Canonical isomorphism Xbar ⧸ V ≃* H and faithful action actH : H →* MulAut V!
  let πXV : Xbar →* H :=
    QuotientGroup.lift ΦN (QuotientGroup.mk' N) (fun x hx => by
      rcases hx with ⟨u, _, rfl⟩; exact (QuotientGroup.eq_one_iff u.1).mpr u.2)
  have hπXV_surj : Function.Surjective πXV := fun h => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h; exact ⟨QuotientGroup.mk x, rfl⟩
  have hπXV_ker : πXV.ker = V := by
    ext q; induction q using QuotientGroup.induction_on with
    | H x =>
      change (QuotientGroup.mk x : H) = 1 ↔ (QuotientGroup.mk x : Xbar) ∈ N.map (QuotientGroup.mk' ΦN)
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
  have hconj_Xbar_mem : ∀ (g : Xbar) (v : V), g * v.1 * g⁻¹ ∈ V := fun g v => hV_norm.conj_mem v.1 v.2 g
  have hconj_V_triv : ∀ (v₁ v₂ : V), v₁.1 * v₂.1 * v₁.1⁻¹ = v₂.1 := fun v₁ v₂ =>
    congr_arg Subtype.val (show v₁ * v₂ * v₁⁻¹ = v₂ by rw [hV_ab.is_comm.comm v₁ v₂]; group)
  let actXbar : Xbar →* MulAut V :=
    { toFun := fun g =>
        { toFun := fun v => ⟨g * v.1 * g⁻¹, hconj_Xbar_mem g v⟩
          invFun := fun v => ⟨g⁻¹ * v.1 * g, by simpa [mul_assoc] using hV_norm.conj_mem' v.1 v.2 g⟩
          left_inv := fun v => Subtype.ext (by group)
          right_inv := fun v => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
      map_one' := MulEquiv.ext fun v => Subtype.ext (by simp)
      map_mul' := fun a b => MulEquiv.ext fun v => Subtype.ext (by
        change (a * b) * v.1 * (a * b)⁻¹ = a * (b * v.1 * b⁻¹) * a⁻¹; group) }
  let actH : H →* MulAut V :=
    (QuotientGroup.lift V actXbar (fun x hx => MulEquiv.ext fun v => Subtype.ext (hconj_V_triv ⟨x, hx⟩ v))).comp eXbarV_H.symm.toMonoidHom
  have hactH_mk : ∀ (x : X) (v : V),
      (actH (QuotientGroup.mk x : H) v).1 = (QuotientGroup.mk x : Xbar) * v.1 * (QuotientGroup.mk x : Xbar)⁻¹ := fun x v => by
    have hmk : (QuotientGroup.mk x : H) = eXbarV_H (QuotientGroup.mk (QuotientGroup.mk x : Xbar)) := rfl
    rw [hmk]; dsimp only [actH, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [eXbarV_H.symm_apply_apply]; rfl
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
  have hPF := lem_3_2_prime_field_proved hFXbar 2 Nat.prime_two V hV_p hV_ab hV_exp d hV_card
  have hfix_le2 : ∀ h : H, h ≠ 1 → Nat.Coprime (orderOf h) 2 → Nat.card {v : V // actH h v = v} ≤ 2 := fun h hne hcop => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h
    let y : Xbar := QuotientGroup.mk x
    have hy_not_triv : ¬ ∀ v : V, y * v.1 * y⁻¹ = v.1 := fun hall => hne (hactH_inj (by
      ext v; rw [hactH_mk]; simpa using hall v))
    have hy_cop : Nat.Coprime (orderOf (QuotientGroup.mk y : Xbar ⧸ V)) 2 := by
      have hord : orderOf (QuotientGroup.mk y : Xbar ⧸ V) = orderOf (QuotientGroup.mk x : H) :=
        (orderOf_injective eXbarV_H.toMonoidHom eXbarV_H.injective (QuotientGroup.mk y)).symm
      rwa [hord]
    have hle := hPF.1 y hy_not_triv hy_cop
    have hEq : {v : V // actH (QuotientGroup.mk x) v = v} = {v : V // y * v.1 * y⁻¹ = v.1} := by
      congr 1; ext v; rw [Subtype.ext_iff, hactH_mk]
    rwa [hEq]
  -- Step 2: Every odd Sylow subgroup of H is cyclic; D := F(H) is nontrivial odd cyclic; B ◁ H odd Hall; H/B abelian 2-group!
  have hodd_syl_cyc : ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ∀ Q : Sylow q H, IsCyclic Q := by
    intro q hq hq2 Q
    by_contra hnc
    rcases noncyclic_pgroup_contains_elem_sq_or_quaternion hq.out Q.isPGroup' hnc with ⟨E, ⟨eE⟩⟩ | ⟨hq_eq, _⟩
    · let E' : Subgroup (Xbar ⧸ V) := (E.map (Q : Subgroup H).subtype).map eXbarV_H.symm.toMonoidHom
      have eE' : E' ≃* Multiplicative (Fin 2 → ZMod q) :=
        (((E.equivMapOfInjective (Q : Subgroup H).subtype Subtype.val_injective).trans
          ((E.map (Q : Subgroup H).subtype).equivMapOfInjective eXbarV_H.symm.toMonoidHom eXbarV_H.symm.injective)).symm).trans eE
      have hE'_faith : ∀ y : Xbar, (QuotientGroup.mk y : Xbar ⧸ V) ∈ E' → (∀ v : V, y * v.1 * y⁻¹ = v.1) → y ∈ V := by
        intro y _ htriv
        have h1 : actH (eXbarV_H (QuotientGroup.mk y)) = 1 := by
          ext v; induction y using QuotientGroup.induction_on with
          | H x => rw [show eXbarV_H (QuotientGroup.mk (QuotientGroup.mk x : Xbar)) = QuotientGroup.mk x from rfl,
            hactH_mk]; exact htriv v
        exact (QuotientGroup.eq_one_iff y).mp (eXbarV_H.injective ((hactH_inj (h1.trans (map_one actH).symm)).trans (map_one eXbarV_H).symm))
      exact hq.out.ne_one (Nat.dvd_one.mp (hPF.2 q hq.out hq2 E' ⟨eE'⟩ hE'_faith).1)
    · exact hq2 hq_eq
  let D : Subgroup H := fittingSubgroup H
  have hD_norm : D.Normal := inferInstance
  have hD_nilp : Group.IsNilpotent D := isNilpotent_fittingSubgroup
  have hD_odd : Nat.Coprime (Nat.card D) 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]; intro h2d
    obtain ⟨Q2⟩ := (inferInstance : Nonempty (Sylow 2 D))
    have hQ2_card : 1 < Nat.card Q2 := by
      have h1 := Q2.card_eq_multiplicity; change Nat.card Q2 = pPart 2 (Nat.card D) at h1
      rw [h1]; unfold pPart
      have hge := (Nat.prime_two.dvd_iff_one_le_factorization Nat.card_pos.ne').mp h2d
      exact lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_self_pow (by omega) 2)
    have hQ2_norm_H : ((Q2 : Subgroup D).map D.subtype).Normal := by
      constructor; intro x hx g; rcases hx with ⟨y, hy, rfl⟩
      let ψ : MulAut D :=
        { toFun := fun d => ⟨g * d.1 * g⁻¹, hD_norm.conj_mem d.1 d.2 g⟩
          invFun := fun d => ⟨g⁻¹ * d.1 * g, by simpa [mul_assoc] using hD_norm.conj_mem' d.1 d.2 g⟩
          left_inv := fun d => Subtype.ext (by group)
          right_inv := fun d => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by
            change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
      have hQ2_char : (Q2 : Subgroup D).Characteristic := by
        have hQ2_normD : (Q2 : Subgroup D).Normal := by have : Group.IsNilpotent D := hD_nilp; exact inferInstance
        rw [Subgroup.characteristic_iff_map_le]; intro φ
        have huniq : ∀ Q' : Sylow 2 D, Q' = Q2 := fun Q' => by
          obtain ⟨u, hu⟩ := MulAction.exists_smul_eq D Q2 Q'
          apply Sylow.ext; rw [← hu, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
          ext z; change z ∈ Subgroup.map (MulAut.conj u).toMonoidHom (Q2 : Subgroup D) ↔ z ∈ (Q2 : Subgroup D)
          rw [Subgroup.mem_map]; constructor
          · rintro ⟨w, hw, rfl⟩; exact hQ2_normD.conj_mem w hw u
          · intro hz; refine ⟨u⁻¹ * z * u, by simpa [mul_assoc] using hQ2_normD.conj_mem' z hz u, ?_⟩
            change u * (u⁻¹ * z * u) * u⁻¹ = z; group
        exact le_of_eq (congr_arg (fun T : Sylow 2 D => (T : Subgroup D)) (huniq (Q2.mapSurjective φ.surjective)))
      exact ⟨ψ y, (Subgroup.characteristic_iff_map_le.mp hQ2_char ψ) ⟨y, hy, rfl⟩, rfl⟩
    have hle : (Q2 : Subgroup D).map D.subtype ≤ ⊥ := (le_corePSubgroup hQ2_norm_H (Q2.isPGroup'.map D.subtype)).trans (le_of_eq hO2H)
    have hcard1 : Nat.card Q2 = 1 := by
      rw [Nat.card_congr ((Q2 : Subgroup D).equivMapOfInjective D.subtype Subtype.val_injective).toEquiv,
        le_bot_iff.mp hle, Subgroup.card_bot]
    omega
  have hD_ne_bot : D ≠ ⊥ := fun hb => by
    have htop : Subgroup.centralizer (D : Set H) = ⊤ := by rw [hb, Subgroup.coe_bot]; ext h; simp [Subgroup.mem_centralizer_iff]
    have hH_bot : (⊤ : Subgroup H) ≤ ⊥ := hb ▸ htop ▸ centralizer_fittingSubgroup_le_of_isSolvable hSolvH
    have hH_card1 : Nat.card H = 1 := by
      rw [← Nat.card_congr Subgroup.topEquiv.toEquiv, le_bot_iff.mp hH_bot, Subgroup.card_bot]
    rw [hH_card1] at h2_dvd_H; revert h2_dvd_H; decide
  have hD_cyc : IsCyclic D := isCyclic_of_nilpotent_sylows_cyclic hD_nilp (fun q hq Q => by
    by_cases hq2 : q = 2
    · subst hq2
      have h1 : Nat.card Q = 1 := by
        have hc := Q.card_eq_multiplicity; change Nat.card Q = pPart 2 (Nat.card D) at hc
        rw [hc]; unfold pPart; rw [Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hD_odd.symm), pow_zero]
      have : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp h1).1; exact inferInstance
    · obtain ⟨Q_H, hQH_le⟩ := (Q.isPGroup'.map D.subtype).exists_le_sylow
      have hQH_cyc : IsCyclic Q_H := hodd_syl_cyc q hq2 Q_H
      let f : Q →* Q_H := { toFun := fun x => ⟨x.1.1, hQH_le ⟨x.1, x.2, rfl⟩⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
      have hf_inj : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : Q_H => z.1) h))
      let eImg : Q ≃* f.range := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
      exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective)
  have hHD_ab : IsMulCommutative (H ⧸ D) := by
    let conjD : H →* MulAut D :=
      { toFun := fun h =>
          { toFun := fun d => ⟨h * d.1 * h⁻¹, hD_norm.conj_mem d.1 d.2 h⟩
            invFun := fun d => ⟨h⁻¹ * d.1 * h, by simpa [mul_assoc] using hD_norm.conj_mem' d.1 d.2 h⟩
            left_inv := fun d => Subtype.ext (by group)
            right_inv := fun d => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by change h * (a.1 * b.1) * h⁻¹ = (h * a.1 * h⁻¹) * (h * b.1 * h⁻¹); group) }
        map_one' := by ext d; simp
        map_mul' := fun a b => MulEquiv.ext fun d => Subtype.ext (by
          change (a * b) * d.1 * (a * b)⁻¹ = a * (b * d.1 * b⁻¹) * a⁻¹
          simp only [mul_assoc]; congr 3; exact mul_inv_rev a b) }
    have hker_eq : conjD.ker = D := le_antisymm
      (fun h hh => centralizer_fittingSubgroup_le_of_isSolvable hSolvH (Subgroup.mem_centralizer_iff.mpr fun d hd => by
        have := congr_arg Subtype.val (MulEquiv.congr_fun hh ⟨d, hd⟩)
        change h * d * h⁻¹ = d at this; calc d * h = (h * d * h⁻¹) * h := by rw [this]
          _ = h * d := by group))
      (fun d hd => by
        ext x; change d * x.1 * d⁻¹ = x.1
        have hcomm : (⟨d, hd⟩ : D) * x = x * ⟨d, hd⟩ := hD_cyc.isMulCommutative.is_comm.comm ⟨d, hd⟩ x
        have hval : d * x.1 = x.1 * d := by simpa using congr_arg Subtype.val hcomm
        rw [hval]; group)
    let eHD : (H ⧸ D) ≃* conjD.range :=
      (QuotientGroup.quotientMulEquivOfEq hker_eq.symm).trans (QuotientGroup.quotientKerEquivRange conjD)
    have hAut_ab : IsMulCommutative (MulAut D) := isMulCommutative_mulAut_of_isCyclic
    exact ⟨⟨fun a b => eHD.injective (by rw [map_mul, map_mul]; exact Subtype.ext (hAut_ab.is_comm.comm _ _))⟩⟩
  let B_quot : Subgroup (H ⧸ D) :=
    { carrier := {q | Nat.Coprime (orderOf q) 2}
      one_mem' := by simp
      mul_mem' {a b} ha hb := (ha.mul_left hb).coprime_dvd_left (Commute.orderOf_mul_dvd_mul_orderOf (hHD_ab.is_comm.comm a b))
      inv_mem' {a} ha := by change Nat.Coprime (orderOf a⁻¹) 2; rwa [orderOf_inv] }
  let B : Subgroup H := B_quot.comap (QuotientGroup.mk' D)
  have hB_norm : B.Normal := by
    have : B_quot.Normal := ⟨fun x hx g => by rw [hHD_ab.is_comm.comm g x]; simpa using hx⟩
    exact Subgroup.Normal.comap inferInstance _
  have hB_odd : Nat.Coprime (Nat.card B) 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]; intro h2B
    obtain ⟨b, hb_ord⟩ := exists_prime_orderOf_dvd_card' 2 h2B
    have hord_q : orderOf (QuotientGroup.mk b.1 : H ⧸ D) ∣ 2 :=
      orderOf_dvd_of_pow_eq_one (by
        rw [← QuotientGroup.mk_pow]; have hp := pow_orderOf_eq_one b; rw [hb_ord] at hp
        have hp' : b.1 ^ 2 = 1 := by simpa using congr_arg Subtype.val hp
        rw [hp']; rfl)
    have hq1 : orderOf (QuotientGroup.mk b.1 : H ⧸ D) = 1 := by
      have hcop : Nat.Coprime (orderOf (QuotientGroup.mk b.1 : H ⧸ D)) 2 := b.2
      exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (dvd_refl _) hord_q)
    have hbD : b.1 ∈ D := (QuotientGroup.eq_one_iff b.1).mp (orderOf_eq_one_iff.mp hq1)
    have hord_D : orderOf (⟨b.1, hbD⟩ : D) = 2 := by
      rw [← Subgroup.orderOf_coe (⟨b.1, hbD⟩ : D), Subgroup.orderOf_coe b, hb_ord]
    have h2D : 2 ∣ Nat.card D := by
      let _ : Fintype D := Fintype.ofFinite D
      have h1 := orderOf_dvd_card (x := (⟨b.1, hbD⟩ : D))
      rwa [hord_D, ← Nat.card_eq_fintype_card] at h1
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hD_odd.symm) h2D
  have hHB_ab : IsMulCommutative (H ⧸ B) := by
    let π : (H ⧸ D) →* (H ⧸ B) := QuotientGroup.lift D (QuotientGroup.mk' B) (fun d hd => by
      change QuotientGroup.mk d = (1 : H ⧸ B); rw [QuotientGroup.eq_one_iff]
      change Nat.Coprime (orderOf (QuotientGroup.mk d : H ⧸ D)) 2
      rw [(QuotientGroup.eq_one_iff d).mpr hd, orderOf_one]; simp)
    have hsurj : Function.Surjective π := fun q => by obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨QuotientGroup.mk h, rfl⟩
    exact ⟨⟨fun a b => by
      obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b
      rw [← map_mul, ← map_mul, hHD_ab.is_comm.comm x y]⟩⟩
  have hHB_2p : IsPGroup 2 (H ⧸ B) := by
    rw [IsPGroup.iff_orderOf]; intro q; obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    let a : H ⧸ D := QuotientGroup.mk h
    let r := pPart 2 (orderOf a); let s := orderOf a / r
    have hr_dvd : r ∣ orderOf a := Nat.ordProj_dvd (orderOf a) 2
    have hrs : r * s = orderOf a := Nat.mul_div_cancel' hr_dvd
    have hs_cop : Nat.Coprime s 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]; intro h2s
      have hmul : 2 * pPart 2 (orderOf a) ∣ orderOf a := by
        rcases h2s with ⟨t, ht⟩
        exact ⟨t, calc orderOf a = r * s := hrs.symm
          _ = 2 * pPart 2 (orderOf a) * t := by rw [ht]; dsimp only [r]; ring⟩
      unfold pPart at hmul; rw [← pow_succ'] at hmul
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (orderOf_pos a).ne').mp hmul; omega
    have hqr : (QuotientGroup.mk h : H ⧸ B) ^ r = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      change Nat.Coprime (orderOf (a ^ r)) 2; rw [orderOf_pow, Nat.gcd_eq_right hr_dvd]; exact hs_cop
    exact (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hqr) |>.imp fun k hk => hk.2
  have hHB_nt : Nontrivial (H ⧸ B) := by
    have h2 : 2 ∣ Nat.card (H ⧸ B) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup B
      exact hB_odd.symm.dvd_of_dvd_mul_right (h1 ▸ h2_dvd_H)
    exact Finite.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_of_dvd Nat.card_pos h2))
  -- Step 3: Split V = V₀ ⊕ V₁ via D-averaging `π(v) = ∏_{b ∈ D} actH b v`!
  let : CommGroup V := { (inferInstance : Group V) with mul_comm := hV_ab.is_comm.comm }
  let _ : Fintype D := Fintype.ofFinite D
  let avgD : V →* V := { toFun := fun v => ∏ b : D, actH b.1 v, map_one' := by simp, map_mul' := fun u v => by simp [map_mul, Finset.prod_mul_distrib] }
  let V0 : Subgroup V := avgD.range
  let V1 : Subgroup V := avgD.ker
  have havg_D_inv : ∀ (b : D) (v : V), actH b.1 (avgD v) = avgD v := fun b v => by
    change actH b.1 (∏ c : D, actH c.1 v) = ∏ c : D, actH c.1 v; rw [map_prod]
    have hrew : ∀ c : D, actH b.1 (actH c.1 v) = actH (b * c).1 v := fun c => by rw [Subgroup.coe_mul, map_mul, MulAut.mul_apply]
    simp_rw [hrew]; exact Fintype.prod_equiv (Equiv.mulLeft b) _ _ (fun _ => rfl)
  have havg_fix : ∀ v : V, (∀ b : D, actH b.1 v = v) → avgD v = v := fun v hv => by
    change ∏ b : D, actH b.1 v = v; simp_rw [hv, Finset.prod_const, Finset.card_univ]
    have hodd : Fintype.card D % 2 = 1 := by
      rw [← Nat.card_eq_fintype_card]; have := Nat.prime_two.coprime_iff_not_dvd.mp hD_odd.symm; omega
    have hdiv := Nat.div_add_mod (Fintype.card D) 2
    rw [← hdiv, hodd, pow_add, pow_mul, hV_exp v, one_pow, one_mul, pow_one]
  have havg_idem : ∀ v : V, avgD (avgD v) = avgD v := fun v => havg_fix (avgD v) (fun b => havg_D_inv b v)
  have hV0_iff : ∀ v : V, v ∈ V0 ↔ ∀ b : D, actH b.1 v = v := fun v =>
    ⟨by rintro ⟨u, rfl⟩ b; exact havg_D_inv b u, fun hv => ⟨v, havg_fix v hv⟩⟩
  have hV01_bot : V0 ⊓ V1 = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨h0, h1⟩; exact (havg_fix v ((hV0_iff v).mp h0)).symm.trans h1
  have hV01_top : V0 ⊔ V1 = ⊤ := by
    rw [eq_top_iff]; intro v _
    rw [show v = avgD v * ((avgD v)⁻¹ * v) by group]
    exact Subgroup.mul_mem_sup ⟨v, rfl⟩ (by change avgD ((avgD v)⁻¹ * v) = 1; rw [map_mul, map_inv, havg_idem, inv_mul_cancel])
  have hV0_H_inv : ∀ (h : H) (v : V), v ∈ V0 → actH h v ∈ V0 := fun h v hv => by
    rw [hV0_iff] at hv ⊢; intro b
    let b' : D := ⟨h⁻¹ * b.1 * h, by simpa [mul_assoc] using hD_norm.conj_mem' b.1 b.2 h⟩
    have hrel : actH b.1 (actH h v) = actH h (actH b'.1 v) := by
      rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul]
      congr 2; change b.1 * h = h * (h⁻¹ * b.1 * h); group
    rw [hrel, hv b']
  have hV1_H_inv : ∀ (h : H) (v : V), v ∈ V1 → actH h v ∈ V1 := fun h v hv => by
    change avgD (actH h v) = 1
    have hcomm : avgD (actH h v) = actH h (avgD v) := by
      change ∏ b : D, actH b.1 (actH h v) = actH h (∏ b : D, actH b.1 v); rw [map_prod]
      let eD : D ≃ D :=
        { toFun := fun b => ⟨h⁻¹ * b.1 * h, by simpa [mul_assoc] using hD_norm.conj_mem' b.1 b.2 h⟩
          invFun := fun b => ⟨h * b.1 * h⁻¹, hD_norm.conj_mem b.1 b.2 h⟩
          left_inv := fun b => Subtype.ext (by group), right_inv := fun b => Subtype.ext (by group) }
      exact Fintype.prod_equiv eD _ _ (fun b => by
        rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul]
        congr 2; change b.1 * h = h * (h⁻¹ * b.1 * h); group)
    rw [hcomm, hv, map_one]
  have hV0_le2 : Nat.card V0 ≤ 2 := by
    have hD_nt : Nontrivial D := by
      rw [nontrivial_iff_exists_ne (1 : D)]; by_contra hall; push Not at hall
      exact hD_ne_bot (eq_bot_iff.mpr fun x hx => congr_arg Subtype.val (hall ⟨x, hx⟩))
    obtain ⟨d₀, hd₀_ne1⟩ := exists_ne (1 : D)
    have hd₀_cop : Nat.Coprime (orderOf d₀.1) 2 := by
      have hdvd : orderOf d₀.1 ∣ Nat.card D := by
        have h1 := orderOf_dvd_card (x := d₀)
        rwa [← orderOf_injective D.subtype Subtype.val_injective d₀, ← Nat.card_eq_fintype_card] at h1
      exact hD_odd.coprime_dvd_left hdvd
    let emb : V0 → {v : V // actH d₀.1 v = v} := fun ⟨v, hv⟩ => ⟨v, (hV0_iff v).mp hv d₀⟩
    exact (Nat.card_le_card_of_injective emb (fun a b h => Subtype.ext (congr_arg (fun z : {v : V // actH d₀.1 v = v} => z.1) h))).trans
      (hfix_le2 d₀.1 (fun h => hd₀_ne1 (Subtype.ext h)) hd₀_cop)
  have hV0_triv : ∀ (h : H) (v : V), v ∈ V0 → actH h v = v := fun h v hv => by
    by_cases hv1 : v = 1
    · rw [hv1, map_one]
    · by_contra hne
      have hne1 : actH h v ≠ 1 := fun h1 => hv1 ((actH h).injective (h1.trans (map_one _).symm))
      let emb : Fin 3 → V0 := ![1, ⟨v, hv⟩, ⟨actH h v, hV0_H_inv h v hv⟩]
      have hemb_inj : Function.Injective emb := by
        intro i j hij; have hf3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
        rcases hf3 i with rfl | rfl | rfl <;> rcases hf3 j with rfl | rfl | rfl
        · rfl
        · exact absurd (congr_arg Subtype.val hij).symm hv1
        · exact absurd (congr_arg Subtype.val hij).symm hne1
        · exact absurd (congr_arg Subtype.val hij) hv1
        · rfl
        · exact absurd (congr_arg Subtype.val hij).symm hne
        · exact absurd (congr_arg Subtype.val hij) hne1
        · exact absurd (congr_arg Subtype.val hij) hne
        · rfl
      have := Nat.card_le_card_of_injective emb hemb_inj
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this; omega
  have hH_faith_V1 : ∀ h : H, (∀ v : V1, actH h v.1 = v.1) → h = 1 := fun h hv1 => by
    apply hactH_inj; ext v
    have hmem : v ∈ ((V0 ⊔ V1 : Subgroup V) : Set V) := hV01_top ▸ Subgroup.mem_top v
    rw [Subgroup.normal_mul V0 V1] at hmem
    rcases Set.mem_mul.mp hmem with ⟨u, hu, w, hw, rfl⟩
    rw [map_mul, hV0_triv h u hu, hv1 ⟨w, hw⟩]; simp
  have hV1_ge4 : 4 ≤ Nat.card V1 := by
    obtain ⟨k, hk⟩ := (hV_p.to_subgroup V1).exists_card_eq
    have hk2 : 2 ≤ k := by
      by_contra hlt; push Not at hlt
      have hle2 : Nat.card V1 ≤ 2 := by rw [hk]; interval_cases k <;> decide
      have hH_triv : ∀ h : H, h = 1 := fun h => hH_faith_V1 h (fun v => by
        by_cases hv1 : v = 1
        · rw [hv1]; exact map_one _
        · by_contra hne
          have hne1 : actH h v.1 ≠ 1 := fun h1 => hv1 (Subtype.ext ((actH h).injective (h1.trans (map_one _).symm)))
          let emb : Fin 3 → V1 := ![1, v, ⟨actH h v.1, hV1_H_inv h v.1 v.2⟩]
          have hemb_inj : Function.Injective emb := by
            intro i j hij; have hf3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
            rcases hf3 i with rfl | rfl | rfl <;> rcases hf3 j with rfl | rfl | rfl
            · rfl
            · exact absurd hij.symm hv1
            · exact absurd (congr_arg Subtype.val hij).symm hne1
            · exact absurd hij hv1
            · rfl
            · exact absurd (congr_arg Subtype.val hij).symm hne
            · exact absurd (congr_arg Subtype.val hij) hne1
            · exact absurd (congr_arg Subtype.val hij) hne
            · rfl
          have := Nat.card_le_card_of_injective emb hemb_inj
          rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this; omega)
      have hH1 : Nat.card H = 1 := Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => (hH_triv a).trans (hH_triv b).symm⟩, ⟨1⟩⟩
      rw [hH1] at h2_dvd_H; revert h2_dvd_H; decide
    rw [hk]; exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)
  -- Step 4–5: Call modular prop35_step4_V1_and_H_iso!
  have hactH_Xbar : ∀ (g : Xbar) (v : V), (actH (eXbarV_H (QuotientGroup.mk g)) v).1 = g * v.1 * g⁻¹ := fun g v => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    change (actH (QuotientGroup.mk x : H) v).1 = _
    exact hactH_mk x v
  obtain ⟨hV_eq4, hH_eq6, hD_eq3, hH_na, hV0_bot, hXbar_iso_S4⟩ :=
    prop35_step4_V1_and_H_iso Xbar hRXbar V hV_p hV_ab hV_exp H eXbarV_H h2_dvd_H
      D hD_odd hD_ne_bot B hB_odd hHB_ab hHB_2p hHB_nt
      actH hactH_Xbar V0 V1 hV0_iff hV01_bot hV01_top hV0_le2 hV0_H_inv hV0_triv hV1_H_inv hH_faith_V1 hV1_ge4
  -- Steps 6–7 via prop35_step6_7_from_xbar_s4!
  have hVN_eq4 : Nat.card (N ⧸ frattini N) = 4 := (Nat.card_congr eVN.toEquiv).trans hV_eq4
  have hD_fpf : ∀ (h : H), orderOf h = 3 → ∀ (x : X), h = QuotientGroup.mk x →
      ∀ (n : N), x * n.1 * x⁻¹ * n.1⁻¹ ∈ ΦN → n.1 ∈ ΦN := by
    intro h hord x hx n hcomm
    have hh_D : h ∈ D := by
      by_contra hnotD
      have hdisj : D ⊓ Subgroup.zpowers h = ⊥ := by
        rw [eq_bot_iff]; intro a ⟨haD, ⟨k, hk⟩⟩; by_contra hne
        have ha_ord : orderOf a = 3 := by
          have hdvd : orderOf a ∣ 3 := by
            let _ : Fintype D := Fintype.ofFinite D
            have hordD := Subgroup.orderOf_coe (⟨a, haD⟩ : D)
            change orderOf a = orderOf (⟨a, haD⟩ : D) at hordD
            rw [hordD, ← hD_eq3, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
          exact (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left (fun h0 => hne (orderOf_eq_one_iff.mp h0))
        have ha_zp : a ∈ Subgroup.zpowers h := ⟨k, hk⟩
        have heq := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ha_zp)
          (by rw [Nat.card_zpowers, Nat.card_zpowers, ha_ord, hord])
        exact hnotD ((heq ▸ Subgroup.zpowers_le.mpr haD) (Subgroup.mem_zpowers h))
      let f : D × Subgroup.zpowers h → H := fun q => q.1.1 * q.2.1
      have hf_inj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq => by
        change a₁.1 * b₁.1 = a₂.1 * b₂.1 at heq
        have hmem : a₂.1⁻¹ * a₁.1 ∈ D ⊓ Subgroup.zpowers h := ⟨D.mul_mem (inv_mem a₂.2) a₁.2, by
          rw [show a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ from eq_mul_inv_of_mul_eq (by
            calc a₂.1⁻¹ * a₁.1 * b₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) := by group
              _ = a₂.1⁻¹ * (a₂.1 * b₂.1) := by rw [heq]
              _ = b₂.1 := by group)]
          exact Subgroup.mul_mem _ b₂.2 (inv_mem b₁.2)⟩
        rw [hdisj, Subgroup.mem_bot] at hmem
        have ha : a₁ = a₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
        subst ha; exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq))
      have h9 := Nat.card_le_card_of_injective f hf_inj
      rw [Nat.card_prod, hD_eq3, Nat.card_zpowers, hord, hH_eq6] at h9; omega
    have hgen : Subgroup.zpowers h = D :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hh_D) (by rw [Nat.card_zpowers, hord, hD_eq3])
    let v : V := ⟨QuotientGroup.mk n.1, ⟨n.1, n.2, rfl⟩⟩
    have hv_fix : actH h v = v := Subtype.ext (by
      rw [hx, hactH_mk]
      change (QuotientGroup.mk (x * n.1 * x⁻¹) : Xbar) = QuotientGroup.mk n.1
      have h1 : (QuotientGroup.mk (x * n.1 * x⁻¹ * n.1⁻¹) : Xbar) = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
      exact eq_of_mul_inv_eq_one h1)
    have hv_D : ∀ b : D, actH b.1 v = v := fun b => by
      rcases (hgen.symm ▸ b.2 : b.1 ∈ Subgroup.zpowers h) with ⟨k, hk⟩
      rw [← hk, map_zpow]
      have h1 : ∀ m : ℕ, (actH h ^ m) v = v := fun m => by
        induction m with | zero => rfl | succ m ih => rw [pow_succ', MulAut.mul_apply, ih, hv_fix]
      cases k with
      | ofNat m => exact h1 m
      | negSucc m =>
        have hin : (actH h)⁻¹ v = v := (actH h).symm_apply_eq.mpr hv_fix.symm
        rw [zpow_negSucc, ← inv_pow]
        induction (m + 1) with | zero => rfl | succ r ih => rw [pow_succ', MulAut.mul_apply, ih, hin]
    have hv0 : v ∈ V0 := (hV0_iff v).mpr hv_D
    rw [hV0_bot, Subgroup.mem_bot] at hv0
    exact (QuotientGroup.eq_one_iff n.1).mp (congr_arg Subtype.val hv0)
  exact prop35_step6_7_from_xbar_s4 X hRX hH_eq6 hH_na hH_faith hVN_eq4 hXbar_iso_S4 hD_fpf

end Rukolaine.Proofs
