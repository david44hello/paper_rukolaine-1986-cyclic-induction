/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Defs.SolvableDefs
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Defs.ExternalHypotheses
public import Rukolaine.Defs.StatementHelpers
import Rukolaine.Proofs.CharRingBasic
import Rukolaine.Proofs.Theorem11
import Rukolaine.Proofs.ConditionF
import Rukolaine.Proofs.ArtinBrauer
import Rukolaine.Proofs.CentralizerInertia
import Rukolaine.Proofs.PolyNonvanishing
import Rukolaine.Proofs.SmallSupportAbelian
import Rukolaine.Proofs.HeisenbergLocal
import Rukolaine.Proofs.NormalSylow
import Rukolaine.Proofs.CoprimeReduction
import Rukolaine.Proofs.SolvableMain
import Rukolaine.Proofs.SolvableProp34
import Rukolaine.Proofs.SolvableProp35
import Rukolaine.Proofs.HeisenbergComplements
import Rukolaine.Proofs.ThinAndRadicalBasics
import Rukolaine.Proofs.Prop42And43Main
import Rukolaine.Proofs.PSL2Analysis
import Rukolaine.Proofs.Section5Central
import Rukolaine.Proofs.F11Frobenius
import Rukolaine.Proofs.Section5OddModule
import Rukolaine.Proofs.Section5Split
import Rukolaine.Proofs.Section5Noncentral
import Rukolaine.Proofs.Section5Main
import Rukolaine.Proofs.PaperExtras

/-!
# Frozen Paper Statements — Complete Resolution of Rukolaine's (1986) Problem

This module freezes the exact Lean 4 theorem statements corresponding to every numbered
theorem, proposition, lemma, corollary, and key running-text claim of the focused paper
*Solution of Rukolaine's (1986) Cyclic Induction Problem* (*Kourovka Notebook* Problem 10.50).

- All CFSG-free statements (Sections 1–3: Theorems 1.1, 1.2, 3.6; Lemmas 2.1–2.7, 3.2;
  Propositions 3.1, 3.3–3.5; plus Lemma 4.1(2), Proposition 4.4, Lemma 5.1(3), and
  Remark 1.4 symmetric/alternating thresholds) carry ZERO external hypotheses.
- Nonsolvable classification statements (Theorem 1.3, Theorem 5.8, and Sections 4–5) take
  only explicit named published hypotheses from `Rukolaine.Defs.ExternalHypotheses`.
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical

namespace Rukolaine.Paper

/-! ## Section 1: Running-Text Claims and Main Theorems (1.1, 1.2, 1.3, Remark 1.4) -/

/-- Section 1 (running text): `I(G)` is an ideal of the character ring `R(G)`. -/
theorem cyclicIndSubgroup_ideal {G : Type*} [Group G] [Finite G]
    {χ α : G → ℂ} (hχ : χ ∈ charRing G) (hα : α ∈ cyclicIndSubgroup G) :
    χ * α ∈ cyclicIndSubgroup G :=
  Rukolaine.Proofs.cyclicIndSubgroup_ideal_proved hχ hα

/-- Section 1 (running text): `S_3` satisfies `(R)` and in fact `R(S_3) = I(S_3)`. -/
theorem example_S3_hasPropertyR :
    HasPropertyR (Equiv.Perm (Fin 3)) ∧
    charRing (Equiv.Perm (Fin 3)) = cyclicIndSubgroup (Equiv.Perm (Fin 3)) :=
  Rukolaine.Proofs.example_S3_hasPropertyR_proved

/-- Section 1 (running text): `C_2^2` satisfies `(R)`, while `1_{C_2^2} ∉ I(C_2^2)`. -/
theorem example_C2sq_hasPropertyR :
    HasPropertyR (Multiplicative (Fin 2 → ZMod 2)) ∧
    trivChar (Multiplicative (Fin 2 → ZMod 2)) ∉
      cyclicIndSubgroup (Multiplicative (Fin 2 → ZMod 2)) :=
  Rukolaine.Proofs.example_C2sq_hasPropertyR_proved

/-- Section 1 (running text): equivalence of the three characterizations of Condition `(F)`:
nilpotent mixed-prime subgroups cyclic, `p`-local centralizer condition for all primes `p`,
and absence of `C_q × C_p^2` (`p ≠ q`) and `C_q × Q_8` (`q` odd). -/
theorem hasConditionF_tfae {G : Type*} [Group G] [Finite G] :
    (HasConditionF G ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → HasLocalConditionF G p) ∧
    (HasConditionF G ↔ NoForbiddenMixedSubgroup G) :=
  Rukolaine.Proofs.hasConditionF_tfae_proved

/-- Section 1 (running text): property `(R)` is not inherited by subgroups:
`PGL_2(27)` satisfies `(R)` while its index-`2` simple subgroup `PSL_2(27)` does not. -/
theorem example_PGL2_27_vs_PSL2_27 :
    HasPropertyR (PGL(2, GaloisField 3 3)) ∧ ¬ HasPropertyR (PSL(2, GaloisField 3 3)) :=
  Rukolaine.Proofs.example_PGL2_27_vs_PSL2_27_proved

/-- **Theorem 1.1, Step 1**: For every prime `p` and arbitrary `P ∈ Syl_p(G)` (without
normalizer control), `Res_P^G(R(G)_{(p)}) = K_p(G)_{(p)}`. -/
theorem thm_1_1_step1 {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (P : Sylow p G) :
    (∀ χ ∈ charRing G, resChar (P : Subgroup G) χ ∈ fusionLattice P) ∧
    (∀ θ ∈ fusionLattice P, ∃ (m : ℤ) (χ : G → ℂ),
      ¬ (p : ℤ) ∣ m ∧ χ ∈ charRing G ∧ resChar (P : Subgroup G) χ = (m : ℂ) • θ) :=
  Rukolaine.Proofs.thm_1_1_step1_proved p P

/-- **Theorem 1.1** (All-Group Local and Fusion Recognition, CFSG-free):
`G` has property `(R)` iff for every prime `p ∣ |G|` with noncyclic `P ∈ Syl_p(G)`:
(1) `HasLocalConditionF G p`, and
(2) equivalently (a) `rk_{𝔽_p}(M_p(G)) = k_p(G)` and (b) `K_p(G) mod p ⊆ 𝔽_p · 1_P + I_p(P)`. -/
theorem thm_1_1_local {G : Type*} [Group G] [Finite G] :
    (HasPropertyR G ↔
      ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G → ∀ P : Sylow p G, ¬ IsCyclic P →
        HasLocalConditionF G p ∧ HasDoubleCosetRankCondition P) ∧
    (HasPropertyR G ↔
      ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G → ∀ P : Sylow p G, ¬ IsCyclic P →
        HasLocalConditionF G p ∧ HasFusionCondition P) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G → ∀ P : Sylow p G, ¬ IsCyclic P →
      HasLocalConditionF G p → (HasDoubleCosetRankCondition P ↔ HasFusionCondition P)) :=
  Rukolaine.Proofs.thm_1_1_local_proved

/-- **Theorem 1.2** (Complete Classification of Solvable Rukolaine Groups, CFSG-free):
(a) Sylow–normalizer pair classification via Condition `(F)` and Table 2;
(b) exact five-base recursive semidirect construction from `{1, S_4, GL_2(3), 2^- · S_4, AGL_2(3)}`. -/
theorem thm_1_2_solvable (G : Type) [Group G] [Finite G] :
    (Group.IsSolvable G →
      (HasPropertyR G ↔
        HasConditionF G ∧
        ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∀ P : Sylow p G, InSolvableSylowTable p P)) ∧
    ((Group.IsSolvable G ∧ HasPropertyR G) ↔ SolvableRukolaineGen G) :=
  Rukolaine.Proofs.thm_1_2_solvable_proved G

/-- **Theorem 1.3** (Complete Classification of Nonsolvable Rukolaine Groups, via CFSG):
a finite nonsolvable group `G` has property `(R)` iff `G` realizes one of the tags of
`NonsolvableRukolaineTag`, partitioned into (1) simple, (2) proper almost-simple, and
(3) nontrivial solvable radical. -/
theorem thm_1_3_nonsolvable
    (hFT : FeitThompson)
    (hAsch : AschbacherThinTheorem)
    (hHer : HeringTransitiveTheorem)
    (hDick : DicksonPSL2Subgroups)
    (hBloom : BloomPSL3Maximal)
    (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) :
    (HasPropertyR G ↔ ∃ t : NonsolvableRukolaineTag, RealizesNonsolvableTag G t) ∧
    (∀ t : NonsolvableRukolaineTag, RealizesNonsolvableTag G t →
      (t.isSimplePart ↔ solvableRadical G = ⊥ ∧ IsSimpleGroup G) ∧
      (t.isProperAlmostSimplePart ↔ solvableRadical G = ⊥ ∧ ¬ IsSimpleGroup G) ∧
      (t.isNontrivialRadicalPart ↔ solvableRadical G ≠ ⊥)) :=
  Rukolaine.Proofs.thm_1_3_nonsolvable_proved hFT hAsch hHer hDick hBloom hATLAS G hns

/-- **Theorem 1.3 (pairwise non-isomorphism)**: distinct tags in `NonsolvableRukolaineTag`
represent pairwise non-isomorphic finite groups. -/
theorem thm_1_3_pairwise_nonisom
    (hATLAS : ATLASThinGroupFacts)
    {G : Type} [Group G] [Finite G] {t₁ t₂ : NonsolvableRukolaineTag}
    (h₁ : RealizesNonsolvableTag G t₁) (h₂ : RealizesNonsolvableTag G t₂) :
    t₁ = t₂ :=
  Rukolaine.Proofs.thm_1_3_pairwise_nonisom_proved hATLAS h₁ h₂

/-- **Remark 1.4 (symmetric and alternating thresholds, CFSG-free)**:
`S_n` satisfies `(R)` iff `n ≤ 5`, and `A_n` satisfies `(R)` iff `n ≤ 6`. -/
theorem rem_1_4_sn_an_thresholds (n : ℕ) :
    (HasPropertyR (Equiv.Perm (Fin n)) ↔ n ≤ 5) ∧
    (HasPropertyR (alternatingGroup (Fin n)) ↔ n ≤ 6) :=
  Rukolaine.Proofs.rem_1_4_sn_an_thresholds_proved n

/-- **Remark 1.4 (classical isomorphisms)**:
`A_5 ≅ PSL_2(4) ≅ PSL_2(5)`, `A_6 ≅ PSL_2(9)`, `PSL_3(2) ≅ PSL_2(7)`, `PGL_2(5) ≅ S_5 ≅ PSL_2(4) ⋊ C_2`. -/
theorem rem_1_4_classical_isoms :
    Nonempty (alternatingGroup (Fin 5) ≃* PSL(2, GaloisField 2 2)) ∧
    Nonempty (alternatingGroup (Fin 5) ≃* PSL(2, ZMod 5)) ∧
    Nonempty (alternatingGroup (Fin 6) ≃* PSL(2, GaloisField 3 2)) ∧
    Nonempty (PSL(3, ZMod 2) ≃* PSL(2, ZMod 7)) ∧
    Nonempty (PGL(2, ZMod 5) ≃* Equiv.Perm (Fin 5)) ∧
    Nonempty (Equiv.Perm (Fin 5) ≃* PSL2FieldExt 2) :=
  Rukolaine.Proofs.rem_1_4_classical_isoms_proved

/-- **Remark 1.4 (excluded nonsolvable families and extensions)**: no Suzuki group
`Sz(2^{2m+1})`, Tits group `²F_4(2)'`, unitary group `PSU_3(p^f)` (`p^f ≥ 3`), nor any
extension having one as a quotient satisfies `(R)`. -/
theorem rem_1_4_family_exclusions
    (hATLAS : ATLASThinGroupFacts)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    ((∃ m : ℕ, 1 ≤ m ∧ Nonempty ((G ⧸ N) ≃* SuzukiGroup m)) ∨
     IsTitsGroup (G ⧸ N) ∨
     (∃ (p f : ℕ) (_ : Fact p.Prime), 1 ≤ f ∧ 3 ≤ p ^ f ∧ Nonempty ((G ⧸ N) ≃* PSU3 p f))) →
    ¬ HasPropertyR G :=
  Rukolaine.Proofs.rem_1_4_family_exclusions_proved hATLAS N

/-! ## Section 2: Foundations, Local-Fusion Recognition, and Universal Obstructions (CFSG-free) -/

/-- **Lemma 2.1** (Quotient inheritance, Mackey restriction, and localization). -/
theorem lem_2_1_basics {G : Type*} [Group G] [Finite G] :
    (∀ (N : Subgroup G) [N.Normal], HasPropertyR G → HasPropertyR (G ⧸ N)) ∧
    (∀ (H : Subgroup G) (α : G → ℂ), α ∈ cyclicIndSubgroup G →
      resChar H α ∈ cyclicIndSubgroup H) ∧
    (HasPropertyR G ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → HasLocalPropertyR G p) :=
  Rukolaine.Proofs.lem_2_1_basics_proved

/-- **Lemma 2.2** (Necessity of `(F)` and `p`-local Brauer reduction). -/
theorem lem_2_2_brauer {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (hdvd : p ∣ Nat.card G) (P : Sylow p G) :
    (IsCyclic P → HasLocalFullCyclicInd G p) ∧
    (HasLocalPropertyR G p → HasLocalConditionF G p) ∧
    (HasLocalConditionF G p →
      (HasLocalPropertyR G p ↔
        ∀ χ ∈ charRing G, ∃ (c : ℤ) (α : P → ℂ), α ∈ cyclicIndSubgroup P ∧
          ∃ (β : P → ℂ), β ∈ charRing P ∧
            resChar (P : Subgroup G) χ = (c : ℂ) • trivChar P + α + (p : ℂ) • β)) :=
  Rukolaine.Proofs.lem_2_2_brauer_proved p hp hdvd P

/-- **Lemma 2.3** (Orbit-wise `m(x)^2` and normal-abelian centralizer bounds). -/
theorem lem_2_3_centralizer {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (P : Sylow p G) (hnc : ¬ IsCyclic P) (hloc : HasLocalPropertyR G p) :
    -- (1) At most two G-conjugacy classes of p-elements satisfy |C_G(x)|_p > m(x)^2
    (Nat.card {c : ConjClasses G //
        ∀ x ∈ c.carrier, IsPElement p x ∧
          (maxCyclicOrder G p x) ^ 2 < pPart p (Nat.card (Subgroup.centralizer ({x} : Set G)))} ≤ 2) ∧
    -- Corollary of (1): when |P| > exp(P)^2, Z(P) is elementary abelian and Z(P) \ {1} is one G-class
    ((Monoid.exponent P) ^ 2 < Nat.card P →
      (∀ z : P, z ∈ Subgroup.center P → z ^ p = 1) ∧
      (∀ z₁ z₂ : P, z₁ ∈ Subgroup.center P → z₂ ∈ Subgroup.center P →
        z₁ ≠ 1 → z₂ ≠ 1 → ∃ g : G, g * z₁.1 * g⁻¹ = z₂.1)) ∧
    -- (2) Normal abelian p-subgroup bound
    (∀ (R : Subgroup G), R.Normal → IsPGroup p R → IsMulCommutative R →
      let e₀ := Monoid.exponent R
      (∀ x : G, x ∈ R →
        Nat.card R * maxCyclicOrder G p x ≤ e₀ * pPart p (Nat.card (Subgroup.centralizer ({x} : Set G)))) ∧
      (e₀ * Monoid.exponent P < Nat.card R →
        (∀ x : R, x ^ p = 1) ∧
        ∀ x y : G, x ∈ R → y ∈ R → x ≠ 1 → y ≠ 1 → ∃ g : G, g * x * g⁻¹ = y) ∧
      ((∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ K < R) →
        Nat.card R ≤ e₀ * Monoid.exponent P)) :=
  Rukolaine.Proofs.lem_2_3_centralizer_proved p hp P hnc hloc

/-- **Lemma 2.4** (Normal-subgroup inertia inequality and multiplicity-one refinement). -/
theorem lem_2_4_inertia {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (hloc : HasLocalPropertyR G p)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (θ : N → ℂ) (hθ_irr : IsIrredChar N θ) (hθ_ne : θ ≠ trivChar N) :
    let J : Subgroup G := inertiaSubgroup N θ
    let N_in_J : Subgroup J := N.subgroupOf J
    haveI : N_in_J.Normal := Subgroup.normal_subgroupOf
    -- (1) General inertia inequality |S| ≤ exp(S)^2
    (∀ S : Sylow p (J ⧸ N_in_J), Nat.card S ≤ (Monoid.exponent S) ^ 2) ∧
    -- (2) Multiplicity-one / extension refinement: if Ind_N^G(θ) has an irreducible constituent
    --     with multiplicity not divisible by p, then S is cyclic
    ((∃ χ : G → ℂ, IsIrredChar G χ ∧
        ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ charInner (indChar N θ) χ = (m : ℂ)) →
      ∀ S : Sylow p (J ⧸ N_in_J), IsCyclic S) :=
  Rukolaine.Proofs.lem_2_4_inertia_proved p hp hloc N hN θ hθ_irr hθ_ne

/-- **Lemma 2.4(1) Corollary**: For every nontrivial normal `p`-subgroup `N ◁ G` and `P ∈ Syl_p(G)`,
`|P/N| ≤ exp(P/N)^2`. -/
theorem lem_2_4_normal_pgroup_cor {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (hloc : HasLocalPropertyR G p)
    (N : Subgroup G) [N.Normal] (hN_ne : N ≠ ⊥) (hN_p : IsPGroup p N)
    (P : Sylow p G) :
    let N_in_P : Subgroup P := N.subgroupOf (P : Subgroup G)
    haveI : N_in_P.Normal := Subgroup.normal_subgroupOf
    Nat.card (P ⧸ N_in_P) ≤ (Monoid.exponent (P ⧸ N_in_P)) ^ 2 :=
  Rukolaine.Proofs.lem_2_4_normal_pgroup_cor_proved p hp hloc N hN_ne hN_p P

/-- **Lemma 2.5 (finite-grid polynomial nonvanishing bound)**: any nonzero polynomial
`F ∈ 𝔽_p[x_1, …, x_d]` of total degree `D ≤ p - 1` has at least `(p - D) * p^(d - 1)` nonzero
values on `𝔽_p^d`. -/
theorem lem_2_5_poly_nonvanishing (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d)
    (F : MvPolynomial (Fin d) (ZMod p)) (hF : F ≠ 0) (hdeg : F.totalDegree ≤ p - 1) :
    (p - F.totalDegree) * p ^ (d - 1) ≤
      Nat.card {x : Fin d → ZMod p // MvPolynomial.eval x F ≠ 0} :=
  Rukolaine.Proofs.lem_2_5_poly_nonvanishing_proved p d hd F hF hdeg

/-- **Lemma 2.5** (Higher-exponent restriction and small-support obstructions). -/
theorem lem_2_5_small_support {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (P : Sylow p G) (hnc : ¬ IsCyclic P) (hloc : HasLocalPropertyR G p) :
    -- (1) Higher-exponent abelian restriction
    (∀ (A : Subgroup G), IsPGroup p A → IsMulCommutative A → ¬ IsCyclic A →
      let U : Subgroup A := Subgroup.closure {y : A | ∃ x : A, y = x ^ p}
      ∀ α ∈ cyclicIndSubgroup A, ∃ β ∈ charRing U, resChar U α = (p : ℂ) • β) ∧
    (∀ μ : LinearChar G, orderOf (μ.comp (P : Subgroup G).subtype) < p ^ 2) ∧
    -- (2) Small-support obstruction: quotient C_p forces p = 2 and d(P) = 2
    ((∃ φ : G →* Multiplicative (ZMod p), Function.Surjective φ) →
      p = 2 ∧ genRank 2 P = 2) :=
  Rukolaine.Proofs.lem_2_5_small_support_proved p hp P hnc hloc

/-- **Lemma 2.6** (Controlled-fusion lifting and exact abelian-Sylow criterion). -/
theorem lem_2_6_abelian {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (P : Sylow p G) :
    -- (1) Burnside fusion for abelian Sylow + controlled-fusion lifting
    (IsMulCommutative P →
      ∀ (x y : P) (g : G), g * x.1 * g⁻¹ = y.1 →
        ∃ n : Subgroup.normalizer (P : Set G), n.1 * x.1 * n.1⁻¹ = y.1) ∧
    ((∀ (x y : P) (g : G), g * x.1 * g⁻¹ = y.1 →
        ∃ n : Subgroup.normalizer (P : Set G), n.1 * x.1 * n.1⁻¹ = y.1) →
      ∀ θ ∈ charRing P,
        (∀ (n : Subgroup.normalizer (P : Set G)) (x : P),
          θ (conjInSubgroup (P : Subgroup G) n x) = θ x) →
        θ ∈ fusionLattice P) ∧
    -- (2) Exact abelian-Sylow criterion
    (IsMulCommutative P → HasLocalConditionF G p →
      (HasLocalPropertyR G p ↔
        IsCyclic P ∨
        (Nonempty (P ≃* Multiplicative (Fin 2 → ZMod p)) ∧
          ActionPuncturedLineStable p (normalizerConjAction (P : Subgroup G))) ∨
        (∃ f : ℕ, 3 ≤ f ∧ Nonempty (P ≃* Multiplicative (Fin f → ZMod p)) ∧
          ActionTransitiveOnPuncturedDual (normalizerConjAction (P : Subgroup G))))) :=
  Rukolaine.Proofs.lem_2_6_abelian_proved p hp P

/-- **Lemma 2.7** (Nilpotent Rukolaine groups and odd Heisenberg local criterion). -/
theorem lem_2_7_nilp_heis :
    -- (1) Classification of nilpotent Rukolaine groups
    (∀ (G : Type) [Group G] [Finite G], Group.IsNilpotent G →
      (HasPropertyR G ↔
        IsCyclic G ∨
        Nonempty (G ≃* Multiplicative (Fin 2 → ZMod 2)) ∨
        (∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃* DihedralGroup (2 ^ (n - 1)))) ∨
        (∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
        (∃ (n : ℕ) (hn : 4 ≤ n), Nonempty (G ≃* SemidihedralGroup n hn)))) ∧
    -- (2) Odd Heisenberg local criterion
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
  Rukolaine.Proofs.lem_2_7_nilp_heis_proved

/-! ## Section 3: Complete Classification of Solvable Rukolaine Groups (CFSG-free) -/

/-- **Proposition 3.1** (Normal Sylow `p`-subgroup). -/
theorem prop_3_1_normal_sylow {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (hR : HasPropertyR G) (P : Sylow p G) (hNorm : (P : Subgroup G).Normal) :
    InSolvableSylowTable p P :=
  Rukolaine.Proofs.prop_3_1_normal_sylow_proved p hp hR P hNorm

/-- **Lemma 3.2(3)** (Prime-field constraint, holding under Condition `(F)` alone without
assuming solvability): if `V ◁ Y` is a normal elementary abelian `p`-subgroup of rank `d`
and `Y` satisfies Condition `(F)`, then every nonidentity `p'`-element of `Y/V` acting on `V`
fixes a subspace of order at most `p`, and if `E ≅ C_q^2 ≤ Y/V` (`q ≠ p` prime) acts
faithfully on `V`, then `q ∣ (p - 1)` and `d ≤ q + 1`. -/
theorem lem_3_2_prime_field {Y : Type*} [Group Y] [Finite Y]
    (hF : HasConditionF Y) (p : ℕ) (hp : p.Prime)
    (V : Subgroup Y) [V.Normal] (hVp : IsPGroup p V) (hVab : IsMulCommutative V)
    (hVexp : ∀ v : V, v ^ p = 1) (d : ℕ) (hVcard : Nat.card V = p ^ d) :
    -- Every nonidentity p'-element of Y/V acting faithfully on V fixes at most p elements of V
    (∀ y : Y, ¬ (∀ v : V, y * v.1 * y⁻¹ = v.1) → Nat.Coprime (orderOf (QuotientGroup.mk y : Y ⧸ V)) p →
      Nat.card {v : V // y * v.1 * y⁻¹ = v.1} ≤ p) ∧
    -- Every E ≅ C_q^2 ≤ Y/V acting faithfully on V forces q ∣ (p - 1) and d ≤ q + 1
    (∀ (q : ℕ) (_ : q.Prime), q ≠ p →
      ∀ E : Subgroup (Y ⧸ V), Nonempty (E ≃* Multiplicative (Fin 2 → ZMod q)) →
        (∀ y : Y, (QuotientGroup.mk y : Y ⧸ V) ∈ E →
          (∀ v : V, y * v.1 * y⁻¹ = v.1) → y ∈ V) →
        q ∣ (p - 1) ∧ d ≤ q + 1) :=
  Rukolaine.Proofs.lem_3_2_prime_field_proved hF p hp V hVp hVab hVexp d hVcard

/-- **Lemma 3.2** (Reduction to `O_{p'}(G) = 1` and five coprime constraints, parts (1), (2),
(4), and (5); part (3) is stated in full generality without solvability in `lem_3_2_prime_field`). -/
theorem lem_3_2_coprime_reduction {G : Type*} [Group G] [Finite G]
    (hSolv : Group.IsSolvable G) (hR : HasPropertyR G) (p : ℕ) (hp : p.Prime)
    (hdvd : p ∣ Nat.card G) :
    let X := G ⧸ corePPrimeSubgroup G p
    let N := corePSubgroup X p
    let H := X ⧸ N
    let ΦN : Subgroup X := frattiniCorePMap X p
    haveI hΦN_norm : ΦN.Normal := frattiniCorePMap_normal X p
    let Xbar := X ⧸ ΦN
    let V : Subgroup Xbar := N.map (QuotientGroup.mk' ΦN)
    let d := genRank p N
    -- (1) X satisfies (R) and preserves P ∈ Syl_p(G) and its Table-2 status
    HasPropertyR X ∧
    (∀ P : Sylow p G, ∀ PX : Sylow p X, InSolvableSylowTable p P ↔ InSolvableSylowTable p PX) ∧
    -- (2) O_p(H) = 1, H acts faithfully on V = N / Φ(N), cyclic N forces p ∤ |H|,
    --     and nonnormal P forces p ∣ |H| and d ≥ 2
    corePSubgroup H p = ⊥ ∧
    (∀ g : X, (∀ n : N, g * n.1 * g⁻¹ * n.1⁻¹ ∈ ΦN) → g ∈ N) ∧
    (IsCyclic N → ¬ p ∣ Nat.card H) ∧
    (∀ P : Sylow p X, ¬ (P : Subgroup X).Normal → p ∣ Nat.card H ∧ 2 ≤ d) ∧
    -- (4) Coprime normal splitting and orbit lower bound p^(d-1) - 1 on V̂ \ {1}
    (∀ K : Subgroup H, K.Normal → K ≠ ⊥ → Nat.Coprime (Nat.card K) p →
      (∀ v : V, (∀ g : X, (QuotientGroup.mk g : H) ∈ K →
          (QuotientGroup.mk g : Xbar) * v.1 * (QuotientGroup.mk g : Xbar)⁻¹ = v.1) → v = 1) →
      (∃ L : Subgroup Xbar, V ⊓ L = ⊥ ∧ V ⊔ L = ⊤) ∧
      (∀ μ : LinearChar V, μ ≠ 1 →
        p ^ (d - 1) - 1 ≤
          Nat.card {μ' : LinearChar V // ∃ g : Xbar,
            (fun v : V => μ (quotConjInCorePImage p g v)) = μ'})) ∧
    -- (5) If p ∣ |H| and p is odd, then F(H) is a noncyclic q-group for a single prime q ≠ p
    (p ∣ Nat.card H → p ≠ 2 →
      ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ IsPGroup q (fittingSubgroup H) ∧ ¬ IsCyclic (fittingSubgroup H)) :=
  Rukolaine.Proofs.lem_3_2_coprime_reduction_proved hSolv hR p hp hdvd

/-- **Proposition 3.3** (Odd `p ≥ 5`: `P` is always normal in `X = G / O_{p'}(G)`). -/
theorem prop_3_3_p_ge_5 (G : Type) [Group G] [Finite G]
    (hSolv : Group.IsSolvable G) (hR : HasPropertyR G)
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hdvd : p ∣ Nat.card G) :
    ∀ P : Sylow p (G ⧸ corePPrimeSubgroup G p),
      (P : Subgroup (G ⧸ corePPrimeSubgroup G p)).Normal :=
  Rukolaine.Proofs.prop_3_3_p_ge_5_proved G hSolv hR p hp hp5 hdvd

/-- **Proposition 3.4** (`p = 3`: unique nonnormal `X = G / O_{3'}(G)` is `AGL_2(3)`, which
satisfies `(R)`). -/
theorem prop_3_4_p_eq_3 (G : Type) [Group G] [Finite G]
    (hSolv : Group.IsSolvable G) (hR : HasPropertyR G)
    (P : Sylow 3 (G ⧸ corePPrimeSubgroup G 3))
    (hnn : ¬ (P : Subgroup (G ⧸ corePPrimeSubgroup G 3)).Normal) :
    Nonempty ((G ⧸ corePPrimeSubgroup G 3) ≃* AGL2_3) ∧ HasPropertyR AGL2_3 :=
  Rukolaine.Proofs.prop_3_4_p_eq_3_proved G hSolv hR P hnn

/-- **Proposition 3.5** (`p = 2`: unique nonnormal `X = G / O_{2'}(G)` are `S_4`, `GL_2(3)`,
and `2^- · S_4`, all three of which satisfy `(R)`). -/
theorem prop_3_5_p_eq_2 (G : Type) [Group G] [Finite G]
    (hSolv : Group.IsSolvable G) (hR : HasPropertyR G)
    (P : Sylow 2 (G ⧸ corePPrimeSubgroup G 2))
    (hnn : ¬ (P : Subgroup (G ⧸ corePPrimeSubgroup G 2)).Normal) :
    (Nonempty ((G ⧸ corePPrimeSubgroup G 2) ≃* Equiv.Perm (Fin 4)) ∨
     Nonempty ((G ⧸ corePPrimeSubgroup G 2) ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) ∨
     Nonempty ((G ⧸ corePPrimeSubgroup G 2) ≃* TwoMinusPGL2 3)) ∧
    HasPropertyR (Equiv.Perm (Fin 4)) ∧
    HasPropertyR (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) ∧
    HasPropertyR (TwoMinusPGL2 3) :=
  Rukolaine.Proofs.prop_3_5_p_eq_2_proved G hSolv hR P hnn

/-- **Theorem 3.6** (Explicit Classification of Faithful Odd Heisenberg Complements, CFSG-free):
for odd prime `p` and solvable `p'`-subgroup `H ≤ GL_2(p)`, `Heis_3(𝔽_p) ⋊ H` satisfies `(R)`
iff `H` belongs to the exact `GL_2(p)`-conjugacy list `IsAllowedHeisComplement p H`. -/
theorem thm_3_6_heisenberg (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)))
    (hSolv : Group.IsSolvable H) (hCop : ¬ p ∣ Nat.card H) :
    HasPropertyR (Heis3 p ⋊[(gl2ActionHeis3 p).comp H.subtype] H) ↔
      IsAllowedHeisComplement p H :=
  Rukolaine.Proofs.thm_3_6_heisenberg_proved p hodd H hSolv hCop

/-! ## Section 4: Simple and Almost-Simple Rukolaine Groups -/

/-- **Lemma 4.1(1)** (Radical-free reduction, given `FeitThompson`): a nontrivial group with
Condition `(F)` and `Sol(G) = 1` is almost simple. -/
theorem lem_4_1_thin_part1 (hFT : FeitThompson)
    (G : Type) [Group G] [Finite G] [Nontrivial G]
    (hF : HasConditionF G) (hRad : solvableRadical G = ⊥) :
    IsAlmostSimple G :=
  Rukolaine.Proofs.lem_4_1_thin_part1_proved hFT G hF hRad

/-- **Lemma 4.1(2)** (Thinness Lemma, CFSG-free): every finite group satisfying Condition `(F)`
is thin. -/
theorem lem_4_1_thin_part2 {G : Type*} [Group G] [Finite G] (hF : HasConditionF G) :
    IsThinGroup G :=
  Rukolaine.Proofs.lem_4_1_thin_part2_proved hF

/-- **Proposition 4.2** (Simple survivors of Condition `(F)`): every nonabelian simple `(F)`-group
lies in Aschbacher's thin list, and among Aschbacher's list the exact `(F)`-survivors are
`InSimpleConditionFList`. -/
theorem prop_4_2_thin_F
    (hAsch : AschbacherThinTheorem) (hATLAS : ATLASThinGroupFacts)
    (S : Type) [Group S] [Finite S] (hSimp : IsSimpleGroup S) (hns : ¬ Group.IsSolvable S) :
    (HasConditionF S → InAschbacherThinList S) ∧
    (InAschbacherThinList S → (HasConditionF S ↔ InSimpleConditionFList S)) :=
  Rukolaine.Proofs.prop_4_2_thin_F_proved hAsch hATLAS S hSimp hns

/-- **Proposition 4.3** (Complete decision for all almost-simple socles outside `PSL_2(q)`). -/
theorem prop_4_3_non_psl2
    (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (S : Subgroup G)
    (hAS : IsAlmostSimpleWithSocle G S)
    (hF : InSimpleConditionFList S)
    (hNotPSL2 : ¬ ∃ (p f : ℕ) (_ : Fact p.Prime), 1 ≤ f ∧ 4 ≤ p ^ f ∧
      Nonempty (S ≃* PSL(2, GaloisField p f))) :
    HasPropertyR G ↔
      Nonempty (G ≃* PSL(3, ZMod 3)) ∨
      Nonempty (G ≃* M11Group) ∨
      Nonempty (G ≃* J1Group) :=
  Rukolaine.Proofs.prop_4_3_non_psl2_proved hATLAS G S hAS hF hNotPSL2

/-- **Proposition 4.4** (Complete decision for `PSL_2(q) ≤ G ≤ PΓL_2(q)`, CFSG-free). -/
theorem prop_4_4_psl2 (p f : ℕ) [Fact p.Prime] [NeZero f] (hq : 4 ≤ p ^ f)
    (G : Subgroup (PGammaL2 p f (NeZero.ne f)))
    (hContainsPSL : ∀ x : PSL(2, GaloisField p f),
      SemidirectProduct.inl (Matrix.ProjectiveSpecialLinearGroup.toPGL x) ∈ G) :
    HasPropertyR G ↔
      ((Nonempty (G ≃* PSL(2, GaloisField p f)) ∧ (p = 2 ∨ (p ≠ 2 ∧ f ≤ 2))) ∨
       (p ≠ 2 ∧ Nonempty (G ≃* PGL(2, GaloisField p f))) ∨
       (p = 2 ∧ f = 2 ∧ Nonempty (G ≃* Equiv.Perm (Fin 5))) ∨
       (p = 2 ∧ f.Prime ∧ 5 ≤ f ∧
         ∃ _ : Fact f.Prime, Nonempty (G ≃* PSL2FieldExt f)) ∨
       (p = 3 ∧ f = 2 ∧ Nonempty (G ≃* M10Group))) :=
  Rukolaine.Proofs.prop_4_4_psl2_proved p f hq G hContainsPSL

/-! ## Section 5: Nontrivial Solvable Radical -/

/-- **Lemma 5.1(1)–(2)** (Radical basics, given `FeitThompson`): a nonsolvable Rukolaine group
has no normal subgroup of odd prime order, and `F(G) = O_r(G)` for a single prime `r`. -/
theorem lem_5_1_rad_basics_12 (hFT : FeitThompson)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) (hR : HasPropertyR G) :
    (∀ N : Subgroup G, N.Normal → ∀ r : ℕ, r.Prime → r ≠ 2 → Nat.card N ≠ r) ∧
    (solvableRadical G ≠ ⊥ → ∃ r : ℕ, r.Prime ∧ fittingSubgroup G = corePSubgroup G r) :=
  Rukolaine.Proofs.lem_5_1_rad_basics_12_proved hFT G hns hR

/-- **Lemma 5.1(3)** (Centralizer of noncyclic minimal normal elementary abelian `r`-subgroup,
CFSG-free): `C_G(V)` is an `r`-group. -/
theorem lem_5_1_rad_basics_3 {G : Type*} [Group G] [Finite G] (hF : HasConditionF G)
    (r : ℕ) (hr : r.Prime) (V : Subgroup G)
    (hV : IsMinimalNormal V) (hVp : IsPGroup r V) (hVab : IsMulCommutative V)
    (hVnc : ¬ IsCyclic V) :
    IsPGroup r (Subgroup.centralizer (V : Set G)) :=
  Rukolaine.Proofs.lem_5_1_rad_basics_3_proved hF r hr V hV hVp hVab hVnc

/-- **Proposition 5.2** (Central Radical Theorem): if `1 ≠ Sol(G) ≤ Z(G)` in a nonsolvable
group `G`, then `G` has property `(R)` iff `G ≅ SL_2(p)` or `G ≅ 2^- · PGL_2(p)` for a prime
`p ≥ 5`. -/
theorem prop_5_2_central_radical
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem) (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) :
    (HasPropertyR G → solvableRadical G ≠ ⊥ → solvableRadical G ≤ Subgroup.center G →
      ∃ (p : ℕ) (_ : Fact p.Prime), 5 ≤ p ∧
        (Nonempty (G ≃* SL(2, ZMod p)) ∨ Nonempty (G ≃* TwoMinusPGL2 p))) ∧
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      HasPropertyR (SL(2, ZMod p)) ∧ HasPropertyR (TwoMinusPGL2 p)) :=
  Rukolaine.Proofs.prop_5_2_central_radical_proved hFT hAsch hATLAS G hns

/-- **Corollary 5.3** (Cyclic Fitting subgroup): if `G` is a nonsolvable Rukolaine group with
cyclic `F(G) ≠ 1`, then `Sol(G) = F(G) ≅ C_2 ≤ Z(G)`. -/
theorem cor_5_3_cyclic_fitting
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem) (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) (hR : HasPropertyR G)
    (hFne : fittingSubgroup G ≠ ⊥) (hFcyc : IsCyclic (fittingSubgroup G)) :
    solvableRadical G = fittingSubgroup G ∧
    Nat.card (solvableRadical G) = 2 ∧
    solvableRadical G ≤ Subgroup.center G :=
  Rukolaine.Proofs.cor_5_3_cyclic_fitting_proved hFT hAsch hATLAS G hns hR hFne hFcyc

/-- **Proposition 5.4** (Unique Normal-Sylow Nonsolvable Group): a nonsolvable Rukolaine group
has a nontrivial normal Sylow `r`-subgroup iff `G ≅ 𝔽_{11}^2 ⋊ SL_2(5)`. -/
theorem prop_5_4_normal_sylow_nonsolv
    (hFT : FeitThompson) (hHer : HeringTransitiveTheorem) (hDick : DicksonPSL2Subgroups)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) :
    ((HasPropertyR G ∧ ∃ (r : ℕ) (_ : r.Prime) (P : Sylow r G),
        (P : Subgroup G).Normal ∧ (P : Subgroup G) ≠ ⊥) ↔
      Nonempty (G ≃* F11SqSL2_5)) ∧
    HasPropertyR F11SqSL2_5 :=
  Rukolaine.Proofs.prop_5_4_normal_sylow_nonsolv_proved hFT hHer hDick G hns

/-- **Lemma 5.5** (Standalone odd-characteristic almost-simple faithful module obstruction):
no Rukolaine group has a minimal normal elementary abelian `r`-subgroup `V` (`r` odd,
`dim V ≥ 2`) with `H = G / V` almost simple, `r ∣ |H|`, acting faithfully and irreducibly on `V`. -/
theorem lem_5_5_odd_as_module
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem)
    (hBloom : BloomPSL3Maximal) (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hR : HasPropertyR G)
    (r : ℕ) (hr : r.Prime) (hodd : r ≠ 2)
    (V : Subgroup G) [V.Normal]
    (hVmin : IsMinimalNormal V) (hVp : IsPGroup r V) (hVab : IsMulCommutative V)
    (hVexp : ∀ v : V, v ^ r = 1) (hVnc : ¬ IsCyclic V)
    (hAS : IsAlmostSimple (G ⧸ V)) (hrH : r ∣ Nat.card (G ⧸ V))
    (hFaith : Subgroup.centralizer (V : Set G) = V) :
    False :=
  Rukolaine.Proofs.lem_5_5_odd_as_module_proved hFT hAsch hBloom hATLAS G hR r hr hodd V
    hVmin hVp hVab hVexp hVnc hAS hrH hFaith

/-- **Proposition 5.6** (Exclusion of all other split minimal normal subgroups — Frattini
reduction). -/
theorem prop_5_6_split_exclusion
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem)
    (hHer : HeringTransitiveTheorem) (hDick : DicksonPSL2Subgroups)
    (hBloom : BloomPSL3Maximal) (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) (hR : HasPropertyR G) :
    -- (a) Complemented minimal normal elementary abelian r-subgroup forces 𝔽_{11}^2 ⋊ SL_2(5)
    ((∃ (r : ℕ) (_ : r.Prime) (V K : Subgroup G),
        IsMinimalNormal V ∧ IsPGroup r V ∧ IsMulCommutative V ∧
        (∀ v : V, v ^ r = 1) ∧ V ⊓ K = ⊥ ∧ V ⊔ K = ⊤) →
      Nonempty (G ≃* F11SqSL2_5)) ∧
    -- (b) Frattini reduction consequence
    (Nonempty (G ≃* F11SqSL2_5) ∨
      (solvableRadical G = frattini G ∧
        (solvableRadical G = ⊥ ∨ ∃ r : ℕ, r.Prime ∧ IsPGroup r (solvableRadical G)) ∧
        IsAlmostSimple (G ⧸ frattini G))) :=
  Rukolaine.Proofs.prop_5_6_split_exclusion_proved hFT hAsch hHer hDick hBloom hATLAS G hns hR

/-- **Proposition 5.7** (Noncentral minimal normal elementary radical over almost-simple `H`). -/
theorem prop_5_7_noncentral_elem
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem)
    (hHer : HeringTransitiveTheorem) (hDick : DicksonPSL2Subgroups)
    (hBloom : BloomPSL3Maximal) (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) (hR : HasPropertyR G)
    (r : ℕ) (hr : r.Prime) (V : Subgroup G) [V.Normal]
    (hVmin : IsMinimalNormal V) (hVncent : ¬ V ≤ Subgroup.center G)
    (hVp : IsPGroup r V) (hVab : IsMulCommutative V) (hVexp : ∀ v : V, v ^ r = 1)
    (hAS : IsAlmostSimple (G ⧸ V)) :
    False :=
  Rukolaine.Proofs.prop_5_7_noncentral_elem_proved hFT hAsch hHer hDick hBloom hATLAS G hns hR
    r hr V hVmin hVncent hVp hVab hVexp hAS

/-- **Theorem 5.8** (Closing the Final Frattini Layer — Completion of Theorem 1.3(3)):
every nonsolvable Rukolaine group with `Sol(G) ≠ 1` is isomorphic to `SL_2(p)` (`p ≥ 5` prime),
`2^- · PGL_2(p)` (`p ≥ 5` prime), or `𝔽_{11}^2 ⋊ SL_2(5)`. -/
theorem thm_5_8_frattini_layer
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem)
    (hHer : HeringTransitiveTheorem) (hDick : DicksonPSL2Subgroups)
    (hBloom : BloomPSL3Maximal) (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) (hR : HasPropertyR G)
    (hRad : solvableRadical G ≠ ⊥) :
    (∃ (p : ℕ) (_ : Fact p.Prime), 5 ≤ p ∧
      (Nonempty (G ≃* SL(2, ZMod p)) ∨ Nonempty (G ≃* TwoMinusPGL2 p))) ∨
    Nonempty (G ≃* F11SqSL2_5) :=
  Rukolaine.Proofs.thm_5_8_frattini_layer_proved hFT hAsch hHer hDick hBloom hATLAS G hns hR hRad

end Rukolaine.Paper
