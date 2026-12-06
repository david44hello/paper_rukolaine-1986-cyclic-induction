/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Defs.SolvableDefs
public import Rukolaine.Defs.NonsolvableDefs

/-!
# Explicit Named External Published Hypotheses (Sections 4–5 only)

The CFSG-free half of the paper (Theorems 1.1, 1.2, 3.6, and all of Sections 2–3) uses NONE
of the hypotheses in this file.

For the nonsolvable classification (Theorem 1.3 and Sections 4–5), each external published
classification theorem or published table entry enters as an explicit named `Prop` hypothesis
here, never as an unchecked postulate, so every dependent theorem's exact bibliographic
dependencies are machine-audited in its type signature.
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical

namespace Rukolaine

/-- **Feit–Thompson Odd Order Theorem** (W. Feit and J. G. Thompson, *Solvability of groups
of odd order*, Pacific J. Math. 13 (1963), 775–1029; refereed): every finite group of odd
order is solvable. -/
def FeitThompson : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G

/-- **Aschbacher's Thin Finite Simple Group Theorem** (M. Aschbacher, *Thin finite simple
groups*, J. Algebra 54 (1978), no. 1, 50–152; summarized in Z. Janko, *Sém. Bourbaki*
Exp. 502 (1978), p. 183; refereed): every nonabelian finite simple group whose `2`-local
subgroups have cyclic odd Sylow subgroups belongs to Aschbacher's ten-family list. -/
def AschbacherThinTheorem : Prop :=
  ∀ (S : Type) [Group S] [Finite S],
    IsSimpleGroup S → ¬ Group.IsSolvable S → IsThinGroup S → InAschbacherThinList S

/-- **Hering's Classification of Transitive Finite Linear Groups** (C. Hering, *Geom. Dedicata*
2 (1974), 425–460; *J. Algebra* 93 (1985), 151–164; G. P. Nagy, *Des. Codes Cryptogr.* 72
(2014), §5 & Table 1; refereed): every finite nonsolvable subgroup `H ≤ GL_d(𝔽_r)` (`r` prime,
`d ≥ 3`) acting transitively on `𝔽_r^d \ {0}` has order divisible by `r`. -/
def HeringTransitiveTheorem : Prop :=
  ∀ (r d : ℕ) [Fact r.Prime], 3 ≤ d →
    ∀ (H : Subgroup (Matrix.GeneralLinearGroup (Fin d) (ZMod r))),
      ¬ Group.IsSolvable H →
      (∀ v w : Fin d → ZMod r, v ≠ 0 → w ≠ 0 → ∃ h ∈ H, h.1.mulVec v = w) →
      r ∣ Nat.card H

/-- **Dickson's Classification of Subgroups of `PSL_2(r)`** (L. E. Dickson, *Linear Groups*,
1901; B. Huppert, *Endliche Gruppen I*, 1967, Hauptsatz II.8.27; refereed): every finite
nonsolvable subgroup `H ≤ GL_2(𝔽_r)` (`r` odd prime) of `r'`-order has `H' ≅ SL_2(5)`
(and projective image `A_5`), and at `r = 11` every subgroup of `SL_2(11)` isomorphic to
`SL_2(5)` is conjugate in `GL_2(11)` to `SL2_5_in_SL2_11`. -/
def DicksonPSL2Subgroups : Prop :=
  (∀ (r : ℕ) [Fact r.Prime], r ≠ 2 →
    ∀ (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod r))),
      ¬ Group.IsSolvable H → ¬ r ∣ Nat.card H →
      Nonempty (commutator H ≃* SL(2, ZMod 5)) ∧
      ∀ g ∈ H, ∃ d ∈ commutator H, ∃ c : (ZMod r)ˣ, g = d.1 * Units.map (Matrix.scalar (Fin 2)).toMonoidHom c) ∧
  (∀ (H : Subgroup (SL(2, ZMod 11))),
    Nonempty (H ≃* SL(2, ZMod 5)) →
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 11),
      (H.map (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod 11))).map
        (MulAut.conj g).toMonoidHom =
      SL2_5_in_SL2_11.map (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod 11)))

/-- **Bloom's Maximal Subgroup Classification of `PSL_3(r)`** (D. M. Bloom, *Trans. AMS* 127
(1967), 150–178; N. Gill, *Beitr. Algebra Geom.* 48 (2007), Theorem 19; refereed):
for prime `r ≥ 5`, every irreducible almost-simple subgroup `H ≤ GL_3(𝔽_r)` with `r ∣ |H|`
either contains `SL_3(r)` or is conjugate to a subgroup of `{±1} · Ad(GL_2(𝔽_r))` acting on
the trace-zero `3`-dimensional adjoint module `sl_2(𝔽_r)` by signed matrix conjugation. -/
def BloomPSL3Maximal : Prop :=
  ∀ (r : ℕ) [Fact r.Prime], 5 ≤ r →
    ∀ (H : Subgroup (Matrix.GeneralLinearGroup (Fin 3) (ZMod r))),
      IsAlmostSimple H → r ∣ Nat.card H →
      (∀ W : Submodule (ZMod r) (Fin 3 → ZMod r),
        (∀ h ∈ H, ∀ w ∈ W, h.1.mulVec w ∈ W) → W = ⊥ ∨ W = ⊤) →
      (∀ A : SL(3, ZMod r), Matrix.SpecialLinearGroup.toGL A ∈ H) ∨
      (∃ e : (Fin 3 → ZMod r) ≃ₗ[ZMod r]
          LinearMap.ker (Matrix.traceLinearMap (Fin 2) (ZMod r) (ZMod r)),
        ∀ h ∈ H, ∃ (ε : ZMod r) (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod r)),
          ε ^ 2 = 1 ∧ ∀ v : Fin 3 → ZMod r,
            (e (h.1.mulVec v)).1 = ε • (A.1 * (e v).1 * (A⁻¹).1))

/-- **Published ATLAS, Cohomology, and Character Table Facts** for the sporadic/exceptional
groups on Aschbacher's list and `2^3 · GL_3(2)` (Conway–Curtis–Norton–Parker–Wilson, *ATLAS
of Finite Groups*, 1985; U. Dempwolff, *J. Austral. Math. Soc.* 16 (1973), 207–209;
G. W. Bell, *J. Algebra* 54 (1978), 216–238; M. Koca–R. Koç–N. Ö. Koca, *Sultan Qaboos Univ.
J. Sci.* 24 (2019), Table IV; all refereed):
1. `³D_4(2)` fails Condition `(F)` (contains `C_3 × C_2^2`).
2. `²F_4(2)'` satisfies Condition `(F)` (*ATLAS*, p. 74), and `²F_4(2)'` and every almost-simple
   group with socle `²F_4(2)'` have Sylow `2`-subgroup of exponent `≤ 16` and at least three
   `G`-conjugacy classes of `2`-elements with `|C_G(x)|_2 > 256`.
3. `M_{11}` and `J_1` are simple with trivial outer automorphism group, satisfy Condition `(F)`,
   and have the exact ATLAS Sylow/normalizer structure (`M_{11}`: `P_2 ≅ SD_{16}`, `P_3 ≅ C_3^2`
   with transitive `W_3`, cyclic `P_5, P_{11}`; `J_1`: `P_2 ≅ C_2^3` with transitive `W_2`,
   all odd Sylows cyclic, trivial Schur multiplier `M(J_1) = 1`, and an element of order `19`).
4. `PSL_2(2^f)` (`f ≥ 3`) has trivial Schur multiplier (no nonsplit perfect central cover).
5. Any nonsplit extension `G` of `PSL_2(7)` or `PGL_2(7)` by a noncentral minimal normal
   elementary abelian `2`-subgroup `V` satisfying Condition `(F)` has `|V| = 8` (the unique
   nonsplit `2^3 · GL_3(2)` of order `1,344`, by the `𝔽_2`-module classification of
   `GL_3(2)`/`PGL_2(7)` and Dempwolff 1973 / Bell 1978), and possesses an irreducible complex
   character `χ` of degree `7` taking value `-1` on all `7` nonidentity elements of `V`
   (Koca–Koç–Koca 2019, Table IV, row `7_1`).
6. Simplicity and nonsolvability of `PSL_2(p^f)` for every prime power `p^f ≥ 4`. -/
def ATLASThinGroupFacts : Prop :=
  -- (1) ³D_4(2) fails Condition (F)
  (∀ (S : Type) [Group S] [Finite S], IsTrialityD4_2 S → ¬ HasConditionF S) ∧
  -- (2) ²F_4(2)' satisfies Condition (F), and its almost-simple overgroups have ≥ 3 2-classes with |C_G(x)|_2 > exp(P_2)^2
  ((∀ (S : Type) [Group S] [Finite S], IsTitsGroup S → HasConditionF S) ∧
   (∀ (G : Type) [Group G] [Finite G] (S : Subgroup G),
     IsAlmostSimpleWithSocle G S → IsTitsGroup S →
     ∃ (P : Sylow 2 G) (x₁ x₂ x₃ : G),
       IsPElement 2 x₁ ∧ IsPElement 2 x₂ ∧ IsPElement 2 x₃ ∧
       (∀ g : G, g * x₁ * g⁻¹ ≠ x₂) ∧ (∀ g : G, g * x₁ * g⁻¹ ≠ x₃) ∧ (∀ g : G, g * x₂ * g⁻¹ ≠ x₃) ∧
       (Monoid.exponent P) ^ 2 < pPart 2 (Nat.card (Subgroup.centralizer ({x₁} : Set G))) ∧
       (Monoid.exponent P) ^ 2 < pPart 2 (Nat.card (Subgroup.centralizer ({x₂} : Set G))) ∧
       (Monoid.exponent P) ^ 2 < pPart 2 (Nat.card (Subgroup.centralizer ({x₃} : Set G))))) ∧
  -- (3) M_11 and J_1 ATLAS structure
  (IsSimpleGroup M11Group ∧ ¬ Group.IsSolvable M11Group ∧ Nat.card M11Group = 7920 ∧
    HasConditionF M11Group ∧
    (∀ (G : Type) [Group G] [Finite G] (S : Subgroup G),
      IsAlmostSimpleWithSocle G S → Nonempty (S ≃* M11Group) → S = ⊤) ∧
    (∀ P : Sylow 2 M11Group, Nonempty (P ≃* SemidihedralGroup 4 (by decide))) ∧
    (∀ P : Sylow 3 M11Group, Nonempty (P ≃* Multiplicative (Fin 2 → ZMod 3)) ∧
      ActionTransitiveOnPuncturedDual (normalizerConjAction (P : Subgroup M11Group))) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ∀ P : Sylow p M11Group, IsCyclic P)) ∧
  (IsSimpleGroup J1Group ∧ ¬ Group.IsSolvable J1Group ∧ Nat.card J1Group = 175560 ∧
    HasConditionF J1Group ∧
    (∀ (G : Type) [Group G] [Finite G] (S : Subgroup G),
      IsAlmostSimpleWithSocle G S → Nonempty (S ≃* J1Group) → S = ⊤) ∧
    (∀ P : Sylow 2 J1Group, Nonempty (P ≃* Multiplicative (Fin 3 → ZMod 2)) ∧
      ActionTransitiveOnPuncturedDual (normalizerConjAction (P : Subgroup J1Group))) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ P : Sylow p J1Group, IsCyclic P) ∧
    (∃ g : J1Group, orderOf g = 19) ∧
    (∀ (D : Type) [Group D] [Finite D] (Z : Subgroup D) [Z.Normal],
      Z ≤ Subgroup.center D → commutator D = ⊤ →
      Nonempty ((D ⧸ Z) ≃* J1Group) → Z = ⊥)) ∧
  -- (4) Trivial Schur multiplier of PSL_2(2^f) for f ≥ 3
  (∀ (f : ℕ), 3 ≤ f →
    ∀ (D : Type) [Group D] [Finite D] (Z : Subgroup D) [Z.Normal],
      Z ≤ Subgroup.center D → commutator D = ⊤ →
      Nonempty ((D ⧸ Z) ≃* PSL(2, GaloisField 2 f)) → Z = ⊥) ∧
  -- (5) Nonsplit noncentral extension 2^3 · GL_3(2): Dempwolff/Bell + KKK19 Table IV character 7_1
  (∀ (G : Type) [Group G] [Finite G] (V : Subgroup G) [V.Normal],
    IsMinimalNormal V → ¬ V ≤ Subgroup.center G →
    IsPGroup 2 V → IsMulCommutative V → (∀ v : V, v ^ 2 = 1) →
    (∀ K : Subgroup G, ¬ (V ⊓ K = ⊥ ∧ V ⊔ K = ⊤)) →
    HasConditionF G →
    (Nonempty ((G ⧸ V) ≃* PSL(2, ZMod 7)) ∨ Nonempty ((G ⧸ V) ≃* PGL(2, ZMod 7))) →
    Nat.card V = 8 ∧
    (∃ χ : G → ℂ, IsIrredChar G χ ∧ χ 1 = 7 ∧ ∀ v ∈ V, v ≠ 1 → χ v = -1)) ∧
  -- (6) Simplicity, order, and outer-automorphism bounds for classical thin socles
  (∀ (p f : ℕ) [Fact p.Prime], 1 ≤ f → 4 ≤ p ^ f →
    IsSimpleGroup (PSL(2, GaloisField p f)) ∧ ¬ Group.IsSolvable (PSL(2, GaloisField p f)))

end Rukolaine
