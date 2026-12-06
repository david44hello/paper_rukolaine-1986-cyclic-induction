/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Transfer
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Defs.ExternalHypotheses
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.TausskyTheorem
public import Rukolaine.Proofs.ThinAndRadicalBasics
public import Rukolaine.Proofs.PSL2SylowAndH1
public import Rukolaine.Proofs.PSL2Analysis
public import Rukolaine.Proofs.PSL2AutBridge
public import Rukolaine.Proofs.Prop42And43Main
public import Rukolaine.Proofs.SL2Sufficiency

/-!
# Section 5.1: Central Solvable Radical (Proposition 5.2 and Corollary 5.3)

This module proves:
- `central_pgroup_le_sylow_commutator`: elementary transfer lemma showing that any central
  `p`-subgroup of a finite perfect group lies in `P'` for `P ∈ Syl_p(D)`.
- `perfect_central_cover_PSL2_prime`: any finite perfect `(F)`-group `D` with nontrivial cyclic
  central `2`-subgroup `Z` and `D ⧸ Z ≃* PSL(2, ZMod p)` (`p ≥ 5` prime) satisfies `|Z| = 2`
  and `D ≃* SL(2, ZMod p)`.
- `prop_5_2_central_radical_proved` (Proposition 5.2): if `1 ≠ Sol(G) ≤ Z(G)` in a nonsolvable
  Rukolaine group `G`, then `G ≃* SL(2, ZMod p)` or `G ≃* TwoMinusPGL2 p` for a prime `p ≥ 5`
  (with sufficiency already proved in `SL2Sufficiency`).
- `cor_5_3_cyclic_fitting_proved` (Corollary 5.3): if `G` is a nonsolvable Rukolaine group with
  cyclic `F(G) ≠ ⊥`, then `Sol(G) = F(G)`, `|Sol(G)| = 2`, and `Sol(G) ≤ Z(G)`.
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical commutatorElement

namespace Rukolaine.Proofs

section Section5CentralHelpers

private lemma isSolvable_of_comm {G : Type*} [Group G] [IsMulCommutative G] : Group.IsSolvable G := by
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  exact inferInstance

private lemma map_commutator_le_c {A B : Type*} [Group A] [Group B] (f : A →* B) (H₁ H₂ : Subgroup A) :
    (⁅H₁, H₂⁆).map f ≤ ⁅H₁.map f, H₂.map f⁆ :=
  Subgroup.map_le_iff_le_comap.mpr (Subgroup.commutator_le.mpr fun a ha b hb => by
    rw [Subgroup.mem_comap, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    exact Subgroup.commutator_mem_commutator ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)

private lemma fin2_cases_c (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma sl2_val_mul_c {K : Type*} [CommRing K] (A B : SL(2, K)) : (A * B).1 = A.1 * B.1 := rfl

private lemma exists_prime_orderOf_dvd_natCard {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (hdvd : p ∣ Nat.card G) : ∃ x : G, orderOf x = p := by
  let _ : Fintype G := Fintype.ofFinite G
  exact exists_prime_orderOf_dvd_card p (by rwa [← Nat.card_eq_fintype_card])

private lemma isCyclic_of_injective_hom_c {G1 G2 : Type*} [Group G1] [Group G2]
    (hG2 : IsCyclic G2) (f : G1 →* G2) (hf : Function.Injective f) : IsCyclic G1 := by
  haveI : IsCyclic G2 := hG2
  haveI : IsCyclic f.range := inferInstance
  let e : G1 ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf (congr_arg (Subtype.val : f.range → G2) h), f.rangeRestrict_surjective⟩
  exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective

/-- Elementary transfer lemma: if `D` is a finite perfect group (`commutator D = ⊤`), `Z ≤ Z(D)`
is a `p`-subgroup, and `P ∈ Syl_p(D)`, then `Z ≤ P` and every `z ∈ Z` lies in `commutator P`. -/
private lemma central_pgroup_le_sylow_commutator {D : Type*} [Group D] [Finite D]
    {p : ℕ} [Fact p.Prime] (hPerf : commutator D = ⊤)
    (Z : Subgroup D) (hZ_cent : Z ≤ Subgroup.center D) (hZ_p : IsPGroup p Z)
    (P : Sylow p D) :
    ∀ z : D, (hz : z ∈ Z) → ∃ hP : z ∈ (P : Subgroup D), (⟨z, hP⟩ : P) ∈ commutator P := by
  have hZ_le_P : Z ≤ (P : Subgroup D) := by
    obtain ⟨Q, hQ⟩ := hZ_p.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq D Q P
    intro z hz
    have hzq : z ∈ (Q : Subgroup D) := hQ hz
    have hconj : g * z * g⁻¹ = z := by
      rw [Subgroup.mem_center_iff.mp (hZ_cent hz) g]; group
    rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    change g⁻¹ * z * g ∈ (Q : Subgroup D)
    have hconj' : g⁻¹ * z * g = z := by rw [Subgroup.mem_center_iff.mp (hZ_cent hz) g⁻¹]; group
    rwa [hconj']
  -- Build the transfer homomorphism V : D →* P ⧸ commutator P using left coset representatives!
  letI : Fintype (D ⧸ (P : Subgroup D)) := Fintype.ofFinite _
  let rep : D ⧸ (P : Subgroup D) → D := fun q => (QuotientGroup.mk_surjective q).choose
  have hrep : ∀ q, QuotientGroup.mk (rep q) = q := fun q => (QuotientGroup.mk_surjective q).choose_spec
  have hex_p : ∀ (g : D) (q : D ⧸ (P : Subgroup D)),
      ∃ x : P, g * rep q = rep (g • q) * x.1 := fun g q => by
    have hmk : (QuotientGroup.mk (rep (g • q)) : D ⧸ (P : Subgroup D)) = QuotientGroup.mk (g * rep q) := by
      rw [hrep (g • q)]
      change g • q = g • (QuotientGroup.mk (rep q) : D ⧸ (P : Subgroup D))
      rw [hrep q]
    have hmem : (rep (g • q))⁻¹ * (g * rep q) ∈ (P : Subgroup D) := QuotientGroup.eq.mp hmk
    exact ⟨⟨(rep (g • q))⁻¹ * (g * rep q), hmem⟩, by group⟩
  let pf : D → D ⧸ (P : Subgroup D) → P := fun g q => (hex_p g q).choose
  have hpf : ∀ g q, g * rep q = rep (g • q) * (pf g q).1 := fun g q => (hex_p g q).choose_spec
  letI : CommGroup (P ⧸ commutator P) :=
    { (inferInstance : Group (P ⧸ commutator P)) with
      mul_comm := fun a b => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have hcomm : ⁅y⁻¹, x⁻¹⁆ ∈ commutator P :=
          Subgroup.commutator_mem_commutator (Subgroup.mem_top y⁻¹) (Subgroup.mem_top x⁻¹)
        have heq : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by rw [commutatorElement_def]; group
        rwa [heq] }
  let V : D →* (P ⧸ commutator P) :=
    { toFun := fun g => ∏ q : D ⧸ (P : Subgroup D), QuotientGroup.mk (pf g q)
      map_one' := by
        refine Finset.prod_eq_one fun q _ => ?_
        have h1 : pf 1 q = 1 := Subtype.ext (mul_left_cancel (a := rep q) (by
          have := hpf 1 q; rw [one_mul, one_smul] at this; exact this.symm.trans (mul_one _).symm))
        rw [h1, QuotientGroup.mk_one]
      map_mul' := fun g₁ g₂ => by
        have hcoc : ∀ q, pf (g₁ * g₂) q = pf g₁ (g₂ • q) * pf g₂ q := fun q => Subtype.ext (by
          apply mul_left_cancel (a := rep ((g₁ * g₂) • q))
          calc rep ((g₁ * g₂) • q) * (pf (g₁ * g₂) q).1 = (g₁ * g₂) * rep q := (hpf (g₁ * g₂) q).symm
            _ = g₁ * (g₂ * rep q) := by group
            _ = g₁ * (rep (g₂ • q) * (pf g₂ q).1) := by rw [hpf g₂ q]
            _ = (g₁ * rep (g₂ • q)) * (pf g₂ q).1 := by group
            _ = (rep (g₁ • (g₂ • q)) * (pf g₁ (g₂ • q)).1) * (pf g₂ q).1 := by rw [hpf g₁ (g₂ • q)]
            _ = rep ((g₁ * g₂) • q) * ((pf g₁ (g₂ • q)).1 * (pf g₂ q).1) := by rw [mul_smul]; group)
        simp_rw [hcoc, QuotientGroup.mk_mul, Finset.prod_mul_distrib]
        congr 1
        let e : D ⧸ (P : Subgroup D) ≃ D ⧸ (P : Subgroup D) := MulAction.toPerm g₂
        exact Fintype.prod_equiv e _ _ (fun _ => rfl) }
  -- Since D is perfect and codomain is abelian, V is trivial!
  have hV_triv : ∀ g : D, V g = 1 := fun g => by
    have hg : g ∈ commutator D := hPerf.symm ▸ Subgroup.mem_top g
    have hle : commutator D ≤ V.ker := Subgroup.commutator_le.mpr fun a _ b _ => by
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
        mul_comm (V a) (V b)]; group
    exact hle hg
  -- Evaluate V on z ∈ Z: since z ∈ Z(D) and z ∈ P, pf z q = ⟨z, _⟩ for all q!
  intro z hz
  have hzP : z ∈ (P : Subgroup D) := hZ_le_P hz
  refine ⟨hzP, ?_⟩
  have hpf_z : ∀ q : D ⧸ (P : Subgroup D), pf z q = ⟨z, hzP⟩ := fun q => Subtype.ext (by
    have hzq : z • q = q := by
      rw [← hrep q]; change QuotientGroup.mk (z * rep q) = QuotientGroup.mk (rep q)
      rw [QuotientGroup.eq]
      have hcz : rep q * z = z * rep q := Subgroup.mem_center_iff.mp (hZ_cent hz) (rep q)
      have : (z * rep q)⁻¹ * rep q = z⁻¹ := by rw [← hcz]; group
      rw [this]; exact (P : Subgroup D).inv_mem hzP
    have h1 := hpf z q
    have hcz : rep q * z = z * rep q := Subgroup.mem_center_iff.mp (hZ_cent hz) (rep q)
    rw [hzq, ← hcz] at h1
    exact (mul_left_cancel h1).symm)
  have hVz : (QuotientGroup.mk (⟨z, hzP⟩ : P) : P ⧸ commutator P) ^ (Nat.card (D ⧸ (P : Subgroup D))) = 1 := by
    have h1 := hV_triv z
    change ∏ q : D ⧸ (P : Subgroup D), QuotientGroup.mk (pf z q) = 1 at h1
    simp_rw [hpf_z] at h1
    rwa [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  obtain ⟨k, hk⟩ := hZ_p ⟨z, hz⟩
  have hz_pk : (QuotientGroup.mk (⟨z, hzP⟩ : P) : P ⧸ commutator P) ^ (p ^ k) = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    have : (⟨z, hzP⟩ : P) ^ (p ^ k) = 1 := Subtype.ext (by
      have := congr_arg Subtype.val hk; simpa using this)
    rw [this]; exact (commutator P).one_mem
  have hcop : Nat.Coprime (Nat.card (D ⧸ (P : Subgroup D))) (p ^ k) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
    exact P.not_dvd_index
  have hord1 : orderOf (QuotientGroup.mk (⟨z, hzP⟩ : P) : P ⧸ commutator P) = 1 :=
    Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hVz) (orderOf_dvd_of_pow_eq_one hz_pk))
  exact (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp hord1)

/-- Elementary fact: for any odd prime `p`, every `g ∈ ZMod p` is a sum of two squares `a^2 + b^2 = g`. -/
private lemma zmod_exists_sum_two_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (g : ZMod p) :
    ∃ a b : ZMod p, a ^ 2 + b ^ 2 = g := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  let T : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p => g - y ^ 2)
  have hS_card : (p + 1) / 2 ≤ S.card := by
    -- Fiber of `x ↦ x^2` over any `z ∈ S` has size ≤ 2, so `p ≤ 2 * S.card`!
    have hsum : ∑ z ∈ S, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = z)).card = p := by
      rw [← Finset.card_biUnion]
      · have heq : S.biUnion (fun z => Finset.univ.filter (fun x : ZMod p => x ^ 2 = z)) = Finset.univ := by
          ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨x ^ 2, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, rfl⟩
        rw [heq, Finset.card_univ, ZMod.card]
      · intro z₁ _ z₂ _ hne; exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
          rw [Finset.mem_filter] at hx1 hx2; exact hne (hx1.2.symm.trans hx2.2)
    have hle2 : ∀ z ∈ S, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = z)).card ≤ 2 := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
      have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = a ^ 2) ⊆ {a, -a} := by
        intro x hx; rw [Finset.mem_filter] at hx
        have hfac : (x - a) * (x + a) = 0 := by linear_combination hx.2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hle : p ≤ S.card * 2 := by
      calc p = ∑ z ∈ S, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = z)).card := hsum.symm
        _ ≤ ∑ _z ∈ S, 2 := Finset.sum_le_sum hle2
        _ = S.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    omega
  have hT_card : T.card = S.card := by
    have hTeq : T = S.image (fun z => g - z) := by
      ext z; simp only [T, S, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨y ^ 2, ⟨y, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, rfl⟩
    rw [hTeq, Finset.card_image_of_injective _ (fun x y h => by linear_combination -h)]
  have hinter : (S ∩ T).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint S T := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hu : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hdisj
    have hle : (S ∪ T).card ≤ p := by
      have := Finset.card_le_univ (S ∪ T); rwa [ZMod.card] at this
    have hp_odd : p % 2 = 1 := by
      have := hp_prime.odd_of_ne_two hp2; rwa [Nat.odd_iff] at this
    omega
  rcases hinter with ⟨z, hz⟩
  rw [Finset.mem_inter] at hz
  rcases Finset.mem_image.mp hz.1 with ⟨a, _, ha⟩
  rcases Finset.mem_image.mp hz.2 with ⟨b, _, hb⟩
  exact ⟨a, b, by linear_combination ha - hb⟩

/-- Every involution in `PSL(2, ZMod p)` (`p` odd prime) is conjugate in `PSL(2, ZMod p)` to
`W = [[0, 1], [-1, 0]] mod ±I`. -/
private lemma psl2_involution_conj_W (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (x : PSL(2, ZMod p)) (hx2 : x ^ 2 = 1) (hx1 : x ≠ 1) :
    ∃ g : PSL(2, ZMod p),
      g * (QuotientGroup.mk (⟨Matrix.of ![![0, 1], ![-1, 0]], by rw [Matrix.det_fin_two]; simp⟩ : SL(2, ZMod p)) : PSL(2, ZMod p)) * g⁻¹ = x := by
  have hp_prime : p.Prime := Fact.out
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  let W : SL(2, ZMod p) := ⟨Matrix.of ![![0, 1], ![-1, 0]], by rw [Matrix.det_fin_two]; simp⟩
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
  -- Since (mk A)^2 = 1 and mk A ≠ 1, A^2 ∈ Z(SL_2) = {±I}, and A^2 ≠ I (else A = ±I ⇒ mk A = 1)!
  have hA2_cent : A ^ 2 ∈ Subgroup.center (SL(2, ZMod p)) := (QuotientGroup.eq_one_iff _).mp (by rwa [QuotientGroup.mk_pow])
  have hZ_pm : ∀ M ∈ Subgroup.center (SL(2, ZMod p)), M = 1 ∨ M = -1 := fun M hM => by
    have hcomm := Subgroup.mem_center_iff.mp hM
    let E01 : SL(2, ZMod p) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
    let E10 : SL(2, ZMod p) := ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; simp⟩
    have h1 : E01.1 * M.1 = M.1 * E01.1 := congr_arg Subtype.val (hcomm E01)
    have h2 : E10.1 * M.1 = M.1 * E10.1 := congr_arg Subtype.val (hcomm E10)
    have h10 : M.1 1 0 = 0 := by
      have := congr_fun (congr_fun h1 1) 1
      simp only [E01, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
      linear_combination -this
    have h01 : M.1 0 1 = 0 := by
      have := congr_fun (congr_fun h2 0) 0
      simp only [E10, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
      linear_combination -this
    have h00_11 : M.1 0 0 = M.1 1 1 := by
      have := congr_fun (congr_fun h1 0) 1
      simp only [E01, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, h01] at this
      linear_combination -this
    have hsq : M.1 0 0 ^ 2 = 1 := by
      have hd := M.2; rw [Matrix.det_fin_two, h01, h10, ← h00_11, mul_zero, sub_zero, ← sq] at hd; exact hd
    rcases sq_eq_one_iff.mp hsq with h1' | hm1'
    · left; apply Subtype.ext; ext i j
      rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [h01, h10, ← h00_11, h1']
    · right; apply Subtype.ext; ext i j
      rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [h01, h10, ← h00_11, hm1']
  have htr : A.1 0 0 + A.1 1 1 = 0 := by
    -- By Cayley-Hamilton for 2x2 matrix with det 1: A^2 - (tr A) * A + I = 0!
    have hCH : A.1 * A.1 - (A.1 0 0 + A.1 1 1) • A.1 + 1 = 0 := by
      have hd := A.2; rw [Matrix.det_fin_two] at hd
      ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination -hd | ring
    rcases hZ_pm (A ^ 2) hA2_cent with h1 | hm1
    · exfalso; apply hx1
      have hA2_1 : A.1 * A.1 = 1 := by rw [← sq]; exact congr_arg Subtype.val h1
      rw [hA2_1] at hCH
      have h2A : (A.1 0 0 + A.1 1 1) • A.1 = (2 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        ext i j; have := congr_fun (congr_fun hCH i) j; simp at this ⊢; linear_combination -this
      -- Hence A is scalar (since 2 ≠ 0 ⇒ tr A ≠ 0)!
      have htr_ne : A.1 0 0 + A.1 1 1 ≠ 0 := fun h0 => by
        have := congr_fun (congr_fun h2A 0) 0; rw [h0] at this; simp at this; exact h2ne0 this.symm
      have hA_cent : A ∈ Subgroup.center (SL(2, ZMod p)) := by
        have hA_scal : A.1 = ((2 : ZMod p) / (A.1 0 0 + A.1 1 1)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
          ext i j; have := congr_fun (congr_fun h2A i) j; simp at this ⊢
          field_simp [htr_ne]; linear_combination this
        rw [Subgroup.mem_center_iff]; intro B; apply Subtype.ext
        change B.1 * A.1 = A.1 * B.1; rw [hA_scal]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      exact (QuotientGroup.eq_one_iff A).mpr hA_cent
    · have hA2_m1 : A.1 * A.1 = -1 := by rw [← sq]; exact congr_arg Subtype.val hm1
      rw [hA2_m1] at hCH
      have htrA0 : (A.1 0 0 + A.1 1 1) • A.1 = 0 := by
        ext i j; have := congr_fun (congr_fun hCH i) j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at this
        simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; linear_combination -this
      have hAne0 : A.1 ≠ 0 := fun h0 => by have hd := A.2; rw [h0, Matrix.det_zero] at hd; exact zero_ne_one hd
      by_contra htr_ne
      apply hAne0; ext i j
      have := congr_fun (congr_fun htrA0 i) j
      simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left htr_ne
  -- So A = [[a, b], [c, -a]] with -a^2 - bc = 1 (i.e. a^2 + bc = -1).
  have hconj_of_b_ne0 : ∀ M : SL(2, ZMod p), M.1 0 0 + M.1 1 1 = 0 → M.1 0 1 ≠ 0 →
      ∃ C : SL(2, ZMod p), C * W * C⁻¹ = M := fun M hMtr hMb => by
    obtain ⟨r, s, hrs⟩ := zmod_exists_sum_two_sq p hp2 (M.1 0 1)
    let a := M.1 0 0
    let b := M.1 0 1
    let t := (-a * r - s) / b
    let u := (-a * s + r) / b
    have hdetC : r * u - s * t = 1 := by dsimp only [t, u, b]; field_simp [hMb]; linear_combination hrs
    let C : SL(2, ZMod p) := ⟨Matrix.of ![![r, s], ![t, u]], by rw [Matrix.det_fin_two]; exact hdetC⟩
    have hCinv : C⁻¹ = ⟨Matrix.of ![![u, -s], ![-t, r]], by
        rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]; linear_combination hdetC⟩ :=
      inv_eq_of_mul_eq_one_left (by
        apply Subtype.ext; change (Matrix.of ![![u, -s], ![-t, r]]) * C.1 = 1; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp [C, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination hdetC | ring)
    refine ⟨C, ?_⟩
    have hM11 : M.1 1 1 = -a := by linear_combination hMtr
    have hdetM : -a ^ 2 - b * M.1 1 0 = 1 := by
      have hd := M.2; rw [Matrix.det_fin_two, hM11] at hd; linear_combination hd
    rw [hCinv]; apply Subtype.ext; change C.1 * W.1 * (Matrix.of ![![u, -s], ![-t, r]]) = M.1; ext i j
    rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
      simp [C, W, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hM11]
    · dsimp only [t, u, a, b]; field_simp [hMb]; linear_combination M.1 0 0 * hrs
    · linear_combination hrs
    · dsimp only [t, u, a, b] at hdetM ⊢; field_simp [hMb]; linear_combination -((M.1 0 0 ^ 2 + 1) * hrs) + M.1 0 1 * hdetM
    · dsimp only [t, u, a, b]; field_simp [hMb]; linear_combination -M.1 0 0 * hrs
  by_cases hb : A.1 0 1 ≠ 0
  · obtain ⟨C, hC⟩ := hconj_of_b_ne0 A htr hb
    exact ⟨QuotientGroup.mk C, by change QuotientGroup.mk (C * W * C⁻¹) = QuotientGroup.mk A; rw [hC]⟩
  · push Not at hb
    by_cases hc : A.1 1 0 ≠ 0
    · let A' : SL(2, ZMod p) := W * A * W⁻¹
      have hWinv : W⁻¹ = ⟨Matrix.of ![![0, -1], ![1, 0]], by rw [Matrix.det_fin_two]; simp⟩ :=
        inv_eq_of_mul_eq_one_left (by
          apply Subtype.ext; change (Matrix.of ![![0, -1], ![1, 0]]) * W.1 = 1; ext i j
          rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
            simp [W, Matrix.mul_apply, Fin.sum_univ_two])
      have hA'_val : A'.1 = W.1 * A.1 * W⁻¹.1 := rfl
      have hA'tr : A'.1 0 0 + A'.1 1 1 = 0 := by
        rw [hA'_val, hWinv]; simp only [W, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul]
        linear_combination htr
      have hA'b : A'.1 0 1 ≠ 0 := by
        rw [hA'_val, hWinv]; simp only [W, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul]
        exact neg_ne_zero.mpr hc
      obtain ⟨C, hC⟩ := hconj_of_b_ne0 A' hA'tr hA'b
      refine ⟨QuotientGroup.mk (W⁻¹ * C), ?_⟩
      change QuotientGroup.mk ((W⁻¹ * C) * W * (W⁻¹ * C)⁻¹) = QuotientGroup.mk A
      congr 1; calc W⁻¹ * C * W * (W⁻¹ * C)⁻¹ = W⁻¹ * (C * W * C⁻¹) * W := by group
        _ = W⁻¹ * (W * A * W⁻¹) * W := by rw [hC]
        _ = A := by group
    · push Not at hc
      let E : SL(2, ZMod p) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
      have hEinv : E⁻¹ = ⟨Matrix.of ![![1, -1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩ :=
        inv_eq_of_mul_eq_one_left (by
          apply Subtype.ext; change (Matrix.of ![![1, -1], ![0, 1]]) * E.1 = 1; ext i j
          rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
            simp [E, Matrix.mul_apply, Fin.sum_univ_two])
      let A' : SL(2, ZMod p) := E * A * E⁻¹
      have hA'_val : A'.1 = E.1 * A.1 * E⁻¹.1 := rfl
      have hA'tr : A'.1 0 0 + A'.1 1 1 = 0 := by
        rw [hA'_val, hEinv]; simp only [E, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          hb, hc, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul]
        linear_combination htr
      have hA00_ne : A.1 0 0 ≠ 0 := fun h0 => by have hd := A.2; rw [Matrix.det_fin_two, h0, hb] at hd; simp at hd
      have hA'b : A'.1 0 1 ≠ 0 := by
        rw [hA'_val, hEinv]; simp only [E, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          hb, hc, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul]
        intro h0
        have h2a : (2 : ZMod p) * A.1 0 0 = 0 := by linear_combination htr - h0
        exact (mul_eq_zero.mp h2a).elim h2ne0 hA00_ne
      obtain ⟨C, hC⟩ := hconj_of_b_ne0 A' hA'tr hA'b
      refine ⟨QuotientGroup.mk (E⁻¹ * C), ?_⟩
      change QuotientGroup.mk ((E⁻¹ * C) * W * (E⁻¹ * C)⁻¹) = QuotientGroup.mk A
      congr 1; calc E⁻¹ * C * W * (E⁻¹ * C)⁻¹ = E⁻¹ * (C * W * C⁻¹) * E := by group
        _ = E⁻¹ * (E * A * E⁻¹) * E := by rw [hC]
        _ = A := by group

/-- `PSL(2, ZMod p)` (`p` odd prime) contains no subgroup isomorphic to `C_2^3`. -/
private lemma psl2_no_elem_ab_8 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (P : Subgroup (PSL(2, ZMod p))) (f : ℕ) (hf3 : 3 ≤ f)
    (e : P ≃* Multiplicative (Fin f → ZMod 2)) : False := by
  have hp_prime : p.Prime := Fact.out
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  -- Lift 3 independent involutions e.symm(e_0), e.symm(e_1), e.symm(e_2) to SL(2, ZMod p)!
  have hZ_pm : ∀ M ∈ Subgroup.center (SL(2, ZMod p)), M = 1 ∨ M = -1 := fun M hM => by
    have hcomm := Subgroup.mem_center_iff.mp hM
    let E01 : SL(2, ZMod p) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
    let E10 : SL(2, ZMod p) := ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; simp⟩
    have h1 : E01.1 * M.1 = M.1 * E01.1 := congr_arg Subtype.val (hcomm E01)
    have h2 : E10.1 * M.1 = M.1 * E10.1 := congr_arg Subtype.val (hcomm E10)
    have h10 : M.1 1 0 = 0 := by
      have := congr_fun (congr_fun h1 1) 1
      simp only [E01, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
      linear_combination -this
    have h01 : M.1 0 1 = 0 := by
      have := congr_fun (congr_fun h2 0) 0
      simp only [E10, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
      linear_combination -this
    have h00_11 : M.1 0 0 = M.1 1 1 := by
      have := congr_fun (congr_fun h1 0) 1
      simp only [E01, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, h01] at this
      linear_combination -this
    have hsq : M.1 0 0 ^ 2 = 1 := by
      have hd := M.2; rw [Matrix.det_fin_two, h01, h10, ← h00_11, mul_zero, sub_zero, ← sq] at hd; exact hd
    rcases sq_eq_one_iff.mp hsq with h1' | hm1'
    · left; apply Subtype.ext; ext i j
      rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [h01, h10, ← h00_11, h1']
    · right; apply Subtype.ext; ext i j
      rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [h01, h10, ← h00_11, hm1']
  have hlift_inv : ∀ x : PSL(2, ZMod p), x ^ 2 = 1 → x ≠ 1 →
      ∃ A : SL(2, ZMod p), QuotientGroup.mk A = x ∧ A.1 * A.1 = -1 ∧ A.1 0 0 + A.1 1 1 = 0 := fun x hx2 hx1 => by
    obtain ⟨g, hg⟩ := psl2_involution_conj_W p hp2 x hx2 hx1
    obtain ⟨G, rfl⟩ := QuotientGroup.mk_surjective g
    let W : SL(2, ZMod p) := ⟨Matrix.of ![![0, 1], ![-1, 0]], by rw [Matrix.det_fin_two]; simp⟩
    let A : SL(2, ZMod p) := G * W * G⁻¹
    refine ⟨A, by rw [← hg]; rfl, ?_, ?_⟩
    · have hW2 : W * W = -1 := by
        apply Subtype.ext; simp only [sl2_val_mul_c]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp [W, Matrix.mul_apply, Fin.sum_univ_two]
      have hA2 : A * A = -1 := by
        dsimp only [A]; calc G * W * G⁻¹ * (G * W * G⁻¹) = G * (W * W) * G⁻¹ := by group
          _ = G * (-1) * G⁻¹ := by rw [hW2]
          _ = -1 := by
            apply Subtype.ext
            have hGG : G.1 * G⁻¹.1 = 1 := congr_arg Subtype.val (mul_inv_cancel G)
            change G.1 * (-1 : Matrix (Fin 2) (Fin 2) (ZMod p)) * G⁻¹.1 = -1
            rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, hGG]
      exact congr_arg Subtype.val hA2
    · have htr : A.1.trace = W.1.trace := by
        change (G.1 * W.1 * G⁻¹.1).trace = W.1.trace
        rw [Matrix.trace_mul_cycle, show G⁻¹.1 * G.1 = 1 from congr_arg Subtype.val (inv_mul_cancel G), Matrix.one_mul]
      have hWtr : W.1.trace = 0 := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, W]
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr.trans hWtr
  -- Two distinct commuting involutions in PSL_2 lift to ANTICOMMUTING matrices in SL_2!
  have hanticomm : ∀ A B : SL(2, ZMod p),
      A.1 * A.1 = -1 → A.1 0 0 + A.1 1 1 = 0 →
      B.1 * B.1 = -1 → B.1 0 0 + B.1 1 1 = 0 →
      (QuotientGroup.mk A : PSL(2, ZMod p)) * QuotientGroup.mk B = QuotientGroup.mk B * QuotientGroup.mk A →
      (QuotientGroup.mk A : PSL(2, ZMod p)) ≠ QuotientGroup.mk B →
      A.1 * B.1 = -(B.1 * A.1) := fun A B hA2 hAtr hB2 hBtr hcomm hne => by
    have h1 : A * B * (B * A)⁻¹ ∈ Subgroup.center (SL(2, ZMod p)) :=
      (QuotientGroup.eq_one_iff _).mp (by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
          hcomm, mul_inv_cancel])
    rcases hZ_pm _ h1 with hpos | hneg
    · exfalso; apply hne
      have hAB : A.1 * B.1 = B.1 * A.1 := by
        have : A * B = B * A := by
          calc A * B = (A * B * (B * A)⁻¹) * (B * A) := by group
            _ = B * A := by rw [hpos, one_mul]
        exact congr_arg Subtype.val this
      have hA_ns : ¬ ∃ c : ZMod p, A.1 = Matrix.scalar (Fin 2) c := by
        rintro ⟨c, hc⟩
        have h2c : 2 * c = 0 := by
          have := hAtr; rw [hc] at this; simp [Matrix.scalar_apply] at this; linear_combination this
        have hc0 : c = 0 := (mul_eq_zero.mp h2c).resolve_left h2ne0
        have := congr_fun (congr_fun hA2 0) 0; rw [hc, hc0] at this; simp [Matrix.scalar_apply] at this
      obtain ⟨a, b, hB_lin⟩ := mat2_comm_in_alg A.1 B.1 hA_ns hAB.symm
      have ha0 : a = 0 := by
        have h00 := congr_fun (congr_fun hB_lin 0) 0; have h11 := congr_fun (congr_fun hB_lin 1) 1
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq, smul_eq_mul] at h00 h11
        have h2a : (2 : ZMod p) * a = 0 := by linear_combination hBtr - h00 - h11 - b * hAtr
        exact (mul_eq_zero.mp h2a).resolve_left h2ne0
      rw [ha0, zero_smul, zero_add] at hB_lin
      have hb2 : b ^ 2 = 1 := by
        have h1' : B.1 * B.1 = b ^ 2 • (A.1 * A.1) := by
          rw [hB_lin, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
        rw [hA2, hB2] at h1'
        have := congr_fun (congr_fun h1' 0) 0; simp at this; linear_combination -this
      rcases sq_eq_one_iff.mp hb2 with rfl | rfl
      · rw [one_smul] at hB_lin; rw [show A = B from Subtype.ext hB_lin.symm]
      · rw [neg_one_smul] at hB_lin
        have hBA : B = (-1 : SL(2, ZMod p)) * A := Subtype.ext (by simp [sl2_val_mul_c, hB_lin])
        rw [hBA, QuotientGroup.mk_mul]
        have hm1 : (QuotientGroup.mk (-1 : SL(2, ZMod p)) : PSL(2, ZMod p)) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_center_iff.mpr fun X => by
            apply Subtype.ext; simp [sl2_val_mul_c])
        rw [hm1, one_mul]
    · have : A * B = (-1 : SL(2, ZMod p)) * (B * A) := by
        calc A * B = (A * B * (B * A)⁻¹) * (B * A) := by group
          _ = (-1) * (B * A) := by rw [hneg]
      have := congr_arg Subtype.val this; simpa [sl2_val_mul_c] using this
  let x0 : P := e.symm (Multiplicative.ofAdd (Pi.single ⟨0, by omega⟩ 1))
  let x1 : P := e.symm (Multiplicative.ofAdd (Pi.single ⟨1, by omega⟩ 1))
  let x2 : P := e.symm (Multiplicative.ofAdd (Pi.single ⟨2, by omega⟩ 1))
  have hsq : ∀ x : P, x.1 ^ 2 = 1 := fun x => by
    have h1 : x ^ 2 = 1 := e.injective (by
      rw [map_pow, map_one]; apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]
      ext i; rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
      have h2z : ((2 : ℕ) : ZMod 2) = 0 := rfl
      rw [h2z, zero_mul])
    exact congr_arg Subtype.val h1
  have hcomm_P : ∀ a b : P, a.1 * b.1 = b.1 * a.1 := fun a b => by
    have h1 : a * b = b * a := e.injective (by rw [map_mul, map_mul, mul_comm])
    exact congr_arg Subtype.val h1
  have hne_0 : x0.1 ≠ 1 := fun h => by
    have h1 := congr_arg (fun v : Fin f → ZMod 2 => v ⟨0, by omega⟩)
      (Multiplicative.ofAdd.injective (e.symm.injective (Subtype.ext h |>.trans (map_one e.symm).symm)))
    simp at h1
  have hne_1 : x1.1 ≠ 1 := fun h => by
    have h1 := congr_arg (fun v : Fin f → ZMod 2 => v ⟨1, by omega⟩)
      (Multiplicative.ofAdd.injective (e.symm.injective (Subtype.ext h |>.trans (map_one e.symm).symm)))
    simp at h1
  have hne_2 : x2.1 ≠ 1 := fun h => by
    have h1 := congr_arg (fun v : Fin f → ZMod 2 => v ⟨2, by omega⟩)
      (Multiplicative.ofAdd.injective (e.symm.injective (Subtype.ext h |>.trans (map_one e.symm).symm)))
    simp at h1
  have hne_01 : x0.1 ≠ x1.1 := fun h => by
    have h1 := congr_arg (fun v : Fin f → ZMod 2 => v ⟨0, by omega⟩)
      (Multiplicative.ofAdd.injective (e.symm.injective (Subtype.ext h)))
    simp [Pi.single_apply] at h1
  have hne_02 : x0.1 ≠ x2.1 := fun h => by
    have h1 := congr_arg (fun v : Fin f → ZMod 2 => v ⟨0, by omega⟩)
      (Multiplicative.ofAdd.injective (e.symm.injective (Subtype.ext h)))
    simp [Pi.single_apply] at h1
  have hne_12 : x1.1 ≠ x2.1 := fun h => by
    have h1 := congr_arg (fun v : Fin f → ZMod 2 => v ⟨1, by omega⟩)
      (Multiplicative.ofAdd.injective (e.symm.injective (Subtype.ext h)))
    simp [Pi.single_apply] at h1
  have hne_01_2 : (x0 * x1).1 ≠ x2.1 := fun h => by
    have h0 : e (x0 * x1) = e x2 := congr_arg e (Subtype.ext h)
    rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at h0
    have h1 := congr_arg (fun v : Fin f → ZMod 2 => v ⟨2, by omega⟩) (congr_arg Multiplicative.toAdd h0)
    simp [Pi.single_apply] at h1
  obtain ⟨A, hA, hA2, hAtr⟩ := hlift_inv x0.1 (hsq x0) hne_0
  obtain ⟨B, hB, hB2, hBtr⟩ := hlift_inv x1.1 (hsq x1) hne_1
  obtain ⟨C, hC, hC2, hCtr⟩ := hlift_inv x2.1 (hsq x2) hne_2
  have hAB := hanticomm A B hA2 hAtr hB2 hBtr (by rw [hA, hB]; exact hcomm_P x0 x1) (by rw [hA, hB]; exact hne_01)
  have hAC := hanticomm A C hA2 hAtr hC2 hCtr (by rw [hA, hC]; exact hcomm_P x0 x2) (by rw [hA, hC]; exact hne_02)
  have hBC := hanticomm B C hB2 hBtr hC2 hCtr (by rw [hB, hC]; exact hcomm_P x1 x2) (by rw [hB, hC]; exact hne_12)
  -- (A * B) has (A*B)^2 = -I, trace 0, and commutes with C in SL_2, yet mk(A*B) ≠ mk(C) — contradicting hanticomm!
  have hAB_2 : (A * B).1 * (A * B).1 = -1 := by
    simp only [sl2_val_mul_c]
    calc A.1 * B.1 * (A.1 * B.1) = A.1 * (B.1 * A.1) * B.1 := by simp only [Matrix.mul_assoc]
      _ = A.1 * (-(A.1 * B.1)) * B.1 := by rw [show B.1 * A.1 = -(A.1 * B.1) by rw [hAB, neg_neg]]
      _ = -((A.1 * A.1) * (B.1 * B.1)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -1 := by rw [hA2, hB2]; simp
  have hAB_tr : (A * B).1 0 0 + (A * B).1 1 1 = 0 := by
    have h1 : (A.1 * B.1).trace = (B.1 * A.1).trace := Matrix.trace_mul_comm A.1 B.1
    rw [hAB, Matrix.trace_neg] at h1
    have h2t : (2 : ZMod p) * (B.1 * A.1).trace = 0 := by linear_combination -h1
    have ht0 : (B.1 * A.1).trace = 0 := (mul_eq_zero.mp h2t).resolve_left h2ne0
    have ht0' : (A.1 * B.1).trace = 0 := by rw [hAB, Matrix.trace_neg, ht0, neg_zero]
    simpa [sl2_val_mul_c, Matrix.trace, Matrix.diag, Fin.sum_univ_two] using ht0'
  have hABC_anti := hanticomm (A * B) C hAB_2 hAB_tr hC2 hCtr
    (by rw [QuotientGroup.mk_mul, hA, hB, hC]; exact hcomm_P (x0 * x1) x2)
    (by rw [QuotientGroup.mk_mul, hA, hB, hC]; exact hne_01_2)
  have hABC_comm : (A * B).1 * C.1 = C.1 * (A * B).1 := by
    simp only [sl2_val_mul_c]
    calc A.1 * B.1 * C.1 = A.1 * (B.1 * C.1) := by simp only [Matrix.mul_assoc]
      _ = A.1 * (-(C.1 * B.1)) := by rw [hBC]
      _ = -((A.1 * C.1) * B.1) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -((-(C.1 * A.1)) * B.1) := by rw [hAC]
      _ = C.1 * (A.1 * B.1) := by simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have h2M : (2 : ZMod p) • (C.1 * (A * B).1) = 0 := by
    ext i j; have := congr_fun (congr_fun (hABC_comm.symm.trans hABC_anti) i) j
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, Matrix.neg_apply] at this ⊢
    linear_combination this
  have hM0 : C.1 * (A * B).1 = 0 := (smul_eq_zero.mp h2M).resolve_left h2ne0
  have hdet := congr_arg Matrix.det hM0
  rw [Matrix.det_mul, C.2, (A * B).2, mul_one, Matrix.det_zero] at hdet
  exact one_ne_zero hdet

private lemma card_center_eq_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Nat.card (Subgroup.center A) = Nat.card (Subgroup.center B) := by
  let eZ : Subgroup.center A ≃* Subgroup.center B :=
    { toFun := fun z => ⟨e z.1, Subgroup.mem_center_iff.mpr fun b => by
        obtain ⟨a, rfl⟩ := e.surjective b; rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.2 a]⟩
      invFun := fun z => ⟨e.symm z.1, Subgroup.mem_center_iff.mpr fun a => by
        apply e.injective; rw [map_mul, map_mul, e.apply_symm_apply, Subgroup.mem_center_iff.mp z.2 (e a)]⟩
      left_inv := fun z => Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (e.apply_symm_apply z.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul e _ _) }
  exact Nat.card_congr eZ.toEquiv

/-- Center cardinality `≤ 2` and non-quaternion involution dichotomy for `D_{2^n}, Q_{2^n}, SD_{2^n}`. -/
private lemma maxClass2_center_card_and_involution {P : Type*} [Group P] [Finite P]
    (hMax : (∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* DihedralGroup (2 ^ (n - 1)))) ∨
            (∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
            (∃ (n : ℕ) (hn : 4 ≤ n), Nonempty (P ≃* SemidihedralGroup n hn))) :
    Nat.card (Subgroup.center P) = 2 ∧
    ((∀ x : P, x ^ 2 = 1 → x ∈ Subgroup.center P) ∨
     (∃ (x y : P), x ∉ Subgroup.center P ∧ y ∉ Subgroup.center P ∧
        x ^ 2 = 1 ∧ y ^ 2 ∈ Subgroup.center P ∧ y ^ 2 ≠ 1)) := by
  rcases hMax with ⟨n, hn3, ⟨e⟩⟩ | ⟨n, hn3, ⟨e⟩⟩ | ⟨n, hn4, ⟨e⟩⟩
  · -- DihedralGroup (2^(n-1)), n ≥ 3: center = {r 0, r (2^(n-2))}, sr 0 has order 2 ∉ Z, r (2^(n-3)) has order 4!
    set m := 2 ^ (n - 1)
    have hm4 : 4 ≤ m := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    haveI : NeZero m := ⟨by omega⟩
    have hm_half : 2 * 2 ^ (n - 2) = m := by dsimp only [m]; rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    have hZ_eq : Subgroup.center (DihedralGroup m) =
        { carrier := {DihedralGroup.r 0, DihedralGroup.r (2 ^ (n - 2) : ZMod m)}
          one_mem' := Or.inl rfl
          mul_mem' := by
            rintro a b (rfl | rfl) (rfl | rfl)
            · exact Or.inl (by simp [DihedralGroup.r_mul_r])
            · exact Or.inr (by simp [DihedralGroup.r_mul_r])
            · exact Or.inr (by simp [DihedralGroup.r_mul_r])
            · left; rw [DihedralGroup.r_mul_r]; congr 1
              rw [← two_mul, show (2 : ZMod m) * (2 ^ (n - 2) : ZMod m) = ((2 * 2 ^ (n - 2) : ℕ) : ZMod m) by push_cast; rfl,
                hm_half, ZMod.natCast_self]
          inv_mem' := by
            rintro a (rfl | rfl)
            · exact Or.inl (by simp)
            · right; change (DihedralGroup.r (2 ^ (n - 2) : ZMod m))⁻¹ = DihedralGroup.r (2 ^ (n - 2) : ZMod m)
              apply inv_eq_of_mul_eq_one_left; rw [DihedralGroup.r_mul_r]
              change DihedralGroup.r _ = DihedralGroup.r 0; congr 1
              rw [← two_mul, show (2 : ZMod m) * (2 ^ (n - 2) : ZMod m) = ((2 * 2 ^ (n - 2) : ℕ) : ZMod m) by push_cast; rfl,
                hm_half, ZMod.natCast_self] } := by
      ext g; constructor
      · intro hg; have h1 := Subgroup.mem_center_iff.mp hg
        cases g with
        | r i =>
          have hsr := h1 (DihedralGroup.sr 0)
          simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, zero_add, zero_sub] at hsr
          have hi : i = -i := DihedralGroup.sr.inj hsr
          have h2i : (2 : ZMod m) * i = 0 := by linear_combination hi
          have hval : m ∣ 2 * i.val := by
            have := congr_arg ZMod.val h2i
            rw [show (2 : ZMod m) * i = ((2 * i.val : ℕ) : ZMod m) by simp [Nat.cast_mul], ZMod.val_natCast, ZMod.val_zero] at this
            exact Nat.dvd_of_mod_eq_zero this
          have hlt := ZMod.val_lt i
          have hcases : i.val = 0 ∨ i.val = 2 ^ (n - 2) := by
            rcases hval with ⟨t, ht⟩
            have ht2 : t < 2 := by nlinarith
            rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> omega
          rcases hcases with h0 | hh
          · left; congr 1; apply ZMod.val_injective; rw [ZMod.val_zero]; exact h0
          · right; congr 1; apply ZMod.val_injective; rw [hh, show (2 ^ (n - 2) : ZMod m) = ((2 ^ (n - 2) : ℕ) : ZMod m) by push_cast; rfl,
              ZMod.val_natCast_of_lt (by omega)]
        | sr i =>
          exfalso
          have hr1 := h1 (DihedralGroup.r 1)
          simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hr1
          have hi : i - 1 = i + 1 := DihedralGroup.sr.inj hr1
          have h20 : (2 : ZMod m) = 0 := by linear_combination -hi
          have hval := congr_arg ZMod.val h20
          rw [show (2 : ZMod m) = ((2 : ℕ) : ZMod m) from rfl, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
          omega
      · rintro (rfl | rfl)
        · exact (Subgroup.center _).one_mem
        · rw [Subgroup.mem_center_iff]; intro y
          have hneg : -(2 ^ (n - 2) : ZMod m) = (2 ^ (n - 2) : ZMod m) := by
            have h2 : (2 : ZMod m) * (2 ^ (n - 2) : ZMod m) = 0 := by
              rw [show (2 : ZMod m) * (2 ^ (n - 2) : ZMod m) = ((2 * 2 ^ (n - 2) : ℕ) : ZMod m) by push_cast; rfl,
                hm_half, ZMod.natCast_self]
            linear_combination -h2
          cases y with
          | r j => simp [DihedralGroup.r_mul_r, add_comm]
          | sr j => simp [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, sub_eq_add_neg, hneg]
    have hZne : (DihedralGroup.r (2 ^ (n - 2) : ZMod m) : DihedralGroup m) ≠ DihedralGroup.r 0 := fun h => by
      have hv : (2 ^ (n - 2) : ZMod m) = 0 := DihedralGroup.r.inj h
      have := congr_arg ZMod.val hv
      rw [show (2 ^ (n - 2) : ZMod m) = ((2 ^ (n - 2) : ℕ) : ZMod m) by push_cast; rfl,
        ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
      have : 0 < 2 ^ (n - 2) := pow_pos (by decide) _; omega
    have hZcard : Nat.card (Subgroup.center P) = 2 := by
      rw [card_center_eq_of_mulEquiv e]
      have h0Z : DihedralGroup.r (0 : ZMod m) ∈ Subgroup.center (DihedralGroup m) := hZ_eq.symm ▸ Or.inl rfl
      have h1Z : DihedralGroup.r (2 ^ (n - 2) : ZMod m) ∈ Subgroup.center (DihedralGroup m) := hZ_eq.symm ▸ Or.inr rfl
      let f : Fin 2 ≃ Subgroup.center (DihedralGroup m) :=
        Equiv.ofBijective (fun i => if i = 0 then ⟨DihedralGroup.r 0, h0Z⟩ else ⟨DihedralGroup.r (2 ^ (n - 2) : ZMod m), h1Z⟩)
          ⟨fun a b hab => by
            fin_cases a <;> fin_cases b <;>
              simp only [Fin.isValue, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm,
                ite_true, ite_false] at hab <;>
              first | rfl | exact absurd (congr_arg Subtype.val hab) hZne | exact absurd (congr_arg Subtype.val hab) hZne.symm,
           fun ⟨x, hx⟩ => by
             rw [hZ_eq] at hx; rcases hx with rfl | rfl
             · exact ⟨0, by simp⟩
             · exact ⟨1, by simp⟩⟩
      rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine ⟨hZcard, Or.inr ⟨e.symm (DihedralGroup.sr 0), e.symm (DihedralGroup.r (2 ^ (n - 3) : ZMod m)), ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro hmem; have h1 : DihedralGroup.sr 0 ∈ Subgroup.center (DihedralGroup m) := by
        rw [Subgroup.mem_center_iff]; intro y; obtain ⟨u, rfl⟩ := e.surjective y
        rw [← e.apply_symm_apply (DihedralGroup.sr 0), ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hmem u]
      rw [hZ_eq] at h1; rcases h1 with h | h <;> cases h
    · intro hmem; have h1 : DihedralGroup.r (2 ^ (n - 3) : ZMod m) ∈ Subgroup.center (DihedralGroup m) := by
        rw [Subgroup.mem_center_iff]; intro y; obtain ⟨u, rfl⟩ := e.surjective y
        rw [← e.apply_symm_apply (DihedralGroup.r _), ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hmem u]
      rw [hZ_eq] at h1
      rcases h1 with h | h
      · have hv : (2 ^ (n - 3) : ZMod m) = 0 := DihedralGroup.r.inj h
        have := congr_arg ZMod.val hv
        rw [show (2 ^ (n - 3) : ZMod m) = ((2 ^ (n - 3) : ℕ) : ZMod m) by push_cast; rfl,
          ZMod.val_natCast_of_lt (by
            have : 2 ^ (n - 3) < 2 ^ (n - 1) := Nat.pow_lt_pow_right (by decide) (by omega); exact this), ZMod.val_zero] at this
        have : 0 < 2 ^ (n - 3) := pow_pos (by decide) _; omega
      · have hv : (2 ^ (n - 3) : ZMod m) = (2 ^ (n - 2) : ZMod m) := DihedralGroup.r.inj h
        have := congr_arg ZMod.val hv
        rw [show (2 ^ (n - 3) : ZMod m) = ((2 ^ (n - 3) : ℕ) : ZMod m) by push_cast; rfl,
          show (2 ^ (n - 2) : ZMod m) = ((2 ^ (n - 2) : ℕ) : ZMod m) by push_cast; rfl,
          ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)),
          ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at this
        have : 2 ^ (n - 3) < 2 ^ (n - 2) := Nat.pow_lt_pow_right (by decide) (by omega); omega
    · apply e.injective; rw [map_pow, map_one, e.apply_symm_apply, sq, DihedralGroup.sr_mul_sr]; simp
    · have hsq : (DihedralGroup.r (2 ^ (n - 3) : ZMod m)) ^ 2 = DihedralGroup.r (2 ^ (n - 2) : ZMod m) := by
        rw [sq, DihedralGroup.r_mul_r]; congr 1
        rw [← two_mul, show (2 : ZMod m) * (2 ^ (n - 3) : ZMod m) = ((2 * 2 ^ (n - 3) : ℕ) : ZMod m) by push_cast; rfl,
          ← pow_succ', show n - 3 + 1 = n - 2 by omega]; push_cast; rfl
      rw [Subgroup.mem_center_iff]; intro g; apply e.injective
      rw [map_mul, map_mul, map_pow, e.apply_symm_apply, hsq]
      exact Subgroup.mem_center_iff.mp (hZ_eq.symm ▸ Or.inr rfl) (e g)
    · intro h1; apply hZne
      have hsq : (DihedralGroup.r (2 ^ (n - 3) : ZMod m)) ^ 2 = DihedralGroup.r (2 ^ (n - 2) : ZMod m) := by
        rw [sq, DihedralGroup.r_mul_r]; congr 1
        rw [← two_mul, show (2 : ZMod m) * (2 ^ (n - 3) : ZMod m) = ((2 * 2 ^ (n - 3) : ℕ) : ZMod m) by push_cast; rfl,
          ← pow_succ', show n - 3 + 1 = n - 2 by omega]; push_cast; rfl
      have := congr_arg e h1; rw [map_pow, map_one, e.apply_symm_apply, hsq] at this; exact this
  · -- QuaternionGroup (2^(n-2)), n ≥ 3: unique involution a (2^(n-2)) = center!
    set m := 2 ^ (n - 2)
    have hm2 : 2 ≤ m := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    haveI : NeZero (2 * m) := ⟨by omega⟩
    have hZ_eq : Subgroup.center (QuaternionGroup m) =
        { carrier := {QuaternionGroup.a 0, QuaternionGroup.a (m : ZMod (2 * m))}
          one_mem' := Or.inl rfl
          mul_mem' := by
            rintro a b (rfl | rfl) (rfl | rfl)
            · exact Or.inl (by simp)
            · exact Or.inr (by simp)
            · exact Or.inr (by simp)
            · left; change QuaternionGroup.a ((m : ZMod (2 * m)) + (m : ZMod (2 * m))) = QuaternionGroup.a 0
              congr 1; rw [← two_mul, show (2 : ZMod (2 * m)) * (m : ZMod (2 * m)) = ((2 * m : ℕ) : ZMod (2 * m)) by push_cast; rfl, ZMod.natCast_self]
          inv_mem' := by
            rintro a (rfl | rfl)
            · exact Or.inl (by simp)
            · right; apply inv_eq_of_mul_eq_one_left
              change QuaternionGroup.a ((m : ZMod (2 * m)) + (m : ZMod (2 * m))) = QuaternionGroup.a 0
              congr 1; rw [← two_mul, show (2 : ZMod (2 * m)) * (m : ZMod (2 * m)) = ((2 * m : ℕ) : ZMod (2 * m)) by push_cast; rfl, ZMod.natCast_self] } := by
      ext g; constructor
      · intro hg; have h1 := Subgroup.mem_center_iff.mp hg
        cases g with
        | a i =>
          have hxa := h1 (QuaternionGroup.xa 0)
          simp only [QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa, zero_add, zero_sub] at hxa
          have hi : i = -i := QuaternionGroup.xa.inj hxa
          have h2i : (2 : ZMod (2 * m)) * i = 0 := by linear_combination hi
          have hval : 2 * m ∣ 2 * i.val := by
            have := congr_arg ZMod.val h2i
            rw [show (2 : ZMod (2 * m)) * i = ((2 * i.val : ℕ) : ZMod (2 * m)) by simp [Nat.cast_mul], ZMod.val_natCast, ZMod.val_zero] at this
            exact Nat.dvd_of_mod_eq_zero this
          have hlt := ZMod.val_lt i
          have hcases : i.val = 0 ∨ i.val = m := by
            rcases hval with ⟨t, ht⟩
            have ht2 : t < 2 := by nlinarith
            rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> omega
          rcases hcases with h0 | hm'
          · left; congr 1; apply ZMod.val_injective; rw [ZMod.val_zero]; exact h0
          · right; congr 1; apply ZMod.val_injective; rw [hm', ZMod.val_natCast_of_lt (by omega)]
        | xa i =>
          exfalso
          have ha1 := h1 (QuaternionGroup.a 1)
          simp only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a] at ha1
          have hi : i - 1 = i + 1 := QuaternionGroup.xa.inj ha1
          have h20 : (2 : ZMod (2 * m)) = 0 := by linear_combination -hi
          have hval := congr_arg ZMod.val h20
          rw [show (2 : ZMod (2 * m)) = ((2 : ℕ) : ZMod (2 * m)) from rfl, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
          omega
      · rintro (rfl | rfl)
        · exact (Subgroup.center _).one_mem
        · rw [Subgroup.mem_center_iff]; intro y
          have hneg : -(m : ZMod (2 * m)) = (m : ZMod (2 * m)) := by
            have h2 : (2 : ZMod (2 * m)) * (m : ZMod (2 * m)) = 0 := by
              rw [show (2 : ZMod (2 * m)) * (m : ZMod (2 * m)) = ((2 * m : ℕ) : ZMod (2 * m)) by push_cast; rfl, ZMod.natCast_self]
            linear_combination -h2
          cases y with
          | a j => simp [QuaternionGroup.a_mul_a, add_comm]
          | xa j => simp [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, sub_eq_add_neg, hneg]
    have hZne : (QuaternionGroup.a (m : ZMod (2 * m)) : QuaternionGroup m) ≠ QuaternionGroup.a 0 := fun h => by
      have hv : (m : ZMod (2 * m)) = 0 := QuaternionGroup.a.inj h
      have := congr_arg ZMod.val hv; rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
    have hZcard : Nat.card (Subgroup.center P) = 2 := by
      rw [card_center_eq_of_mulEquiv e]
      have h0Z : QuaternionGroup.a (0 : ZMod (2 * m)) ∈ Subgroup.center (QuaternionGroup m) := hZ_eq.symm ▸ Or.inl rfl
      have h1Z : QuaternionGroup.a (m : ZMod (2 * m)) ∈ Subgroup.center (QuaternionGroup m) := hZ_eq.symm ▸ Or.inr rfl
      let f : Fin 2 ≃ Subgroup.center (QuaternionGroup m) :=
        Equiv.ofBijective (fun i => if i = 0 then ⟨QuaternionGroup.a 0, h0Z⟩ else ⟨QuaternionGroup.a (m : ZMod (2 * m)), h1Z⟩)
          ⟨fun a b hab => by
            fin_cases a <;> fin_cases b <;>
              simp only [Fin.isValue, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm,
                ite_true, ite_false] at hab <;>
              first | rfl | exact absurd (congr_arg Subtype.val hab) hZne | exact absurd (congr_arg Subtype.val hab) hZne.symm,
           fun ⟨x, hx⟩ => by
             rw [hZ_eq] at hx; rcases hx with rfl | rfl
             · exact ⟨0, by simp⟩
             · exact ⟨1, by simp⟩⟩
      rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine ⟨hZcard, Or.inl fun x hx2 => ?_⟩
    -- Every element of Q_{2^n} with x^2 = 1 lies in Z(Q_{2^n})!
    have hex2 : (e x) ^ 2 = 1 := by rw [← map_pow, hx2, map_one]
    have hmem : e x ∈ Subgroup.center (QuaternionGroup m) := by
      rw [hZ_eq]
      cases he : e x with
      | a i =>
        rw [he, sq, QuaternionGroup.a_mul_a] at hex2
        have h2i : (2 : ZMod (2 * m)) * i = 0 := by
          have : i + i = 0 := QuaternionGroup.a.inj hex2
          linear_combination this
        have hval : 2 * m ∣ 2 * i.val := by
          have := congr_arg ZMod.val h2i
          rw [show (2 : ZMod (2 * m)) * i = ((2 * i.val : ℕ) : ZMod (2 * m)) by simp [Nat.cast_mul], ZMod.val_natCast, ZMod.val_zero] at this
          exact Nat.dvd_of_mod_eq_zero this
        have hlt := ZMod.val_lt i
        have hcases : i.val = 0 ∨ i.val = m := by
          rcases hval with ⟨t, ht⟩
          have ht2 : t < 2 := by nlinarith
          rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> omega
        rcases hcases with h0 | hm'
        · left; congr 1; apply ZMod.val_injective; rw [ZMod.val_zero]; exact h0
        · right; congr 1; apply ZMod.val_injective; rw [hm', ZMod.val_natCast_of_lt (by omega)]
      | xa i =>
        rw [he, sq, QuaternionGroup.xa_mul_xa] at hex2
        have : (m : ZMod (2 * m)) = 0 := by
          have h1 : (m : ZMod (2 * m)) + i - i = 0 := QuaternionGroup.a.inj hex2
          linear_combination h1
        exact absurd (congr_arg QuaternionGroup.a this) hZne
    rw [Subgroup.mem_center_iff]; intro g; apply e.injective
    rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.mp hmem (e g)
  · -- SemidihedralGroup n hn4, n ≥ 4: center = {⟨0, 0⟩, ⟨2^(n-2), 0⟩}, ⟨0, 1⟩ has order 2 ∉ Z, ⟨2^(n-3), 0⟩ has order 4!
    set m := 2 ^ (n - 1)
    have hm8 : 8 ≤ m := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    haveI : NeZero m := ⟨by omega⟩
    have hm_half : 2 * 2 ^ (n - 2) = m := by dsimp only [m]; rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    let zSD : SemidihedralGroup n hn4 := ⟨Multiplicative.ofAdd (2 ^ (n - 2) : ZMod m), 1⟩
    let sSD : SemidihedralGroup n hn4 := ⟨1, Multiplicative.ofAdd (1 : ZMod 2)⟩
    let r4SD : SemidihedralGroup n hn4 := ⟨Multiplicative.ofAdd (2 ^ (n - 3) : ZMod m), 1⟩
    have hact1 : ∀ a : ZMod m,
        (sdAction n hn4 (Multiplicative.ofAdd (1 : ZMod 2))) (Multiplicative.ofAdd a) =
          Multiplicative.ofAdd ((2 ^ (n - 2) - 1 : ZMod m) * a) := fun a => by
      simp [sdAction, sdAuto, sdFactor, ZMod.val_one]
    have hZ_eq : Subgroup.center (SemidihedralGroup n hn4) =
        { carrier := {1, zSD}
          one_mem' := Or.inl rfl
          mul_mem' := by
            rintro a b (rfl | rfl) (rfl | rfl)
            · exact Or.inl (one_mul 1)
            · exact Or.inr (one_mul zSD)
            · exact Or.inr (mul_one zSD)
            · left; ext
              · change (2 ^ (n - 2) : ZMod m) + (2 ^ (n - 2) : ZMod m) = 0
                rw [← two_mul, show (2 : ZMod m) * (2 ^ (n - 2) : ZMod m) = ((2 * 2 ^ (n - 2) : ℕ) : ZMod m) by push_cast; rfl,
                  hm_half, ZMod.natCast_self]
              · simp [zSD]
          inv_mem' := by
            rintro a (rfl | rfl)
            · exact Or.inl inv_one
            · right; apply inv_eq_of_mul_eq_one_left; ext
              · change (2 ^ (n - 2) : ZMod m) + (2 ^ (n - 2) : ZMod m) = 0
                rw [← two_mul, show (2 : ZMod m) * (2 ^ (n - 2) : ZMod m) = ((2 * 2 ^ (n - 2) : ℕ) : ZMod m) by push_cast; rfl,
                  hm_half, ZMod.natCast_self]
              · simp [zSD] } := by
      ext g; constructor
      · intro hg; have h1 := Subgroup.mem_center_iff.mp hg
        -- First check g.right = 1 (commuting with ⟨1, 0⟩ forces g.right = 1)!
        have hgr : g.right = 1 := by
          have hr := h1 ⟨Multiplicative.ofAdd (1 : ZMod m), 1⟩
          have hlt := ZMod.val_lt (Multiplicative.toAdd g.right)
          have hcases : (Multiplicative.toAdd g.right).val = 0 ∨ (Multiplicative.toAdd g.right).val = 1 := by omega
          rcases hcases with h0 | h1'
          · apply Multiplicative.toAdd.injective; rw [toAdd_one]; apply ZMod.val_injective; rw [ZMod.val_zero]; exact h0
          · exfalso
            have hg1 : g.right = Multiplicative.ofAdd (1 : ZMod 2) := by
              apply Multiplicative.toAdd.injective; rw [toAdd_ofAdd]; apply ZMod.val_injective; rw [ZMod.val_one]; exact h1'
            have hL := congr_arg SemidirectProduct.left hr
            simp only [SemidirectProduct.mul_left, map_one, MulAut.one_apply, mul_one, hg1] at hL
            have hL' := congr_arg Multiplicative.toAdd hL
            simp only [toAdd_mul, toAdd_ofAdd] at hL'
            have hact_eq : Multiplicative.toAdd ((sdAction n hn4 (Multiplicative.ofAdd 1)) (Multiplicative.ofAdd (1 : ZMod m))) =
                (2 ^ (n - 2) - 1 : ZMod m) := by rw [hact1, mul_one, toAdd_ofAdd]
            rw [hact_eq] at hL'
            have h1eq : (2 ^ (n - 2) - 1 : ZMod m) = 1 :=
              (add_left_cancel (a := Multiplicative.toAdd g.left) ((add_comm 1 _).symm.trans hL')).symm
            have h2eq : (2 ^ (n - 2) : ZMod m) = (2 : ZMod m) := by
              calc (2 ^ (n - 2) : ZMod m) = (2 ^ (n - 2) - 1 : ZMod m) + 1 := (sub_add_cancel _ _).symm
                _ = 1 + 1 := by rw [h1eq]
                _ = 2 := one_add_one_eq_two
            have hv := congr_arg ZMod.val h2eq
            rw [show (2 ^ (n - 2) : ZMod m) = ((2 ^ (n - 2) : ℕ) : ZMod m) by push_cast; rfl,
              show (2 : ZMod m) = ((2 : ℕ) : ZMod m) from rfl,
              ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
            have : 4 ≤ 2 ^ (n - 2) := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
            omega
        -- Now commuting with sSD forces (2^(n-2) - 2) * a = 0 in ZMod m, i.e., a ∈ {0, 2^(n-2)}!
        have hs := congr_arg (fun u : SemidihedralGroup n hn4 => Multiplicative.toAdd u.left) (h1 sSD)
        simp only [SemidirectProduct.mul_left, sSD, map_one, mul_one, one_mul, hgr, toAdd_mul] at hs
        set a : ZMod m := Multiplicative.toAdd g.left
        have hact_a : Multiplicative.toAdd ((sdAction n hn4 (Multiplicative.ofAdd 1)) g.left) =
            (2 ^ (n - 2) - 1 : ZMod m) * a := by
          have : g.left = Multiplicative.ofAdd a := rfl
          rw [this, hact1, toAdd_ofAdd]
        rw [hact_a] at hs
        have h2a : (2 ^ (n - 2) - 2 : ZMod m) * a = 0 := by linear_combination hs
        -- Since gcd(2^(n-2) - 2, 2^(n-1)) = 2 (as 2^(n-2) ≥ 4 is div by 4), 2^(n-2) ∣ a.val!
        have hdvd_m : m ∣ (2 ^ (n - 2) - 2) * a.val := by
          have hcast : ((2 ^ (n - 2) - 2 : ℕ) : ZMod m) = (2 ^ (n - 2) - 2 : ZMod m) := by
            have hge2 : 2 ≤ 2 ^ (n - 2) := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
            rw [Nat.cast_sub hge2]; push_cast; rfl
          have hval := congr_arg ZMod.val h2a
          rw [← hcast, show ((2 ^ (n - 2) - 2 : ℕ) : ZMod m) * a = (((2 ^ (n - 2) - 2) * a.val : ℕ) : ZMod m) by
            simp [Nat.cast_mul], ZMod.val_natCast, ZMod.val_zero] at hval
          exact Nat.dvd_of_mod_eq_zero hval
        have hodd_fac : Odd (2 ^ (n - 3) - 1) := by
          have hge2 : 2 ≤ 2 ^ (n - 3) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          have h2d : 2 ∣ 2 ^ (n - 3) := dvd_pow_self 2 (by omega)
          rw [Nat.odd_iff]; rcases h2d with ⟨t, ht⟩; omega
        have hfac : 2 ^ (n - 2) - 2 = 2 * (2 ^ (n - 3) - 1) := by
          have hge2 : 2 ≤ 2 ^ (n - 3) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          have : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by rw [← pow_succ', show n - 3 + 1 = n - 2 by omega]
          omega
        have hdvd_m' : 2 * 2 ^ (n - 2) ∣ 2 * ((2 ^ (n - 3) - 1) * a.val) := by
          rw [hm_half, ← mul_assoc, ← hfac]; exact hdvd_m
        have hdvd_h : 2 ^ (n - 2) ∣ (2 ^ (n - 3) - 1) * a.val := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd_m'
        have hcop : Nat.Coprime (2 ^ (n - 2)) (2 ^ (n - 3) - 1) := by
          apply Nat.Coprime.pow_left; rw [Nat.prime_two.coprime_iff_not_dvd]
          intro h2; rw [Nat.odd_iff] at hodd_fac; omega
        have hdvd_a : 2 ^ (n - 2) ∣ a.val := hcop.dvd_of_dvd_mul_left hdvd_h
        have hlt := ZMod.val_lt a
        rcases hdvd_a with ⟨t, ht⟩
        have ht_cases : t = 0 ∨ t = 1 := by
          have : t < 2 := by nlinarith
          omega
        rcases ht_cases with rfl | rfl
        · left; ext
          · simp only [SemidirectProduct.one_left, toAdd_one]; apply ZMod.val_injective; rw [ZMod.val_zero]; exact ht
          · exact hgr
        · right; ext
          · simp only [zSD, toAdd_ofAdd]; apply ZMod.val_injective
            rw [show (2 ^ (n - 2) : ZMod m) = ((2 ^ (n - 2) : ℕ) : ZMod m) by push_cast; rfl,
              ZMod.val_natCast_of_lt (by omega)]; exact ht.trans (by ring)
          · exact hgr
      · rintro (rfl | rfl)
        · exact (Subgroup.center _).one_mem
        · rw [Subgroup.mem_center_iff]; intro y; ext
          · simp only [SemidirectProduct.mul_left, zSD, map_one, MulAut.one_apply, mul_one, toAdd_mul, toAdd_ofAdd]
            have hlt := ZMod.val_lt (Multiplicative.toAdd y.right)
            have hcases : (Multiplicative.toAdd y.right).val = 0 ∨ (Multiplicative.toAdd y.right).val = 1 := by omega
            rcases hcases with h0 | h1'
            · have hy1 : y.right = 1 := Multiplicative.toAdd.injective (by
                rw [toAdd_one]; apply ZMod.val_injective; rw [ZMod.val_zero]; exact h0)
              rw [hy1, map_one, MulAut.one_apply, toAdd_ofAdd, add_comm]
            · have hy1 : y.right = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective (by
                rw [toAdd_ofAdd]; apply ZMod.val_injective; rw [ZMod.val_one]; exact h1')
              rw [hy1, hact1, toAdd_ofAdd]
              have h2h : (2 ^ (n - 2) : ZMod m) * (2 ^ (n - 2) : ZMod m) = 0 := by
                have h2d : m ∣ 2 ^ (n - 2) * 2 ^ (n - 2) := by
                  rw [← hm_half]; exact Nat.mul_dvd_mul_right (dvd_pow_self 2 (by omega)) _
                rw [show (2 ^ (n - 2) : ZMod m) * (2 ^ (n - 2) : ZMod m) = ((2 ^ (n - 2) * 2 ^ (n - 2) : ℕ) : ZMod m) by push_cast; rfl]
                exact (ZMod.natCast_eq_zero_iff _ _).mpr h2d
              have h20 : (2 : ZMod m) * (2 ^ (n - 2) : ZMod m) = 0 := by
                rw [show (2 : ZMod m) * (2 ^ (n - 2) : ZMod m) = ((2 * 2 ^ (n - 2) : ℕ) : ZMod m) by push_cast; rfl,
                  hm_half, ZMod.natCast_self]
              have hsub : (2 ^ (n - 2) - 1 : ZMod m) * (2 ^ (n - 2) : ZMod m) = (2 ^ (n - 2) : ZMod m) := by
                rw [sub_mul, one_mul, h2h, zero_sub]
                exact (eq_neg_of_add_eq_zero_left (by rw [← two_mul]; exact h20)).symm
              rw [hsub, add_comm]
          · simp [zSD]
    have hZne : zSD ≠ 1 := fun h => by
      have hv := congr_arg (fun u : SemidihedralGroup n hn4 => (Multiplicative.toAdd u.left).val) h
      simp only [zSD, SemidirectProduct.one_left, toAdd_ofAdd, toAdd_one] at hv
      rw [show (2 ^ (n - 2) : ZMod m) = ((2 ^ (n - 2) : ℕ) : ZMod m) by push_cast; rfl,
        ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      have : 0 < 2 ^ (n - 2) := pow_pos (by decide) _; omega
    have hZcard : Nat.card (Subgroup.center P) = 2 := by
      rw [card_center_eq_of_mulEquiv e]
      have h0Z : (1 : SemidihedralGroup n hn4) ∈ Subgroup.center (SemidihedralGroup n hn4) := hZ_eq.symm ▸ Or.inl rfl
      have h1Z : zSD ∈ Subgroup.center (SemidihedralGroup n hn4) := hZ_eq.symm ▸ Or.inr rfl
      let f : Fin 2 ≃ Subgroup.center (SemidihedralGroup n hn4) :=
        Equiv.ofBijective (fun i => if i = 0 then ⟨1, h0Z⟩ else ⟨zSD, h1Z⟩)
          ⟨fun a b hab => by
            fin_cases a <;> fin_cases b <;>
              simp only [Fin.isValue, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm,
                ite_true, ite_false] at hab <;>
              first | rfl | exact absurd (congr_arg Subtype.val hab) hZne | exact absurd (congr_arg Subtype.val hab) hZne.symm,
           fun ⟨x, hx⟩ => by
             rw [hZ_eq] at hx; rcases hx with rfl | rfl
             · exact ⟨0, by simp⟩
             · exact ⟨1, by simp⟩⟩
      rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine ⟨hZcard, Or.inr ⟨e.symm sSD, e.symm r4SD, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro hmem; have h1 : sSD ∈ Subgroup.center (SemidihedralGroup n hn4) := by
        rw [Subgroup.mem_center_iff]; intro y; obtain ⟨u, rfl⟩ := e.surjective y
        rw [← e.apply_symm_apply sSD, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hmem u]
      rw [hZ_eq] at h1; rcases h1 with h | h <;>
        exact one_ne_zero (Multiplicative.ofAdd.injective (congr_arg SemidirectProduct.right h))
    · intro hmem; have h1 : r4SD ∈ Subgroup.center (SemidihedralGroup n hn4) := by
        rw [Subgroup.mem_center_iff]; intro y; obtain ⟨u, rfl⟩ := e.surjective y
        rw [← e.apply_symm_apply r4SD, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hmem u]
      rw [hZ_eq] at h1
      rcases h1 with h | h
      · have hv := congr_arg (fun u : SemidihedralGroup n hn4 => (Multiplicative.toAdd u.left).val) h
        simp only [r4SD, SemidirectProduct.one_left, toAdd_ofAdd, toAdd_one] at hv
        rw [show (2 ^ (n - 3) : ZMod m) = ((2 ^ (n - 3) : ℕ) : ZMod m) by push_cast; rfl,
          ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)), ZMod.val_zero] at hv
        have : 0 < 2 ^ (n - 3) := pow_pos (by decide) _; omega
      · have hv := congr_arg (fun u : SemidihedralGroup n hn4 => (Multiplicative.toAdd u.left).val) h
        simp only [r4SD, zSD, toAdd_ofAdd] at hv
        rw [show (2 ^ (n - 3) : ZMod m) = ((2 ^ (n - 3) : ℕ) : ZMod m) by push_cast; rfl,
          show (2 ^ (n - 2) : ZMod m) = ((2 ^ (n - 2) : ℕ) : ZMod m) by push_cast; rfl,
          ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)),
          ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at hv
        have : 2 ^ (n - 3) < 2 ^ (n - 2) := Nat.pow_lt_pow_right (by decide) (by omega); omega
    · apply e.injective; rw [map_pow, map_one, e.apply_symm_apply, sq]; ext
      · simp [sSD]
      · simp [sSD, show (1 : ZMod 2) + 1 = 0 from rfl]
    · have hsq : r4SD ^ 2 = zSD := by
        rw [sq]; ext
        · change Multiplicative.ofAdd ((2 ^ (n - 3) : ZMod m) + (2 ^ (n - 3) : ZMod m)) = Multiplicative.ofAdd (2 ^ (n - 2) : ZMod m)
          congr 1; rw [← two_mul, show (2 : ZMod m) * (2 ^ (n - 3) : ZMod m) = ((2 * 2 ^ (n - 3) : ℕ) : ZMod m) by push_cast; rfl,
            ← pow_succ', show n - 3 + 1 = n - 2 by omega]; push_cast; rfl
        · simp [r4SD, zSD]
      rw [Subgroup.mem_center_iff]; intro g; apply e.injective
      rw [map_mul, map_mul, map_pow, e.apply_symm_apply, hsq]
      exact Subgroup.mem_center_iff.mp (hZ_eq.symm ▸ Or.inr rfl) (e g)
    · intro h1; apply hZne
      have hsq : r4SD ^ 2 = zSD := by
        rw [sq]; ext
        · change Multiplicative.ofAdd ((2 ^ (n - 3) : ZMod m) + (2 ^ (n - 3) : ZMod m)) = Multiplicative.ofAdd (2 ^ (n - 2) : ZMod m)
          congr 1; rw [← two_mul, show (2 : ZMod m) * (2 ^ (n - 3) : ZMod m) = ((2 * 2 ^ (n - 3) : ℕ) : ZMod m) by push_cast; rfl,
            ← pow_succ', show n - 3 + 1 = n - 2 by omega]; push_cast; rfl
        · simp [r4SD, zSD]
      have := congr_arg e h1; rw [map_pow, map_one, e.apply_symm_apply, hsq] at this; exact this

set_option maxHeartbeats 1200000 in
/-- **Unique Perfect Central Cover of `PSL_2(p)` (`p ≥ 5` prime)** (CFSG-free):
if `D` is a finite perfect group with a nontrivial central cyclic `2`-subgroup `Z ≤ Z(D)`
and `D ⧸ Z ≃* PSL(2, ZMod p)`, then `|Z| = 2` and `D ≃* SL(2, ZMod p)`. -/
theorem perfect_central_cover_PSL2_prime (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (D : Type*) [Group D] [Finite D] (hPerf : commutator D = ⊤)
    (Z : Subgroup D) [Z.Normal] (hZ_cent : Z ≤ Subgroup.center D)
    (hZ_p2 : IsPGroup 2 Z) (hZ_ne : Z ≠ ⊥)
    (eQ : (D ⧸ Z) ≃* PSL(2, ZMod p)) :
    Nat.card Z = 2 ∧ Nonempty (D ≃* SL(2, ZMod p)) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Step 1: Let P ∈ Syl_2(D). By transfer, Z ≤ P' and P / Z ≃* Sylow 2 (PSL(2, ZMod p)).
  -- Since Sylow 2 of PSL(2, ZMod p) is C_2^2 or D_{2^m}, |P / P'| = 4!
  -- By Taussky's theorem, P ∈ {D_{2^n}, Q_{2^n}, SD_{2^n}}, so |Z(P)| = 2 ⇒ |Z| = 2,
  -- AND since all involutions of PSL(2, ZMod p) are conjugate, P MUST be Q_{2^n} (unique involution z0)!
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 D))
  have hZ_in_P' := central_pgroup_le_sylow_commutator hPerf Z hZ_cent hZ_p2 P
  have hZ_le_P : Z ≤ (P : Subgroup D) := fun z hz => (hZ_in_P' z hz).1
  let Z_in_P : Subgroup P := Z.subgroupOf (P : Subgroup D)
  haveI : Z_in_P.Normal := Subgroup.normal_subgroupOf
  have hZ_le_commP : Z_in_P ≤ commutator P := fun x hx => (hZ_in_P' x.1 hx).2
  let π : D →* PSL(2, ZMod p) := eQ.toMonoidHom.comp (QuotientGroup.mk' Z)
  have hπ_surj : Function.Surjective π := eQ.surjective.comp (QuotientGroup.mk'_surjective Z)
  have hπ_ker : π.ker = Z := by
    ext x; simp only [π, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      QuotientGroup.mk'_apply, map_eq_one_iff eQ eQ.injective, QuotientGroup.eq_one_iff]
  -- Image of P under π is a Sylow 2-subgroup of PSL(2, ZMod p)!
  have hP_img_card : Nat.card ((P : Subgroup D).map π) = pPart 2 (Nat.card (PSL(2, ZMod p))) := by
    let φP : P →* PSL(2, ZMod p) := π.comp (P : Subgroup D).subtype
    have hkerP : φP.ker = Z_in_P := by
      ext x; change π x.1 = 1 ↔ x.1 ∈ Z; rw [← MonoidHom.mem_ker, hπ_ker]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φP.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φP).toEquiv, hkerP] at h1
    have hZ_eq : Nat.card Z_in_P = Nat.card Z := Nat.card_congr (Equiv.mk (fun x => ⟨x.1.1, x.2⟩)
      (fun x => ⟨⟨x.1, hZ_le_P x.2⟩, x.2⟩) (fun _ => rfl) (fun _ => rfl))
    have hP_card : Nat.card P = pPart 2 (Nat.card D) := P.card_eq_multiplicity
    have hD_card : Nat.card D = Nat.card (PSL(2, ZMod p)) * Nat.card Z := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rwa [Nat.card_congr eQ.toEquiv] at this
    obtain ⟨k, hk⟩ := hZ_p2.exists_card_eq
    have hP_eq : Nat.card P = pPart 2 (Nat.card (PSL(2, ZMod p))) * Nat.card Z := by
      rw [hP_card, hD_card, hk]; unfold pPart
      rw [Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero k (by decide)), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, pow_add]
    have hrange_eq : φP.range = (P : Subgroup D).map π := by
      ext y; simp [φP, MonoidHom.mem_range, Subgroup.mem_map]
    rw [hZ_eq, hrange_eq] at h1
    have hpos : 0 < Nat.card Z := Nat.card_pos
    nlinarith
  have hP_img_p2 : IsPGroup 2 ((P : Subgroup D).map π) :=
    P.isPGroup'.map π
  let PQ : Sylow 2 (PSL(2, ZMod p)) :=
    let Q := hP_img_p2.exists_le_sylow.choose
    have hle : (P : Subgroup D).map π ≤ (Q : Subgroup (PSL(2, ZMod p))) := hP_img_p2.exists_le_sylow.choose_spec
    have heq : (Q : Subgroup (PSL(2, ZMod p))) = (P : Subgroup D).map π :=
      (Subgroup.eq_of_le_of_card_ge hle (by
        have h1 := Q.card_eq_multiplicity; change Nat.card Q = pPart 2 (Nat.card (PSL(2, ZMod p))) at h1
        rw [h1, hP_img_card])).symm
    { toSubgroup := (P : Subgroup D).map π, isPGroup' := hP_img_p2,
      is_maximal' := fun {R} hRp hR => by rw [← heq] at hR ⊢; exact Q.is_maximal' hRp hR }
  let ePQ : (P ⧸ Z_in_P) ≃* PQ := by
    let φP : P →* PQ :=
      { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun _ _ => Subtype.ext (map_mul π _ _) }
    have hsurj : Function.Surjective φP := by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have hker : φP.ker = Z_in_P := by
      ext x; change (⟨π x.1, _⟩ : PQ) = 1 ↔ x.1 ∈ Z
      rw [Subtype.ext_iff, OneMemClass.coe_one, ← MonoidHom.mem_ker, hπ_ker]
    exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective φP hsurj)
  -- Determine abelianization of PQ: |PQ / PQ'| = 4!
  have hPQ_ab4 : Nat.card (PQ ⧸ commutator PQ) = 4 := by
    have htab := (pgl2_and_psl2_sylow2_in_table (ZMod p) h2ne0).2 PQ
    -- Exclude cyclic (since PSL_2(p) has C_2^2!) and C_2^f for f ≥ 3 (by psl2_no_elem_ab_8)!
    rcases htab with hcyc | ⟨⟨e2⟩, _⟩ | ⟨f, hf, ⟨ef⟩, _⟩ | ⟨_, hMax⟩ | ⟨_, hne2, _⟩
    · exfalso
      -- Construct explicit V_4 = {1, mk W, mk V, mk(V*W)} ≤ PSL(2, ZMod p) using a^2 + b^2 = -1!
      obtain ⟨a, b, hab⟩ := zmod_exists_sum_two_sq p hp2 (-1)
      let W : SL(2, ZMod p) := ⟨Matrix.of ![![0, 1], ![-1, 0]], by rw [Matrix.det_fin_two]; simp⟩
      let V : SL(2, ZMod p) := ⟨Matrix.of ![![a, b], ![b, -a]], by
        rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]; linear_combination -hab⟩
      let w : PSL(2, ZMod p) := QuotientGroup.mk W
      let v : PSL(2, ZMod p) := QuotientGroup.mk V
      have hcent_m1 : (-1 : SL(2, ZMod p)) ∈ Subgroup.center (SL(2, ZMod p)) :=
        Subgroup.mem_center_iff.mpr fun X => Subtype.ext (by change X.1 * (-1) = (-1) * X.1; simp)
      have hW2 : W * W = -1 := Subtype.ext (by
        change W.1 * W.1 = -1; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp [W, Matrix.mul_apply, Fin.sum_univ_two])
      have hV2 : V * V = -1 := Subtype.ext (by
        change V.1 * V.1 = -1; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination hab | ring)
      have hVW : V * W = (-1 : SL(2, ZMod p)) * (W * V) := Subtype.ext (by
        change V.1 * W.1 = (-1) * (W.1 * V.1); ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp [V, W, Matrix.mul_apply, Fin.sum_univ_two])
      have hw2 : w * w = 1 := by
        change QuotientGroup.mk (W * W) = 1; rw [hW2]; exact (QuotientGroup.eq_one_iff _).mpr hcent_m1
      have hv2 : v * v = 1 := by
        change QuotientGroup.mk (V * V) = 1; rw [hV2]; exact (QuotientGroup.eq_one_iff _).mpr hcent_m1
      have hvw : v * w = w * v := by
        change QuotientGroup.mk (V * W) = QuotientGroup.mk (W * V)
        rw [hVW, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hcent_m1, one_mul]
      have hZ_pm_sl : ∀ M ∈ Subgroup.center (SL(2, ZMod p)), M.1 0 1 = 0 ∧ M.1 1 0 = 0 ∧ M.1 0 0 = M.1 1 1 := fun M hM => by
        have hc := Subgroup.mem_center_iff.mp hM
        let E01 : SL(2, ZMod p) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
        let E10 : SL(2, ZMod p) := ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; simp⟩
        have h1 : E01.1 * M.1 = M.1 * E01.1 := congr_arg Subtype.val (hc E01)
        have h2 : E10.1 * M.1 = M.1 * E10.1 := congr_arg Subtype.val (hc E10)
        have h10 : M.1 1 0 = 0 := by have := congr_fun (congr_fun h1 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
        have h01 : M.1 0 1 = 0 := by have := congr_fun (congr_fun h2 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
        have hd : M.1 0 0 = M.1 1 1 := by have := congr_fun (congr_fun h1 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; linear_combination -this
        exact ⟨h01, h10, hd⟩
      have hw1 : w ≠ 1 := fun h => by
        have := (hZ_pm_sl W ((QuotientGroup.eq_one_iff W).mp h)).1; simp [W] at this
      have hv1 : v ≠ 1 := fun h => by
        have ⟨h01, _, hd⟩ := hZ_pm_sl V ((QuotientGroup.eq_one_iff V).mp h)
        simp only [V, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at h01 hd
        have ha0 : a = 0 := (mul_eq_zero.mp (show (2 : ZMod p) * a = 0 by linear_combination hd)).resolve_left h2ne0
        rw [ha0, h01] at hab; simp at hab
      have hvw_ne : v ≠ w := fun h => by
        have hmem : V * W⁻¹ ∈ Subgroup.center (SL(2, ZMod p)) := (QuotientGroup.eq_one_iff _).mp (by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]; exact mul_inv_eq_one.mpr h)
        have hWinv : W⁻¹ = -W := inv_eq_of_mul_eq_one_left (Subtype.ext (by
          change (-W.1) * W.1 = 1; rw [Matrix.neg_mul, show W.1 * W.1 = -1 from congr_arg Subtype.val hW2, neg_neg]))
        rw [hWinv] at hmem
        have ⟨h01, h10, hd⟩ := hZ_pm_sl (V * -W) hmem
        have hmul : (V * -W).1 = V.1 * (-W.1) := rfl
        rw [hmul] at h01 h10 hd
        simp [V, W, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 hd
        have ha0 : a = 0 := h01
        have hb0 : b = 0 := (mul_eq_zero.mp (show (2 : ZMod p) * b = 0 by linear_combination hd)).resolve_left h2ne0
        rw [ha0, hb0] at hab; simp at hab
      have hw_vw : w * (v * w) = v := by rw [hvw, ← mul_assoc, hw2, one_mul]
      have hv_vw : v * (v * w) = w := by rw [← mul_assoc, hv2, one_mul]
      have hvw_w : (v * w) * w = v := by rw [mul_assoc, hw2, mul_one]
      have hvw_v : (v * w) * v = w := by rw [hvw, mul_assoc, hv2, mul_one]
      have hvw_sq : (v * w) * (v * w) = 1 := by rw [← mul_assoc, hvw_v, hw2]
      let K : Subgroup (PSL(2, ZMod p)) :=
        { carrier := {1, w, v, v * w}
          one_mem' := Or.inl rfl
          mul_mem' := by
            rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mul_one, one_mul,
                hw2, hv2, hw_vw, hv_vw, hvw_w, hvw_v, hvw_sq, ← hvw, true_or, or_true]
          inv_mem' := by
            rintro x (rfl | rfl | rfl | rfl)
            · exact Or.inl inv_one
            · rw [inv_eq_of_mul_eq_one_left hw2]; exact Or.inr (Or.inl rfl)
            · rw [inv_eq_of_mul_eq_one_left hv2]; exact Or.inr (Or.inr (Or.inl rfl))
            · rw [inv_eq_of_mul_eq_one_left hvw_sq]; exact Or.inr (Or.inr (Or.inr rfl)) }
      have hvw1 : v * w ≠ 1 := fun h => hvw_ne (by calc v = (v * w) * w := hvw_w.symm
        _ = w := by rw [h, one_mul])
      have hvw_ne_w : v * w ≠ w := fun h => hv1 (by calc v = (v * w) * w := hvw_w.symm
        _ = w * w := by rw [h]
        _ = 1 := hw2)
      have hvw_ne_v : v * w ≠ v := fun h => hw1 (by calc w = v * (v * w) := hv_vw.symm
        _ = v * v := by rw [h]
        _ = 1 := hv2)
      have hK_card : Nat.card K = 4 := by
        let f : Fin 4 ≃ K := Equiv.ofBijective
          (fun i => match i.val with
            | 0 => ⟨1, Or.inl rfl⟩ | 1 => ⟨w, Or.inr (Or.inl rfl)⟩
            | 2 => ⟨v, Or.inr (Or.inr (Or.inl rfl))⟩ | _ => ⟨v * w, Or.inr (Or.inr (Or.inr rfl))⟩)
          ⟨fun i j hij => by
            fin_cases i <;> fin_cases j <;>
              (try rfl) <;>
              simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
                show (3 : Fin 4).val = 3 from rfl] at hij <;>
              replace hij := congr_arg Subtype.val hij <;> dsimp only at hij <;>
              first | exact absurd hij hw1 | exact absurd hij hw1.symm | exact absurd hij hv1 | exact absurd hij hv1.symm
                    | exact absurd hij hvw1 | exact absurd hij hvw1.symm | exact absurd hij hvw_ne | exact absurd hij hvw_ne.symm
                    | exact absurd hij hvw_ne_w | exact absurd hij hvw_ne_w.symm | exact absurd hij hvw_ne_v | exact absurd hij hvw_ne_v.symm,
           by rintro ⟨x, rfl | rfl | rfl | rfl⟩
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩⟩
        rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hK_p2 : IsPGroup 2 K := IsPGroup.of_card (n := 2) hK_card
      obtain ⟨Q2, hKQ2⟩ := hK_p2.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (PSL(2, ZMod p)) Q2 PQ
      haveI : IsCyclic PQ := hcyc
      have hK_cyc : IsCyclic K := by
        let φ : K →* PQ :=
          { toFun := fun x => ⟨g * x.1 * g⁻¹, by
              rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
              simpa [mul_assoc] using hKQ2 x.2⟩
            map_one' := Subtype.ext (by change g * (1 : PSL(2, ZMod p)) * g⁻¹ = 1; group)
            map_mul' := fun x y => Subtype.ext (by change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group) }
        exact isCyclic_of_injective_hom_c hcyc φ (fun x y h => Subtype.ext (by
          have h1 : g * x.1 * g⁻¹ = g * y.1 * g⁻¹ := congr_arg Subtype.val h
          calc x.1 = g⁻¹ * (g * x.1 * g⁻¹) * g := by group
            _ = g⁻¹ * (g * y.1 * g⁻¹) * g := by rw [h1]
            _ = y.1 := by group))
      obtain ⟨gen, hgen⟩ := hK_cyc.exists_generator
      have hgen2 : gen ^ 2 = 1 := by
        rcases gen.2 with h | h | h | h
        · exact Subtype.ext (by change gen.1 ^ 2 = 1; rw [h, one_pow])
        · exact Subtype.ext (by change gen.1 ^ 2 = 1; rw [h, sq, hw2])
        · exact Subtype.ext (by change gen.1 ^ 2 = 1; rw [h, sq, hv2])
        · exact Subtype.ext (by
            change gen.1 ^ 2 = 1; rw [h, sq]
            calc v * w * (v * w) = v * (w * v) * w := by group
              _ = v * (v * w) * w := by rw [← hvw]
              _ = (v * v) * (w * w) := by group
              _ = 1 := by rw [hv2, hw2, mul_one])
      have hord_le : orderOf gen ≤ 2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hgen2)
      have hord_eq : orderOf gen = Nat.card K := by
        rw [← Nat.card_zpowers, show Subgroup.zpowers gen = ⊤ from eq_top_iff.mpr fun x _ => hgen x,
          Nat.card_congr Subgroup.topEquiv.toEquiv]
      omega
    · -- PQ ≃* C_2^2 (abelian of order 4): commutator = ⊥, |PQ / PQ'| = 4!
      have hcomm_bot : commutator PQ = ⊥ := by
        rw [eq_bot_iff]; exact Subgroup.commutator_le.mpr fun a _ b _ => by
          rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
          exact e2.injective (by rw [map_mul, map_mul, mul_comm])
      rw [Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hcomm_bot |>.trans QuotientGroup.quotientBot).toEquiv,
        Nat.card_congr e2.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]; norm_num
    · -- PQ ≃* C_2^f (f ≥ 2): by psl2_no_elem_ab_8, f < 3, so f = 2!
      have hf2 : f = 2 := by
        by_contra hne; have hf3 : 3 ≤ f := by omega
        exact psl2_no_elem_ab_8 p hp2 (PQ : Subgroup (PSL(2, ZMod p))) f hf3 ef
      subst hf2
      have hcomm_bot : commutator PQ = ⊥ := by
        rw [eq_bot_iff]; exact Subgroup.commutator_le.mpr fun a _ b _ => by
          rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
          exact ef.injective (by rw [map_mul, map_mul, mul_comm])
      rw [Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hcomm_bot |>.trans QuotientGroup.quotientBot).toEquiv,
        Nat.card_congr ef.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]; norm_num
    · -- PQ is D_{2^n}, Q_{2^n}, or SD_{2^n}: abelianization has order 4!
      have hab_eq : ∀ {A B : Type} [Group A] [Group B], (A ≃* B) →
          Nat.card (A ⧸ commutator A) = Nat.card (B ⧸ commutator B) := by
        intro A B _ _ e
        let φ : A →* (B ⧸ commutator B) := (QuotientGroup.mk' (commutator B)).comp e.toMonoidHom
        have hsurj : Function.Surjective φ := (QuotientGroup.mk'_surjective _).comp e.surjective
        have hker : φ.ker = commutator A := by
          ext x; simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          constructor
          · intro hx
            have h1 : (commutator B).comap e.toMonoidHom = commutator A := by
              apply le_antisymm
              · intro y hy; rw [Subgroup.mem_comap] at hy
                have h2 : e y ∈ (commutator A).map e.toMonoidHom := by
                  have hsub : commutator B ≤ (commutator A).map e.toMonoidHom :=
                    Subgroup.commutator_le.mpr fun u _ v _ => by
                      obtain ⟨a, rfl⟩ := e.surjective u; obtain ⟨b, rfl⟩ := e.surjective v
                      exact ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b), by
                        simp only [MulEquiv.coe_toMonoidHom, commutatorElement_def, map_mul, map_inv]⟩
                  exact hsub hy
                rcases h2 with ⟨z, hz, hze⟩; exact (e.injective hze) ▸ hz
              · exact Subgroup.commutator_le.mpr fun a _ b _ => by
                  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
                  have : e ⁅a, b⁆ = ⁅e a, e b⁆ := by simp only [commutatorElement_def, map_mul, map_inv]
                  rw [this]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
            exact h1 ▸ hx
          · intro hx
            have hsub : commutator A ≤ (commutator B).comap e.toMonoidHom :=
              Subgroup.commutator_le.mpr fun a _ b _ => by
                rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
                have : e ⁅a, b⁆ = ⁅e a, e b⁆ := by simp only [commutatorElement_def, map_mul, map_inv]
                rw [this]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
            exact hsub hx
        exact Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hker.symm |>.trans
          (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)).toEquiv
      -- Compute |X / X'| = 4 for D_{2^n}, Q_{2^n}, SD_{2^n} via surjective hom onto ZMod 2 × ZMod 2!
      have hab_four_of_hom : ∀ {X : Type} [Group X] [Finite X]
          (φ : X →* Multiplicative (ZMod 2 × ZMod 2)),
          Function.Surjective φ → φ.ker ≤ commutator X → Nat.card (X ⧸ commutator X) = 4 := by
        intro X _ _ φ hsurj hker_le
        have hker : φ.ker = commutator X := le_antisymm hker_le (Subgroup.commutator_le.mpr fun a _ b _ => by
          rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
            mul_comm (φ a) (φ b)]; group)
        rw [Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hker.symm |>.trans
          (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)).toEquiv, Nat.card_congr Multiplicative.toAdd,
          Nat.card_prod, Nat.card_zmod]
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      rcases hMax with ⟨n, hn3, ⟨eD⟩⟩ | ⟨n, hn3, ⟨eQ'⟩⟩ | ⟨n, hn4, ⟨eS⟩⟩
      · rw [hab_eq eD]; set m := 2 ^ (n - 1)
        have h2m : 2 ∣ m := dvd_pow_self 2 (by omega)
        haveI : NeZero m := ⟨pow_ne_zero _ (by decide)⟩
        have hm2 : 2 ≤ m := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
        haveI : Fact (1 < m) := ⟨by omega⟩
        have hmod2 : ∀ x y : ZMod m, ((x + y).val : ZMod 2) = (x.val : ZMod 2) + (y.val : ZMod 2) := fun x y => by
          rw [ZMod.val_add, ← Nat.cast_add]; apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]
          exact Nat.mod_mod_of_dvd _ h2m
        have hsub2 : ∀ x y : ZMod m, ((x - y).val : ZMod 2) = (x.val : ZMod 2) + (y.val : ZMod 2) := fun x y => by
          have h1 := hmod2 (x - y) y; rw [sub_add_cancel] at h1
          have h2z : (2 : ZMod 2) = 0 := rfl; linear_combination -h1 - (y.val : ZMod 2) * h2z
        let φ : DihedralGroup m →* Multiplicative (ZMod 2 × ZMod 2) :=
          { toFun := fun g => match g with
              | DihedralGroup.r i => Multiplicative.ofAdd ((i.val : ZMod 2), 0)
              | DihedralGroup.sr i => Multiplicative.ofAdd ((i.val : ZMod 2), 1)
            map_one' := by change Multiplicative.ofAdd (((0 : ZMod m).val : ZMod 2), 0) = 1; simp [ZMod.val_zero]
            map_mul' := fun a b => by
              cases a with
              | r i => cases b with
                | r j => change Multiplicative.ofAdd (((i + j).val : ZMod 2), 0) = _; apply Multiplicative.toAdd.injective; ext <;> simp [hmod2]
                | sr j => change Multiplicative.ofAdd (((j - i).val : ZMod 2), 1) = _; apply Multiplicative.toAdd.injective; ext <;> simp [hsub2, add_comm]
              | sr i => cases b with
                | r j => change Multiplicative.ofAdd (((i + j).val : ZMod 2), 1) = _; apply Multiplicative.toAdd.injective; ext <;> simp [hmod2]
                | sr j => change Multiplicative.ofAdd (((j - i).val : ZMod 2), 0) = _; apply Multiplicative.toAdd.injective; ext <;> simp [hsub2, add_comm, h11] }
        refine hab_four_of_hom φ (fun v => ?_) (fun g hg => ?_)
        · rcases hz2 (Multiplicative.toAdd v).1 with h1 | h1 <;>
            rcases hz2 (Multiplicative.toAdd v).2 with h2 | h2
          · exact ⟨DihedralGroup.r 0, Multiplicative.toAdd.injective (by ext <;> simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, h1, h2, ZMod.val_zero, Nat.cast_zero])⟩
          · exact ⟨DihedralGroup.sr 0, Multiplicative.toAdd.injective (by ext <;> simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, h1, h2, ZMod.val_zero, Nat.cast_zero])⟩
          · exact ⟨DihedralGroup.r 1, Multiplicative.toAdd.injective (by ext <;> simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, h1, h2, ZMod.val_one, Nat.cast_one])⟩
          · exact ⟨DihedralGroup.sr 1, Multiplicative.toAdd.injective (by ext <;> simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, h1, h2, ZMod.val_one, Nat.cast_one])⟩
        · cases g with
          | r i =>
            have hev : (i.val : ZMod 2) = 0 := congr_arg Prod.fst (Multiplicative.ofAdd.injective hg)
            rcases (ZMod.natCast_eq_zero_iff _ _).mp hev with ⟨k, hk⟩
            have heq : DihedralGroup.r i = ⁅DihedralGroup.sr (0 : ZMod m), DihedralGroup.r (-(k : ZMod m))⁆ := by
              rw [commutatorElement_def]
              have hinv_sr : (DihedralGroup.sr (0 : ZMod m))⁻¹ = DihedralGroup.sr 0 :=
                inv_eq_of_mul_eq_one_left (by simp [DihedralGroup.sr_mul_sr])
              have hinv_r : (DihedralGroup.r (-(k : ZMod m)))⁻¹ = DihedralGroup.r (k : ZMod m) :=
                inv_eq_of_mul_eq_one_left (by simp [DihedralGroup.r_mul_r])
              rw [hinv_sr, hinv_r, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r]
              congr 1; rw [zero_add, zero_sub, neg_neg, ← two_mul, show (2 : ZMod m) * (k : ZMod m) = ((2 * k : ℕ) : ZMod m) by push_cast; rfl,
                ← hk, ZMod.natCast_zmod_val]
            rw [heq]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
          | sr i => exfalso; exact one_ne_zero (congr_arg Prod.snd (Multiplicative.ofAdd.injective hg))
      · rw [hab_eq eQ']; set m := 2 ^ (n - 2)
        have h2m : 2 ∣ 2 * m := dvd_mul_right 2 m
        have hm2 : 2 ≤ m := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        haveI : NeZero (2 * m) := ⟨by omega⟩
        haveI : Fact (1 < 2 * m) := ⟨by omega⟩
        have hmod2 : ∀ x y : ZMod (2 * m), ((x + y).val : ZMod 2) = (x.val : ZMod 2) + (y.val : ZMod 2) := fun x y => by
          rw [ZMod.val_add, ← Nat.cast_add]; apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]
          exact Nat.mod_mod_of_dvd _ h2m
        have hsub2 : ∀ x y : ZMod (2 * m), ((x - y).val : ZMod 2) = (x.val : ZMod 2) + (y.val : ZMod 2) := fun x y => by
          have h1 := hmod2 (x - y) y; rw [sub_add_cancel] at h1
          have h2z : (2 : ZMod 2) = 0 := rfl; linear_combination -h1 - (y.val : ZMod 2) * h2z
        have hm_even : ((m : ZMod (2 * m)).val : ZMod 2) = 0 := by
          rw [ZMod.val_natCast_of_lt (by omega)]; exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self 2 (by omega))
        let φ : QuaternionGroup m →* Multiplicative (ZMod 2 × ZMod 2) :=
          { toFun := fun g => match g with
              | QuaternionGroup.a i => Multiplicative.ofAdd ((i.val : ZMod 2), 0)
              | QuaternionGroup.xa i => Multiplicative.ofAdd ((i.val : ZMod 2), 1)
            map_one' := by change Multiplicative.ofAdd (((0 : ZMod (2 * m)).val : ZMod 2), 0) = 1; simp [ZMod.val_zero]
            map_mul' := fun a b => by
              cases a with
              | a i => cases b with
                | a j => change Multiplicative.ofAdd (((i + j).val : ZMod 2), 0) = _; apply Multiplicative.toAdd.injective; ext <;> simp [hmod2]
                | xa j => change Multiplicative.ofAdd (((j - i).val : ZMod 2), 1) = _; apply Multiplicative.toAdd.injective; ext <;> simp [hsub2, add_comm]
              | xa i => cases b with
                | a j => change Multiplicative.ofAdd (((i + j).val : ZMod 2), 1) = _; apply Multiplicative.toAdd.injective; ext <;> simp [hmod2]
                | xa j => change Multiplicative.ofAdd (((((m : ZMod (2 * m)) + j) - i).val : ZMod 2), 0) = _
                          apply Multiplicative.toAdd.injective; ext
                          · simp only [toAdd_ofAdd, toAdd_mul, Prod.fst_add, hsub2, hmod2, hm_even, zero_add, add_comm]
                          · simp [h11] }
        refine hab_four_of_hom φ (fun v => ?_) (fun g hg => ?_)
        · rcases hz2 (Multiplicative.toAdd v).1 with h1 | h1 <;>
            rcases hz2 (Multiplicative.toAdd v).2 with h2 | h2
          · exact ⟨QuaternionGroup.a 0, Multiplicative.toAdd.injective (by ext <;> simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, h1, h2, ZMod.val_zero, Nat.cast_zero])⟩
          · exact ⟨QuaternionGroup.xa 0, Multiplicative.toAdd.injective (by ext <;> simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, h1, h2, ZMod.val_zero, Nat.cast_zero])⟩
          · exact ⟨QuaternionGroup.a 1, Multiplicative.toAdd.injective (by ext <;> simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, h1, h2, ZMod.val_one, Nat.cast_one])⟩
          · exact ⟨QuaternionGroup.xa 1, Multiplicative.toAdd.injective (by ext <;> simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, h1, h2, ZMod.val_one, Nat.cast_one])⟩
        · cases g with
          | a i =>
            have hev : (i.val : ZMod 2) = 0 := congr_arg Prod.fst (Multiplicative.ofAdd.injective hg)
            rcases (ZMod.natCast_eq_zero_iff _ _).mp hev with ⟨k, hk⟩
            have heq : QuaternionGroup.a i = ⁅QuaternionGroup.xa (0 : ZMod (2 * m)), QuaternionGroup.a (-(k : ZMod (2 * m)))⁆ := by
              rw [commutatorElement_def]
              have h2m0 : (2 : ZMod (2 * m)) * (m : ZMod (2 * m)) = 0 := by
                rw [show (2 : ZMod (2 * m)) * (m : ZMod (2 * m)) = ((2 * m : ℕ) : ZMod (2 * m)) by push_cast; rfl, ZMod.natCast_self]
              have hinv_xa : (QuaternionGroup.xa (0 : ZMod (2 * m)))⁻¹ = QuaternionGroup.xa (m : ZMod (2 * m)) :=
                inv_eq_of_mul_eq_one_left (by
                  rw [QuaternionGroup.xa_mul_xa]; change QuaternionGroup.a _ = QuaternionGroup.a 0; congr 1
                  ring)
              have hinv_a : (QuaternionGroup.a (-(k : ZMod (2 * m))))⁻¹ = QuaternionGroup.a (k : ZMod (2 * m)) :=
                inv_eq_of_mul_eq_one_left (by simp [QuaternionGroup.a_mul_a])
              rw [hinv_xa, hinv_a, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa, QuaternionGroup.a_mul_a]
              congr 1; rw [zero_add]
              have hk' : (2 : ZMod (2 * m)) * (k : ZMod (2 * m)) = i := by
                rw [show (2 : ZMod (2 * m)) * (k : ZMod (2 * m)) = ((2 * k : ℕ) : ZMod (2 * m)) by push_cast; rfl,
                  ← hk, ZMod.natCast_zmod_val]
              linear_combination -h2m0 - hk'
            rw [heq]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
          | xa i => exfalso; exact one_ne_zero (congr_arg Prod.snd (Multiplicative.ofAdd.injective hg))
      · rw [hab_eq eS]; set m := 2 ^ (n - 1)
        have h2m : 2 ∣ m := dvd_pow_self 2 (by omega)
        haveI : NeZero m := ⟨pow_ne_zero _ (by decide)⟩
        have hm8 : 8 ≤ m := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
        haveI : Fact (1 < m) := ⟨by omega⟩
        have hmod2 : ∀ x y : ZMod m, ((x + y).val : ZMod 2) = (x.val : ZMod 2) + (y.val : ZMod 2) := fun x y => by
          rw [ZMod.val_add, ← Nat.cast_add]; apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]
          exact Nat.mod_mod_of_dvd _ h2m
        have hmul2 : ∀ x y : ZMod m, ((x * y).val : ZMod 2) = (x.val : ZMod 2) * (y.val : ZMod 2) := fun x y => by
          rw [ZMod.val_mul, ← Nat.cast_mul]; apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]
          exact Nat.mod_mod_of_dvd _ h2m
        have hact_mod2 : ∀ (b : Multiplicative (ZMod 2)) (a : Multiplicative (ZMod m)),
            ((Multiplicative.toAdd ((sdAction n hn4 b) a)).val : ZMod 2) =
              ((Multiplicative.toAdd a).val : ZMod 2) := fun b a => by
          have hlt := ZMod.val_lt (Multiplicative.toAdd b)
          rcases (show (Multiplicative.toAdd b).val = 0 ∨ (Multiplicative.toAdd b).val = 1 by omega) with h0 | h1
          · have hb1 : b = 1 := Multiplicative.toAdd.injective (by rw [toAdd_one]; apply ZMod.val_injective; rw [ZMod.val_zero]; exact h0)
            rw [hb1, map_one, MulAut.one_apply]
          · have hb1 : b = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective (by
              rw [toAdd_ofAdd]; apply ZMod.val_injective; rw [ZMod.val_one]; exact h1)
            rw [hb1]
            have hact_eq : Multiplicative.toAdd ((sdAction n hn4 (Multiplicative.ofAdd (1 : ZMod 2))) a) =
                (2 ^ (n - 2) - 1 : ZMod m) * Multiplicative.toAdd a := by
              simp [sdAction, sdAuto, sdFactor, ZMod.val_one]
            rw [hact_eq, hmul2]
            have hodd : ((2 ^ (n - 2) - 1 : ZMod m).val : ZMod 2) = 1 := by
              have hge2 : 2 ≤ 2 ^ (n - 2) := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
              have hm_half : 2 * 2 ^ (n - 2) = m := by dsimp only [m]; rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
              have hcast : ((2 ^ (n - 2) - 1 : ℕ) : ZMod m) = (2 ^ (n - 2) - 1 : ZMod m) := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
              rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
              have h2d : 2 ∣ 2 ^ (n - 2) := dvd_pow_self 2 (by omega)
              rcases h2d with ⟨t, ht⟩
              rw [show 2 ^ (n - 2) - 1 = 2 * (t - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul,
                show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add, Nat.cast_one]
            rw [hodd, one_mul]
        let φ : SemidihedralGroup n hn4 →* Multiplicative (ZMod 2 × ZMod 2) :=
          { toFun := fun g => Multiplicative.ofAdd (((Multiplicative.toAdd g.left).val : ZMod 2), Multiplicative.toAdd g.right)
            map_one' := by change Multiplicative.ofAdd (((0 : ZMod m).val : ZMod 2), 0) = 1; simp [ZMod.val_zero]
            map_mul' := fun a b => by
              apply Multiplicative.toAdd.injective; ext
              · simp only [toAdd_ofAdd, toAdd_mul, Prod.fst_add, SemidirectProduct.mul_left, hmod2, hact_mod2]
              · simp }
        refine hab_four_of_hom φ (fun v => ?_) (fun g hg => ?_)
        · rcases hz2 (Multiplicative.toAdd v).1 with h1 | h1 <;>
            rcases hz2 (Multiplicative.toAdd v).2 with h2 | h2
          · exact ⟨⟨1, 1⟩, Multiplicative.toAdd.injective (by ext <;> simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one, h1, h2, ZMod.val_zero, Nat.cast_zero])⟩
          · exact ⟨⟨1, Multiplicative.ofAdd 1⟩, Multiplicative.toAdd.injective (by ext <;> simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one, h1, h2, ZMod.val_zero, Nat.cast_zero])⟩
          · exact ⟨⟨Multiplicative.ofAdd 1, 1⟩, Multiplicative.toAdd.injective (by ext <;> simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one, h1, h2, ZMod.val_one, Nat.cast_one])⟩
          · exact ⟨⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 1⟩, Multiplicative.toAdd.injective (by ext <;> simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one, h1, h2, ZMod.val_one, Nat.cast_one])⟩
        · have hgr : g.right = 1 := Multiplicative.toAdd.injective (by
            rw [toAdd_one]; exact congr_arg Prod.snd (Multiplicative.ofAdd.injective hg))
          have hev : ((Multiplicative.toAdd g.left).val : ZMod 2) = 0 := congr_arg Prod.fst (Multiplicative.ofAdd.injective hg)
          rcases (ZMod.natCast_eq_zero_iff _ _).mp hev with ⟨k, hk⟩
          have hodd_u : IsUnit ((2 ^ (n - 3) - 1 : ℕ) : ZMod m) := by
            rw [ZMod.isUnit_iff_coprime]; apply Nat.Coprime.pow_right
            rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
            have hge2 : 2 ≤ 2 ^ (n - 3) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
            rcases dvd_pow_self 2 (show n - 3 ≠ 0 by omega) with ⟨t, ht⟩; omega
          let j : ZMod m := (hodd_u.unit⁻¹ : (ZMod m)ˣ) * (k : ZMod m)
          have hj_eq : (2 ^ (n - 2) - 2 : ZMod m) * j = Multiplicative.toAdd g.left := by
            have hfac : (2 ^ (n - 2) - 2 : ZMod m) = 2 * ((2 ^ (n - 3) - 1 : ℕ) : ZMod m) := by
              have hge1 : 1 ≤ 2 ^ (n - 3) := Nat.one_le_pow _ _ (by decide)
              have h2p : (2 : ZMod m) ^ (n - 2) = 2 * (2 : ZMod m) ^ (n - 3) := by
                rw [← pow_succ', show n - 3 + 1 = n - 2 by omega]
              rw [Nat.cast_sub hge1]; push_cast; rw [h2p]; ring
            rw [hfac]; dsimp only [j]
            calc 2 * ((2 ^ (n - 3) - 1 : ℕ) : ZMod m) * (↑hodd_u.unit⁻¹ * (k : ZMod m))
                = 2 * (((2 ^ (n - 3) - 1 : ℕ) : ZMod m) * ↑hodd_u.unit⁻¹) * (k : ZMod m) := by ring
              _ = 2 * 1 * (k : ZMod m) := by rw [hodd_u.mul_val_inv]
              _ = ((2 * k : ℕ) : ZMod m) := by push_cast; ring
              _ = Multiplicative.toAdd g.left := by rw [← hk, ZMod.natCast_zmod_val]
          let s : SemidihedralGroup n hn4 := ⟨1, Multiplicative.ofAdd 1⟩
          let r : SemidihedralGroup n hn4 := ⟨Multiplicative.ofAdd j, 1⟩
          have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_left (by
            ext
            · simp [s]
            · apply Multiplicative.toAdd.injective; simp [s, h11])
          have hr_inv : r⁻¹ = ⟨Multiplicative.ofAdd (-j), 1⟩ := inv_eq_of_mul_eq_one_left (by
            ext
            · apply Multiplicative.toAdd.injective; simp [r]
            · simp [r])
          have heq : g = ⁅s, r⁆ := by
            rw [commutatorElement_def, hs_inv, hr_inv]; ext
            · have hsr : (s * r * s).right = 1 := by
                change Multiplicative.ofAdd (1 : ZMod 2) * 1 * Multiplicative.ofAdd 1 = 1
                rw [mul_one]; apply Multiplicative.toAdd.injective
                rw [toAdd_mul, toAdd_ofAdd, toAdd_one]; exact h11
              simp only [SemidirectProduct.mul_left, hsr, s, r, map_one,
                MulAut.one_apply, one_mul, mul_one,
                toAdd_mul, toAdd_one, toAdd_ofAdd, zero_add, add_zero]
              have hact : Multiplicative.toAdd ((sdAction n hn4 (Multiplicative.ofAdd 1)) (Multiplicative.ofAdd j)) =
                  (2 ^ (n - 2) - 1 : ZMod m) * j := by simp [sdAction, sdAuto, sdFactor, ZMod.val_one]
              rw [hact, ← hj_eq]; ring
            · rw [hgr]; simp [s, r, h11]
          rw [heq]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top s) (Subgroup.mem_top r)
    · exact absurd rfl hne2
  -- From Z_in_P ≤ commutator P and |PQ / PQ'| = 4, deduce |P / P'| = 4!
  have hP_ab4 : Nat.card (P ⧸ commutator P) = 4 := by
    let φ : P →* (PQ ⧸ commutator PQ) :=
      (QuotientGroup.mk' (commutator PQ)).comp (ePQ.toMonoidHom.comp (QuotientGroup.mk' Z_in_P))
    have hsurj : Function.Surjective φ :=
      (QuotientGroup.mk'_surjective _).comp (ePQ.surjective.comp (QuotientGroup.mk'_surjective _))
    have hker : φ.ker = commutator P := by
      apply le_antisymm
      · intro x hx
        have h1 : ePQ (QuotientGroup.mk x) ∈ commutator PQ := (QuotientGroup.eq_one_iff _).mp hx
        have hcomm_img : commutator PQ ≤ ((commutator P).map (ePQ.toMonoidHom.comp (QuotientGroup.mk' Z_in_P))) :=
          Subgroup.commutator_le.mpr fun u _ v _ => by
            obtain ⟨a, ha⟩ := (ePQ.surjective.comp (QuotientGroup.mk'_surjective Z_in_P)) u
            obtain ⟨b, hb⟩ := (ePQ.surjective.comp (QuotientGroup.mk'_surjective Z_in_P)) v
            refine ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b), ?_⟩
            simp only [commutatorElement_def, map_mul, map_inv]
            have ha' : (ePQ.toMonoidHom.comp (QuotientGroup.mk' Z_in_P)) a = u := ha
            have hb' : (ePQ.toMonoidHom.comp (QuotientGroup.mk' Z_in_P)) b = v := hb
            rw [ha', hb']
        rcases hcomm_img h1 with ⟨c, hc, hcx⟩
        have hdiff : c⁻¹ * x ∈ Z_in_P := QuotientGroup.eq.mp (ePQ.injective hcx)
        have : x = c * (c⁻¹ * x) := by group
        rw [this]; exact (commutator P).mul_mem hc (hZ_le_commP hdiff)
      · exact Subgroup.commutator_le.mpr fun a _ b _ => by
          rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
          have hcomm_ab : ∀ u v : PQ ⧸ commutator PQ, u * v = v * u := fun u v => by
            obtain ⟨u', rfl⟩ := QuotientGroup.mk_surjective u; obtain ⟨v', rfl⟩ := QuotientGroup.mk_surjective v
            rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
            have : (u' * v')⁻¹ * (v' * u') = ⁅v'⁻¹, u'⁻¹⁆ := by rw [commutatorElement_def]; group
            rw [this]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
          rw [hcomm_ab (φ a) (φ b)]; group
    rw [Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hker.symm |>.trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)).toEquiv, hPQ_ab4]
  -- Apply Taussky's theorem to P!
  have hP_nonab : ¬ IsMulCommutative P := fun hcomm => by
    have hbot : commutator P = ⊥ := eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun a _ b _ => by
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]; exact hcomm.is_comm.comm a b)
    apply hZ_ne; rw [eq_bot_iff]; intro z hz
    have h1 : (⟨z, hZ_le_P hz⟩ : P) ∈ commutator P := hZ_le_commP hz
    rw [hbot, Subgroup.mem_bot] at h1
    exact congr_arg Subtype.val h1
  have hP_max := taussky_theorem P.isPGroup' hP_nonab hP_ab4
  obtain ⟨hZP_card2, hP_inv_dich⟩ := maxClass2_center_card_and_involution hP_max
  -- Since ⊥ < Z_in_P ≤ Z(P) and |Z(P)| = 2, Z_in_P = Z(P) and |Z| = 2!
  have hZ_le_ZP : Z_in_P ≤ Subgroup.center P := fun z hz =>
    Subgroup.mem_center_iff.mpr fun g => Subtype.ext (Subgroup.mem_center_iff.mp (hZ_cent hz) g.1)
  have hZ_in_P_card : Nat.card Z_in_P = Nat.card Z := Nat.card_congr (Equiv.mk (fun x => ⟨x.1.1, x.2⟩)
    (fun x => ⟨⟨x.1, hZ_le_P x.2⟩, x.2⟩) (fun _ => rfl) (fun _ => rfl))
  have hZ_ge2 : 2 ≤ Nat.card Z := by
    have hnt : Nontrivial Z := by
      rw [Subgroup.nontrivial_iff_ne_bot]; exact hZ_ne
    exact Finite.one_lt_card_iff_nontrivial.mpr hnt
  have hZ_le2 : Nat.card Z ≤ 2 := by
    calc Nat.card Z = Nat.card Z_in_P := hZ_in_P_card.symm
      _ ≤ Nat.card (Subgroup.center P) := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hZ_le_ZP)
      _ = 2 := hZP_card2
  have hZ_card2 : Nat.card Z = 2 := by omega
  have hZ_eq_ZP : Z_in_P = Subgroup.center P :=
    Subgroup.eq_of_le_of_card_ge hZ_le_ZP (by rw [hZP_card2, hZ_in_P_card, hZ_card2])
  -- Since all involutions in PSL(2, ZMod p) are conjugate, P cannot have both order-2 and order-4 lifts!
  -- Hence EVERY element of D with d^2 = 1 lies in Z (unique involution z0)!
  have hP_uniq_inv : ∀ x : P, x ^ 2 = 1 → x ∈ Z_in_P := by
    rcases hP_inv_dich with hall | ⟨x, y, hxZ, hyZ, hx2, hy2Z, hy2_ne1⟩
    · intro x hx2; exact hZ_eq_ZP ▸ hall x hx2
    · exfalso
      rw [← hZ_eq_ZP] at hxZ hyZ hy2Z
      have hπx_ne1 : π x.1 ≠ 1 := fun h => hxZ (show x.1 ∈ Z from hπ_ker ▸ (MonoidHom.mem_ker.mpr h))
      have hπy_ne1 : π y.1 ≠ 1 := fun h => hyZ (show y.1 ∈ Z from hπ_ker ▸ (MonoidHom.mem_ker.mpr h))
      have hπx2 : (π x.1) ^ 2 = 1 := by rw [← map_pow, show x.1 ^ 2 = 1 from congr_arg Subtype.val hx2, map_one]
      have hπy2 : (π y.1) ^ 2 = 1 := by
        rw [← map_pow]; exact (MonoidHom.mem_ker.mp (hπ_ker.symm ▸ hy2Z))
      obtain ⟨g1, hg1⟩ := psl2_involution_conj_W p hp2 (π x.1) hπx2 hπx_ne1
      obtain ⟨g2, hg2⟩ := psl2_involution_conj_W p hp2 (π y.1) hπy2 hπy_ne1
      obtain ⟨d, hd⟩ := hπ_surj (g2 * g1⁻¹)
      have hconj_π : π (d * x.1 * d⁻¹) = π y.1 := by
        rw [map_mul, map_mul, map_inv, hd, ← hg1, ← hg2]; group
      have hdiff : y.1⁻¹ * (d * x.1 * d⁻¹) ∈ Z := hπ_ker ▸ (by rw [MonoidHom.mem_ker, map_mul, map_inv, hconj_π, inv_mul_cancel])
      set z := y.1⁻¹ * (d * x.1 * d⁻¹)
      have hz2 : z ^ 2 = 1 := by
        have h1 : (⟨z, hdiff⟩ : Z) ^ 2 = 1 := by
          let _ : Fintype Z := Fintype.ofFinite Z
          rw [← hZ_card2, Nat.card_eq_fintype_card]; exact pow_card_eq_one
        exact congr_arg Subtype.val h1
      have hdx_eq : d * x.1 * d⁻¹ = y.1 * z := by dsimp only [z]; group
      have hsq1 : (d * x.1 * d⁻¹) ^ 2 = 1 := by
        calc (d * x.1 * d⁻¹) ^ 2 = d * x.1 ^ 2 * d⁻¹ := by rw [sq, sq]; group
          _ = 1 := by rw [show x.1 ^ 2 = 1 from congr_arg Subtype.val hx2]; group
      rw [hdx_eq, sq] at hsq1
      have hsq2 : y.1 ^ 2 = 1 := by
        have hc := Subgroup.mem_center_iff.mp (hZ_cent hdiff) y.1
        calc y.1 ^ 2 = y.1 * y.1 * z ^ 2 := by rw [sq, hz2, mul_one]
          _ = y.1 * (y.1 * z) * z := by rw [sq]; group
          _ = y.1 * (z * y.1) * z := by rw [hc]
          _ = y.1 * z * (y.1 * z) := by group
          _ = 1 := hsq1
      exact hy2_ne1 (Subtype.ext hsq2)
  have hD_uniq_inv : ∀ d : D, d ^ 2 = 1 → d ∈ Z := fun d hd2 => by
    have hd_p2 : IsPGroup 2 (Subgroup.zpowers d) := by
      apply IsPGroup.of_card (n := if d = 1 then 0 else 1)
      rw [Nat.card_zpowers]; split_ifs with h1
      · rw [h1, orderOf_one, pow_zero]
      · rw [pow_one]; exact orderOf_eq_prime hd2 h1
    obtain ⟨Q, hQ⟩ := hd_p2.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq D Q P
    have hgdP : g * d * g⁻¹ ∈ (P : Subgroup D) := by
      rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simpa [mul_assoc] using hQ (Subgroup.mem_zpowers d)
    have hgd2 : (⟨g * d * g⁻¹, hgdP⟩ : P) ^ 2 = 1 := Subtype.ext (by
      change (g * d * g⁻¹) ^ 2 = 1
      calc (g * d * g⁻¹) ^ 2 = g * d ^ 2 * g⁻¹ := by rw [sq, sq]; group
        _ = 1 := by rw [hd2]; group)
    have hgdZ : g * d * g⁻¹ ∈ Z := hP_uniq_inv ⟨g * d * g⁻¹, hgdP⟩ hgd2
    have hZnorm : Z.Normal := inferInstance
    simpa [mul_assoc] using hZnorm.conj_mem (g * d * g⁻¹) hgdZ g⁻¹
  -- Name the unique involution z0 ∈ Z!
  haveI : Nontrivial Z := by rw [Subgroup.nontrivial_iff_ne_bot]; exact hZ_ne
  obtain ⟨z0_sub, hz0_ne1⟩ : ∃ z : Z, z ≠ 1 :=
    exists_ne (1 : Z)
  set z0 : D := z0_sub.1
  have hz0_inZ : z0 ∈ Z := z0_sub.2
  have hz0_ne : z0 ≠ 1 := fun h => hz0_ne1 (Subtype.ext h)
  have hz0_sq : z0 ^ 2 = 1 := by
    have : z0_sub ^ 2 = 1 := by
      let _ : Fintype Z := Fintype.ofFinite Z
      rw [← hZ_card2, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    exact congr_arg Subtype.val this
  have hZ_cases : ∀ z : D, z ∈ Z → z = 1 ∨ z = z0 := fun z hz => by
    have h1 : (⟨z, hz⟩ : Z) ∈ Subgroup.zpowers z0_sub := by
      have htop : Subgroup.zpowers z0_sub = ⊤ := Subgroup.eq_top_of_card_eq _ (by
        rw [Nat.card_zpowers, orderOf_eq_prime (Subtype.ext hz0_sq) hz0_ne1, hZ_card2])
      exact htop.symm ▸ trivial
    rcases h1 with ⟨k, hk⟩
    have hmod : z0_sub ^ k = z0_sub ^ (k % 2).toNat := by
      have h2 : z0_sub ^ ((k % 2).toNat : ℤ) = z0_sub ^ k := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]
        have hdiv := Int.emod_add_mul_ediv k 2
        have hz2z : z0_sub ^ (2 : ℤ) = 1 := by exact_mod_cast (Subtype.ext hz0_sq : z0_sub ^ 2 = 1)
        conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hz2z, one_zpow, mul_one]
      rw [zpow_natCast] at h2; exact h2.symm
    have hlt : (k % 2).toNat < 2 := by omega
    have hcases : (k % 2).toNat = 0 ∨ (k % 2).toNat = 1 := by omega
    rcases hcases with h0 | h1'
    · left; dsimp only at hk; rw [hmod, h0, pow_zero] at hk; exact (congr_arg Subtype.val hk).symm
    · right; dsimp only at hk; rw [hmod, h1', pow_one] at hk; exact (congr_arg Subtype.val hk).symm
  -- Step 2: Unique odd-order lifting from PSL(2, ZMod p) to D!
  have hlift_odd : ∀ (y : PSL(2, ZMod p)) (m : ℕ), Odd m → y ^ m = 1 →
      ∃! d : D, π d = y ∧ d ^ m = 1 := fun y m hm hym => by
    obtain ⟨d0, hd0⟩ := hπ_surj y
    have hd0mZ : d0 ^ m ∈ Z := hπ_ker ▸ (by rw [MonoidHom.mem_ker, map_pow, hd0, hym])
    have hd0_2m : (d0 ^ m) ^ 2 = 1 := by
      rcases hZ_cases _ hd0mZ with h1 | hz
      · rw [h1, one_pow]
      · rw [hz, hz0_sq]
    rcases hm with ⟨t, rfl⟩
    refine ⟨d0 ^ (2 * t + 2), ⟨by rw [map_pow, hd0, show 2 * t + 2 = (2 * t + 1) + 1 by omega, pow_succ, hym, one_mul],
      by rw [← pow_mul, mul_comm (2 * t + 2), pow_mul, show 2 * t + 2 = 2 * (t + 1) by omega, pow_mul, hd0_2m, one_pow]⟩, ?_⟩
    rintro d ⟨hd_π, hdm⟩
    have hdiff : (d0 ^ (2 * t + 2))⁻¹ * d ∈ Z := hπ_ker ▸ (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hd0, hd_π, show 2 * t + 2 = (2 * t + 1) + 1 by omega,
        pow_succ, hym, one_mul, inv_mul_cancel])
    set z := (d0 ^ (2 * t + 2))⁻¹ * d
    have hz_eq : d = d0 ^ (2 * t + 2) * z := by dsimp only [z]; group
    have hzm : z ^ (2 * t + 1) = 1 := by
      have hcomm : Commute (d0 ^ (2 * t + 2)) z := Subgroup.mem_center_iff.mp (hZ_cent hdiff) _
      have h1 : (d0 ^ (2 * t + 2) * z) ^ (2 * t + 1) = (d0 ^ (2 * t + 2)) ^ (2 * t + 1) * z ^ (2 * t + 1) :=
        hcomm.mul_pow _
      rw [← hz_eq, hdm, ← pow_mul, mul_comm (2 * t + 2), pow_mul, show 2 * t + 2 = 2 * (t + 1) by omega,
        pow_mul, hd0_2m, one_pow, one_mul] at h1
      exact h1.symm
    rcases hZ_cases z hdiff with h1 | hz
    · rw [hz_eq, h1, mul_one]
    · exfalso; rw [hz, pow_succ, pow_mul, hz0_sq, one_pow, one_mul] at hzm; exact hz0_ne hzm
  -- Construct unique order-p lifts `xp, xm : ZMod p → D` of E_+(c), E_-(c)!
  let ep_sl (c : ZMod p) : SL(2, ZMod p) := ⟨Matrix.of ![![1, c], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
  let em_sl (c : ZMod p) : SL(2, ZMod p) := ⟨Matrix.of ![![1, 0], ![c, 1]], by rw [Matrix.det_fin_two]; simp⟩
  let w_sl (u : (ZMod p)ˣ) : SL(2, ZMod p) := ⟨Matrix.of ![![0, (u : ZMod p)], ![-(u : ZMod p)⁻¹, 0]], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_sub, mul_neg, neg_neg, mul_inv_cancel₀ u.ne_zero]⟩
  let d_sl (u : (ZMod p)ˣ) : SL(2, ZMod p) := ⟨Matrix.diagonal ![(u : ZMod p), (u : ZMod p)⁻¹], by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact mul_inv_cancel₀ u.ne_zero⟩
  have hep_mul : ∀ a b : ZMod p, ep_sl a * ep_sl b = ep_sl (a + b) := fun a b => by
    apply Subtype.ext; simp only [sl2_val_mul_c]; ext i j
    rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
      simp [ep_sl, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hep_zero : ep_sl 0 = 1 := by
    apply Subtype.ext; ext i j
    rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [ep_sl]
  have hem_mul : ∀ a b : ZMod p, em_sl a * em_sl b = em_sl (a + b) := fun a b => by
    apply Subtype.ext; simp only [sl2_val_mul_c]; ext i j
    rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
      simp [em_sl, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hem_zero : em_sl 0 = 1 := by
    apply Subtype.ext; ext i j
    rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [em_sl]
  have hep_pow : ∀ (c : ZMod p) (n : ℕ), (ep_sl c) ^ n = ep_sl ((n : ZMod p) * c) := fun c n => by
    induction n with
    | zero => simp [hep_zero]
    | succ n ih => rw [pow_succ, ih, hep_mul]; congr 1; push_cast; ring
  have hem_pow : ∀ (c : ZMod p) (n : ℕ), (em_sl c) ^ n = em_sl ((n : ZMod p) * c) := fun c n => by
    induction n with
    | zero => simp [hem_zero]
    | succ n ih => rw [pow_succ, ih, hem_mul]; congr 1; push_cast; ring
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hex_xp : ∀ c : ZMod p, ∃! d : D, π d = QuotientGroup.mk (ep_sl c) ∧ d ^ p = 1 := fun c =>
    hlift_odd (QuotientGroup.mk (ep_sl c)) p hp_odd (by rw [← QuotientGroup.mk_pow, hep_pow, ZMod.natCast_self, zero_mul, hep_zero, QuotientGroup.mk_one])
  have hex_xm : ∀ c : ZMod p, ∃! d : D, π d = QuotientGroup.mk (em_sl c) ∧ d ^ p = 1 := fun c =>
    hlift_odd (QuotientGroup.mk (em_sl c)) p hp_odd (by rw [← QuotientGroup.mk_pow, hem_pow, ZMod.natCast_self, zero_mul, hem_zero, QuotientGroup.mk_one])
  let xp : ZMod p → D := fun c => (hex_xp c).choose
  let xm : ZMod p → D := fun c => (hex_xm c).choose
  have hxp_π : ∀ c, π (xp c) = QuotientGroup.mk (ep_sl c) := fun c => (hex_xp c).choose_spec.1.1
  have hxp_p : ∀ c, (xp c) ^ p = 1 := fun c => (hex_xp c).choose_spec.1.2
  have hxp_uniq : ∀ c d, π d = QuotientGroup.mk (ep_sl c) → d ^ p = 1 → d = xp c := fun c d h1 h2 =>
    (hex_xp c).choose_spec.2 d ⟨h1, h2⟩
  have hxm_π : ∀ c, π (xm c) = QuotientGroup.mk (em_sl c) := fun c => (hex_xm c).choose_spec.1.1
  have hxm_p : ∀ c, (xm c) ^ p = 1 := fun c => (hex_xm c).choose_spec.1.2
  have hxm_uniq : ∀ c d, π d = QuotientGroup.mk (em_sl c) → d ^ p = 1 → d = xm c := fun c d h1 h2 =>
    (hex_xm c).choose_spec.2 d ⟨h1, h2⟩
  have hxp_pow : ∀ n : ℕ, (xp 1) ^ n = xp (n : ZMod p) := fun n =>
    hxp_uniq (n : ZMod p) ((xp 1) ^ n) (by rw [map_pow, hxp_π, ← QuotientGroup.mk_pow, hep_pow, mul_one])
      (by rw [← pow_mul, mul_comm n p, pow_mul, hxp_p, one_pow])
  have hxm_pow : ∀ n : ℕ, (xm 1) ^ n = xm (n : ZMod p) := fun n =>
    hxm_uniq (n : ZMod p) ((xm 1) ^ n) (by rw [map_pow, hxm_π, ← QuotientGroup.mk_pow, hem_pow, mul_one])
      (by rw [← pow_mul, mul_comm n p, pow_mul, hxm_p, one_pow])
  have hxp_add : ∀ a b : ZMod p, xp a * xp b = xp (a + b) := fun a b => by
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← hxp_pow a.val, ← hxp_pow b.val, ← pow_add, hxp_pow, Nat.cast_add]
  have hxm_add : ∀ a b : ZMod p, xm a * xm b = xm (a + b) := fun a b => by
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← hxm_pow a.val, ← hxm_pow b.val, ← pow_add, hxm_pow, Nat.cast_add]
  have hxp_zero : xp 0 = 1 := (hxp_uniq 0 1 (by rw [map_one, hep_zero, QuotientGroup.mk_one]) (one_pow p)).symm
  have hxm_zero : xm 0 = 1 := (hxm_uniq 0 1 (by rw [map_one, hem_zero, QuotientGroup.mk_one]) (one_pow p)).symm
  -- Define `w u := xp u * xm (-u⁻¹) * xp u` in D!
  let w : (ZMod p)ˣ → D := fun u => xp (u : ZMod p) * xm (-(u : ZMod p)⁻¹) * xp (u : ZMod p)
  have hw_π : ∀ u : (ZMod p)ˣ, π (w u) = QuotientGroup.mk (w_sl u) := fun u => by
    dsimp only [w]; rw [map_mul, map_mul, hxp_π, hxm_π, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1; apply Subtype.ext; change (ep_sl u).1 * (em_sl (-(u : ZMod p)⁻¹)).1 * (ep_sl u).1 = (w_sl u).1; ext i j
    rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
      simp only [ep_sl, em_sl, w_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul,
        mul_inv_cancel₀ u.ne_zero, inv_mul_cancel₀ u.ne_zero] <;> ring
  have hw_sq : ∀ u : (ZMod p)ˣ, (w u) ^ 2 = z0 := fun u => by
    have hπ2 : π ((w u) ^ 2) = 1 := by
      rw [map_pow, hw_π, ← QuotientGroup.mk_pow]; apply (QuotientGroup.eq_one_iff _).mpr
      have h1 : w_sl u ^ 2 = -1 := by
        rw [sq]; apply Subtype.ext; change (w_sl u).1 * (w_sl u).1 = -1; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [w_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_mul, neg_zero,
            mul_inv_cancel₀ u.ne_zero, inv_mul_cancel₀ u.ne_zero, ↓reduceIte, zero_ne_one, one_ne_zero]
      rw [h1]; exact Subgroup.mem_center_iff.mpr fun X => Subtype.ext (by change X.1 * (-1) = (-1) * X.1; simp)
    have hmemZ : (w u) ^ 2 ∈ Z := hπ_ker ▸ hπ2
    rcases hZ_cases _ hmemZ with h1 | hz
    · exfalso
      have hwZ : w u ∈ Z := hD_uniq_inv (w u) h1
      have hπ1 : π (w u) = 1 := MonoidHom.mem_ker.mp (hπ_ker.symm ▸ hwZ)
      rw [hw_π] at hπ1
      have hcent := (QuotientGroup.eq_one_iff _).mp hπ1
      have hcomm : (ep_sl 1).1 * (w_sl u).1 = (w_sl u).1 * (ep_sl 1).1 :=
        congr_arg Subtype.val (Subgroup.mem_center_iff.mp hcent (ep_sl 1))
      have h00 := congr_fun (congr_fun hcomm 0) 0
      simp only [ep_sl, w_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h00
      exact inv_ne_zero u.ne_zero (by linear_combination -h00)
    · exact hz
  have hw_inv : ∀ u : (ZMod p)ˣ, (w u)⁻¹ = w (-u) := fun u => inv_eq_of_mul_eq_one_left (by
    dsimp only [w]
    have h1 : xp (-(u : ZMod p)) * xp (u : ZMod p) = 1 := by rw [hxp_add, neg_add_cancel, hxp_zero]
    have h2 : xm (u : ZMod p)⁻¹ * xm (-(u : ZMod p)⁻¹) = 1 := by rw [hxm_add, add_neg_cancel, hxm_zero]
    simp only [Units.val_neg, inv_neg, neg_neg]
    calc xp (-(u : ZMod p)) * xm (u : ZMod p)⁻¹ * xp (-(u : ZMod p)) * (xp (u : ZMod p) * xm (-(u : ZMod p)⁻¹) * xp (u : ZMod p))
        = xp (-(u : ZMod p)) * xm (u : ZMod p)⁻¹ * (xp (-(u : ZMod p)) * xp (u : ZMod p)) * xm (-(u : ZMod p)⁻¹) * xp (u : ZMod p) := by group
      _ = xp (-(u : ZMod p)) * (xm (u : ZMod p)⁻¹ * xm (-(u : ZMod p)⁻¹)) * xp (u : ZMod p) := by rw [h1, mul_one]; group
      _ = 1 := by rw [h2, mul_one, h1])
  have hw_conj_xp : ∀ (u : (ZMod p)ˣ) (c : ZMod p),
      w u * xp c * (w u)⁻¹ = xm (-((u : ZMod p)⁻¹) ^ 2 * c) := fun u c =>
    hxm_uniq _ _ (by
      rw [map_mul, map_mul, map_inv, hw_π, hxp_π, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1
      have hwi : (w_sl u)⁻¹ = w_sl (-u) := inv_eq_of_mul_eq_one_left (by
        apply Subtype.ext; change (w_sl (-u)).1 * (w_sl u).1 = 1; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          (simp only [w_sl, Units.val_neg, inv_neg, neg_neg, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
            mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_mul, neg_zero]
           try simp only [neg_neg, mul_inv_cancel₀ u.ne_zero, inv_mul_cancel₀ u.ne_zero]))
      rw [hwi]; apply Subtype.ext; change (w_sl u).1 * (ep_sl c).1 * (w_sl (-u)).1 = (em_sl (-((u : ZMod p)⁻¹) ^ 2 * c)).1; ext i j
      rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
        simp only [w_sl, ep_sl, em_sl, Units.val_neg, inv_neg, neg_neg, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add,
          mul_one, one_mul, mul_neg, neg_mul, mul_inv_cancel₀ u.ne_zero, inv_mul_cancel₀ u.ne_zero] <;> ring)
      (by
        have hcp : ∀ n : ℕ, (w u * xp c * (w u)⁻¹) ^ n = w u * (xp c) ^ n * (w u)⁻¹ := fun n => by
          induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, ih]; group
        calc (w u * xp c * (w u)⁻¹) ^ p = w u * (xp c) ^ p * (w u)⁻¹ := hcp p
          _ = 1 := by rw [hxp_p]; group)
  -- Step 3: Diagonal torus T := π⁻¹(T0) is cyclic of order p - 1!
  let T0 : Subgroup (PSL(2, ZMod p)) :=
    { carrier := {y | ∃ u : (ZMod p)ˣ, y = QuotientGroup.mk (d_sl u)}
      one_mem' := ⟨1, by
        have h1 : d_sl 1 = 1 := Subtype.ext (by ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [d_sl])
        rw [h1, QuotientGroup.mk_one]⟩
      mul_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        refine ⟨u * v, ?_⟩
        rw [← QuotientGroup.mk_mul]; congr 1
        apply Subtype.ext; simp only [sl2_val_mul_c]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero,
            mul_zero, zero_mul, add_zero, zero_add, Units.val_mul, mul_inv, mul_comm]
      inv_mem' := by
        rintro _ ⟨u, rfl⟩
        refine ⟨u⁻¹, ?_⟩
        rw [← QuotientGroup.mk_inv]; congr 1
        exact inv_eq_of_mul_eq_one_left (by
          apply Subtype.ext; simp only [sl2_val_mul_c]; ext i j
          rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
            (simp only [d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.SpecialLinearGroup.coe_one,
              Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, if_pos rfl, if_neg Fin.zero_ne_one,
              if_neg Fin.zero_ne_one.symm, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add,
              Units.val_inv_eq_inv_val, inv_inv]
             try simp only [mul_inv_cancel₀ u.ne_zero, inv_mul_cancel₀ u.ne_zero])) }
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  let T : Subgroup D := T0.comap π
  have hT_ab : IsMulCommutative T := by
    -- T / Z_T ≃* T0 is cyclic (generated by mk(d_sl g)), and Z_T ≤ Z(T), so T is abelian!
    obtain ⟨t_gen, ht_gen⟩ := hπ_surj (QuotientGroup.mk (d_sl g))
    have ht_gen_T : t_gen ∈ T := ⟨g, ht_gen⟩
    have hT_gen : ∀ x : T, ∃ (k : ℤ) (z : D), z ∈ Z ∧ x.1 = t_gen ^ k * z := fun x => by
      rcases x.2 with ⟨u, hu⟩
      rcases hg u with ⟨k, rfl⟩
      have hdk : d_sl (g ^ k) = (d_sl g) ^ k := by
        let dh : (ZMod p)ˣ →* SL(2, ZMod p) :=
          { toFun := d_sl
            map_one' := Subtype.ext (by ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [d_sl])
            map_mul' := fun u v => Subtype.ext (by
              simp only [sl2_val_mul_c]; ext i j
              rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
                simp only [d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero,
                  mul_zero, zero_mul, add_zero, zero_add, Units.val_mul, mul_inv, mul_comm]) }
        exact map_zpow dh g k
      have hπ_eq : π (t_gen ^ k) = π x.1 := by rw [map_zpow, ht_gen, ← QuotientGroup.mk_zpow, ← hdk, ← hu]
      have hdiff : (t_gen ^ k)⁻¹ * x.1 ∈ Z := hπ_ker ▸ (by rw [MonoidHom.mem_ker, map_mul, map_inv, hπ_eq, inv_mul_cancel])
      exact ⟨k, _, hdiff, by group⟩
    exact ⟨⟨fun a b => Subtype.ext (by
      obtain ⟨k1, z1, hz1, ha⟩ := hT_gen a; obtain ⟨k2, z2, hz2, hb⟩ := hT_gen b
      change a.1 * b.1 = b.1 * a.1; rw [ha, hb]
      have hc1 := Subgroup.mem_center_iff.mp (hZ_cent hz1)
      have hc2 := Subgroup.mem_center_iff.mp (hZ_cent hz2)
      calc t_gen ^ k1 * z1 * (t_gen ^ k2 * z2) = t_gen ^ k1 * (z1 * t_gen ^ k2) * z2 := by group
        _ = (t_gen ^ k1 * t_gen ^ k2) * (z1 * z2) := by rw [← hc1]; group
        _ = (t_gen ^ k2 * t_gen ^ k1) * (z2 * z1) := by rw [← zpow_add, add_comm k1 k2, zpow_add, hc1]
        _ = t_gen ^ k2 * (t_gen ^ k1 * z2) * z1 := by group
        _ = t_gen ^ k2 * z2 * (t_gen ^ k1 * z1) := by rw [hc2]; group)⟩⟩
  -- T is abelian and has unique involution z0, and every odd Sylow of T is cyclic (embeds into cyclic T0), so T is CYCLIC!
  have hT_cyc : IsCyclic T := by
    letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT_ab.is_comm.comm }
    have hT_syl_cyc : ∀ (q : ℕ) [Fact q.Prime] (Q : Sylow q T), IsCyclic Q := by
      intro q hqF Q
      by_cases hq2 : q = 2
      · subst hq2
        by_contra hnc
        rcases noncyclic_pgroup_contains_elem_sq_or_quaternion Nat.prime_two Q.isPGroup' hnc with
            ⟨E, ⟨eE⟩⟩ | ⟨_, m, hm2, ⟨eQ⟩⟩
        · let x1 : Q := (eE.symm (Multiplicative.ofAdd ![1, 0])).1
          let x2 : Q := (eE.symm (Multiplicative.ofAdd ![0, 1])).1
          have hx1_sq : x1.1.1 ^ 2 = 1 := by
            have hE : (eE.symm (Multiplicative.ofAdd ![1, 0])) ^ 2 = 1 := by
              rw [← map_pow]; convert map_one eE.symm
              apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_ofAdd, toAdd_one]
              ext i; simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul,
                show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
            exact congr_arg (fun u : E => u.1.1.1) hE
          have hx2_sq : x2.1.1 ^ 2 = 1 := by
            have hE : (eE.symm (Multiplicative.ofAdd ![0, 1])) ^ 2 = 1 := by
              rw [← map_pow]; convert map_one eE.symm
              apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_ofAdd, toAdd_one]
              ext i; simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul,
                show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
            exact congr_arg (fun u : E => u.1.1.1) hE
          have hx1_ne1 : x1.1.1 ≠ 1 := fun h => by
            have hE1 : eE.symm (Multiplicative.ofAdd ![1, 0]) = 1 := Subtype.ext (Subtype.ext (Subtype.ext h))
            have := eE.symm.injective (hE1.trans (map_one eE.symm).symm)
            have := congr_fun (Multiplicative.ofAdd.injective this) 0; simp at this
          have hx2_ne1 : x2.1.1 ≠ 1 := fun h => by
            have hE1 : eE.symm (Multiplicative.ofAdd ![0, 1]) = 1 := Subtype.ext (Subtype.ext (Subtype.ext h))
            have := eE.symm.injective (hE1.trans (map_one eE.symm).symm)
            have := congr_fun (Multiplicative.ofAdd.injective this) 1; simp at this
          have hx1_eq := (hZ_cases _ (hD_uniq_inv _ hx1_sq)).resolve_left hx1_ne1
          have hx2_eq := (hZ_cases _ (hD_uniq_inv _ hx2_sq)).resolve_left hx2_ne1
          have := eE.symm.injective (Subtype.ext (Subtype.ext (Subtype.ext (hx1_eq.trans hx2_eq.symm))))
          have := congr_fun (Multiplicative.ofAdd.injective this) 0; simp at this
        · have hcomm : QuaternionGroup.a (1 : ZMod (2 * 2 ^ (m - 1))) * QuaternionGroup.xa 0 =
              QuaternionGroup.xa 0 * QuaternionGroup.a 1 :=
            eQ.symm.injective (by rw [map_mul, map_mul]; exact Subtype.ext (hT_ab.is_comm.comm _ _))
          simp only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, zero_sub, zero_add] at hcomm
          have hneg : (-1 : ZMod (2 * 2 ^ (m - 1))) = 1 := QuaternionGroup.xa.inj hcomm
          have h20 : (2 : ZMod (2 * 2 ^ (m - 1))) = 0 := by linear_combination -hneg
          have h4 : 4 ≤ 2 * 2 ^ (m - 1) := by
            have : 2 ≤ 2 ^ (m - 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
            omega
          haveI : NeZero (2 * 2 ^ (m - 1)) := ⟨by omega⟩
          have hv := congr_arg ZMod.val h20
          rw [show (2 : ZMod (2 * 2 ^ (m - 1))) = ((2 : ℕ) : ZMod (2 * 2 ^ (m - 1))) from rfl,
            ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
          omega
      · -- Odd prime q: π|_{Q} is injective into cyclic T0!
        have hT0_cyc : IsCyclic T0 := by
          refine ⟨⟨QuotientGroup.mk (d_sl g), ⟨g, rfl⟩⟩, fun ⟨_, u, rfl⟩ => ?_⟩
          rcases hg u with ⟨k, rfl⟩
          refine ⟨k, Subtype.ext ?_⟩
          let dh : (ZMod p)ˣ →* SL(2, ZMod p) :=
            { toFun := d_sl
              map_one' := Subtype.ext (by ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [d_sl])
              map_mul' := fun u v => Subtype.ext (by
                simp only [sl2_val_mul_c]; ext i j
                rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
                  simp only [d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
                    Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero,
                    mul_zero, zero_mul, add_zero, zero_add, Units.val_mul, mul_inv, mul_comm]) }
          change (QuotientGroup.mk (d_sl g) : PSL(2, ZMod p)) ^ k = QuotientGroup.mk (dh (g ^ k))
          rw [map_zpow, QuotientGroup.mk_zpow]; rfl
        let emb : Q →* T0 :=
          { toFun := fun x => ⟨π x.1.1, x.1.2⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun _ _ => Subtype.ext (map_mul π _ _) }
        have hemb_inj : Function.Injective emb := by
          rw [injective_iff_map_eq_one]; intro x hx
          have hxZ : x.1.1 ∈ Z := hπ_ker ▸ (congr_arg Subtype.val hx)
          have hx2 : x ^ 2 = 1 := Subtype.ext (Subtype.ext (by
            change x.1.1 ^ 2 = 1
            rcases hZ_cases _ hxZ with h1 | hz
            · rw [h1, one_pow]
            · rw [hz, hz0_sq]))
          obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow x
          have hd := orderOf_dvd_of_pow_eq_one hx2
          rw [hk] at hd
          have hk0 : k = 0 := by
            by_contra hne
            exact hq2 ((Nat.prime_dvd_prime_iff_eq hqF.out Nat.prime_two).mp ((dvd_pow_self q hne).trans hd))
          rw [hk0, pow_zero] at hk; exact orderOf_eq_one_iff.mp hk
        exact isCyclic_of_injective_hom_c hT0_cyc emb hemb_inj
    -- Every finite abelian group whose Sylow subgroups are all cyclic is cyclic:
    have hex_q : ∀ q ∈ (Nat.card T).primeFactors, ∃ x : T, orderOf x = pPart q (Nat.card T) := fun q hq => by
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      haveI : Fact q.Prime := ⟨hqp⟩
      obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q T))
      obtain ⟨x, hx⟩ := (hT_syl_cyc q Q).exists_generator
      refine ⟨x.1, ?_⟩
      rw [show orderOf x.1 = orderOf x from Subgroup.orderOf_coe x,
        orderOf_eq_card_of_forall_mem_zpowers hx, Q.card_eq_multiplicity]; rfl
    have hprod_ord : ∀ (S : Finset ℕ), S ⊆ (Nat.card T).primeFactors →
        ∃ x : T, orderOf x = ∏ q ∈ S, pPart q (Nat.card T) := fun S => by
      induction S using Finset.induction with
      | empty => intro _; exact ⟨1, by simp⟩
      | insert q S hqS ih =>
        intro hsub
        obtain ⟨x, hx⟩ := ih (Finset.Subset.trans (Finset.subset_insert q S) hsub)
        obtain ⟨y, hy⟩ := hex_q q (hsub (Finset.mem_insert_self q S))
        refine ⟨y * x, ?_⟩
        rw [Finset.prod_insert hqS]
        have hcop : Nat.Coprime (orderOf y) (orderOf x) := by
          rw [hy, hx]; refine Nat.Coprime.prod_right fun r hr => ?_
          have hqp : q.Prime := Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_self q S))
          have hrp : r.Prime := Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_of_mem hr))
          have hne : q ≠ r := fun h => hqS (h ▸ hr)
          unfold pPart; exact ((Nat.coprime_primes hqp hrp).mpr hne).pow _ _
        exact ((Commute.all y x).orderOf_mul_eq_mul_orderOf_of_coprime hcop).trans (by rw [hy, hx])
    obtain ⟨gT, hgT⟩ := hprod_ord (Nat.card T).primeFactors (Finset.Subset.refl _)
    have hcard_prod : (∏ q ∈ (Nat.card T).primeFactors, pPart q (Nat.card T)) = Nat.card T := by
      unfold pPart
      exact (Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := T)).ne').symm
    rw [hcard_prod] at hgT
    refine ⟨gT, fun x => ?_⟩
    have htop : Subgroup.zpowers gT = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hgT])
    exact (htop.symm ▸ Subgroup.mem_top x : x ∈ Subgroup.zpowers gT)
  -- Compute |T| = p - 1!
  have hT0_card : Nat.card T0 = (p - 1) / 2 := by
    let dh : (ZMod p)ˣ →* T0 :=
      { toFun := fun u => ⟨QuotientGroup.mk (d_sl u), ⟨u, rfl⟩⟩
        map_one' := Subtype.ext (by
          change (QuotientGroup.mk (d_sl 1) : PSL(2, ZMod p)) = 1
          have h1 : d_sl 1 = 1 := Subtype.ext (by ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [d_sl])
          rw [h1, QuotientGroup.mk_one])
        map_mul' := fun u v => Subtype.ext (by
          change (QuotientGroup.mk (d_sl (u * v)) : PSL(2, ZMod p)) = QuotientGroup.mk (d_sl u) * QuotientGroup.mk (d_sl v)
          rw [← QuotientGroup.mk_mul]; congr 1; apply Subtype.ext; simp only [sl2_val_mul_c]; ext i j
          rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
            simp only [d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero,
              mul_zero, zero_mul, add_zero, zero_add, Units.val_mul, mul_inv, mul_comm]) }
    have hsurj : Function.Surjective dh := by rintro ⟨_, u, rfl⟩; exact ⟨u, rfl⟩
    have hker_card : Nat.card dh.ker = 2 := by
      have hker_eq : dh.ker =
          { carrier := {1, -1}
            one_mem' := Or.inl rfl
            mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
            inv_mem' := by rintro a (rfl | rfl) <;> simp } := by
        ext u; constructor
        · intro hu
          have hcent := (QuotientGroup.eq_one_iff (d_sl u)).mp (congr_arg Subtype.val hu)
          have h1 : (ep_sl 1).1 * (d_sl u).1 = (d_sl u).1 * (ep_sl 1).1 :=
            congr_arg Subtype.val (Subgroup.mem_center_iff.mp hcent (ep_sl 1))
          have h01 := congr_fun (congr_fun h1 0) 1
          simp only [d_sl, ep_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h01
          have hsq : (u : ZMod p) ^ 2 = 1 := by
            have := congr_arg (· * (u : ZMod p)) h01
            rw [inv_mul_cancel₀ u.ne_zero] at this; linear_combination -this
          rcases sq_eq_one_iff.mp hsq with h1' | hm1'
          · exact Or.inl (Units.ext h1')
          · exact Or.inr (Units.ext hm1')
        · rintro (rfl | rfl)
          · exact dh.ker.one_mem
          · rw [MonoidHom.mem_ker]; apply Subtype.ext; change (QuotientGroup.mk (d_sl (-1)) : PSL(2, ZMod p)) = 1
            have hneg : d_sl (-1) = (-1 : SL(2, ZMod p)) := Subtype.ext (by
              ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
                simp only [d_sl, Matrix.diagonal_apply, Matrix.SpecialLinearGroup.coe_neg,
                  Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply, Matrix.one_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_neg, Units.val_one, inv_neg, inv_one,
                  if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false, neg_zero])
            rw [hneg]; exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_center_iff.mpr fun X => by apply Subtype.ext; simp [sl2_val_mul_c])
      have hm1_ne1 : (-1 : (ZMod p)ˣ) ≠ 1 := fun h => h2ne0 (by
        have := congr_arg Units.val h; simp at this; linear_combination -this)
      have h1_ker : (1 : (ZMod p)ˣ) ∈ dh.ker := hker_eq.symm ▸ Or.inl rfl
      have hm1_ker : (-1 : (ZMod p)ˣ) ∈ dh.ker := hker_eq.symm ▸ Or.inr rfl
      let f : Fin 2 ≃ dh.ker :=
        Equiv.ofBijective (fun i => if i = 0 then ⟨1, h1_ker⟩ else ⟨-1, hm1_ker⟩)
          ⟨fun a b hab => by fin_cases a <;> fin_cases b <;> simp [Subtype.mk.injEq, hm1_ne1, hm1_ne1.symm] at hab ⊢,
           fun ⟨x, hx⟩ => by
             rw [hker_eq] at hx; rcases hx with rfl | rfl
             · exact ⟨0, by simp⟩
             · exact ⟨1, by simp⟩⟩
      rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup dh.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective dh hsurj).toEquiv, hker_card,
      Nat.card_eq_fintype_card, ZMod.card_units] at h1
    omega
  have hT_card : Nat.card T = p - 1 := by
    let φT : T →* T0 := { toFun := fun x => ⟨π x.1, x.2⟩, map_one' := Subtype.ext (map_one π), map_mul' := fun _ _ => Subtype.ext (map_mul π _ _) }
    have hsurj : Function.Surjective φT := by
      rintro ⟨y, hy⟩; obtain ⟨d, hd⟩ := hπ_surj y
      exact ⟨⟨d, by change π d ∈ T0; rwa [hd]⟩, Subtype.ext hd⟩
    have hker : Nat.card φT.ker = 2 := by
      have hπz : ∀ z : Z, π z.1 = 1 := fun z => MonoidHom.mem_ker.mp (hπ_ker.symm ▸ z.2)
      have eZ : φT.ker ≃ Z := Equiv.mk (fun x => ⟨x.1.1, hπ_ker ▸ (congr_arg Subtype.val x.2)⟩)
        (fun z => ⟨⟨z.1, by change π z.1 ∈ T0; rw [hπz z]; exact T0.one_mem⟩,
          Subtype.ext (hπz z)⟩) (fun _ => rfl) (fun _ => rfl)
      rw [Nat.card_congr eZ, hZ_card2]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φT.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φT hsurj).toEquiv, hT0_card, hker] at h1
    have hev : 2 ∣ p - 1 := by rcases hp_odd with ⟨k, hk⟩; omega
    omega
  -- Pick a generator t0 ∈ T projecting to QuotientGroup.mk (d_sl g) (with w 1 * t0 * (w 1)⁻¹ = t0⁻¹ and w g = t0 * w 1)!
  have hex_t_hom : ∃ t : (ZMod p)ˣ →* D,
      (∀ u, π (t u) = QuotientGroup.mk (d_sl u)) ∧
      t (-1) = z0 ∧
      (∀ u c, t u * xp c * (t u)⁻¹ = xp ((u : ZMod p) ^ 2 * c)) ∧
      (∀ u, w 1 * t u * (w 1)⁻¹ = t u⁻¹) ∧
      (∀ u, w u = t u * w 1) := by
    obtain ⟨t_gen, ht_gen⟩ := hT_cyc.exists_generator
    have ht_ord : orderOf t_gen = p - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers ht_gen, hT_card]
    -- Find t0 ∈ T of order p - 1 with π t0 = mk (d_sl g)!
    obtain ⟨d_g, hd_g⟩ := hπ_surj (QuotientGroup.mk (d_sl g))
    have hd_gT : d_g ∈ T := ⟨g, hd_g⟩
    have hex_t0 : ∃ t0 : D, t0 ∈ T ∧ π t0 = QuotientGroup.mk (d_sl g) ∧ t0 ^ ((p - 1) / 2) = z0 := by
      have hsq_half : (d_g ^ ((p - 1) / 2)) ∈ Z := by
        rw [← hπ_ker, MonoidHom.mem_ker, map_pow, hd_g, ← QuotientGroup.mk_pow]
        have hd_pow : (d_sl g) ^ ((p - 1) / 2) = -1 := by
          have hg_half : g ^ ((p - 1) / 2) = -1 := by
            have h2 : (g ^ ((p - 1) / 2)) ^ 2 = 1 := by
              rw [← pow_mul, Nat.div_mul_cancel (by rcases hp_odd with ⟨k, hk⟩; omega), ← hord_g, pow_orderOf_eq_one]
            have hne1 : g ^ ((p - 1) / 2) ≠ 1 := fun h => by
              have hd := orderOf_dvd_of_pow_eq_one h; rw [hord_g] at hd
              have hle := Nat.le_of_dvd (by omega) hd; omega
            exact Units.ext ((sq_eq_one_iff.mp (by simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val h2)).resolve_left
              (fun h => hne1 (Units.ext h)))
          let dh : (ZMod p)ˣ →* SL(2, ZMod p) :=
            { toFun := d_sl
              map_one' := Subtype.ext (by ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [d_sl])
              map_mul' := fun u v => Subtype.ext (by
                simp only [sl2_val_mul_c]; ext i j
                rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
                  simp only [d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
                    Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero,
                    mul_zero, zero_mul, add_zero, zero_add, Units.val_mul, mul_inv, mul_comm]) }
          change dh g ^ ((p - 1) / 2) = -1
          rw [← map_pow dh, hg_half]
          apply Subtype.ext; change (d_sl (-1)).1 = (-1 : SL(2, ZMod p)).1; ext i j
          rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
            simp only [d_sl, Matrix.diagonal_apply, Matrix.SpecialLinearGroup.coe_neg,
              Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply, Matrix.one_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_neg, Units.val_one,
              inv_neg, inv_one, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm,
              ite_true, ite_false, neg_zero]
        rw [hd_pow]; exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_center_iff.mpr fun X => by apply Subtype.ext; simp [sl2_val_mul_c])
      rcases hZ_cases _ hsq_half with h1 | hz
      · -- (d_g)^((p-1)/2) = 1: then (p-1)/2 MUST be odd (else d_g^((p-1)/4) has order 2 ⇒ in Z, impossible!),
        -- and replacing d_g by d_g * z0 flips the sign to z0!
        have hodd_half : Odd ((p - 1) / 2) := by
          by_contra hev; rw [Nat.not_odd_iff_even] at hev; rcases hev with ⟨m, hm⟩
          have h2 : (d_g ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, two_mul, ← hm]; exact h1
          have hmZ : d_g ^ m ∈ Z := hD_uniq_inv _ h2
          have hπm : (QuotientGroup.mk (d_sl g) : PSL(2, ZMod p)) ^ m = 1 := by
            rw [← hd_g, ← map_pow]; exact MonoidHom.mem_ker.mp (hπ_ker.symm ▸ hmZ)
          have hcent := (QuotientGroup.eq_one_iff _).mp (by rwa [← QuotientGroup.mk_pow] at hπm)
          let dh : (ZMod p)ˣ →* SL(2, ZMod p) :=
            { toFun := d_sl
              map_one' := Subtype.ext (by ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [d_sl])
              map_mul' := fun u v => Subtype.ext (by
                simp only [sl2_val_mul_c]; ext i j
                rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
                  simp only [d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
                    Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero,
                    mul_zero, zero_mul, add_zero, zero_add, Units.val_mul, mul_inv, mul_comm]) }
          have hgm : (g ^ m : ZMod p) ^ 2 = 1 := by
            have h1' : (ep_sl 1).1 * (dh g ^ m).1 = (dh g ^ m).1 * (ep_sl 1).1 :=
              congr_arg Subtype.val (Subgroup.mem_center_iff.mp hcent (ep_sl 1))
            rw [← map_pow dh] at h1'
            change (ep_sl 1).1 * (d_sl (g ^ m)).1 = (d_sl (g ^ m)).1 * (ep_sl 1).1 at h1'
            have h01 := congr_fun (congr_fun h1' 0) 1
            simp only [d_sl, ep_sl, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one,
              if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
              mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h01
            have := congr_arg (· * ((g ^ m : (ZMod p)ˣ) : ZMod p)) h01
            rw [inv_mul_cancel₀ (g ^ m).ne_zero] at this
            rw [← Units.val_pow_eq_pow_val]; linear_combination -this
          have h2m : g ^ (2 * m) = 1 := Units.ext (by rw [mul_comm, pow_mul, Units.val_pow_eq_pow_val, Units.val_one]; exact hgm)
          have hd := orderOf_dvd_of_pow_eq_one h2m; rw [hord_g] at hd
          have hle := Nat.le_of_dvd (by omega) hd; omega
        have hπz0 : π z0 = 1 := MonoidHom.mem_ker.mp (hπ_ker.symm ▸ hz0_inZ)
        refine ⟨d_g * z0, T.mul_mem hd_gT (by change π z0 ∈ T0; rw [hπz0]; exact T0.one_mem),
          by rw [map_mul, hd_g, hπz0, mul_one], ?_⟩
        have hcomm : Commute d_g z0 := Subgroup.mem_center_iff.mp (hZ_cent hz0_inZ) d_g
        rw [hcomm.mul_pow, h1, one_mul]
        rcases hodd_half with ⟨k, hk⟩; rw [hk, pow_succ, pow_mul, hz0_sq, one_pow, one_mul]
      · exact ⟨d_g, hd_gT, hd_g, hz⟩
    obtain ⟨t0_raw, ht0_raw_T, ht0_raw_π, ht0_raw_half⟩ := hex_t0
    -- Helper: build a hom t : (ZMod p)ˣ →* D from any t0 ∈ T with π t0 = mk (d_sl g) and t0^((p-1)/2) = z0!
    have hmk_t : ∀ t0 : D, π t0 = QuotientGroup.mk (d_sl g) → t0 ^ ((p - 1) / 2) = z0 →
        ∃ t : (ZMod p)ˣ →* D, t g = t0 ∧ (∀ u, π (t u) = QuotientGroup.mk (d_sl u)) ∧
          t (-1) = z0 ∧ (∀ u c, t u * xp c * (t u)⁻¹ = xp ((u : ZMod p) ^ 2 * c)) ∧
          (∀ u, w 1 * t u * (w 1)⁻¹ = t u⁻¹) := fun t0 ht0_π ht0_half => by
      have ht0_pm1 : t0 ^ (p - 1) = 1 := by
        have hev : 2 ∣ p - 1 := by rcases hp_odd with ⟨k, hk⟩; omega
        rw [← Nat.div_mul_cancel hev, pow_mul, ht0_half, hz0_sq]
      have hex_k : ∀ u : (ZMod p)ˣ, ∃ k : ℕ, k < p - 1 ∧ g ^ k = u := fun u => by
        rcases hg u with ⟨k, rfl⟩
        have hpm1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by omega
        have hmod_lt : k % ((p - 1 : ℕ) : ℤ) < ((p - 1 : ℕ) : ℤ) := Int.emod_lt_of_pos k hpm1_pos
        have hmod_nn : 0 ≤ k % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg k hpm1_pos.ne'
        refine ⟨(k % ((p - 1 : ℕ) : ℤ)).toNat, by omega, ?_⟩
        have h1 : g ^ ((k % ((p - 1 : ℕ) : ℤ)).toNat : ℤ) = g ^ k := by
          rw [Int.toNat_of_nonneg hmod_nn]
          have hdiv := Int.emod_add_mul_ediv k ((p - 1 : ℕ) : ℤ)
          have hgp : g ^ ((p - 1 : ℕ) : ℤ) = 1 := by
            rw [zpow_natCast, ← hord_g, pow_orderOf_eq_one]
          conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hgp, one_zpow, mul_one]
        rwa [zpow_natCast] at h1
      have ht_pow_mod : ∀ a b : ℕ, g ^ a = g ^ b → t0 ^ a = t0 ^ b := fun a b hab => by
        have hmod : a % (p - 1) = b % (p - 1) := by
          have := pow_eq_pow_iff_modEq.mp hab; rwa [hord_g] at this
        have hred : ∀ n : ℕ, t0 ^ n = t0 ^ (n % (p - 1)) := fun n => by
          conv_lhs => rw [← Nat.div_add_mod n (p - 1)]
          rw [pow_add, pow_mul, ht0_pm1, one_pow, one_mul]
        rw [hred a, hred b, hmod]
      let t : (ZMod p)ˣ →* D :=
        { toFun := fun u => t0 ^ (hex_k u).choose
          map_one' := by
            have h1 := (hex_k 1).choose_spec.2
            exact (ht_pow_mod _ 0 (h1.trans (pow_zero g).symm)).trans (pow_zero t0)
          map_mul' := fun u v => by
            rw [← pow_add]
            have hmul_g : g ^ ((hex_k u).choose + (hex_k v).choose) = u * v := by
              rw [pow_add, (hex_k u).choose_spec.2, (hex_k v).choose_spec.2]
            exact ht_pow_mod _ _ ((hex_k (u * v)).choose_spec.2.trans hmul_g.symm) }
      have ht_g : t g = t0 := by
        change t0 ^ (hex_k g).choose = t0
        rw [ht_pow_mod _ 1 ((hex_k g).choose_spec.2.trans (pow_one g).symm), pow_one]
      have ht_π : ∀ u, π (t u) = QuotientGroup.mk (d_sl u) := fun u => by
        let dh : (ZMod p)ˣ →* SL(2, ZMod p) :=
          { toFun := d_sl
            map_one' := Subtype.ext (by ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [d_sl])
            map_mul' := fun u v => Subtype.ext (by
              simp only [sl2_val_mul_c]; ext i j
              rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
                simp only [d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero,
                  mul_zero, zero_mul, add_zero, zero_add, Units.val_mul, mul_inv, mul_comm]) }
        change π (t0 ^ (hex_k u).choose) = QuotientGroup.mk (dh u)
        rw [map_pow, ht0_π, ← QuotientGroup.mk_pow]
        change QuotientGroup.mk (dh g ^ (hex_k u).choose) = QuotientGroup.mk (dh u)
        rw [← map_pow dh, (hex_k u).choose_spec.2]
      have ht_m1 : t (-1) = z0 := by
        have hg_half : g ^ ((p - 1) / 2) = -1 := by
          have h2 : (g ^ ((p - 1) / 2)) ^ 2 = 1 := by
            rw [← pow_mul, Nat.div_mul_cancel (by rcases hp_odd with ⟨k, hk⟩; omega), ← hord_g, pow_orderOf_eq_one]
          have hne1 : g ^ ((p - 1) / 2) ≠ 1 := fun h => by
            have hd := orderOf_dvd_of_pow_eq_one h; rw [hord_g] at hd
            have hle := Nat.le_of_dvd (by omega) hd; omega
          exact Units.ext ((sq_eq_one_iff.mp (by simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val h2)).resolve_left
            (fun h => hne1 (Units.ext h)))
        rw [← hg_half, map_pow, ht_g, ht0_half]
      have ht_conj_xp : ∀ u c, t u * xp c * (t u)⁻¹ = xp ((u : ZMod p) ^ 2 * c) := fun u c =>
        hxp_uniq _ _ (by
          rw [map_mul, map_mul, map_inv, ht_π, hxp_π, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
          congr 1
          have hdi : (d_sl u)⁻¹ = d_sl u⁻¹ := inv_eq_of_mul_eq_one_left (by
            apply Subtype.ext; simp only [sl2_val_mul_c]; ext i j
            rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
              (simp only [d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
                Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, if_pos rfl, if_neg Fin.zero_ne_one,
                if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
                mul_zero, zero_mul, add_zero, zero_add, Units.val_inv_eq_inv_val, inv_inv]
               try simp only [mul_inv_cancel₀ u.ne_zero, inv_mul_cancel₀ u.ne_zero]))
          rw [hdi]; apply Subtype.ext; simp only [sl2_val_mul_c]; ext i j
          rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
            simp only [d_sl, ep_sl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
              Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
              mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
              Units.val_inv_eq_inv_val, inv_inv] <;>
            field_simp [u.ne_zero] <;> ring)
          (by
            have hcp : ∀ n : ℕ, (t u * xp c * (t u)⁻¹) ^ n = t u * (xp c) ^ n * (t u)⁻¹ := fun n => by
              induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, ih]; group
            calc (t u * xp c * (t u)⁻¹) ^ p = t u * (xp c) ^ p * (t u)⁻¹ := hcp p
              _ = 1 := by rw [hxp_p]; group)
      have hw1_t0 : w 1 * t0 * (w 1)⁻¹ = t0⁻¹ := by
        -- w 1 * t0 * (w 1)⁻¹ and t0⁻¹ have the same projection in PSL_2, so differ by z ∈ Z = {1, z0}!
        -- If z = z0, then (w 1 * t0)^2 = t0⁻¹ * z0 * z0 * t0 = 1, contradicting hD_uniq_inv!
        have hπ_eq : π (w 1 * t0 * (w 1)⁻¹) = π t0⁻¹ := by
          rw [map_mul, map_mul, map_inv, map_inv, hw_π, ht0_π, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
            ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]
          congr 1
          have hwi : (w_sl 1)⁻¹ = w_sl (-1) := inv_eq_of_mul_eq_one_left (by
            apply Subtype.ext; simp only [sl2_val_mul_c]; ext i j
            rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
              simp only [w_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
                if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
                Units.val_neg, Units.val_one, inv_neg, inv_one, mul_zero, zero_mul, add_zero, zero_add,
                mul_one, one_mul, mul_neg, neg_mul, neg_neg, neg_zero])
          have hdi : (d_sl g)⁻¹ = d_sl g⁻¹ := inv_eq_of_mul_eq_one_left (by
            apply Subtype.ext; simp only [sl2_val_mul_c]; ext i j
            rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
              (simp only [d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
                Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, if_pos rfl, if_neg Fin.zero_ne_one,
                if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
                mul_zero, zero_mul, add_zero, zero_add, Units.val_inv_eq_inv_val, inv_inv]
               try simp only [mul_inv_cancel₀ g.ne_zero, inv_mul_cancel₀ g.ne_zero]))
          rw [hwi, hdi]; apply Subtype.ext; simp only [sl2_val_mul_c]; ext i j
          rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
            simp only [w_sl, d_sl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
              Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one,
              if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
              mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
              mul_neg, neg_mul, neg_neg, neg_zero, Units.val_one, Units.val_neg, inv_one, inv_neg,
              Units.val_inv_eq_inv_val, inv_inv]
        have hdiff : t0 * (w 1 * t0 * (w 1)⁻¹) ∈ Z := hπ_ker ▸ (by
          rw [MonoidHom.mem_ker, map_mul, hπ_eq, map_inv, mul_inv_cancel])
        rcases hZ_cases _ hdiff with h1 | hz
        · calc w 1 * t0 * (w 1)⁻¹ = t0⁻¹ * (t0 * (w 1 * t0 * (w 1)⁻¹)) := by group
            _ = t0⁻¹ := by rw [h1, mul_one]
        · exfalso
          have hw_t0_eq : w 1 * t0 * (w 1)⁻¹ = t0⁻¹ * z0 := by
            calc w 1 * t0 * (w 1)⁻¹ = t0⁻¹ * (t0 * (w 1 * t0 * (w 1)⁻¹)) := by group
              _ = t0⁻¹ * z0 := by rw [hz]
          have hsq1 : (w 1 * t0) ^ 2 = 1 := by
            calc (w 1 * t0) ^ 2 = (w 1 * t0 * (w 1)⁻¹) * (w 1) ^ 2 * t0 := by rw [sq, sq]; group
              _ = (t0⁻¹ * z0) * z0 * t0 := by rw [hw_t0_eq, hw_sq]
              _ = t0⁻¹ * (z0 ^ 2) * t0 := by rw [sq]; group
              _ = 1 := by rw [hz0_sq]; group
          have hwt0Z : w 1 * t0 ∈ Z := hD_uniq_inv _ hsq1
          have hπ1 : π (w 1 * t0) = 1 := MonoidHom.mem_ker.mp (hπ_ker.symm ▸ hwt0Z)
          rw [map_mul, hw_π, ht0_π, ← QuotientGroup.mk_mul] at hπ1
          have hcent := (QuotientGroup.eq_one_iff _).mp hπ1
          have hcomm : (ep_sl 1).1 * ((w_sl 1).1 * (d_sl g).1) = ((w_sl 1).1 * (d_sl g).1) * (ep_sl 1).1 :=
            congr_arg Subtype.val (Subgroup.mem_center_iff.mp hcent (ep_sl 1))
          have h00 := congr_fun (congr_fun hcomm 0) 0
          simp only [w_sl, d_sl, ep_sl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
            Units.val_one, inv_one, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
            mul_neg, neg_mul] at h00
          exact g.ne_zero (neg_eq_zero.mp h00)
      have hw1_t : ∀ u, w 1 * t u * (w 1)⁻¹ = t u⁻¹ := fun u => by
        rcases hex_k u with ⟨k, _, rfl⟩
        rw [map_pow, ht_g, map_inv, map_pow, ht_g, ← inv_pow]
        have hcp : ∀ n : ℕ, w 1 * t0 ^ n * (w 1)⁻¹ = (w 1 * t0 * (w 1)⁻¹) ^ n := fun n => by
          induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, ← ih]; group
        rw [hcp, hw1_t0]
      exact ⟨t, ht_g, ht_π, ht_m1, ht_conj_xp, hw1_t⟩
    obtain ⟨t_raw, ht_raw_g, ht_raw_π, ht_raw_m1, ht_raw_xp, ht_raw_w1⟩ := hmk_t t0_raw ht0_raw_π ht0_raw_half
    -- Check δ(u) := w u * (t u * w 1)⁻¹ ∈ Z = {1, z0}!
    -- Notice t(s) * w(u) * t(s)⁻¹ = w(s^2 * u) AND t(s) * (t(u) * w 1) * t(s)⁻¹ = t(s^2 * u) * w 1, so δ(s^2 * u) = δ(u)!
    have hconj_w : ∀ (t : (ZMod p)ˣ →* D), (∀ u c, t u * xp c * (t u)⁻¹ = xp ((u : ZMod p) ^ 2 * c)) →
        (∀ u, w 1 * t u * (w 1)⁻¹ = t u⁻¹) →
        ∀ s u : (ZMod p)ˣ, t s * w u * (t s)⁻¹ = w (s ^ 2 * u) := fun t htxp htw1 s u => by
      have htxm : ∀ c : ZMod p, t s * xm c * (t s)⁻¹ = xm (((s : ZMod p)⁻¹) ^ 2 * c) := fun c => by
        have h1 : xm c = w 1 * xp (-c) * (w 1)⁻¹ := by rw [hw_conj_xp 1 (-c)]; simp
        rw [h1]
        have h2 : t s * (w 1 * xp (-c) * (w 1)⁻¹) * (t s)⁻¹ =
            w 1 * (t s⁻¹ * xp (-c) * (t s⁻¹)⁻¹) * (w 1)⁻¹ := by
          have hw1s : t s * w 1 = w 1 * t s⁻¹ := by
            have h := htw1 s⁻¹; rw [inv_inv] at h; rw [← h]; group
          have hw1si : (w 1)⁻¹ * (t s)⁻¹ = (t s⁻¹)⁻¹ * (w 1)⁻¹ := by
            have := congr_arg Inv.inv hw1s; simpa only [mul_inv_rev] using this
          calc t s * (w 1 * xp (-c) * (w 1)⁻¹) * (t s)⁻¹ = (t s * w 1) * xp (-c) * ((w 1)⁻¹ * (t s)⁻¹) := by group
            _ = (w 1 * t s⁻¹) * xp (-c) * ((t s⁻¹)⁻¹ * (w 1)⁻¹) := by rw [hw1s, hw1si]
            _ = w 1 * (t s⁻¹ * xp (-c) * (t s⁻¹)⁻¹) * (w 1)⁻¹ := by group
        rw [h2, htxp s⁻¹ (-c), hw_conj_xp 1]
        congr 1; simp only [Units.val_one, inv_one, one_pow, Units.val_inv_eq_inv_val]; ring
      dsimp only [w]
      calc t s * (xp (u : ZMod p) * xm (-(u : ZMod p)⁻¹) * xp (u : ZMod p)) * (t s)⁻¹
          = (t s * xp (u : ZMod p) * (t s)⁻¹) * (t s * xm (-(u : ZMod p)⁻¹) * (t s)⁻¹) *
              (t s * xp (u : ZMod p) * (t s)⁻¹) := by group
        _ = xp ((s : ZMod p) ^ 2 * (u : ZMod p)) * xm (((s : ZMod p)⁻¹) ^ 2 * -(u : ZMod p)⁻¹) *
              xp ((s : ZMod p) ^ 2 * (u : ZMod p)) := by rw [htxp, htxm]
        _ = xp ((s ^ 2 * u : (ZMod p)ˣ) : ZMod p) * xm (-((s ^ 2 * u : (ZMod p)ˣ) : ZMod p)⁻¹) *
              xp ((s ^ 2 * u : (ZMod p)ˣ) : ZMod p) := by
          simp only [Units.val_mul, Units.val_pow_eq_pow_val, mul_inv, inv_pow, mul_neg, neg_mul]
    have hδ_inZ : ∀ (t : (ZMod p)ˣ →* D), (∀ u, π (t u) = QuotientGroup.mk (d_sl u)) →
        ∀ u, w u * (t u * w 1)⁻¹ ∈ Z := fun t htπ u => hπ_ker ▸ (by
      rw [MonoidHom.mem_ker]
      have hmul : π (w u * (t u * w 1)⁻¹) = π (w u) * (π (t u) * π (w 1))⁻¹ := by
        rw [map_mul π (w u) (t u * w 1)⁻¹, map_inv, map_mul π (t u) (w 1)]
      rw [hmul, hw_π u, htπ u, hw_π 1, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
      have heq : w_sl u = d_sl u * w_sl 1 := Subtype.ext (by
        simp only [sl2_val_mul_c]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [w_sl, d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false, Units.val_one, inv_one,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_zero])
      rw [heq, mul_inv_cancel, QuotientGroup.mk_one])
    have hδ_all_one : ∀ (t : (ZMod p)ˣ →* D), (∀ u, π (t u) = QuotientGroup.mk (d_sl u)) →
        (∀ u c, t u * xp c * (t u)⁻¹ = xp ((u : ZMod p) ^ 2 * c)) →
        (∀ u, w 1 * t u * (w 1)⁻¹ = t u⁻¹) →
        w g = t g * w 1 → ∀ u, w u = t u * w 1 := fun t htπ htxp htw1 hwg u => by
      have hsq_inv : ∀ s v : (ZMod p)ˣ, w v = t v * w 1 → w (s ^ 2 * v) = t (s ^ 2 * v) * w 1 := fun s v hv => by
        rw [← hconj_w t htxp htw1 s v, hv]
        have hws : t s * w 1 * (t s)⁻¹ = t (s ^ 2) * w 1 := by
          have : w 1 * (t s)⁻¹ = t s * w 1 := by
            have := htw1 s⁻¹; rw [inv_inv, map_inv] at this; calc w 1 * (t s)⁻¹ = (w 1 * (t s)⁻¹ * (w 1)⁻¹) * w 1 := by group
              _ = t s * w 1 := by rw [this]
          calc t s * w 1 * (t s)⁻¹ = t s * (w 1 * (t s)⁻¹) := by group
            _ = t s * (t s * w 1) := by rw [this]
            _ = t (s ^ 2) * w 1 := by rw [sq, map_mul]; group
        calc t s * (t v * w 1) * (t s)⁻¹ = t v * (t s * w 1 * (t s)⁻¹) := by
              rw [← mul_assoc (t s), ← map_mul, mul_comm s v, map_mul]; group
          _ = t v * (t (s ^ 2) * w 1) := by rw [hws]
          _ = t (s ^ 2 * v) * w 1 := by rw [← mul_assoc, ← map_mul, mul_comm v (s ^ 2)]
      obtain ⟨k, hk⟩ := hg u
      have hpos : ∃ n : ℕ, g ^ n = u := by
        have hpm1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by omega
        refine ⟨(k % ((p - 1 : ℕ) : ℤ)).toNat, ?_⟩
        have h1 : g ^ ((k % ((p - 1 : ℕ) : ℤ)).toNat : ℤ) = g ^ k := by
          rw [Int.toNat_of_nonneg (Int.emod_nonneg k hpm1_pos.ne')]
          have hdiv := Int.emod_add_mul_ediv k ((p - 1 : ℕ) : ℤ)
          have hgp : g ^ ((p - 1 : ℕ) : ℤ) = 1 := by
            rw [zpow_natCast, ← hord_g, pow_orderOf_eq_one]
          conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hgp, one_zpow, mul_one]
        rw [zpow_natCast] at h1; exact h1.trans hk
      rcases hpos with ⟨n, rfl⟩
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, mul_comm, pow_mul, show (g ^ m) ^ 2 = (g ^ m) ^ 2 * 1 by rw [mul_one]]
        exact hsq_inv (g ^ m) 1 (by rw [map_one, one_mul])
      · rw [pow_succ, mul_comm 2 m, pow_mul]; exact hsq_inv (g ^ m) g hwg
    -- Now check whether w g = t_raw g * w 1 or w g = t_raw g * w 1 * z0!
    rcases hZ_cases _ (hδ_inZ t_raw ht_raw_π g) with h1 | hz
    · have hwg : w g = t_raw g * w 1 := by
        calc w g = (w g * (t_raw g * w 1)⁻¹) * (t_raw g * w 1) := by group
          _ = t_raw g * w 1 := by rw [h1, one_mul]
      exact ⟨t_raw, ht_raw_π, ht_raw_m1, ht_raw_xp, ht_raw_w1, hδ_all_one t_raw ht_raw_π ht_raw_xp ht_raw_w1 hwg⟩
    · have hwg_z : w g = t_raw g * w 1 * z0 := by
        calc w g = (w g * (t_raw g * w 1)⁻¹) * (t_raw g * w 1) := by group
          _ = z0 * (t_raw g * w 1) := by rw [hz]
          _ = t_raw g * w 1 * z0 := by rw [Subgroup.mem_center_iff.mp (hZ_cent hz0_inZ)]
      -- Case split on parity of (p - 1) / 2:
      rcases Nat.even_or_odd ((p - 1) / 2) with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- Even (p - 1) / 2: replace t0_raw by t0_raw * z0!
        have ht0'_π : π (t0_raw * z0) = QuotientGroup.mk (d_sl g) := by
          rw [map_mul, ht0_raw_π, MonoidHom.mem_ker.mp (hπ_ker.symm ▸ hz0_inZ), mul_one]
        have ht0'_half : (t0_raw * z0) ^ ((p - 1) / 2) = z0 := by
          have hcomm : Commute t0_raw z0 := Subgroup.mem_center_iff.mp (hZ_cent hz0_inZ) t0_raw
          rw [hcomm.mul_pow, ht0_raw_half, hm, ← two_mul, pow_mul, hz0_sq, one_pow, mul_one]
        obtain ⟨t', ht'_g, ht'_π, ht'_m1, ht'_xp, ht'_w1⟩ := hmk_t (t0_raw * z0) ht0'_π ht0'_half
        have hwg' : w g = t' g * w 1 := by
          rw [ht'_g, ← ht_raw_g, hwg_z, mul_assoc (t_raw g), Subgroup.mem_center_iff.mp (hZ_cent hz0_inZ) (w 1)]; group
        exact ⟨t', ht'_π, ht'_m1, ht'_xp, ht'_w1, hδ_all_one t' ht'_π ht'_xp ht'_w1 hwg'⟩
      · -- Odd (p - 1) / 2: impossible because g^((p-1)/2) = -1 is a non-square AND w (-1) = t_raw (-1) * w 1!
        exfalso
        have hg_half : g ^ ((p - 1) / 2) = -1 := by
          have h2 : (g ^ ((p - 1) / 2)) ^ 2 = 1 := by
            rw [← pow_mul, Nat.div_mul_cancel (by rcases hp_odd with ⟨k, hk⟩; omega), ← hord_g, pow_orderOf_eq_one]
          have hne1 : g ^ ((p - 1) / 2) ≠ 1 := fun h => by
            have hd := orderOf_dvd_of_pow_eq_one h; rw [hord_g] at hd
            have hle := Nat.le_of_dvd (by omega) hd; omega
          exact Units.ext ((sq_eq_one_iff.mp (by simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val h2)).resolve_left
            (fun h => hne1 (Units.ext h)))
        have hwm1_eq : w (-1) = t_raw (-1) * w 1 := by
          rw [← hw_inv 1, ht_raw_m1]
          exact inv_eq_of_mul_eq_one_left (by
            calc z0 * w 1 * w 1 = z0 * (w 1) ^ 2 := by rw [sq]; group
              _ = z0 ^ 2 := by rw [hw_sq, sq]
              _ = 1 := hz0_sq)
        have hsq_z : w ((g ^ m) ^ 2 * g) = t_raw ((g ^ m) ^ 2 * g) * w 1 * z0 := by
          rw [← hconj_w t_raw ht_raw_xp ht_raw_w1 (g ^ m) g, hwg_z]
          have hws : t_raw (g ^ m) * w 1 * (t_raw (g ^ m))⁻¹ = t_raw ((g ^ m) ^ 2) * w 1 := by
            have : w 1 * (t_raw (g ^ m))⁻¹ = t_raw (g ^ m) * w 1 := by
              have := ht_raw_w1 (g ^ m)⁻¹; rw [inv_inv, map_inv] at this
              calc w 1 * (t_raw (g ^ m))⁻¹ = (w 1 * (t_raw (g ^ m))⁻¹ * (w 1)⁻¹) * w 1 := by group
                _ = t_raw (g ^ m) * w 1 := by rw [this]
            calc t_raw (g ^ m) * w 1 * (t_raw (g ^ m))⁻¹ = t_raw (g ^ m) * (w 1 * (t_raw (g ^ m))⁻¹) := by group
              _ = t_raw (g ^ m) * (t_raw (g ^ m) * w 1) := by rw [this]
              _ = t_raw ((g ^ m) ^ 2) * w 1 := by rw [sq, map_mul]; group
          have hcz := Subgroup.mem_center_iff.mp (hZ_cent hz0_inZ) (t_raw (g ^ m))⁻¹
          calc t_raw (g ^ m) * (t_raw g * w 1 * z0) * (t_raw (g ^ m))⁻¹
              = t_raw (g ^ m) * (t_raw g * w 1) * (t_raw (g ^ m))⁻¹ * z0 := by rw [mul_assoc, mul_assoc, ← hcz]; group
            _ = t_raw g * (t_raw (g ^ m) * w 1 * (t_raw (g ^ m))⁻¹) * z0 := by
              rw [← mul_assoc (t_raw (g ^ m)), ← map_mul, mul_comm (g ^ m) g, map_mul]; group
            _ = t_raw ((g ^ m) ^ 2 * g) * w 1 * z0 := by rw [hws, ← mul_assoc, ← map_mul, mul_comm g ((g ^ m) ^ 2)]
        have hpow_m1 : (g ^ m) ^ 2 * g = -1 := by rw [← pow_mul, mul_comm m 2, ← pow_succ, ← hm, hg_half]
        rw [hpow_m1, hwm1_eq] at hsq_z
        exact hz0_ne (mul_left_cancel (a := t_raw (-1) * w 1) (by rw [mul_one]; exact hsq_z.symm))
  -- Step 4: Construct Bruhat isomorphism Φ : SL(2, ZMod p) ≃* D using the 3 left-multiplication rules!
  obtain ⟨t, ht_π, ht_m1, ht_xp, ht_w1, hw_eq⟩ := hex_t_hom
  have hbruhat_id : ∀ u : (ZMod p)ˣ, w 1 * xp (u : ZMod p) * w 1 =
      xp (-(u : ZMod p)⁻¹) * t (-u⁻¹) * w 1 * xp (-(u : ZMod p)⁻¹) := fun u => by
    have h1 : w 1 * xp (u : ZMod p) * w 1 = xm (-(u : ZMod p)) * z0 := by
      have h2 := hw_conj_xp 1 (u : ZMod p); simp only [Units.val_one, inv_one, one_pow, neg_mul, one_mul] at h2
      calc w 1 * xp (u : ZMod p) * w 1 = (w 1 * xp (u : ZMod p) * (w 1)⁻¹) * (w 1) ^ 2 := by rw [sq]; group
        _ = xm (-(u : ZMod p)) * z0 := by rw [h2, hw_sq]
    have h2 : xm (-(u : ZMod p)) = xp (-(u : ZMod p)⁻¹) * w u⁻¹ * xp (-(u : ZMod p)⁻¹) := by
      have hwui : w u⁻¹ = xp (u : ZMod p)⁻¹ * xm (-(u : ZMod p)) * xp (u : ZMod p)⁻¹ := by
        dsimp only [w]; simp only [Units.val_inv_eq_inv_val, inv_inv]
      have hxpi : xp (-(u : ZMod p)⁻¹) * xp (u : ZMod p)⁻¹ = 1 := by rw [hxp_add, neg_add_cancel, hxp_zero]
      have hxpi' : xp (u : ZMod p)⁻¹ * xp (-(u : ZMod p)⁻¹) = 1 := by rw [hxp_add, add_neg_cancel, hxp_zero]
      rw [hwui]; calc xm (-(u : ZMod p)) = (xp (-(u : ZMod p)⁻¹) * xp (u : ZMod p)⁻¹) * xm (-(u : ZMod p)) *
            (xp (u : ZMod p)⁻¹ * xp (-(u : ZMod p)⁻¹)) := by rw [hxpi, hxpi', one_mul, mul_one]
        _ = _ := by group
    rw [h1, h2, hw_eq u⁻¹]
    have hcz : xp (-(u : ZMod p)⁻¹) * z0 = z0 * xp (-(u : ZMod p)⁻¹) := Subgroup.mem_center_iff.mp (hZ_cent hz0_inZ) _
    have hcz2 : w 1 * z0 = z0 * w 1 := Subgroup.mem_center_iff.mp (hZ_cent hz0_inZ) _
    have htm : t (-u⁻¹) = t u⁻¹ * z0 := by rw [show -u⁻¹ = u⁻¹ * (-1) by rw [mul_neg_one], map_mul, ht_m1]
    rw [htm]
    calc xp (-(u : ZMod p)⁻¹) * (t u⁻¹ * w 1) * xp (-(u : ZMod p)⁻¹) * z0
        = xp (-(u : ZMod p)⁻¹) * t u⁻¹ * w 1 * (xp (-(u : ZMod p)⁻¹) * z0) := by group
      _ = xp (-(u : ZMod p)⁻¹) * t u⁻¹ * (w 1 * z0) * xp (-(u : ZMod p)⁻¹) := by rw [hcz]; group
      _ = xp (-(u : ZMod p)⁻¹) * (t u⁻¹ * z0) * w 1 * xp (-(u : ZMod p)⁻¹) := by rw [hcz2]; group
  let Φfun : SL(2, ZMod p) → D := fun A =>
    if h10 : A.1 1 0 = 0 then
      have h00_ne : A.1 0 0 ≠ 0 := fun h0 => by have hd := A.2; rw [Matrix.det_fin_two, h0, h10] at hd; simp at hd
      xp (A.1 0 1 * A.1 0 0) * t (Units.mk0 (A.1 0 0) h00_ne)
    else
      xp (A.1 0 0 * (A.1 1 0)⁻¹) * t (Units.mk0 (-A.1 1 0) (neg_ne_zero.mpr h10))⁻¹ * w 1 * xp (A.1 1 1 * (A.1 1 0)⁻¹)
  have hΦ_upper : ∀ (a : ZMod p) (u : (ZMod p)ˣ), Φfun (ep_sl a * d_sl u) = xp a * t u := fun a u => by
    have h10 : (ep_sl a * d_sl u).1 1 0 = 0 := by
      rw [sl2_val_mul_c]; simp only [ep_sl, d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [Φfun]; rw [dif_pos h10]
    have h00 : (ep_sl a * d_sl u).1 0 0 = (u : ZMod p) := by
      rw [sl2_val_mul_c]; simp only [ep_sl, d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, one_mul]
    have h01 : (ep_sl a * d_sl u).1 0 1 = a * (u : ZMod p)⁻¹ := by
      rw [sl2_val_mul_c]; simp only [ep_sl, d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add]
    have hmul : (ep_sl a * d_sl u).1 0 1 * (ep_sl a * d_sl u).1 0 0 = a := by rw [h00, h01]; field_simp [u.ne_zero]
    rw [hmul]; congr 2; exact Units.ext h00
  have hΦ_big : ∀ (a : ZMod p) (u : (ZMod p)ˣ) (b : ZMod p),
      Φfun (ep_sl a * d_sl u * w_sl 1 * ep_sl b) = xp a * t u * w 1 * xp b := fun a u b => by
    have h10 : (ep_sl a * d_sl u * w_sl 1 * ep_sl b).1 1 0 = -(u : ZMod p)⁻¹ := by
      simp only [sl2_val_mul_c]; simp only [ep_sl, d_sl, w_sl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
        Units.val_one, inv_one, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_zero]
    have h10_ne : (ep_sl a * d_sl u * w_sl 1 * ep_sl b).1 1 0 ≠ 0 := by rw [h10]; exact neg_ne_zero.mpr (inv_ne_zero u.ne_zero)
    dsimp only [Φfun]; rw [dif_neg h10_ne]
    have h00 : (ep_sl a * d_sl u * w_sl 1 * ep_sl b).1 0 0 = -(a * (u : ZMod p)⁻¹) := by
      simp only [sl2_val_mul_c]; simp only [ep_sl, d_sl, w_sl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
        Units.val_one, inv_one, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_zero]
    have h11 : (ep_sl a * d_sl u * w_sl 1 * ep_sl b).1 1 1 = -(b * (u : ZMod p)⁻¹) := by
      simp only [sl2_val_mul_c]; simp only [ep_sl, d_sl, w_sl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
        Units.val_one, inv_one, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_zero]; ring
    have ha' : (ep_sl a * d_sl u * w_sl 1 * ep_sl b).1 0 0 * ((ep_sl a * d_sl u * w_sl 1 * ep_sl b).1 1 0)⁻¹ = a := by
      rw [h00, h10]; field_simp [u.ne_zero]
    have hb' : (ep_sl a * d_sl u * w_sl 1 * ep_sl b).1 1 1 * ((ep_sl a * d_sl u * w_sl 1 * ep_sl b).1 1 0)⁻¹ = b := by
      rw [h11, h10]; field_simp [u.ne_zero]
    have hu' : (Units.mk0 (-(ep_sl a * d_sl u * w_sl 1 * ep_sl b).1 1 0) (neg_ne_zero.mpr h10_ne))⁻¹ = u := by
      apply Units.ext; rw [Units.val_inv_eq_inv_val]; change (-((ep_sl a * d_sl u * w_sl 1 * ep_sl b).1 1 0))⁻¹ = (u : ZMod p)
      rw [h10, neg_neg, inv_inv]
    rw [ha', hb', hu']
  have hbruhat_decomp : ∀ B : SL(2, ZMod p),
      (∃ a u, B = ep_sl a * d_sl u) ∨ (∃ a u b, B = ep_sl a * d_sl u * w_sl 1 * ep_sl b) := fun B => by
    by_cases h10 : B.1 1 0 = 0
    · left
      have h00_ne : B.1 0 0 ≠ 0 := fun h0 => by have hd := B.2; rw [Matrix.det_fin_two, h0, h10] at hd; simp at hd
      let u : (ZMod p)ˣ := Units.mk0 (B.1 0 0) h00_ne
      have h11 : B.1 1 1 = (u : ZMod p)⁻¹ := by
        have hd := B.2; rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
        apply mul_left_cancel₀ h00_ne; rw [hd]; change 1 = B.1 0 0 * (B.1 0 0)⁻¹; exact (mul_inv_cancel₀ h00_ne).symm
      refine ⟨B.1 0 1 * B.1 0 0, u, Subtype.ext (by
        simp only [sl2_val_mul_c]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [ep_sl, d_sl, u, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false, Units.val_mk0,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, h10, h11] <;> field_simp [h00_ne])⟩
    · right
      let u : (ZMod p)ˣ := (Units.mk0 (-B.1 1 0) (neg_ne_zero.mpr h10))⁻¹
      refine ⟨B.1 0 0 * (B.1 1 0)⁻¹, u, B.1 1 1 * (B.1 1 0)⁻¹, Subtype.ext (by
        have hd := B.2; rw [Matrix.det_fin_two] at hd
        simp only [sl2_val_mul_c]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [ep_sl, d_sl, w_sl, u, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
            Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
            Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one, inv_one, inv_neg, inv_inv,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_neg] <;>
          field_simp [h10] <;>
          first | linear_combination hd | linear_combination -hd | linear_combination -2 * hd | ring)⟩
  -- Verify the 3 left-multiplication rules for Φfun:
  have hΦ_mul_ep : ∀ (c : ZMod p) (B : SL(2, ZMod p)), Φfun (ep_sl c * B) = xp c * Φfun B := fun c B => by
    rcases hbruhat_decomp B with ⟨a, u, rfl⟩ | ⟨a, u, b, rfl⟩
    · rw [← mul_assoc, hep_mul, hΦ_upper, hΦ_upper, ← mul_assoc, hxp_add]
    · rw [← mul_assoc (ep_sl c), ← mul_assoc (ep_sl c), ← mul_assoc (ep_sl c), hep_mul, hΦ_big, hΦ_big, ← hxp_add]; group
  have hΦ_mul_d : ∀ (v : (ZMod p)ˣ) (B : SL(2, ZMod p)), Φfun (d_sl v * B) = t v * Φfun B := fun v B => by
    have hd_conj : ∀ a : ZMod p, d_sl v * ep_sl a = ep_sl ((v : ZMod p) ^ 2 * a) * d_sl v := fun a => Subtype.ext (by
      simp only [sl2_val_mul_c]; ext i j
      rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
        simp only [d_sl, ep_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] <;> field_simp [v.ne_zero] <;> ring)
    have hd_mul : ∀ u : (ZMod p)ˣ, d_sl v * d_sl u = d_sl (v * u) := fun u => Subtype.ext (by
      simp only [sl2_val_mul_c]; ext i j
      rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
        simp only [d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
          mul_zero, zero_mul, add_zero, zero_add, Units.val_mul, mul_inv, mul_comm])
    have ht_swap : ∀ a : ZMod p, t v * xp a = xp ((v : ZMod p) ^ 2 * a) * t v := fun a => by
      rw [← ht_xp v a]; group
    rcases hbruhat_decomp B with ⟨a, u, rfl⟩ | ⟨a, u, b, rfl⟩
    · rw [← mul_assoc, hd_conj, mul_assoc, hd_mul, hΦ_upper, hΦ_upper, ← mul_assoc, ht_swap, mul_assoc, map_mul]
    · rw [← mul_assoc (d_sl v), ← mul_assoc (d_sl v), ← mul_assoc (d_sl v), hd_conj, mul_assoc (ep_sl _), hd_mul, hΦ_big, hΦ_big]
      calc xp ((v : ZMod p) ^ 2 * a) * t (v * u) * w 1 * xp b
          = (xp ((v : ZMod p) ^ 2 * a) * t v) * t u * w 1 * xp b := by rw [map_mul]; group
        _ = t v * (xp a * t u * w 1 * xp b) := by rw [← ht_swap a]; group
  have hΦ_mul_w1 : ∀ B : SL(2, ZMod p), Φfun (w_sl 1 * B) = w 1 * Φfun B := fun B => by
    have hw_d : ∀ u : (ZMod p)ˣ, w_sl 1 * d_sl u = d_sl u⁻¹ * w_sl 1 := fun u => Subtype.ext (by
      simp only [sl2_val_mul_c]; ext i j
      rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
        simp only [w_sl, d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false, Units.val_one, inv_one,
          Units.val_inv_eq_inv_val, inv_inv, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
          mul_neg, neg_mul, neg_zero])
    have hw_sq_sl : w_sl 1 * w_sl 1 = d_sl (-1) := Subtype.ext (by
      simp only [sl2_val_mul_c]; ext i j
      rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
        simp only [w_sl, d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false, Units.val_one, Units.val_neg,
          inv_one, inv_neg, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_zero])
    have hw_swap : ∀ u : (ZMod p)ˣ, w 1 * t u = t u⁻¹ * w 1 := fun u => by rw [← ht_w1 u]; group
    have ht_swap : ∀ (v : (ZMod p)ˣ) (c : ZMod p), t v * xp c = xp ((v : ZMod p) ^ 2 * c) * t v := fun v c => by
      rw [← ht_xp v c]; group
    have hxp_swap : ∀ (v : (ZMod p)ˣ) (c : ZMod p), xp c * t v = t v * xp (((v : ZMod p)⁻¹) ^ 2 * c) := fun v c => by
      have h1 := ht_swap v (((v : ZMod p)⁻¹) ^ 2 * c)
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ v.ne_zero, one_pow, one_mul] at h1
      exact h1.symm
    rcases hbruhat_decomp B with ⟨a, u, rfl⟩ | ⟨a, u, b, rfl⟩
    · have hmat : w_sl 1 * (ep_sl a * d_sl u) =
          ep_sl 0 * d_sl u⁻¹ * w_sl 1 * ep_sl (((u : ZMod p)⁻¹) ^ 2 * a) := Subtype.ext (by
        simp only [sl2_val_mul_c]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [w_sl, ep_sl, d_sl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
            Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
            Units.val_one, inv_one, Units.val_inv_eq_inv_val, inv_inv,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_neg] <;>
          field_simp [u.ne_zero] <;> ring)
      rw [hmat, hΦ_big, hΦ_upper, hxp_zero, one_mul, hxp_swap u a]
      calc t u⁻¹ * w 1 * xp (((u : ZMod p)⁻¹) ^ 2 * a)
          = (t u⁻¹ * w 1) * xp (((u : ZMod p)⁻¹) ^ 2 * a) := rfl
        _ = (w 1 * t u) * xp (((u : ZMod p)⁻¹) ^ 2 * a) := by rw [hw_swap u]
        _ = w 1 * (t u * xp (((u : ZMod p)⁻¹) ^ 2 * a)) := by group
    · by_cases ha0 : a = 0
      · subst ha0
        have hmat0 : w_sl 1 * (ep_sl 0 * d_sl u * w_sl 1 * ep_sl b) =
            ep_sl (((u : ZMod p)⁻¹) ^ 2 * b) * d_sl (-u⁻¹) := Subtype.ext (by
          simp only [sl2_val_mul_c]; ext i j
          rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
            simp only [w_sl, ep_sl, d_sl, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
              Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
              Units.val_one, Units.val_neg, inv_one, inv_neg, Units.val_inv_eq_inv_val, inv_inv,
              mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_neg] <;>
            field_simp [u.ne_zero] <;> ring)
        rw [hmat0, hΦ_upper, hΦ_big, hxp_zero, one_mul]
        have htm : t (-u⁻¹) = t u⁻¹ * z0 := by rw [show -u⁻¹ = u⁻¹ * (-1) by rw [mul_neg_one], map_mul, ht_m1]
        have h1 : t (-u⁻¹) * xp b = xp (((u : ZMod p)⁻¹) ^ 2 * b) * t (-u⁻¹) := by
          rw [ht_swap]; simp only [Units.val_neg, Units.val_inv_eq_inv_val, neg_sq]
        calc xp (((u : ZMod p)⁻¹) ^ 2 * b) * t (-u⁻¹)
            = t (-u⁻¹) * xp b := h1.symm
          _ = t u⁻¹ * z0 * xp b := by rw [htm]
          _ = t u⁻¹ * (w 1) ^ 2 * xp b := by rw [hw_sq]
          _ = (t u⁻¹ * w 1) * w 1 * xp b := by rw [sq]; group
          _ = (w 1 * t u) * w 1 * xp b := by rw [hw_swap u]
          _ = w 1 * (t u * w 1 * xp b) := by group
      · let au : (ZMod p)ˣ := Units.mk0 a ha0
        have hau_val : (au : ZMod p) = a := rfl
        have hmat1 : w_sl 1 * (ep_sl a * d_sl u * w_sl 1 * ep_sl b) =
            ep_sl (-a⁻¹) * d_sl (-au⁻¹ * u) * w_sl 1 * ep_sl (b - (u : ZMod p) ^ 2 * a⁻¹) := Subtype.ext (by
          simp only [sl2_val_mul_c]; ext i j
          rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
            simp only [w_sl, ep_sl, d_sl, au, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
              Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
              Units.val_one, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
              inv_one, inv_neg, inv_inv, mul_inv, mul_zero, zero_mul, add_zero, zero_add,
              mul_one, one_mul, mul_neg, neg_mul, neg_neg] <;> field_simp [u.ne_zero, ha0] <;> ring)
        rw [hmat1, hΦ_big, hΦ_big]
        have htu_w1 : t u * w 1 = w 1 * t u⁻¹ := by have := hw_swap u⁻¹; rw [inv_inv] at this; exact this.symm
        have hbr := hbruhat_id au
        rw [hau_val] at hbr
        have hcomb : ((u : ZMod p) ^ 2) * (-a⁻¹ + ((u : ZMod p)⁻¹) ^ 2 * b) = b - (u : ZMod p) ^ 2 * a⁻¹ := by
          field_simp [u.ne_zero, ha0]; ring
        calc xp (-a⁻¹) * t (-au⁻¹ * u) * w 1 * xp (b - (u : ZMod p) ^ 2 * a⁻¹)
            = xp (-a⁻¹) * t (-au⁻¹) * (t u * w 1) * xp ((u : ZMod p) ^ 2 * (-a⁻¹ + ((u : ZMod p)⁻¹) ^ 2 * b)) := by
                rw [map_mul, hcomb]; group
          _ = xp (-a⁻¹) * t (-au⁻¹) * w 1 * (t u⁻¹ * xp ((u : ZMod p) ^ 2 * (-a⁻¹ + ((u : ZMod p)⁻¹) ^ 2 * b))) := by
                rw [htu_w1]; group
          _ = xp (-a⁻¹) * t (-au⁻¹) * w 1 * (xp (-a⁻¹ + ((u : ZMod p)⁻¹) ^ 2 * b) * t u⁻¹) := by
                rw [hxp_swap u⁻¹]; simp only [Units.val_inv_eq_inv_val, inv_inv]
          _ = (xp (-a⁻¹) * t (-au⁻¹) * w 1 * xp (-a⁻¹)) * (xp (((u : ZMod p)⁻¹) ^ 2 * b) * t u⁻¹) := by
                rw [← hxp_add]; group
          _ = (w 1 * xp a * w 1) * (t u⁻¹ * xp b) := by
                rw [← hbr, ht_swap u⁻¹ b]; simp only [Units.val_inv_eq_inv_val]
          _ = w 1 * xp a * (w 1 * t u⁻¹) * xp b := by group
          _ = w 1 * (xp a * t u * w 1 * xp b) := by rw [← htu_w1]; group
  -- Now Φfun is a MonoidHom SL(2, ZMod p) →* D!
  have hΦ_mul : ∀ A B : SL(2, ZMod p), Φfun (A * B) = Φfun A * Φfun B := fun A B => by
    rcases hbruhat_decomp A with ⟨a, u, rfl⟩ | ⟨a, u, b, rfl⟩
    · rw [mul_assoc, hΦ_mul_ep, hΦ_mul_d, hΦ_upper, mul_assoc]
    · rw [mul_assoc (ep_sl a * d_sl u * w_sl 1), mul_assoc (ep_sl a * d_sl u), mul_assoc (ep_sl a),
        hΦ_mul_ep, hΦ_mul_d, hΦ_mul_w1, hΦ_mul_ep, hΦ_big]; group
  have hΦ_one : Φfun 1 = 1 := by
    have h1 : (1 : SL(2, ZMod p)) = ep_sl 0 * d_sl 1 := Subtype.ext (by
      simp only [sl2_val_mul_c]; ext i j
      rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
        simp only [ep_sl, d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm,
          ite_true, ite_false, Units.val_one, inv_one, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul])
    rw [h1, hΦ_upper, hxp_zero, map_one, one_mul]
  let Φ : SL(2, ZMod p) →* D := { toFun := Φfun, map_one' := hΦ_one, map_mul' := hΦ_mul }
  have hπ_Φ : ∀ A : SL(2, ZMod p), π (Φ A) = QuotientGroup.mk A := fun A => by
    rcases hbruhat_decomp A with ⟨a, u, rfl⟩ | ⟨a, u, b, rfl⟩
    · change π (Φfun (ep_sl a * d_sl u)) = _
      rw [hΦ_upper, map_mul, hxp_π, ht_π, ← QuotientGroup.mk_mul]
    · change π (Φfun (ep_sl a * d_sl u * w_sl 1 * ep_sl b)) = _
      rw [hΦ_big, map_mul, map_mul, map_mul, hxp_π, ht_π, hw_π, hxp_π,
        ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]; intro A hA
    have hq1 : (QuotientGroup.mk A : PSL(2, ZMod p)) = 1 := by rw [← hπ_Φ A, hA, map_one]
    have hcent := (QuotientGroup.eq_one_iff A).mp hq1
    have hA_cases : A = 1 ∨ A = -1 := by
      have hcomm := Subgroup.mem_center_iff.mp hcent
      have h1 : (ep_sl 1).1 * A.1 = A.1 * (ep_sl 1).1 := congr_arg Subtype.val (hcomm (ep_sl 1))
      have h2 : (em_sl 1).1 * A.1 = A.1 * (em_sl 1).1 := congr_arg Subtype.val (hcomm (em_sl 1))
      have h10 : A.1 1 0 = 0 := by have := congr_fun (congr_fun h1 1) 1; simp [ep_sl, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
      have h01 : A.1 0 1 = 0 := by have := congr_fun (congr_fun h2 0) 0; simp [em_sl, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
      have hdiag : A.1 0 0 = A.1 1 1 := by have := congr_fun (congr_fun h1 0) 1; simp [ep_sl, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; exact this.symm
      have hsq : A.1 0 0 ^ 2 = 1 := by have hd := A.2; rw [Matrix.det_fin_two, h01, h10, ← hdiag] at hd; linear_combination hd
      rcases sq_eq_one_iff.mp hsq with h00 | h00
      · left; apply Subtype.ext; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [h01, h10, ← hdiag, h00]
      · right; apply Subtype.ext; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [h01, h10, ← hdiag, h00]
    rcases hA_cases with rfl | rfl
    · rfl
    · exfalso
      have hm1 : (-1 : SL(2, ZMod p)) = ep_sl 0 * d_sl (-1) := Subtype.ext (by
        simp only [sl2_val_mul_c]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [ep_sl, d_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
            Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply, Matrix.one_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, if_pos rfl,
            if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
            Units.val_neg, Units.val_one, inv_neg, inv_one, mul_zero, zero_mul, add_zero, zero_add,
            mul_one, one_mul, neg_zero])
      have hΦm1 : Φ (-1) = z0 := by change Φfun (-1) = z0; rw [hm1, hΦ_upper, hxp_zero, one_mul, ht_m1]
      exact hz0_ne (hΦm1.symm.trans hA)
  have hΦ_bij : Function.Bijective Φ := by
    have hcard_D : Nat.card D = 2 * Nat.card (PSL(2, ZMod p)) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [Nat.card_congr eQ.toEquiv, hZ_card2, mul_comm] at h1; exact h1
    have hcard_SL : Nat.card (SL(2, ZMod p)) = 2 * Nat.card (PSL(2, ZMod p)) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL(2, ZMod p)))
      have hcZ : Nat.card (Subgroup.center (SL(2, ZMod p))) = 2 := by
        have hcent_eq : Subgroup.center (SL(2, ZMod p)) =
            { carrier := {1, -1}
              one_mem' := Or.inl rfl
              mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
              inv_mem' := by rintro a (rfl | rfl) <;> simp } := by
          ext A; constructor
          · intro hA
            have hcomm := Subgroup.mem_center_iff.mp hA
            have h1' : (ep_sl 1).1 * A.1 = A.1 * (ep_sl 1).1 := congr_arg Subtype.val (hcomm (ep_sl 1))
            have h2' : (em_sl 1).1 * A.1 = A.1 * (em_sl 1).1 := congr_arg Subtype.val (hcomm (em_sl 1))
            have h10 : A.1 1 0 = 0 := by have := congr_fun (congr_fun h1' 1) 1; simp [ep_sl, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
            have h01 : A.1 0 1 = 0 := by have := congr_fun (congr_fun h2' 0) 0; simp [em_sl, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
            have hdiag : A.1 0 0 = A.1 1 1 := by have := congr_fun (congr_fun h1' 0) 1; simp [ep_sl, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; exact this.symm
            have hsq : A.1 0 0 ^ 2 = 1 := by have hd := A.2; rw [Matrix.det_fin_two, h01, h10, ← hdiag] at hd; linear_combination hd
            rcases sq_eq_one_iff.mp hsq with h00 | h00
            · left; apply Subtype.ext; ext i j
              rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [h01, h10, ← hdiag, h00]
            · right; apply Subtype.ext; ext i j
              rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [h01, h10, ← hdiag, h00]
          · rintro (rfl | rfl)
            · exact (Subgroup.center _).one_mem
            · exact Subgroup.mem_center_iff.mpr fun X => by apply Subtype.ext; simp [sl2_val_mul_c]
        have hm1_ne : (-1 : SL(2, ZMod p)) ≠ 1 := fun h => h2ne0 (by
          have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0; simp at this; linear_combination -this)
        have h1Z : (1 : SL(2, ZMod p)) ∈ Subgroup.center (SL(2, ZMod p)) := hcent_eq.symm ▸ Or.inl rfl
        have hm1Z : (-1 : SL(2, ZMod p)) ∈ Subgroup.center (SL(2, ZMod p)) := hcent_eq.symm ▸ Or.inr rfl
        let f : Fin 2 ≃ Subgroup.center (SL(2, ZMod p)) :=
          Equiv.ofBijective (fun i => if i = 0 then ⟨1, h1Z⟩ else ⟨-1, hm1Z⟩)
            ⟨fun a b hab => by fin_cases a <;> fin_cases b <;> dsimp only at hab <;> simp [Subtype.mk.injEq, hm1_ne, hm1_ne.symm] at hab ⊢,
             fun ⟨x, hx⟩ => by
               rw [hcent_eq] at hx; rcases hx with rfl | rfl
               · exact ⟨0, by simp⟩
               · exact ⟨1, by simp⟩⟩
        rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [hcZ, mul_comm] at h1; exact h1
    let _ : Fintype (SL(2, ZMod p)) := Fintype.ofFinite _
    let _ : Fintype D := Fintype.ofFinite _
    exact (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_SL, hcard_D]⟩
  exact ⟨hZ_card2, ⟨(MulEquiv.ofBijective Φ hΦ_bij).symm⟩⟩

/-- `ZMod p ≃+* GaloisField p 1` for every prime `p`. -/
def zmodEquivGaloisField1 (p : ℕ) [Fact p.Prime] : ZMod p ≃+* GaloisField p 1 := by
  let _ : Fintype (GaloisField p 1) := Fintype.ofFinite _
  refine RingEquiv.ofBijective (algebraMap (ZMod p) (GaloisField p 1)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨RingHom.injective _, ?_⟩
  rw [ZMod.card, ← Nat.card_eq_fintype_card, GaloisField.card p 1 (by decide), pow_one]

/-- `PSL(2, ZMod p) ≃* PSL(2, GaloisField p 1)` for every prime `p`. -/
def psl2ZModEquivGaloisField1 (p : ℕ) [Fact p.Prime] :
    PSL(2, ZMod p) ≃* PSL(2, GaloisField p 1) := by
  let eK := zmodEquivGaloisField1 p
  let eSL : SL(2, ZMod p) ≃* SL(2, GaloisField p 1) :=
    { toFun := Matrix.SpecialLinearGroup.map eK.toRingHom
      invFun := Matrix.SpecialLinearGroup.map eK.symm.toRingHom
      left_inv := fun A => Subtype.ext (by ext i j; exact eK.symm_apply_apply (A.1 i j))
      right_inv := fun A => Subtype.ext (by ext i j; exact eK.apply_symm_apply (A.1 i j))
      map_mul' := fun A B => map_mul _ A B }
  exact QuotientGroup.congr (Subgroup.center _) (Subgroup.center _) eSL (by
    ext x; simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ g
      have := congr_arg eSL (hy (eSL.symm g)); simpa [map_mul] using this
    · intro hx; refine ⟨eSL.symm x, fun g => ?_, by simp⟩
      have := congr_arg eSL.symm (hx (eSL g)); simpa [map_mul] using this)

/-- `PGL(2, ZMod p) ≃* PGL(2, GaloisField p 1)` for every prime `p`. -/
def pgl2ZModEquivGaloisField1 (p : ℕ) [Fact p.Prime] :
    PGL(2, ZMod p) ≃* PGL(2, GaloisField p 1) := by
  let eK := zmodEquivGaloisField1 p
  let eGL : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) ≃*
      Matrix.GeneralLinearGroup (Fin 2) (GaloisField p 1) :=
    Units.mapEquiv eK.mapMatrix.toMulEquiv
  exact QuotientGroup.congr (Subgroup.center _) (Subgroup.center _) eGL (by
    ext x; simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ g
      have := congr_arg eGL (hy (eGL.symm g)); simpa [map_mul] using this
    · intro hx; refine ⟨eGL.symm x, fun g => ?_, by simp⟩
      have := congr_arg eGL.symm (hx (eGL g)); simpa [map_mul] using this)

/-- `PGL(2, ZMod 5) ≃* Equiv.Perm (Fin 5)` (delegated to `pgl_five_symmetric` in `PSL2Analysis`). -/
lemma pgl2_5_mulEquiv_S5 (_hATLAS : ATLASThinGroupFacts) :
    Nonempty (PGL(2, ZMod 5) ≃* Equiv.Perm (Fin 5)) :=
  pgl_five_symmetric

/-- `PSL(2, GaloisField 2 2) ≃* PSL(2, ZMod 5)` (both are the commutator subgroup of `S_5`). -/
lemma psl2_4_mulEquiv_psl2_5 (hATLAS : ATLASThinGroupFacts) :
    Nonempty (PSL(2, GaloisField 2 2) ≃* PSL(2, ZMod 5)) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨e1⟩ := symmetric_five_field_extension
  obtain ⟨e2⟩ := pgl2_5_mulEquiv_S5 hATLAS
  let e : PSL2FieldExt 2 ≃* PGL(2, ZMod 5) := e1.symm.trans e2.symm
  -- commutator (PSL2FieldExt 2) = inl.range ≃* PSL(2, 𝔽_4) and commutator (PGL_2(5)) = toPGL.range ≃* PSL_2(5)!
  have hS4_simple : IsSimpleGroup (PSL(2, GaloisField 2 2)) := (hATLAS.2.2.2.2.2.2 2 2 (by decide) (by decide)).1
  have hS4_ns : ¬ Group.IsSolvable (PSL(2, GaloisField 2 2)) := (hATLAS.2.2.2.2.2.2 2 2 (by decide) (by decide)).2
  have hS5_simple : IsSimpleGroup (PSL(2, ZMod 5)) :=
    (psl2ZModEquivGaloisField1 5).isSimpleGroup_iff.mpr (hATLAS.2.2.2.2.2.2 5 1 (by decide) (by decide)).1
  have hS5_ns : ¬ Group.IsSolvable (PSL(2, ZMod 5)) := fun hs =>
    (hATLAS.2.2.2.2.2.2 5 1 (by decide) (by decide)).2
      (Group.isSolvable_of_surjective (f := (psl2ZModEquivGaloisField1 5).toMonoidHom)
        (psl2ZModEquivGaloisField1 5).surjective)
  have hcomm_left : commutator (PSL2FieldExt 2) = SemidirectProduct.inl.range := by
    have hle : commutator (PSL2FieldExt 2) ≤ SemidirectProduct.inl.range := by
      let rHom : PSL2FieldExt 2 →* Multiplicative (ZMod 2) := SemidirectProduct.rightHom
      have hker : rHom.ker = SemidirectProduct.inl.range := by
        ext x; simp only [rHom, MonoidHom.mem_ker, SemidirectProduct.rightHom_eq_right, MonoidHom.mem_range]
        constructor
        · intro hx; exact ⟨x.left, SemidirectProduct.ext rfl hx.symm⟩
        · rintro ⟨a, rfl⟩; rfl
      rw [← hker]
      exact Abelianization.commutator_subset_ker rHom
    have hperf : commutator (PSL(2, GaloisField 2 2)) = ⊤ := by
      rcases hS4_simple.eq_bot_or_eq_top_of_normal (commutator (PSL(2, GaloisField 2 2))) with hb | ht
      · exfalso; apply hS4_ns
        haveI hcomm : IsMulCommutative (PSL(2, GaloisField 2 2)) := ⟨⟨fun a b => by
          have h1 : a * b * a⁻¹ * b⁻¹ ∈ commutator (PSL(2, GaloisField 2 2)) := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
          rw [hb, Subgroup.mem_bot] at h1; calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
            _ = b * a := by rw [h1, one_mul]⟩⟩
        exact isSolvable_of_comm
      · exact ht
    refine le_antisymm hle ?_
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ commutator (PSL(2, GaloisField 2 2)) := hperf.symm ▸ Subgroup.mem_top x
    have hmap : Subgroup.map SemidirectProduct.inl (commutator (PSL(2, GaloisField 2 2))) ≤
        commutator (PSL2FieldExt 2) :=
      Subgroup.map_le_iff_le_comap.mpr (Subgroup.commutator_le.mpr fun a _ b _ => by
        rw [Subgroup.mem_comap, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    exact hmap ⟨x, hx, rfl⟩
  have hcomm_right : commutator (PGL(2, ZMod 5)) = Matrix.ProjectiveSpecialLinearGroup.toPGL.range := by
    have hcard_PGL : Nat.card (PGL(2, ZMod 5)) = 120 := by
      rw [Nat.card_congr (pgl2ZModEquivGaloisField1 5).toEquiv, card_PGL2_field (GaloisField 5 1), GaloisField.card 5 1 (by decide)]; norm_num
    have hcard_PSL : Nat.card (PSL(2, ZMod 5)) = 60 := by
      have h25 : (2 : ZMod 5) ≠ 0 := by
        intro h; have hv : (2 : ZMod 5).val = (0 : ZMod 5).val := congr_arg ZMod.val h
        rw [ZMod.val_zero, show (2 : ZMod 5).val = 2 from rfl] at hv; omega
      have h1 := (card_PSL2_field_odd (ZMod 5) h25).1
      rw [Nat.card_zmod] at h1; omega
    have htoPGL_inj : Function.Injective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 5)) :=
      Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
    have hidx2 : (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 5)).range.index = 2 := by
      have h1 := Subgroup.index_mul_card (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 5)).range
      have hrc : Nat.card (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 5)).range = 60 := by
        rw [← Nat.card_congr (MulEquiv.ofBijective _ ⟨fun a b h => htoPGL_inj (congr_arg Subtype.val h),
          MonoidHom.rangeRestrict_surjective _⟩).toEquiv, hcard_PSL]
      rw [hrc, hcard_PGL] at h1; omega
    have hnorm : (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 5)).range.Normal :=
      Subgroup.normal_of_index_eq_two hidx2
    have hle : commutator (PGL(2, ZMod 5)) ≤ (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 5)).range := by
      have hq2 : Nat.card (PGL(2, ZMod 5) ⧸ (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 5)).range) = 2 := hidx2
      have hq_cyc : IsCyclic (PGL(2, ZMod 5) ⧸ (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 5)).range) :=
        isCyclic_of_prime_card (p := 2) hq2
      have hq_comm : IsMulCommutative (PGL(2, ZMod 5) ⧸ (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 5)).range) := inferInstance
      letI : CommGroup (PGL(2, ZMod 5) ⧸ (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 5)).range) :=
        { (inferInstance : Group _) with mul_comm := hq_comm.is_comm.comm }
      rw [← QuotientGroup.ker_mk' (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 5)).range]
      exact Abelianization.commutator_subset_ker (QuotientGroup.mk' _)
    have hperf : commutator (PSL(2, ZMod 5)) = ⊤ := by
      rcases hS5_simple.eq_bot_or_eq_top_of_normal (commutator (PSL(2, ZMod 5))) with hb | ht
      · exfalso; apply hS5_ns
        haveI hcomm : IsMulCommutative (PSL(2, ZMod 5)) := ⟨⟨fun a b => by
          have h1 : a * b * a⁻¹ * b⁻¹ ∈ commutator (PSL(2, ZMod 5)) := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
          rw [hb, Subgroup.mem_bot] at h1; calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
            _ = b * a := by rw [h1, one_mul]⟩⟩
        exact isSolvable_of_comm
      · exact ht
    refine le_antisymm hle ?_
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ commutator (PSL(2, ZMod 5)) := hperf.symm ▸ Subgroup.mem_top x
    have hmap : Subgroup.map Matrix.ProjectiveSpecialLinearGroup.toPGL (commutator (PSL(2, ZMod 5))) ≤
        commutator (PGL(2, ZMod 5)) :=
      Subgroup.map_le_iff_le_comap.mpr (Subgroup.commutator_le.mpr fun a _ b _ => by
        rw [Subgroup.mem_comap, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    exact hmap ⟨x, hx, rfl⟩
  have he_comm : (commutator (PSL2FieldExt 2)).map e.toMonoidHom = commutator (PGL(2, ZMod 5)) := by
    apply le_antisymm
    · exact (map_commutator_le_c e.toMonoidHom ⊤ ⊤).trans (Subgroup.commutator_mono le_top le_top)
    · intro y hy
      exact ⟨e.symm y, ((map_commutator_le_c e.symm.toMonoidHom ⊤ ⊤).trans (Subgroup.commutator_mono le_top le_top)) ⟨y, hy, rfl⟩,
        e.apply_symm_apply y⟩
  have htoPGL_inj : Function.Injective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod 5)) :=
    Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  let eL : PSL(2, GaloisField 2 2) ≃* commutator (PSL2FieldExt 2) :=
    (MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
      ⟨fun a b h => SemidirectProduct.inl_injective (congr_arg Subtype.val h),
       MonoidHom.rangeRestrict_surjective _⟩).trans (MulEquiv.subgroupCongr hcomm_left.symm)
  let eR : commutator (PGL(2, ZMod 5)) ≃* PSL(2, ZMod 5) :=
    (MulEquiv.subgroupCongr hcomm_right).trans
      (MulEquiv.ofBijective Matrix.ProjectiveSpecialLinearGroup.toPGL.rangeRestrict
        ⟨fun a b h => htoPGL_inj (congr_arg Subtype.val h),
         MonoidHom.rangeRestrict_surjective _⟩).symm
  let eM : commutator (PSL2FieldExt 2) ≃* commutator (PGL(2, ZMod 5)) :=
    (e.subgroupMap (commutator (PSL2FieldExt 2))).trans (MulEquiv.subgroupCongr he_comm)
  exact ⟨(eL.trans eM).trans eR⟩

set_option maxHeartbeats 1600000 in
/-- **Index-2 Extension of `SL_2(p)` (`p ≥ 5` prime)**: if `G` satisfies Condition `(F)`, has normal
subgroup `D ≃* SL(2, ZMod p)` of index `2`, and `C_G(D) ≤ D`, then `G ≃* TwoMinusPGL2 p`. -/
private lemma twoMinusPGL2_of_index2_SL2 {G : Type*} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (hF : HasConditionF G) (D : Subgroup G) [D.Normal]
    (hidx2 : D.index = 2) (hCD : Subgroup.centralizer (D : Set G) ≤ D)
    (eD : SL(2, ZMod p) ≃* D) :
    Nonempty (G ≃* TwoMinusPGL2 p) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hg_nonsq : ¬ ∃ c : (ZMod p)ˣ, c ^ 2 = g := by
    rintro ⟨c, hc⟩
    have hpow : g ^ ((p - 1) / 2) = 1 := by
      rw [← hc, ← pow_mul, mul_comm 2, Nat.div_mul_cancel (by rcases hp_odd with ⟨k, hk⟩; omega)]
      rw [← ZMod.card_units]; exact pow_card_eq_one
    have hd := orderOf_dvd_of_pow_eq_one hpow; rw [hord_g] at hd
    have hle := Nat.le_of_dvd (by omega) hd; omega
  -- Diagonal conjugation automorphism conjDiag u on SL(2, ZMod p): diag(u, 1) * A * diag(u⁻¹, 1)!
  let conjDiag (u : (ZMod p)ˣ) : MulAut (SL(2, ZMod p)) :=
    { toFun := fun A => ⟨Matrix.of ![![A.1 0 0, (u : ZMod p) * A.1 0 1], ![(u : ZMod p)⁻¹ * A.1 1 0, A.1 1 1]], by
        rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hd : (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 * (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 -
            (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 * (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 1 := by
          have := A.2; rwa [Matrix.det_fin_two] at this
        have : (u : ZMod p) * A.1 0 1 * ((u : ZMod p)⁻¹ * A.1 1 0) = A.1 0 1 * A.1 1 0 := by
          calc _ = ((u : ZMod p) * (u : ZMod p)⁻¹) * (A.1 0 1 * A.1 1 0) := by ring
            _ = A.1 0 1 * A.1 1 0 := by rw [mul_inv_cancel₀ u.ne_zero, one_mul]
        rw [this]; exact hd⟩
      invFun := fun A => ⟨Matrix.of ![![A.1 0 0, (u : ZMod p)⁻¹ * A.1 0 1], ![(u : ZMod p) * A.1 1 0, A.1 1 1]], by
        rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hd : (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 * (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 -
            (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 * (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 1 := by
          have := A.2; rwa [Matrix.det_fin_two] at this
        have : (u : ZMod p)⁻¹ * A.1 0 1 * ((u : ZMod p) * A.1 1 0) = A.1 0 1 * A.1 1 0 := by
          calc _ = ((u : ZMod p)⁻¹ * (u : ZMod p)) * (A.1 0 1 * A.1 1 0) := by ring
            _ = A.1 0 1 * A.1 1 0 := by rw [inv_mul_cancel₀ u.ne_zero, one_mul]
        rw [this]; exact hd⟩
      left_inv := fun A => Subtype.ext (by
        ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            inv_mul_cancel_left₀ u.ne_zero, mul_inv_cancel_left₀ u.ne_zero])
      right_inv := fun A => Subtype.ext (by
        ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            inv_mul_cancel_left₀ u.ne_zero, mul_inv_cancel_left₀ u.ne_zero])
      map_mul' := fun A B => Subtype.ext (by
        change (Matrix.of ![![(A.1 * B.1) 0 0, (u : ZMod p) * (A.1 * B.1) 0 1],
          ![(u : ZMod p)⁻¹ * (A.1 * B.1) 1 0, (A.1 * B.1) 1 1]]) =
          (Matrix.of ![![A.1 0 0, (u : ZMod p) * A.1 0 1], ![(u : ZMod p)⁻¹ * A.1 1 0, A.1 1 1]]) *
          (Matrix.of ![![B.1 0 0, (u : ZMod p) * B.1 0 1], ![(u : ZMod p)⁻¹ * B.1 1 0, B.1 1 1]])
        ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.tail_cons] <;> field_simp [u.ne_zero] <;> ring) }
  have hconjDiag_val : ∀ (u : (ZMod p)ˣ) (A : SL(2, ZMod p)),
      (conjDiag u A).1 = Matrix.of ![![A.1 0 0, (u : ZMod p) * A.1 0 1], ![(u : ZMod p)⁻¹ * A.1 1 0, A.1 1 1]] := fun _ _ => rfl
  have hconjDiag_symm_val : ∀ (u : (ZMod p)ˣ) (A : SL(2, ZMod p)),
      ((conjDiag u).symm A).1 = Matrix.of ![![A.1 0 0, (u : ZMod p)⁻¹ * A.1 0 1], ![(u : ZMod p) * A.1 1 0, A.1 1 1]] := fun _ _ => rfl
  -- Helper: any two automorphisms of SL(2, ZMod p) agreeing mod {±1} are EQUAL!
  have haut_sl2_eq_of_mod_center : ∀ α β : MulAut (SL(2, ZMod p)),
      (∀ A : SL(2, ZMod p), (QuotientGroup.mk (α A) : PSL(2, ZMod p)) = QuotientGroup.mk (β A)) →
      α = β := fun α β hmod => by
    -- The ratio φ(A) := α(A) * (β(A))⁻¹ lies in Z(SL_2) = {±1}, so φ : SL_2 →* {±1} kills all order-p unipotents!
    have hdiff_cent : ∀ A : SL(2, ZMod p), α A * (β A)⁻¹ ∈ Subgroup.center (SL(2, ZMod p)) := fun A =>
      (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmod A, mul_inv_cancel])
    have hcent_sq : ∀ Z ∈ Subgroup.center (SL(2, ZMod p)), Z ^ 2 = 1 := fun Z hZ => by
      have hcomm := Subgroup.mem_center_iff.mp hZ
      let E01 : SL(2, ZMod p) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
      let E10 : SL(2, ZMod p) := ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; simp⟩
      have h1 : E01.1 * Z.1 = Z.1 * E01.1 := congr_arg Subtype.val (hcomm E01)
      have h2 : E10.1 * Z.1 = Z.1 * E10.1 := congr_arg Subtype.val (hcomm E10)
      have h10 : Z.1 1 0 = 0 := by have := congr_fun (congr_fun h1 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
      have h01 : Z.1 0 1 = 0 := by have := congr_fun (congr_fun h2 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
      have hdiag : Z.1 0 0 = Z.1 1 1 := by have := congr_fun (congr_fun h1 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; linear_combination -this
      have hsq : Z.1 0 0 ^ 2 = 1 := by have hd := Z.2; rw [Matrix.det_fin_two, h01, h10, ← hdiag] at hd; linear_combination hd
      rw [sq]; apply Subtype.ext; change Z.1 * Z.1 = 1; ext i j
      rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, ← hdiag, ← sq, hsq]
    -- Show α A = β A whenever A ^ p = 1!
    have heq_of_pow_p : ∀ A : SL(2, ZMod p), A ^ p = 1 → α A = β A := fun A hAp => by
      set z := α A * (β A)⁻¹
      have hz_cent := hdiff_cent A
      have hα_eq : α A = z * β A := by dsimp only [z]; group
      have hcomm : Commute z (β A) := (Subgroup.mem_center_iff.mp hz_cent (β A)).symm
      have hzp : z ^ p = 1 := by
        have h1 : (α A) ^ p = 1 := by rw [← map_pow, hAp, map_one]
        have h2 : (β A) ^ p = 1 := by rw [← map_pow, hAp, map_one]
        rw [hα_eq, hcomm.mul_pow, h2, mul_one] at h1; exact h1
      have hz2 : z ^ 2 = 1 := hcent_sq z hz_cent
      have hz1 : z = 1 := by
        rcases hp_odd with ⟨k, hk⟩
        have hzp' : z ^ (2 * k + 1) = 1 := hk ▸ hzp
        rw [pow_succ, pow_mul, hz2, one_pow, one_mul] at hzp'; exact hzp'
      rw [hα_eq, hz1, one_mul]
    -- Show SL(2, ZMod p) is generated by ep_sl c and em_sl c (all satisfying X^p = 1)!
    let H : Subgroup (SL(2, ZMod p)) :=
      { carrier := {A | α A = β A}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by change α (a * b) = β (a * b); rw [map_mul, map_mul, ha, hb]
        inv_mem' := fun {a} ha => by change α a⁻¹ = β a⁻¹; rw [map_inv, map_inv, ha] }
    let ep (c : ZMod p) : SL(2, ZMod p) := ⟨Matrix.of ![![1, c], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
    let em (c : ZMod p) : SL(2, ZMod p) := ⟨Matrix.of ![![1, 0], ![c, 1]], by rw [Matrix.det_fin_two]; simp⟩
    have hep_H : ∀ c, ep c ∈ H := fun c => heq_of_pow_p (ep c) (by
      have hpow : ∀ n : ℕ, (ep c) ^ n = ep ((n : ZMod p) * c) := fun n => by
        induction n with
        | zero => rw [pow_zero]; apply Subtype.ext; ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [ep, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
        | succ n ih =>
          rw [pow_succ, ih]; apply Subtype.ext; simp only [sl2_val_mul_c]; ext i j
          rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
            simp [ep, Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring
      rw [hpow, ZMod.natCast_self, zero_mul]
      apply Subtype.ext; ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [ep, Matrix.one_apply])
    have hem_H : ∀ c, em c ∈ H := fun c => heq_of_pow_p (em c) (by
      have hpow : ∀ n : ℕ, (em c) ^ n = em ((n : ZMod p) * c) := fun n => by
        induction n with
        | zero => rw [pow_zero]; apply Subtype.ext; ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [em, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
        | succ n ih =>
          rw [pow_succ, ih]; apply Subtype.ext; simp only [sl2_val_mul_c]; ext i j
          rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
            simp [em, Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring
      rw [hpow, ZMod.natCast_self, zero_mul]
      apply Subtype.ext; ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [em, Matrix.one_apply])
    let wSL (u : (ZMod p)ˣ) : SL(2, ZMod p) :=
      ⟨Matrix.of ![![0, (u : ZMod p)], ![-(u : ZMod p)⁻¹, 0]], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.tail_cons, mul_zero, zero_sub, mul_neg, neg_neg, mul_inv_cancel₀ u.ne_zero]⟩
    let dSL (u : (ZMod p)ˣ) : SL(2, ZMod p) :=
      ⟨Matrix.diagonal ![(u : ZMod p), (u : ZMod p)⁻¹], by
        rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact mul_inv_cancel₀ u.ne_zero⟩
    have hw_H : ∀ u : (ZMod p)ˣ, wSL u ∈ H := fun u => by
      have heq : wSL u = ep (u : ZMod p) * em (-(u : ZMod p)⁻¹) * ep (u : ZMod p) := Subtype.ext (by
        simp only [sl2_val_mul_c]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [wSL, ep, em, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul] <;>
          field_simp [u.ne_zero] <;> ring)
      rw [heq]; exact H.mul_mem (H.mul_mem (hep_H _) (hem_H _)) (hep_H _)
    have hd_H : ∀ u : (ZMod p)ˣ, dSL u ∈ H := fun u => by
      have heq : dSL u = wSL u * wSL (-1) := Subtype.ext (by
        simp only [sl2_val_mul_c]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [dSL, wSL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false, Units.val_neg, Units.val_one,
            inv_neg, inv_one, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_neg, neg_zero])
      rw [heq]; exact H.mul_mem (hw_H u) (hw_H (-1))
    apply MulEquiv.ext; intro A; change A ∈ H
    by_cases h10 : A.1 1 0 = 0
    · have h00 : A.1 0 0 ≠ 0 := fun h0 => by have hd := A.2; rw [Matrix.det_fin_two, h0, h10] at hd; simp at hd
      let u := Units.mk0 (A.1 0 0) h00
      have h11 : A.1 1 1 = (u : ZMod p)⁻¹ := by
        have hd := A.2; rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
        apply mul_left_cancel₀ h00; rw [hd]; change 1 = A.1 0 0 * (A.1 0 0)⁻¹; exact (mul_inv_cancel₀ h00).symm
      have heq : A = ep (A.1 0 1 * A.1 0 0) * dSL u := Subtype.ext (by
        simp only [sl2_val_mul_c]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [ep, dSL, u, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm, zero_ne_one, one_ne_zero, Units.val_mk0,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, h10, h11] <;> field_simp [h00])
      rw [heq]; exact H.mul_mem (hep_H _) (hd_H u)
    · let u := (Units.mk0 (-A.1 1 0) (neg_ne_zero.mpr h10))⁻¹
      have heq : A = ep (A.1 0 0 * (A.1 1 0)⁻¹) * dSL u * wSL 1 * ep (A.1 1 1 * (A.1 1 0)⁻¹) := Subtype.ext (by
        have hd : (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 * (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 -
            (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 * (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 1 := by
          have := A.2; rwa [Matrix.det_fin_two] at this
        simp only [sl2_val_mul_c]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [ep, dSL, wSL, u, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
            Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm,
            zero_ne_one, one_ne_zero, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one,
            inv_one, inv_neg, inv_inv, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
            mul_neg, neg_mul, neg_neg] <;>
          field_simp [h10] <;>
          first | linear_combination hd | linear_combination -hd | linear_combination -2 * hd | ring)
      rw [heq]; exact H.mul_mem (H.mul_mem (H.mul_mem (hep_H _) (hd_H u)) (hw_H 1)) (hep_H _)
  -- Pick y ∈ G \ D and adjust by D to get x ∈ G \ D acting as conjDiag g on SL(2, ZMod p)!
  have hex_out : ∃ y : G, y ∉ D := by
    by_contra hall; push Not at hall
    have htop : D = ⊤ := eq_top_iff.mpr fun g _ => hall g
    rw [htop, Subgroup.index_top] at hidx2; omega
  obtain ⟨y0, hy0⟩ := hex_out
  -- Conjugation by y0 gives an automorphism α0 of SL(2, ZMod p) → automorphism of PSL(2, ZMod p) → PGL(2, ZMod p)!
  let α0 : MulAut (SL(2, ZMod p)) :=
    { toFun := fun A => eD.symm ⟨y0 * (eD A).1 * y0⁻¹, Subgroup.Normal.conj_mem inferInstance _ (eD A).2 y0⟩
      invFun := fun A => eD.symm ⟨y0⁻¹ * (eD A).1 * y0, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance _ (eD A).2 y0⟩
      left_inv := fun A => by simp [Subtype.ext_iff, mul_assoc]
      right_inv := fun A => by simp [Subtype.ext_iff, mul_assoc]
      map_mul' := fun A B => by
        apply eD.injective; apply Subtype.ext
        simp only [MulEquiv.apply_symm_apply, map_mul, Subgroup.coe_mul]; group }
  let α0_psl : MulAut (PSL(2, ZMod p)) :=
    QuotientGroup.congr (Subgroup.center _) (Subgroup.center _) α0 (by
      ext A; simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
      constructor
      · rintro ⟨B, hB, rfl⟩ C; have := congr_arg α0 (hB (α0.symm C)); simpa [map_mul] using this
      · intro hA; refine ⟨α0.symm A, fun C => ?_, by simp⟩
        have := congr_arg α0.symm (hA (α0 C)); simpa [map_mul] using this)
  have hex_M : ∃ M : Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
      α0_psl = pglConjPSL (ZMod p) (Matrix.ProjGenLinGroup.mk M) := by
    let ePSL := psl2ZModEquivGaloisField1 p
    let ePGL := pgl2ZModEquivGaloisField1 p
    let β : MulAut (PSL(2, GaloisField p 1)) := (ePSL.symm.trans α0_psl).trans ePSL
    obtain ⟨w, hw⟩ := (pgammaL2ConjHom_bijective p 1 (by rw [pow_one]; omega)).2 β
    have hw_r : w.right = 1 := Subsingleton.elim _ _
    obtain ⟨M, hMq⟩ := QuotientGroup.mk_surjective (ePGL.symm w.left)
    refine ⟨M, ?_⟩
    have hM_eq : ePGL (Matrix.ProjGenLinGroup.mk M) = w.left := by
      change ePGL (QuotientGroup.mk M) = w.left; rw [hMq, ePGL.apply_symm_apply]
    ext x
    apply ePSL.injective
    have h1 := MulEquiv.congr_fun hw (ePSL x)
    simp only [pgammaL2ConjHom, MonoidHom.coe_mk, OneHom.coe_mk, MulAut.mul_apply, β,
      MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h1
    rw [hw_r, toAdd_one, ZMod.val_zero, pow_zero, MulAut.one_apply, ← hM_eq] at h1
    have hnat : pglConjPSL (GaloisField p 1) (ePGL (Matrix.ProjGenLinGroup.mk M)) (ePSL x) =
        ePSL (pglConjPSL (ZMod p) (Matrix.ProjGenLinGroup.mk M) x) := by
      apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
      rw [pglConjPSL_spec]
      have hcomm_toPGL : ∀ y : PSL(2, ZMod p),
          Matrix.ProjectiveSpecialLinearGroup.toPGL (ePSL y) = ePGL (Matrix.ProjectiveSpecialLinearGroup.toPGL y) := by
        intro y; induction y using QuotientGroup.induction_on with
        | H B =>
          change Matrix.ProjGenLinGroup.mk _ = Matrix.ProjGenLinGroup.mk _
          congr 1; apply Units.ext; ext i j; rfl
      rw [hcomm_toPGL, hcomm_toPGL, ← map_inv, ← map_mul, ← map_mul, pglConjPSL_spec]
    exact h1.symm.trans hnat
  obtain ⟨M, hM⟩ := hex_M
  -- det M must be a non-square in (ZMod p)ˣ (else y0 can be adjusted by D to centralize D, contradicting hCD)!
  have hdet_nonsq : ¬ ∃ c : (ZMod p)ˣ, c ^ 2 = M.det := by
    rintro ⟨c, hc⟩
    let M0 : SL(2, ZMod p) := ⟨(c⁻¹ : (ZMod p)ˣ).1 • M.1, by
      rw [Matrix.det_smul, Fintype.card_fin]; change ((c⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * (M.det : ZMod p) = 1
      rw [← hc, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]; field_simp [c.ne_zero]⟩
    have hα_inn : α0 = MulAut.conj M0 := by
      apply haut_sl2_eq_of_mod_center; intro A
      have h1 := MulEquiv.congr_fun hM (QuotientGroup.mk A)
      change QuotientGroup.mk (α0 A) = pglConjPSL (ZMod p) (Matrix.ProjGenLinGroup.mk M) (QuotientGroup.mk A) at h1
      rw [h1]
      apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
      rw [pglConjPSL_spec]
      have hM0_inv : M0⁻¹.1 = (c : ZMod p) • (M⁻¹).1 := by
        let M0_inv : SL(2, ZMod p) := ⟨(c : ZMod p) • (M⁻¹).1, by
          rw [Matrix.det_smul, Fintype.card_fin]; change (c : ZMod p) ^ 2 * ((M⁻¹).det : ZMod p) = 1
          rw [map_inv, ← hc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]; field_simp [c.ne_zero]⟩
        have hmul : M0_inv * M0 = 1 := Subtype.ext (by
          change ((c : ZMod p) • (M⁻¹).1) * ((c⁻¹ : (ZMod p)ˣ).1 • M.1) = 1
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
          exact congr_arg Units.val (inv_mul_cancel M))
        exact congr_arg Subtype.val (eq_inv_of_mul_eq_one_left hmul).symm
      have hmat : M.1 * A.1 * (M⁻¹).1 = M0.1 * A.1 * M0⁻¹.1 := by
        rw [hM0_inv]; change M.1 * A.1 * (M⁻¹).1 = ((c⁻¹ : (ZMod p)ˣ).1 • M.1) * A.1 * ((c : ZMod p) • (M⁻¹).1)
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
      change Matrix.ProjGenLinGroup.mk M * Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL A) *
          (Matrix.ProjGenLinGroup.mk M)⁻¹ =
        Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL (M0 * A * M0⁻¹))
      rw [← map_inv Matrix.ProjGenLinGroup.mk, ← map_mul Matrix.ProjGenLinGroup.mk, ← map_mul Matrix.ProjGenLinGroup.mk]
      congr 1; apply Units.ext; exact hmat
    have hy_cent : (eD M0)⁻¹.1 * y0 ∈ Subgroup.centralizer (D : Set G) := by
      rw [Subgroup.mem_centralizer_iff]; intro d hd
      obtain ⟨A, hA⟩ := eD.surjective ⟨d, hd⟩
      have hAd : (eD A).1 = d := congr_arg Subtype.val hA
      have h1 := congr_arg (fun B => (eD B).1) (MulEquiv.congr_fun hα_inn A)
      simp only [α0, MulEquiv.coe_mk, Equiv.coe_fn_mk, MulEquiv.apply_symm_apply, MulAut.conj_apply,
        map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hAd] at h1
      simp only [Subgroup.coe_inv]
      calc d * ((eD M0).1⁻¹ * y0) = (eD M0).1⁻¹ * ((eD M0).1 * d * (eD M0).1⁻¹) * y0 := by group
        _ = (eD M0).1⁻¹ * (y0 * d * y0⁻¹) * y0 := by rw [← h1]
        _ = (eD M0).1⁻¹ * y0 * d := by group
    exact hy0 (by
      have hmem := hCD hy_cent
      have : y0 = (eD M0).1 * ((eD M0)⁻¹.1 * y0) := by simp only [Subgroup.coe_inv]; group
      rw [this]; exact D.mul_mem (eD M0).2 hmem)
  -- Write det M = g * c^2 for some c ∈ (ZMod p)ˣ (since g generates (ZMod p)ˣ and det M is a non-square)!
  have hex_c : ∃ c : (ZMod p)ˣ, M.det = g * c ^ 2 := by
    obtain ⟨k, hk⟩ := hg M.det
    have hpos : ∃ n : ℕ, g ^ n = M.det := by
      have hpm1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by omega
      refine ⟨(k % ((p - 1 : ℕ) : ℤ)).toNat, ?_⟩
      have h1 : g ^ ((k % ((p - 1 : ℕ) : ℤ)).toNat : ℤ) = g ^ k := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg k hpm1_pos.ne')]
        have hdiv := Int.emod_add_mul_ediv k ((p - 1 : ℕ) : ℤ)
        have hgp : g ^ ((p - 1 : ℕ) : ℤ) = 1 := by rw [zpow_natCast, ← hord_g, pow_orderOf_eq_one]
        conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hgp, one_zpow, mul_one]
      rw [zpow_natCast] at h1; exact h1.trans hk
    rcases hpos with ⟨n, hn⟩
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exfalso; exact hdet_nonsq ⟨g ^ m, by rw [← pow_mul, mul_comm m 2, two_mul]; exact hn⟩
    · exact ⟨g ^ m, by rw [← hn, pow_succ, mul_comm, ← pow_mul, mul_comm 2 m]⟩
  obtain ⟨c, hc⟩ := hex_c
  let dg_gl : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
    ⟨Matrix.diagonal ![(g : ZMod p), 1], Matrix.diagonal ![(g : ZMod p)⁻¹, 1],
      by ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.one_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_inv_cancel₀ g.ne_zero],
      by ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.one_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, inv_mul_cancel₀ g.ne_zero]⟩
  let A_adj : SL(2, ZMod p) := ⟨(c⁻¹ : (ZMod p)ˣ).1 • ((dg_gl⁻¹).1 * M.1), by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul]
    have hdg : (dg_gl⁻¹).1.det = (g : ZMod p)⁻¹ := by
      change (Matrix.diagonal ![(g : ZMod p)⁻¹, (1 : ZMod p)]).det = (g : ZMod p)⁻¹
      rw [Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_one]
    rw [hdg]; change ((c⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * ((g : ZMod p)⁻¹ * (M.det : ZMod p)) = 1
    rw [hc, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    field_simp [c.ne_zero, g.ne_zero]⟩
  -- Set x := y0 * (eD A_adj)⁻¹ ∈ G \ D: then conjugation by x on SL(2, ZMod p) IS conjDiag g!
  set x : G := y0 * (eD A_adj)⁻¹.1
  have hx_notD : x ∉ D := fun hx => hy0 (by
    have : y0 = x * (eD A_adj).1 := by dsimp only [x]; simp only [Subgroup.coe_inv]; group
    rw [this]; exact D.mul_mem hx (eD A_adj).2)
  have hx_conj : ∀ A : SL(2, ZMod p), x * (eD A).1 * x⁻¹ = (eD (conjDiag g A)).1 := by
    let αx : MulAut (SL(2, ZMod p)) :=
      { toFun := fun A => eD.symm ⟨x * (eD A).1 * x⁻¹, Subgroup.Normal.conj_mem inferInstance _ (eD A).2 x⟩
        invFun := fun A => eD.symm ⟨x⁻¹ * (eD A).1 * x, by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance _ (eD A).2 x⟩
        left_inv := fun A => by simp [Subtype.ext_iff, mul_assoc]
        right_inv := fun A => by simp [Subtype.ext_iff, mul_assoc]
        map_mul' := fun A B => by
          apply eD.injective; apply Subtype.ext
          simp only [MulEquiv.apply_symm_apply, map_mul, Subgroup.coe_mul]; group }
    have hαx_eq : αx = conjDiag g := by
      apply haut_sl2_eq_of_mod_center; intro A
      have hαx_def : αx A = α0 (A_adj⁻¹ * A * A_adj) := by
        apply eD.injective; apply Subtype.ext
        simp only [αx, α0, MulEquiv.coe_mk, Equiv.coe_fn_mk, MulEquiv.apply_symm_apply, map_mul, map_inv,
          Subgroup.coe_mul, Subgroup.coe_inv, x]
        group
      rw [hαx_def]
      have h1 := MulEquiv.congr_fun hM (QuotientGroup.mk (A_adj⁻¹ * A * A_adj))
      change QuotientGroup.mk (α0 (A_adj⁻¹ * A * A_adj)) =
        pglConjPSL (ZMod p) (Matrix.ProjGenLinGroup.mk M) (QuotientGroup.mk (A_adj⁻¹ * A * A_adj)) at h1
      rw [h1]
      apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
      rw [pglConjPSL_spec]
      have hA_val : M.1 * A_adj⁻¹.1 = (c : ZMod p) • dg_gl.1 := by
        have hM_eq : M.1 = (c : ZMod p) • (dg_gl.1 * A_adj.1) := by
          change M.1 = (c : ZMod p) • (dg_gl.1 * ((c⁻¹ : (ZMod p)ˣ).1 • ((dg_gl⁻¹).1 * M.1)))
          rw [Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul, ← Matrix.mul_assoc]
          have : dg_gl.1 * (dg_gl⁻¹).1 = 1 := congr_arg Units.val (mul_inv_cancel dg_gl)
          rw [this, Matrix.one_mul]
        rw [hM_eq, Matrix.smul_mul, Matrix.mul_assoc]
        have : A_adj.1 * A_adj⁻¹.1 = 1 := congr_arg Subtype.val (mul_inv_cancel A_adj)
        rw [this, Matrix.mul_one]
      have hA_val' : A_adj.1 * (M⁻¹).1 = ((c⁻¹ : (ZMod p)ˣ) : ZMod p) • (dg_gl⁻¹).1 := by
        change ((c⁻¹ : (ZMod p)ˣ).1 • ((dg_gl⁻¹).1 * M.1)) * (M⁻¹).1 = _
        rw [Matrix.smul_mul, Matrix.mul_assoc]
        have : M.1 * (M⁻¹).1 = 1 := congr_arg Units.val (mul_inv_cancel M)
        rw [this, Matrix.mul_one]
      have hmat : M.1 * (A_adj⁻¹ * A * A_adj).1 * (M⁻¹).1 = (conjDiag g A).1 := by
        simp only [sl2_val_mul_c]
        calc M.1 * (A_adj⁻¹.1 * A.1 * A_adj.1) * (M⁻¹).1
            = (M.1 * A_adj⁻¹.1) * A.1 * (A_adj.1 * (M⁻¹).1) := by simp only [Matrix.mul_assoc]
          _ = ((c : ZMod p) • dg_gl.1) * A.1 * (((c⁻¹ : (ZMod p)ˣ) : ZMod p) • (dg_gl⁻¹).1) := by rw [hA_val, hA_val']
          _ = dg_gl.1 * A.1 * (dg_gl⁻¹).1 := by
              rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
          _ = (conjDiag g A).1 := by
              have hdg_val : dg_gl.1 = Matrix.diagonal ![(g : ZMod p), 1] := rfl
              have hdg_inv' : (dg_gl⁻¹).1 = Matrix.diagonal ![(g : ZMod p)⁻¹, 1] := rfl
              rw [hdg_val, hdg_inv', hconjDiag_val]
              ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
                simp only [Matrix.mul_apply, Matrix.vecMul,
                  dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
                  Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one,
                  if_neg Fin.zero_ne_one.symm, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add,
                  mul_one, one_mul] <;>
                field_simp [g.ne_zero] <;> ring
      change Matrix.ProjGenLinGroup.mk M * Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL (A_adj⁻¹ * A * A_adj)) *
          (Matrix.ProjGenLinGroup.mk M)⁻¹ =
        Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL (conjDiag g A))
      rw [← map_inv Matrix.ProjGenLinGroup.mk, ← map_mul Matrix.ProjGenLinGroup.mk, ← map_mul Matrix.ProjGenLinGroup.mk]
      congr 1; apply Units.ext; exact hmat
    intro A
    have h1 := congr_arg (fun B => (eD B).1) (MulEquiv.congr_fun hαx_eq A)
    simpa [αx] using h1
  -- Determine x^2 ∈ D: conjugation by x^2 is conjDiag (g^2) = conj (diag(g, g⁻¹)), so x^2 = eD (±diag(g, g⁻¹))!
  let dg_sl : SL(2, ZMod p) := ⟨Matrix.diagonal ![(g : ZMod p), (g : ZMod p)⁻¹], by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact mul_inv_cancel₀ g.ne_zero⟩
  have hx2_mem : x ^ 2 ∈ D := by
    have hq2 : (QuotientGroup.mk x : G ⧸ D) ^ 2 = 1 := by
      have hc : Nat.card (G ⧸ D) = 2 := hidx2
      letI : Fintype (G ⧸ D) := Fintype.ofFinite _
      rw [← hc, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow] at hq2
    exact (QuotientGroup.eq_one_iff _).mp hq2
  obtain ⟨M2, hM2⟩ := eD.surjective ⟨x ^ 2, hx2_mem⟩
  have hM2_val : (eD M2).1 = x ^ 2 := congr_arg Subtype.val hM2
  have hM2_cases : M2 = dg_sl ∨ M2 = -dg_sl := by
    have hdg_inv : dg_sl⁻¹ = ⟨Matrix.diagonal ![(g : ZMod p)⁻¹, (g : ZMod p)], by
        rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact inv_mul_cancel₀ g.ne_zero⟩ :=
      inv_eq_of_mul_eq_one_left (Subtype.ext (by
        change (Matrix.diagonal ![(g : ZMod p)⁻¹, (g : ZMod p)]) * dg_sl.1 = 1; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [dg_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.one_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
            mul_zero, zero_mul, add_zero, zero_add, inv_mul_cancel₀ g.ne_zero, mul_inv_cancel₀ g.ne_zero]))
    have hconj_eq : ∀ B : SL(2, ZMod p), M2 * B * M2⁻¹ = dg_sl * B * dg_sl⁻¹ := fun B => by
      have hb1 : (eD (M2 * B * M2⁻¹)).1 = (eD (conjDiag g (conjDiag g B))).1 := by
        rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hM2_val]
        rw [← hx_conj, ← hx_conj, sq]; group
      have hb2 : dg_sl * B * dg_sl⁻¹ = conjDiag g (conjDiag g B) := by
        rw [hdg_inv]; apply Subtype.ext
        change dg_sl.1 * B.1 * (Matrix.diagonal ![(g : ZMod p)⁻¹, (g : ZMod p)]) = (conjDiag g (conjDiag g B)).1
        rw [hconjDiag_val, hconjDiag_val]
        ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [dg_sl, Matrix.mul_apply, Matrix.vecMul,
            dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one,
            if_neg Fin.zero_ne_one.symm, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add,
            mul_one, one_mul] <;>
          field_simp [g.ne_zero] <;> ring
      exact (eD.injective (Subtype.ext hb1)).trans hb2.symm
    have hcomm : M2 * dg_sl⁻¹ ∈ Subgroup.center (SL(2, ZMod p)) := by
      rw [Subgroup.mem_center_iff]; intro A
      have h5 := hconj_eq (dg_sl⁻¹ * A * dg_sl)
      have hinv_conj : M2⁻¹ * A * M2 = dg_sl⁻¹ * A * dg_sl := by
        calc M2⁻¹ * A * M2 = M2⁻¹ * (dg_sl * (dg_sl⁻¹ * A * dg_sl) * dg_sl⁻¹) * M2 := by group
          _ = M2⁻¹ * (M2 * (dg_sl⁻¹ * A * dg_sl) * M2⁻¹) * M2 := by rw [← h5]
          _ = dg_sl⁻¹ * A * dg_sl := by group
      calc A * (M2 * dg_sl⁻¹) = M2 * (M2⁻¹ * A * M2) * dg_sl⁻¹ := by group
        _ = M2 * (dg_sl⁻¹ * A * dg_sl) * dg_sl⁻¹ := by rw [hinv_conj]
        _ = M2 * dg_sl⁻¹ * A := by group
    set Z0 := M2 * dg_sl⁻¹
    have hZ0 := Subgroup.mem_center_iff.mp hcomm
    let E01 : SL(2, ZMod p) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
    let E10 : SL(2, ZMod p) := ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; simp⟩
    have h1 : E01.1 * Z0.1 = Z0.1 * E01.1 := congr_arg Subtype.val (hZ0 E01)
    have h2 : E10.1 * Z0.1 = Z0.1 * E10.1 := congr_arg Subtype.val (hZ0 E10)
    have h10 : Z0.1 1 0 = 0 := by have := congr_fun (congr_fun h1 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
    have h01 : Z0.1 0 1 = 0 := by have := congr_fun (congr_fun h2 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
    have hdiag : Z0.1 0 0 = Z0.1 1 1 := by have := congr_fun (congr_fun h1 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; exact this.symm
    have hsq : Z0.1 0 0 ^ 2 = 1 := by have hd := Z0.2; rw [Matrix.det_fin_two, h01, h10, ← hdiag] at hd; linear_combination hd
    rcases sq_eq_one_iff.mp hsq with h00 | h00
    · left; have hZ1 : Z0 = 1 := Subtype.ext (by ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [h01, h10, ← hdiag, h00])
      calc M2 = Z0 * dg_sl := by dsimp only [Z0]; group
        _ = dg_sl := by rw [hZ1, one_mul]
    · right; have hZm1 : Z0 = -1 := Subtype.ext (by ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [h01, h10, ← hdiag, h00])
      have hM2_eq : M2 = (-1 : SL(2, ZMod p)) * dg_sl := by calc M2 = Z0 * dg_sl := by dsimp only [Z0]; group
        _ = (-1) * dg_sl := by rw [hZm1]
      rw [hM2_eq]; apply Subtype.ext; simp [sl2_val_mul_c]
  -- Rule out the wrong sign `M2 = -dg_sl` using HasConditionF G!
  have hM2_pos : M2 = dg_sl := by
    rcases hM2_cases with hpos | hneg
    · exact hpos
    · exfalso
      -- Helper: if ∃ y ∈ G \ D and h ∈ D of odd prime order q with y^2 = 1 and y * h = h * y, contradict hF!
      have hkill : ∀ (y : G) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (h : G),
          y ∉ D → y ^ 2 = 1 → orderOf h = q → y * h = h * y →
          (eD (-1)).1 * y = y * (eD (-1)).1 → (eD (-1)).1 * h = h * (eD (-1)).1 → False := by
        intro y q hq hq2 h hy_notD hy2 hh_ord hyh hzy hzh
        haveI : Fact q.Prime := ⟨hq⟩
        set z0 : G := (eD (-1)).1
        have hz0_sq : z0 ^ 2 = 1 := by
          have : (-1 : SL(2, ZMod p)) ^ 2 = 1 := Subtype.ext (by rw [sq, sl2_val_mul_c]; simp)
          change (eD (-1)).1 ^ 2 = 1; rw [← Subgroup.coe_pow, ← map_pow, this, map_one]; rfl
        have hz0_ne1 : z0 ≠ 1 := fun h1 => h2ne0 (by
          have h2 : (-1 : SL(2, ZMod p)) = 1 := eD.injective (Subtype.ext (by change (eD (-1)).1 = (eD 1).1; rw [map_one]; exact h1))
          have := congr_fun (congr_fun (congr_arg Subtype.val h2) 0) 0; simp at this; linear_combination -this)
        have hy_ne1 : y ≠ 1 := fun h1 => hy_notD (h1 ▸ D.one_mem)
        have hy_nez : y ≠ z0 := fun h1 => hy_notD (h1 ▸ (eD (-1)).2)
        -- Build embedding Multiplicative (ZMod q × ZMod 2 × ZMod 2) ↪ G!
        let emb : Multiplicative (ZMod q × ZMod 2 × ZMod 2) →* G :=
          { toFun := fun v =>
              let t := Multiplicative.toAdd v
              h ^ t.1.val * y ^ t.2.1.val * z0 ^ t.2.2.val
            map_one' := by simp
            map_mul' := fun a b => by
              set ta := Multiplicative.toAdd a; set tb := Multiplicative.toAdd b
              change h ^ (ta.1 + tb.1).val * y ^ (ta.2.1 + tb.2.1).val * z0 ^ (ta.2.2 + tb.2.2).val =
                (h ^ ta.1.val * y ^ ta.2.1.val * z0 ^ ta.2.2.val) * (h ^ tb.1.val * y ^ tb.2.1.val * z0 ^ tb.2.2.val)
              have hhq : h ^ q = 1 := hh_ord ▸ pow_orderOf_eq_one h
              have hh_red : h ^ (ta.1 + tb.1).val = h ^ ta.1.val * h ^ tb.1.val := by
                rw [ZMod.val_add, ← pow_add]
                have hm := Nat.div_add_mod (ta.1.val + tb.1.val) q
                conv_rhs => rw [← hm, pow_add, pow_mul, hhq, one_pow, one_mul]
              have hy_red : y ^ (ta.2.1 + tb.2.1).val = y ^ ta.2.1.val * y ^ tb.2.1.val := by
                rw [ZMod.val_add, ← pow_add]
                have hm := Nat.div_add_mod (ta.2.1.val + tb.2.1.val) 2
                conv_rhs => rw [← hm, pow_add, pow_mul, hy2, one_pow, one_mul]
              have hz_red : z0 ^ (ta.2.2 + tb.2.2).val = z0 ^ ta.2.2.val * z0 ^ tb.2.2.val := by
                rw [ZMod.val_add, ← pow_add]
                have hm := Nat.div_add_mod (ta.2.2.val + tb.2.2.val) 2
                conv_rhs => rw [← hm, pow_add, pow_mul, hz0_sq, one_pow, one_mul]
              rw [hh_red, hy_red, hz_red]
              have c1 : Commute y h := hyh
              have c2 : Commute z0 y := hzy
              have c3 : Commute z0 h := hzh
              have p1 := (c1.pow_left ta.2.1.val).pow_right tb.1.val
              have p2 := (c3.pow_left ta.2.2.val).pow_right tb.1.val
              have p3 := (c2.pow_left ta.2.2.val).pow_right tb.2.1.val
              calc h ^ ta.1.val * h ^ tb.1.val * (y ^ ta.2.1.val * y ^ tb.2.1.val) * (z0 ^ ta.2.2.val * z0 ^ tb.2.2.val)
                  = h ^ ta.1.val * (h ^ tb.1.val * y ^ ta.2.1.val) * y ^ tb.2.1.val * z0 ^ ta.2.2.val * z0 ^ tb.2.2.val := by group
                _ = h ^ ta.1.val * (y ^ ta.2.1.val * h ^ tb.1.val) * y ^ tb.2.1.val * z0 ^ ta.2.2.val * z0 ^ tb.2.2.val := by rw [← p1.eq]
                _ = h ^ ta.1.val * y ^ ta.2.1.val * h ^ tb.1.val * (y ^ tb.2.1.val * z0 ^ ta.2.2.val) * z0 ^ tb.2.2.val := by group
                _ = h ^ ta.1.val * y ^ ta.2.1.val * (h ^ tb.1.val * z0 ^ ta.2.2.val) * y ^ tb.2.1.val * z0 ^ tb.2.2.val := by rw [← p3.eq]; group
                _ = h ^ ta.1.val * y ^ ta.2.1.val * (z0 ^ ta.2.2.val * h ^ tb.1.val) * y ^ tb.2.1.val * z0 ^ tb.2.2.val := by rw [← p2.eq]
                _ = _ := by group }
        have hemb_inj : Function.Injective emb := by
          rw [injective_iff_map_eq_one]; intro v hv
          set t := Multiplicative.toAdd v
          have h1 : h ^ t.1.val * y ^ t.2.1.val * z0 ^ t.2.2.val = 1 := hv
          have h2 : (h ^ t.1.val) ^ 2 = 1 := by
            have c1 : Commute y h := hyh
            have c2 : Commute z0 y := hzy
            have c3 : Commute z0 h := hzh
            have hsq := congr_arg (· ^ 2) h1
            rw [one_pow] at hsq
            have ha : Commute (h ^ t.1.val * y ^ t.2.1.val) (z0 ^ t.2.2.val) :=
              ((c3.symm.pow_left _).mul_left (c2.symm.pow_left _)).pow_right _
            have hb : Commute (h ^ t.1.val) (y ^ t.2.1.val) := (c1.symm.pow_left _).pow_right _
            rw [ha.mul_pow, hb.mul_pow,
              show (y ^ t.2.1.val) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul, hy2, one_pow],
              show (z0 ^ t.2.2.val) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul, hz0_sq, one_pow],
              mul_one, mul_one] at hsq
            exact hsq
          have ht1 : t.1 = 0 := by
            have h2' : h ^ (t.1.val * 2) = 1 := by rwa [← pow_mul] at h2
            have hd := orderOf_dvd_of_pow_eq_one h2'
            rw [hh_ord] at hd
            have hq_dvd : q ∣ t.1.val := ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).dvd_of_dvd_mul_right hd
            have h0 : t.1.val = 0 := Nat.eq_zero_of_dvd_of_lt hq_dvd (ZMod.val_lt t.1)
            exact (ZMod.val_eq_zero t.1).mp h0
          rw [ht1, ZMod.val_zero, pow_zero, one_mul] at h1
          have ht21 : t.2.1 = 0 := by
            have hlt := ZMod.val_lt t.2.1
            have hlt2 := ZMod.val_lt t.2.2
            by_contra hne
            have hval1 : t.2.1.val = 1 := by
              have : t.2.1.val ≠ 0 := fun h0 => hne ((ZMod.val_eq_zero t.2.1).mp h0)
              omega
            rw [hval1, pow_one] at h1
            have hcas : t.2.2.val = 0 ∨ t.2.2.val = 1 := by omega
            rcases hcas with h0 | h1'
            · rw [h0, pow_zero, mul_one] at h1; exact hy_ne1 h1
            · rw [h1', pow_one] at h1; exact hy_nez (by calc y = (y * z0) * z0 := by rw [mul_assoc, ← sq, hz0_sq, mul_one]
                _ = z0 := by rw [h1, one_mul])
          rw [ht21, ZMod.val_zero, pow_zero, one_mul] at h1
          have ht22 : t.2.2 = 0 := by
            have hlt2 := ZMod.val_lt t.2.2
            by_contra hne
            have hval1 : t.2.2.val = 1 := by
              have : t.2.2.val ≠ 0 := fun h0 => hne ((ZMod.val_eq_zero t.2.2).mp h0)
              omega
            rw [hval1, pow_one] at h1; exact hz0_ne1 h1
          apply Multiplicative.toAdd.injective; rw [toAdd_one]; exact Prod.ext ht1 (Prod.ext ht21 ht22)
        exact (hasConditionF_tfae_proved.2.1 hF).1 2 q Nat.prime_two hq hq2.symm
          ⟨emb.range, ⟨(MulEquiv.ofBijective emb.rangeRestrict
            ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩).symm⟩⟩
      have hz0_cent : ∀ w : G, (eD (-1)).1 * w = w * (eD (-1)).1 := fun w => by
        by_cases hwD : w ∈ D
        · obtain ⟨A, hA⟩ := eD.surjective ⟨w, hwD⟩
          have hAw : (eD A).1 = w := congr_arg Subtype.val hA
          rw [← hAw, ← Subgroup.coe_mul, ← Subgroup.coe_mul, ← map_mul, ← map_mul]
          congr 2; apply Subtype.ext; simp [sl2_val_mul_c]
        · have hx_w : w * x⁻¹ ∈ D := by
            have hq : (QuotientGroup.mk w : G ⧸ D) = QuotientGroup.mk x := by
              have hne1 : (QuotientGroup.mk w : G ⧸ D) ≠ 1 := fun h => hwD ((QuotientGroup.eq_one_iff _).mp h)
              have hne2 : (QuotientGroup.mk x : G ⧸ D) ≠ 1 := fun h => hx_notD ((QuotientGroup.eq_one_iff _).mp h)
              have hcard : Nat.card (G ⧸ D) = 2 := hidx2
              let _ : Fintype (G ⧸ D) := Fintype.ofFinite _
              have hfc : Fintype.card (G ⧸ D) = 2 := by rw [← Nat.card_eq_fintype_card, hcard]
              by_contra hne
              have h3 : ({1, QuotientGroup.mk w, QuotientGroup.mk x} : Finset (G ⧸ D)).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [hne]
                · simp [Ne.symm hne1, Ne.symm hne2]
              have hle := Finset.card_le_univ ({1, QuotientGroup.mk w, QuotientGroup.mk x} : Finset (G ⧸ D))
              rw [h3, hfc] at hle; omega
            exact (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq, mul_inv_cancel])
          obtain ⟨A, hA⟩ := eD.surjective ⟨w * x⁻¹, hx_w⟩
          have hw_eq : w = (eD A).1 * x := by have := congr_arg Subtype.val hA; calc w = (w * x⁻¹) * x := by group
            _ = (eD A).1 * x := by rw [this]
          have hzx : x * (eD (-1)).1 * x⁻¹ = (eD (-1)).1 := by
            rw [hx_conj (-1)]; congr 2; apply Subtype.ext; rw [hconjDiag_val]; ext i j
            rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
              simp only [Matrix.SpecialLinearGroup.coe_neg,
                Matrix.SpecialLinearGroup.coe_one, Matrix.of_apply, Matrix.neg_apply,
                Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
                if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
                mul_zero, neg_zero]
          have hzx' : (eD (-1)).1 * x = x * (eD (-1)).1 := by calc (eD (-1)).1 * x = (x * (eD (-1)).1 * x⁻¹) * x := by rw [hzx]
            _ = x * (eD (-1)).1 := by group
          have hzA : (eD (-1)).1 * (eD A).1 = (eD A).1 * (eD (-1)).1 := by
            rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, ← map_mul, ← map_mul]; congr 2; apply Subtype.ext; simp [sl2_val_mul_c]
          rw [hw_eq, ← mul_assoc, hzA, mul_assoc, hzx', ← mul_assoc]
      -- Split on parity of (p - 1) / 2!
      rcases Nat.even_or_odd ((p - 1) / 2) with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- Case p ≡ 1 (mod 4): 4 ∣ p - 1, so ∃ i ∈ ZMod p with i^2 = -1, and (p + 1) / 2 ≥ 3 is ODD!
        have hp_mod : 2 * m = (p - 1) / 2 := by omega
        have h4dvd : 4 ∣ p - 1 := ⟨m, by rcases hp_odd with ⟨k, hk⟩; omega⟩
        let i_u : (ZMod p)ˣ := g ^ m
        have hi_sq : (i_u : ZMod p) ^ 2 = -1 := by
          have h2 : i_u ^ 2 = g ^ ((p - 1) / 2) := by dsimp only [i_u]; rw [← pow_mul, mul_comm m 2, hp_mod]
          have hg_half : g ^ ((p - 1) / 2) = -1 := by
            have hsq : (g ^ ((p - 1) / 2)) ^ 2 = 1 := by
              rw [← pow_mul, Nat.div_mul_cancel (by rcases hp_odd with ⟨k, hk⟩; omega), ← hord_g, pow_orderOf_eq_one]
            have hne1 : g ^ ((p - 1) / 2) ≠ 1 := fun h => by
              have hd := orderOf_dvd_of_pow_eq_one h; rw [hord_g] at hd
              have hle := Nat.le_of_dvd (by omega) hd; omega
            exact Units.ext ((sq_eq_one_iff.mp (by simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val hsq)).resolve_left
              (fun h => hne1 (Units.ext h)))
          rw [← Units.val_pow_eq_pow_val, h2, hg_half, Units.val_neg, Units.val_one]
        let M0 : SL(2, ZMod p) := ⟨Matrix.of ![![0, (i_u : ZMod p)], ![(i_u : ZMod p), 0]], by
          rw [Matrix.det_fin_two]; simp [← sq, hi_sq]⟩
        set y : G := x * (eD M0).1
        have hy_notD : y ∉ D := fun hy => hx_notD (by
          have : x = y * (eD M0)⁻¹.1 := by dsimp only [y]; simp only [Subgroup.coe_inv]; group
          rw [this]; exact D.mul_mem hy (eD M0)⁻¹.2)
        have hy2 : y ^ 2 = 1 := by
          have hconjM0 : x⁻¹ * (eD M0).1 * x = (eD ((conjDiag g).symm M0)).1 := by
            have := hx_conj ((conjDiag g).symm M0); rw [MulEquiv.apply_symm_apply] at this
            calc x⁻¹ * (eD M0).1 * x = x⁻¹ * (x * (eD ((conjDiag g).symm M0)).1 * x⁻¹) * x := by rw [this]
              _ = _ := by group
          have hprod : (-dg_sl) * (conjDiag g).symm M0 * M0 = 1 := Subtype.ext (by
            simp only [sl2_val_mul_c, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
            rw [hconjDiag_symm_val]; ext r s
            rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
              simp only [dg_sl, M0,
                Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.neg_apply,
                Matrix.diagonal_apply, Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, if_pos rfl,
                if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
                mul_zero, zero_mul, add_zero, zero_add, neg_zero, mul_neg, neg_mul]
            · calc -((g : ZMod p) * ((g : ZMod p)⁻¹ * (i_u : ZMod p)) * (i_u : ZMod p))
                  = -(((g : ZMod p) * (g : ZMod p)⁻¹) * (i_u : ZMod p) ^ 2) := by ring
                _ = 1 := by rw [mul_inv_cancel₀ g.ne_zero, hi_sq]; ring
            · calc -((g : ZMod p)⁻¹ * ((g : ZMod p) * (i_u : ZMod p)) * (i_u : ZMod p))
                  = -(((g : ZMod p)⁻¹ * (g : ZMod p)) * (i_u : ZMod p) ^ 2) := by ring
                _ = 1 := by rw [inv_mul_cancel₀ g.ne_zero, hi_sq]; ring)
          calc y ^ 2 = x ^ 2 * (x⁻¹ * (eD M0).1 * x) * (eD M0).1 := by dsimp only [y]; rw [sq, sq]; group
            _ = (eD (-dg_sl)).1 * (eD ((conjDiag g).symm M0)).1 * (eD M0).1 := by rw [← hM2_val, hneg, hconjM0]
            _ = (eD ((-dg_sl) * (conjDiag g).symm M0 * M0)).1 := by simp only [map_mul, Subgroup.coe_mul]
            _ = 1 := by rw [hprod, map_one]; rfl
        -- Non-split torus T_+ = {[[a, b*g], [b, a]] | a^2 - g*b^2 = 1} has order p + 1, so contains odd prime order q!
        have hex_ns_torus : ∃ (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (H : SL(2, ZMod p)),
            orderOf H = q ∧ H.1 0 0 = H.1 1 1 ∧ H.1 0 1 = (g : ZMod p) * H.1 1 0 := by
          -- Embed norm-1 subgroup of (GaloisField p 2)ˣ (cyclic of order p + 1) into T_+ via √g ∈ GaloisField p 2!
          let F2 := GaloisField p 2
          let _ : Fintype F2 := Fintype.ofFinite F2
          have hF2_card : Fintype.card F2 = p ^ 2 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
          have hF2_units : Fintype.card F2ˣ = p ^ 2 - 1 := by rw [Fintype.card_units, hF2_card]
          obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := F2ˣ)
          have hord_ζ : orderOf ζ = p ^ 2 - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, hF2_units]
          -- Find u ∈ F2ˣ with u^2 = algebraMap g (since (algebraMap g)^(p-1) = 1 and 2 ∣ p + 1)!
          let embF := algebraMap (ZMod p) F2
          have hg_inF : embF (g : ZMod p) ≠ 0 := (map_ne_zero embF).mpr g.ne_zero
          let gu : F2ˣ := Units.mk0 (embF (g : ZMod p)) hg_inF
          obtain ⟨k, hk⟩ := hζ gu
          have hex_u : ∃ u : F2ˣ, u ^ 2 = gu := by
            have hpos : ∃ n : ℕ, ζ ^ n = gu := by
              have hp2_ge : 25 ≤ p ^ 2 := by nlinarith
              have hpm1_pos : (0 : ℤ) < ((p ^ 2 - 1 : ℕ) : ℤ) := by omega
              refine ⟨(k % ((p ^ 2 - 1 : ℕ) : ℤ)).toNat, ?_⟩
              have h1 : ζ ^ ((k % ((p ^ 2 - 1 : ℕ) : ℤ)).toNat : ℤ) = ζ ^ k := by
                rw [Int.toNat_of_nonneg (Int.emod_nonneg k hpm1_pos.ne')]
                have hdiv := Int.emod_add_mul_ediv k ((p ^ 2 - 1 : ℕ) : ℤ)
                have hgp : ζ ^ ((p ^ 2 - 1 : ℕ) : ℤ) = 1 := by rw [zpow_natCast, ← hord_ζ, pow_orderOf_eq_one]
                conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hgp, one_zpow, mul_one]
              rw [zpow_natCast] at h1; exact h1.trans hk
            rcases hpos with ⟨n, hn⟩
            have hgu_pm1 : gu ^ (p - 1) = 1 := Units.ext (by
              rw [Units.val_pow_eq_pow_val, Units.val_one]; change embF (g : ZMod p) ^ (p - 1) = 1
              rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hord_g, pow_orderOf_eq_one, Units.val_one, map_one])
            have hdvd : p ^ 2 - 1 ∣ n * (p - 1) := by
              rw [← hord_ζ]; exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hn, hgu_pm1])
            have hfac : p ^ 2 - 1 = (p + 1) * (p - 1) := by zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]; ring
            have hpp1_dvd : p + 1 ∣ n := by
              rw [hfac] at hdvd; exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < p - 1)).mp hdvd
            have h2dvd_n : 2 ∣ n := dvd_trans ⟨(p + 1) / 2, by rcases hp_odd with ⟨r, hr⟩; omega⟩ hpp1_dvd
            rcases h2dvd_n with ⟨t, rfl⟩
            exact ⟨ζ ^ t, by rw [← pow_mul, mul_comm t 2, hn]⟩
          obtain ⟨u, hu_sq⟩ := hex_u
          have hu_not_base : ∀ a : ZMod p, (u : F2) ≠ embF a := fun a ha => by
            have ha_ne0 : a ≠ 0 := fun h0 => u.ne_zero (by rw [ha, h0, map_zero])
            have hsq_eq : embF (a ^ 2) = embF (g : ZMod p) := by
              rw [map_pow, ← ha, ← Units.val_pow_eq_pow_val, hu_sq]; rfl
            exact hg_nonsq ⟨Units.mk0 a ha_ne0, Units.ext (embF.injective hsq_eq)⟩
          -- Frobenius σ(x) = x^p satisfies σ(u) = -u (since u^2 ∈ F_p and u ∉ F_p)!
          have hu_frob : (u : F2) ^ p = -(u : F2) := by
            have h1 : ((u : F2) ^ p) ^ 2 = (u : F2) ^ 2 := by
              rw [← pow_mul, mul_comm p 2, pow_mul, ← Units.val_pow_eq_pow_val, hu_sq]
              change (embF (g : ZMod p)) ^ p = embF (g : ZMod p)
              rw [← map_pow, ZMod.pow_card]
            have h2 : ((u : F2) ^ p - (u : F2)) * ((u : F2) ^ p + (u : F2)) = 0 := by linear_combination h1
            rcases mul_eq_zero.mp h2 with hfix | hneg'
            · exfalso
              have hfix' : (u : F2) ^ p = (u : F2) := sub_eq_zero.mp hfix
              -- Every root of X^p - X in F2 lies in embF(ZMod p) (since F_p has p roots and X^p - X has degree p)!
              have hsub : Finset.image embF (Finset.univ : Finset (ZMod p)) =
                  Finset.univ.filter (fun x : F2 => x ^ p = x) := by
                refine Finset.eq_of_subset_of_card_le ?_ ?_
                · intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
                  rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [← map_pow, ZMod.pow_card]⟩
                · rw [Finset.card_image_of_injective _ embF.injective, Finset.card_univ, ZMod.card]
                  -- Number of roots of X^p - X in field F2 is ≤ p!
                  let poly : Polynomial F2 := Polynomial.X ^ p - Polynomial.X
                  have hpoly_ne : poly ≠ 0 := fun h0 => by
                    have h1' : poly.coeff p = 0 := by rw [h0]; simp
                    have h2' : poly.coeff p = 1 := by
                      dsimp only [poly]; rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_X]
                      rw [if_neg (by omega : 1 ≠ p), sub_zero]
                    exact one_ne_zero (h2'.symm.trans h1')
                  have hdeg : poly.natDegree ≤ p := by
                    calc poly.natDegree ≤ max (Polynomial.X ^ p : Polynomial F2).natDegree (Polynomial.X : Polynomial F2).natDegree :=
                          Polynomial.natDegree_sub_le _ _
                      _ ≤ p := by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; omega
                  have hsub_roots : (Finset.univ.filter (fun x : F2 => x ^ p = x)).val ⊆ poly.roots := by
                    intro x hx; rw [Finset.mem_val, Finset.mem_filter] at hx
                    rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
                    simp [poly, hx.2]
                  calc (Finset.univ.filter (fun x : F2 => x ^ p = x)).card
                      ≤ poly.roots.card := Multiset.card_le_card (Multiset.le_iff_subset (Finset.nodup _) |>.mpr hsub_roots)
                    _ ≤ poly.natDegree := Polynomial.card_roots' poly
                    _ ≤ p := hdeg
              have hu_mem : (u : F2) ∈ Finset.image embF (Finset.univ : Finset (ZMod p)) := by
                rw [hsub, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hfix'⟩
              rcases Finset.mem_image.mp hu_mem with ⟨a, _, ha⟩
              exact hu_not_base a ha.symm
            · exact eq_neg_of_add_eq_zero_left hneg'
          -- Pick an odd prime q ∣ (p + 1) / 2 (exists since p ≡ 1 (4) and p ≥ 5 => (p + 1) / 2 ≥ 3 is odd)!
          have hhalf_ge3 : 3 ≤ (p + 1) / 2 := by omega
          have hhalf_odd : Odd ((p + 1) / 2) := ⟨m, by omega⟩
          obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : (p + 1) / 2 ≠ 1)
          have hq2 : q ≠ 2 := fun h => by
            subst h; rcases hhalf_odd with ⟨r, hr⟩; rcases hq_dvd with ⟨s, hs⟩; omega
          have hq_dvd_pp1 : q ∣ p + 1 := dvd_trans hq_dvd ⟨2, by rcases hp_odd with ⟨r, hr⟩; omega⟩
          -- Element ξ := ζ ^ ((p^2 - 1) / q) ∈ F2ˣ has order q and norm ξ^(p+1) = 1!
          have hq_dvd_p2m1 : q ∣ p ^ 2 - 1 := by
            have hfac : p ^ 2 - 1 = (p + 1) * (p - 1) := by zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]; ring
            rw [hfac]; exact dvd_mul_of_dvd_left hq_dvd_pp1 _
          let ξ : F2ˣ := ζ ^ ((p ^ 2 - 1) / q)
          have hξ_ord : orderOf ξ = q := by
            dsimp only [ξ]; rw [orderOf_pow, hord_ζ, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hq_dvd_p2m1)]
            have hp2_ge : 25 ≤ p ^ 2 := by nlinarith
            exact Nat.div_div_self hq_dvd_p2m1 (by omega)
          have hξ_norm : (ξ : F2) ^ (p + 1) = 1 := by
            rw [← Units.val_pow_eq_pow_val]; change ((ζ ^ ((p ^ 2 - 1) / q)) ^ (p + 1) : F2ˣ).1 = 1
            rw [← pow_mul]
            have hdvd' : p ^ 2 - 1 ∣ ((p ^ 2 - 1) / q) * (p + 1) := by
              rcases hq_dvd_pp1 with ⟨t, ht⟩
              have hfac : p ^ 2 - 1 = (p + 1) * (p - 1) := by zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]; ring
              refine ⟨t, ?_⟩
              have hq0 : q ≠ 0 := hq_prime.ne_zero
              calc ((p ^ 2 - 1) / q) * (p + 1) = ((p ^ 2 - 1) / q) * (q * t) := by rw [ht]
                _ = ((p ^ 2 - 1) / q * q) * t := by ring
                _ = (p ^ 2 - 1) * t := by rw [Nat.div_mul_cancel hq_dvd_p2m1]
            rcases hdvd' with ⟨s, hs⟩
            rw [hs, pow_mul, ← hord_ζ, pow_orderOf_eq_one, one_pow, Units.val_one]
          -- Write ξ = a + b * u with a, b ∈ ZMod p (via F_p-basis {1, u} of F2: a = (ξ + ξ^p)/2, b = (ξ - ξ^p)/(2u))!
          have h2ne0_F2 : (2 : F2) ≠ 0 := by
            have : embF 2 = (2 : F2) := map_ofNat embF 2
            rw [← this]; exact (map_ne_zero embF).mpr h2ne0
          have hfixed_in_base : ∀ w : F2, w ^ p = w → ∃ c : ZMod p, embF c = w := fun w hw => by
            have hsub : Finset.image embF (Finset.univ : Finset (ZMod p)) =
                Finset.univ.filter (fun x : F2 => x ^ p = x) := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
                rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [← map_pow, ZMod.pow_card]⟩
              · rw [Finset.card_image_of_injective _ embF.injective, Finset.card_univ, ZMod.card]
                let poly : Polynomial F2 := Polynomial.X ^ p - Polynomial.X
                have hpoly_ne : poly ≠ 0 := fun h0 => by
                  have h1' : poly.coeff p = 0 := by rw [h0]; simp
                  have h2' : poly.coeff p = 1 := by
                    dsimp only [poly]; rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_X]
                    rw [if_neg (by omega : 1 ≠ p), sub_zero]
                  exact one_ne_zero (h2'.symm.trans h1')
                have hdeg : poly.natDegree ≤ p := by
                  calc poly.natDegree ≤ max (Polynomial.X ^ p : Polynomial F2).natDegree (Polynomial.X : Polynomial F2).natDegree :=
                        Polynomial.natDegree_sub_le _ _
                    _ ≤ p := by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; omega
                have hsub_roots : (Finset.univ.filter (fun x : F2 => x ^ p = x)).val ⊆ poly.roots := by
                  intro x hx; rw [Finset.mem_val, Finset.mem_filter] at hx
                  rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]; simp [poly, hx.2]
                calc (Finset.univ.filter (fun x : F2 => x ^ p = x)).card
                    ≤ poly.roots.card := Multiset.card_le_card (Multiset.le_iff_subset (Finset.nodup _) |>.mpr hsub_roots)
                  _ ≤ poly.natDegree := Polynomial.card_roots' poly
                  _ ≤ p := hdeg
            have hw_mem : w ∈ Finset.image embF (Finset.univ : Finset (ZMod p)) := by
              rw [hsub, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hw⟩
            rcases Finset.mem_image.mp hw_mem with ⟨c, _, hc'⟩; exact ⟨c, hc'⟩
          have hfrob_sum : (((ξ : F2) + (ξ : F2) ^ p) / 2) ^ p = ((ξ : F2) + (ξ : F2) ^ p) / 2 := by
            have hfp : ∀ z : F2, (z ^ p) ^ p = z := fun z => by
              rw [← pow_mul, ← sq, ← hF2_card]; exact FiniteField.pow_card z
            rw [div_pow, add_pow_char, hfp, add_comm, show (2 : F2) ^ p = 2 by
              rw [← map_ofNat embF 2, ← map_pow, ZMod.pow_card]]
          have hfrob_diff : (((ξ : F2) - (ξ : F2) ^ p) / (2 * (u : F2))) ^ p =
              ((ξ : F2) - (ξ : F2) ^ p) / (2 * (u : F2)) := by
            have hfp : ∀ z : F2, (z ^ p) ^ p = z := fun z => by
              rw [← pow_mul, ← sq, ← hF2_card]; exact FiniteField.pow_card z
            rw [div_pow, sub_pow_char, hfp, mul_pow, hu_frob, show (2 : F2) ^ p = 2 by
              rw [← map_ofNat embF 2, ← map_pow, ZMod.pow_card]]
            rw [mul_neg, div_neg, ← neg_div, neg_sub]
          obtain ⟨a, ha⟩ := hfixed_in_base _ hfrob_sum
          obtain ⟨b, hb⟩ := hfixed_in_base _ hfrob_diff
          have hξ_ab : (ξ : F2) = embF a + embF b * (u : F2) := by
            rw [ha, hb, div_mul_eq_mul_div, mul_div_mul_right _ _ u.ne_zero, ← add_div]
            have hsum : (ξ : F2) + (ξ : F2) ^ p + ((ξ : F2) - (ξ : F2) ^ p) = 2 * (ξ : F2) := by ring
            rw [hsum, mul_div_cancel_left₀ _ h2ne0_F2]
          have hξp_ab : (ξ : F2) ^ p = embF a - embF b * (u : F2) := by
            rw [hξ_ab, add_pow_char, mul_pow, hu_frob, ← map_pow, ZMod.pow_card, ← map_pow, ZMod.pow_card]; ring
          have hdet_ab : a ^ 2 - (g : ZMod p) * b ^ 2 = 1 := by
            apply embF.injective
            rw [map_sub, map_pow, map_mul, map_pow, map_one]
            have h1 : (embF a + embF b * (u : F2)) * (embF a - embF b * (u : F2)) = 1 := by
              rw [← hξ_ab, ← hξp_ab, ← pow_succ', hξ_norm]
            have hu2 : (u : F2) ^ 2 = embF (g : ZMod p) := by rw [← Units.val_pow_eq_pow_val, hu_sq]; rfl
            linear_combination h1 + (embF b) ^ 2 * hu2
          let H : SL(2, ZMod p) := ⟨Matrix.of ![![a, (g : ZMod p) * b], ![b, a]], by
            rw [Matrix.det_fin_two]; simp; linear_combination hdet_ab⟩
          -- Show orderOf H = q by comparing H with ξ via the ring hom (a + b*u) ↦ [[a, g*b], [b, a]]!
          have hH_pow : ∀ n : ℕ, ∃ an bn : ZMod p, (H ^ n).1 = Matrix.of ![![an, (g : ZMod p) * bn], ![bn, an]] ∧
              (ξ : F2) ^ n = embF an + embF bn * (u : F2) := fun n => by
            induction n with
            | zero => exact ⟨1, 0, by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp, by simp⟩
            | succ n ih =>
              rcases ih with ⟨an, bn, hHn, hξn⟩
              refine ⟨an * a + (g : ZMod p) * bn * b, an * b + bn * a, ?_, ?_⟩
              · rw [pow_succ, sl2_val_mul_c, hHn]; ext r s
                rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
                  simp [H, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
              · rw [pow_succ, hξn, hξ_ab]
                have hu2 : (u : F2) ^ 2 = embF (g : ZMod p) := by rw [← Units.val_pow_eq_pow_val, hu_sq]; rfl
                simp only [map_add, map_mul]; linear_combination (embF bn * embF b) * hu2
          have hH_pow_q : H ^ q = 1 := by
            rcases hH_pow q with ⟨aq, bq, hHq, hξq⟩
            have hξq1 : (ξ : F2) ^ q = 1 := by rw [← Units.val_pow_eq_pow_val, ← hξ_ord, pow_orderOf_eq_one, Units.val_one]
            rw [hξq1] at hξq
            have hbq : bq = 0 := by
              by_contra hne
              have hu_eq : (u : F2) = embF ((1 - aq) * bq⁻¹) := by
                rw [map_mul, map_sub, map_one, map_inv₀]
                have hne' : embF bq ≠ 0 := (map_ne_zero embF).mpr hne
                have hsub : (1 : F2) - embF aq = embF bq * (u : F2) := by linear_combination hξq
                rw [hsub, mul_comm (embF bq), mul_inv_cancel_right₀ hne']
              exact hu_not_base _ hu_eq
            have haq : aq = 1 := embF.injective (by rw [hbq, map_zero, zero_mul, add_zero] at hξq; rw [map_one]; exact hξq.symm)
            apply Subtype.ext; rw [hHq, haq, hbq]; ext r s
            rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp
          have hH_ne1 : H ≠ 1 := fun h1 => by
            have ha1 : a = 1 := by have := congr_fun (congr_fun (congr_arg Subtype.val h1) 0) 0; simpa [H] using this
            have hb0 : b = 0 := by have := congr_fun (congr_fun (congr_arg Subtype.val h1) 1) 0; simpa [H] using this
            have hξ1 : ξ = 1 := Units.ext (by rw [hξ_ab, ha1, hb0, map_one, map_zero, zero_mul, add_zero, Units.val_one])
            have := hξ_ord; rw [hξ1, orderOf_one] at this; exact hq_prime.ne_one this.symm
          haveI : Fact q.Prime := ⟨hq_prime⟩
          exact ⟨q, hq_prime, hq2, H, orderOf_eq_prime hH_pow_q hH_ne1, by simp [H], by simp [H]⟩
        obtain ⟨q, hq, hq2, H, hH_ord, hH_diag, hH_off⟩ := hex_ns_torus
        have hy_comm_H : y * (eD H).1 = (eD H).1 * y := by
          let M0_inv : SL(2, ZMod p) := ⟨Matrix.of ![![0, -(i_u : ZMod p)], ![-(i_u : ZMod p), 0]], by
              rw [Matrix.det_fin_two]; simp [← sq, hi_sq]⟩
          have hM0_inv : M0⁻¹ = M0_inv :=
            inv_eq_of_mul_eq_one_left (Subtype.ext (by
              rw [sl2_val_mul_c]; ext r s
              rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
                simp [M0_inv, M0, Matrix.mul_apply, Fin.sum_univ_two, ← sq, hi_sq]))
          have hconj : conjDiag g (M0 * H * M0⁻¹) = H := Subtype.ext (by
            rw [hM0_inv]
            change (conjDiag g (M0 * H * M0_inv)).1 = H.1
            rw [hconjDiag_val]
            simp only [sl2_val_mul_c]
            ext r s
            rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
              simp only [M0, M0_inv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
                if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
                mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_zero,
                hH_diag, hH_off]
            · calc -((i_u : ZMod p) * H.1 1 1 * (i_u : ZMod p)) = -((i_u : ZMod p) ^ 2) * H.1 1 1 := by ring
                _ = H.1 1 1 := by rw [hi_sq]; ring
            · calc -((g : ZMod p) * ((i_u : ZMod p) * H.1 1 0 * (i_u : ZMod p))) = (g : ZMod p) * (-((i_u : ZMod p) ^ 2)) * H.1 1 0 := by ring
                _ = (g : ZMod p) * H.1 1 0 := by rw [hi_sq]; ring
            · calc -((g : ZMod p)⁻¹ * ((i_u : ZMod p) * ((g : ZMod p) * H.1 1 0) * (i_u : ZMod p)))
                  = ((g : ZMod p)⁻¹ * (g : ZMod p)) * (-((i_u : ZMod p) ^ 2)) * H.1 1 0 := by ring
                _ = H.1 1 0 := by rw [inv_mul_cancel₀ g.ne_zero, hi_sq]; ring
            · calc -((i_u : ZMod p) * H.1 1 1 * (i_u : ZMod p)) = -((i_u : ZMod p) ^ 2) * H.1 1 1 := by ring
                _ = H.1 1 1 := by rw [hi_sq]; ring)
          have h1 : y * (eD H).1 * y⁻¹ = (eD H).1 := by
            calc y * (eD H).1 * y⁻¹ = x * ((eD M0).1 * (eD H).1 * (eD M0)⁻¹.1) * x⁻¹ := by dsimp only [y]; simp only [Subgroup.coe_inv]; group
              _ = x * (eD (M0 * H * M0⁻¹)).1 * x⁻¹ := by simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
              _ = (eD (conjDiag g (M0 * H * M0⁻¹))).1 := hx_conj _
              _ = (eD H).1 := by rw [hconj]
          calc y * (eD H).1 = (y * (eD H).1 * y⁻¹) * y := by group
            _ = (eD H).1 * y := by rw [h1]
        have hord_eDH : orderOf (eD H).1 = q := by
          rw [Subgroup.orderOf_coe, eD.orderOf_eq H, hH_ord]
        exact hkill y q hq hq2 (eD H).1 hy_notD hy2 hord_eDH hy_comm_H (hz0_cent y) (hz0_cent _)
      · -- Case p ≡ 3 (mod 4): k = (p - 1) / 2 ≥ 3 is ODD! Set y := x^k (involution outside D) commuting with x^2!
        set k := (p - 1) / 2
        have hk_ge3 : 3 ≤ k := by omega
        have hk_odd : Odd k := ⟨m, hm⟩
        set y : G := x ^ k
        have hy_notD : y ∉ D := fun hy => by
          have hq : (QuotientGroup.mk x : G ⧸ D) ^ k = 1 := by
            rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hy
          have hq2 : (QuotientGroup.mk x : G ⧸ D) ^ 2 = 1 := by
            rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hx2_mem
          have hq1 : (QuotientGroup.mk x : G ⧸ D) = 1 := by
            rw [hm, pow_succ, pow_mul, hq2, one_pow, one_mul] at hq; exact hq
          exact hx_notD ((QuotientGroup.eq_one_iff _).mp hq1)
        have hy2 : y ^ 2 = 1 := by
          have hdg_k : (-dg_sl) ^ k = 1 := by
            have hg_k : g ^ k = -1 := by
              have hsq : (g ^ k) ^ 2 = 1 := by
                rw [← pow_mul, Nat.div_mul_cancel (by rcases hp_odd with ⟨r, hr⟩; omega), ← hord_g, pow_orderOf_eq_one]
              have hne1 : g ^ k ≠ 1 := fun h => by
                have hd := orderOf_dvd_of_pow_eq_one h; rw [hord_g] at hd
                have hle := Nat.le_of_dvd (by omega) hd; omega
              exact Units.ext ((sq_eq_one_iff.mp (by simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val hsq)).resolve_left
                (fun h => hne1 (Units.ext h)))
            have hpow : ∀ n : ℕ, (-dg_sl) ^ n = ⟨Matrix.diagonal ![(-(g : ZMod p)) ^ n, (-(g : ZMod p)⁻¹) ^ n], by
                rw [Matrix.det_diagonal, Fin.prod_univ_two]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, ← mul_pow,
                  neg_mul_neg, mul_inv_cancel₀ g.ne_zero, one_pow]⟩ := fun n => by
              induction n with
              | zero =>
                rw [pow_zero]; apply Subtype.ext; ext r s
                rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
                  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, Matrix.diagonal_apply,
                    Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, if_pos rfl, if_neg Fin.zero_ne_one,
                    if_neg Fin.zero_ne_one.symm, ite_true, ite_false]
              | succ n ih =>
                rw [pow_succ, ih]; apply Subtype.ext
                change (Matrix.diagonal ![(-(g : ZMod p)) ^ n, (-(g : ZMod p)⁻¹) ^ n]) * (-dg_sl).1 = _
                rw [Matrix.SpecialLinearGroup.coe_neg]
                ext r s
                rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
                  simp only [dg_sl, Matrix.neg_apply, Matrix.mul_apply,
                    Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                    if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
                    pow_succ, mul_zero, zero_mul, add_zero, zero_add, neg_zero]
            rw [hpow k]; apply Subtype.ext; ext r s
            have h1 : (-(g : ZMod p)) ^ k = 1 := by
              rw [neg_pow, Odd.neg_one_pow hk_odd, ← Units.val_pow_eq_pow_val, hg_k, Units.val_neg, Units.val_one]; ring
            have h2 : (-(g : ZMod p)⁻¹) ^ k = 1 := by
              rw [neg_pow, Odd.neg_one_pow hk_odd, inv_pow, ← Units.val_pow_eq_pow_val, hg_k, Units.val_neg, Units.val_one]; ring
            rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
              simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, Matrix.diagonal_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, if_pos rfl, if_neg Fin.zero_ne_one,
                if_neg Fin.zero_ne_one.symm, ite_true, ite_false, h1, h2]
          calc y ^ 2 = (x ^ 2) ^ k := by dsimp only [y]; rw [← pow_mul, mul_comm, pow_mul]
            _ = (eD (-dg_sl)).1 ^ k := by rw [← hM2_val, hneg]
            _ = (eD ((-dg_sl) ^ k)).1 := by rw [← Subgroup.coe_pow, ← map_pow]
            _ = 1 := by rw [hdg_k, map_one]; rfl
        obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
        have hq2 : q ≠ 2 := fun h => by subst h; rcases hq_dvd with ⟨s, hs⟩; omega
        -- Element h := (x ^ 2) ^ (k / q) has order q and commutes with y = x^k!
        have hdg_ord : orderOf (dg_sl ^ 2) = k := by
          have hpow : ∀ n : ℕ, (dg_sl ^ 2) ^ n = ⟨Matrix.diagonal ![((g ^ 2 : (ZMod p)ˣ) : ZMod p) ^ n, ((g ^ 2 : (ZMod p)ˣ) : ZMod p)⁻¹ ^ n], by
              rw [Matrix.det_diagonal, Fin.prod_univ_two]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, ← mul_pow,
                mul_inv_cancel₀ (g ^ 2).ne_zero, one_pow]⟩ := fun n => by
            induction n with
            | zero =>
              rw [pow_zero]; apply Subtype.ext; ext r s
              rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
                simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, Matrix.diagonal_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, if_pos rfl, if_neg Fin.zero_ne_one,
                  if_neg Fin.zero_ne_one.symm, ite_true, ite_false]
            | succ n ih =>
              rw [pow_succ, ih]; apply Subtype.ext
              change (Matrix.diagonal ![((g ^ 2 : (ZMod p)ˣ) : ZMod p) ^ n, ((g ^ 2 : (ZMod p)ˣ) : ZMod p)⁻¹ ^ n]) * (dg_sl ^ 2).1 = _
              rw [show (dg_sl ^ 2).1 = dg_sl.1 * dg_sl.1 from by rw [sq]; rfl]
              ext r s
              rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
                simp only [dg_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, if_pos rfl, if_neg Fin.zero_ne_one,
                  if_neg Fin.zero_ne_one.symm, ite_true, ite_false, Units.val_pow_eq_pow_val,
                  inv_pow, mul_zero, zero_mul, add_zero, zero_add] <;> ring
          have hg2_ord : orderOf (g ^ 2) = k := by
            rw [orderOf_pow, hord_g, Nat.gcd_eq_right (by rcases hp_odd with ⟨r, hr⟩; omega)]
          have h1 : (dg_sl ^ 2) ^ k = 1 := by
            rw [hpow k]; apply Subtype.ext; ext r s
            have ha : ((g ^ 2 : (ZMod p)ˣ) : ZMod p) ^ k = 1 := by
              rw [← Units.val_pow_eq_pow_val, ← hg2_ord, pow_orderOf_eq_one, Units.val_one]
            rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
              simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, Matrix.diagonal_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, if_pos rfl, if_neg Fin.zero_ne_one,
                if_neg Fin.zero_ne_one.symm, ite_true, ite_false, inv_pow, ha, inv_one]
          apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h1)
          rw [← hg2_ord]; apply orderOf_dvd_of_pow_eq_one; apply Units.ext
          have h2 := congr_fun (congr_fun (congr_arg Subtype.val (pow_orderOf_eq_one (dg_sl ^ 2))) 0) 0
          rw [hpow] at h2; simpa [Units.val_pow_eq_pow_val] using h2
        have hx4_eq : x ^ 4 = (eD (dg_sl ^ 2)).1 := by
          have hsq_neg : (-dg_sl) ^ 2 = dg_sl ^ 2 := Subtype.ext (by rw [sq, sq, sl2_val_mul_c, sl2_val_mul_c]; simp)
          calc x ^ 4 = (x ^ 2) ^ 2 := by rw [← pow_mul]
            _ = (eD (-dg_sl)).1 ^ 2 := by rw [← hM2_val, hneg]
            _ = (eD ((-dg_sl) ^ 2)).1 := by rw [← Subgroup.coe_pow, ← map_pow]
            _ = (eD (dg_sl ^ 2)).1 := by rw [hsq_neg]
        set h : G := (x ^ 4) ^ (k / q)
        have hh_ord : orderOf h = q := by
          dsimp only [h]; rw [hx4_eq, ← Subgroup.coe_pow, Subgroup.orderOf_coe, orderOf_pow,
            eD.orderOf_eq (dg_sl ^ 2), hdg_ord,
            Nat.gcd_eq_right (Nat.div_dvd_of_dvd hq_dvd)]
          exact Nat.div_div_self hq_dvd (by omega)
        have hyh : y * h = h * y := by
          dsimp only [y, h]; rw [← pow_mul, ← pow_add, add_comm, pow_add]
        exact hkill y q hq hq2 h hy_notD hy2 hh_ord hyh (hz0_cent y) (hz0_cent h)
  -- Now M2 = dg_sl, so x^2 = eD dg_sl! Construct the explicit MulEquiv G ≃* TwoMinusPGL2 p!
  let F2 := GaloisField p 2
  let _ : Fintype F2 := Fintype.ofFinite F2
  have hF2_card : Fintype.card F2 = p ^ 2 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
  have hF2_units : Fintype.card F2ˣ = p ^ 2 - 1 := by rw [Fintype.card_units, hF2_card]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := F2ˣ)
  have hord_ζ : orderOf ζ = p ^ 2 - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, hF2_units]
  let embF := algebraMap (ZMod p) F2
  have hg_inF : embF (g : ZMod p) ≠ 0 := (map_ne_zero embF).mpr g.ne_zero
  let gu : F2ˣ := Units.mk0 (embF (g : ZMod p)) hg_inF
  have hex_u : ∃ u : F2ˣ, u ^ 2 = gu := by
    obtain ⟨k, hk⟩ := hζ gu
    have hpos : ∃ n : ℕ, ζ ^ n = gu := by
      have hp2_ge : 25 ≤ p ^ 2 := by nlinarith
      have hpm1_pos : (0 : ℤ) < ((p ^ 2 - 1 : ℕ) : ℤ) := by omega
      refine ⟨(k % ((p ^ 2 - 1 : ℕ) : ℤ)).toNat, ?_⟩
      have h1 : ζ ^ ((k % ((p ^ 2 - 1 : ℕ) : ℤ)).toNat : ℤ) = ζ ^ k := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg k hpm1_pos.ne')]
        have hdiv := Int.emod_add_mul_ediv k ((p ^ 2 - 1 : ℕ) : ℤ)
        have hgp : ζ ^ ((p ^ 2 - 1 : ℕ) : ℤ) = 1 := by rw [zpow_natCast, ← hord_ζ, pow_orderOf_eq_one]
        conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hgp, one_zpow, mul_one]
      rw [zpow_natCast] at h1; exact h1.trans hk
    rcases hpos with ⟨n, hn⟩
    have hgu_pm1 : gu ^ (p - 1) = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one]; change embF (g : ZMod p) ^ (p - 1) = 1
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hord_g, pow_orderOf_eq_one, Units.val_one, map_one])
    have hdvd : p ^ 2 - 1 ∣ n * (p - 1) := by
      rw [← hord_ζ]; exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hn, hgu_pm1])
    have hfac : p ^ 2 - 1 = (p + 1) * (p - 1) := by zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]; ring
    have hpp1_dvd : p + 1 ∣ n := by
      rw [hfac] at hdvd; exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < p - 1)).mp hdvd
    have h2dvd_n : 2 ∣ n := dvd_trans ⟨(p + 1) / 2, by rcases hp_odd with ⟨r, hr⟩; omega⟩ hpp1_dvd
    rcases h2dvd_n with ⟨t, rfl⟩
    exact ⟨ζ ^ t, by rw [← pow_mul, mul_comm t 2, hn]⟩
  obtain ⟨u, hu_sq⟩ := hex_u
  let ιSL : SL(2, ZMod p) →* SL(2, F2) := Matrix.SpecialLinearGroup.map embF
  have hι_mem : ∀ A : SL(2, ZMod p), ιSL A ∈ TwoMinusPGL2 p := fun A => by
    change Matrix.SpecialLinearGroup.toPGL (ιSL A) ∈ Subgroup.map (gl2ToPGL2Sq p) ⊤
    refine ⟨Matrix.SpecialLinearGroup.toGL A, Subgroup.mem_top _, ?_⟩
    change Matrix.ProjGenLinGroup.mk _ = Matrix.ProjGenLinGroup.mk _
    congr 1; apply Units.ext; ext r s; rfl
  let Ju : SL(2, F2) := ⟨Matrix.diagonal ![(u : F2), (u : F2)⁻¹], by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact mul_inv_cancel₀ u.ne_zero⟩
  have hJu_mem : Ju ∈ TwoMinusPGL2 p := by
    change Matrix.SpecialLinearGroup.toPGL Ju ∈ Subgroup.map (gl2ToPGL2Sq p) ⊤
    refine ⟨dg_gl, Subgroup.mem_top _, ?_⟩
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_center_iff]; intro X
    apply Units.ext; ext r s
    have hval : ((Units.map embF.mapMatrix.toMonoidHom dg_gl)⁻¹ * Matrix.SpecialLinearGroup.toGL Ju).1 =
        (u : F2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) F2) := by
      have hu2 : (u : F2) ^ 2 = embF (g : ZMod p) := by rw [← Units.val_pow_eq_pow_val, hu_sq]; rfl
      have hdg_inv' : (dg_gl⁻¹).1 = Matrix.diagonal ![(g : ZMod p)⁻¹, 1] := rfl
      change embF.mapMatrix (dg_gl⁻¹).1 * Ju.1 = (u : F2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) F2)
      rw [hdg_inv']
      ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
        simp only [Ju, Matrix.mul_apply, Fin.sum_univ_two, RingHom.mapMatrix_apply,
          Matrix.map_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, if_pos rfl, if_neg Fin.zero_ne_one,
          if_neg Fin.zero_ne_one.symm, ite_true, ite_false, map_zero, map_one, map_inv₀,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
      rw [← hu2, sq, mul_inv, mul_assoc, inv_mul_cancel₀ u.ne_zero, mul_one]
    change (X.1 * ((Units.map embF.mapMatrix.toMonoidHom dg_gl)⁻¹ * Matrix.SpecialLinearGroup.toGL Ju).1) r s =
      (((Units.map embF.mapMatrix.toMonoidHom dg_gl)⁻¹ * Matrix.SpecialLinearGroup.toGL Ju).1 * X.1) r s
    rw [hval, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hJu_sq : Ju ^ 2 = ιSL dg_sl := Subtype.ext (by
    have hu2 : (u : F2) * (u : F2) = embF (g : ZMod p) := by rw [← sq, ← Units.val_pow_eq_pow_val, hu_sq]; rfl
    have hu2_inv : (u : F2)⁻¹ * (u : F2)⁻¹ = (embF (g : ZMod p))⁻¹ := by rw [← mul_inv, hu2]
    dsimp only [ιSL]
    rw [sq, sl2_val_mul_c, Matrix.SpecialLinearGroup.map_apply_coe]; ext r s
    rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
      simp only [Ju, dg_sl, RingHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, if_pos rfl, if_neg Fin.zero_ne_one,
        if_neg Fin.zero_ne_one.symm, ite_true, ite_false, map_zero, map_inv₀,
        mul_zero, zero_mul, add_zero, zero_add, hu2, hu2_inv])
  have hJu_conj : ∀ A : SL(2, ZMod p), Ju * ιSL A * Ju⁻¹ = ιSL (conjDiag g A) := fun A => Subtype.ext (by
    have hu2 : (u : F2) ^ 2 = embF (g : ZMod p) := by rw [← Units.val_pow_eq_pow_val, hu_sq]; rfl
    have hJu_inv : Ju⁻¹ = ⟨Matrix.diagonal ![(u : F2)⁻¹, (u : F2)], by
        rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact inv_mul_cancel₀ u.ne_zero⟩ :=
      inv_eq_of_mul_eq_one_left (Subtype.ext (by
        change (Matrix.diagonal ![(u : F2)⁻¹, (u : F2)]) * Ju.1 = 1; ext r s
        rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
          simp only [Ju, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.one_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, if_pos rfl, if_neg Fin.zero_ne_one,
            if_neg Fin.zero_ne_one.symm, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add,
            inv_mul_cancel₀ u.ne_zero, mul_inv_cancel₀ u.ne_zero]))
    rw [hJu_inv]
    change Ju.1 * (ιSL A).1 * (Matrix.diagonal ![(u : F2)⁻¹, (u : F2)]) = (ιSL (conjDiag g A)).1
    dsimp only [ιSL]
    rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.map_apply_coe, hconjDiag_val]
    ext r s
    rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
      simp only [Ju, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
        map_mul, map_inv₀, ← hu2, mul_zero, zero_mul, add_zero, zero_add,
        mul_inv_cancel₀ u.ne_zero, inv_mul_cancel₀ u.ne_zero, mul_one, one_mul] <;>
      (try rw [mul_right_comm, mul_inv_cancel₀ u.ne_zero, one_mul]) <;>
      (try rw [mul_right_comm, inv_mul_cancel₀ u.ne_zero, one_mul]) <;>
      (try rw [mul_inv_cancel₀ u.ne_zero, one_mul]) <;>
      (try field_simp [u.ne_zero]) <;> (try ring))
  have hJu_not_in_ι : Ju ∉ ιSL.range := by
    rintro ⟨A, hA⟩
    have h00 : embF (A.1 0 0) = (u : F2) := congr_fun (congr_fun (congr_arg Subtype.val hA) 0) 0
    have hsq : embF (A.1 0 0 ^ 2) = embF (g : ZMod p) := by rw [map_pow, h00, ← Units.val_pow_eq_pow_val, hu_sq]; rfl
    have ha_ne0 : A.1 0 0 ≠ 0 := fun h0 => u.ne_zero (by rw [← h00, h0, map_zero])
    exact hg_nonsq ⟨Units.mk0 (A.1 0 0) ha_ne0, Units.ext (embF.injective hsq)⟩
  -- Define Ψ : G →* TwoMinusPGL2 p sending eD A ↦ ιSL A and (eD A) * x ↦ ιSL A * Ju!
  have hcoset : ∀ w : G, w ∉ D → w * x⁻¹ ∈ D := fun w hw => by
    have hq : (QuotientGroup.mk w : G ⧸ D) = QuotientGroup.mk x := by
      have hne1 : (QuotientGroup.mk w : G ⧸ D) ≠ 1 := fun h => hw ((QuotientGroup.eq_one_iff _).mp h)
      have hne2 : (QuotientGroup.mk x : G ⧸ D) ≠ 1 := fun h => hx_notD ((QuotientGroup.eq_one_iff _).mp h)
      let _ : Fintype (G ⧸ D) := Fintype.ofFinite _
      have hfc : Fintype.card (G ⧸ D) = 2 := by rw [← Nat.card_eq_fintype_card]; exact hidx2
      by_contra hne
      have h3 : ({1, QuotientGroup.mk w, QuotientGroup.mk x} : Finset (G ⧸ D)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne]
        · simp [Ne.symm hne1, Ne.symm hne2]
      have hle := Finset.card_le_univ ({1, QuotientGroup.mk w, QuotientGroup.mk x} : Finset (G ⧸ D))
      rw [h3, hfc] at hle; omega
    exact (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq, mul_inv_cancel])
  let Ψfun : G → TwoMinusPGL2 p := fun w =>
    if hw : w ∈ D then
      ⟨ιSL (eD.symm ⟨w, hw⟩), hι_mem _⟩
    else
      ⟨ιSL (eD.symm ⟨w * x⁻¹, hcoset w hw⟩) * Ju, (TwoMinusPGL2 p).mul_mem (hι_mem _) hJu_mem⟩
  have hΨ_D : ∀ A : SL(2, ZMod p), (Ψfun (eD A).1).1 = ιSL A := fun A => by
    dsimp only [Ψfun]; rw [dif_pos (eD A).2]; simp
  have hΨ_Dx : ∀ A : SL(2, ZMod p), (Ψfun ((eD A).1 * x)).1 = ιSL A * Ju := fun A => by
    have hnot : (eD A).1 * x ∉ D := fun h => hx_notD (by
      have : x = (eD A)⁻¹.1 * ((eD A).1 * x) := by simp only [Subgroup.coe_inv]; group
      rw [this]; exact D.mul_mem (eD A)⁻¹.2 h)
    dsimp only [Ψfun]; rw [dif_neg hnot]
    have h1 : (⟨(eD A).1 * x * x⁻¹, hcoset _ hnot⟩ : D) = eD A := Subtype.ext (by group)
    rw [h1, eD.symm_apply_apply]
  have hdecomp_G : ∀ w : G, (∃ A, w = (eD A).1) ∨ (∃ A, w = (eD A).1 * x) := fun w => by
    by_cases hw : w ∈ D
    · left; exact ⟨eD.symm ⟨w, hw⟩, congr_arg Subtype.val (eD.apply_symm_apply ⟨w, hw⟩).symm⟩
    · right; refine ⟨eD.symm ⟨w * x⁻¹, hcoset w hw⟩, ?_⟩
      have := congr_arg Subtype.val (eD.apply_symm_apply ⟨w * x⁻¹, hcoset w hw⟩); calc w = (w * x⁻¹) * x := by group
        _ = _ := by rw [this]
  let Ψ : G →* TwoMinusPGL2 p :=
    { toFun := Ψfun
      map_one' := Subtype.ext (by
        have h1 : (1 : G) = (eD 1).1 := by rw [map_one]; rfl
        rw [h1, hΨ_D, map_one]; rfl)
      map_mul' := fun w1 w2 => Subtype.ext (by
        change (Ψfun (w1 * w2)).1 = (Ψfun w1).1 * (Ψfun w2).1
        rcases hdecomp_G w1 with ⟨A, rfl⟩ | ⟨A, rfl⟩ <;> rcases hdecomp_G w2 with ⟨B, rfl⟩ | ⟨B, rfl⟩
        · rw [← Subgroup.coe_mul, ← map_mul, hΨ_D, hΨ_D, hΨ_D, map_mul]
        · rw [← mul_assoc, ← Subgroup.coe_mul, ← map_mul, hΨ_Dx, hΨ_D, hΨ_Dx, map_mul, mul_assoc]
        · have heq : (eD A).1 * x * (eD B).1 = (eD (A * conjDiag g B)).1 * x := by
            rw [map_mul, Subgroup.coe_mul, ← hx_conj B]; group
          rw [heq, hΨ_Dx, hΨ_Dx, hΨ_D, map_mul, ← hJu_conj B]; group
        · have heq : (eD A).1 * x * ((eD B).1 * x) = (eD (A * conjDiag g B * dg_sl)).1 := by
            rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, ← hx_conj B, ← hM2_pos, hM2_val, sq]; group
          rw [heq, hΨ_D, hΨ_Dx, hΨ_Dx, map_mul, map_mul, ← hJu_conj B, ← hJu_sq, sq]; group) }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_one]; intro w hw
    have hval : (Ψfun w).1 = 1 := congr_arg Subtype.val hw
    rcases hdecomp_G w with ⟨A, rfl⟩ | ⟨A, rfl⟩
    · rw [hΨ_D] at hval
      have hA1 : A = 1 := Subtype.ext (by
        ext r s; apply embF.injective
        have := congr_fun (congr_fun (congr_arg Subtype.val hval) r) s
        rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
          simpa [ιSL, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] using this)
      rw [hA1, map_one]; rfl
    · exfalso; rw [hΨ_Dx] at hval
      exact hJu_not_in_ι ⟨A⁻¹, by rw [map_inv]; exact (eq_inv_of_mul_eq_one_right hval).symm⟩
  -- Compare cardinalities: |TwoMinusPGL2 p| = 2 * |SL(2, ZMod p)| = |G|!
  have hcard_TM : Nat.card (TwoMinusPGL2 p) = 2 * Nat.card (SL(2, ZMod p)) := by
    let φ : TwoMinusPGL2 p →* PGL(2, ZMod p) :=
      { toFun := fun M =>
          -- Pull back M.1 ∈ toPGL⁻¹(gl2ToPGL2Sq(GL_2(p))) to PGL(2, ZMod p)!
          -- Even simpler: compute |TwoMinusPGL2 p| via toPGL restriction to Subgroup.map (gl2ToPGL2Sq p) ⊤!
          1
        map_one' := rfl, map_mul' := fun _ _ => (one_mul 1).symm }
    -- Direct cardinality of TwoMinusPGL2 p via ker(toPGL) = {±1} and image = gl2ToPGL2Sq.range ≃* PGL(2, ZMod p)!
    let f : TwoMinusPGL2 p →* Subgroup.map (gl2ToPGL2Sq p) ⊤ :=
      { toFun := fun M => ⟨Matrix.SpecialLinearGroup.toPGL M.1, M.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
    have hf_surj : Function.Surjective f := by
      rintro ⟨_, ⟨M, -, rfl⟩⟩
      -- Every M ∈ GL(2, ZMod p) has det M = c^2 in F2ˣ, so c⁻¹ • M ∈ SL(2, F2) maps to gl2ToPGL2Sq M!
      have hM_ne : embF (M.det : ZMod p) ≠ 0 := (map_ne_zero embF).mpr M.det.ne_zero
      let du : F2ˣ := Units.mk0 (embF (M.det : ZMod p)) hM_ne
      have hex_sq : ∃ w : F2ˣ, w ^ 2 = du := by
        obtain ⟨k, hk⟩ := hζ du
        have hpos : ∃ n : ℕ, ζ ^ n = du := by
          have hp2_ge : 25 ≤ p ^ 2 := by nlinarith
          have hpm1_pos : (0 : ℤ) < ((p ^ 2 - 1 : ℕ) : ℤ) := by omega
          refine ⟨(k % ((p ^ 2 - 1 : ℕ) : ℤ)).toNat, ?_⟩
          have h1 : ζ ^ ((k % ((p ^ 2 - 1 : ℕ) : ℤ)).toNat : ℤ) = ζ ^ k := by
            rw [Int.toNat_of_nonneg (Int.emod_nonneg k hpm1_pos.ne')]
            have hdiv := Int.emod_add_mul_ediv k ((p ^ 2 - 1 : ℕ) : ℤ)
            have hgp : ζ ^ ((p ^ 2 - 1 : ℕ) : ℤ) = 1 := by rw [zpow_natCast, ← hord_ζ, pow_orderOf_eq_one]
            conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hgp, one_zpow, mul_one]
          rw [zpow_natCast] at h1; exact h1.trans hk
        rcases hpos with ⟨n, hn⟩
        have hdu_pm1 : du ^ (p - 1) = 1 := Units.ext (by
          rw [Units.val_pow_eq_pow_val, Units.val_one]; change embF (M.det : ZMod p) ^ (p - 1) = 1
          rw [← map_pow, ← Units.val_pow_eq_pow_val, ← ZMod.card_units, pow_card_eq_one, Units.val_one, map_one])
        have hdvd : p ^ 2 - 1 ∣ n * (p - 1) := by
          rw [← hord_ζ]; exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hn, hdu_pm1])
        have hfac : p ^ 2 - 1 = (p + 1) * (p - 1) := by zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]; ring
        have hpp1_dvd : p + 1 ∣ n := by
          rw [hfac] at hdvd; exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < p - 1)).mp hdvd
        have h2dvd_n : 2 ∣ n := dvd_trans ⟨(p + 1) / 2, by rcases hp_odd with ⟨r, hr⟩; omega⟩ hpp1_dvd
        rcases h2dvd_n with ⟨t, rfl⟩
        exact ⟨ζ ^ t, by rw [← pow_mul, mul_comm t 2, hn]⟩
      obtain ⟨w, hw⟩ := hex_sq
      let A : SL(2, F2) := ⟨(w⁻¹ : F2ˣ).1 • embF.mapMatrix M.1, by
        rw [Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det]
        have hw2 : (w : F2) ^ 2 = embF (M.det : ZMod p) := by rw [← Units.val_pow_eq_pow_val, hw]; rfl
        change ((w⁻¹ : F2ˣ) : F2) ^ 2 * embF (M.det : ZMod p) = 1
        rw [← hw2, Units.val_inv_eq_inv_val, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 w.ne_zero)]⟩
      have hA_pgl : Matrix.SpecialLinearGroup.toPGL A = gl2ToPGL2Sq p M := by
        apply QuotientGroup.eq.mpr; rw [Subgroup.mem_center_iff]; intro X
        apply Units.ext; ext r s
        have hval : ((Matrix.SpecialLinearGroup.toGL A)⁻¹ * Units.map embF.mapMatrix.toMonoidHom M).1 =
            (w : F2) • (1 : Matrix (Fin 2) (Fin 2) F2) := by
          have hA_inv : (Matrix.SpecialLinearGroup.toGL A)⁻¹.1 = (w : F2) • embF.mapMatrix (M⁻¹).1 := by
            have hmul : ((w : F2) • embF.mapMatrix (M⁻¹).1) * A.1 = 1 := by
              change ((w : F2) • embF.mapMatrix (M⁻¹).1) * ((w⁻¹ : F2ˣ).1 • embF.mapMatrix M.1) = 1
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul,
                ← map_mul, show (M⁻¹).1 * M.1 = 1 from congr_arg Units.val (inv_mul_cancel M), map_one]
            have h1 : (Matrix.SpecialLinearGroup.toGL A)⁻¹ * Matrix.SpecialLinearGroup.toGL A = 1 := inv_mul_cancel _
            have h2 := congr_arg (· * (Matrix.SpecialLinearGroup.toGL A)⁻¹.1) hmul
            rw [Matrix.mul_assoc, show A.1 * (Matrix.SpecialLinearGroup.toGL A)⁻¹.1 = 1 from congr_arg Units.val (mul_inv_cancel _),
              Matrix.mul_one, Matrix.one_mul] at h2
            exact h2.symm
          change (Matrix.SpecialLinearGroup.toGL A)⁻¹.1 * embF.mapMatrix M.1 = _
          rw [hA_inv, Matrix.smul_mul, ← map_mul, show (M⁻¹).1 * M.1 = 1 from congr_arg Units.val (inv_mul_cancel M), map_one]
        change (X.1 * ((Matrix.SpecialLinearGroup.toGL A)⁻¹ * Units.map embF.mapMatrix.toMonoidHom M).1) r s =
          (((Matrix.SpecialLinearGroup.toGL A)⁻¹ * Units.map embF.mapMatrix.toMonoidHom M).1 * X.1) r s
        rw [hval, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      have hA_mem : A ∈ TwoMinusPGL2 p := by
        change Matrix.SpecialLinearGroup.toPGL A ∈ Subgroup.map (gl2ToPGL2Sq p) ⊤
        rw [hA_pgl]; exact ⟨M, Subgroup.mem_top _, rfl⟩
      exact ⟨⟨A, hA_mem⟩, Subtype.ext hA_pgl⟩
    have hf_ker : Nat.card f.ker = 2 := by
      have hm1_mem : (-1 : SL(2, F2)) ∈ TwoMinusPGL2 p := by
        have : (-1 : SL(2, F2)) = ιSL (-1) := Subtype.ext (by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [ιSL])
        rw [this]; exact hι_mem (-1)
      have hker_eq : f.ker =
          { carrier := {1, ⟨-1, hm1_mem⟩}
            one_mem' := Or.inl rfl
            mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [Subtype.ext_iff]
            inv_mem' := by rintro a (rfl | rfl) <;> simp [Subtype.ext_iff] } := by
        ext M; constructor
        · intro hM
          have hcent := Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff _).mp (congr_arg Subtype.val hM))
          let E01 : Matrix.GeneralLinearGroup (Fin 2) F2 :=
            ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]],
              by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
              by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
          let E10 : Matrix.GeneralLinearGroup (Fin 2) F2 :=
            ⟨Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![1, 0], ![-1, 1]],
              by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
              by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
          have h1 := congr_arg Units.val (hcent E01); have h2 := congr_arg Units.val (hcent E10)
          have h10 : M.1.1 1 0 = 0 := by have := congr_fun (congr_fun h1 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
          have h01 : M.1.1 0 1 = 0 := by have := congr_fun (congr_fun h2 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
          have hdiag : M.1.1 0 0 = M.1.1 1 1 := by have := congr_fun (congr_fun h1 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; exact this.symm
          have hsq : M.1.1 0 0 ^ 2 = 1 := by have hd := M.1.2; rw [Matrix.det_fin_two, h01, h10, ← hdiag] at hd; linear_combination hd
          rcases sq_eq_one_iff.mp hsq with h00 | h00
          · left; apply Subtype.ext; apply Subtype.ext; ext r s
            rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [h01, h10, ← hdiag, h00]
          · right; apply Subtype.ext; apply Subtype.ext; ext r s
            rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [h01, h10, ← hdiag, h00]
        · rintro (rfl | rfl)
          · exact f.ker.one_mem
          · apply Subtype.ext; exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_center_iff.mpr fun X => Units.ext (by simp))
      have hm1_ne : (⟨-1, hm1_mem⟩ : TwoMinusPGL2 p) ≠ 1 := fun h => by
        have h00 := congr_fun (congr_fun (congr_arg (fun z : TwoMinusPGL2 p => z.1.1) h) 0) 0
        simp at h00
        have : (2 : F2) = 0 := by linear_combination -h00
        exact h2ne0 (embF.injective (by rw [map_ofNat, map_zero]; exact this))
      have h1K : (1 : TwoMinusPGL2 p) ∈ f.ker := hker_eq.symm ▸ Or.inl rfl
      have hm1K : (⟨-1, hm1_mem⟩ : TwoMinusPGL2 p) ∈ f.ker := hker_eq.symm ▸ Or.inr rfl
      let e2 : Fin 2 ≃ f.ker :=
        Equiv.ofBijective (fun i => if i = 0 then ⟨1, h1K⟩ else ⟨⟨-1, hm1_mem⟩, hm1K⟩)
          ⟨fun a b hab => by
            fin_cases a <;> fin_cases b <;>
              simp only [Fin.isValue, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm,
                ite_true, ite_false] at hab <;>
              first | rfl | exact absurd (congr_arg Subtype.val hab) hm1_ne | exact absurd (congr_arg Subtype.val hab) hm1_ne.symm,
           fun ⟨x, hx⟩ => by
             rw [hker_eq] at hx; rcases hx with rfl | rfl
             · exact ⟨0, by simp⟩
             · exact ⟨1, by simp⟩⟩
      rw [← Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hmap_card : Nat.card (Subgroup.map (gl2ToPGL2Sq p) ⊤) = Nat.card (PGL(2, ZMod p)) := by
      have hker : (gl2ToPGL2Sq p).ker = Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) := by
        ext M; constructor
        · intro hM
          have hcent := Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff _).mp hM)
          rw [Subgroup.mem_center_iff]; intro X
          apply Units.ext; ext r s; apply embF.injective
          let X' : Matrix.GeneralLinearGroup (Fin 2) F2 :=
            ⟨embF.mapMatrix X.1, embF.mapMatrix (X⁻¹).1,
              by rw [← RingHom.map_mul embF.mapMatrix, show X.1 * (X⁻¹).1 = 1 from congr_arg Units.val (mul_inv_cancel X), RingHom.map_one],
              by rw [← RingHom.map_mul embF.mapMatrix, show (X⁻¹).1 * X.1 = 1 from congr_arg Units.val (inv_mul_cancel X), RingHom.map_one]⟩
          have h1 := congr_fun (congr_fun (congr_arg (Units.val : Matrix.GeneralLinearGroup (Fin 2) F2 → Matrix (Fin 2) (Fin 2) F2) (hcent X')) r) s
          simp only [Units.val_mul] at h1
          simpa [X', Matrix.mul_apply, Fin.sum_univ_two, RingHom.mapMatrix_apply] using h1
        · intro hM
          have hcent := Subgroup.mem_center_iff.mp hM
          let E01 : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
            ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]],
              by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
              by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
          let E10 : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
            ⟨Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![1, 0], ![-1, 1]],
              by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
              by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
          have h1 := congr_arg Units.val (hcent E01); have h2 := congr_arg Units.val (hcent E10)
          have h10 : M.1 1 0 = 0 := by have := congr_fun (congr_fun h1 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
          have h01 : M.1 0 1 = 0 := by have := congr_fun (congr_fun h2 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
          have hdiag : M.1 0 0 = M.1 1 1 := by have := congr_fun (congr_fun h1 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; exact this.symm
          exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_center_iff.mpr fun X => Units.ext (by
            ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, RingHom.mapMatrix_apply, h01, h10, ← hdiag, mul_comm]))
      have hrange : Subgroup.map (gl2ToPGL2Sq p) ⊤ = (gl2ToPGL2Sq p).range := (MonoidHom.range_eq_map _).symm
      rw [hrange]
      have e1 := QuotientGroup.quotientKerEquivRange (gl2ToPGL2Sq p)
      rw [← Nat.card_congr e1.toEquiv, hker]; rfl
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv, hmap_card, hf_ker, mul_comm] at h1
    have hcard_PGL : Nat.card (PGL(2, ZMod p)) = p * (p ^ 2 - 1) := by
      rw [Nat.card_congr (pgl2ZModEquivGaloisField1 p).toEquiv, card_PGL2_field (GaloisField p 1), GaloisField.card p 1 (by decide), pow_one]
    rw [h1, hcard_PGL, card_SL2_zmod p]
  have hcard_G : Nat.card G = 2 * Nat.card (SL(2, ZMod p)) := by
    have h1 := Subgroup.index_mul_card D
    rw [hidx2, ← Nat.card_congr eD.toEquiv] at h1; exact h1.symm
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (TwoMinusPGL2 p) := Fintype.ofFinite _
  exact ⟨MulEquiv.ofBijective Ψ ((Fintype.bijective_iff_injective_and_card Ψ).mpr ⟨hΨ_inj, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_G, hcard_TM]⟩)⟩

/-- Helper: `solvableRadical (G ⧸ solvableRadical G) = ⊥` for any finite group `G`. -/
lemma solvableRadical_quotient_bot {G : Type*} [Group G] [Finite G] :
    solvableRadical (G ⧸ solvableRadical G) = ⊥ := by
  rw [eq_bot_iff]
  let Z := solvableRadical G
  let M : Subgroup G := (solvableRadical (G ⧸ Z)).comap (QuotientGroup.mk' Z)
  have hM_norm : M.Normal := (inferInstance : (solvableRadical (G ⧸ Z)).Normal).comap (QuotientGroup.mk' Z)
  have hM_solv : Group.IsSolvable M := by
    have hZ_solv : Group.IsSolvable Z := isSolvable_solvableRadical
    have hQ_solv : Group.IsSolvable (solvableRadical (G ⧸ Z)) := isSolvable_solvableRadical
    let f : M →* solvableRadical (G ⧸ Z) :=
      { toFun := fun x => ⟨QuotientGroup.mk x.1, x.2⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, hy⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨⟨g, hy⟩, Subtype.ext rfl⟩
    have hker_solv : Group.IsSolvable f.ker := by
      let emb : f.ker →* Z :=
        { toFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff _).mp (congr_arg Subtype.val x.2)⟩
          map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
      have hinj : Function.Injective emb := fun a b h =>
        Subtype.ext (Subtype.ext (congr_arg (Subtype.val : Z → G) h))
      let e : f.ker ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict
        ⟨fun a b h => hinj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
      exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
    have hq_solv : Group.IsSolvable (M ⧸ f.ker) :=
      Group.isSolvable_of_surjective (f := (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).symm.toMonoidHom)
        (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).symm.surjective
    exact Group.isSolvable_of_ker_le_range (f := f.ker.subtype) (g := QuotientGroup.mk' f.ker) (by
      rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
  have hM_le_Z : M ≤ Z := le_solvableRadical hM_norm hM_solv
  intro y hy
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  have hgM : g ∈ M := hy
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr (hM_le_Z hgM))

/-- Helper: every noncyclic finite `2`-group admits a surjective homomorphism onto `C_2^2`. -/
private lemma exists_surj_c2sq_of_noncyclic_2group {P : Type*} [Group P] [Finite P]
    (hP2 : IsPGroup 2 P) (hnc : ¬ IsCyclic P) :
    ∃ ρ : P →* Multiplicative (Fin 2 → ZMod 2), Function.Surjective ρ := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Every maximal subgroup of a finite 2-group has index 2 and is normal!
  have hmax_idx2 : ∀ M : Subgroup P, IsCoatom M → M.Normal ∧ M.index = 2 := fun M hM => by
    have hP_nilp : Group.IsNilpotent P := hP2.isNilpotent
    have hnc_cond : NormalizerCondition P := Group.normalizerCondition_of_isNilpotent
    have hM_lt : M < ⊤ := hM.1.lt_top
    have hM_lt_norm : M < Subgroup.normalizer (M : Set P) := hnc_cond M hM_lt
    have hnorm_top : Subgroup.normalizer (M : Set P) = ⊤ := hM.2 _ hM_lt_norm
    have hM_norm : M.Normal := Subgroup.normalizer_eq_top_iff.mp hnorm_top
    haveI : M.Normal := hM_norm
    have hQ2 : IsPGroup 2 (P ⧸ M) := hP2.to_quotient M
    obtain ⟨k, hk⟩ := hQ2.exists_card_eq
    have hk_pos : 1 ≤ k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk
      have hidx1 : M.index = 1 := hk
      exact hM.1 (Subgroup.index_eq_one.mp hidx1)
    have hk1 : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      -- P ⧸ M has a proper nontrivial subgroup (of order 2) since |P ⧸ M| = 2^k ≥ 4!
      have h2_dvd : 2 ∣ Nat.card (P ⧸ M) := by rw [hk]; exact dvd_pow_self 2 (by omega)
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_natCard 2 h2_dvd
      let K := (Subgroup.zpowers y).comap (QuotientGroup.mk' M)
      have hM_lt_K : M < K := lt_of_le_of_ne (fun x hx => by
          change QuotientGroup.mk x ∈ Subgroup.zpowers y
          rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact Subgroup.one_mem _)
        (fun heq => by
          obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective y
          have hgK : g ∈ K := by change QuotientGroup.mk g ∈ Subgroup.zpowers y; rw [hg]; exact Subgroup.mem_zpowers y
          rw [← heq] at hgK
          have hy1 : y = 1 := by rw [← hg]; exact (QuotientGroup.eq_one_iff g).mpr hgK
          rw [hy1, orderOf_one] at hy; omega)
      have hK_top : K = ⊤ := hM.2 K hM_lt_K
      have hzp_top : Subgroup.zpowers y = ⊤ := eq_top_iff.mpr fun z _ => by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
        have hgK : g ∈ K := hK_top.symm ▸ Subgroup.mem_top g
        exact hgK
      have hc := Nat.card_zpowers y
      rw [hy, hzp_top, Nat.card_congr Subgroup.topEquiv.toEquiv, hk] at hc
      have : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)
      omega
    exact ⟨hM_norm, by change Nat.card (P ⧸ M) = 2; rw [hk, hk1, pow_one]⟩
  -- Pick two distinct maximal subgroups M1, M2 of P (if unique maximal subgroup M, any x ∉ M generates P)!
  have hex_max : ∃ M : Subgroup P, IsCoatom M := by
    have hnt : Nontrivial P := by
      by_contra h; rw [not_nontrivial_iff_subsingleton] at h
      exact hnc isCyclic_of_subsingleton
    -- Finite set of proper subgroups is nonempty (contains ⊥); pick maximal element!
    let _ : Fintype (Subgroup P) := Fintype.ofFinite _
    let Props : Finset (Subgroup P) := Finset.univ.filter (fun H : Subgroup P => H ≠ ⊤)
    have hne : Props.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_ne_top⟩⟩
    obtain ⟨M, hM_in, hM_max⟩ := Props.exists_maximal hne
    refine ⟨M, (Finset.mem_filter.mp hM_in).2, fun K hMK => ?_⟩
    by_contra hK_ne
    exact hMK.not_ge (hM_max (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK_ne⟩) hMK.le)
  obtain ⟨M1, hM1⟩ := hex_max
  have hex_M2 : ∃ M2 : Subgroup P, IsCoatom M2 ∧ M2 ≠ M1 := by
    by_contra hall; push Not at hall
    -- Pick x ∈ P \ M1; then zpowers x = ⊤ (else zpowers x lies in some maximal M2 = M1, contradiction)!
    have hex_x : ∃ x : P, x ∉ M1 := by
      by_contra h; push Not at h; exact hM1.1 (eq_top_iff.mpr fun g _ => h g)
    obtain ⟨x, hx⟩ := hex_x
    have htop : Subgroup.zpowers x = ⊤ := by
      by_contra hne
      let _ : Fintype (Subgroup P) := Fintype.ofFinite _
      let S : Finset (Subgroup P) := Finset.univ.filter (fun H : Subgroup P => Subgroup.zpowers x ≤ H ∧ H ≠ ⊤)
      have hSne : S.Nonempty := ⟨Subgroup.zpowers x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hne⟩⟩
      obtain ⟨M2, hM2_in, hM2_max⟩ := S.exists_maximal hSne
      have hM2_mem := Finset.mem_filter.mp hM2_in
      have hM2_coat : IsCoatom M2 := ⟨hM2_mem.2.2, fun K hlt => by
        by_contra hK; exact hlt.not_ge (hM2_max (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM2_mem.2.1.trans hlt.le, hK⟩) hlt.le)⟩
      have hEq := hall M2 hM2_coat
      exact hx (hEq ▸ hM2_mem.2.1 (Subgroup.mem_zpowers x))
    exact hnc ⟨x, fun g => (htop.symm ▸ Subgroup.mem_top g : g ∈ Subgroup.zpowers x)⟩
  obtain ⟨M2, hM2, hM2_ne⟩ := hex_M2
  obtain ⟨hM1_norm, hM1_idx⟩ := hmax_idx2 M1 hM1
  obtain ⟨hM2_norm, hM2_idx⟩ := hmax_idx2 M2 hM2
  haveI : M1.Normal := hM1_norm
  haveI : M2.Normal := hM2_norm
  -- Build surjective homs f1, f2 : P →* Multiplicative (ZMod 2) with kernels M1, M2!
  have hmk_c2 : ∀ (M : Subgroup P) [M.Normal], M.index = 2 →
      ∃ f : P →* Multiplicative (ZMod 2), f.ker = M ∧ Function.Surjective f := fun M _ hidx => by
    have hc : Nat.card (P ⧸ M) = 2 := hidx
    have hcyc : IsCyclic (P ⧸ M) := isCyclic_of_prime_card (p := 2) hc
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hg_ord : orderOf g = 2 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hc]
    have hg2 : g ^ 2 = 1 := hg_ord ▸ pow_orderOf_eq_one g
    have hg_ne1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg_ord; omega
    let φc : Multiplicative (ZMod 2) →* (P ⧸ M) :=
      { toFun := fun t => g ^ (Multiplicative.toAdd t).val
        map_one' := by simp
        map_mul' := fun a b => by
          rw [toAdd_mul, ZMod.val_add, ← pow_add]
          have hm := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) 2
          conv_rhs => rw [← hm, pow_add, pow_mul, hg2, one_pow, one_mul] }
    let e : Multiplicative (ZMod 2) ≃* (P ⧸ M) := MulEquiv.ofBijective φc
      (by
        let _ : Fintype (P ⧸ M) := Fintype.ofFinite _
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]⟩
        rw [injective_iff_map_eq_one]; intro t ht
        change g ^ (Multiplicative.toAdd t).val = 1 at ht
        have hd := orderOf_dvd_of_pow_eq_one ht; rw [hg_ord] at hd
        have h0 := Nat.eq_zero_of_dvd_of_lt hd (Multiplicative.toAdd t).val_lt
        exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h0))
    refine ⟨e.symm.toMonoidHom.comp (QuotientGroup.mk' M), ?_, e.symm.surjective.comp (QuotientGroup.mk'_surjective M)⟩
    ext x; simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      map_eq_one_iff _ e.symm.injective, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  obtain ⟨f1, hf1_ker, hf1_surj⟩ := hmk_c2 M1 hM1_idx
  obtain ⟨f2, hf2_ker, hf2_surj⟩ := hmk_c2 M2 hM2_idx
  -- Since M1 ≠ M2 and both have index 2, M1 ≰ M2 and M2 ≰ M1, so (f1, f2) is SURJECTIVE onto C_2^2!
  have hex1 : ∃ x1 ∈ M1, x1 ∉ M2 := by
    by_contra h; push Not at h
    exact hM2.1 (hM1.2 M2 (lt_of_le_of_ne h hM2_ne.symm))
  have hex2 : ∃ x2 ∈ M2, x2 ∉ M1 := by
    by_contra h; push Not at h
    exact hM1.1 (hM2.2 M1 (lt_of_le_of_ne h hM2_ne))
  obtain ⟨x1, hx1_1, hx1_2⟩ := hex1
  obtain ⟨x2, hx2_2, hx2_1⟩ := hex2
  let ρ : P →* Multiplicative (Fin 2 → ZMod 2) :=
    { toFun := fun g => Multiplicative.ofAdd ![Multiplicative.toAdd (f1 g), Multiplicative.toAdd (f2 g)]
      map_one' := by
        apply Multiplicative.toAdd.injective; rw [toAdd_ofAdd, toAdd_one]
        ext i; fin_cases i <;> simp
      map_mul' := fun a b => by
        apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd, toAdd_mul, map_mul]
        ext i; fin_cases i <;> simp }
  refine ⟨ρ, fun v => ?_⟩
  have hf1_x1 : Multiplicative.toAdd (f1 x1) = 0 := by
    have : f1 x1 = 1 := MonoidHom.mem_ker.mp (hf1_ker.symm ▸ hx1_1); rw [this]; rfl
  have hf2_x1 : Multiplicative.toAdd (f2 x1) = 1 := by
    have hne : f2 x1 ≠ 1 := fun h => hx1_2 (hf2_ker ▸ MonoidHom.mem_ker.mpr h)
    have hlt := (Multiplicative.toAdd (f2 x1)).val_lt
    have hv1 : (Multiplicative.toAdd (f2 x1)).val = 1 := by
      have : (Multiplicative.toAdd (f2 x1)).val ≠ 0 := fun h0 => hne (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h0))
      omega
    exact ZMod.val_injective 2 (hv1.trans (ZMod.val_one 2).symm)
  have hf2_x2 : Multiplicative.toAdd (f2 x2) = 0 := by
    have : f2 x2 = 1 := MonoidHom.mem_ker.mp (hf2_ker.symm ▸ hx2_2); rw [this]; rfl
  have hf1_x2 : Multiplicative.toAdd (f1 x2) = 1 := by
    have hne : f1 x2 ≠ 1 := fun h => hx2_1 (hf1_ker ▸ MonoidHom.mem_ker.mpr h)
    have hlt := (Multiplicative.toAdd (f1 x2)).val_lt
    have hv1 : (Multiplicative.toAdd (f1 x2)).val = 1 := by
      have : (Multiplicative.toAdd (f1 x2)).val ≠ 0 := fun h0 => hne (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h0))
      omega
    exact ZMod.val_injective 2 (hv1.trans (ZMod.val_one 2).symm)
  refine ⟨x2 ^ (Multiplicative.toAdd v 0).val * x1 ^ (Multiplicative.toAdd v 1).val, ?_⟩
  apply Multiplicative.toAdd.injective
  simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_pow, toAdd_ofAdd, toAdd_mul, toAdd_pow,
    hf1_x1, hf2_x1, hf1_x2, hf2_x2]
  ext i; fin_cases i <;> simp [nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- Helper: if `P` maps surjectively onto `C_2^3`, then `3 ≤ genRank 2 P`. -/
private lemma three_le_genRank2_of_surj_c2cube {P : Type*} [Group P] [Finite P]
    (ψ : P →* Multiplicative (Fin 3 → ZMod 2)) (hsurj : Function.Surjective ψ) :
    3 ≤ genRank 2 P := by
  have hfrat_le : frattini P ≤ ψ.ker := by
    intro x hx
    change ψ x = 1
    apply Multiplicative.toAdd.injective; rw [toAdd_one]; ext i
    -- The i-th coordinate projection has index-2 (hence maximal!) kernel M_i, so frattini P ≤ M_i!
    let proj : P →* Multiplicative (ZMod 2) :=
      { toFun := fun g => Multiplicative.ofAdd (Multiplicative.toAdd (ψ g) i)
        map_one' := by simp
        map_mul' := fun a b => by simp [map_mul, toAdd_mul, ofAdd_add] }
    have hproj_surj : Function.Surjective proj := fun y => by
      obtain ⟨g, hg⟩ := hsurj (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd y)))
      refine ⟨g, ?_⟩
      change Multiplicative.ofAdd (Multiplicative.toAdd (ψ g) i) = y
      rw [hg]; simp
    have hker_idx2 : proj.ker.index = 2 := by
      change Nat.card (P ⧸ proj.ker) = 2
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj).toEquiv,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hker_coat : IsCoatom proj.ker := by
      refine ⟨fun htop => by rw [htop, Subgroup.index_top] at hker_idx2; omega, fun K hlt => ?_⟩
      have hdvd : K.index ∣ proj.ker.index := Subgroup.index_dvd_of_le hlt.le
      rw [hker_idx2] at hdvd
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
      · exact Subgroup.index_eq_one.mp h1
      · exfalso
        have hcard_eq : Nat.card K = Nat.card proj.ker := by
          have h1 := Subgroup.index_mul_card K; have h2' := Subgroup.index_mul_card proj.ker
          rw [h2] at h1; rw [hker_idx2] at h2'; omega
        exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le hcard_eq.le)
    have hx_ker : x ∈ proj.ker := by
      have hle : frattini P ≤ proj.ker := by unfold frattini; exact iInf₂_le proj.ker hker_coat
      exact hle hx
    change Multiplicative.ofAdd (Multiplicative.toAdd (ψ x) i) = 1 at hx_ker
    exact Multiplicative.ofAdd.injective (hx_ker.trans ofAdd_zero.symm)
  let bar : (P ⧸ frattini P) →* Multiplicative (Fin 3 → ZMod 2) :=
    QuotientGroup.lift (frattini P) ψ hfrat_le
  have hbar_surj : Function.Surjective bar := fun y => by
    obtain ⟨g, hg⟩ := hsurj y; exact ⟨QuotientGroup.mk g, hg⟩
  have hdvd8 : 2 ^ 3 ∣ Nat.card (P ⧸ frattini P) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup bar.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective bar hbar_surj).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h1
    exact ⟨Nat.card bar.ker, h1⟩
  unfold genRank
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mp hdvd8

set_option maxHeartbeats 1200000 in
/-- **Proposition 5.2** (Central Radical Theorem; exact signature of
`Rukolaine.Paper.prop_5_2_central_radical`): if `1 ≠ Sol(G) ≤ Z(G)` in a nonsolvable
group `G`, then `G` has property `(R)` iff `G ≅ SL_2(p)` or `G ≅ 2^- · PGL_2(p)` for a prime
`p ≥ 5`. -/
theorem prop_5_2_central_radical_proved
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem) (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) :
    (HasPropertyR G → solvableRadical G ≠ ⊥ → solvableRadical G ≤ Subgroup.center G →
      ∃ (p : ℕ) (_ : Fact p.Prime), 5 ≤ p ∧
        (Nonempty (G ≃* SL(2, ZMod p)) ∨ Nonempty (G ≃* TwoMinusPGL2 p))) ∧
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      HasPropertyR (SL(2, ZMod p)) ∧ HasPropertyR (TwoMinusPGL2 p)) := by
  refine ⟨?_, fun p _ hp5 => ⟨hasPropertyR_SL2_prime p hp5, hasPropertyR_TwoMinusPGL2_prime p hp5⟩⟩
  intro hR hZ_ne hZ_cent
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set Z := solvableRadical G
  have hF : HasConditionF G := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
    (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hR) q hq hdvd))
  have h51 := lem_5_1_rad_basics_12_proved hFT G hns hR
  -- Step 1: Z is a nontrivial cyclic 2-group, and every odd Sylow subgroup of G is cyclic!
  have hZ_2grp : IsPGroup 2 Z := by
    rw [IsPGroup.iff_card]
    by_contra hnot
    -- Otherwise some odd prime r divides |Z|; since Z is abelian, Z has a normal subgroup of order r, contradicting h51.1!
    have hex_odd : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ Nat.card Z := by
      have hcard_ne : Nat.card Z ≠ 2 ^ (Nat.card Z).factorization 2 := fun h => hnot ⟨_, h⟩
      have hdiv : 2 ^ (Nat.card Z).factorization 2 ∣ Nat.card Z := Nat.ordProj_dvd _ 2
      set m := Nat.card Z / 2 ^ (Nat.card Z).factorization 2
      have hm_ne1 : m ≠ 1 := fun h1 => hcard_ne (by
        have hmul : 2 ^ (Nat.card Z).factorization 2 * m = Nat.card Z := Nat.mul_div_cancel' hdiv
        rw [h1, mul_one] at hmul; exact hmul.symm)
      obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm_ne1
      have hr2 : r ≠ 2 := fun h2 => by
        subst h2
        have h2pow : 2 ^ ((Nat.card Z).factorization 2 + 1) ∣ Nat.card Z := by
          rw [pow_succ]; rcases hrm with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have hmul := Nat.mul_div_cancel' hdiv
          calc Nat.card Z = 2 ^ (Nat.card Z).factorization 2 * m := hmul.symm
            _ = 2 ^ (Nat.card Z).factorization 2 * (2 * t) := by rw [ht]
            _ = _ := by ring
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mp h2pow
        omega
      exact ⟨r, hr, hr2, dvd_trans hrm (Nat.div_dvd_of_dvd hdiv)⟩
    obtain ⟨r, hr, hr2, hr_dvd⟩ := hex_odd
    haveI : Fact r.Prime := ⟨hr⟩
    obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_natCard r hr_dvd
    let N : Subgroup G := Subgroup.zpowers z.1
    have hN_norm : N.Normal := by
      constructor; intro x hx g
      rcases hx with ⟨k, rfl⟩
      have hcomm : g * z.1 = z.1 * g := Subgroup.mem_center_iff.mp (hZ_cent z.2) g
      have hconj : g * z.1 ^ k * g⁻¹ = z.1 ^ k := by
        have hck : g * z.1 ^ k = z.1 ^ k * g := (Commute.zpow_right hcomm k).eq
        rw [hck]; group
      exact ⟨k, hconj.symm⟩
    have hN_card : Nat.card N = r := by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz_ord]
    exact h51.1 N hN_norm r hr hr2 hN_card
  have hZ_cyc : IsCyclic Z := by
    obtain ⟨_, q, x, hq, hq2, hx_ord⟩ := nonsolvable_has_noncyclic_sylow2_and_odd_prime hFT G hns
    have hZ_le_C : Z ≤ Subgroup.centralizer ({x} : Set G) := fun z hz =>
      Subgroup.mem_centralizer_iff.mpr fun _ h => h ▸ Subgroup.mem_center_iff.mp (hZ_cent hz) x
    let ιZC : Z.subgroupOf (Subgroup.centralizer ({x} : Set G)) →* Z :=
      { toFun := fun a => ⟨a.1.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hZ_sub : IsPGroup 2 (Z.subgroupOf (Subgroup.centralizer ({x} : Set G))) :=
      hZ_2grp.of_injective ιZC (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : Z => z.1) h)))
    obtain ⟨P, hP⟩ := hZ_sub.exists_le_sylow
    have h2_dvd_G : 2 ∣ Nat.card G := by
      obtain ⟨k, hk⟩ := hZ_2grp.exists_card_eq
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero] at hk
        exact hZ_ne (Subgroup.card_eq_one.mp hk)
      exact dvd_trans (dvd_pow_self 2 (by omega)) (hk ▸ Subgroup.card_subgroup_dvd_card Z)
    have hx_ne1 : x ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hx_ord; exact hq.ne_one hx_ord.symm
    have hP_cyc : IsCyclic P := (hasConditionF_tfae_proved.1.mp hF) 2 Nat.prime_two h2_dvd_G x hx_ne1
      (by rw [hx_ord]; exact (Nat.coprime_primes hq Nat.prime_two).mpr hq2) P
    let emb : Z →* P :=
      { toFun := fun z => ⟨⟨z.1, hZ_le_C z.2⟩, hP z.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl }
    exact isCyclic_of_injective_hom_c hP_cyc emb fun a b h => Subtype.ext (congr_arg (fun w : P => w.1.1) h)
  -- Pick the unique involution z0 ∈ Z ≤ Z(G)!
  have hz0_ex : ∃ z0 : G, z0 ∈ Z ∧ orderOf z0 = 2 := by
    obtain ⟨k, hk⟩ := hZ_2grp.exists_card_eq
    have hk_pos : 1 ≤ k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk
      exact hZ_ne ((Subgroup.card_eq_one.mp hk))
    have h2_dvd : 2 ∣ Nat.card Z := by rw [hk]; exact dvd_pow_self 2 (by omega)
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_natCard 2 h2_dvd
    exact ⟨z.1, z.2, by rw [Subgroup.orderOf_coe, hz]⟩
  obtain ⟨z0, hz0_Z, hz0_ord⟩ := hz0_ex
  have hOdd_G_cyc : ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ∀ Q : Sylow q G, IsCyclic Q := fun q hqF hq2 Q => by
    by_cases hq_dvd : q ∣ Nat.card G
    · have hQ_le : (Q : Subgroup G) ≤ Subgroup.centralizer ({z0} : Set G) := fun g _ =>
        Subgroup.mem_centralizer_iff.mpr fun _ h => h ▸ (Subgroup.mem_center_iff.mp (hZ_cent hz0_Z) g).symm
      let ιQC : (Q : Subgroup G).subgroupOf (Subgroup.centralizer ({z0} : Set G)) →* Q :=
        { toFun := fun a => ⟨a.1.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
      have hQ_sub : IsPGroup q ((Q : Subgroup G).subgroupOf (Subgroup.centralizer ({z0} : Set G))) :=
        Q.isPGroup'.of_injective ιQC (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : Q => z.1) h)))
      obtain ⟨R, hR_le⟩ := hQ_sub.exists_le_sylow
      have hz0_ne1 : z0 ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hz0_ord; omega
      have hR_cyc : IsCyclic R := (hasConditionF_tfae_proved.1.mp hF) q hqF.out hq_dvd z0 hz0_ne1
        (by rw [hz0_ord]; exact (Nat.coprime_primes Nat.prime_two hqF.out).mpr hq2.symm) R
      let emb : Q →* R :=
        { toFun := fun g => ⟨⟨g.1, hQ_le g.2⟩, hR_le g.2⟩
          map_one' := rfl, map_mul' := fun _ _ => rfl }
      exact isCyclic_of_injective_hom_c hR_cyc emb fun a b h => Subtype.ext (congr_arg (fun w : R => w.1.1) h)
    · have hQ1 : Nat.card Q = 1 := by
        rw [Q.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hq_dvd, pow_zero]
      haveI : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp hQ1).1
      exact isCyclic_of_subsingleton
  -- Step 2: Analyze Q := G ⧸ Z (nonsolvable, radical-free, HasPropertyR Q, ALL odd Sylows cyclic)!
  let Q := G ⧸ Z
  have hQ_R : HasPropertyR Q := lem_2_1_basics_proved.1 Z hR
  have hQ_F : HasConditionF Q := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
    (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hQ_R) q hq hdvd))
  have hQ_rad : solvableRadical Q = ⊥ := solvableRadical_quotient_bot
  have hQ_ns : ¬ Group.IsSolvable Q := fun hQs => hns (by
    have hZ_solv : Group.IsSolvable Z := isSolvable_solvableRadical
    exact Group.isSolvable_of_ker_le_range (f := Z.subtype) (g := QuotientGroup.mk' Z) (by
      rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
  have hQ_nt : Nontrivial Q := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h; exact hQ_ns isSolvable_of_comm
  have hQ_odd_cyc : ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ∀ R : Sylow q Q, IsCyclic R := fun q hqF hq2 R => by
    -- Lift Sylow q of G to Q: since Z is a 2-group, any Sylow q of G maps isomorphically onto a Sylow q of Q!
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow q G))
    have hP_cyc : IsCyclic P := hOdd_G_cyc q hq2 P
    let f : P →* Q := (QuotientGroup.mk' Z).comp (P : Subgroup G).subtype
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_one]; intro x hx
      have hxZ : x.1 ∈ Z := (QuotientGroup.eq_one_iff _).mp hx
      obtain ⟨a, ha⟩ := hZ_2grp.exists_orderOf_eq_pow ⟨x.1, hxZ⟩
      obtain ⟨b, hb⟩ := P.isPGroup'.exists_orderOf_eq_pow x
      rw [show orderOf (⟨x.1, hxZ⟩ : Z) = orderOf x.1 from (Subgroup.orderOf_coe (⟨x.1, hxZ⟩ : Z)).symm] at ha
      rw [← Subgroup.orderOf_coe] at hb
      have hcop : Nat.Coprime (2 ^ a) (q ^ b) := ((Nat.coprime_primes Nat.prime_two hqF.out).mpr hq2.symm).pow a b
      have h1 : orderOf x.1 = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (ha ▸ dvd_rfl) (hb ▸ dvd_rfl))
      exact Subtype.ext (orderOf_eq_one_iff.mp h1)
    have hf_card : Nat.card f.range = pPart q (Nat.card Q) := by
      have h1 : Nat.card f.range = Nat.card P :=
        (Nat.card_congr (MulEquiv.ofBijective f.rangeRestrict
          ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩).toEquiv).symm
      rw [h1, P.card_eq_multiplicity]
      have hG_card : Nat.card G = Nat.card Q * Nat.card Z := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      obtain ⟨k, hk⟩ := hZ_2grp.exists_card_eq
      unfold pPart; rw [hG_card, hk, Nat.factorization_mul Nat.card_pos.ne' (by positivity),
        Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_apply, if_neg hq2.symm, add_zero]
    have hf_p : IsPGroup q f.range := P.isPGroup'.of_surjective f.rangeRestrict f.rangeRestrict_surjective
    obtain ⟨R0, hR0_le⟩ := hf_p.exists_le_sylow
    have hR0_eq : (R0 : Subgroup Q) = f.range :=
      (Subgroup.eq_of_le_of_card_ge hR0_le (by rw [R0.card_eq_multiplicity, hf_card]; rfl)).symm
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Q R0 R
    have hR0_cyc : IsCyclic R0 := by
      let e : P ≃* R0 := (MulEquiv.ofBijective f.rangeRestrict
        ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩).trans (MulEquiv.subgroupCongr hR0_eq.symm)
      exact isCyclic_of_surjective e.toMonoidHom e.surjective
    let eConj : R0 ≃* (g • R0 : Sylow q Q) :=
      { toFun := fun x => ⟨g * x.1 * g⁻¹, by rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨x.1, x.2, rfl⟩⟩
        invFun := fun x => ⟨g⁻¹ * x.1 * g, by
          have hmem : ∀ y : Q, y ∈ ((g • R0 : Sylow q Q) : Subgroup Q) → g⁻¹ * y * g ∈ (R0 : Subgroup Q) := fun y hy => by
            rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hy
            rcases hy with ⟨a, ha, hya⟩
            have heq : g⁻¹ * y * g = a := by rw [← hya]; simp [MulAut.conj_apply, mul_assoc]
            rw [heq]; exact ha
          exact hmem x.1 x.2⟩
        left_inv := fun _ => Subtype.ext (by group)
        right_inv := fun _ => Subtype.ext (by group)
        map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
    exact isCyclic_of_surjective eConj.toMonoidHom eConj.surjective
  -- Step 3: Q is almost simple with socle S ∈ InSimpleConditionFList S!
  obtain ⟨S, hAS⟩ := lem_4_1_thin_part1_proved hFT Q hQ_F hQ_rad
  have hS_F : HasConditionF S := hasConditionF_of_subgroup hQ_F S
  have hS_list : InSimpleConditionFList S :=
    (prop_4_2_thin_F_forward hAsch hATLAS S hAS.2.1 hAS.2.2.1).2
      ((prop_4_2_thin_F_forward hAsch hATLAS S hAS.2.1 hAS.2.2.1).1 hS_F) hS_F
  -- Step 4: Inspect Q via prop_4_3_non_psl2_proved and almostSimple_psl2_classification!
  -- First rule out every candidate that has a NONCYCLIC odd Sylow subgroup!
  have hQ_not_noncyc_odd : ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ¬ ∃ R : Subgroup Q, IsPGroup q R ∧ ¬ IsCyclic R := by
    rintro q hqF hq2 ⟨R, hRp, hRnc⟩
    obtain ⟨Sy, hSy⟩ := hRp.exists_le_sylow
    let ιRS : R →* Sy := { toFun := fun x => ⟨x.1, hSy x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
    exact hRnc (isCyclic_of_injective_hom_c (hQ_odd_cyc q hq2 Sy) ιRS (fun a b h => Subtype.ext (congr_arg (fun z : Sy => z.1) h)))
  have hQ_not_PSL3_3 : ¬ Nonempty (Q ≃* PSL(3, ZMod 3)) := by
    rintro ⟨e⟩
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    -- SL(3, ZMod 3) has UT3 of order 27 (noncyclic: exponent 3, order 27 > 3)!
    have hZ3_bot : Subgroup.center (SL(3, ZMod 3)) = ⊥ := by
      rw [eq_bot_iff]; intro A hA
      have hc := Subgroup.mem_center_iff.mp hA
      let E01 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
      let E12 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
      let E10 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
      let E21 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]], by rw [Matrix.det_fin_three]; simp⟩
      have hE01 : E01.1 * A.1 = A.1 * E01.1 := congr_arg Subtype.val (hc E01)
      have hE12 : E12.1 * A.1 = A.1 * E12.1 := congr_arg Subtype.val (hc E12)
      have hE10 : E10.1 * A.1 = A.1 * E10.1 := congr_arg Subtype.val (hc E10)
      have hE21 : E21.1 * A.1 = A.1 * E21.1 := congr_arg Subtype.val (hc E21)
      have h10 : A.1 1 0 = 0 := by have := congr_fun (congr_fun hE01 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
      have h20 : A.1 2 0 = 0 := by have := congr_fun (congr_fun hE01 2) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
      have h21 : A.1 2 1 = 0 := by have := congr_fun (congr_fun hE12 2) 2; simp [E12, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
      have h01 : A.1 0 1 = 0 := by have := congr_fun (congr_fun hE10 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
      have h02 : A.1 0 2 = 0 := by have := congr_fun (congr_fun hE10 1) 2; simp [E10, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
      have h12 : A.1 1 2 = 0 := by have := congr_fun (congr_fun hE21 1) 1; simp [E21, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
      have hd01 : A.1 0 0 = A.1 1 1 := by have := congr_fun (congr_fun hE01 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_three, h01] at this; exact this.symm
      have hd12 : A.1 1 1 = A.1 2 2 := by have := congr_fun (congr_fun hE12 1) 2; simp [E12, Matrix.mul_apply, Fin.sum_univ_three, h12] at this; exact this.symm
      have hdet := A.2; rw [Matrix.det_fin_three, h01, h02, h10, h12, h20, h21, ← hd01, ← hd12, ← hd01] at hdet
      have h00 : A.1 0 0 = 1 := by
        have hlt := ZMod.val_lt (A.1 0 0)
        rcases (show (A.1 0 0).val = 0 ∨ (A.1 0 0).val = 1 ∨ (A.1 0 0).val = 2 by omega) with h0 | h1 | h2
        · exfalso; have hc0 : A.1 0 0 = 0 := (ZMod.val_eq_zero _).mp h0; rw [hc0] at hdet; simp at hdet
        · apply ZMod.val_injective; rw [h1, ZMod.val_one]
        · exfalso
          have hc2 : A.1 0 0 = 2 := by apply ZMod.val_injective; rw [h2]; rfl
          rw [hc2] at hdet; simp at hdet
          have hv := congr_arg ZMod.val hdet; change 2 = 1 at hv; omega
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h10, h12, h20, h21, ← hd01, ← hd12, h00]
    let eSL : SL(3, ZMod 3) ≃* Q :=
      ((QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hZ3_bot).symm).trans e.symm)
    let emb : Multiplicative (ZMod 3 × ZMod 3) →* SL(3, ZMod 3) :=
      { toFun := fun v => ⟨Matrix.of ![![1, (Multiplicative.toAdd v).1, (Multiplicative.toAdd v).2], ![0, 1, 0], ![0, 0, 1]],
          by rw [Matrix.det_fin_three]; simp⟩
        map_one' := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
        map_mul' := fun a b => Subtype.ext (by
          change Matrix.of ![![1, (Multiplicative.toAdd (a * b)).1, (Multiplicative.toAdd (a * b)).2], ![0, 1, 0], ![0, 0, 1]] =
            Matrix.of ![![1, (Multiplicative.toAdd a).1, (Multiplicative.toAdd a).2], ![0, 1, 0], ![0, 0, 1]] *
            Matrix.of ![![1, (Multiplicative.toAdd b).1, (Multiplicative.toAdd b).2], ![0, 1, 0], ![0, 0, 1]]
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, toAdd_mul, add_comm]) }
    have hemb_inj : Function.Injective emb := fun a b h => by
      have hm := congr_arg Subtype.val h
      apply Multiplicative.toAdd.injective; ext
      · exact congr_fun (congr_fun hm 0) 1
      · exact congr_fun (congr_fun hm 0) 2
    let R := (eSL.toMonoidHom.comp emb).range
    have hR_p : IsPGroup 3 R := (IsPGroup.of_card (n := 2) (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]; decide)).of_surjective _ (MonoidHom.rangeRestrict_surjective _)
    have hR_nc : ¬ IsCyclic R := fun hcyc => by
      let eR : Multiplicative (ZMod 3 × ZMod 3) ≃* R := MulEquiv.ofBijective (eSL.toMonoidHom.comp emb).rangeRestrict
        ⟨fun a b h => hemb_inj (eSL.injective (congr_arg Subtype.val h)), MonoidHom.rangeRestrict_surjective _⟩
      have hc : IsCyclic (Multiplicative (ZMod 3 × ZMod 3)) := isCyclic_of_surjective eR.symm.toMonoidHom eR.symm.surjective
      obtain ⟨g, hg⟩ := hc.exists_generator
      have h3 : g ^ 3 = 1 := Multiplicative.toAdd.injective (by
        rw [toAdd_pow, toAdd_one]
        apply Prod.ext <;>
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero] <;>
          rw [nsmul_eq_mul, show ((3 : ℕ) : ZMod 3) = 0 from rfl, zero_mul])
      have hd := orderOf_dvd_of_pow_eq_one h3
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod] at hd
      have := Nat.le_of_dvd (by decide) hd; omega
    exact hQ_not_noncyc_odd 3 (by decide) ⟨R, hR_p, hR_nc⟩
  have hQ_not_M11 : ¬ Nonempty (Q ≃* M11Group) := by
    rintro ⟨e⟩
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 M11Group))
    obtain ⟨⟨eP3⟩, _⟩ := hATLAS.2.2.1.2.2.2.2.2.2.1 P3
    have hP3_nc : ¬ IsCyclic P3 := fun hcyc => by
      have hc : IsCyclic (Multiplicative (Fin 2 → ZMod 3)) := isCyclic_of_surjective eP3.toMonoidHom eP3.surjective
      obtain ⟨g, hg⟩ := hc.exists_generator
      have h3 : g ^ 3 = 1 := Multiplicative.toAdd.injective (by
        rw [toAdd_pow, toAdd_one]; ext i
        simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, show ((3 : ℕ) : ZMod 3) = 0 from rfl, zero_mul])
      have hd := orderOf_dvd_of_pow_eq_one h3
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at hd
      have := Nat.le_of_dvd (by decide) hd; omega
    let R := (P3 : Subgroup M11Group).map e.symm.toMonoidHom
    have hR_p : IsPGroup 3 R := P3.isPGroup'.map e.symm.toMonoidHom
    have hR_nc : ¬ IsCyclic R := fun hc => hP3_nc (isCyclic_of_injective_hom_c hc
      ((P3 : Subgroup M11Group).equivMapOfInjective e.symm.toMonoidHom e.symm.injective).toMonoidHom
      ((P3 : Subgroup M11Group).equivMapOfInjective e.symm.toMonoidHom e.symm.injective).injective)
    exact hQ_not_noncyc_odd 3 (by decide) ⟨R, hR_p, hR_nc⟩
  have hQ_not_odd_psl2_ge2 : ∀ (p f : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ f →
      ¬ Nonempty (PSL(2, GaloisField p f) ≃* S) := by
    rintro p f hpF hp2 hf2 ⟨ePS⟩
    let K := GaloisField p f
    let uMat (t : K) : SL(2, K) := ⟨Matrix.of ![![1, t], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
    let uPSL : Multiplicative K →* PSL(2, K) :=
      { toFun := fun t => QuotientGroup.mk (uMat (Multiplicative.toAdd t))
        map_one' := by
          have : uMat 0 = 1 := Subtype.ext (by ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [uMat])
          rw [toAdd_one, this, QuotientGroup.mk_one]
        map_mul' := fun a b => by
          rw [← QuotientGroup.mk_mul]; congr 1; apply Subtype.ext; simp only [sl2_val_mul_c]; ext i j
          rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
            simp [uMat, Matrix.mul_apply, Fin.sum_univ_two, toAdd_mul, add_comm] }
    have hu_inj : Function.Injective uPSL := by
      rw [injective_iff_map_eq_one]; intro t ht
      have hcent := Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff _).mp ht)
      let E10 : SL(2, K) := ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; simp⟩
      have hcomm : E10.1 * (uMat (Multiplicative.toAdd t)).1 = (uMat (Multiplicative.toAdd t)).1 * E10.1 :=
        congr_arg Subtype.val (hcent E10)
      have hc := congr_fun (congr_fun hcomm 0) 0
      simp only [uMat, E10, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at hc
      have ht0 : Multiplicative.toAdd t = 0 := by linear_combination -hc
      exact Multiplicative.toAdd.injective (ht0.trans toAdd_one.symm)
    let emb : Multiplicative K →* Q := S.subtype.comp (ePS.toMonoidHom.comp uPSL)
    have hemb_inj : Function.Injective emb := Subtype.val_injective.comp (ePS.injective.comp hu_inj)
    have hK_card : Nat.card (Multiplicative K) = p ^ f := by
      rw [Nat.card_congr Multiplicative.toAdd]; exact GaloisField.card p f (by omega)
    have hR_p : IsPGroup p emb.range := (IsPGroup.of_card hK_card).of_surjective _ emb.rangeRestrict_surjective
    have hR_nc : ¬ IsCyclic emb.range := fun hcyc => by
      let eR : Multiplicative K ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict
        ⟨fun a b h => hemb_inj (congr_arg (fun z : emb.range => z.1) h), emb.rangeRestrict_surjective⟩
      have hc : IsCyclic (Multiplicative K) := isCyclic_of_surjective eR.symm.toMonoidHom eR.symm.surjective
      obtain ⟨g, hg⟩ := hc.exists_generator
      have hp_pow : g ^ p = 1 := Multiplicative.toAdd.injective (by
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul])
      have hd := orderOf_dvd_of_pow_eq_one hp_pow
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, hK_card] at hd
      have hle := Nat.le_of_dvd hpF.out.pos hd
      have hlt : p < p ^ f := by calc p = p ^ 1 := (pow_one p).symm
        _ < p ^ f := Nat.pow_lt_pow_right hpF.out.one_lt hf2
      omega
    exact hQ_not_noncyc_odd p hp2 ⟨emb.range, hR_p, hR_nc⟩
  -- Helper: show Z ≤ D := ⁅L, L⁆ whenever Q / S is cyclic (using lem_2_5_small_support_proved)!
  haveI : S.Normal := hAS.1
  have hZ_le_commL : IsCyclic (Q ⧸ S) →
      let L : Subgroup G := S.comap (QuotientGroup.mk' Z)
      let D : Subgroup G := ⁅L, L⁆
      D.Normal ∧ Z ≤ D ∧ commutator D = ⊤ ∧ D ≤ L ∧ (∀ x ∈ L, ∃ d ∈ D, ∃ z ∈ Z, x = d * z) := by
    intro hQS_cyc
    let L : Subgroup G := S.comap (QuotientGroup.mk' Z)
    have hL_norm : L.Normal := Subgroup.Normal.comap hAS.1 (QuotientGroup.mk' Z)
    haveI : L.Normal := hL_norm
    let D : Subgroup G := ⁅L, L⁆
    have hD_norm : D.Normal := inferInstance
    haveI : D.Normal := hD_norm
    have hD_le_L : D ≤ L := Subgroup.commutator_le.mpr (fun a ha b hb =>
      L.mul_mem (L.mul_mem (L.mul_mem ha hb) (L.inv_mem ha)) (L.inv_mem hb))
    have hZ_le_L : Z ≤ L := fun z hz => by
      change QuotientGroup.mk z ∈ S
      rw [(QuotientGroup.eq_one_iff z).mpr hz]; exact S.one_mem
    -- Since S is nonabelian simple, ⁅S, S⁆ = S, so D maps onto S under mk' Z, hence L = D * Z!
    have hD_map_S : D.map (QuotientGroup.mk' Z) = S := by
      have hle : D.map (QuotientGroup.mk' Z) ≤ S := by
        rintro _ ⟨d, hd, rfl⟩; exact hD_le_L hd
      have hnorm : (D.map (QuotientGroup.mk' Z)).subgroupOf S |>.Normal := by
        constructor; rintro ⟨x, hx⟩ hxD ⟨y, hy⟩
        rcases hxD with ⟨d, hd, hdx⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
        exact ⟨g * d * g⁻¹, hD_norm.conj_mem d hd g, by simp [map_mul, map_inv, hdx]⟩
      rcases (by haveI := hnorm; exact hAS.2.1.eq_bot_or_eq_top_of_normal ((D.map (QuotientGroup.mk' Z)).subgroupOf S)) with hb | ht
      · exfalso; apply hAS.2.2.1
        haveI hS_ab : IsMulCommutative S := ⟨⟨fun a b => Subtype.ext (by
          obtain ⟨ga, hga⟩ := QuotientGroup.mk_surjective a.1
          obtain ⟨gb, hgb⟩ := QuotientGroup.mk_surjective b.1
          have haL : ga ∈ L := by change QuotientGroup.mk ga ∈ S; rw [hga]; exact a.2
          have hbL : gb ∈ L := by change QuotientGroup.mk gb ∈ S; rw [hgb]; exact b.2
          have hcD : ga * gb * ga⁻¹ * gb⁻¹ ∈ D := Subgroup.commutator_mem_commutator haL hbL
          have hmem : (⟨QuotientGroup.mk (ga * gb * ga⁻¹ * gb⁻¹), hle ⟨_, hcD, rfl⟩⟩ : S) ∈
              (D.map (QuotientGroup.mk' Z)).subgroupOf S := ⟨_, hcD, rfl⟩
          rw [hb, Subgroup.mem_bot] at hmem
          have h1 : a.1 * b.1 * a.1⁻¹ * b.1⁻¹ = 1 := by
            have := congr_arg Subtype.val hmem
            simpa [map_mul, map_inv, hga, hgb] using this
          calc a.1 * b.1 = (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) * (b.1 * a.1) := by group
            _ = b.1 * a.1 := by rw [h1, one_mul])⟩⟩
        exact isSolvable_of_comm
      · exact le_antisymm hle fun s hs => by
          have : (⟨s, hs⟩ : S) ∈ (D.map (QuotientGroup.mk' Z)).subgroupOf S := ht.symm ▸ Subgroup.mem_top _
          exact this
    have hL_decomp : ∀ x ∈ L, ∃ d ∈ D, ∃ z ∈ Z, x = d * z := fun x hx => by
      have hxs : QuotientGroup.mk x ∈ D.map (QuotientGroup.mk' Z) := hD_map_S.symm ▸ hx
      rcases hxs with ⟨d, hd, hdx⟩
      have hdiff : d⁻¹ * x ∈ Z := (QuotientGroup.eq_one_iff _).mp (by
        change (QuotientGroup.mk' Z) (d⁻¹ * x) = 1
        rw [map_mul, map_inv, hdx]; change (QuotientGroup.mk x : Q)⁻¹ * QuotientGroup.mk x = 1; exact inv_mul_cancel _)
      exact ⟨d, hd, d⁻¹ * x, hdiff, by group⟩
    have hD_perf : commutator D = ⊤ := by
      have hle_DD : D ≤ ⁅D, D⁆ := by
        rw [Subgroup.commutator_le]; intro a ha b hb
        obtain ⟨da, hda, za, hza, rfl⟩ := hL_decomp a ha
        obtain ⟨db, hdb, zb, hzb, rfl⟩ := hL_decomp b hb
        have hcomm_eq : ⁅da * za, db * zb⁆ = ⁅da, db⁆ := by
          have cza := Subgroup.mem_center_iff.mp (hZ_cent hza)
          have czb := Subgroup.mem_center_iff.mp (hZ_cent hzb)
          simp only [commutatorElement_def, mul_inv_rev]
          calc da * za * (db * zb) * (za⁻¹ * da⁻¹) * (zb⁻¹ * db⁻¹)
              = da * (za * db) * zb * (za⁻¹ * da⁻¹) * (zb⁻¹ * db⁻¹) := by group
            _ = da * (db * za) * zb * (za⁻¹ * da⁻¹) * (zb⁻¹ * db⁻¹) := by rw [← cza db]
            _ = da * db * (za * zb) * za⁻¹ * da⁻¹ * (zb⁻¹ * db⁻¹) := by group
            _ = da * db * (zb * za) * za⁻¹ * da⁻¹ * (zb⁻¹ * db⁻¹) := by rw [← cza zb]
            _ = da * db * (zb * da⁻¹) * zb⁻¹ * db⁻¹ := by group
            _ = da * db * (da⁻¹ * zb) * zb⁻¹ * db⁻¹ := by rw [← czb da⁻¹]
            _ = da * db * da⁻¹ * db⁻¹ := by group
        rw [hcomm_eq]
        exact Subgroup.commutator_mem_commutator hda hdb
      rw [eq_top_iff]; rintro ⟨d, hd⟩ _
      have hd' : d ∈ ⁅D, D⁆ := hle_DD hd
      -- Map ⁅D, D⁆ back into commutator D!
      have hmap : ⁅D, D⁆ ≤ (commutator D).map D.subtype := by
        rw [Subgroup.commutator_le]; intro a ha b hb
        exact ⟨⁅⟨a, ha⟩, ⟨b, hb⟩⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
      rcases hmap hd' with ⟨x, hx, hxd⟩
      have : (⟨d, hd⟩ : D) = x := Subtype.ext hxd.symm
      rwa [this]
    -- Show G ⧸ D is ABELIAN (central-by-cyclic)!
    have hGD_ab : IsMulCommutative (G ⧸ D) := by
      obtain ⟨q_gen, hq_gen⟩ := hQS_cyc.exists_generator
      obtain ⟨q0, hq0⟩ := QuotientGroup.mk_surjective q_gen
      obtain ⟨g0, hg0⟩ := QuotientGroup.mk_surjective q0
      have hG_rep : ∀ g : G, ∃ (k : ℤ) (d : G) (_ : d ∈ D) (z : G) (_ : z ∈ Z), g = g0 ^ k * (d * z) := fun g => by
        rcases hq_gen (QuotientGroup.mk (QuotientGroup.mk g : Q)) with ⟨k, hk⟩
        dsimp only at hk
        have hdiff : g0 ^ (-k) * g ∈ L := by
          change QuotientGroup.mk (g0 ^ (-k) * g) ∈ S
          apply (QuotientGroup.eq_one_iff _).mp
          have h1 : (QuotientGroup.mk (QuotientGroup.mk (g0 ^ (-k) * g) : Q) : Q ⧸ S) =
              q_gen ^ (-k) * q_gen ^ k := by
            rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, QuotientGroup.mk_mul, QuotientGroup.mk_zpow,
              hg0, hq0, hk]
          rw [h1, zpow_neg, inv_mul_cancel]
        obtain ⟨d, hd, z, hz, hdz⟩ := hL_decomp _ hdiff
        exact ⟨k, d, hd, z, hz, by calc g = g0 ^ k * (g0 ^ (-k) * g) := by group
          _ = g0 ^ k * (d * z) := by rw [hdz]⟩
      refine ⟨⟨fun a b => ?_⟩⟩
      obtain ⟨ga, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨gb, rfl⟩ := QuotientGroup.mk_surjective b
      obtain ⟨k1, d1, hd1, z1, hz1, rfl⟩ := hG_rep ga
      obtain ⟨k2, d2, hd2, z2, hz2, rfl⟩ := hG_rep gb
      have hd1' : (QuotientGroup.mk d1 : G ⧸ D) = 1 := (QuotientGroup.eq_one_iff _).mpr hd1
      have hd2' : (QuotientGroup.mk d2 : G ⧸ D) = 1 := (QuotientGroup.eq_one_iff _).mpr hd2
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, hd1', hd2', one_mul]
      have hz1c : ∀ w : G ⧸ D, QuotientGroup.mk z1 * w = w * QuotientGroup.mk z1 := fun w => by
        obtain ⟨gw, rfl⟩ := QuotientGroup.mk_surjective w
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Subgroup.mem_center_iff.mp (hZ_cent hz1) gw]
      have hz2c : ∀ w : G ⧸ D, QuotientGroup.mk z2 * w = w * QuotientGroup.mk z2 := fun w => by
        obtain ⟨gw, rfl⟩ := QuotientGroup.mk_surjective w
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Subgroup.mem_center_iff.mp (hZ_cent hz2) gw]
      calc (QuotientGroup.mk g0 : G ⧸ D) ^ k1 * QuotientGroup.mk z1 * ((QuotientGroup.mk g0) ^ k2 * QuotientGroup.mk z2)
          = (QuotientGroup.mk g0) ^ k1 * (QuotientGroup.mk z1 * (QuotientGroup.mk g0) ^ k2) * QuotientGroup.mk z2 := by group
        _ = ((QuotientGroup.mk g0) ^ k1 * (QuotientGroup.mk g0) ^ k2) * (QuotientGroup.mk z1 * QuotientGroup.mk z2) := by
            rw [hz1c]; group
        _ = ((QuotientGroup.mk g0) ^ k2 * (QuotientGroup.mk g0) ^ k1) * (QuotientGroup.mk z2 * QuotientGroup.mk z1) := by
            rw [← zpow_add, add_comm k1 k2, zpow_add, hz1c]
        _ = (QuotientGroup.mk g0) ^ k2 * ((QuotientGroup.mk g0) ^ k1 * QuotientGroup.mk z2) * QuotientGroup.mk z1 := by group
        _ = (QuotientGroup.mk g0) ^ k2 * QuotientGroup.mk z2 * ((QuotientGroup.mk g0) ^ k1 * QuotientGroup.mk z1) := by
            rw [← hz2c]; group
    -- Show Z ≤ D via the maximal-subgroup-avoiding-x trick + lem_2_5_small_support_proved!
    have hZ_le_D : Z ≤ D := by
      by_contra hnot
      let A := G ⧸ D
      letI : CommGroup A := { (inferInstance : Group A) with mul_comm := hGD_ab.is_comm.comm }
      let Zbar : Subgroup A := Z.map (QuotientGroup.mk' D)
      have hZbar_ne : Zbar ≠ ⊥ := by
        intro hb; apply hnot; intro z hz
        have : (QuotientGroup.mk z : A) ∈ Zbar := ⟨z, hz, rfl⟩
        rw [hb, Subgroup.mem_bot] at this
        exact (QuotientGroup.eq_one_iff z).mp this
      have hZbar_2 : IsPGroup 2 Zbar := hZ_2grp.map (QuotientGroup.mk' D)
      -- Pick an element x ∈ Zbar of order 2!
      obtain ⟨k_z, hk_z⟩ := hZbar_2.exists_card_eq
      have hkz_pos : 1 ≤ k_z := by
        by_contra h0; push Not at h0
        have : k_z = 0 := by omega
        rw [this, pow_zero] at hk_z; exact hZbar_ne (Subgroup.card_eq_one.mp hk_z)
      obtain ⟨x_sub, hx_ord⟩ := exists_prime_orderOf_dvd_natCard 2 (by rw [hk_z]; exact dvd_pow_self 2 (by omega))
      set x : A := x_sub.1
      have hx_inZbar : x ∈ Zbar := x_sub.2
      have hx_ord2 : orderOf x = 2 := by rw [show x = x_sub.1 from rfl, Subgroup.orderOf_coe, hx_ord]
      have hx_ne1 : x ≠ 1 := fun h => by rw [h, orderOf_one] at hx_ord2; omega
      -- Choose H ≤ A maximal among subgroups not containing x!
      let _ : Fintype (Subgroup A) := Fintype.ofFinite _
      let Avoid : Finset (Subgroup A) := Finset.univ.filter (fun H : Subgroup A => x ∉ H)
      have hAvoid_ne : Avoid.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hx_ne1 (Subgroup.mem_bot.mp h)⟩⟩
      obtain ⟨H, hH_in, hH_max⟩ := Avoid.exists_maximal hAvoid_ne
      have hx_notH : x ∉ H := (Finset.mem_filter.mp hH_in).2
      have hH_above : ∀ K : Subgroup A, H < K → x ∈ K := fun K hlt => by
        by_contra hnotK; exact hlt.not_ge (hH_max (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotK⟩) hlt.le)
      -- Every nontrivial subgroup of A ⧸ H contains mk x, so A ⧸ H is a cyclic 2-group of order 2^t (t ≥ 1)!
      let B := A ⧸ H
      haveI : H.Normal := Subgroup.normal_of_comm H
      have hB_ab : IsMulCommutative B := inferInstance
      have hxB_ne1 : (QuotientGroup.mk x : B) ≠ 1 := fun h => hx_notH ((QuotientGroup.eq_one_iff x).mp h)
      have hxB_sq : (QuotientGroup.mk x : B) ^ 2 = 1 := by
        rw [← QuotientGroup.mk_pow, ← hx_ord2, pow_orderOf_eq_one, QuotientGroup.mk_one]
      have hB_contains_x : ∀ K : Subgroup B, K ≠ ⊥ → (QuotientGroup.mk x : B) ∈ K := fun K hKne => by
        let K' := K.comap (QuotientGroup.mk' H)
        have hH_lt : H < K' := lt_of_le_of_ne (fun a ha => by
            change QuotientGroup.mk a ∈ K; rw [(QuotientGroup.eq_one_iff a).mpr ha]; exact K.one_mem)
          (fun heq => hKne (eq_bot_iff.mpr fun b hb => by
            obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective b
            have ha : a ∈ H := heq.symm ▸ hb
            exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff a).mpr ha)))
        exact hH_above K' hH_lt
      have hB_2grp : IsPGroup 2 B := by
        rw [IsPGroup.iff_card]; by_contra hnot2
        have hdiv := Nat.ordProj_dvd (Nat.card B) 2
        set m := Nat.card B / 2 ^ (Nat.card B).factorization 2
        have hm_ne1 : m ≠ 1 := fun h1 => hnot2 ⟨_, by
          have hm_mul := Nat.mul_div_cancel' hdiv
          change 2 ^ (Nat.card B).factorization 2 * m = Nat.card B at hm_mul
          rw [h1, mul_one] at hm_mul; exact hm_mul.symm⟩
        obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm_ne1
        have hr2 : r ≠ 2 := fun h2 => by
          subst h2; have hmul := Nat.mul_div_cancel' hdiv
          have h2p : 2 ^ ((Nat.card B).factorization 2 + 1) ∣ Nat.card B := by
            rw [pow_succ]; rcases hrm with ⟨t, ht⟩
            exact ⟨t, by
              have hm_mul : 2 ^ (Nat.card B).factorization 2 * m = Nat.card B := hmul
              conv_lhs => rw [← hm_mul]
              rw [ht]; ring⟩
          have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mp h2p; omega
        haveI : Fact r.Prime := ⟨hr⟩
        obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_natCard r (dvd_trans hrm (Nat.div_dvd_of_dvd hdiv))
        have hx_in_y : (QuotientGroup.mk x : B) ∈ Subgroup.zpowers y :=
          hB_contains_x (Subgroup.zpowers y) (fun hb => by
            have : y = 1 := Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_zpowers y)
            rw [this, orderOf_one] at hy; exact hr.ne_one hy.symm)
        have hdvd := orderOf_dvd_of_pow_eq_one (show (QuotientGroup.mk x : B) ^ r = 1 by
          rcases hx_in_y with ⟨k, hk⟩; dsimp only at hk; rw [← hk]
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hy, pow_orderOf_eq_one, one_zpow])
        have hxB_ord : orderOf (QuotientGroup.mk x : B) = 2 := orderOf_eq_prime hxB_sq hxB_ne1
        rw [hxB_ord] at hdvd
        exact hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hdvd).symm
      have hB_cyc : IsCyclic B := by
        by_contra hnc
        rcases noncyclic_pgroup_contains_elem_sq_or_quaternion Nat.prime_two hB_2grp hnc with ⟨E, ⟨eE⟩⟩ | ⟨_, m, _, ⟨eQ⟩⟩
        · let y1 : B := (eE.symm (Multiplicative.ofAdd ![1, 0])).1
          let y2 : B := (eE.symm (Multiplicative.ofAdd ![0, 1])).1
          have hy1_sq : y1 ^ 2 = 1 := by
            have h1 : (eE.symm (Multiplicative.ofAdd ![1, 0])) ^ 2 = 1 := eE.injective (by
              rw [map_pow, map_one, eE.apply_symm_apply]; apply Multiplicative.toAdd.injective
              rw [toAdd_pow, toAdd_ofAdd, toAdd_one]; ext i; fin_cases i <;>
                simp [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, show (2 : ZMod 2) = 0 from rfl])
            exact congr_arg Subtype.val h1
          have hy2_sq : y2 ^ 2 = 1 := by
            have h1 : (eE.symm (Multiplicative.ofAdd ![0, 1])) ^ 2 = 1 := eE.injective (by
              rw [map_pow, map_one, eE.apply_symm_apply]; apply Multiplicative.toAdd.injective
              rw [toAdd_pow, toAdd_ofAdd, toAdd_one]; ext i; fin_cases i <;>
                simp [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, show (2 : ZMod 2) = 0 from rfl])
            exact congr_arg Subtype.val h1
          have hy1_ne1 : y1 ≠ 1 := fun h => by
            have := eE.symm.injective (Subtype.ext h |>.trans (map_one eE.symm).symm)
            have := congr_fun (Multiplicative.ofAdd.injective this) 0; simp at this
          have hy2_ne1 : y2 ≠ 1 := fun h => by
            have := eE.symm.injective (Subtype.ext h |>.trans (map_one eE.symm).symm)
            have := congr_fun (Multiplicative.ofAdd.injective this) 1; simp at this
          have hx1 : (QuotientGroup.mk x : B) ∈ Subgroup.zpowers y1 :=
            hB_contains_x _ (fun hb => hy1_ne1 (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_zpowers y1)))
          have hx2 : (QuotientGroup.mk x : B) ∈ Subgroup.zpowers y2 :=
            hB_contains_x _ (fun hb => hy2_ne1 (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_zpowers y2)))
          have hy1_eq : y1 = QuotientGroup.mk x := by
            rcases hx1 with ⟨k, hk⟩; dsimp only at hk
            have hmod : y1 ^ k = y1 ^ (k % 2).toNat := by
              have h1 : y1 ^ ((k % 2).toNat : ℤ) = y1 ^ k := by
                rw [Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]
                have hdiv := Int.emod_add_mul_ediv k 2
                have hy1z : y1 ^ (2 : ℤ) = 1 := by exact_mod_cast hy1_sq
                conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hy1z, one_zpow, mul_one]
              rw [zpow_natCast] at h1; exact h1.symm
            rw [hmod] at hk
            have hcas : (k % 2).toNat = 0 ∨ (k % 2).toNat = 1 := by omega
            rcases hcas with h0 | h1
            · rw [h0, pow_zero] at hk; exact absurd hk.symm hxB_ne1
            · rw [h1, pow_one] at hk; exact hk
          have hy2_eq : y2 = QuotientGroup.mk x := by
            rcases hx2 with ⟨k, hk⟩; dsimp only at hk
            have hmod : y2 ^ k = y2 ^ (k % 2).toNat := by
              have h1 : y2 ^ ((k % 2).toNat : ℤ) = y2 ^ k := by
                rw [Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]
                have hdiv := Int.emod_add_mul_ediv k 2
                have hy2z : y2 ^ (2 : ℤ) = 1 := by exact_mod_cast hy2_sq
                conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hy2z, one_zpow, mul_one]
              rw [zpow_natCast] at h1; exact h1.symm
            rw [hmod] at hk
            have hcas : (k % 2).toNat = 0 ∨ (k % 2).toNat = 1 := by omega
            rcases hcas with h0 | h1
            · rw [h0, pow_zero] at hk; exact absurd hk.symm hxB_ne1
            · rw [h1, pow_one] at hk; exact hk
          have := eE.symm.injective (Subtype.ext (hy1_eq.trans hy2_eq.symm))
          have := congr_fun (Multiplicative.ofAdd.injective this) 0; simp at this
        · exfalso
          have hcomm : QuaternionGroup.a (1 : ZMod (2 * 2 ^ (m - 1))) * QuaternionGroup.xa 0 =
              QuaternionGroup.xa 0 * QuaternionGroup.a 1 :=
            eQ.symm.injective (by
              rw [map_mul, map_mul]
              exact hB_ab.is_comm.comm _ _)
          change QuaternionGroup.xa (0 - (1 : ZMod (2 * 2 ^ (m - 1)))) = QuaternionGroup.xa (0 + 1) at hcomm
          have h2 : (2 : ZMod (2 * 2 ^ (m - 1))) = 0 := by have := QuaternionGroup.xa.inj hcomm; linear_combination -this
          have hdvd : 2 * 2 ^ (m - 1) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp h2
          have h4 : 4 ≤ 2 * 2 ^ (m - 1) := by have : 2 ≤ 2 ^ (m - 1) := Nat.le_self_pow (by omega) 2; omega
          have := Nat.le_of_dvd (by decide) hdvd; omega
      obtain ⟨t_b, ht_b⟩ := hB_2grp.exists_card_eq
      have htb_pos : 1 ≤ t_b := by
        by_contra h0; push Not at h0
        have : t_b = 0 := by omega
        rw [this, pow_zero] at ht_b
        have : Subsingleton B := (Nat.card_eq_one_iff_unique.mp ht_b).1
        exact hxB_ne1 (Subsingleton.elim _ _)
      -- Get Sylow 2-subgroup P of G (noncyclic) and apply lem_2_5_small_support_proved!
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
      have hP_nc : ¬ IsCyclic P := fun hc => hns (burnside_solvable_of_cyclic_sylow2 hFT (Nat.card G) G rfl fun P' => by
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P P'
        let eC : P ≃* (g • P : Sylow 2 G) :=
          { toFun := fun y => ⟨g * y.1 * g⁻¹, by rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨y.1, y.2, rfl⟩⟩
            invFun := fun y => ⟨g⁻¹ * y.1 * g, by
              have hmem : ∀ w : G, w ∈ ((g • P : Sylow 2 G) : Subgroup G) → g⁻¹ * w * g ∈ (P : Subgroup G) := fun w hw => by
                rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hw
                rcases hw with ⟨a, ha, hwa⟩
                have heq : g⁻¹ * w * g = a := by rw [← hwa]; simp [MulAut.conj_apply, mul_assoc]
                rw [heq]; exact ha
              exact hmem y.1 y.2⟩
            left_inv := fun _ => Subtype.ext (by group)
            right_inv := fun _ => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
        exact isCyclic_of_surjective eC.toMonoidHom eC.surjective)
      have h2_dvd_G : 2 ∣ Nat.card G := by
        have h1 := Subgroup.card_subgroup_dvd_card Z
        have h2 : 2 ∣ Nat.card Z := by
          rw [← hz0_ord, show orderOf z0 = orderOf (⟨z0, hz0_Z⟩ : Z) from Subgroup.orderOf_coe ⟨z0, hz0_Z⟩]
          exact orderOf_dvd_natCard (⟨z0, hz0_Z⟩ : Z)
        exact dvd_trans h2 h1
      have hloc2 : HasLocalPropertyR G 2 := (lem_2_1_basics_proved.2.2.mp hR) 2 Nat.prime_two h2_dvd_G
      have h25 := lem_2_5_small_support_proved 2 Nat.prime_two P hP_nc hloc2
      let projB : G →* B := (QuotientGroup.mk' H).comp (QuotientGroup.mk' D)
      have hprojB_surj : Function.Surjective projB := (QuotientGroup.mk'_surjective H).comp (QuotientGroup.mk'_surjective D)
      -- P maps SURJECTIVELY onto the 2-group B!
      have hP_surj_B : Function.Surjective (projB.comp (P : Subgroup G).subtype) := by
        have hcard_eq : Nat.card (projB.comp (P : Subgroup G).subtype).range = Nat.card B := by
          have hd1 : Nat.card (projB.comp (P : Subgroup G).subtype).range ∣ Nat.card B := Subgroup.card_subgroup_dvd_card _
          have hd2 : Nat.card B ∣ Nat.card (projB.comp (P : Subgroup G).subtype).range := by
            -- Index [G : P] is odd, while |B| = 2^t_b, and projB(G) = B = projB(P) * ...!
            have hidx_odd : Nat.Coprime (P : Subgroup G).index (2 ^ t_b) := by
              refine Nat.Coprime.pow_right t_b ?_
              rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
              intro h2i
              have hprod := Subgroup.index_mul_card (P : Subgroup G)
              rw [P.card_eq_multiplicity] at hprod
              have h2p : 2 ^ ((Nat.card G).factorization 2 + 1) ∣ Nat.card G := by
                rw [pow_succ]; rcases h2i with ⟨s, hs⟩
                refine ⟨s, ?_⟩
                conv_lhs => rw [← hprod]
                rw [hs]; ring
              have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mp h2p; omega
            -- [B : projB(P)] divides [G : P] (since G / P surjects onto B / projB(P))!
            have hidx_dvd : (projB.comp (P : Subgroup G).subtype).range.index ∣ (P : Subgroup G).index := by
              -- Direct: |G| = |ker| * |B|, |P| = |P ∩ ker| * |projB(P)|, so [G : P] = [ker : P ∩ ker] * [B : projB(P)]!
              have hG1 := Subgroup.card_eq_card_quotient_mul_card_subgroup projB.ker
              rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective projB hprojB_surj).toEquiv] at hG1
              have hP1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (projB.comp (P : Subgroup G).subtype).ker
              rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv] at hP1
              have hker_dvd : Nat.card (projB.comp (P : Subgroup G).subtype).ker ∣ Nat.card projB.ker := by
                let emb : (projB.comp (P : Subgroup G).subtype).ker →* projB.ker :=
                  { toFun := fun g => ⟨g.1.1, g.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
                have hinj : Function.Injective emb := fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : projB.ker => z.1) h))
                have h1 := Subgroup.card_subgroup_dvd_card emb.range
                rw [← Nat.card_congr (MulEquiv.ofBijective emb.rangeRestrict
                  ⟨fun a b h => hinj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩).toEquiv] at h1
                exact h1
              rcases hker_dvd with ⟨c, hc⟩
              have hB1 := Subgroup.index_mul_card (projB.comp (P : Subgroup G).subtype).range
              have hG2 := Subgroup.index_mul_card (P : Subgroup G)
              refine ⟨c, ?_⟩
              have hpos : 0 < Nat.card (projB.comp (P : Subgroup G).subtype).range *
                  Nat.card (projB.comp (P : Subgroup G).subtype).ker := Nat.mul_pos Nat.card_pos Nat.card_pos
              have hEq : (P : Subgroup G).index * (Nat.card (projB.comp (P : Subgroup G).subtype).range *
                  Nat.card (projB.comp (P : Subgroup G).subtype).ker) =
                  ((projB.comp (P : Subgroup G).subtype).range.index * c) *
                  (Nat.card (projB.comp (P : Subgroup G).subtype).range *
                  Nat.card (projB.comp (P : Subgroup G).subtype).ker) := by
                calc _ = (P : Subgroup G).index * Nat.card P := by rw [← hP1]
                  _ = Nat.card G := hG2
                  _ = Nat.card B * Nat.card projB.ker := hG1
                  _ = ((projB.comp (P : Subgroup G).subtype).range.index *
                        Nat.card (projB.comp (P : Subgroup G).subtype).range) *
                      (Nat.card (projB.comp (P : Subgroup G).subtype).ker * c) := by rw [← hB1, hc]
                  _ = _ := by ring
              exact Nat.eq_of_mul_eq_mul_right hpos hEq
            have hidx_dvd_2 : (projB.comp (P : Subgroup G).subtype).range.index ∣ 2 ^ t_b := by
              rw [← ht_b]; exact Subgroup.index_dvd_card _
            have hidx1 : (projB.comp (P : Subgroup G).subtype).range.index = 1 :=
              Nat.dvd_one.mp (hidx_odd ▸ Nat.dvd_gcd hidx_dvd hidx_dvd_2)
            have htop := Subgroup.index_eq_one.mp hidx1
            rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv]
          exact Nat.dvd_antisymm hd1 hd2
        have htop : (projB.comp (P : Subgroup G).subtype).range = ⊤ := Subgroup.eq_top_of_card_eq _ hcard_eq
        intro b; rcases (htop.symm ▸ Subgroup.mem_top b) with ⟨p, hp⟩; exact ⟨p, hp⟩
      rcases (show t_b = 1 ∨ 2 ≤ t_b by omega) with ht1 | ht2
      · -- Case t_b = 1: |B| = 2, so projB : G →* B ≃* C_2 is surjective and nontrivial on Z!
        obtain ⟨b0, hb0⟩ := hB_cyc.exists_generator
        have hb0_ord : orderOf b0 = 2 := by rw [orderOf_eq_card_of_forall_mem_zpowers hb0, ht_b, ht1, pow_one]
        have hb0_sq : b0 ^ 2 = 1 := hb0_ord ▸ pow_orderOf_eq_one b0
        let eB2 : Multiplicative (ZMod 2) ≃* B := MulEquiv.ofBijective
          ({ toFun := fun t => b0 ^ (Multiplicative.toAdd t).val
             map_one' := by simp
             map_mul' := fun u v => by
               rw [toAdd_mul, ZMod.val_add, ← pow_add]
               have hm := Nat.div_add_mod ((Multiplicative.toAdd u).val + (Multiplicative.toAdd v).val) 2
               conv_rhs => rw [← hm, pow_add, pow_mul, hb0_sq, one_pow, one_mul] } : Multiplicative (ZMod 2) →* B)
          (by
            let _ : Fintype B := Fintype.ofFinite B
            refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
              rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ht_b, ht1, pow_one,
                Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]⟩
            rw [injective_iff_map_eq_one]; intro t ht
            have hd := orderOf_dvd_of_pow_eq_one ht; rw [hb0_ord] at hd
            exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hd (Multiplicative.toAdd t).val_lt)))
        let φ : G →* Multiplicative (ZMod 2) := eB2.symm.toMonoidHom.comp projB
        have hφ_surj : Function.Surjective φ := eB2.symm.surjective.comp hprojB_surj
        have hgen2 : genRank 2 P = 2 := (h25.2.2 ⟨φ, hφ_surj⟩).2
        -- Yet Z ≤ P (since Z is a normal 2-subgroup!), P / Z_P is noncyclic (since Q is nonsolvable),
        -- and φ is nontrivial on Z, so P maps surjectively onto C_2^2 × C_2 ≃* C_2^3 => genRank 2 P ≥ 3!
        have hZ_le_P : Z ≤ (P : Subgroup G) := hZ_2grp.le_sylow_of_normal P
        let ZP : Subgroup P := Z.subgroupOf P
        haveI : ZP.Normal := Subgroup.normal_subgroupOf
        have hPZ_nc : ¬ IsCyclic (P ⧸ ZP) := by
          intro hcyc
          -- P ⧸ ZP embeds isomorphically onto a Sylow 2-subgroup of Q = G ⧸ Z, contradicting hQ_ns!
          let fPQ : (P ⧸ ZP) →* Q := QuotientGroup.lift ZP ((QuotientGroup.mk' Z).comp (P : Subgroup G).subtype)
            (fun y hy => (QuotientGroup.eq_one_iff y.1).mpr hy)
          have hfPQ_inj : Function.Injective fPQ := by
            rw [injective_iff_map_eq_one]; intro y hy
            obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective y
            exact (QuotientGroup.eq_one_iff p).mpr ((QuotientGroup.eq_one_iff p.1).mp hy)
          have hfPQ_p : IsPGroup 2 fPQ.range := (P.isPGroup'.to_quotient ZP).of_surjective _ fPQ.rangeRestrict_surjective
          have hfPQ_card : Nat.card fPQ.range = pPart 2 (Nat.card Q) := by
            have h1 : Nat.card fPQ.range = Nat.card (P ⧸ ZP) :=
              (Nat.card_congr (MulEquiv.ofBijective fPQ.rangeRestrict
                ⟨fun a b h => hfPQ_inj (congr_arg Subtype.val h), fPQ.rangeRestrict_surjective⟩).toEquiv).symm
            have hZP_card : Nat.card ZP = Nat.card Z := Nat.card_congr
              { toFun := fun y => ⟨y.1.1, y.2⟩, invFun := fun z => ⟨⟨z.1, hZ_le_P z.2⟩, z.2⟩,
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
            have hP_prod := Subgroup.card_eq_card_quotient_mul_card_subgroup ZP
            have hG_prod := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
            rw [← h1, P.card_eq_multiplicity, hZP_card] at hP_prod
            obtain ⟨kz, hkz⟩ := hZ_2grp.exists_card_eq
            have hQ_ppart : pPart 2 (Nat.card G) = pPart 2 (Nat.card Q) * Nat.card Z := by
              unfold pPart; rw [hG_prod, hkz, Nat.factorization_mul Nat.card_pos.ne' (by positivity),
                Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, pow_add]
            change pPart 2 (Nat.card G) = Nat.card fPQ.range * Nat.card Z at hP_prod
            rw [hQ_ppart] at hP_prod
            exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hP_prod.symm
          obtain ⟨SyQ, hSyQ⟩ := hfPQ_p.exists_le_sylow
          have hSyQ_eq : (SyQ : Subgroup Q) = fPQ.range :=
            (Subgroup.eq_of_le_of_card_ge hSyQ (by rw [SyQ.card_eq_multiplicity, hfPQ_card]; exact le_rfl)).symm
          have hSyQ_cyc : IsCyclic SyQ := by
            let e : (P ⧸ ZP) ≃* SyQ := (MulEquiv.ofBijective fPQ.rangeRestrict
              ⟨fun a b h => hfPQ_inj (congr_arg Subtype.val h), fPQ.rangeRestrict_surjective⟩).trans (MulEquiv.subgroupCongr hSyQ_eq.symm)
            exact isCyclic_of_surjective e.toMonoidHom e.surjective
          exact hQ_ns (burnside_solvable_of_cyclic_sylow2 hFT (Nat.card Q) Q rfl fun SyQ' => by
            obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Q SyQ SyQ'
            let eC : SyQ ≃* (g • SyQ : Sylow 2 Q) :=
              { toFun := fun y => ⟨g * y.1 * g⁻¹, by rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨y.1, y.2, rfl⟩⟩
                invFun := fun y => ⟨g⁻¹ * y.1 * g, by
                  have hmem : ∀ w : Q, w ∈ ((g • SyQ : Sylow 2 Q) : Subgroup Q) → g⁻¹ * w * g ∈ (SyQ : Subgroup Q) := fun w hw => by
                    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hw
                    rcases hw with ⟨a, ha, hwa⟩
                    have heq : g⁻¹ * w * g = a := by rw [← hwa]; simp [MulAut.conj_apply, mul_assoc]
                    rw [heq]; exact ha
                  exact hmem y.1 y.2⟩
                left_inv := fun _ => Subtype.ext (by group)
                right_inv := fun _ => Subtype.ext (by group)
                map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
            exact isCyclic_of_surjective eC.toMonoidHom eC.surjective)
        obtain ⟨ρ0, hρ0_surj⟩ := exists_surj_c2sq_of_noncyclic_2group (P.isPGroup'.to_quotient ZP) hPZ_nc
        let ρ : P →* Multiplicative (Fin 2 → ZMod 2) := ρ0.comp (QuotientGroup.mk' ZP)
        have hρ_surj : Function.Surjective ρ := hρ0_surj.comp (QuotientGroup.mk'_surjective ZP)
        have hρ_killZ : ∀ z : P, z.1 ∈ Z → ρ z = 1 := fun z hz => by
          change ρ0 (QuotientGroup.mk z) = 1
          rw [(QuotientGroup.eq_one_iff z).mpr hz, map_one]
        -- Pick z_nt ∈ Z with φ z_nt ≠ 1 (from x ∈ Zbar)!
        rcases hx_inZbar with ⟨z_nt, hz_nt_Z, hz_nt_eq⟩
        have hφ_znt : Multiplicative.toAdd (φ z_nt) = 1 := by
          have hne : φ z_nt ≠ 1 := fun h1 => hxB_ne1 (by
            have h2 : projB z_nt = 1 := eB2.symm.injective (h1.trans (map_one _).symm)
            change QuotientGroup.mk ((QuotientGroup.mk' D) z_nt) = 1 at h2
            rwa [hz_nt_eq] at h2)
          have hv := (Multiplicative.toAdd (φ z_nt)).val_lt
          have hne0 : (Multiplicative.toAdd (φ z_nt)).val ≠ 0 := fun h0 => hne (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h0))
          have h1val : (1 : ZMod 2).val = 1 := rfl
          exact ZMod.val_injective 2 (by omega)
        let ψ : P →* Multiplicative (Fin 3 → ZMod 2) :=
          { toFun := fun g => Multiplicative.ofAdd ![Multiplicative.toAdd (ρ g) 0, Multiplicative.toAdd (ρ g) 1, Multiplicative.toAdd (φ g.1)]
            map_one' := by apply Multiplicative.toAdd.injective; rw [toAdd_ofAdd, toAdd_one]; ext i; fin_cases i <;> simp
            map_mul' := fun a b => by
              apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd, toAdd_mul, map_mul, Subgroup.coe_mul]
              ext i; fin_cases i <;> simp }
        have hψ_surj : Function.Surjective ψ := fun v => by
          obtain ⟨g, hg⟩ := hρ_surj (Multiplicative.ofAdd ![Multiplicative.toAdd v 0, Multiplicative.toAdd v 1])
          by_cases hfg : Multiplicative.toAdd (φ g.1) = Multiplicative.toAdd v 2
          · refine ⟨g, Multiplicative.toAdd.injective ?_⟩
            simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, hg, hfg]
            ext i; fin_cases i <;> simp
          · refine ⟨g * ⟨z_nt, hZ_le_P hz_nt_Z⟩, Multiplicative.toAdd.injective ?_⟩
            simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, map_mul, Subgroup.coe_mul,
              hρ_killZ ⟨z_nt, hZ_le_P hz_nt_Z⟩ hz_nt_Z, mul_one, hg, toAdd_mul, hφ_znt]
            ext i; fin_cases i
            · simp
            · simp
            · have hlt1 := (Multiplicative.toAdd (φ g.1)).val_lt
              have hlt2 := (Multiplicative.toAdd v 2).val_lt
              have hval_ne : (Multiplicative.toAdd (φ g.1)).val ≠ (Multiplicative.toAdd v 2).val := fun h => hfg (ZMod.val_injective 2 h)
              change Multiplicative.toAdd (φ g.1) + 1 = Multiplicative.toAdd v 2
              apply ZMod.val_injective 2; rw [ZMod.val_add, ZMod.val_one]; omega
        have hge3 := three_le_genRank2_of_surj_c2cube ψ hψ_surj
        omega
      · -- Case t_b ≥ 2: |B| = 2^t_b ≥ 4, so build a LinearChar G of order 2^t_b ≥ 4 on P, contradicting h25.2.1!
        obtain ⟨b0, hb0⟩ := hB_cyc.exists_generator
        have hb0_ord : orderOf b0 = 2 ^ t_b := by rw [orderOf_eq_card_of_forall_mem_zpowers hb0, ht_b]
        have hb0_pow : b0 ^ (2 ^ t_b) = 1 := hb0_ord ▸ pow_orderOf_eq_one b0
        let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 ^ t_b : ℕ))
        let ζu : ℂˣ := Units.mk0 ζ (Complex.exp_ne_zero _)
        have hζ_pow : ζ ^ (2 ^ t_b) = 1 := by
          dsimp only [ζ]; rw [← Complex.exp_nat_mul]; push_cast
          rw [mul_div_cancel₀ _ (pow_ne_zero t_b (by norm_num : (2 : ℂ) ≠ 0))]; exact Complex.exp_two_pi_mul_I
        have hζu_pow : ζu ^ (2 ^ t_b) = 1 := Units.ext (by simpa [ζu] using hζ_pow)
        have hζ_half_ne1 : ζ ^ (2 ^ (t_b - 1)) ≠ 1 := by
          dsimp only [ζ]; rw [← Complex.exp_nat_mul]
          have harg : (2 ^ (t_b - 1) : ℕ) * (2 * ↑Real.pi * Complex.I / ((2 ^ t_b : ℕ) : ℂ)) = ↑Real.pi * Complex.I := by
            have h2t : (2 ^ t_b : ℕ) = 2 ^ (t_b - 1) * 2 := by rw [← pow_succ, show t_b - 1 + 1 = t_b by omega]
            have hne2 : (2 : ℂ) ^ (t_b - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
            rw [h2t]; push_cast; field_simp [hne2]
          rw [harg, Complex.exp_pi_mul_I]; norm_num
        have hζu_ord : orderOf ζu = 2 ^ t_b := by
          have hdvd := orderOf_dvd_of_pow_eq_one hζu_pow
          rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨s, hs_le, hs_eq⟩
          by_cases hlt : s < t_b
          · exfalso
            have hs_dvd : 2 ^ s ∣ 2 ^ (t_b - 1) := Nat.pow_dvd_pow 2 (by omega)
            rcases hs_dvd with ⟨r, hr⟩
            have h1 : ζu ^ (2 ^ (t_b - 1)) = 1 := by rw [hr, pow_mul, ← hs_eq, pow_orderOf_eq_one, one_pow]
            exact hζ_half_ne1 (by simpa [ζu] using congr_arg Units.val h1)
          · rw [hs_eq, show s = t_b by omega]
        -- Build faithful character χB : B →* ℂˣ mapping b0 ↦ ζu!
        have hex_k : ∀ b : B, ∃ k : ℕ, k < 2 ^ t_b ∧ b0 ^ k = b := fun b => by
          rcases hb0 b with ⟨k, rfl⟩
          have hmod_nn : 0 ≤ k % (2 ^ t_b : ℤ) := Int.emod_nonneg k (by positivity)
          have hmod_lt : k % (2 ^ t_b : ℤ) < ((2 ^ t_b : ℕ) : ℤ) := by
            have := Int.emod_lt_of_pos k (by positivity : (0 : ℤ) < (2 ^ t_b : ℤ))
            exact_mod_cast this
          refine ⟨(k % (2 ^ t_b : ℤ)).toNat, (Int.toNat_lt hmod_nn).mpr hmod_lt, ?_⟩
          have h1 : b0 ^ ((k % (2 ^ t_b : ℤ)).toNat : ℤ) = b0 ^ k := by
            rw [Int.toNat_of_nonneg hmod_nn]
            have hdiv := Int.emod_add_mul_ediv k (2 ^ t_b : ℤ)
            have hbz : b0 ^ (2 ^ t_b : ℤ) = 1 := by exact_mod_cast hb0_pow
            conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hbz, one_zpow, mul_one]
          rwa [zpow_natCast] at h1
        have hpow_mod : ∀ a b : ℕ, b0 ^ a = b0 ^ b → ζu ^ a = ζu ^ b := fun a b hab => by
          have hmod := pow_eq_pow_iff_modEq.mp hab; rw [hb0_ord] at hmod
          have hred : ∀ n : ℕ, ζu ^ n = ζu ^ (n % 2 ^ t_b) := fun n => by
            conv_lhs => rw [← Nat.div_add_mod n (2 ^ t_b)]
            rw [pow_add, pow_mul, hζu_pow, one_pow, one_mul]
          rw [hred a, hred b, hmod]
        let χB : LinearChar B :=
          { toFun := fun b => ζu ^ (hex_k b).choose
            map_one' := hpow_mod _ 0 ((hex_k 1).choose_spec.2.trans (pow_zero b0).symm)
            map_mul' := fun u v => by
              rw [← pow_add]
              have huv : b0 ^ ((hex_k u).choose + (hex_k v).choose) = u * v := by
                rw [pow_add, (hex_k u).choose_spec.2, (hex_k v).choose_spec.2]
              exact hpow_mod _ _ ((hex_k (u * v)).choose_spec.2.trans huv.symm) }
        let μ : LinearChar G := χB.comp projB
        obtain ⟨p0, hp0⟩ := hP_surj_B b0
        have hμ_p0 : μ.comp (P : Subgroup G).subtype p0 = ζu := by
          change χB (projB p0.1) = ζu
          change projB p0.1 = b0 at hp0
          rw [hp0]; change ζu ^ (hex_k b0).choose = ζu
          rw [hpow_mod _ 1 ((hex_k b0).choose_spec.2.trans (pow_one b0).symm), pow_one]
        have h4_le : 4 ≤ orderOf (μ.comp (P : Subgroup G).subtype) := by
          have hpow : ∀ (n : ℕ) (f : P →* ℂˣ) (x : P), (f ^ n) x = (f x) ^ n := fun n => by
            induction n with
            | zero => intro _ _; rfl
            | succ n ih => intro f x; rw [pow_succ f n, MonoidHom.mul_apply, pow_succ (f x) n, ih]
          have hdvd : orderOf (μ.comp (P : Subgroup G).subtype p0) ∣ orderOf (μ.comp (P : Subgroup G).subtype) :=
            orderOf_dvd_of_pow_eq_one (by
              have h1 := pow_orderOf_eq_one (μ.comp (P : Subgroup G).subtype)
              rw [← hpow, h1]; rfl)
          rw [hμ_p0, hζu_ord] at hdvd
          have hfin : IsOfFinOrder (μ.comp (P : Subgroup G).subtype) := by
            refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ t_b, by positivity, ?_⟩
            apply MonoidHom.ext; intro x; rw [hpow]
            change (χB (projB x.1)) ^ (2 ^ t_b) = 1
            change (ζu ^ (hex_k (projB x.1)).choose) ^ (2 ^ t_b) = 1
            rw [← pow_mul, mul_comm, pow_mul, hζu_pow, one_pow]
          have hpos : 0 < orderOf (μ.comp (P : Subgroup G).subtype) := orderOf_pos_iff.mpr hfin
          have hle := Nat.le_of_dvd hpos hdvd
          have h4 : 4 ≤ 2 ^ t_b := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ht2)
          omega
        have hlt4 := h25.2.1 μ
        omega
    exact ⟨hD_norm, hZ_le_D, hD_perf, hD_le_L, hL_decomp⟩
  -- Step 5: Now classify Q! Either S is PSL_2(p^f) or not!
  by_cases hS_psl2 : ∃ (p f : ℕ) (_ : Fact p.Prime), 1 ≤ f ∧ 4 ≤ p ^ f ∧ Nonempty (S ≃* PSL(2, GaloisField p f))
  · rcases hS_psl2 with ⟨p, f, hpF, hf1, hq4, ⟨eS⟩⟩
    haveI : NeZero f := ⟨by omega⟩
    have hcl := (almostSimple_psl2_classification p f hq4 Q S hAS eS).mp hQ_R
    -- Helper: once we have Q ≃* PSL(2, ZMod q) or Q ≃* PGL(2, ZMod q) (q ≥ 5 prime), finish!
    have hfinish_psl_prime : ∀ (q : ℕ) [Fact q.Prime], 5 ≤ q →
        (Nonempty (Q ≃* PSL(2, ZMod q)) ∨ Nonempty (Q ≃* PGL(2, ZMod q))) →
        ∃ (p' : ℕ) (_ : Fact p'.Prime), 5 ≤ p' ∧
          (Nonempty (G ≃* SL(2, ZMod p')) ∨ Nonempty (G ≃* TwoMinusPGL2 p')) := by
      intro q hqF hq5 hQ_cases
      haveI : S.Normal := hAS.1
      have hQS_cyc : IsCyclic (Q ⧸ S) := by
        rcases hQ_cases with ⟨⟨eQ⟩⟩ | ⟨⟨eQ⟩⟩
        · have hS_top : S = ⊤ := by
            have hS_simp : IsSimpleGroup (PSL(2, ZMod q)) :=
              (psl2ZModEquivGaloisField1 q).isSimpleGroup_iff.mpr (hATLAS.2.2.2.2.2.2 q 1 (by decide) (by simp; omega)).1
            have hQ_simp : IsSimpleGroup Q := eQ.isSimpleGroup_iff.mpr hS_simp
            exact (hQ_simp.eq_bot_or_eq_top_of_normal S).resolve_left (fun hb => hAS.2.2.1 (hb ▸ isSolvable_of_comm))
          have : Subsingleton (Q ⧸ S) := by
            rw [hS_top]; exact ⟨fun a b => by
              obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
              obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
              exact QuotientGroup.eq.mpr trivial⟩
          exact isCyclic_of_subsingleton
        · -- |PGL_2(q)| = 2 * |PSL_2(q)| and S is simple nonabelian normal in Q ≃* PGL_2(q), so [Q : S] = 2!
          have hcard_PGL : Nat.card (PGL(2, ZMod q)) = q * (q ^ 2 - 1) := by
            rw [Nat.card_congr (pgl2ZModEquivGaloisField1 q).toEquiv, card_PGL2_field (GaloisField q 1), GaloisField.card q 1 (by decide), pow_one]
          have hcard_PSL : 2 * Nat.card (PSL(2, ZMod q)) = q * (q ^ 2 - 1) := by
            rw [Nat.card_congr (psl2ZModEquivGaloisField1 q).toEquiv]
            have hchar2 : (2 : GaloisField q 1) ≠ 0 := by
              intro h0; have hd := (CharP.cast_eq_zero_iff (GaloisField q 1) q 2).mp (by simpa using h0)
              have := Nat.le_of_dvd (by decide) hd; omega
            have h1 := (card_PSL2_field_odd (GaloisField q 1) hchar2).1
            rwa [GaloisField.card q 1 (by decide), pow_one] at h1
          -- Map S into PGL_2(q); since S is nonabelian simple, eQ(S) = commutator (PGL_2(q)) = toPGL.range of index 2!
          have hS_idx2 : S.index = 2 := by
            -- PSL(2, ZMod q) has index 2 in PGL(2, ZMod q), so PGL_2(q) / PSL_2(q) is abelian;
            -- hence S ∩ PSL ≠ ⊥ (else S embeds into C_2, solvable!), so S = PSL by simplicity of both!
            let R := (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod q)).range
            have hS_simp_q : IsSimpleGroup (PSL(2, ZMod q)) :=
              (psl2ZModEquivGaloisField1 q).isSimpleGroup_iff.mpr (hATLAS.2.2.2.2.2.2 q 1 (by decide) (by simp; omega)).1
            have htoPGL_inj : Function.Injective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod q)) :=
              Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
            have hR_card : Nat.card R = Nat.card (PSL(2, ZMod q)) :=
              (Nat.card_congr (MulEquiv.ofBijective _ ⟨fun a b h => htoPGL_inj (congr_arg Subtype.val h),
                MonoidHom.rangeRestrict_surjective _⟩).toEquiv).symm
            have hR_idx2 : R.index = 2 := by
              have h1 := Subgroup.index_mul_card R; rw [hcard_PGL, hR_card] at h1
              have hpos : 0 < Nat.card (PSL(2, ZMod q)) := Nat.card_pos; nlinarith
            have hR_norm : R.Normal := Subgroup.normal_of_index_eq_two hR_idx2
            let R_Q : Subgroup Q := R.comap eQ.toMonoidHom
            have hRQ_norm : R_Q.Normal := Subgroup.Normal.comap hR_norm eQ.toMonoidHom
            have hRQ_idx2 : R_Q.index = 2 := by
              have h1 := Subgroup.index_mul_card R_Q
              have hcard_RQ : Nat.card R_Q = Nat.card R := Nat.card_congr
                { toFun := fun x => ⟨eQ x.1, x.2⟩, invFun := fun y => ⟨eQ.symm y.1, by change eQ (eQ.symm y.1) ∈ R; simpa using y.2⟩,
                  left_inv := fun _ => Subtype.ext (eQ.symm_apply_apply _), right_inv := fun _ => Subtype.ext (eQ.apply_symm_apply _) }
              rw [Nat.card_congr eQ.toEquiv, hcard_PGL, hcard_RQ, hR_card] at h1
              have hpos : 0 < Nat.card (PSL(2, ZMod q)) := Nat.card_pos; nlinarith
            have hRQ_simp : IsSimpleGroup R_Q := by
              let eR : PSL(2, ZMod q) ≃* R_Q := (MulEquiv.ofBijective _ ⟨fun a b h => htoPGL_inj (congr_arg Subtype.val h),
                MonoidHom.rangeRestrict_surjective _⟩).trans
                { toFun := fun y => ⟨eQ.symm y.1, by change eQ (eQ.symm y.1) ∈ R; simpa using y.2⟩
                  invFun := fun x => ⟨eQ x.1, x.2⟩
                  left_inv := fun _ => Subtype.ext (eQ.apply_symm_apply _)
                  right_inv := fun _ => Subtype.ext (eQ.symm_apply_apply _)
                  map_mul' := fun _ _ => Subtype.ext (map_mul eQ.symm _ _) }
              exact eR.symm.isSimpleGroup_iff.mpr hS_simp_q
            have hS_eq_RQ : S = R_Q := by
              have hint_norm_S : (R_Q.subgroupOf S).Normal := Subgroup.Normal.comap hRQ_norm S.subtype
              have hint_norm_RQ : (S.subgroupOf R_Q).Normal := Subgroup.Normal.comap hAS.1 R_Q.subtype
              rcases (by haveI := hint_norm_S; exact hAS.2.1.eq_bot_or_eq_top_of_normal (R_Q.subgroupOf S)) with hb | ht
              · exfalso
                haveI : R_Q.Normal := hRQ_norm
                let emb : S →* (Q ⧸ R_Q) := (QuotientGroup.mk' R_Q).comp S.subtype
                have hinj : Function.Injective emb := by
                  rw [injective_iff_map_eq_one]; intro x hx
                  have : x ∈ R_Q.subgroupOf S := (QuotientGroup.eq_one_iff x.1).mp hx
                  exact Subgroup.mem_bot.mp (hb ▸ this)
                have hq_cyc : IsCyclic (Q ⧸ R_Q) := isCyclic_of_prime_card (p := 2) hRQ_idx2
                haveI hS_cyc : IsCyclic S := isCyclic_of_injective_hom_c hq_cyc emb hinj
                exact hAS.2.2.1 isSolvable_of_comm
              · have hS_le_RQ : S ≤ R_Q := fun x hx => by
                  have hmem : (⟨x, hx⟩ : S) ∈ R_Q.subgroupOf S := ht.symm ▸ Subgroup.mem_top _
                  exact hmem
                rcases (by haveI := hint_norm_RQ; exact hRQ_simp.eq_bot_or_eq_top_of_normal (S.subgroupOf R_Q)) with hb' | ht'
                · exfalso; apply hAS.2.2.1
                  have hS_bot : S = ⊥ := eq_bot_iff.mpr fun x hx => by
                    have : (⟨x, hS_le_RQ hx⟩ : R_Q) ∈ S.subgroupOf R_Q := hx
                    have := Subgroup.mem_bot.mp (hb' ▸ this)
                    exact Subgroup.mem_bot.mpr (congr_arg Subtype.val this)
                  rw [hS_bot]; exact isSolvable_of_comm
                · exact le_antisymm hS_le_RQ fun x hx => by
                    have hmem : (⟨x, hx⟩ : R_Q) ∈ S.subgroupOf R_Q := ht'.symm ▸ Subgroup.mem_top _
                    exact hmem
            rw [hS_eq_RQ, hRQ_idx2]
          exact isCyclic_of_prime_card (p := 2) hS_idx2
      obtain ⟨hD_norm, hZ_le_D, hD_perf, hD_le_L, hL_decomp⟩ := hZ_le_commL hQS_cyc
      let L : Subgroup G := S.comap (QuotientGroup.mk' Z)
      let D : Subgroup G := ⁅L, L⁆
      haveI : D.Normal := hD_norm
      have hD_eq_L : D = L := le_antisymm hD_le_L fun x hx => by
        obtain ⟨d, hd, z, hz, rfl⟩ := hL_decomp x hx
        exact D.mul_mem hd (hZ_le_D hz)
      -- Show S ≃* PSL(2, ZMod q)!
      have hS_iso_PSL : Nonempty (S ≃* PSL(2, ZMod q)) := by
        rcases hQ_cases with ⟨⟨eQ⟩⟩ | ⟨⟨eQ⟩⟩
        · have hS_top : S = ⊤ := by
            have hS_simp : IsSimpleGroup (PSL(2, ZMod q)) :=
              (psl2ZModEquivGaloisField1 q).isSimpleGroup_iff.mpr (hATLAS.2.2.2.2.2.2 q 1 (by decide) (by simp; omega)).1
            have hQ_simp : IsSimpleGroup Q := eQ.isSimpleGroup_iff.mpr hS_simp
            exact (hQ_simp.eq_bot_or_eq_top_of_normal S).resolve_left
              (fun hb => hAS.2.2.1 (hb ▸ isSolvable_of_comm))
          exact ⟨(MulEquiv.subgroupCongr hS_top).trans (Subgroup.topEquiv.trans eQ)⟩
        · -- Same R_Q = S ≃* PSL(2, ZMod q) as above!
          let R := (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod q)).range
          have hS_simp_q : IsSimpleGroup (PSL(2, ZMod q)) :=
            (psl2ZModEquivGaloisField1 q).isSimpleGroup_iff.mpr (hATLAS.2.2.2.2.2.2 q 1 (by decide) (by simp; omega)).1
          have htoPGL_inj : Function.Injective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod q)) :=
            Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
          have hcard_PGL : Nat.card (PGL(2, ZMod q)) = q * (q ^ 2 - 1) := by
            rw [Nat.card_congr (pgl2ZModEquivGaloisField1 q).toEquiv, card_PGL2_field (GaloisField q 1), GaloisField.card q 1 (by decide), pow_one]
          have hcard_PSL : 2 * Nat.card (PSL(2, ZMod q)) = q * (q ^ 2 - 1) := by
            rw [Nat.card_congr (psl2ZModEquivGaloisField1 q).toEquiv]
            have hchar2 : (2 : GaloisField q 1) ≠ 0 := by
              intro h0; have hd := (CharP.cast_eq_zero_iff (GaloisField q 1) q 2).mp (by simpa using h0)
              have := Nat.le_of_dvd (by decide) hd; omega
            have h1 := (card_PSL2_field_odd (GaloisField q 1) hchar2).1
            rwa [GaloisField.card q 1 (by decide), pow_one] at h1
          have hR_card : Nat.card R = Nat.card (PSL(2, ZMod q)) :=
            (Nat.card_congr (MulEquiv.ofBijective _ ⟨fun a b h => htoPGL_inj (congr_arg Subtype.val h),
              MonoidHom.rangeRestrict_surjective _⟩).toEquiv).symm
          have hR_idx2 : R.index = 2 := by
            have h1 := Subgroup.index_mul_card R; rw [hcard_PGL, hR_card] at h1
            have hpos : 0 < Nat.card (PSL(2, ZMod q)) := Nat.card_pos; nlinarith
          have hR_norm : R.Normal := Subgroup.normal_of_index_eq_two hR_idx2
          let R_Q : Subgroup Q := R.comap eQ.toMonoidHom
          have hRQ_norm : R_Q.Normal := Subgroup.Normal.comap hR_norm eQ.toMonoidHom
          have hRQ_idx2 : R_Q.index = 2 := by
            have h1 := Subgroup.index_mul_card R_Q
            have hcard_RQ : Nat.card R_Q = Nat.card R := Nat.card_congr
              { toFun := fun x => ⟨eQ x.1, x.2⟩, invFun := fun y => ⟨eQ.symm y.1, by change eQ (eQ.symm y.1) ∈ R; simpa using y.2⟩,
                left_inv := fun _ => Subtype.ext (eQ.symm_apply_apply _), right_inv := fun _ => Subtype.ext (eQ.apply_symm_apply _) }
            rw [Nat.card_congr eQ.toEquiv, hcard_PGL, hcard_RQ, hR_card] at h1
            have hpos : 0 < Nat.card (PSL(2, ZMod q)) := Nat.card_pos; nlinarith
          let eR : PSL(2, ZMod q) ≃* R_Q := (MulEquiv.ofBijective _ ⟨fun a b h => htoPGL_inj (congr_arg Subtype.val h),
            MonoidHom.rangeRestrict_surjective _⟩).trans
            { toFun := fun y => ⟨eQ.symm y.1, by change eQ (eQ.symm y.1) ∈ R; simpa using y.2⟩
              invFun := fun x => ⟨eQ x.1, x.2⟩
              left_inv := fun _ => Subtype.ext (eQ.apply_symm_apply _)
              right_inv := fun _ => Subtype.ext (eQ.symm_apply_apply _)
              map_mul' := fun _ _ => Subtype.ext (map_mul eQ.symm _ _) }
          have hRQ_simp : IsSimpleGroup R_Q := eR.symm.isSimpleGroup_iff.mpr hS_simp_q
          have hS_eq_RQ : S = R_Q := by
            have hint_norm_S : (R_Q.subgroupOf S).Normal := Subgroup.Normal.comap hRQ_norm S.subtype
            have hint_norm_RQ : (S.subgroupOf R_Q).Normal := Subgroup.Normal.comap hAS.1 R_Q.subtype
            rcases (by haveI := hint_norm_S; exact hAS.2.1.eq_bot_or_eq_top_of_normal (R_Q.subgroupOf S)) with hb | ht
            · exfalso
              haveI : R_Q.Normal := hRQ_norm
              let emb : S →* (Q ⧸ R_Q) := (QuotientGroup.mk' R_Q).comp S.subtype
              have hinj : Function.Injective emb := by
                rw [injective_iff_map_eq_one]; intro x hx
                exact Subgroup.mem_bot.mp (hb ▸ (QuotientGroup.eq_one_iff x.1).mp hx)
              have hq_cyc : IsCyclic (Q ⧸ R_Q) := isCyclic_of_prime_card (p := 2) hRQ_idx2
              haveI hS_cyc : IsCyclic S := isCyclic_of_injective_hom_c hq_cyc emb hinj
              exact hAS.2.2.1 isSolvable_of_comm
            · have hS_le_RQ : S ≤ R_Q := fun x hx => by
                have hmem : (⟨x, hx⟩ : S) ∈ R_Q.subgroupOf S := ht.symm ▸ Subgroup.mem_top _
                exact hmem
              rcases (by haveI := hint_norm_RQ; exact hRQ_simp.eq_bot_or_eq_top_of_normal (S.subgroupOf R_Q)) with hb' | ht'
              · exfalso; apply hAS.2.2.1
                have hS_bot : S = ⊥ := eq_bot_iff.mpr fun x hx =>
                  Subgroup.mem_bot.mpr (congr_arg (fun z : R_Q => z.1) (Subgroup.mem_bot.mp (hb' ▸ (show (⟨x, hS_le_RQ hx⟩ : R_Q) ∈ S.subgroupOf R_Q from hx))))
                rw [hS_bot]; exact isSolvable_of_comm
              · exact le_antisymm hS_le_RQ fun x hx => by
                  have hmem : (⟨x, hx⟩ : R_Q) ∈ S.subgroupOf R_Q := ht'.symm ▸ Subgroup.mem_top _
                  exact hmem
          exact ⟨(MulEquiv.subgroupCongr hS_eq_RQ).trans eR.symm⟩
      obtain ⟨eS_q⟩ := hS_iso_PSL
      -- Apply perfect_central_cover_PSL2_prime to D with central subgroup Z_D := Z.subgroupOf D!
      let ZD : Subgroup D := Z.subgroupOf D
      haveI : ZD.Normal := Subgroup.normal_subgroupOf
      have hZD_cent : ZD ≤ Subgroup.center D := fun x hx => Subgroup.mem_center_iff.mpr fun y =>
        Subtype.ext (Subgroup.mem_center_iff.mp (hZ_cent hx) y.1)
      have hZD_2 : IsPGroup 2 ZD := hZ_2grp.of_injective ⟨⟨fun x => ⟨x.1.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩
        (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : Z => z.1) h)))
      have hZD_cyc : IsCyclic ZD := isCyclic_of_injective_hom_c hZ_cyc
        ⟨⟨fun x => ⟨x.1.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩ (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : Z => z.1) h)))
      have hZD_ne : ZD ≠ ⊥ := fun hb => hZ_ne (eq_bot_iff.mpr fun z hz => by
        have : (⟨z, hZ_le_D hz⟩ : D) ∈ ZD := hz
        exact Subgroup.mem_bot.mpr (congr_arg (fun w : D => w.1) (Subgroup.mem_bot.mp (hb ▸ this))))
      let πD : D →* S :=
        { toFun := fun d => ⟨QuotientGroup.mk d.1, hD_le_L d.2⟩
          map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
      have hπD_surj : Function.Surjective πD := by
        rintro ⟨s, hs⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
        have hgD : g ∈ D := hD_eq_L.symm ▸ hs
        exact ⟨⟨g, hgD⟩, Subtype.ext rfl⟩
      have hπD_ker : πD.ker = ZD := by
        ext ⟨d, hd⟩
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, πD,
          MonoidHom.coe_mk, OneHom.coe_mk, OneMemClass.coe_one]
        exact QuotientGroup.eq_one_iff d
      let eDQ : (D ⧸ ZD) ≃* PSL(2, ZMod q) :=
        ((QuotientGroup.quotientMulEquivOfEq hπD_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective πD hπD_surj)).trans eS_q
      obtain ⟨hZD_card2, ⟨eD_SL⟩⟩ := perfect_central_cover_PSL2_prime q hq5 D hD_perf ZD hZD_cent hZD_2 hZD_ne eDQ
      -- Check [G : D] = 1 (G ≃* SL(2, ZMod q)) or [G : D] = 2 (G ≃* TwoMinusPGL2 q)!
      have hZ_card2 : Nat.card Z = 2 := by
        have eZZ : ZD ≃ Z :=
          { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun z => ⟨⟨z.1, hZ_le_D z.2⟩, z.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [← Nat.card_congr eZZ, hZD_card2]
      have hG_D_idx : D.index = S.index := by
        have h1 := Subgroup.index_mul_card D
        have h2 := Subgroup.index_mul_card S
        have hG_c := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
        have hD_c := Subgroup.card_eq_card_quotient_mul_card_subgroup ZD
        rw [Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hπD_ker.symm |>.trans
          (QuotientGroup.quotientKerEquivOfSurjective πD hπD_surj)).toEquiv, hZD_card2] at hD_c
        rw [hZ_card2] at hG_c
        have hpos : 0 < Nat.card S * 2 := Nat.mul_pos Nat.card_pos (by decide)
        have hEq : D.index * (Nat.card S * 2) = S.index * (Nat.card S * 2) := by
          calc D.index * (Nat.card S * 2) = D.index * Nat.card D := by rw [← hD_c]
            _ = Nat.card G := h1
            _ = Nat.card Q * 2 := hG_c
            _ = (S.index * Nat.card S) * 2 := by rw [← h2]
            _ = S.index * (Nat.card S * 2) := by ring
        exact Nat.eq_of_mul_eq_mul_right hpos hEq
      rcases hQ_cases with ⟨⟨eQ⟩⟩ | ⟨⟨eQ⟩⟩
      · have hS_top : S = ⊤ := by
          have hS_simp : IsSimpleGroup (PSL(2, ZMod q)) :=
            (psl2ZModEquivGaloisField1 q).isSimpleGroup_iff.mpr (hATLAS.2.2.2.2.2.2 q 1 (by decide) (by simp; omega)).1
          have hQ_simp : IsSimpleGroup Q := eQ.isSimpleGroup_iff.mpr hS_simp
          exact (hQ_simp.eq_bot_or_eq_top_of_normal S).resolve_left
            (fun hb => hAS.2.2.1 (hb ▸ isSolvable_of_comm))
        have hD_top : D = ⊤ := Subgroup.index_eq_one.mp (by rw [hG_D_idx, hS_top, Subgroup.index_top])
        exact ⟨q, hqF, hq5, Or.inl ⟨Subgroup.topEquiv.symm.trans ((MulEquiv.subgroupCongr hD_top.symm).trans eD_SL)⟩⟩
      · have hcard_PGL : Nat.card (PGL(2, ZMod q)) = q * (q ^ 2 - 1) := by
          rw [Nat.card_congr (pgl2ZModEquivGaloisField1 q).toEquiv, card_PGL2_field (GaloisField q 1), GaloisField.card q 1 (by decide), pow_one]
        have hcard_PSL : 2 * Nat.card (PSL(2, ZMod q)) = q * (q ^ 2 - 1) := by
          rw [Nat.card_congr (psl2ZModEquivGaloisField1 q).toEquiv]
          have hchar2 : (2 : GaloisField q 1) ≠ 0 := by
            intro h0; have hd := (CharP.cast_eq_zero_iff (GaloisField q 1) q 2).mp (by simpa using h0)
            have := Nat.le_of_dvd (by decide) hd; omega
          have h1 := (card_PSL2_field_odd (GaloisField q 1) hchar2).1
          rwa [GaloisField.card q 1 (by decide), pow_one] at h1
        have hD_idx2 : D.index = 2 := by
          have h1 := Subgroup.index_mul_card S
          rw [Nat.card_congr eQ.toEquiv, Nat.card_congr eS_q.toEquiv, hcard_PGL] at h1
          have hpos : 0 < Nat.card (PSL(2, ZMod q)) := Nat.card_pos
          rw [hG_D_idx]; nlinarith
        have hCD_le_D : Subgroup.centralizer (D : Set G) ≤ D := fun g hg => by
          have hqg : (QuotientGroup.mk g : Q) ∈ Subgroup.centralizer (S : Set Q) := by
            rw [Subgroup.mem_centralizer_iff]; intro s hs
            obtain ⟨d, hd⟩ := hπD_surj ⟨s, hs⟩
            have hd_val : (QuotientGroup.mk d.1 : Q) = s := congr_arg Subtype.val hd
            rw [← hd_val, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
            congr 1; exact Subgroup.mem_centralizer_iff.mp hg d.1 d.2
          rw [hAS.2.2.2, Subgroup.mem_bot] at hqg
          exact hZ_le_D ((QuotientGroup.eq_one_iff g).mp hqg)
        exact ⟨q, hqF, hq5, Or.inr (twoMinusPGL2_of_index2_SL2 q hq5 hF D hD_idx2 hCD_le_D eD_SL.symm)⟩
    -- Dispatch all 5 branches of almostSimple_psl2_classification!
    rcases hcl with ⟨⟨eQ⟩, hp2 | ⟨hp2, hf2⟩⟩ | ⟨hp2, ⟨eQ⟩⟩ | ⟨hp2, hf2, ⟨eQ⟩⟩ | ⟨hp2, hf_pr, hf5, hF_f, ⟨eQ⟩⟩ | ⟨hp3, hf2, ⟨eQ⟩⟩
    · -- PSL(2, 2^f): f ≥ 2 since 4 ≤ 2^f!
      subst hp2
      by_cases hf2 : f = 2
      · subst hf2
        obtain ⟨e45⟩ := psl2_4_mulEquiv_psl2_5 hATLAS
        haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
        exact hfinish_psl_prime 5 (by decide) (Or.inl ⟨eQ.trans e45⟩)
      · -- f ≥ 3: M(PSL_2(2^f)) = 1 by hATLAS.2.2.2.2.1!
        exfalso
        have hf3 : 3 ≤ f := by
          have : 4 ≤ 2 ^ f := hq4
          have : f ≠ 1 := fun h => by rw [h] at this; omega
          omega
        haveI : S.Normal := hAS.1
        have hS_top : S = ⊤ := by
          have hS_simp := (hATLAS.2.2.2.2.2.2 2 f hf1 hq4).1
          have hQ_simp : IsSimpleGroup Q := eQ.isSimpleGroup_iff.mpr hS_simp
          exact (hQ_simp.eq_bot_or_eq_top_of_normal S).resolve_left
            (fun hb => hAS.2.2.1 (hb ▸ isSolvable_of_comm))
        have hQS_cyc : IsCyclic (Q ⧸ S) := by
          have : Subsingleton (Q ⧸ S) := by
            rw [hS_top]; exact ⟨fun a b => by
              obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
              obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
              exact QuotientGroup.eq.mpr trivial⟩
          exact isCyclic_of_subsingleton
        obtain ⟨hD_norm, hZ_le_D, hD_perf, hD_le_L, hL_decomp⟩ := hZ_le_commL hQS_cyc
        let L : Subgroup G := S.comap (QuotientGroup.mk' Z)
        let D : Subgroup G := ⁅L, L⁆
        have hD_top : D = ⊤ := eq_top_iff.mpr fun g _ => by
          have hgL : g ∈ L := by change QuotientGroup.mk g ∈ S; rw [hS_top]; trivial
          obtain ⟨d, hd, z, hz, rfl⟩ := hL_decomp g hgL
          exact D.mul_mem hd (hZ_le_D hz)
        have hG_perf : commutator G = ⊤ := by
          rw [eq_top_iff]; intro g _
          have hgD : (⟨g, hD_top.symm ▸ Subgroup.mem_top g⟩ : D) ∈ commutator D := hD_perf.symm ▸ Subgroup.mem_top _
          have hmap : (commutator D).map D.subtype ≤ commutator G :=
            (map_commutator_le_c D.subtype ⊤ ⊤).trans (Subgroup.commutator_mono le_top le_top)
          exact hmap ⟨_, hgD, rfl⟩
        exact hZ_ne (hATLAS.2.2.2.2.1 f hf3 G Z hZ_cent hG_perf ⟨eQ⟩)
    · -- PSL(2, p^f), p odd, f ≤ 2!
      by_cases hf1' : f = 1
      · subst hf1'
        have hp5 : 5 ≤ p := by
          have h4 : 4 ≤ p := by rw [pow_one] at hq4; exact hq4
          have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hpF.out (by decide)
          omega
        exact hfinish_psl_prime p hp5 (Or.inl ⟨eQ.trans (psl2ZModEquivGaloisField1 p).symm⟩)
      · exact absurd ⟨eS.symm⟩ (hQ_not_odd_psl2_ge2 p f hp2 (by omega))
    · -- PGL(2, p^f), p odd!
      by_cases hf1' : f = 1
      · subst hf1'
        have hp5 : 5 ≤ p := by
          have h4 : 4 ≤ p := by rw [pow_one] at hq4; exact hq4
          have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hpF.out (by decide)
          omega
        exact hfinish_psl_prime p hp5 (Or.inr ⟨eQ.trans (pgl2ZModEquivGaloisField1 p).symm⟩)
      · exact absurd ⟨eS.symm⟩ (hQ_not_odd_psl2_ge2 p f hp2 (by omega))
    · -- S_5 = PGL(2, ZMod 5)!
      obtain ⟨e5⟩ := pgl2_5_mulEquiv_S5 hATLAS
      haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact hfinish_psl_prime 5 (by decide) (Or.inr ⟨eQ.trans e5.symm⟩)
    · -- PSL2FieldExt f (f ≥ 5 prime): socle is PSL(2, 2^f), Q / S ≃* C_f cyclic, M(PSL_2(2^f)) = 1!
      exfalso; subst hp2
      haveI : S.Normal := hAS.1
      have hcard_Q : Nat.card Q = f * Nat.card (PSL(2, GaloisField 2 f)) := by
        rw [Nat.card_congr eQ.toEquiv]
        let eP : PSL2FieldExt f ≃ PSL(2, GaloisField 2 f) × ZMod f :=
          { toFun := fun w => (w.left, Multiplicative.toAdd w.right)
            invFun := fun p => ⟨p.1, Multiplicative.ofAdd p.2⟩
            left_inv := fun _ => SemidirectProduct.ext rfl rfl
            right_inv := fun _ => Prod.ext rfl rfl }
        rw [Nat.card_congr eP, Nat.card_prod, Nat.card_zmod, mul_comm]
      have hS_idx : S.index = f := by
        have h1 := Subgroup.index_mul_card S
        rw [hcard_Q, Nat.card_congr eS.toEquiv] at h1
        exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
      have hQS_cyc : IsCyclic (Q ⧸ S) := isCyclic_of_prime_card (p := f) hS_idx
      obtain ⟨hD_norm, hZ_le_D, hD_perf, hD_le_L, hL_decomp⟩ := hZ_le_commL hQS_cyc
      let L : Subgroup G := S.comap (QuotientGroup.mk' Z)
      let D : Subgroup G := ⁅L, L⁆
      have hD_eq_L : D = L := le_antisymm hD_le_L fun x hx => by
        obtain ⟨d, hd, z, hz, rfl⟩ := hL_decomp x hx; exact D.mul_mem hd (hZ_le_D hz)
      let ZD : Subgroup D := Z.subgroupOf D
      haveI : ZD.Normal := Subgroup.normal_subgroupOf
      have hZD_cent : ZD ≤ Subgroup.center D := fun x hx => Subgroup.mem_center_iff.mpr fun y =>
        Subtype.ext (Subgroup.mem_center_iff.mp (hZ_cent hx) y.1)
      let πD : D →* S := { toFun := fun d => ⟨QuotientGroup.mk d.1, hD_le_L d.2⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
      have hπD_surj : Function.Surjective πD := by
        rintro ⟨s, hs⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
        exact ⟨⟨g, hD_eq_L.symm ▸ hs⟩, Subtype.ext rfl⟩
      have hπD_ker : πD.ker = ZD := by
        ext ⟨d, hd⟩
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, πD,
          MonoidHom.coe_mk, OneHom.coe_mk, OneMemClass.coe_one]
        exact QuotientGroup.eq_one_iff d
      let eDQ : (D ⧸ ZD) ≃* PSL(2, GaloisField 2 f) :=
        ((QuotientGroup.quotientMulEquivOfEq hπD_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective πD hπD_surj)).trans eS
      have hZD_bot := hATLAS.2.2.2.2.1 f (by omega) D ZD hZD_cent hD_perf ⟨eDQ⟩
      exact hZ_ne (eq_bot_iff.mpr fun z hz => Subgroup.mem_bot.mpr
        (congr_arg (fun w : D => w.1) (Subgroup.mem_bot.mp (hZD_bot ▸ (show (⟨z, hZ_le_D hz⟩ : D) ∈ ZD from hz)))))
    · -- M10Group (p = 3, f = 2): noncyclic 3-Sylow!
      subst hp3; subst hf2; exact absurd ⟨eS.symm⟩ (hQ_not_odd_psl2_ge2 3 2 (by decide) (by decide))
  · -- Non-PSL_2 socle: by prop_4_3_non_psl2_proved, Q is PSL_3(3), M_11, or J_1!
    rcases (prop_4_3_non_psl2_proved hATLAS Q S hAS hS_list hS_psl2).mp hQ_R with h33 | hM11 | hJ1
    · exact absurd h33 hQ_not_PSL3_3
    · exact absurd hM11 hQ_not_M11
    · -- J_1: M(J_1) = 1 by hATLAS!
      exfalso; obtain ⟨eQ⟩ := hJ1
      have hQ_simp : IsSimpleGroup Q := eQ.isSimpleGroup_iff.mpr hATLAS.2.2.2.1.1
      have hS_top : S = ⊤ := (hQ_simp.eq_bot_or_eq_top_of_normal S).resolve_left
        (fun hb => hAS.2.2.1 (hb ▸ isSolvable_of_comm))
      have hQS_cyc : IsCyclic (Q ⧸ S) := by
        have : Subsingleton (Q ⧸ S) := by
          rw [hS_top]; exact ⟨fun a b => by
            obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
            obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
            exact QuotientGroup.eq.mpr trivial⟩
        exact isCyclic_of_subsingleton
      obtain ⟨_, hZ_le_D, hD_perf, _, hL_decomp⟩ := hZ_le_commL hQS_cyc
      let L : Subgroup G := S.comap (QuotientGroup.mk' Z)
      let D : Subgroup G := ⁅L, L⁆
      have hD_top : D = ⊤ := eq_top_iff.mpr fun g _ => by
        have hgL : g ∈ L := by change QuotientGroup.mk g ∈ S; rw [hS_top]; trivial
        obtain ⟨d, hd, z, hz, rfl⟩ := hL_decomp g hgL
        exact D.mul_mem hd (hZ_le_D hz)
      have hG_perf : commutator G = ⊤ := by
        rw [eq_top_iff]; intro g _
        have hgD : (⟨g, hD_top.symm ▸ Subgroup.mem_top g⟩ : D) ∈ commutator D := hD_perf.symm ▸ Subgroup.mem_top _
        have hmap : (commutator D).map D.subtype ≤ commutator G :=
          (map_commutator_le_c D.subtype ⊤ ⊤).trans (Subgroup.commutator_mono le_top le_top)
        exact hmap ⟨_, hgD, rfl⟩
      exact hZ_ne (hATLAS.2.2.2.1.2.2.2.2.2.2.2.2 G Z hZ_cent hG_perf ⟨eQ⟩)

set_option maxHeartbeats 1200000 in
/-- **Corollary 5.3** (Cyclic Fitting subgroup; exact signature of
`Rukolaine.Paper.cor_5_3_cyclic_fitting`): if `G` is a nonsolvable Rukolaine group with
cyclic `F(G) ≠ 1`, then `Sol(G) = F(G) ≅ C_2 ≤ Z(G)`. -/
theorem cor_5_3_cyclic_fitting_proved
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem) (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hns : ¬ Group.IsSolvable G) (hR : HasPropertyR G)
    (hFne : fittingSubgroup G ≠ ⊥) (hFcyc : IsCyclic (fittingSubgroup G)) :
    solvableRadical G = fittingSubgroup G ∧
    Nat.card (solvableRadical G) = 2 ∧
    solvableRadical G ≤ Subgroup.center G := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set R := fittingSubgroup G
  set S := solvableRadical G
  have h51 := lem_5_1_rad_basics_12_proved hFT G hns hR
  have hF : HasConditionF G := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
    (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hR) q hq hdvd))
  -- Step 1: R ≤ S, so S ≠ ⊥; by Lemma 5.1(2), R = O_r(G) for a prime r, and r = 2 by Lemma 5.1(1)!
  have hR_nilp : Group.IsNilpotent R := by
    letI : CommGroup R := { (inferInstance : Group R) with mul_comm := (inferInstance : IsMulCommutative R).is_comm.comm }
    exact CommGroup.isNilpotent
  have hR_le_S : R ≤ S := le_solvableRadical inferInstance inferInstance
  have hS_ne : S ≠ ⊥ := fun hb => hFne (le_bot_iff.mp (hb ▸ hR_le_S))
  obtain ⟨r, hr_pr, hR_eq_Or⟩ := h51.2 hS_ne
  have hR_rp : IsPGroup r R := by
    haveI : Fact r.Prime := ⟨hr_pr⟩
    change IsPGroup r (fittingSubgroup G)
    rw [hR_eq_Or]; unfold corePSubgroup
    -- Any sSup of normal r-subgroups is an r-group (each lies in every Sylow r-subgroup)!
    obtain ⟨Pr⟩ := (inferInstance : Nonempty (Sylow r G))
    have hle : sSup {N : Subgroup G | N.Normal ∧ IsPGroup r N} ≤ (Pr : Subgroup G) :=
      sSup_le fun N hN => by haveI : N.Normal := hN.1; exact hN.2.le_sylow_of_normal Pr
    exact Pr.isPGroup'.of_injective ⟨⟨fun x => ⟨x.1, hle x.2⟩, rfl⟩, fun _ _ => rfl⟩
      (fun a b h => Subtype.ext (congr_arg (fun z : Pr => z.1) h))
  have hr2 : r = 2 := by
    by_contra hr_ne2
    haveI : Fact r.Prime := ⟨hr_pr⟩
    obtain ⟨k, hk⟩ := hR_rp.exists_card_eq
    have hk_pos : 1 ≤ k := by
      by_contra h0; push Not at h0
      have : k = 0 := by omega
      rw [this, pow_zero] at hk; exact hFne (Subgroup.card_eq_one.mp hk)
    -- Unique subgroup of order r in cyclic R is characteristic in R ◁ G, hence normal of odd prime order r in G!
    obtain ⟨gR, hgR⟩ := hFcyc.exists_generator
    have hgR_ord : orderOf gR = r ^ k := by rw [orderOf_eq_card_of_forall_mem_zpowers hgR, hk]
    let N : Subgroup G := Subgroup.zpowers (gR.1 ^ (r ^ (k - 1)))
    have hN_card : Nat.card N = r := by
      rw [Nat.card_zpowers, orderOf_pow, Subgroup.orderOf_coe, hgR_ord,
        Nat.gcd_eq_right (Nat.pow_dvd_pow r (by omega : k - 1 ≤ k))]
      have h1 : r ^ k = r ^ (k - 1) * r := by rw [← pow_succ, show k - 1 + 1 = k by omega]
      rw [h1, Nat.mul_div_cancel_left r (pow_pos hr_pr.pos (k - 1))]
    have hN_norm : N.Normal := by
      constructor; intro x hx g
      -- g * x * g⁻¹ ∈ R has order dividing r, hence lies in the unique subgroup of order r in cyclic R, i.e., N!
      have hx_pow : x ^ r = 1 := by
        rcases hx with ⟨t, rfl⟩
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul, ← pow_succ,
          show k - 1 + 1 = k by omega, ← Subgroup.coe_pow, ← hgR_ord, pow_orderOf_eq_one, OneMemClass.coe_one, one_zpow]
      have hxR : x ∈ R := by rcases hx with ⟨t, rfl⟩; exact R.zpow_mem (R.pow_mem gR.2 _) t
      have hgxR : g * x * g⁻¹ ∈ R := (fittingSubgroup_normal G).conj_mem x hxR g
      rcases hgR ⟨g * x * g⁻¹, hgxR⟩ with ⟨m, hm⟩
      dsimp only at hm
      have hgm_r : gR ^ (m * (r : ℤ)) = 1 := by
        rw [zpow_mul, hm, zpow_natCast]; apply Subtype.ext; simp only [Subgroup.coe_pow, OneMemClass.coe_one]
        have hcp : ∀ n : ℕ, (g * x * g⁻¹) ^ n = g * x ^ n * g⁻¹ := fun n => by
          induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, ih]; group
        rw [hcp r, hx_pow]; group
      have hdvd : (r ^ k : ℤ) ∣ m * (r : ℤ) := by
        rw [show ((r : ℤ) ^ k) = (orderOf gR : ℤ) by rw [hgR_ord]; push_cast; rfl]
        exact orderOf_dvd_iff_zpow_eq_one.mpr hgm_r
      have hdvd' : (r ^ (k - 1) : ℤ) ∣ m := by
        rcases hdvd with ⟨s, hs⟩
        have h1 : (r ^ k : ℤ) = (r ^ (k - 1) : ℤ) * (r : ℤ) := by
          rw [← pow_succ, show k - 1 + 1 = k by omega]
        rw [h1] at hs
        have hr0 : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pr.ne_zero
        exact ⟨s, mul_right_cancel₀ hr0 (by linear_combination hs)⟩
      rcases hdvd' with ⟨s, rfl⟩
      refine ⟨s, ?_⟩
      dsimp only
      have hEq := congr_arg Subtype.val hm
      change gR.1 ^ ((r ^ (k - 1) : ℤ) * s) = g * x * g⁻¹ at hEq
      rw [← hEq, zpow_mul, ← zpow_natCast gR.1 (r ^ (k - 1))]; push_cast; rfl
    exact h51.1 N hN_norm r hr_pr hr_ne2 hN_card
  subst hr2
  -- Step 2: Show S = R (C_S(R) ≤ R via derived series of C_S(R)/R, and S/C_S(R) ↪ Aut(R) is a 2-group)!
  have hS_eq_R : S = R := by
    let K : Subgroup G := S ⊓ Subgroup.centralizer (R : Set G)
    have hK_norm : K.Normal := by
      haveI : (Subgroup.centralizer (R : Set G)).Normal := ⟨fun x hx g => by
        rw [Subgroup.mem_centralizer_iff]; intro y hy
        have h1 := Subgroup.mem_centralizer_iff.mp hx (g⁻¹ * y * g) (by
          simpa [mul_assoc] using (fittingSubgroup_normal G).conj_mem' y hy g)
        calc y * (g * x * g⁻¹) = g * ((g⁻¹ * y * g) * x) * g⁻¹ := by group
          _ = g * (x * (g⁻¹ * y * g)) * g⁻¹ := by rw [h1]
          _ = g * x * g⁻¹ * y := by group⟩
      exact Subgroup.normal_inf_normal S (Subgroup.centralizer (R : Set G))
    have hR_le_K : R ≤ K := fun x hx => ⟨hR_le_S hx, Subgroup.mem_centralizer_iff.mpr fun y hy =>
      congr_arg Subtype.val ((IsMulCommutative.is_comm (M := R)).comm ⟨y, hy⟩ ⟨x, hx⟩)⟩
    have hK_le_R : K ≤ R := by
      by_contra hnot
      -- K / R is a nontrivial finite solvable group, so take the last nontrivial term of its derived series!
      let RK : Subgroup K := R.subgroupOf K
      haveI : RK.Normal := Subgroup.normal_subgroupOf
      have hK_solv : Group.IsSolvable K := by
        let emb : K →* S := { toFun := fun x => ⟨x.1, x.2.1⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
        have hS_solv : Group.IsSolvable S := isSolvable_solvableRadical
        let e : K ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict
          ⟨fun a b h => Subtype.ext (congr_arg (fun z : emb.range => z.1.1) h), emb.rangeRestrict_surjective⟩
        exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
      have hKR_solv : Group.IsSolvable (K ⧸ RK) := inferInstance
      have hKR_nt : Nontrivial (K ⧸ RK) := by
        rw [nontrivial_iff]; by_contra h; push Not at h
        apply hnot; intro x hx
        have h1 : (QuotientGroup.mk (⟨x, hx⟩ : K) : K ⧸ RK) = 1 := h _ 1
        exact (QuotientGroup.eq_one_iff (⟨x, hx⟩ : K)).mp h1
      -- Find n such that derivedSeries (K ⧸ RK) n ≠ ⊥ and derivedSeries (K ⧸ RK) (n + 1) = ⊥!
      obtain ⟨m, hm⟩ := hKR_solv.solvable
      have hex_n : ∃ n : ℕ, derivedSeries (K ⧸ RK) n ≠ ⊥ ∧ derivedSeries (K ⧸ RK) (n + 1) = ⊥ := by
        induction m with
        | zero => exfalso; exact hKR_nt.exists_pair_ne.elim fun a ⟨b, hab⟩ => hab (by
            have ha : a = 1 := Subgroup.mem_bot.mp (hm ▸ Subgroup.mem_top a)
            have hb : b = 1 := Subgroup.mem_bot.mp (hm ▸ Subgroup.mem_top b)
            rw [ha, hb])
        | succ m ih =>
          by_cases hmb : derivedSeries (K ⧸ RK) m = ⊥
          · exact ih hmb
          · exact ⟨m, hmb, hm⟩
      obtain ⟨n, hn_ne, hn1_bot⟩ := hex_n
      let A_sub : Subgroup (K ⧸ RK) := derivedSeries (K ⧸ RK) n
      -- Lift A_sub to a normal subgroup M of G strictly containing R, with M' ≤ R ≤ Z(M) => M nilpotent => M ≤ R!
      let M : Subgroup G := (A_sub.comap (QuotientGroup.mk' RK)).map K.subtype
      have hM_norm : M.Normal := by
        constructor; rintro _ ⟨x, hx, rfl⟩ g
        refine ⟨⟨g * x.1 * g⁻¹, hK_norm.conj_mem x.1 x.2 g⟩, ?_, rfl⟩
        -- Conjugation by g induces an automorphism of K ⧸ RK, hence preserves derivedSeries (K ⧸ RK) n!
        let αK : MulAut K :=
          { toFun := fun y => ⟨g * y.1 * g⁻¹, hK_norm.conj_mem y.1 y.2 g⟩
            invFun := fun y => ⟨g⁻¹ * y.1 * g, by simpa [mul_assoc] using hK_norm.conj_mem' y.1 y.2 g⟩
            left_inv := fun _ => Subtype.ext (by group)
            right_inv := fun _ => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
        let αQ : MulAut (K ⧸ RK) := QuotientGroup.congr RK RK αK (by
          ext y; simp only [Subgroup.mem_map]; constructor
          · rintro ⟨z, hz, rfl⟩; exact (fittingSubgroup_normal G).conj_mem z.1 hz g
          · intro hy; refine ⟨αK.symm y, ?_, αK.apply_symm_apply y⟩
            change g⁻¹ * y.1 * g ∈ R
            simpa [mul_assoc] using (fittingSubgroup_normal G).conj_mem' y.1 hy g)
        have hchar : ∀ k : ℕ, (derivedSeries (K ⧸ RK) k).map αQ.toMonoidHom = derivedSeries (K ⧸ RK) k := fun k => by
          induction k with
          | zero =>
            rw [derivedSeries_zero, eq_top_iff]; intro y _; exact ⟨αQ.symm y, trivial, αQ.apply_symm_apply y⟩
          | succ k ih =>
            rw [derivedSeries_succ]
            apply le_antisymm
            · rw [Subgroup.map_le_iff_le_comap]; intro y hy
              have h1 : αQ y ∈ (⁅derivedSeries (K ⧸ RK) k, derivedSeries (K ⧸ RK) k⁆).map αQ.toMonoidHom := ⟨y, hy, rfl⟩
              have h2 := map_commutator_le_c αQ.toMonoidHom (derivedSeries (K ⧸ RK) k) (derivedSeries (K ⧸ RK) k) h1
              rwa [ih] at h2
            · intro y hy
              refine ⟨αQ.symm y, ?_, αQ.apply_symm_apply y⟩
              have ih' : (derivedSeries (K ⧸ RK) k).map αQ.symm.toMonoidHom = derivedSeries (K ⧸ RK) k := by
                ext z; simp only [Subgroup.mem_map]; constructor
                · rintro ⟨w, hw, rfl⟩; have : w ∈ (derivedSeries (K ⧸ RK) k).map αQ.toMonoidHom := ih.symm ▸ hw
                  rcases this with ⟨u, hu, huw⟩
                  rw [← huw]; change αQ.symm (αQ u) ∈ _; rw [αQ.symm_apply_apply]; exact hu
                · intro hz; refine ⟨αQ z, ih ▸ ⟨z, hz, rfl⟩, αQ.symm_apply_apply z⟩
              have h1 : αQ.symm y ∈ (⁅derivedSeries (K ⧸ RK) k, derivedSeries (K ⧸ RK) k⁆).map αQ.symm.toMonoidHom := ⟨y, hy, rfl⟩
              have h2 := map_commutator_le_c αQ.symm.toMonoidHom (derivedSeries (K ⧸ RK) k) (derivedSeries (K ⧸ RK) k) h1
              rwa [ih'] at h2
        change αQ (QuotientGroup.mk x) ∈ derivedSeries (K ⧸ RK) n
        rw [← hchar n]; exact ⟨QuotientGroup.mk x, hx, rfl⟩
      have hM_nilp : Group.IsNilpotent M := by
        -- M' ≤ R ≤ Z(M), so lowerCentralSeries M 2 = ⊥!
        have hM_comm_le_Z : commutator M ≤ Subgroup.center M := by
          change ⁅(⊤ : Subgroup M), ⊤⁆ ≤ _; rw [Subgroup.commutator_le]; rintro ⟨_, ⟨x, hx, rfl⟩⟩ _ ⟨_, ⟨y, hy, rfl⟩⟩ _
          have hxy_R : x.1 * y.1 * x.1⁻¹ * y.1⁻¹ ∈ R := by
            have hq : QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) ∈ derivedSeries (K ⧸ RK) (n + 1) := by
              rw [derivedSeries_succ]
              have hmk : (QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) : K ⧸ RK) = ⁅(QuotientGroup.mk x : K ⧸ RK), QuotientGroup.mk y⁆ := by
                simp [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
              rw [hmk]
              exact Subgroup.commutator_mem_commutator hx hy
            rw [hn1_bot, Subgroup.mem_bot] at hq
            exact (QuotientGroup.eq_one_iff (x * y * x⁻¹ * y⁻¹)).mp hq
          rw [Subgroup.mem_center_iff]; rintro ⟨_, ⟨z, hz, rfl⟩⟩
          apply Subtype.ext
          change z.1 * (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) = (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) * z.1
          exact (Subgroup.mem_centralizer_iff.mp z.2.2 _ hxy_R).symm
        have htop : Group.IsNilpotent (⊤ : Subgroup M) := by
          rw [Subgroup.isNilpotent_iff_lowerCentralSeries]
          refine ⟨2, ?_⟩
          rw [eq_bot_iff]
          change ⁅⁅(⊤ : Subgroup M), (⊤ : Subgroup M)⁆, (⊤ : Subgroup M)⁆ ≤ ⊥
          rw [Subgroup.commutator_le]
          intro a ha b _
          have haZ : a ∈ Subgroup.center M := hM_comm_le_Z ha
          rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
          exact (Subgroup.mem_center_iff.mp haZ b).symm
        exact Group.nilpotent_of_mulEquiv Subgroup.topEquiv
      have hM_le_R : M ≤ R := le_sSup ⟨hM_norm, hM_nilp⟩
      apply hn_ne; rw [eq_bot_iff]; intro y hy
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      have hxM : x.1 ∈ M := ⟨x, hy, rfl⟩
      exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr (hM_le_R hxM))
    -- Now S / K embeds into MulAut R (which is a 2-group since R is a cyclic 2-group!), so S is a 2-group => S ≤ R!
    have hK_eq_R : K = R := le_antisymm hK_le_R hR_le_K
    let conjR : S →* MulAut R :=
      { toFun := fun g =>
          { toFun := fun a => ⟨g.1 * a.1 * g.1⁻¹, (fittingSubgroup_normal G).conj_mem a.1 a.2 g.1⟩
            invFun := fun a => ⟨g.1⁻¹ * a.1 * g.1, by simpa [mul_assoc] using (fittingSubgroup_normal G).conj_mem' a.1 a.2 g.1⟩
            left_inv := fun _ => Subtype.ext (by group)
            right_inv := fun _ => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by change g.1 * (a.1 * b.1) * g.1⁻¹ = (g.1 * a.1 * g.1⁻¹) * (g.1 * b.1 * g.1⁻¹); group) }
        map_one' := by ext a; simp
        map_mul' := fun a b => by ext x; change (a.1 * b.1) * x.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * x.1 * b.1⁻¹) * a.1⁻¹; rw [mul_inv_rev]; simp only [mul_assoc] }
    have hAutR_2 : IsPGroup 2 (MulAut R) := by
      obtain ⟨k, hk⟩ := hR_rp.exists_card_eq
      obtain ⟨gR, hgR⟩ := hFcyc.exists_generator
      have hgR_ord : orderOf gR = 2 ^ k := by rw [orderOf_eq_card_of_forall_mem_zpowers hgR, hk]
      haveI : NeZero (2 ^ k) := ⟨by positivity⟩
      -- MulAut R embeds into (ZMod (2^k))ˣ of cardinality φ(2^k) ∣ 2^k!
      have hex_n : ∀ α : MulAut R, ∃ n : ZMod (2 ^ k), α gR = gR ^ n.val := fun α => by
        rcases hgR (α gR) with ⟨t, ht⟩; dsimp only at ht
        refine ⟨(t : ZMod (2 ^ k)), ?_⟩
        have hnn : 0 ≤ t % (2 ^ k : ℤ) := Int.emod_nonneg t (by positivity)
        have hlt_z : t % (2 ^ k : ℤ) < ((2 ^ k : ℕ) : ℤ) := by
          have := Int.emod_lt_of_pos t (by positivity : (0 : ℤ) < (2 ^ k : ℤ))
          exact_mod_cast this
        have hlt_n : (t % (2 ^ k : ℤ)).toNat < 2 ^ k := (Int.toNat_lt hnn).mpr hlt_z
        have h1 : gR ^ ((t % (2 ^ k : ℤ)).toNat : ℤ) = gR ^ t := by
          rw [Int.toNat_of_nonneg hnn]
          have hdiv := Int.emod_add_mul_ediv t (2 ^ k : ℤ)
          have hgz : gR ^ (2 ^ k : ℤ) = 1 := by exact_mod_cast (hgR_ord ▸ pow_orderOf_eq_one gR)
          conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hgz, one_zpow, mul_one]
        have hval : (t : ZMod (2 ^ k)).val = (t % (2 ^ k : ℤ)).toNat := by
          have hcast : (((t % (2 ^ k : ℤ)).toNat : ℕ) : ZMod (2 ^ k)) = (t : ZMod (2 ^ k)) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
            have hdiv := Int.emod_add_mul_ediv t (2 ^ k : ℤ)
            have h2k : ((2 ^ k : ℕ) : ZMod (2 ^ k)) = 0 := ZMod.natCast_self _
            have h2kz : ((2 ^ k : ℤ) : ZMod (2 ^ k)) = 0 := by exact_mod_cast h2k
            conv_rhs => rw [← hdiv]; rw [Int.cast_add, Int.cast_mul, h2kz, zero_mul, add_zero]
          rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_n]
        rw [hval, ← zpow_natCast, h1, ht]
      let emb : MulAut R →* (ZMod (2 ^ k))ˣ :=
        { toFun := fun α =>
            let a := (hex_n α).choose; let b := (hex_n α.symm).choose
            have hab : a * b = 1 := by
              have h1 : gR ^ (a * b).val = gR ^ (1 : ZMod (2 ^ k)).val := by
                have hpow : gR ^ (a.val * b.val) = gR := by
                  rw [pow_mul, ← (hex_n α).choose_spec, ← map_pow, ← (hex_n α.symm).choose_spec, α.apply_symm_apply]
                have hred : ∀ n : ℕ, gR ^ n = gR ^ (n % 2 ^ k) := fun n => by
                  conv_lhs => rw [← Nat.div_add_mod n (2 ^ k)]
                  rw [pow_add, pow_mul, ← hgR_ord, pow_orderOf_eq_one, one_pow, one_mul]
                rw [ZMod.val_mul, ← hred, hpow]
                by_cases hk0 : k = 0
                · haveI : Subsingleton R := (Nat.card_eq_one_iff_unique.mp (by simpa [hk0] using hk)).1
                  exact Subsingleton.elim _ _
                · haveI : Fact (1 < 2 ^ k) := ⟨Nat.one_lt_pow hk0 (by decide)⟩
                  rw [ZMod.val_one, pow_one]
              have hmod := pow_eq_pow_iff_modEq.mp h1; rw [hgR_ord] at hmod
              rw [Nat.ModEq, Nat.mod_eq_of_lt (a * b).val_lt, Nat.mod_eq_of_lt (1 : ZMod (2 ^ k)).val_lt] at hmod
              exact ZMod.val_injective (2 ^ k) hmod
            ⟨a, b, hab, by rw [mul_comm, hab]⟩
          map_one' := Units.ext (by
            have h1 := (hex_n 1).choose_spec
            have h2 : gR ^ (hex_n 1).choose.val = gR ^ (1 : ZMod (2 ^ k)).val := by
              rw [← h1]; change gR = gR ^ (1 : ZMod (2 ^ k)).val
              by_cases hk0 : k = 0
              · haveI : Subsingleton R := (Nat.card_eq_one_iff_unique.mp (by simpa [hk0] using hk)).1
                exact Subsingleton.elim _ _
              · haveI : Fact (1 < 2 ^ k) := ⟨Nat.one_lt_pow hk0 (by decide)⟩
                rw [ZMod.val_one, pow_one]
            have hmod := pow_eq_pow_iff_modEq.mp h2; rw [hgR_ord] at hmod
            rw [Nat.ModEq, Nat.mod_eq_of_lt (hex_n 1).choose.val_lt, Nat.mod_eq_of_lt (1 : ZMod (2 ^ k)).val_lt] at hmod
            exact ZMod.val_injective (2 ^ k) hmod)
          map_mul' := fun α β => Units.ext (by
            have h1 : gR ^ (hex_n (α * β)).choose.val = gR ^ ((hex_n α).choose * (hex_n β).choose).val := by
              have hred : ∀ n : ℕ, gR ^ n = gR ^ (n % 2 ^ k) := fun n => by
                conv_lhs => rw [← Nat.div_add_mod n (2 ^ k)]
                rw [pow_add, pow_mul, ← hgR_ord, pow_orderOf_eq_one, one_pow, one_mul]
              rw [ZMod.val_mul, ← hred, pow_mul, ← (hex_n α).choose_spec, ← map_pow,
                ← (hex_n β).choose_spec, ← (hex_n (α * β)).choose_spec]; rfl
            have hmod := pow_eq_pow_iff_modEq.mp h1; rw [hgR_ord] at hmod
            rw [Nat.ModEq, Nat.mod_eq_of_lt (hex_n (α * β)).choose.val_lt,
              Nat.mod_eq_of_lt ((hex_n α).choose * (hex_n β).choose).val_lt] at hmod
            exact ZMod.val_injective (2 ^ k) hmod) }
      have hemb_inj : Function.Injective emb := fun α β h => by
        have hval : (hex_n α).choose = (hex_n β).choose := congr_arg Units.val h
        have hg_eq : α gR = β gR := by rw [(hex_n α).choose_spec, (hex_n β).choose_spec, hval]
        ext x; rcases hgR x with ⟨t, rfl⟩; rw [map_zpow, map_zpow, hg_eq]
      have hcard_units : Nat.card (ZMod (2 ^ k))ˣ = 2 ^ (k - 1) ∨ k = 0 := by
        by_cases hk0 : k = 0
        · exact Or.inr hk0
        · left; rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]
          simp
      have hU2 : IsPGroup 2 (ZMod (2 ^ k))ˣ := by
        rcases hcard_units with hc | hk0
        · exact IsPGroup.of_card hc
        · subst hk0; exact IsPGroup.of_card (n := 0) (by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide)
      exact hU2.of_injective emb hemb_inj
    have hS_2grp : IsPGroup 2 S := by
      have hker_card : Nat.card conjR.ker = Nat.card R := by
        have e : conjR.ker ≃ R :=
          { toFun := fun x => ⟨x.1.1, by
              have hxK : x.1.1 ∈ K := ⟨x.1.2, Subgroup.mem_centralizer_iff.mpr fun y hy => by
                have h1 := congr_arg Subtype.val (MulEquiv.congr_fun x.2 ⟨y, hy⟩)
                change x.1.1 * y * x.1.1⁻¹ = y at h1
                calc y * x.1.1 = (x.1.1 * y * x.1.1⁻¹) * x.1.1 := by rw [h1]
                  _ = x.1.1 * y := by group⟩
              exact hK_le_R hxK⟩
            invFun := fun r => ⟨⟨r.1, hR_le_S r.2⟩, by
              ext a
              change r.1 * a.1 * r.1⁻¹ = a.1
              have hc : r.1 * a.1 = a.1 * r.1 := congr_arg Subtype.val ((IsMulCommutative.is_comm (M := R)).comm r a)
              rw [hc]; group⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl }
        exact Nat.card_congr e
      have hprod := Subgroup.card_eq_card_quotient_mul_card_subgroup conjR.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange conjR).toEquiv, hker_card] at hprod
      obtain ⟨a, ha⟩ := (hAutR_2.of_injective conjR.range.subtype Subtype.val_injective).exists_card_eq
      obtain ⟨b, hb⟩ := hR_rp.exists_card_eq
      exact IsPGroup.of_card (n := a + b) (by rw [hprod, ha, hb, pow_add])
    have hS_nilp : Group.IsNilpotent S := hS_2grp.isNilpotent
    exact le_antisymm (le_sSup ⟨solvableRadical_normal G, hS_nilp⟩) hR_le_S
  -- Step 3: Pass to Gbar = G ⧸ R2 (where R2 = {y^2 | y ∈ R} has index 2 in cyclic 2-group R)!
  obtain ⟨kR, hkR⟩ := hR_rp.exists_card_eq
  have hkR_pos : 1 ≤ kR := by
    by_contra h0; push Not at h0
    have : kR = 0 := by omega
    rw [this, pow_zero] at hkR; exact hFne (Subgroup.card_eq_one.mp hkR)
  obtain ⟨gR, hgR⟩ := hFcyc.exists_generator
  have hgR_ord : orderOf gR = 2 ^ kR := by rw [orderOf_eq_card_of_forall_mem_zpowers hgR, hkR]
  let R2 : Subgroup G := Subgroup.zpowers (gR.1 ^ 2)
  have hR2_le_R : R2 ≤ R := Subgroup.zpowers_le.mpr (R.pow_mem gR.2 2)
  have hR2_card : Nat.card R2 = 2 ^ (kR - 1) := by
    rw [Nat.card_zpowers, orderOf_pow, Subgroup.orderOf_coe, hgR_ord,
      Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega : 1 ≤ kR) |> fun h => by simpa using h)]
    have h1 : 2 ^ kR = 2 * 2 ^ (kR - 1) := by rw [← pow_succ', show kR - 1 + 1 = kR by omega]
    rw [h1, Nat.mul_div_cancel_left _ (by decide)]
  have hR2_norm : R2.Normal := by
    constructor; intro x hx g
    have hxR : x ∈ R := hR2_le_R hx
    rcases hx with ⟨t, rfl⟩
    -- (g * gR * g⁻¹) ∈ R, so g * (gR^2)^t * g⁻¹ = ((g * gR * g⁻¹)^t)^2 ∈ R2!
    have hgxR : g * gR.1 * g⁻¹ ∈ R := (fittingSubgroup_normal G).conj_mem gR.1 gR.2 g
    rcases hgR ⟨g * gR.1 * g⁻¹, hgxR⟩ with ⟨m, hm⟩
    have hconj : g * (gR.1 ^ 2) ^ t * g⁻¹ = (gR.1 ^ 2) ^ (m * t) := by
      have h1 : g * gR.1 * g⁻¹ = gR.1 ^ m := (congr_arg Subtype.val hm).symm
      have h2 : g * gR.1 ^ 2 * g⁻¹ = (gR.1 ^ 2) ^ m := by
        calc g * gR.1 ^ 2 * g⁻¹ = (g * gR.1 * g⁻¹) ^ 2 := by rw [sq, sq]; group
          _ = (gR.1 ^ m) ^ 2 := by rw [h1]
          _ = (gR.1 ^ 2) ^ m := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      have hcp : ∀ k : ℤ, g * (gR.1 ^ 2) ^ k * g⁻¹ = (g * gR.1 ^ 2 * g⁻¹) ^ k := fun k => by
        have := map_zpow (MulAut.conj g) (gR.1 ^ 2) k; exact this
      rw [hcp t, h2, ← zpow_mul]
    exact ⟨m * t, hconj.symm⟩
  haveI : R2.Normal := hR2_norm
  let Gbar := G ⧸ R2
  have hGbar_ns : ¬ Group.IsSolvable Gbar := fun hs => hns (by
    have hR2_solv : Group.IsSolvable R2 := isSolvable_of_comm
    exact Group.isSolvable_of_ker_le_range (f := R2.subtype) (g := QuotientGroup.mk' R2) (by
      rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))
  have hGbar_R : HasPropertyR Gbar := lem_2_1_basics_proved.1 R2 hR
  -- Show solvableRadical Gbar = R.map (mk' R2) of order 2 (hence ≠ ⊥ and ≤ Z(Gbar))!
  have hGbar_rad : solvableRadical Gbar = R.map (QuotientGroup.mk' R2) := by
    apply le_antisymm
    · intro y hy; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      let M := (solvableRadical Gbar).comap (QuotientGroup.mk' R2)
      have hM_norm : M.Normal := (inferInstance : (solvableRadical _).Normal).comap (QuotientGroup.mk' R2)
      have hM_solv : Group.IsSolvable M := by
        have hR2_solv : Group.IsSolvable R2 := isSolvable_of_comm
        have hQ_solv : Group.IsSolvable (solvableRadical Gbar) := isSolvable_solvableRadical
        let f : M →* solvableRadical Gbar := { toFun := fun x => ⟨QuotientGroup.mk x.1, x.2⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
        have hf_surj : Function.Surjective f := by rintro ⟨w, hw⟩; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective w; exact ⟨⟨x, hw⟩, Subtype.ext rfl⟩
        have hker_solv : Group.IsSolvable f.ker := by
          let emb : f.ker →* R2 := { toFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff _).mp (congr_arg Subtype.val x.2)⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
          let e : f.ker ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict
            ⟨fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : emb.range => z.1.1) h)), emb.rangeRestrict_surjective⟩
          exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
        have hq_solv : Group.IsSolvable (M ⧸ f.ker) :=
          Group.isSolvable_of_surjective (f := (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).symm.toMonoidHom) (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).symm.surjective
        exact Group.isSolvable_of_ker_le_range (f := f.ker.subtype) (g := QuotientGroup.mk' f.ker) (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
      have hgR : g ∈ R := hS_eq_R ▸ le_solvableRadical hM_norm hM_solv hy
      exact ⟨g, hgR, rfl⟩
    · refine le_solvableRadical ?_ ?_
      · constructor; rintro _ ⟨r, hr, rfl⟩ y; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
        exact ⟨g * r * g⁻¹, (fittingSubgroup_normal G).conj_mem r hr g, by simp [map_mul, map_inv]⟩
      · let fR : R →* R.map (QuotientGroup.mk' R2) :=
          { toFun := fun r => ⟨QuotientGroup.mk r.1, ⟨r.1, r.2, rfl⟩⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
        have hfR_surj : Function.Surjective fR := by rintro ⟨_, r, hr, rfl⟩; exact ⟨⟨r, hr⟩, Subtype.ext rfl⟩
        exact Group.isSolvable_of_surjective (f := fR) hfR_surj
  have hRbar_card : Nat.card (R.map (QuotientGroup.mk' R2)) = 2 := by
    let f : R →* R.map (QuotientGroup.mk' R2) :=
      { toFun := fun r => ⟨QuotientGroup.mk r.1, ⟨r.1, r.2, rfl⟩⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
    have hf_surj : Function.Surjective f := by rintro ⟨_, r, hr, rfl⟩; exact ⟨⟨r, hr⟩, Subtype.ext rfl⟩
    have hf_ker : Nat.card f.ker = 2 ^ (kR - 1) := by
      have e : f.ker ≃ R2 :=
        { toFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff _).mp (congr_arg Subtype.val x.2)⟩
          invFun := fun x => ⟨⟨x.1, hR2_le_R x.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff _).mpr x.2)⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Nat.card_congr e, hR2_card]
    have hprod := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv, hkR, hf_ker] at hprod
    have h1 : 2 ^ kR = 2 * 2 ^ (kR - 1) := by rw [← pow_succ', show kR - 1 + 1 = kR by omega]
    rw [h1] at hprod
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ (kR - 1)) hprod.symm
  have hGbar_rad_ne : solvableRadical Gbar ≠ ⊥ := fun hb => by
    have := congr_arg (fun H : Subgroup Gbar => Nat.card H) hb
    rw [hGbar_rad, hRbar_card, Subgroup.card_bot] at this; omega
  have hGbar_rad_cent : solvableRadical Gbar ≤ Subgroup.center Gbar := by
    intro y hy; rw [Subgroup.mem_center_iff]; intro w
    have hy_in : y ∈ R.map (QuotientGroup.mk' R2) := hGbar_rad ▸ hy
    by_cases hy1 : y = 1
    · rw [hy1, mul_one, one_mul]
    · have hconj_in : w * y * w⁻¹ ∈ R.map (QuotientGroup.mk' R2) :=
        (hGbar_rad ▸ solvableRadical_normal Gbar).conj_mem y hy_in w
      have hconj_ne1 : w * y * w⁻¹ ≠ 1 := fun h => hy1 (by calc y = w⁻¹ * (w * y * w⁻¹) * w := by group
        _ = 1 := by rw [h]; group)
      have hconj_eq : w * y * w⁻¹ = y := by
        let _ : Fintype (R.map (QuotientGroup.mk' R2)) := Fintype.ofFinite _
        have hfc : Fintype.card (R.map (QuotientGroup.mk' R2)) = 2 := by rw [← Nat.card_eq_fintype_card, hRbar_card]
        by_contra hne
        have h3 : ({(1 : R.map (QuotientGroup.mk' R2)), ⟨y, hy_in⟩, ⟨w * y * w⁻¹, hconj_in⟩} : Finset (R.map (QuotientGroup.mk' R2))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Subtype.ext_iff, Ne.symm hne]
          · simp [Subtype.ext_iff, Ne.symm hy1, Ne.symm hconj_ne1]
        have := Finset.card_le_univ ({(1 : R.map (QuotientGroup.mk' R2)), ⟨y, hy_in⟩, ⟨w * y * w⁻¹, hconj_in⟩} : Finset (R.map (QuotientGroup.mk' R2)))
        rw [h3, hfc] at this; omega
      calc w * y = (w * y * w⁻¹) * w := by group
        _ = y * w := by rw [hconj_eq]
  -- Apply prop_5_2_central_radical_proved to Gbar!
  obtain ⟨p, hpF, hp5, hGbar_iso⟩ :=
    (prop_5_2_central_radical_proved hFT hAsch hATLAS Gbar hGbar_ns).1 hGbar_R hGbar_rad_ne hGbar_rad_cent
  -- Extract Dbar ◁ Gbar with Dbar ≃* SL(2, ZMod p) and solvableRadical Gbar ≤ Dbar!
  have hex_Dbar : ∃ (Dbar : Subgroup Gbar) (_ : Dbar.Normal),
      solvableRadical Gbar ≤ Dbar ∧ Nonempty (Dbar ≃* SL(2, ZMod p)) := by
    rcases hGbar_iso with ⟨⟨eSL⟩⟩ | ⟨⟨eTM⟩⟩
    · exact ⟨⊤, inferInstance, le_top, ⟨Subgroup.topEquiv.trans eSL⟩⟩
    · -- TwoMinusPGL2 p contains ιSL(SL(2, ZMod p)) as a normal subgroup of index 2 containing Z = {±1}!
      let F2 := GaloisField p 2
      let ιSL : SL(2, ZMod p) →* TwoMinusPGL2 p :=
        { toFun := fun A => ⟨Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) F2) A,
            ⟨Matrix.SpecialLinearGroup.toGL A, Subgroup.mem_top _, by
              change Matrix.ProjGenLinGroup.mk _ = Matrix.ProjGenLinGroup.mk _
              congr 1; apply Units.ext; ext i j; rfl⟩⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun A B => Subtype.ext (map_mul _ A B) }
      have hι_inj : Function.Injective ιSL := fun A B h => Subtype.ext (by
        ext i j; apply (algebraMap (ZMod p) F2).injective
        exact congr_fun (congr_fun (congr_arg (fun z : TwoMinusPGL2 p => z.1.1) h) i) j)
      have hD_idx2 : ιSL.range.index = 2 := by
        have h1 := Subgroup.index_mul_card ιSL.range
        have hrc : Nat.card ιSL.range = Nat.card (SL(2, ZMod p)) :=
          (Nat.card_congr (MulEquiv.ofBijective ιSL.rangeRestrict
            ⟨fun a b h => hι_inj (congr_arg Subtype.val h), ιSL.rangeRestrict_surjective⟩).toEquiv).symm
        -- |TwoMinusPGL2 p| = 2 * |SL(2, ZMod p)| (same card check via Gbar / Rbar ≃* PGL_2(p) or directly)!
        -- Even simpler: Dbar := commutator Gbar! In TwoMinusPGL2 p, ιSL.range has index 2 and is perfect, so commutator = ιSL.range!
        have hcard_TM : Nat.card (TwoMinusPGL2 p) = 2 * Nat.card (SL(2, ZMod p)) := by
          -- Count via toPGL: TwoMinusPGL2 p →* gl2ToPGL2Sq.range has kernel {±1} of order 2 and image PGL(2, ZMod p)!
          let f : TwoMinusPGL2 p →* Subgroup.map (gl2ToPGL2Sq p) ⊤ :=
            { toFun := fun M => ⟨Matrix.SpecialLinearGroup.toPGL M.1, M.2⟩, map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
          -- Notice TwoMinusPGL2 p has unique involution -1 ∈ ιSL.range, and ιSL.range is normal of index 2!
          have hp_prime : p.Prime := hpF.out
          have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => by have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h); omega
          have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
          let _ : Fintype F2 := Fintype.ofFinite F2
          have hF2_card : Fintype.card F2 = p ^ 2 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
          have hF2_units : Fintype.card F2ˣ = p ^ 2 - 1 := by rw [Fintype.card_units, hF2_card]
          obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := F2ˣ)
          have hord_ζ : orderOf ζ = p ^ 2 - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, hF2_units]
          have hf_surj : Function.Surjective f := by
            rintro ⟨_, ⟨M, -, rfl⟩⟩
            let du : F2ˣ := Units.mk0 (algebraMap (ZMod p) F2 (M.det : ZMod p)) ((map_ne_zero _).mpr M.det.ne_zero)
            obtain ⟨k, hk⟩ := hζ du
            have hpos : ∃ n : ℕ, ζ ^ n = du := by
              have hp2_ge : 25 ≤ p ^ 2 := by nlinarith
              have hpm1_pos : (0 : ℤ) < ((p ^ 2 - 1 : ℕ) : ℤ) := by omega
              refine ⟨(k % ((p ^ 2 - 1 : ℕ) : ℤ)).toNat, ?_⟩
              have h1' : ζ ^ ((k % ((p ^ 2 - 1 : ℕ) : ℤ)).toNat : ℤ) = ζ ^ k := by
                rw [Int.toNat_of_nonneg (Int.emod_nonneg k hpm1_pos.ne')]
                have hdiv := Int.emod_add_mul_ediv k ((p ^ 2 - 1 : ℕ) : ℤ)
                have hgp : ζ ^ ((p ^ 2 - 1 : ℕ) : ℤ) = 1 := by rw [zpow_natCast, ← hord_ζ, pow_orderOf_eq_one]
                conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hgp, one_zpow, mul_one]
              rw [zpow_natCast] at h1'; exact h1'.trans hk
            rcases hpos with ⟨n, hn⟩
            have hdu_pm1 : du ^ (p - 1) = 1 := Units.ext (by
              rw [Units.val_pow_eq_pow_val, Units.val_one]; change (algebraMap (ZMod p) F2 (M.det : ZMod p)) ^ (p - 1) = 1
              rw [← map_pow, ← Units.val_pow_eq_pow_val, ← ZMod.card_units, pow_card_eq_one, Units.val_one, map_one])
            have hdvd : p ^ 2 - 1 ∣ n * (p - 1) := by rw [← hord_ζ]; exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hn, hdu_pm1])
            have hfac : p ^ 2 - 1 = (p + 1) * (p - 1) := by zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]; ring
            have h2dvd : 2 ∣ n := dvd_trans ⟨(p + 1) / 2, by rcases hp_odd with ⟨r, hr⟩; omega⟩
              ((Nat.mul_dvd_mul_iff_right (by omega : 0 < p - 1)).mp (hfac ▸ hdvd))
            rcases h2dvd with ⟨t, rfl⟩
            let w := ζ ^ t
            have hw : w ^ 2 = du := by dsimp only [w]; rw [← pow_mul, mul_comm t 2, hn]
            let A : SL(2, F2) := ⟨(w⁻¹ : F2ˣ).1 • (algebraMap (ZMod p) F2).mapMatrix M.1, by
              rw [Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det]
              have hw2 : (w : F2) ^ 2 = algebraMap (ZMod p) F2 (M.det : ZMod p) := by rw [← Units.val_pow_eq_pow_val, hw]; rfl
              change ((w⁻¹ : F2ˣ) : F2) ^ 2 * algebraMap (ZMod p) F2 (M.det : ZMod p) = 1
              rw [← hw2, Units.val_inv_eq_inv_val, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 w.ne_zero)]⟩
            have hA_pgl : Matrix.SpecialLinearGroup.toPGL A = gl2ToPGL2Sq p M := by
              apply QuotientGroup.eq.mpr; rw [Subgroup.mem_center_iff]; intro X; apply Units.ext; ext r s
              have hval : ((Matrix.SpecialLinearGroup.toGL A)⁻¹ * Units.map (algebraMap (ZMod p) F2).mapMatrix.toMonoidHom M).1 =
                  (w : F2) • (1 : Matrix (Fin 2) (Fin 2) F2) := by
                have hA_inv : (Matrix.SpecialLinearGroup.toGL A)⁻¹.1 = (w : F2) • (algebraMap (ZMod p) F2).mapMatrix (M⁻¹).1 := by
                  have hmul : ((w : F2) • (algebraMap (ZMod p) F2).mapMatrix (M⁻¹).1) * A.1 = 1 := by
                    change ((w : F2) • (algebraMap (ZMod p) F2).mapMatrix (M⁻¹).1) * ((w⁻¹ : F2ˣ).1 • (algebraMap (ZMod p) F2).mapMatrix M.1) = 1
                    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul,
                      ← map_mul, show (M⁻¹).1 * M.1 = 1 from congr_arg Units.val (inv_mul_cancel M), map_one]
                  have h2 := congr_arg (· * (Matrix.SpecialLinearGroup.toGL A)⁻¹.1) hmul
                  rw [Matrix.mul_assoc, show A.1 * (Matrix.SpecialLinearGroup.toGL A)⁻¹.1 = 1 from congr_arg Units.val (mul_inv_cancel _),
                    Matrix.mul_one, Matrix.one_mul] at h2; exact h2.symm
                change (Matrix.SpecialLinearGroup.toGL A)⁻¹.1 * (algebraMap (ZMod p) F2).mapMatrix M.1 = _
                rw [hA_inv, Matrix.smul_mul, ← map_mul, show (M⁻¹).1 * M.1 = 1 from congr_arg Units.val (inv_mul_cancel M), map_one]
              change (X.1 * ((Matrix.SpecialLinearGroup.toGL A)⁻¹ * Units.map (algebraMap (ZMod p) F2).mapMatrix.toMonoidHom M).1) r s =
                (((Matrix.SpecialLinearGroup.toGL A)⁻¹ * Units.map (algebraMap (ZMod p) F2).mapMatrix.toMonoidHom M).1 * X.1) r s
              rw [hval, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
            have hA_mem : A ∈ TwoMinusPGL2 p := by
              change Matrix.SpecialLinearGroup.toPGL A ∈ Subgroup.map (gl2ToPGL2Sq p) ⊤
              rw [hA_pgl]; exact ⟨M, Subgroup.mem_top _, rfl⟩
            exact ⟨⟨A, hA_mem⟩, Subtype.ext hA_pgl⟩
          have hf_ker : Nat.card f.ker = 2 := by
            have hm1_mem : (-1 : SL(2, F2)) ∈ TwoMinusPGL2 p := by
              have : (-1 : SL(2, F2)) = (ιSL (-1)).1 := Subtype.ext (by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [ιSL])
              rw [this]; exact (ιSL (-1)).2
            have hker_eq : f.ker =
                { carrier := {1, ⟨-1, hm1_mem⟩}
                  one_mem' := Or.inl rfl
                  mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [Subtype.ext_iff]
                  inv_mem' := by rintro a (rfl | rfl) <;> simp [Subtype.ext_iff] } := by
              ext M; constructor
              · intro hM
                have hcent := Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff _).mp (congr_arg Subtype.val hM))
                let E01 : Matrix.GeneralLinearGroup (Fin 2) F2 :=
                  ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]],
                    by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
                    by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
                let E10 : Matrix.GeneralLinearGroup (Fin 2) F2 :=
                  ⟨Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![1, 0], ![-1, 1]],
                    by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
                    by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
                have h1' := congr_arg Units.val (hcent E01); have h2' := congr_arg Units.val (hcent E10)
                have h10 : M.1.1 1 0 = 0 := by have := congr_fun (congr_fun h1' 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
                have h01 : M.1.1 0 1 = 0 := by have := congr_fun (congr_fun h2' 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
                have hdiag : M.1.1 0 0 = M.1.1 1 1 := by have := congr_fun (congr_fun h1' 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; exact this.symm
                have hsq : M.1.1 0 0 ^ 2 = 1 := by have hd := M.1.2; rw [Matrix.det_fin_two, h01, h10, ← hdiag] at hd; linear_combination hd
                rcases sq_eq_one_iff.mp hsq with h00 | h00
                · left; apply Subtype.ext; apply Subtype.ext; ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [h01, h10, ← hdiag, h00]
                · right; apply Subtype.ext; apply Subtype.ext; ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [h01, h10, ← hdiag, h00]
              · rintro (rfl | rfl)
                · exact f.ker.one_mem
                · apply Subtype.ext; exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_center_iff.mpr fun X => Units.ext (by simp))
            have hm1_ne : (⟨-1, hm1_mem⟩ : TwoMinusPGL2 p) ≠ 1 := fun h => by
              have h00 := congr_fun (congr_fun (congr_arg (fun z : TwoMinusPGL2 p => z.1.1) h) 0) 0
              simp at h00; exact h2ne0 ((algebraMap (ZMod p) F2).injective (by rw [map_ofNat, map_zero]; linear_combination -h00))
            have h1K : (1 : TwoMinusPGL2 p) ∈ f.ker := hker_eq.symm ▸ Or.inl rfl
            have hm1K : (⟨-1, hm1_mem⟩ : TwoMinusPGL2 p) ∈ f.ker := hker_eq.symm ▸ Or.inr rfl
            let e2 : Fin 2 ≃ f.ker :=
              Equiv.ofBijective (fun i => if i = 0 then ⟨1, h1K⟩ else ⟨⟨-1, hm1_mem⟩, hm1K⟩)
                ⟨fun a b hab => by
                  fin_cases a <;> fin_cases b <;>
                    simp only [Fin.isValue, if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm,
                      ite_true, ite_false] at hab <;>
                    first | rfl | exact absurd (congr_arg Subtype.val hab) hm1_ne | exact absurd (congr_arg Subtype.val hab) hm1_ne.symm,
                 fun ⟨x, hx⟩ => by
                   rw [hker_eq] at hx; rcases hx with rfl | rfl
                   · exact ⟨0, by simp⟩
                   · exact ⟨1, by simp⟩⟩
            rw [← Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_fin]
          have hmap_card : Nat.card (Subgroup.map (gl2ToPGL2Sq p) ⊤) = Nat.card (PGL(2, ZMod p)) := by
            have hker : (gl2ToPGL2Sq p).ker = Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) := by
              ext M; constructor
              · intro hM
                have hcent := Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff _).mp hM)
                rw [Subgroup.mem_center_iff]; intro X; apply Units.ext; ext r s; apply (algebraMap (ZMod p) F2).injective
                let X' : Matrix.GeneralLinearGroup (Fin 2) F2 :=
                  ⟨(algebraMap (ZMod p) F2).mapMatrix X.1, (algebraMap (ZMod p) F2).mapMatrix (X⁻¹).1,
                    by rw [← RingHom.map_mul (algebraMap (ZMod p) F2).mapMatrix, show X.1 * (X⁻¹).1 = 1 from congr_arg Units.val (mul_inv_cancel X), RingHom.map_one],
                    by rw [← RingHom.map_mul (algebraMap (ZMod p) F2).mapMatrix, show (X⁻¹).1 * X.1 = 1 from congr_arg Units.val (inv_mul_cancel X), RingHom.map_one]⟩
                have h1' := congr_fun (congr_fun (congr_arg (Units.val : Matrix.GeneralLinearGroup (Fin 2) F2 → Matrix (Fin 2) (Fin 2) F2) (hcent X')) r) s
                simp only [Units.val_mul] at h1'
                simpa [X', Matrix.mul_apply, Fin.sum_univ_two, RingHom.mapMatrix_apply] using h1'
              · intro hM
                have hcent := Subgroup.mem_center_iff.mp hM
                let E01 : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
                  ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]],
                    by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
                    by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
                let E10 : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
                  ⟨Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![1, 0], ![-1, 1]],
                    by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
                    by ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
                have h1' := congr_arg Units.val (hcent E01); have h2' := congr_arg Units.val (hcent E10)
                have h10 : M.1 1 0 = 0 := by have := congr_fun (congr_fun h1' 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
                have h01 : M.1 0 1 = 0 := by have := congr_fun (congr_fun h2' 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
                have hdiag : M.1 0 0 = M.1 1 1 := by have := congr_fun (congr_fun h1' 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; exact this.symm
                exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_center_iff.mpr fun X => Units.ext (by
                  ext r s; rcases fin2_cases_c r with rfl | rfl <;> rcases fin2_cases_c s with rfl | rfl <;>
                    simp [Matrix.mul_apply, Fin.sum_univ_two, RingHom.mapMatrix_apply, h01, h10, ← hdiag, mul_comm]))
            rw [(MonoidHom.range_eq_map _).symm, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange (gl2ToPGL2Sq p)).toEquiv, hker]; rfl
          have h1' := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
          rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv, hmap_card, hf_ker, mul_comm] at h1'
          rw [h1', Nat.card_congr (pgl2ZModEquivGaloisField1 p).toEquiv, card_PGL2_field (GaloisField p 1), GaloisField.card p 1 (by decide), pow_one, card_SL2_zmod p]
        rw [hrc, hcard_TM] at h1
        exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
      have hι_norm : ιSL.range.Normal := Subgroup.normal_of_index_eq_two hD_idx2
      let Dbar : Subgroup Gbar := ιSL.range.comap eTM.toMonoidHom
      have hDbar_norm : Dbar.Normal := Subgroup.Normal.comap hι_norm eTM.toMonoidHom
      have hrad_le : solvableRadical Gbar ≤ Dbar := by
        intro y hy
        -- Any central involution of TwoMinusPGL2 p is -1 ∈ ιSL.range!
        have hsq : y ^ 2 = 1 := by
          let _ : Fintype (R.map (QuotientGroup.mk' R2)) := Fintype.ofFinite _
          have := pow_card_eq_one (x := (⟨y, hGbar_rad ▸ hy⟩ : R.map (QuotientGroup.mk' R2)))
          rw [Nat.card_eq_fintype_card] at hRbar_card; rw [hRbar_card] at this
          exact congr_arg Subtype.val this
        have hsq' : (eTM y).1 ^ 2 = 1 := by
          have : (eTM y) ^ 2 = 1 := by rw [← map_pow, hsq, map_one]
          exact congr_arg Subtype.val this
        have hchar2 : (2 : F2) ≠ 0 := fun h => by
          have hd := (CharP.cast_eq_zero_iff F2 p 2).mp (by simpa using h)
          have := Nat.le_of_dvd (by decide) hd; omega
        by_cases h1 : (eTM y).1 = 1
        · exact ⟨1, Subtype.ext (by rw [map_one]; exact h1.symm)⟩
        · have hm1 := sl2_unique_involution hchar2 (eTM y).1 hsq' h1
          refine ⟨-1, Subtype.ext ?_⟩
          change (ιSL (-1)).1 = (eTM y).1
          rw [hm1]; apply Subtype.ext; ext i j
          rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;> simp [ιSL]
      let eι : SL(2, ZMod p) ≃* ιSL.range := MulEquiv.ofBijective ιSL.rangeRestrict
        ⟨fun a b h => hι_inj (congr_arg Subtype.val h), ιSL.rangeRestrict_surjective⟩
      let eDbar : Dbar ≃* SL(2, ZMod p) :=
        { toFun := fun x => eι.symm ⟨eTM x.1, x.2⟩
          invFun := fun A => ⟨eTM.symm (ιSL A), by change eTM (eTM.symm (ιSL A)) ∈ ιSL.range; rw [eTM.apply_symm_apply]; exact ⟨A, rfl⟩⟩
          left_inv := fun x => Subtype.ext (by
            dsimp only
            have h := congr_arg Subtype.val (eι.apply_symm_apply ⟨eTM x.1, x.2⟩)
            change ιSL (eι.symm ⟨eTM x.1, x.2⟩) = eTM x.1 at h
            rw [h, eTM.symm_apply_apply])
          right_inv := fun A => by
            dsimp only
            have h : (⟨eTM (eTM.symm (ιSL A)), by change eTM (eTM.symm (ιSL A)) ∈ ιSL.range; rw [eTM.apply_symm_apply]; exact ⟨A, rfl⟩⟩ : ιSL.range) = eι A :=
              Subtype.ext (eTM.apply_symm_apply (ιSL A))
            exact (congr_arg eι.symm h).trans (eι.symm_apply_apply A)
          map_mul' := fun x y => by
            rw [← map_mul eι.symm]; congr 1; apply Subtype.ext; exact map_mul eTM x.1 y.1 }
      exact ⟨Dbar, hDbar_norm, hrad_le, ⟨eDbar⟩⟩
  obtain ⟨Dbar, hDbar_norm, hrad_le_Dbar, ⟨eDbar⟩⟩ := hex_Dbar
  -- Pull back Dbar to L ◁ G: L / R ≃* PSL(2, ZMod p), L' ≤ C_G(R) (since Aut R is abelian),
  -- L' maps onto Dbar (since Dbar ≃* SL(2, ZMod p) is perfect!), so (L' ∩ R) * R2 = R => R ≤ L' (since R2 is unique maximal subgroup of cyclic R)!
  let L : Subgroup G := Dbar.comap (QuotientGroup.mk' R2)
  have hL_norm : L.Normal := Subgroup.Normal.comap hDbar_norm (QuotientGroup.mk' R2)
  have hR_le_L : R ≤ L := fun r hr => hrad_le_Dbar (hGbar_rad.symm ▸ ⟨r, hr, rfl⟩)
  let D : Subgroup G := ⁅L, L⁆
  have hD_le_L : D ≤ L := Subgroup.commutator_le.mpr (fun a ha b hb =>
    L.mul_mem (L.mul_mem (L.mul_mem ha hb) (L.inv_mem ha)) (L.inv_mem hb))
  -- SL(2, ZMod p) is perfect (p ≥ 5): D maps onto Dbar!
  have hSL_perf : commutator (SL(2, ZMod p)) = ⊤ := by
    -- Every ep c and em c is a commutator with diag(g, g⁻¹) (since g^2 - 1 ≠ 0 for p ≥ 5)!
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord_g : orderOf g = p - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hg2_ne1 : (g : ZMod p) ^ 2 ≠ 1 := fun h => by
      have h2 : g ^ 2 = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using h)
      have hd := orderOf_dvd_of_pow_eq_one h2; rw [hord_g] at hd
      have := Nat.le_of_dvd (by decide) hd; omega
    have hdiff_ne : (g : ZMod p) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hg2_ne1
    have hdiff_ne' : ((g : ZMod p)⁻¹) ^ 2 - 1 ≠ 0 := by
      intro h; apply hdiff_ne
      have := congr_arg (· * (g : ZMod p) ^ 2) h
      rw [sub_mul, ← mul_pow, inv_mul_cancel₀ g.ne_zero, one_pow, one_mul, zero_mul] at this
      linear_combination -this
    have hsl_mul : ∀ X Y : SL(2, ZMod p), ((X * Y : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
        (X : Matrix (Fin 2) (Fin 2) (ZMod p)) * (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) := fun _ _ => rfl
    let ep (c : ZMod p) : SL(2, ZMod p) := ⟨Matrix.of ![![1, c], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
    let em (c : ZMod p) : SL(2, ZMod p) := ⟨Matrix.of ![![1, 0], ![c, 1]], by rw [Matrix.det_fin_two]; simp⟩
    let w_sl (u : (ZMod p)ˣ) : SL(2, ZMod p) :=
      ⟨Matrix.of ![![0, (u : ZMod p)], ![-(u : ZMod p)⁻¹, 0]], by
        rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, zero_sub, mul_neg, neg_neg, mul_inv_cancel₀ u.ne_zero]⟩
    let d_sl (u : (ZMod p)ˣ) : SL(2, ZMod p) :=
      ⟨Matrix.diagonal ![(u : ZMod p), (u : ZMod p)⁻¹], by
        rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact mul_inv_cancel₀ u.ne_zero⟩
    let dg : SL(2, ZMod p) := d_sl g
    have hdg_inv : dg⁻¹ = d_sl g⁻¹ :=
      inv_eq_of_mul_eq_one_left (Subtype.ext (by
        rw [hsl_mul, Matrix.SpecialLinearGroup.coe_one]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [dg, d_sl, Units.val_inv_eq_inv_val, inv_inv, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
            mul_zero, zero_mul, add_zero, zero_add, inv_mul_cancel₀ g.ne_zero, mul_inv_cancel₀ g.ne_zero]))
    have hep_comm : ∀ c : ZMod p, ep c ∈ commutator (SL(2, ZMod p)) := fun c => by
      have hinv : (ep (c / ((g : ZMod p) ^ 2 - 1)))⁻¹ = ep (-(c / ((g : ZMod p) ^ 2 - 1))) :=
        inv_eq_of_mul_eq_one_left (Subtype.ext (by
          rw [hsl_mul, Matrix.SpecialLinearGroup.coe_one]; ext i j
          rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
            simp only [ep, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one,
              if_neg Fin.zero_ne_one.symm, ite_true, ite_false, mul_zero, zero_mul, add_zero,
              zero_add, mul_one, one_mul, add_neg_cancel, neg_add_cancel]))
      have heq : ep c = ⁅dg, ep (c / ((g : ZMod p) ^ 2 - 1))⁆ := by
        rw [commutatorElement_def, hdg_inv, hinv]; apply Subtype.ext; simp only [hsl_mul]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [dg, d_sl, ep, Units.val_inv_eq_inv_val, inv_inv, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one,
            if_neg Fin.zero_ne_one.symm, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add,
            mul_one, one_mul] <;>
          (try field_simp [g.ne_zero, hdiff_ne]) <;> ring
      rw [heq]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hem_comm : ∀ c : ZMod p, em c ∈ commutator (SL(2, ZMod p)) := fun c => by
      have hinv : (em (c / (((g : ZMod p)⁻¹) ^ 2 - 1)))⁻¹ = em (-(c / (((g : ZMod p)⁻¹) ^ 2 - 1))) :=
        inv_eq_of_mul_eq_one_left (Subtype.ext (by
          rw [hsl_mul, Matrix.SpecialLinearGroup.coe_one]; ext i j
          rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
            simp only [em, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.of_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one,
              if_neg Fin.zero_ne_one.symm, ite_true, ite_false, mul_zero, zero_mul, add_zero,
              zero_add, mul_one, one_mul, add_neg_cancel, neg_add_cancel]))
      have heq : em c = ⁅dg, em (c / (((g : ZMod p)⁻¹) ^ 2 - 1))⁆ := by
        rw [commutatorElement_def, hdg_inv, hinv]; apply Subtype.ext; simp only [hsl_mul]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [dg, d_sl, em, Units.val_inv_eq_inv_val, inv_inv, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.tail_cons, if_pos rfl, if_neg Fin.zero_ne_one,
            if_neg Fin.zero_ne_one.symm, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add,
            mul_one, one_mul] <;>
          (try field_simp [g.ne_zero, hdiff_ne']) <;> ring
      rw [heq]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hw_comm : ∀ u : (ZMod p)ˣ, w_sl u ∈ commutator (SL(2, ZMod p)) := fun u => by
      have heq : w_sl u = ep (u : ZMod p) * em (-(u : ZMod p)⁻¹) * ep (u : ZMod p) := Subtype.ext (by
        simp only [hsl_mul]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [w_sl, ep, em, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] <;>
          (try field_simp [u.ne_zero]) <;> ring)
      rw [heq]; exact (commutator (SL(2, ZMod p))).mul_mem ((commutator (SL(2, ZMod p))).mul_mem (hep_comm _) (hem_comm _)) (hep_comm _)
    have hd_comm : ∀ u : (ZMod p)ˣ, d_sl u ∈ commutator (SL(2, ZMod p)) := fun u => by
      have heq : d_sl u = w_sl u * w_sl (-1) := Subtype.ext (by
        rw [hsl_mul]; ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [d_sl, w_sl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
            Units.val_neg, Units.val_one, inv_neg, inv_one, neg_neg, mul_zero, zero_mul,
            add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_zero])
      rw [heq]; exact (commutator (SL(2, ZMod p))).mul_mem (hw_comm u) (hw_comm (-1))
    rw [eq_top_iff]; intro A _
    by_cases h10 : A.1 1 0 = 0
    · have h00 : A.1 0 0 ≠ 0 := fun h0 => by have hd := A.2; rw [Matrix.det_fin_two, h0, h10] at hd; simp at hd
      let u := Units.mk0 (A.1 0 0) h00
      have h11 : A.1 1 1 = (u : ZMod p)⁻¹ := by
        have hd := A.2; rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
        apply mul_left_cancel₀ h00
        change A.1 0 0 * A.1 1 1 = A.1 0 0 * (A.1 0 0)⁻¹
        rw [hd, mul_inv_cancel₀ h00]
      have heq : A = ep (A.1 0 1 * A.1 0 0) * d_sl u := Subtype.ext (by
        rw [hsl_mul]; ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [ep, d_sl, u, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
            Units.val_mk0, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, h10, h11] <;>
          (try field_simp [h00]))
      rw [heq]; exact (commutator (SL(2, ZMod p))).mul_mem (hep_comm _) (hd_comm u)
    · let u := (Units.mk0 (-A.1 1 0) (neg_ne_zero.mpr h10))⁻¹
      have heq : A = ep (A.1 0 0 * (A.1 1 0)⁻¹) * d_sl u * w_sl 1 * ep (A.1 1 1 * (A.1 1 0)⁻¹) := Subtype.ext (by
        have hd : (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 * (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 -
            (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 * (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 1 := by
          have := A.2; rwa [Matrix.det_fin_two] at this
        simp only [hsl_mul]; ext i j; rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp only [ep, d_sl, w_sl, u, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            if_pos rfl, if_neg Fin.zero_ne_one, if_neg Fin.zero_ne_one.symm, ite_true, ite_false,
            Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one, inv_one, inv_inv,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
        · field_simp [h10]
        · field_simp [h10]; linear_combination -hd
        · field_simp [h10]
        · field_simp [h10])
      rw [heq]; exact (commutator (SL(2, ZMod p))).mul_mem ((commutator (SL(2, ZMod p))).mul_mem ((commutator (SL(2, ZMod p))).mul_mem (hep_comm _) (hd_comm u)) (hw_comm 1)) (hep_comm _)
  have hD_map_Dbar : D.map (QuotientGroup.mk' R2) = Dbar := by
    apply le_antisymm
    · rintro _ ⟨d, hd, rfl⟩; exact hD_le_L hd
    · intro y hy
      have hy_comm : (⟨y, hy⟩ : Dbar) ∈ commutator Dbar := by
        have : eDbar ⟨y, hy⟩ ∈ commutator (SL(2, ZMod p)) := hSL_perf.symm ▸ Subgroup.mem_top _
        have hmap : (commutator (SL(2, ZMod p))).map eDbar.symm.toMonoidHom ≤ commutator Dbar :=
          (map_commutator_le_c eDbar.symm.toMonoidHom ⊤ ⊤).trans (Subgroup.commutator_mono le_top le_top)
        simpa using hmap ⟨_, this, rfl⟩
      -- Map commutator Dbar into D.map (mk' R2) via closure_induction!
      let πL : L →* Dbar := { toFun := fun x => ⟨QuotientGroup.mk x.1, x.2⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
      have hπL_surj : Function.Surjective πL := by rintro ⟨w, hw⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w; exact ⟨⟨g, hw⟩, Subtype.ext rfl⟩
      have hcomm_map : commutator Dbar ≤ (commutator L).map πL := by
        change ⁅(⊤ : Subgroup Dbar), ⊤⁆ ≤ _; rw [Subgroup.commutator_le]; intro a _ b _
        obtain ⟨a', rfl⟩ := hπL_surj a; obtain ⟨b', rfl⟩ := hπL_surj b
        exact ⟨⁅a', b'⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), by simp [commutatorElement_def, map_mul, map_inv]⟩
      rcases hcomm_map hy_comm with ⟨z, hz, hzy⟩
      have hzD : z.1 ∈ D := by
        have hmap : (commutator L).map L.subtype ≤ D := by
          rw [Subgroup.map_le_iff_le_comap]; change ⁅(⊤ : Subgroup L), ⊤⁆ ≤ _; rw [Subgroup.commutator_le]; intro a _ b _
          exact Subgroup.commutator_mem_commutator a.2 b.2
        exact hmap ⟨z, hz, rfl⟩
      exact ⟨z.1, hzD, congr_arg Subtype.val hzy⟩
  -- Since D.map (mk' R2) = Dbar contains gR mod R2, there exists d ∈ D with d⁻¹ * gR ∈ R2!
  -- Thus gR ∈ D ⊔ R2, hence R = (D ∩ R) ⊔ R2, forcing gR ∈ D (since R2 = ⟨gR^2⟩ is the unique maximal subgroup of cyclic R)!
  have hR_le_D : R ≤ D := by
    have hgR_bar : QuotientGroup.mk gR.1 ∈ D.map (QuotientGroup.mk' R2) :=
      hD_map_Dbar.symm ▸ hR_le_L gR.2
    rcases hgR_bar with ⟨d, hd, hdg⟩
    have hdiff : d⁻¹ * gR.1 ∈ R2 := (QuotientGroup.eq_one_iff _).mp (by
      change (QuotientGroup.mk' R2) (d⁻¹ * gR.1) = 1
      rw [map_mul, map_inv, hdg]; change (QuotientGroup.mk gR.1 : Gbar)⁻¹ * QuotientGroup.mk gR.1 = 1; exact inv_mul_cancel _)
    have hd_R : d ∈ R := by
      have : d = gR.1 * (d⁻¹ * gR.1)⁻¹ := by group
      rw [this]; exact R.mul_mem gR.2 (R.inv_mem (hR2_le_R hdiff))
    -- d = gR^m with m odd (since d⁻¹ * gR ∈ R2 = ⟨gR^2⟩), so gcd(m, 2^kR) = 1 => gR ∈ ⟨d⟩ ≤ D!
    rcases hgR ⟨d, hd_R⟩ with ⟨m, hm⟩
    rcases hdiff with ⟨t, ht⟩; dsimp only at ht
    have hodd : ¬ (2 : ℤ) ∣ m := by
      intro h2m; rcases h2m with ⟨s, rfl⟩
      have h1 : gR.1 ^ (1 : ℤ) = gR.1 ^ (2 * (s + t)) := by
        have hd_eq : d = gR.1 ^ (2 * s) := (congr_arg Subtype.val hm).symm
        have hdiff_eq : d⁻¹ * gR.1 = gR.1 ^ (2 * t) := by
          rw [← ht, ← zpow_natCast gR.1 2, ← zpow_mul]; push_cast; rfl
        calc gR.1 ^ (1 : ℤ) = d * (d⁻¹ * gR.1) := by group
          _ = gR.1 ^ (2 * s) * gR.1 ^ (2 * t) := by rw [hdiff_eq, hd_eq]
          _ = gR.1 ^ (2 * (s + t)) := by rw [← zpow_add]; congr 1; ring
      have hdvd : (2 ^ kR : ℤ) ∣ (2 * (s + t) - 1) := by
        rw [show (2 ^ kR : ℤ) = (orderOf gR : ℤ) by rw [hgR_ord]; push_cast; rfl]
        apply orderOf_dvd_iff_zpow_eq_one.mpr
        apply Subtype.ext; simp only [Subgroup.coe_zpow, OneMemClass.coe_one]
        rw [zpow_sub, ← h1, zpow_one, mul_inv_cancel]
      have h2_dvd : (2 : ℤ) ∣ 2 * (s + t) - 1 := dvd_trans (by
        have h1' : (2 : ℤ) ^ kR = 2 * 2 ^ (kR - 1) := by rw [← pow_succ', show kR - 1 + 1 = kR by omega]
        exact ⟨2 ^ (kR - 1), h1'⟩) hdvd
      rcases h2_dvd with ⟨u, hu⟩; omega
    have hcop : IsCoprime m (2 ^ kR : ℤ) := by
      have h2m : IsCoprime m 2 := by
        rcases Int.emod_two_eq_zero_or_one m with h0 | h1
        · exfalso; exact hodd (Int.dvd_of_emod_eq_zero h0)
        · exact ⟨1, -(m / 2), by have := Int.emod_add_mul_ediv m 2; omega⟩
      exact h2m.pow_right
    rcases hcop with ⟨u, v, huv⟩
    have hgR_inD : gR.1 ∈ D := by
      have h1 : gR.1 = d ^ u := by
        have hd_eq : d = gR.1 ^ m := (congr_arg Subtype.val hm).symm
        have hgz : gR.1 ^ (2 ^ kR : ℤ) = 1 := by
          have hnat : gR.1 ^ (2 ^ kR : ℕ) = 1 := by
            have := congr_arg Subtype.val (hgR_ord ▸ pow_orderOf_eq_one gR)
            simpa using this
          exact_mod_cast hnat
        calc gR.1 = gR.1 ^ (u * m + v * (2 ^ kR : ℤ)) := by rw [huv, zpow_one]
          _ = (gR.1 ^ m) ^ u * (gR.1 ^ (2 ^ kR : ℤ)) ^ v := by rw [zpow_add, mul_comm u m, zpow_mul, mul_comm v, zpow_mul]
          _ = d ^ u := by rw [hd_eq, hgz, one_zpow, mul_one]
      rw [h1]; exact D.zpow_mem hd u
    intro r hr; rcases hgR ⟨r, hr⟩ with ⟨s, hs⟩
    have : r = gR.1 ^ s := (congr_arg Subtype.val hs).symm
    rw [this]; exact D.zpow_mem hgR_inD s
  -- Now D = L (since D.map (mk' R2) = Dbar and R2 ≤ R ≤ D!), D is perfect (L = D, wait: D ≤ C_G(R) since Aut(R) is abelian!),
  -- and D ⧸ R ≃* Dbar ⧸ Rbar ≃* PSL(2, ZMod p)!
  have hD_eq_L : D = L := le_antisymm hD_le_L fun x hx => by
    have hxbar : QuotientGroup.mk x ∈ D.map (QuotientGroup.mk' R2) := hD_map_Dbar.symm ▸ hx
    rcases hxbar with ⟨d, hd, hdx⟩
    have hdiff : d⁻¹ * x ∈ R2 := (QuotientGroup.eq_one_iff _).mp (by
      change (QuotientGroup.mk' R2) (d⁻¹ * x) = 1
      rw [map_mul, map_inv, hdx]; change (QuotientGroup.mk x : Gbar)⁻¹ * QuotientGroup.mk x = 1; exact inv_mul_cancel _)
    have : x = d * (d⁻¹ * x) := by group
    rw [this]; exact D.mul_mem hd (hR_le_D (hR2_le_R hdiff))
  have hD_perf : commutator D = ⊤ := by
    rw [eq_top_iff]; rintro ⟨d, hd⟩ _
    have hd' : d ∈ ⁅D, D⁆ := by rwa [hD_eq_L]
    have hmap : ⁅D, D⁆ ≤ (commutator D).map D.subtype := by
      rw [Subgroup.commutator_le]; intro a ha b hb
      exact ⟨⁅⟨a, ha⟩, ⟨b, hb⟩⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
    rcases hmap hd' with ⟨x, hx, hxd⟩
    have : (⟨d, hd⟩ : D) = x := Subtype.ext hxd.symm
    rwa [this]
  -- D = ⁅L, L⁆ centralizes R (because Aut(R) is abelian since R is cyclic)!
  have hR_cent_D : R.subgroupOf D ≤ Subgroup.center D := by
    have hAutR_ab : IsMulCommutative (MulAut R) := isMulCommutative_mulAut_of_isCyclic
    let conjR_L : L →* MulAut R :=
      { toFun := fun g =>
          { toFun := fun a => ⟨g.1 * a.1 * g.1⁻¹, (fittingSubgroup_normal G).conj_mem a.1 a.2 g.1⟩
            invFun := fun a => ⟨g.1⁻¹ * a.1 * g.1, by simpa [mul_assoc] using (fittingSubgroup_normal G).conj_mem' a.1 a.2 g.1⟩
            left_inv := fun _ => Subtype.ext (by group)
            right_inv := fun _ => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by change g.1 * (a.1 * b.1) * g.1⁻¹ = (g.1 * a.1 * g.1⁻¹) * (g.1 * b.1 * g.1⁻¹); group) }
        map_one' := by ext a; simp
        map_mul' := fun a b => by ext x; change (a.1 * b.1) * x.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * x.1 * b.1⁻¹) * a.1⁻¹; rw [mul_inv_rev]; simp only [mul_assoc] }
    have hcomm_ker : commutator L ≤ conjR_L.ker := by
      letI : CommGroup (MulAut R) := { (inferInstance : Group (MulAut R)) with mul_comm := hAutR_ab.is_comm.comm }
      exact Abelianization.commutator_subset_ker conjR_L
    intro x hx; rw [Subgroup.mem_center_iff]; intro y
    have hy_inL : (⟨y.1, hD_le_L y.2⟩ : L) ∈ commutator L := by
      have : y.1 ∈ ⁅L, L⁆ := y.2
      have hmap : ⁅L, L⁆ ≤ (commutator L).map L.subtype := by
        rw [Subgroup.commutator_le]; intro a ha b hb
        exact ⟨⁅⟨a, ha⟩, ⟨b, hb⟩⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
      rcases hmap this with ⟨z, hz, hzy⟩
      have : (⟨y.1, hD_le_L y.2⟩ : L) = z := Subtype.ext hzy.symm
      rwa [this]
    have h1 := congr_arg Subtype.val (MulEquiv.congr_fun (hcomm_ker hy_inL) ⟨x.1, hx⟩)
    change y.1 * x.1 * y.1⁻¹ = x.1 at h1
    apply Subtype.ext; change y.1 * x.1 = x.1 * y.1
    calc y.1 * x.1 = (y.1 * x.1 * y.1⁻¹) * y.1 := by group
      _ = x.1 * y.1 := by rw [h1]
  -- Build D ⧸ (R.subgroupOf D) ≃* PSL(2, ZMod p)!
  let RD : Subgroup D := R.subgroupOf D
  haveI : RD.Normal := Subgroup.normal_subgroupOf
  let φD : D →* PSL(2, ZMod p) :=
    (QuotientGroup.mk' (Subgroup.center (SL(2, ZMod p)))).comp
      (eDbar.toMonoidHom.comp
        { toFun := fun d => ⟨QuotientGroup.mk d.1, hD_le_L d.2⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl })
  have hφD_surj : Function.Surjective φD := by
    intro y
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (eDbar.symm A).1
    have hgD : g ∈ D := hD_eq_L.symm ▸ (by change QuotientGroup.mk g ∈ Dbar; rw [hg]; exact (eDbar.symm A).2)
    refine ⟨⟨g, hgD⟩, ?_⟩
    change QuotientGroup.mk (eDbar ⟨QuotientGroup.mk g, _⟩) = QuotientGroup.mk A
    have h1 : (⟨QuotientGroup.mk g, hD_le_L hgD⟩ : Dbar) = eDbar.symm A := Subtype.ext hg
    rw [h1, eDbar.apply_symm_apply]
  have hφD_ker : φD.ker = RD := by
    ext d; constructor
    · intro hd
      have hcent := (QuotientGroup.eq_one_iff _).mp hd
      have hsq : eDbar ⟨QuotientGroup.mk d.1, hD_le_L d.2⟩ ^ 2 = 1 := by
        set M := eDbar ⟨QuotientGroup.mk d.1, hD_le_L d.2⟩
        have hcentM : M ∈ Subgroup.center (SL(2, ZMod p)) := hcent
        have hcomm := Subgroup.mem_center_iff.mp hcentM
        let E01 : SL(2, ZMod p) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
        let E10 : SL(2, ZMod p) := ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; simp⟩
        have h1 : E01.1 * M.1 = M.1 * E01.1 := by simpa only [sl2_val_mul_c] using congr_arg Subtype.val (hcomm E01)
        have h2 : E10.1 * M.1 = M.1 * E10.1 := by simpa only [sl2_val_mul_c] using congr_arg Subtype.val (hcomm E10)
        have h10 : M.1 1 0 = 0 := by have := congr_fun (congr_fun h1 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
        have h01 : M.1 0 1 = 0 := by have := congr_fun (congr_fun h2 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
        have hdiag : M.1 0 0 = M.1 1 1 := by have := congr_fun (congr_fun h1 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; exact this.symm
        have hsq' : M.1 0 0 ^ 2 = 1 := by have hd' := M.2; rw [Matrix.det_fin_two, h01, h10, ← hdiag] at hd'; linear_combination hd'
        rw [sq]; apply Subtype.ext; simp only [sl2_val_mul_c]; ext i j
        rcases fin2_cases_c i with rfl | rfl <;> rcases fin2_cases_c j with rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, ← hdiag, ← sq, hsq']
      have hsq_bar : (⟨QuotientGroup.mk d.1, hD_le_L d.2⟩ : Dbar) ^ 2 = 1 :=
        eDbar.injective (by rw [map_pow, hsq, map_one])
      -- Wait: in SL(2, ZMod p), the unique involution is -1, and solvableRadical Gbar has order 2 inside Dbar,
      -- so the unique involution of Dbar IS the generator of solvableRadical Gbar = R.map (mk' R2)!
      have hbar_in_rad : (QuotientGroup.mk d.1 : Gbar) ∈ R.map (QuotientGroup.mk' R2) := by
        by_cases h1 : (QuotientGroup.mk d.1 : Gbar) = 1
        · rw [h1]; exact Subgroup.one_mem _
        · have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => by have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h); omega
          -- Pick the nonidentity element of R.map (mk' R2) ≤ Dbar!
          have hex_r : ∃ r0 : Gbar, r0 ∈ R.map (QuotientGroup.mk' R2) ∧ r0 ≠ 1 := by
            by_contra hall; push Not at hall
            have hb : R.map (QuotientGroup.mk' R2) = ⊥ := eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hall x hx)
            rw [hb, Subgroup.card_bot] at hRbar_card; omega
          obtain ⟨r0, hr0_in, hr0_ne⟩ := hex_r
          have hr0_Dbar : r0 ∈ Dbar := hrad_le_Dbar (hGbar_rad.symm ▸ hr0_in)
          have hr0_sq : (⟨r0, hr0_Dbar⟩ : Dbar) ^ 2 = 1 := Subtype.ext (by
            let _ : Fintype (R.map (QuotientGroup.mk' R2)) := Fintype.ofFinite _
            have := pow_card_eq_one (x := (⟨r0, hr0_in⟩ : R.map (QuotientGroup.mk' R2)))
            rw [Nat.card_eq_fintype_card] at hRbar_card; rw [hRbar_card] at this
            exact congr_arg (fun z : R.map (QuotientGroup.mk' R2) => z.1) this)
          have heq1 : eDbar ⟨QuotientGroup.mk d.1, hD_le_L d.2⟩ = -1 :=
            sl2_unique_involution h2ne0 _ hsq (fun h => h1 (congr_arg Subtype.val (eDbar.injective (h.trans (map_one eDbar).symm))))
          have heq2 : eDbar ⟨r0, hr0_Dbar⟩ = -1 :=
            sl2_unique_involution h2ne0 _ (by rw [← map_pow, hr0_sq, map_one])
              (fun h => hr0_ne (congr_arg Subtype.val (eDbar.injective (h.trans (map_one eDbar).symm))))
          have heq : (QuotientGroup.mk d.1 : Gbar) = r0 := congr_arg Subtype.val (eDbar.injective (heq1.trans heq2.symm))
          exact heq.symm ▸ hr0_in
      rcases hbar_in_rad with ⟨r, hr, hrd⟩
      have hdiff : r⁻¹ * d.1 ∈ R2 := (QuotientGroup.eq_one_iff _).mp (by
        change (QuotientGroup.mk' R2) (r⁻¹ * d.1) = 1
        rw [map_mul, map_inv, hrd]; change (QuotientGroup.mk d.1 : Gbar)⁻¹ * QuotientGroup.mk d.1 = 1; exact inv_mul_cancel _)
      have : d.1 = r * (r⁻¹ * d.1) := by group
      change d.1 ∈ R; rw [this]; exact R.mul_mem hr (hR2_le_R hdiff)
    · intro hd
      have hbar_in : (QuotientGroup.mk d.1 : Gbar) ∈ solvableRadical Gbar := hGbar_rad.symm ▸ ⟨d.1, hd, rfl⟩
      have hcent_bar : (⟨QuotientGroup.mk d.1, hD_le_L d.2⟩ : Dbar) ∈ Subgroup.center Dbar :=
        Subgroup.mem_center_iff.mpr fun y => Subtype.ext (Subgroup.mem_center_iff.mp (hGbar_rad_cent hbar_in) y.1)
      have hcent_SL : eDbar ⟨QuotientGroup.mk d.1, hD_le_L d.2⟩ ∈ Subgroup.center (SL(2, ZMod p)) :=
        Subgroup.mem_center_iff.mpr fun A => by
          have := congr_arg eDbar (Subgroup.mem_center_iff.mp hcent_bar (eDbar.symm A))
          simpa [map_mul] using this
      exact (QuotientGroup.eq_one_iff _).mpr hcent_SL
  -- Apply perfect_central_cover_PSL2_prime to D with RD ≃ R!
  have hRD_2 : IsPGroup 2 RD := hR_rp.of_injective ⟨⟨fun x => ⟨x.1.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩
    (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : R => z.1) h)))
  have hRD_cyc : IsCyclic RD := isCyclic_of_injective_hom_c hFcyc
    ⟨⟨fun x => ⟨x.1.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩ (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : R => z.1) h)))
  have hRD_ne : RD ≠ ⊥ := fun hb => hFne (eq_bot_iff.mpr fun r hr => Subgroup.mem_bot.mpr
    (congr_arg (fun z : D => z.1) (Subgroup.mem_bot.mp (hb ▸ (show (⟨r, hR_le_D hr⟩ : D) ∈ RD from hr)))))
  let eDR : (D ⧸ RD) ≃* PSL(2, ZMod p) :=
    (QuotientGroup.quotientMulEquivOfEq hφD_ker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective φD hφD_surj)
  obtain ⟨hRD_card2, _⟩ := perfect_central_cover_PSL2_prime p hp5 D hD_perf RD hR_cent_D hRD_2 hRD_ne eDR
  have hR_card2 : Nat.card R = 2 := by
    have e : RD ≃ R := { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun r => ⟨⟨r.1, hR_le_D r.2⟩, r.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Nat.card_congr e, hRD_card2]
  have hR_cent_G : R ≤ Subgroup.center G := by
    intro r hr; rw [Subgroup.mem_center_iff]; intro g
    by_cases hr1 : r = 1
    · rw [hr1, mul_one, one_mul]
    · have hconj : g * r * g⁻¹ ∈ R := (fittingSubgroup_normal G).conj_mem r hr g
      have hconj_ne : g * r * g⁻¹ ≠ 1 := fun h => hr1 (by calc r = g⁻¹ * (g * r * g⁻¹) * g := by group
        _ = 1 := by rw [h]; group)
      have hconj_eq : g * r * g⁻¹ = r := by
        let _ : Fintype R := Fintype.ofFinite R
        have hfc : Fintype.card R = 2 := by rw [← Nat.card_eq_fintype_card, hR_card2]
        by_contra hne
        have h3 : ({(1 : R), ⟨r, hr⟩, ⟨g * r * g⁻¹, hconj⟩} : Finset R).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Subtype.ext_iff, Ne.symm hne]
          · simp [Subtype.ext_iff, Ne.symm hr1, Ne.symm hconj_ne]
        have := Finset.card_le_univ ({(1 : R), ⟨r, hr⟩, ⟨g * r * g⁻¹, hconj⟩} : Finset R)
        rw [h3, hfc] at this; omega
      calc g * r = (g * r * g⁻¹) * g := by group
        _ = r * g := by rw [hconj_eq]
  exact ⟨hS_eq_R, hS_eq_R ▸ hR_card2, hS_eq_R ▸ hR_cent_G⟩

end Section5CentralHelpers

end Rukolaine.Proofs
