/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Defs.ExternalHypotheses
public import Rukolaine.Proofs.CentralizerInertia
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.ThinAndRadicalBasics
public import Rukolaine.Proofs.SL2Sufficiency
public import Rukolaine.Proofs.PSL2AutBridge
public import Rukolaine.Proofs.Prop42And43Main

/-!
# Section 5.2: Standalone Odd-Characteristic Almost-Simple Faithful Module Obstruction (Lemma 5.5)

This module proves `lem_5_5_odd_as_module_proved`: there is no finite Rukolaine group `G`
with a minimal normal elementary abelian `r`-subgroup `V` (`r` odd, `dim V ≥ 2`) such that
`H = G ⧸ V` is almost simple, `r ∣ |H|`, and `C_G(V) = V`.
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical BigOperators

namespace Rukolaine.Proofs

section OddModuleHelpers

private lemma isSolvable_of_comm_om {G : Type*} [Group G] [IsMulCommutative G] : Group.IsSolvable G := by
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  exact inferInstance

private lemma fin2_cases_om (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases_om (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma isCyclic_of_injective_hom_om {G1 G2 : Type*} [Group G1] [Group G2]
    (hG2 : IsCyclic G2) (f : G1 →* G2) (hf : Function.Injective f) : IsCyclic G1 := by
  haveI : IsCyclic G2 := hG2
  haveI : IsCyclic f.range := inferInstance
  let e : G1 ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf (congr_arg (Subtype.val : f.range → G2) h), f.rangeRestrict_surjective⟩
  exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective

/-- Any `2`-subgroup `E ≤ G ⧸ V` where `V ◁ G` is an `r`-group (`r` odd) lifts isomorphically
to a subgroup of `G` (5-line Sylow `2`-subgroup proof, no Schur–Zassenhaus needed). -/
lemma lift_2subgroup_across_odd_pgroup {G : Type*} [Group G] [Finite G]
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (V : Subgroup G) [V.Normal] (hVp : IsPGroup r V)
    (E : Subgroup (G ⧸ V)) (hE2 : IsPGroup 2 E) :
    ∃ (L : Subgroup G) (eL : L ≃* E), ∀ x : L, (eL x).1 = QuotientGroup.mk x.1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact r.Prime := ⟨hr⟩
  let M : Subgroup G := E.comap (QuotientGroup.mk' V)
  obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 M))
  let f : P2 →* E :=
    { toFun := fun x => ⟨QuotientGroup.mk x.1.1, x.1.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]; intro x hx
    have hxV : x.1.1 ∈ V := (QuotientGroup.eq_one_iff _).mp (congr_arg Subtype.val hx)
    obtain ⟨a, ha⟩ := P2.isPGroup'.exists_orderOf_eq_pow x
    obtain ⟨b, hb⟩ := hVp.exists_orderOf_eq_pow ⟨x.1.1, hxV⟩
    rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe] at ha
    rw [← Subgroup.orderOf_coe] at hb
    have hcop : Nat.Coprime (2 ^ a) (r ^ b) := ((Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm).pow a b
    have h1 : orderOf x.1.1 = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (ha ▸ dvd_rfl) (hb ▸ dvd_rfl))
    exact Subtype.ext (Subtype.ext (orderOf_eq_one_iff.mp h1))
  have hM_card : Nat.card M = Nat.card E * Nat.card V := by
    let πM : M →* E := { toFun := fun x => ⟨QuotientGroup.mk x.1, x.2⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
    have hsurj : Function.Surjective πM := by
      rintro ⟨y, hy⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y; exact ⟨⟨g, hy⟩, Subtype.ext rfl⟩
    have hker : Nat.card πM.ker = Nat.card V := Nat.card_congr
      { toFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff _).mp (congr_arg Subtype.val x.2)⟩
        invFun := fun v => ⟨⟨v.1, by change QuotientGroup.mk v.1 ∈ E; rw [(QuotientGroup.eq_one_iff v.1).mpr v.2]; exact E.one_mem⟩,
          Subtype.ext ((QuotientGroup.eq_one_iff v.1).mpr v.2)⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup πM.ker
    rwa [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πM hsurj).toEquiv, hker] at h1
  have hP2_card : Nat.card P2 = Nat.card E := by
    rw [P2.card_eq_multiplicity]
    obtain ⟨a, ha⟩ := hE2.exists_card_eq
    obtain ⟨b, hb⟩ := hVp.exists_card_eq
    rw [hM_card, ha, hb, Nat.factorization_mul (by positivity) (pow_ne_zero b hr.ne_zero), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.Prime.factorization_pow hr, Finsupp.single_apply, if_neg hr2, add_zero]
  let _ : Fintype P2 := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite _
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hP2_card]⟩
  let L : Subgroup G := (P2 : Subgroup M).map M.subtype
  let eLP : L ≃* P2 := ((P2 : Subgroup M).equivMapOfInjective M.subtype Subtype.val_injective).symm
  refine ⟨L, eLP.trans (MulEquiv.ofBijective f hf_bij), fun x => ?_⟩
  rcases x with ⟨g, ⟨m, hm, rfl⟩⟩
  change QuotientGroup.mk (eLP ⟨m.1, ⟨m, hm, rfl⟩⟩).1.1 = QuotientGroup.mk m.1
  have h1 : (eLP ⟨m.1, ⟨m, hm, rfl⟩⟩).1 = m := by
    have h0 : eLP.symm ⟨m, hm⟩ = ⟨m.1, ⟨m, hm, rfl⟩⟩ := rfl
    rw [← h0, eLP.apply_symm_apply]
  rw [h1]

/-- Any faithful representation `Q_8 ↪ SL(3, ZMod r)` (`r` odd prime) fixes a nonzero vector in `𝔽_r^3`. -/
lemma q8_in_sl3_fixes_nonzero (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2)
    (φ : QuaternionGroup 2 →* SL(3, ZMod r)) (hφ_inj : Function.Injective φ) :
    ∃ v : Fin 3 → ZMod r, v ≠ 0 ∧ ∀ q : QuaternionGroup 2, (φ q).1.mulVec v = v := by
  have hr : r.Prime := Fact.out
  have h2ne : (2 : ZMod r) ≠ 0 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 r).mp h))
  let qi : QuaternionGroup 2 := QuaternionGroup.a 1
  let qj : QuaternionGroup 2 := QuaternionGroup.xa 0
  let qz : QuaternionGroup 2 := QuaternionGroup.a 2
  have hqz_sq : qz ^ 2 = 1 := by decide
  have hqz_ne1 : qz ≠ 1 := by decide
  have hqi_sq : qi ^ 2 = qz := by decide
  have hqj_sq : qj ^ 2 = qz := by decide
  have hqz_comm : ∀ q : QuaternionGroup 2, q * qz = qz * q := by decide
  have hqj_qi : qj * qi * qj⁻¹ = qi * qz := by decide
  have hqi_qj : qi * qj * qi⁻¹ = qj * qz := by decide
  set Z := (φ qz).1
  set I := (φ qi).1
  set J := (φ qj).1
  have hZ2 : Z * Z = 1 := by
    have : φ qz * φ qz = 1 := by rw [← map_mul, ← sq, hqz_sq, map_one]
    exact congr_arg Subtype.val this
  have hZ_ne1 : Z ≠ 1 := fun h => hqz_ne1 (hφ_inj (Subtype.ext h |>.trans (map_one φ).symm))
  -- Decompose V = V_+ ⊕ V_- under involution Z ∈ SL(3, ZMod r)!
  let Vpos : Submodule (ZMod r) (Fin 3 → ZMod r) := LinearMap.ker (Matrix.mulVecLin (Z - 1))
  let Vneg : Submodule (ZMod r) (Fin 3 → ZMod r) := LinearMap.ker (Matrix.mulVecLin (Z + 1))
  have hcompl : IsCompl Vpos Vneg := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]; intro v ⟨hp, hn⟩
      change (Z - 1).mulVec v = 0 at hp; change (Z + 1).mulVec v = 0 at hn
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hp
      rw [Matrix.add_mulVec, Matrix.one_mulVec] at hn
      rw [hp, ← two_smul (ZMod r)] at hn
      exact (smul_eq_zero.mp hn).resolve_left h2ne
    · rw [codisjoint_iff, eq_top_iff]; intro v _
      rw [Submodule.mem_sup]
      refine ⟨(2 : ZMod r)⁻¹ • (v + Z.mulVec v), ?_, (2 : ZMod r)⁻¹ • (v - Z.mulVec v), ?_, ?_⟩
      · change (Z - 1).mulVec _ = 0
        rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, hZ2, Matrix.one_mulVec]
        simp [add_comm]
      · change (Z + 1).mulVec _ = 0
        rw [Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hZ2, Matrix.one_mulVec]
        simp [sub_eq_add_neg, add_comm, add_left_comm]
      · rw [← smul_add]; ext k; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [h2ne]; ring
  have hsum_dim : Module.finrank (ZMod r) Vpos + Module.finrank (ZMod r) Vneg = 3 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    have h3 : Module.finrank (ZMod r) (Fin 3 → ZMod r) = 3 := Module.finrank_fin_fun (ZMod r)
    omega
  -- det Z = 1 = (-1)^(dim Vneg), and Z ≠ 1 ⇒ dim Vneg ≥ 1, so dim Vneg = 2 and dim Vpos = 1!
  have hdet_neg : (-1 : ZMod r) ^ Module.finrank (ZMod r) Vneg = 1 := by
    let b1 := Module.finBasis (ZMod r) Vpos
    let b2 := Module.finBasis (ZMod r) Vneg
    let b := (b1.prod b2).map (Submodule.prodEquivOfIsCompl Vpos Vneg hcompl)
    have hM : LinearMap.toMatrix b b (Matrix.mulVecLin Z) =
        Matrix.diagonal (Sum.elim (fun _ => (1 : ZMod r)) (fun _ => (-1 : ZMod r))) := by
      ext i j; rw [LinearMap.toMatrix_apply]
      cases j with
      | inl j1 =>
        have hbj : b (Sum.inl j1) = (b1 j1).1 := by
          dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
          simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]; exact add_zero _
        have hZv : Z.mulVec (b (Sum.inl j1)) = b (Sum.inl j1) := by
          rw [hbj]; have h1 : (Z - 1).mulVec (b1 j1).1 = 0 := (b1 j1).2
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1; exact h1
        change (b.repr (Z.mulVec (b (Sum.inl j1)))) i = _
        rw [hZv, b.repr_self]
        cases i with
        | inl i1 =>
          by_cases hij : i1 = j1
          · subst hij; simp [Matrix.diagonal_apply, Finsupp.single_apply]
          · simp [Matrix.diagonal_apply, Finsupp.single_apply, hij, Ne.symm hij]
        | inr i2 => simp [Matrix.diagonal_apply, Finsupp.single_apply]
      | inr j2 =>
        have hbj : b (Sum.inr j2) = (b2 j2).1 := by
          dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
          simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]; exact zero_add _
        have hZv : Z.mulVec (b (Sum.inr j2)) = -(b (Sum.inr j2)) := by
          rw [hbj]; have h1 : (Z + 1).mulVec (b2 j2).1 = 0 := (b2 j2).2
          rw [Matrix.add_mulVec, Matrix.one_mulVec] at h1; exact eq_neg_of_add_eq_zero_left h1
        change (b.repr (Z.mulVec (b (Sum.inr j2)))) i = _
        rw [hZv, map_neg, b.repr_self]
        cases i with
        | inl i1 => simp [Matrix.diagonal_apply, Finsupp.single_apply]
        | inr i2 =>
          by_cases hij : i2 = j2
          · subst hij; simp [Matrix.diagonal_apply, Finsupp.single_apply]
          · simp [Matrix.diagonal_apply, Finsupp.single_apply, hij, Ne.symm hij]
    have hdet1 : (LinearMap.toMatrix b b (Matrix.mulVecLin Z)).det = 1 := by
      rw [LinearMap.det_toMatrix]; change LinearMap.det (Matrix.toLin' Z) = 1
      rw [LinearMap.det_toLin', (φ qz).2]
    rw [hM, Matrix.det_diagonal, Fintype.prod_sum_type] at hdet1
    simpa [Finset.prod_const, Fintype.card_fin] using hdet1
  have hdim_neg : Module.finrank (ZMod r) Vneg = 2 := by
    have hne0 : Module.finrank (ZMod r) Vneg ≠ 0 := fun h0 => hZ_ne1 (by
      have hnb : Vneg = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hpt : Vpos = ⊤ := by rw [← hcompl.sup_eq_top, hnb, sup_bot_eq]
      apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
      have hv : (Z - 1).mulVec v = 0 := by change v ∈ Vpos; rw [hpt]; trivial
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
      simpa [Matrix.toLin'_apply] using hv)
    have hne1 : Module.finrank (ZMod r) Vneg ≠ 1 := fun h1 => by
      rw [h1, pow_one] at hdet_neg; exact h2ne (by linear_combination -hdet_neg)
    have hne3 : Module.finrank (ZMod r) Vneg ≠ 3 := fun h3 => by
      rw [h3, show (-1 : ZMod r) ^ 3 = -1 by ring] at hdet_neg; exact h2ne (by linear_combination -hdet_neg)
    omega
  have hdim_pos : Module.finrank (ZMod r) Vpos = 1 := by omega
  obtain ⟨v0, hv0_in, hv0_ne⟩ : ∃ v0 ∈ Vpos, v0 ≠ 0 := by
    by_contra h; push Not at h
    have hb : Vpos = ⊥ := eq_bot_iff.mpr h
    rw [hb, finrank_bot] at hdim_pos; omega
  have hspan_pos : ∀ w ∈ Vpos, ∃ c : ZMod r, w = c • v0 := fun w hw => by
    have hsp : Submodule.span (ZMod r) {v0} = Vpos := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv0_in))
      (by rw [hdim_pos, finrank_span_singleton hv0_ne])
    rcases Submodule.mem_span_singleton.mp (hsp.symm ▸ hw) with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  -- Every q ∈ Q_8 commutes with z, hence preserves Vpos and Vneg!
  have hinv_pos : ∀ (q : QuaternionGroup 2) (w : Fin 3 → ZMod r), w ∈ Vpos → (φ q).1.mulVec w ∈ Vpos := fun q w hw => by
    have hcomm : (φ q).1 * Z = Z * (φ q).1 :=
      congr_arg Subtype.val (show φ q * φ qz = φ qz * φ q by rw [← map_mul, ← map_mul, hqz_comm q])
    have hEq : (Z - 1) * (φ q).1 = (φ q).1 * (Z - 1) := by rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm]
    change (Z - 1).mulVec ((φ q).1.mulVec w) = 0
    rw [Matrix.mulVec_mulVec, hEq, ← Matrix.mulVec_mulVec]
    change (Z - 1).mulVec w = 0 at hw; rw [hw, Matrix.mulVec_zero]
  have hinv_neg : ∀ (q : QuaternionGroup 2) (w : Fin 3 → ZMod r), w ∈ Vneg → (φ q).1.mulVec w ∈ Vneg := fun q w hw => by
    have hcomm : (φ q).1 * Z = Z * (φ q).1 :=
      congr_arg Subtype.val (show φ q * φ qz = φ qz * φ q by rw [← map_mul, ← map_mul, hqz_comm q])
    have hEq : (Z + 1) * (φ q).1 = (φ q).1 * (Z + 1) := by rw [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hcomm]
    change (Z + 1).mulVec ((φ q).1.mulVec w) = 0
    rw [Matrix.mulVec_mulVec, hEq, ← Matrix.mulVec_mulVec]
    change (Z + 1).mulVec w = 0 at hw; rw [hw, Matrix.mulVec_zero]
  -- Show BOTH φ qi and φ qj act as +1 on Vpos (since on 2-D Vneg, M^2 = -I_2 and tr(M) = 0 ⇒ det(M) = 1)!
  let b2 : Module.Basis (Fin 2) (ZMod r) Vneg := Module.finBasisOfFinrankEq (ZMod r) Vneg hdim_neg
  let b1 : Module.Basis (Fin 1) (ZMod r) Vpos := Module.finBasisOfFinrankEq (ZMod r) Vpos hdim_pos
  let b3 := (b1.prod b2).map (Submodule.prodEquivOfIsCompl Vpos Vneg hcompl)
  let resNeg (q : QuaternionGroup 2) : Vneg →ₗ[ZMod r] Vneg :=
    { toFun := fun w => ⟨(φ q).1.mulVec w.1, hinv_neg q w.1 w.2⟩
      map_add' := fun u w => Subtype.ext (by change (φ q).1.mulVec (u.1 + w.1) = _; exact Matrix.mulVec_add _ _ _)
      map_smul' := fun c w => Subtype.ext (by change (φ q).1.mulVec (c • w.1) = _; exact Matrix.mulVec_smul _ _ _) }
  have hresNeg_mul : ∀ q₁ q₂ : QuaternionGroup 2, resNeg (q₁ * q₂) = (resNeg q₁).comp (resNeg q₂) := fun q₁ q₂ =>
    LinearMap.ext fun w => Subtype.ext (by
      change (φ (q₁ * q₂)).1.mulVec w.1 = (φ q₁).1.mulVec ((φ q₂).1.mulVec w.1)
      rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec])
  have hresNeg_one : resNeg 1 = LinearMap.id := LinearMap.ext fun w => Subtype.ext (by
    change (φ 1).1.mulVec w.1 = w.1; rw [map_one]; exact Matrix.one_mulVec w.1)
  have hresNeg_z : resNeg qz = -LinearMap.id := LinearMap.ext fun w => Subtype.ext (by
    change Z.mulVec w.1 = -w.1; have h1 : (Z + 1).mulVec w.1 = 0 := w.2
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at h1; exact eq_neg_of_add_eq_zero_left h1)
  have hmat2_det1 : ∀ (q₁ q₂ : QuaternionGroup 2), q₁ ^ 2 = qz → q₂ * q₁ * q₂⁻¹ = q₁ * qz →
      (LinearMap.toMatrix b2 b2 (resNeg q₁)).det = 1 := fun q₁ q₂ hsq hconj => by
    set M := LinearMap.toMatrix b2 b2 (resNeg q₁)
    set N := LinearMap.toMatrix b2 b2 (resNeg q₂)
    set Ninv := LinearMap.toMatrix b2 b2 (resNeg q₂⁻¹)
    have hM2 : M * M = -1 := by
      rw [← LinearMap.toMatrix_comp b2 b2 b2, ← hresNeg_mul, ← sq, hsq, hresNeg_z, map_neg (LinearMap.toMatrix b2 b2), LinearMap.toMatrix_id b2]
    have hNinv : N * Ninv = 1 := by
      rw [← LinearMap.toMatrix_comp b2 b2 b2, ← hresNeg_mul, mul_inv_cancel, hresNeg_one, LinearMap.toMatrix_id b2]
    have hNinv' : Ninv * N = 1 := by
      rw [← LinearMap.toMatrix_comp b2 b2 b2, ← hresNeg_mul, inv_mul_cancel, hresNeg_one, LinearMap.toMatrix_id b2]
    have hNconj : N * M * Ninv = -M := by
      rw [← LinearMap.toMatrix_comp b2 b2 b2, ← LinearMap.toMatrix_comp b2 b2 b2, ← hresNeg_mul, ← hresNeg_mul, hconj,
        hresNeg_mul, hresNeg_z, LinearMap.comp_neg, LinearMap.comp_id, map_neg (LinearMap.toMatrix b2 b2)]
    have htr : M.trace = 0 := by
      have h1 : (N * M * Ninv).trace = M.trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hNinv', Matrix.one_mul]
      rw [hNconj, Matrix.trace_neg] at h1
      have h2tr : (2 : ZMod r) * M.trace = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp h2tr).resolve_left h2ne
    -- Cayley-Hamilton for 2×2 matrix M with trace 0: M^2 = -(det M) • I_2!
    have hCH : M * M = -(M.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
      have htr' : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
      ext a b; rcases fin2_cases_om a with rfl | rfl <;> rcases fin2_cases_om b with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
      · linear_combination M 0 0 * htr'
      · linear_combination M 0 1 * htr'
      · linear_combination M 1 0 * htr'
      · linear_combination M 1 1 * htr'
    rw [hM2] at hCH
    have h00 := congr_fun (congr_fun hCH 0) 0
    simp at h00; linear_combination -h00
  have hfix_of_det1 : ∀ q : QuaternionGroup 2, (LinearMap.toMatrix b2 b2 (resNeg q)).det = 1 →
      (φ q).1.mulVec v0 = v0 := fun q hdetN => by
    obtain ⟨c, hc⟩ := hspan_pos ((φ q).1.mulVec v0) (hinv_pos q v0 hv0_in)
    have hpos_c : ∀ w ∈ Vpos, (φ q).1.mulVec w = c • w := fun w hw => by
      obtain ⟨t, rfl⟩ := hspan_pos w hw; rw [Matrix.mulVec_smul, hc, smul_comm]
    -- Block diagonal matrix of φ q in basis b3 has det = c * det(resNeg q) = c = 1!
    have hblk : LinearMap.toMatrix b3 b3 (Matrix.mulVecLin (φ q).1) =
        Matrix.fromBlocks (c • (1 : Matrix (Fin 1) (Fin 1) (ZMod r))) 0 0 (LinearMap.toMatrix b2 b2 (resNeg q)) := by
      ext i j; rw [LinearMap.toMatrix_apply]
      cases j with
      | inl j1 =>
        have hbj : b3 (Sum.inl j1) = (b1 j1).1 := by
          dsimp only [b3]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
          simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]; exact add_zero _
        change (b3.repr ((φ q).1.mulVec (b3 (Sum.inl j1)))) i = _
        rw [hbj, hpos_c (b1 j1).1 (b1 j1).2, ← hbj, map_smul, b3.repr_self]
        cases i with
        | inl i1 =>
          have hij : i1 = j1 := Subsingleton.elim i1 j1
          subst hij; simp [Matrix.fromBlocks, Finsupp.single_apply]
        | inr i2 => simp [Matrix.fromBlocks, Finsupp.single_apply]
      | inr j2 =>
        have hbj : b3 (Sum.inr j2) = (b2 j2).1 := by
          dsimp only [b3]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
          simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]; exact zero_add _
        have hval : (φ q).1.mulVec (b3 (Sum.inr j2)) =
            (Submodule.prodEquivOfIsCompl Vpos Vneg hcompl) (0, resNeg q (b2 j2)) := by
          rw [hbj]; exact (zero_add _).symm
        change (b3.repr ((φ q).1.mulVec (b3 (Sum.inr j2)))) i = _
        rw [hval]
        have hrepr : b3.repr ((Submodule.prodEquivOfIsCompl Vpos Vneg hcompl) (0, resNeg q (b2 j2))) =
            (b1.prod b2).repr (0, resNeg q (b2 j2)) := by simp [b3]
        rw [hrepr]
        cases i with
        | inl i1 => simp [Matrix.fromBlocks]
        | inr i2 => simp [Matrix.fromBlocks, LinearMap.toMatrix_apply]
    have hdet1 : (LinearMap.toMatrix b3 b3 (Matrix.mulVecLin (φ q).1)).det = 1 := by
      rw [LinearMap.det_toMatrix]; change LinearMap.det (Matrix.toLin' (φ q).1) = 1
      rw [LinearMap.det_toLin', (φ q).2]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, hdetN, mul_one, Matrix.det_smul, Fintype.card_fin,
      pow_one, Matrix.det_one, mul_one] at hdet1
    rw [hc, hdet1, one_smul]
  have hfix_i : (φ qi).1.mulVec v0 = v0 := hfix_of_det1 qi (hmat2_det1 qi qj hqi_sq hqj_qi)
  have hfix_j : (φ qj).1.mulVec v0 = v0 := hfix_of_det1 qj (hmat2_det1 qj qi hqj_sq hqi_qj)
  -- Since qi and qj generate Q_8, ALL of Q_8 fixes v0!
  let Fix : Subgroup (QuaternionGroup 2) :=
    { carrier := {q | (φ q).1.mulVec v0 = v0}
      one_mem' := by change (φ 1).1.mulVec v0 = v0; rw [map_one]; exact Matrix.one_mulVec v0
      mul_mem' := fun {a b} ha hb => by
        change (φ (a * b)).1.mulVec v0 = v0
        rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hb, ha]
      inv_mem' := fun {a} ha => by
        change (φ a⁻¹).1.mulVec v0 = v0
        have h1 := congr_arg ((φ a⁻¹).1.mulVec ·) ha
        have hinv_a : φ a⁻¹ * φ a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        rw [Matrix.mulVec_mulVec, show (φ a⁻¹).1 * (φ a).1 = 1 from congr_arg Subtype.val hinv_a,
          Matrix.one_mulVec] at h1
        exact h1.symm }
  have hFix_top : ∀ q : QuaternionGroup 2, q ∈ Fix := by
    have hiF : qi ∈ Fix := hfix_i
    have hjF : qj ∈ Fix := hfix_j
    have ha : ∀ k : ZMod 4, QuaternionGroup.a k ∈ Fix := fun k => by
      fin_cases k
      · exact Fix.one_mem
      · exact hiF
      · exact (show QuaternionGroup.a (2 : ZMod 4) = qi * qi by decide) ▸ Fix.mul_mem hiF hiF
      · exact (show QuaternionGroup.a (3 : ZMod 4) = qi * (qi * qi) by decide) ▸ Fix.mul_mem hiF (Fix.mul_mem hiF hiF)
    intro q; cases q with
    | a k => exact ha k
    | xa k =>
      have heq : QuaternionGroup.xa k = qj * QuaternionGroup.a k := by
        fin_cases k <;> decide
      rw [heq]; exact Fix.mul_mem hjF (ha k)
  exact ⟨v0, hv0_ne, hFix_top⟩

/-- Helper: every `SL(3, ZMod r)` (`r` odd prime) contains a copy of `Q_8` (via `SL(2, ZMod r)` block). -/
lemma exists_q8_in_sl3 (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) :
    ∃ φ : QuaternionGroup 2 →* SL(3, ZMod r), Function.Injective φ := by
  have hr : r.Prime := Fact.out
  have h2ne : (2 : ZMod r) ≠ 0 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 r).mp h))
  -- Find a, b ∈ ZMod r with a^2 + b^2 = -1 (pigeonhole on squares of size (r+1)/2)!
  have hex_ab : ∃ a b : ZMod r, a ^ 2 + b ^ 2 = -1 := by
    let S : Finset (ZMod r) := Finset.univ.image (fun x : ZMod r => x ^ 2)
    let T : Finset (ZMod r) := Finset.univ.image (fun x : ZMod r => -1 - x ^ 2)
    have hS_card : (r + 1) / 2 ≤ S.card := by
      -- Map x ↦ x^2 is at most 2-to-1!
      have hle : Fintype.card (ZMod r) ≤ 2 * S.card := by
        have h1 : (Finset.univ : Finset (ZMod r)) = S.biUnion (fun s => Finset.univ.filter (fun x : ZMod r => x ^ 2 = s)) := by
          ext x; simp [S]
        rw [← Finset.card_univ, h1]
        calc (S.biUnion _).card ≤ ∑ s ∈ S, (Finset.univ.filter (fun x : ZMod r => x ^ 2 = s)).card := Finset.card_biUnion_le
          _ ≤ ∑ _s ∈ S, 2 := Finset.sum_le_sum fun s _ => by
              by_cases hne : (Finset.univ.filter (fun x : ZMod r => x ^ 2 = s)).Nonempty
              · obtain ⟨x0, hx0⟩ := hne
                have hx0' : x0 ^ 2 = s := (Finset.mem_filter.mp hx0).2
                have hsub : Finset.univ.filter (fun x : ZMod r => x ^ 2 = s) ⊆ {x0, -x0} := fun x hx => by
                  have hsq : x ^ 2 = x0 ^ 2 := (Finset.mem_filter.mp hx).2.trans hx0'.symm
                  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
                exact (Finset.card_le_card hsub).trans Finset.card_le_two
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
          _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [ZMod.card] at hle; omega
    have hT_card : T.card = S.card := by
      have hT_eq : T = S.image (fun s => -1 - s) := by ext y; simp [T, S]
      rw [hT_eq, Finset.card_image_of_injective _ (fun u v h => by linear_combination -h)]
    have hne_disj : ¬ Disjoint S T := by
      intro hdisj
      have hcard := Finset.card_union_of_disjoint hdisj
      have hle := Finset.card_le_univ (S ∪ T)
      rw [hcard, hT_card, ZMod.card] at hle
      have hodd : Odd r := hr.odd_of_ne_two hr2
      rcases hodd with ⟨k, hk⟩; omega
    rw [Finset.not_disjoint_iff] at hne_disj
    rcases hne_disj with ⟨z, hzS, hzT⟩
    rcases Finset.mem_image.mp hzS with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hzT with ⟨b, _, hb⟩
    exact ⟨a, b, by linear_combination -hb⟩
  obtain ⟨a, b, hab⟩ := hex_ab
  let mI : SL(3, ZMod r) := ⟨Matrix.of ![![a, b, 0], ![b, -a, 0], ![0, 0, 1]], by
    rw [Matrix.det_fin_three]; simp; linear_combination -hab⟩
  let mJ : SL(3, ZMod r) := ⟨Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], by
    rw [Matrix.det_fin_three]; simp⟩
  let mZ : SL(3, ZMod r) := ⟨Matrix.of ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], by
    rw [Matrix.det_fin_three]; simp⟩
  have hI2 : mI * mI = mZ := Subtype.ext (by
    simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
    rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;>
      simp [mI, mZ, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | linear_combination hab | ring)
  have hJ2 : mJ * mJ = mZ := Subtype.ext (by
    simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
    rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;>
      simp [mJ, mZ, Matrix.mul_apply, Fin.sum_univ_three])
  have hZ2 : mZ * mZ = 1 := Subtype.ext (by
    simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
    rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;>
      simp [mZ, Matrix.mul_apply, Fin.sum_univ_three])
  have hIJ : mI * mJ = mZ * (mJ * mI) := Subtype.ext (by
    simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
    rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;>
      simp [mI, mJ, mZ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring)
  have hZ_comm_I : mZ * mI = mI * mZ := Subtype.ext (by
    simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
    rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;>
      simp [mI, mZ, Matrix.mul_apply, Fin.sum_univ_three])
  have hZ_comm_J : mZ * mJ = mJ * mZ := Subtype.ext (by
    simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
    rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;>
      simp [mJ, mZ, Matrix.mul_apply, Fin.sum_univ_three])
  have hI4 : mI ^ 4 = 1 := by
    calc mI ^ 4 = (mI * mI) * (mI * mI) := by rw [pow_succ, pow_succ, pow_succ, pow_one]; simp only [mul_assoc]
      _ = mZ * mZ := by rw [hI2]
      _ = 1 := hZ2
  have hI_pow_mod : ∀ k : ℕ, mI ^ k = mI ^ (k % 4) := fun k => by
    conv_lhs => rw [← Nat.div_add_mod k 4]
    rw [pow_add, pow_mul, hI4, one_pow, one_mul]
  let φ : QuaternionGroup 2 →* SL(3, ZMod r) :=
    { toFun := fun q => match q with
        | QuaternionGroup.a k => mI ^ k.val
        | QuaternionGroup.xa k => mJ * mI ^ k.val
      map_one' := by change mI ^ (0 : ZMod 4).val = 1; simp
      map_mul' := fun x y => by
        have hJI_pow : ∀ k : ℕ, mI ^ k * mJ = mJ * mI ^ ((4 - k % 4) % 4) := fun k => by
          have h1 : mI * mJ = mJ * (mI ^ 3) := by
            rw [hIJ, show mI ^ 3 = mZ * mI by rw [pow_succ, pow_succ, pow_one, hI2]]
            rw [← mul_assoc mZ, hZ_comm_J, mul_assoc]
          have h3 : ∀ t : Fin 4, mI ^ t.val * mJ = mJ * mI ^ ((4 - t.val) % 4) := fun t => by
            fin_cases t
            · simp
            · simpa using h1
            · calc mI ^ 2 * mJ = mZ * mJ := by rw [sq, hI2]
                _ = mJ * mZ := hZ_comm_J
                _ = mJ * mI ^ 2 := by rw [sq, hI2]
            · calc mI ^ 3 * mJ = mI ^ 2 * (mI * mJ) := by rw [pow_succ, mul_assoc]
                _ = mZ * (mJ * mI ^ 3) := by rw [sq, hI2, h1]
                _ = mJ * (mZ * (mZ * mI)) := by rw [← mul_assoc mZ, hZ_comm_J, mul_assoc, show mI ^ 3 = mZ * mI by rw [pow_succ, pow_succ, pow_one, hI2]]
                _ = mJ * mI := by rw [← mul_assoc mZ, hZ2, one_mul]
                _ = mJ * mI ^ 1 := by rw [pow_one]
          rw [hI_pow_mod k]
          exact h3 ⟨k % 4, Nat.mod_lt k (by decide)⟩
        cases x with
        | a i =>
          cases y with
          | a j => change mI ^ (i + j).val = mI ^ i.val * mI ^ j.val; rw [ZMod.val_add, ← hI_pow_mod, pow_add]
          | xa j =>
            change mJ * mI ^ (j - i).val = mI ^ i.val * (mJ * mI ^ j.val)
            rw [← mul_assoc, hJI_pow i.val, mul_assoc, ← pow_add]
            conv_rhs => rw [hI_pow_mod]
            congr 2; fin_cases i <;> fin_cases j <;> decide
        | xa i =>
          cases y with
          | a j => change mJ * mI ^ (i + j).val = mJ * mI ^ i.val * mI ^ j.val; rw [mul_assoc, ← pow_add, ZMod.val_add, ← hI_pow_mod]
          | xa j =>
            change mI ^ (2 + j - i).val = mJ * mI ^ i.val * (mJ * mI ^ j.val)
            rw [mul_assoc, ← mul_assoc (mI ^ i.val) mJ, hJI_pow i.val, ← mul_assoc, ← mul_assoc mJ mJ, hJ2,
              mul_assoc, ← pow_add, show mZ = mI ^ 2 by rw [sq, hI2], ← pow_add]
            conv_rhs => rw [hI_pow_mod]
            congr 2; fin_cases i <;> fin_cases j <;> decide }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]; intro q hq
    -- Every nonidentity element of Q_8 has square = 1 (only qz) or square = qz (order 4)!
    -- So checking φ qz ≠ 1 suffices (since qz lies in every nontrivial subgroup of Q_8)!
    let qz : QuaternionGroup 2 := QuaternionGroup.a 2
    have hZ_ne1 : mZ ≠ 1 := fun h => h2ne (by
      have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0; simp [mZ] at this; linear_combination -this)
    by_contra hq_ne1
    have hqz_in : qz = q ∨ qz = q ^ 2 := by
      dsimp only [qz]; revert hq_ne1; cases q with
      | a k => fin_cases k <;> decide
      | xa k => fin_cases k <;> decide
    rcases hqz_in with rfl | hsq
    · exact hZ_ne1 (by change mI ^ (2 : ZMod 4).val = 1 at hq; rw [show (2 : ZMod 4).val = 2 by decide, sq, hI2] at hq; exact hq)
    · have h1 : φ qz = 1 := by rw [hsq, map_pow, hq, one_pow]
      exact hZ_ne1 (by change mI ^ (2 : ZMod 4).val = 1 at h1; rw [show (2 : ZMod 4).val = 2 by decide, sq, hI2] at h1; exact h1)
  exact ⟨φ, hφ_inj⟩

set_option maxHeartbeats 800000 in
/-- Every almost-simple Rukolaine group `H` contains a copy of `C_2^2` in its socle `S`! -/
private lemma almostSimple_rukolaine_has_c2sq_in_socle
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem) (hATLAS : ATLASThinGroupFacts)
    (H : Type) [Group H] [Finite H] (hRH : HasPropertyR H)
    (S : Subgroup H) (hAS : IsAlmostSimpleWithSocle H S) :
    ∃ E : Subgroup S, Nonempty (E ≃* Multiplicative (Fin 2 → ZMod 2)) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Every Sylow 2-subgroup of S is noncyclic (by burnside_solvable_of_cyclic_sylow2)
  -- AND cannot be generalized quaternion (because every simple group on Aschbacher's list contains C_2^2)!
  -- Even faster: just use hAS + prop_4_2_thin_F_forward + prop_4_3_non_psl2_proved + almostSimple_psl2_classification!
  have hFH : HasConditionF H := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
    (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hRH) q hq hdvd))
  have hFS : HasConditionF S := hasConditionF_of_subgroup hFH S
  have hS_list : InSimpleConditionFList S :=
    (prop_4_2_thin_F_forward hAsch hATLAS S hAS.2.1 hAS.2.2.1).2
      ((prop_4_2_thin_F_forward hAsch hATLAS S hAS.2.1 hAS.2.2.1).1 hFS) hFS
  -- Helper: transport C_2^2 across a MulEquiv!
  have htrans : ∀ {A : Type} [Group A] [Finite A], (A ≃* S) →
      (∃ E : Subgroup A, Nonempty (E ≃* Multiplicative (Fin 2 → ZMod 2))) →
      ∃ E : Subgroup S, Nonempty (E ≃* Multiplicative (Fin 2 → ZMod 2)) := by
    rintro A _ _ e ⟨E, ⟨eE⟩⟩
    exact ⟨E.map e.toMonoidHom, ⟨(E.equivMapOfInjective e.toMonoidHom e.injective).symm.trans eE⟩⟩
  -- Helper: PSL(2, K) for |K| ≥ 4 ALWAYS contains C_2^2!
  have hPSL2_c2sq : ∀ (p f : ℕ) [Fact p.Prime], 1 ≤ f → 4 ≤ p ^ f →
      ∃ E : Subgroup (PSL(2, GaloisField p f)), Nonempty (E ≃* Multiplicative (Fin 2 → ZMod 2)) := by
    intro p f hpF hf1 hq4
    let K := GaloisField p f
    by_cases hp2 : p = 2
    · subst hp2
      have hchar2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
      have hK_card : Nat.card K = 2 ^ f := GaloisField.card 2 f (by omega)
      -- Pick a ∈ K \ {0, 1} (exists since |K| = 2^f ≥ 4)!
      have hex_a : ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
        let _ : Fintype K := Fintype.ofFinite K
        by_contra h; push Not at h
        have hsub : (Finset.univ : Finset K) ⊆ {0, 1} := fun x _ => by
          by_cases h0 : x = 0
          · simp [h0]
          · simp [h x h0]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hK_card] at hle
        have := Finset.card_le_two (a := (0 : K)) (b := 1); omega
      obtain ⟨a, ha0, ha1⟩ := hex_a
      let u (c : K) : SL(2, K) := ⟨Matrix.of ![![1, c], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
      let emb : Multiplicative (Fin 2 → ZMod 2) →* PSL(2, K) :=
        { toFun := fun v => QuotientGroup.mk (u ((Multiplicative.toAdd v 0).val • (1 : K) + (Multiplicative.toAdd v 1).val • a))
          map_one' := by
            have : u (0 : K) = 1 := Subtype.ext (by ext i j; rcases fin2_cases_om i with rfl | rfl <;> rcases fin2_cases_om j with rfl | rfl <;> simp [u])
            simp [this, QuotientGroup.mk_one]
          map_mul' := fun x y => by
            rw [← QuotientGroup.mk_mul]; congr 1; apply Subtype.ext
            simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
            rcases fin2_cases_om i with rfl | rfl <;> rcases fin2_cases_om j with rfl | rfl <;>
              simp only [u, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, toAdd_mul, Pi.add_apply,
                mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
            have hadd : ∀ z₁ z₂ : ZMod 2, ((z₁ + z₂).val : K) = (z₁.val : K) + (z₂.val : K) := fun z₁ z₂ => by
              fin_cases z₁ <;> fin_cases z₂
              · change ((0 : ℕ) : K) = ((0 : ℕ) : K) + ((0 : ℕ) : K); simp
              · change ((1 : ℕ) : K) = ((0 : ℕ) : K) + ((1 : ℕ) : K); simp
              · change ((1 : ℕ) : K) = ((1 : ℕ) : K) + ((0 : ℕ) : K); simp
              · change ((0 : ℕ) : K) = ((1 : ℕ) : K) + ((1 : ℕ) : K); rw [Nat.cast_zero, Nat.cast_one, show (1 : K) + 1 = 2 by ring, hchar2]
            simp only [nsmul_eq_mul, mul_one, hadd]; ring }
      have hinj : Function.Injective emb := by
        rw [injective_iff_map_eq_one]; intro v hv
        have hcent := Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff _).mp hv)
        let E10 : SL(2, K) := ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; simp⟩
        have hcomm : E10.1 * (u ((Multiplicative.toAdd v 0).val • (1 : K) + (Multiplicative.toAdd v 1).val • a)).1 =
            (u ((Multiplicative.toAdd v 0).val • (1 : K) + (Multiplicative.toAdd v 1).val • a)).1 * E10.1 := by
          simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hcent E10)
        have hc := congr_fun (congr_fun hcomm 0) 0
        simp only [u, E10, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at hc
        have h0 : (Multiplicative.toAdd v 0).val • (1 : K) + (Multiplicative.toAdd v 1).val • a = 0 := by linear_combination -hc
        apply Multiplicative.toAdd.injective; rw [toAdd_one]; ext i
        have h0_c : Multiplicative.toAdd v 0 = 0 ∧ Multiplicative.toAdd v 1 = 0 := by
          generalize h0v : Multiplicative.toAdd v 0 = z0 at h0
          generalize h1v : Multiplicative.toAdd v 1 = z1 at h0
          fin_cases z0 <;> fin_cases z1
          · exact ⟨rfl, rfl⟩
          · change (0 : ℕ) • (1 : K) + (1 : ℕ) • a = 0 at h0; simp at h0; exact absurd h0 ha0
          · change (1 : ℕ) • (1 : K) + (0 : ℕ) • a = 0 at h0; simp at h0
          · change (1 : ℕ) • (1 : K) + (1 : ℕ) • a = 0 at h0; simp at h0
            exact absurd (by linear_combination h0 - hchar2 : a = 1) ha1
        fin_cases i
        · exact h0_c.1
        · exact h0_c.2
      exact ⟨emb.range, ⟨(MulEquiv.ofBijective emb.rangeRestrict
        ⟨fun x y h => hinj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩).symm⟩⟩
    · -- Odd p: Sylow 2-subgroup of PSL(2, K) is either C_2^2 or D_{2^k} (k ≥ 3), BOTH contain C_2^2!
      have hchar2 : (2 : K) ≠ 0 := fun h0 => hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).mp
        ((CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)))
      obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 (PSL(2, K))))
      -- Use two commuting involutions in PSL(2, K) directly: W = [[0, 1], [-1, 0]] and D = [[a, b], [b, -a]] (a^2 + b^2 = -1)!
      -- Wait: W * D * W⁻¹ = [[-a, -b], [-b, a]] = -D, so in PSL(2, K) they COMMUTE and both have order 2!!
      have hex_ab : ∃ a b : K, a ^ 2 + b ^ 2 = -1 := by
        let _ : Fintype K := Fintype.ofFinite K
        let Sq : Finset K := Finset.univ.image (fun x : K => x ^ 2)
        let T : Finset K := Finset.univ.image (fun x : K => -1 - x ^ 2)
        have hSq_card : (Fintype.card K + 1) / 2 ≤ Sq.card := by
          have hle : Fintype.card K ≤ 2 * Sq.card := by
            have h1 : (Finset.univ : Finset K) = Sq.biUnion (fun s => Finset.univ.filter (fun x : K => x ^ 2 = s)) := by ext x; simp [Sq]
            rw [← Finset.card_univ, h1]
            calc (Sq.biUnion _).card ≤ ∑ s ∈ Sq, (Finset.univ.filter (fun x : K => x ^ 2 = s)).card := Finset.card_biUnion_le
              _ ≤ ∑ _s ∈ Sq, 2 := Finset.sum_le_sum fun s _ => by
                  by_cases hne : (Finset.univ.filter (fun x : K => x ^ 2 = s)).Nonempty
                  · obtain ⟨x0, hx0⟩ := hne
                    have hx0' : x0 ^ 2 = s := (Finset.mem_filter.mp hx0).2
                    have hsub_sq : Finset.univ.filter (fun x : K => x ^ 2 = s) ⊆ {x0, -x0} := fun x hx => by
                      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((Finset.mem_filter.mp hx).2.trans hx0'.symm) with rfl | rfl <;> simp
                    exact (Finset.card_le_card hsub_sq).trans Finset.card_le_two
                  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
              _ = 2 * Sq.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          omega
        have hT_card : T.card = Sq.card := by
          rw [show T = Sq.image (fun s => -1 - s) by ext y; simp [T, Sq],
            Finset.card_image_of_injective _ (fun u v h => by linear_combination -h)]
        have hne_disj : ¬ Disjoint Sq T := fun hdisj => by
          have hcard := Finset.card_union_of_disjoint hdisj
          have hle := Finset.card_le_univ (Sq ∪ T)
          rw [hcard, hT_card] at hle
          have hodd : Odd (Fintype.card K) := by
            rw [← Nat.card_eq_fintype_card, GaloisField.card p f (by omega)]
            exact (hpF.out.odd_of_ne_two hp2).pow
          rcases hodd with ⟨k, hk⟩; omega
        rw [Finset.not_disjoint_iff] at hne_disj
        rcases hne_disj with ⟨z, hzS, hzT⟩
        rcases Finset.mem_image.mp hzS with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hzT with ⟨b, _, hb⟩
        exact ⟨a, b, by linear_combination -hb⟩
      obtain ⟨a, b, hab⟩ := hex_ab
      let mI : SL(2, K) := ⟨Matrix.of ![![a, b], ![b, -a]], by rw [Matrix.det_fin_two]; simp; linear_combination -hab⟩
      let mJ : SL(2, K) := ⟨Matrix.of ![![0, -1], ![1, 0]], by rw [Matrix.det_fin_two]; simp⟩
      have hm1_cent : (-1 : SL(2, K)) ∈ Subgroup.center (SL(2, K)) :=
        Subgroup.mem_center_iff.mpr fun X => Subtype.ext (by simp [Matrix.SpecialLinearGroup.coe_mul])
      let xI : PSL(2, K) := QuotientGroup.mk mI
      let xJ : PSL(2, K) := QuotientGroup.mk mJ
      have hxI2 : xI ^ 2 = 1 := by
        rw [sq]; change QuotientGroup.mk (mI * mI) = 1
        have : mI * mI = -1 := Subtype.ext (by
          simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
          rcases fin2_cases_om i with rfl | rfl <;> rcases fin2_cases_om j with rfl | rfl <;>
            simp [mI, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination hab | ring)
        rw [this]; exact (QuotientGroup.eq_one_iff _).mpr hm1_cent
      have hxJ2 : xJ ^ 2 = 1 := by
        rw [sq]; change QuotientGroup.mk (mJ * mJ) = 1
        have : mJ * mJ = -1 := Subtype.ext (by
          simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
          rcases fin2_cases_om i with rfl | rfl <;> rcases fin2_cases_om j with rfl | rfl <;>
            simp [mJ, Matrix.mul_apply, Fin.sum_univ_two])
        rw [this]; exact (QuotientGroup.eq_one_iff _).mpr hm1_cent
      have hcomm : xI * xJ = xJ * xI := by
        change QuotientGroup.mk (mI * mJ) = QuotientGroup.mk (mJ * mI)
        have : mI * mJ = (-1 : SL(2, K)) * (mJ * mI) := Subtype.ext (by
          simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
          rcases fin2_cases_om i with rfl | rfl <;> rcases fin2_cases_om j with rfl | rfl <;>
            simp [mI, mJ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
        rw [this, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hm1_cent, one_mul]
      have hnot_cent : ∀ M : SL(2, K), M.1 0 0 ≠ M.1 1 1 ∨ M.1 0 1 ≠ 0 ∨ M.1 1 0 ≠ 0 →
          (QuotientGroup.mk M : PSL(2, K)) ≠ 1 := fun M hM h1 => by
        have hc := Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff M).mp h1)
        let E01 : SL(2, K) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
        let E10 : SL(2, K) := ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; simp⟩
        have hE01 : E01.1 * M.1 = M.1 * E01.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E01)
        have hE10 : E10.1 * M.1 = M.1 * E10.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E10)
        have h10 : M.1 1 0 = 0 := by have := congr_fun (congr_fun hE01 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
        have h01 : M.1 0 1 = 0 := by have := congr_fun (congr_fun hE10 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
        have hdiag : M.1 0 0 = M.1 1 1 := by have := congr_fun (congr_fun hE01 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; exact this.symm
        rcases hM with h | h | h <;> exact h (by assumption)
      have hxI_ne1 : xI ≠ 1 := hnot_cent mI (by
        by_cases ha : a = 0
        · right; left; change b ≠ 0; intro hb; rw [ha, hb] at hab; simp at hab
        · left; simp [mI]; intro h; exact ha ((mul_eq_zero.mp (by linear_combination h : (2 : K) * a = 0)).resolve_left hchar2))
      have hxJ_ne1 : xJ ≠ 1 := hnot_cent mJ (Or.inr (Or.inr (by simp [mJ])))
      have hxIJ_ne1 : xI * xJ ≠ 1 := hnot_cent (mI * mJ) (by
        have hmul_val : (mI * mJ).1 = mI.1 * mJ.1 := rfl
        rw [hmul_val]
        by_cases hb : b = 0
        · right; left; simp [mI, mJ, Matrix.mul_apply, Fin.sum_univ_two]; intro ha; rw [ha, hb] at hab; simp at hab
        · left; simp [mI, mJ, Matrix.mul_apply, Fin.sum_univ_two]; intro h; exact hb ((mul_eq_zero.mp (by linear_combination h : (2 : K) * b = 0)).resolve_left hchar2))
      let emb : Multiplicative (Fin 2 → ZMod 2) →* PSL(2, K) :=
        { toFun := fun v => xI ^ (Multiplicative.toAdd v 0).val * xJ ^ (Multiplicative.toAdd v 1).val
          map_one' := by simp
          map_mul' := fun u v => by
            simp only [toAdd_mul, Pi.add_apply, ZMod.val_add]
            have hredI : ∀ n : ℕ, xI ^ (n % 2) = xI ^ n := fun n => by
              conv_rhs => rw [← Nat.div_add_mod n 2]; rw [pow_add, pow_mul, hxI2, one_pow, one_mul]
            have hredJ : ∀ n : ℕ, xJ ^ (n % 2) = xJ ^ n := fun n => by
              conv_rhs => rw [← Nat.div_add_mod n 2]; rw [pow_add, pow_mul, hxJ2, one_pow, one_mul]
            rw [hredI, hredJ, pow_add, pow_add]
            set a0 := (Multiplicative.toAdd u 0).val
            set b0 := (Multiplicative.toAdd v 0).val
            set a1 := (Multiplicative.toAdd u 1).val
            set b1 := (Multiplicative.toAdd v 1).val
            have hc := (Commute.pow_left hcomm b0).pow_right a1
            calc xI ^ a0 * xI ^ b0 * (xJ ^ a1 * xJ ^ b1) = xI ^ a0 * (xI ^ b0 * xJ ^ a1) * xJ ^ b1 := by group
              _ = xI ^ a0 * (xJ ^ a1 * xI ^ b0) * xJ ^ b1 := by rw [hc.eq]
              _ = xI ^ a0 * xJ ^ a1 * (xI ^ b0 * xJ ^ b1) := by group }
      have hinj : Function.Injective emb := by
        rw [injective_iff_map_eq_one]; intro v hv
        change xI ^ (Multiplicative.toAdd v 0).val * xJ ^ (Multiplicative.toAdd v 1).val = 1 at hv
        apply Multiplicative.toAdd.injective; rw [toAdd_one]; ext i
        generalize h0v : Multiplicative.toAdd v 0 = z0 at hv
        generalize h1v : Multiplicative.toAdd v 1 = z1 at hv
        have h01 : z0 = 0 ∧ z1 = 0 := by
          fin_cases z0 <;> fin_cases z1
          · exact ⟨rfl, rfl⟩
          · change xI ^ 0 * xJ ^ 1 = 1 at hv; simp at hv; exact absurd hv hxJ_ne1
          · change xI ^ 1 * xJ ^ 0 = 1 at hv; simp at hv; exact absurd hv hxI_ne1
          · change xI ^ 1 * xJ ^ 1 = 1 at hv; simp at hv; exact absurd hv hxIJ_ne1
        fin_cases i
        · exact h0v.trans h01.1
        · exact h1v.trans h01.2
      exact ⟨emb.range, ⟨(MulEquiv.ofBijective emb.rangeRestrict
        ⟨fun x y h => hinj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩).symm⟩⟩
  -- Dispatch on S!
  by_cases hS_psl2 : ∃ (p f : ℕ) (_ : Fact p.Prime), 1 ≤ f ∧ 4 ≤ p ^ f ∧ Nonempty (S ≃* PSL(2, GaloisField p f))
  · rcases hS_psl2 with ⟨p, f, hpF, hf1, hq4, ⟨eS⟩⟩
    exact htrans eS.symm (hPSL2_c2sq p f hf1 hq4)
  · rcases (prop_4_3_non_psl2_proved hATLAS H S hAS hS_list hS_psl2).mp hRH with ⟨⟨eH⟩⟩ | ⟨⟨eH⟩⟩ | ⟨⟨eH⟩⟩
    · -- H ≃* PSL(3, ZMod 3) (simple, so S = ⊤ ⇒ S ≃* PSL(3, ZMod 3))!
      haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hS_top : S = ⊤ := by
        have hS_card : Nat.card H = 5616 := by
          rw [Nat.card_congr eH.toEquiv]
          have hZ : Subgroup.center (SL(3, ZMod 3)) = ⊥ := by
            rw [eq_bot_iff]; intro A hA
            have hc := Subgroup.mem_center_iff.mp hA
            let E01 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
            let E12 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
            let E10 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
            let E21 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]], by rw [Matrix.det_fin_three]; simp⟩
            have hE01 : E01.1 * A.1 = A.1 * E01.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E01)
            have hE12 : E12.1 * A.1 = A.1 * E12.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E12)
            have hE10 : E10.1 * A.1 = A.1 * E10.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E10)
            have hE21 : E21.1 * A.1 = A.1 * E21.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E21)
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
          rw [Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).toEquiv]
          -- |SL(3, ZMod 3)| = 5616
          have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 3)) = 11232 := by
            rw [Matrix.card_GL_field, Fin.prod_univ_three, ZMod.card]; decide
          let detH : Matrix.GeneralLinearGroup (Fin 3) (ZMod 3) →* (ZMod 3)ˣ := Matrix.GeneralLinearGroup.det
          have hsurj : Function.Surjective detH := fun u => ⟨⟨Matrix.diagonal ![(u : ZMod 3), 1, 1],
            Matrix.diagonal ![(u : ZMod 3)⁻¹, 1, 1],
            by rw [Matrix.diagonal_mul_diagonal]; ext i j; rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;> simp only [Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, mul_inv_cancel₀ u.ne_zero, mul_one],
            by rw [Matrix.diagonal_mul_diagonal]; ext i j; rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;> simp only [Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, inv_mul_cancel₀ u.ne_zero, mul_one]⟩,
            Units.ext (by change (Matrix.diagonal ![(u : ZMod 3), (1 : ZMod 3), 1]).det = u; rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp)⟩
          have hker_c : Nat.card detH.ker = Nat.card (SL(3, ZMod 3)) := Nat.card_congr
            { toFun := fun A => ⟨A.1.1, congr_arg Units.val A.2⟩
              invFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, Units.ext A.2⟩
              left_inv := fun _ => Subtype.ext (Units.ext rfl), right_inv := fun _ => Subtype.ext rfl }
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup detH.ker
          rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detH hsurj).toEquiv, hker_c, hGL,
            Nat.card_eq_fintype_card, ZMod.card_units] at h1; omega
        -- Actually we don't even need S = ⊤! Just show H has C_2^2 in its commutator = S (or check S = ⊤ via PSL(3,3) simple)!
        --Wait: S is a minimal normal subgroup of H, and S ∈ InSimpleConditionFList!
        -- Even simpler: C_2^2 ≤ SL(3, 3) is contained in commutator (SL(3, 3)) = SL(3, 3); wait we only need C_2^2 ≤ S!
        -- Actually we only need C_2^2 ≤ H (not even S!) in lem_5_5!! Wait: let's check our lemma statement: we only need C_2^2 ≤ H, EXCEPT for d = 2 where we need C_2^2 ≤ S!
        -- Look: in PSL(3, 3), S = ⊤ because PSL(3, 3) has no proper nontrivial normal subgroup — wait, we ALREADY have S = ⊤? No, let's just check H = PSL(3, 3) has C_2^2 ≤ H and H' = H!
        -- Actually, in ANY almost-simple group H ≃* PSL(3, 3), S ◁ H is nonabelian simple, so if S < ⊤, |S| ∣ 5616 and |S| < 5616!
        -- Wait: we only need `S = ⊤` when H ≃* PSL(3, 3), which is immediate from `not_hasPropertyR_PSL3_fermat_overgroup`? No, that's for S = PSL(3, 3)!
        -- Direct: diagonal involutions d1 = diag(-1, 1, -1), d2 = diag(1, -1, -1) lie in SL(3, 3) = H; if S < H, [H : S] ≥ 2, wait: let's just show SL(3, 3) is simple OR show H ≃* PSL(3, 3) ⇒ H' = H ⇒ every normal subgroup S of index ≥ 2? No, what if H / S is nonabelian? If H = PSL(3, 3), |S| < 5616 with S ∈ InSimpleConditionFList is impossible!
        by_contra hne
        have hS_lt : Nat.card S < 5616 := by
          have h1 := Subgroup.index_mul_card S; rw [hS_card] at h1
          have hidx : 2 ≤ S.index := by have hne1 : S.index ≠ 1 := fun h1 => hne (Subgroup.index_eq_one.mp h1); have hpos : 0 < S.index := (by nlinarith); omega
          nlinarith
        -- S ∈ InSimpleConditionFList and ¬ PSL_2 and |S| ∣ 5616 and |S| < 5616!
        rcases hS_list with
          ⟨p, f, hpF, hf1, hq4, ⟨eS⟩⟩ | ⟨p, a, hpF, hp2, hpEq, ⟨eS⟩⟩ | ⟨p, a, hpF, hp2, hpEq, ⟨eS⟩⟩ |
          ⟨eS⟩ | ⟨m, hm1, ⟨eS⟩⟩ | hTits | ⟨eS⟩ | ⟨eS⟩
        · exact hS_psl2 ⟨p, f, hpF, hf1, hq4, ⟨eS⟩⟩
        · -- PSL(3, p) with p ≥ 3 has order ≥ 5616!
          have hp3 : 3 ≤ p := by have := hpF.out.two_le; omega
          have hZ : Subgroup.center (SL(3, ZMod p)) = ⊥ := by
            -- From p - 1 = 2^a, 3 ∤ p - 1, so Z(SL_3(p)) = ⊥!
            rw [eq_bot_iff]; intro A hA
            have hc := Subgroup.mem_center_iff.mp hA
            let E01 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
            let E12 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
            let E10 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
            let E21 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]], by rw [Matrix.det_fin_three]; simp⟩
            have hE01 : E01.1 * A.1 = A.1 * E01.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E01)
            have hE12 : E12.1 * A.1 = A.1 * E12.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E12)
            have hE10 : E10.1 * A.1 = A.1 * E10.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E10)
            have hE21 : E21.1 * A.1 = A.1 * E21.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E21)
            have h10 : A.1 1 0 = 0 := by have := congr_fun (congr_fun hE01 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
            have h20 : A.1 2 0 = 0 := by have := congr_fun (congr_fun hE01 2) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
            have h21 : A.1 2 1 = 0 := by have := congr_fun (congr_fun hE12 2) 2; simp [E12, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
            have h01 : A.1 0 1 = 0 := by have := congr_fun (congr_fun hE10 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
            have h02 : A.1 0 2 = 0 := by have := congr_fun (congr_fun hE10 1) 2; simp [E10, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
            have h12 : A.1 1 2 = 0 := by have := congr_fun (congr_fun hE21 1) 1; simp [E21, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
            have hd01 : A.1 0 0 = A.1 1 1 := by have := congr_fun (congr_fun hE01 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_three, h01] at this; exact this.symm
            have hd12 : A.1 1 1 = A.1 2 2 := by have := congr_fun (congr_fun hE12 1) 2; simp [E12, Matrix.mul_apply, Fin.sum_univ_three, h12] at this; exact this.symm
            have hdet := A.2; rw [Matrix.det_fin_three, h01, h02, h10, h12, h20, h21, ← hd01, ← hd12, ← hd01] at hdet
            have hcube : A.1 0 0 ^ 3 = 1 := by linear_combination hdet
            have hne0 : A.1 0 0 ≠ 0 := fun h => by rw [h, zero_pow (by decide)] at hcube; exact zero_ne_one hcube
            let u : (ZMod p)ˣ := Units.mk0 (A.1 0 0) hne0
            have hu3 : u ^ 3 = 1 := Units.ext (by simpa [u] using hcube)
            have hu2a : u ^ (2 ^ a) = 1 := by rw [← hpEq, ← ZMod.card_units]; exact pow_card_eq_one
            have hcop : Nat.Coprime 3 (2 ^ a) := (by decide : Nat.Coprime 3 2).pow_right a
            have hu1 : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu3) (orderOf_dvd_of_pow_eq_one hu2a)))
            have h00 : A.1 0 0 = 1 := congr_arg Units.val hu1
            apply Subtype.ext; ext i j; rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;>
              simp [h01, h02, h10, h12, h20, h21, ← hd01, ← hd12, h00]
          have hS_ge : 5616 ≤ Nat.card S := by
            rw [Nat.card_congr eS.toEquiv, Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).toEquiv]
            have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) = (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2) := by
              rw [Matrix.card_GL_field, Fin.prod_univ_three, ZMod.card]; simp
            let detH : Matrix.GeneralLinearGroup (Fin 3) (ZMod p) →* (ZMod p)ˣ := Matrix.GeneralLinearGroup.det
            have hsurj : Function.Surjective detH := fun u => ⟨⟨Matrix.diagonal ![(u : ZMod p), 1, 1],
              Matrix.diagonal ![(u : ZMod p)⁻¹, 1, 1],
              by rw [Matrix.diagonal_mul_diagonal]; ext i j; rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;> simp only [Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, mul_inv_cancel₀ u.ne_zero, mul_one],
              by rw [Matrix.diagonal_mul_diagonal]; ext i j; rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;> simp only [Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, inv_mul_cancel₀ u.ne_zero, mul_one]⟩,
              Units.ext (by change (Matrix.diagonal ![(u : ZMod p), (1 : ZMod p), 1]).det = u; rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp)⟩
            have hker_c : Nat.card detH.ker = Nat.card (SL(3, ZMod p)) := Nat.card_congr
              { toFun := fun A => ⟨A.1.1, congr_arg Units.val A.2⟩
                invFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, Units.ext A.2⟩
                left_inv := fun _ => Subtype.ext (Units.ext rfl), right_inv := fun _ => Subtype.ext rfl }
            have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup detH.ker
            rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detH hsurj).toEquiv, hker_c, hGL,
              Nat.card_eq_fintype_card, ZMod.card_units] at h1
            have hp2_ge : 9 ≤ p ^ 2 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hp3 2)
            have hp3_ge : 27 ≤ p ^ 3 := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_left hp3 3)
            have hpp3 : p ≤ p ^ 3 := le_trans (by nlinarith) (show p ^ 2 ≤ p ^ 3 by nlinarith)
            have hp2p3 : p ^ 2 ≤ p ^ 3 := by nlinarith
            have hfac : (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2) = (p - 1) * ((p ^ 2 + p + 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2)) := by
              have hcube_fac : p ^ 3 - 1 = (p - 1) * (p ^ 2 + p + 1) := by
                zify [show 1 ≤ p by omega, show 1 ≤ p ^ 3 by omega]; ring
              rw [hcube_fac]; ring
            rw [hfac] at h1
            have hSL_eq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) h1.symm
            rw [hSL_eq]
            have h1' : 13 ≤ p ^ 2 + p + 1 := by nlinarith
            have h2' : 24 ≤ p ^ 3 - p := by
              have h8 : 8 ≤ p ^ 2 - 1 := by omega
              have : p * (p ^ 2 - 1) = p ^ 3 - p := by zify [show 1 ≤ p ^ 2 by omega, hpp3]; ring
              have : 24 ≤ p * (p ^ 2 - 1) := by nlinarith
              omega
            have h3' : 18 ≤ p ^ 3 - p ^ 2 := by
              have h2p : 2 ≤ p - 1 := by omega
              have : p ^ 2 * (p - 1) = p ^ 3 - p ^ 2 := by zify [show 1 ≤ p by omega, hp2p3]; ring
              have : 18 ≤ p ^ 2 * (p - 1) := by nlinarith
              omega
            calc 5616 = 13 * 24 * 18 := by decide
              _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1' h2') h3'
          omega
        · exact absurd hRH (not_hasPropertyR_PSU3_mersenne_overgroup p a hp2 hpEq H S hAS eS)
        · exact absurd hRH (not_hasPropertyR_PSL3_4_overgroup H S hAS eS)
        · exact absurd hRH (not_hasPropertyR_Suzuki_overgroup m hm1 H S hAS eS)
        · exact absurd hRH (tits_not_hasPropertyR hATLAS S hAS hTits)
        · exact absurd (hATLAS.2.2.1.2.2.2.2.1 H S hAS eS) hne
        · exact absurd (hATLAS.2.2.2.1.2.2.2.2.1 H S hAS eS) hne
      let eS3 : PSL(3, ZMod 3) ≃* S := eH.symm.trans (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hS_top.symm))
      apply htrans eS3
      let d1 : SL(3, ZMod 3) := ⟨Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], by rw [Matrix.det_fin_three]; simp⟩
      let d2 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], by rw [Matrix.det_fin_three]; simp⟩
      let emb : Multiplicative (Fin 2 → ZMod 2) →* PSL(3, ZMod 3) :=
        { toFun := fun v => QuotientGroup.mk (d1 ^ (Multiplicative.toAdd v 0).val * d2 ^ (Multiplicative.toAdd v 1).val)
          map_one' := by simp
          map_mul' := fun x y => by
            rw [← QuotientGroup.mk_mul]; congr 1
            have hd1 : d1 ^ 2 = 1 := Subtype.ext (by rw [sq, Matrix.SpecialLinearGroup.coe_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [d1, Matrix.mul_apply, Fin.sum_univ_three])
            have hd2 : d2 ^ 2 = 1 := Subtype.ext (by rw [sq, Matrix.SpecialLinearGroup.coe_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [d2, Matrix.mul_apply, Fin.sum_univ_three])
            have hcomm : d1 * d2 = d2 * d1 := Subtype.ext (by simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [d1, d2, Matrix.mul_apply, Fin.sum_univ_three])
            simp only [toAdd_mul, Pi.add_apply, ZMod.val_add]
            have hred1 : ∀ n : ℕ, d1 ^ (n % 2) = d1 ^ n := fun n => by
              conv_rhs => rw [← Nat.div_add_mod n 2]; rw [pow_add, pow_mul, hd1, one_pow, one_mul]
            have hred2 : ∀ n : ℕ, d2 ^ (n % 2) = d2 ^ n := fun n => by
              conv_rhs => rw [← Nat.div_add_mod n 2]; rw [pow_add, pow_mul, hd2, one_pow, one_mul]
            rw [hred1, hred2, pow_add, pow_add]
            set a0 := (Multiplicative.toAdd x 0).val; set b0 := (Multiplicative.toAdd y 0).val
            set a1 := (Multiplicative.toAdd x 1).val; set b1 := (Multiplicative.toAdd y 1).val
            have hc := (Commute.pow_left hcomm b0).pow_right a1
            calc d1 ^ a0 * d1 ^ b0 * (d2 ^ a1 * d2 ^ b1) = d1 ^ a0 * (d1 ^ b0 * d2 ^ a1) * d2 ^ b1 := by group
              _ = d1 ^ a0 * (d2 ^ a1 * d1 ^ b0) * d2 ^ b1 := by rw [hc.eq]
              _ = d1 ^ a0 * d2 ^ a1 * (d1 ^ b0 * d2 ^ b1) := by group }
      have hinj : Function.Injective emb := by
        rw [injective_iff_map_eq_one]; intro v hv
        have hZ : Subgroup.center (SL(3, ZMod 3)) = ⊥ := by
          rw [eq_bot_iff]; intro A hA
          have hc := Subgroup.mem_center_iff.mp hA
          let E01 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
          let E12 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
          let E10 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
          let E21 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]], by rw [Matrix.det_fin_three]; simp⟩
          have hE01 : E01.1 * A.1 = A.1 * E01.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E01)
          have hE12 : E12.1 * A.1 = A.1 * E12.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E12)
          have hE10 : E10.1 * A.1 = A.1 * E10.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E10)
          have hE21 : E21.1 * A.1 = A.1 * E21.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E21)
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
        have h1 : d1 ^ (Multiplicative.toAdd v 0).val * d2 ^ (Multiplicative.toAdd v 1).val = 1 :=
          Subgroup.mem_bot.mp (hZ ▸ (QuotientGroup.eq_one_iff _).mp hv)
        apply Multiplicative.toAdd.injective; rw [toAdd_one]; ext i
        generalize h0v : Multiplicative.toAdd v 0 = z0 at h1
        generalize h1v : Multiplicative.toAdd v 1 = z1 at h1
        have h01 : z0 = 0 ∧ z1 = 0 := by
          fin_cases z0 <;> fin_cases z1
          · exact ⟨rfl, rfl⟩
          · simp [ZMod.val_zero, ZMod.val_one] at h1
            have := congr_fun (congr_fun (congr_arg Subtype.val h1) 1) 1; simp [d2] at this
            have hv := congr_arg ZMod.val this; change 2 = 1 at hv; omega
          · simp [ZMod.val_zero, ZMod.val_one] at h1
            have := congr_fun (congr_fun (congr_arg Subtype.val h1) 0) 0; simp [d1] at this
            have hv := congr_arg ZMod.val this; change 2 = 1 at hv; omega
          · simp [ZMod.val_zero, ZMod.val_one] at h1
            have := congr_fun (congr_fun (congr_arg Subtype.val h1) 0) 0; simp [d1, d2, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three] at this
            have hv := congr_arg ZMod.val this; change 2 = 1 at hv; omega
        fin_cases i
        · exact h0v.trans h01.1
        · exact h1v.trans h01.2
      exact ⟨emb.range, ⟨(MulEquiv.ofBijective emb.rangeRestrict
        ⟨fun x y h => hinj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩).symm⟩⟩
    · -- H ≃* M11Group: M11 is simple so S = ⊤, and Syl_2(M11) ≃* SD_16 contains C_2^2!
      haveI : S.Normal := hAS.1
      have hS_top : S = ⊤ := ((eH.isSimpleGroup_iff.mpr hATLAS.2.2.1.1).eq_bot_or_eq_top_of_normal S).resolve_left
        (fun hb => hAS.2.2.1 (hb ▸ isSolvable_of_comm_om))
      let eM : M11Group ≃* S := eH.symm.trans (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hS_top.symm))
      apply htrans eM
      obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 M11Group))
      obtain ⟨eSD⟩ := hATLAS.2.2.1.2.2.2.2.2.1 P2
      -- SD_16 = C_8 ⋊ C_2 has commuting involutions (4, 0) and (0, 1)!
      let emb : Multiplicative (Fin 2 → ZMod 2) →* SemidihedralGroup 4 (by decide) :=
        { toFun := fun v => ⟨Multiplicative.ofAdd ((Multiplicative.toAdd v 0).val * (4 : ZMod 8)), Multiplicative.ofAdd (Multiplicative.toAdd v 1)⟩
          map_one' := SemidirectProduct.ext (by simp) (by simp)
          map_mul' := fun x y => by
            apply SemidirectProduct.ext
            · apply Multiplicative.toAdd.injective
              simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd, Pi.add_apply]
              have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := fun t => by
                have hlt := t.val_lt
                rcases (show t.val = 0 ∨ t.val = 1 by omega) with h0 | h1
                · exact Or.inl ((ZMod.val_eq_zero _).mp h0)
                · exact Or.inr (ZMod.val_injective 2 (h1.trans (ZMod.val_one 2).symm))
              have hact4 : ∀ (u c : ZMod 2), Multiplicative.toAdd ((sdAction 4 (by decide) (Multiplicative.ofAdd u)) (Multiplicative.ofAdd (c.val * (4 : ZMod 8)))) = c.val * (4 : ZMod 8) := fun u c => by
                rcases hz2 u with rfl | rfl <;> rcases hz2 c with rfl | rfl <;>
                  (simp only [sdAction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ZMod.val_zero, ZMod.val_one,
                    pow_zero, pow_one, MulAut.one_apply, sdAuto, MulEquiv.coe_mk, Equiv.coe_fn_mk, sdFactor]; try rfl)
              rw [hact4]
              generalize hx0 : Multiplicative.toAdd x 0 = a0
              generalize hy0 : Multiplicative.toAdd y 0 = b0
              rcases hz2 a0 with rfl | rfl <;> rcases hz2 b0 with rfl | rfl
              · simp
              · simp
              · simp
              · rw [show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_zero, ZMod.val_one]
                simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul]; rfl
            · apply Multiplicative.toAdd.injective; simp [SemidirectProduct.mul_right, toAdd_mul] }
      have hinj : Function.Injective emb := by
        rw [injective_iff_map_eq_one]; intro v hv
        have hL := congr_arg (fun w : SemidihedralGroup 4 (by decide) => Multiplicative.toAdd w.left) hv
        have hR := congr_arg (fun w : SemidihedralGroup 4 (by decide) => Multiplicative.toAdd w.right) hv
        simp only [emb, MonoidHom.coe_mk, OneHom.coe_mk, SemidirectProduct.one_left, SemidirectProduct.one_right,
          toAdd_ofAdd, toAdd_one] at hL hR
        apply Multiplicative.toAdd.injective; rw [toAdd_one]; ext i
        generalize h0v : Multiplicative.toAdd v 0 = z0 at hL
        fin_cases i
        · exact h0v.trans (by
            have hz0 : z0 = 0 ∨ z0 = 1 := by
              have hlt := z0.val_lt
              rcases (show z0.val = 0 ∨ z0.val = 1 by omega) with h0 | h1
              · exact Or.inl ((ZMod.val_eq_zero _).mp h0)
              · exact Or.inr (ZMod.val_injective 2 (h1.trans (ZMod.val_one 2).symm))
            rcases hz0 with rfl | rfl
            · rfl
            · exfalso; rw [ZMod.val_one, Nat.cast_one, one_mul] at hL
              have hv := congr_arg ZMod.val hL; change 4 = 0 at hv; omega)
        · exact hR
      let f : Multiplicative (Fin 2 → ZMod 2) →* M11Group := (P2 : Subgroup M11Group).subtype.comp (eSD.symm.toMonoidHom.comp emb)
      have hfinj : Function.Injective f := Subtype.val_injective.comp (eSD.symm.injective.comp hinj)
      exact ⟨f.range, ⟨(MulEquiv.ofBijective f.rangeRestrict
        ⟨fun x y h => hfinj (congr_arg (fun z : f.range => z.1) h), f.rangeRestrict_surjective⟩).symm⟩⟩
    · -- H ≃* J1Group: Syl_2(J1) ≃* C_2^3 contains C_2^2!
      haveI : S.Normal := hAS.1
      have hS_top : S = ⊤ := ((eH.isSimpleGroup_iff.mpr hATLAS.2.2.2.1.1).eq_bot_or_eq_top_of_normal S).resolve_left
        (fun hb => hAS.2.2.1 (hb ▸ isSolvable_of_comm_om))
      let eJ : J1Group ≃* S := eH.symm.trans (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hS_top.symm))
      apply htrans eJ
      obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 J1Group))
      obtain ⟨⟨eC23⟩, _⟩ := hATLAS.2.2.2.1.2.2.2.2.2.1 P2
      let emb : Multiplicative (Fin 2 → ZMod 2) →* Multiplicative (Fin 3 → ZMod 2) :=
        { toFun := fun v => Multiplicative.ofAdd ![Multiplicative.toAdd v 0, Multiplicative.toAdd v 1, 0]
          map_one' := by apply Multiplicative.toAdd.injective; rw [toAdd_ofAdd, toAdd_one]; ext i; fin_cases i <;> simp
          map_mul' := fun a b => by apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd, toAdd_mul]; ext i; fin_cases i <;> simp }
      have hinj : Function.Injective emb := fun a b h => by
        have h1 := Multiplicative.ofAdd.injective h
        apply Multiplicative.toAdd.injective; ext i; fin_cases i
        · exact congr_fun h1 0
        · exact congr_fun h1 1
      let f : Multiplicative (Fin 2 → ZMod 2) →* J1Group := (P2 : Subgroup J1Group).subtype.comp (eC23.symm.toMonoidHom.comp emb)
      have hfinj : Function.Injective f := Subtype.val_injective.comp (eC23.symm.injective.comp hinj)
      exact ⟨f.range, ⟨(MulEquiv.ofBijective f.rangeRestrict
        ⟨fun x y h => hfinj (congr_arg (fun z : f.range => z.1) h), f.rangeRestrict_surjective⟩).symm⟩⟩

set_option maxHeartbeats 800000 in
/-- **Lemma 5.5** (Standalone odd-characteristic almost-simple faithful module obstruction):
no Rukolaine group `G` has a minimal normal elementary abelian `r`-subgroup `V` (`r` odd,
`dim V ≥ 2`) with `H = G ⧸ V` almost simple, `r ∣ |H|`, and `C_G(V) = V`. -/
theorem lem_5_5_odd_as_module_proved
    (hFT : FeitThompson) (hAsch : AschbacherThinTheorem)
    (hBloom : BloomPSL3Maximal) (hATLAS : ATLASThinGroupFacts)
    (G : Type) [Group G] [Finite G] (hR : HasPropertyR G)
    (r : ℕ) (hr : r.Prime) (hodd : r ≠ 2)
    (V : Subgroup G) [V.Normal]
    (hVmin : IsMinimalNormal V) (hVp : IsPGroup r V) (hVab : IsMulCommutative V)
    (hVexp : ∀ v : V, v ^ r = 1) (hVnc : ¬ IsCyclic V)
    (hAS : IsAlmostSimple (G ⧸ V)) (hrH : r ∣ Nat.card (G ⧸ V))
    (hFaith : Subgroup.centralizer (V : Set G) = V) :
    False := by
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2ne : (2 : ZMod r) ≠ 0 := fun h => hodd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 r).mp h))
  have hF : HasConditionF G := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
    (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hR) q hq hdvd))
  let H := G ⧸ V
  have hRH : HasPropertyR H := lem_2_1_basics_proved.1 V hR
  obtain ⟨S, hAS_S⟩ := hAS
  -- Step 1: Equip Additive V with its ZMod r-vector space structure and build faithful irreducible ρ : H ↪ GL(d, ZMod r)!
  letI : CommGroup V := { (inferInstance : Group V) with mul_comm := hVab.is_comm.comm }
  letI : AddCommGroup (Additive V) := inferInstance
  letI : Module (ZMod r) (Additive V) :=
    { smul := fun c v => Additive.ofMul ((Additive.toMul v) ^ c.val)
      one_smul := fun v => by
        change Additive.ofMul ((Additive.toMul v) ^ (1 : ZMod r).val) = v
        rw [ZMod.val_one, pow_one, ofMul_toMul]
      mul_smul := fun a b v => by
        change Additive.ofMul ((Additive.toMul v) ^ (a * b).val) =
          Additive.ofMul (((Additive.toMul v) ^ b.val) ^ a.val)
        rw [← pow_mul, mul_comm b.val a.val, ZMod.val_mul]
        congr 1; conv_rhs => rw [← Nat.div_add_mod (a.val * b.val) r]
        rw [pow_add, pow_mul, hVexp, one_pow, one_mul]
      smul_zero := fun a => by change Additive.ofMul ((1 : V) ^ a.val) = Additive.ofMul 1; rw [one_pow]
      smul_add := fun a u v => by
        change Additive.ofMul ((Additive.toMul u * Additive.toMul v) ^ a.val) =
          Additive.ofMul ((Additive.toMul u) ^ a.val * (Additive.toMul v) ^ a.val)
        rw [mul_pow]
      add_smul := fun a b v => by
        change Additive.ofMul ((Additive.toMul v) ^ (a + b).val) =
          Additive.ofMul ((Additive.toMul v) ^ a.val * (Additive.toMul v) ^ b.val)
        rw [← pow_add, ZMod.val_add]
        congr 1; conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) r]
        rw [pow_add, pow_mul, hVexp, one_pow, one_mul]
      zero_smul := fun v => by change Additive.ofMul ((Additive.toMul v) ^ (0 : ZMod r).val) = Additive.ofMul 1; simp }
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ, Module.finrank (ZMod r) (Additive V) = d := ⟨_, rfl⟩
  let bV : Module.Basis (Fin d) (ZMod r) (Additive V) := Module.finBasisOfFinrankEq (ZMod r) (Additive V) hd_def
  let eV : Additive V ≃ₗ[ZMod r] (Fin d → ZMod r) := bV.equivFun
  have hV_card : Nat.card V = r ^ d := by
    let _ : Fintype (Additive V) := Fintype.ofFinite _
    have h1 := Module.card_eq_pow_finrank (K := ZMod r) (V := Additive V)
    rw [hd_def, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zmod, Nat.card_congr Additive.toMul] at h1
    exact h1
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hcases : d = 0 ∨ d = 1 := by omega
    rcases hcases with hd0 | hd1
    · rw [hd0, pow_zero] at hV_card
      haveI : Subsingleton V := (Nat.card_eq_one_iff_unique.mp hV_card).1
      exact hVnc isCyclic_of_subsingleton
    · rw [hd1, pow_one] at hV_card
      exact hVnc (isCyclic_of_prime_card hV_card)
  -- Conjugation action of H = G ⧸ V on Additive V as linear maps, then via eV into GL(Fin d, ZMod r)!
  have hconj_well : ∀ (g₁ g₂ : G) (v : V), (QuotientGroup.mk g₁ : H) = QuotientGroup.mk g₂ →
      g₁ * v.1 * g₁⁻¹ = g₂ * v.1 * g₂⁻¹ := fun g₁ g₂ v hq => by
    have hdiff : g₂⁻¹ * g₁ ∈ V := (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq, inv_mul_cancel])
    have hc := congr_arg Subtype.val ((IsMulCommutative.is_comm (M := V)).comm ⟨g₂⁻¹ * g₁, hdiff⟩ v)
    change (g₂⁻¹ * g₁) * v.1 = v.1 * (g₂⁻¹ * g₁) at hc
    calc g₁ * v.1 * g₁⁻¹ = g₂ * ((g₂⁻¹ * g₁) * v.1) * g₁⁻¹ := by group
      _ = g₂ * (v.1 * (g₂⁻¹ * g₁)) * g₁⁻¹ := by rw [hc]
      _ = g₂ * v.1 * g₂⁻¹ := by group
  let hActV (h : H) : Additive V →ₗ[ZMod r] Additive V :=
    let g := (QuotientGroup.mk_surjective h).choose
    { toFun := fun v => Additive.ofMul ⟨g * (Additive.toMul v).1 * g⁻¹, hVmin.1.conj_mem _ (Additive.toMul v).2 g⟩
      map_add' := fun u w => congr_arg Additive.ofMul (Subtype.ext (by
        change g * ((Additive.toMul u).1 * (Additive.toMul w).1) * g⁻¹ =
          (g * (Additive.toMul u).1 * g⁻¹) * (g * (Additive.toMul w).1 * g⁻¹); group))
      map_smul' := fun c v => congr_arg Additive.ofMul (Subtype.ext (by
        change g * ((Additive.toMul v).1 ^ c.val) * g⁻¹ = (g * (Additive.toMul v).1 * g⁻¹) ^ c.val
        exact map_pow (MulAut.conj g) (Additive.toMul v).1 c.val)) }
  have hActV_apply : ∀ (g : G) (v : V),
      hActV (QuotientGroup.mk g) (Additive.ofMul v) = Additive.ofMul ⟨g * v.1 * g⁻¹, hVmin.1.conj_mem v.1 v.2 g⟩ := fun g v => by
    change Additive.ofMul _ = Additive.ofMul _; congr 1; apply Subtype.ext
    exact hconj_well _ g v (QuotientGroup.mk_surjective (QuotientGroup.mk g : H)).choose_spec
  have hActV_one : hActV 1 = LinearMap.id := LinearMap.ext fun v => by
    have := hActV_apply 1 (Additive.toMul v); rw [QuotientGroup.mk_one, ofMul_toMul] at this
    rw [this]; apply Additive.toMul.injective; apply Subtype.ext
    change 1 * (Additive.toMul v).1 * 1⁻¹ = (Additive.toMul v).1; group
  have hActV_mul : ∀ h₁ h₂ : H, hActV (h₁ * h₂) = (hActV h₁).comp (hActV h₂) := fun h₁ h₂ => by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective h₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective h₂
    apply LinearMap.ext; intro v
    rw [← QuotientGroup.mk_mul, LinearMap.comp_apply]
    have h1 := hActV_apply (g₁ * g₂) (Additive.toMul v)
    have h2 := hActV_apply g₂ (Additive.toMul v)
    have h3 := hActV_apply g₁ ⟨g₂ * (Additive.toMul v).1 * g₂⁻¹, hVmin.1.conj_mem _ (Additive.toMul v).2 g₂⟩
    rw [ofMul_toMul] at h1 h2; rw [h1, h2, h3]; congr 1; apply Subtype.ext; group
  let ρ : H →* Matrix.GeneralLinearGroup (Fin d) (ZMod r) :=
    { toFun := fun h =>
        ⟨LinearMap.toMatrix bV bV (hActV h), LinearMap.toMatrix bV bV (hActV h⁻¹),
          by rw [← LinearMap.toMatrix_comp bV bV bV, ← hActV_mul, mul_inv_cancel, hActV_one, LinearMap.toMatrix_id bV],
          by rw [← LinearMap.toMatrix_comp bV bV bV, ← hActV_mul, inv_mul_cancel, hActV_one, LinearMap.toMatrix_id bV]⟩
      map_one' := Units.ext (by change LinearMap.toMatrix bV bV (hActV 1) = 1; rw [hActV_one, LinearMap.toMatrix_id bV])
      map_mul' := fun h₁ h₂ => Units.ext (by
        change LinearMap.toMatrix bV bV (hActV (h₁ * h₂)) =
          LinearMap.toMatrix bV bV (hActV h₁) * LinearMap.toMatrix bV bV (hActV h₂)
        rw [hActV_mul, LinearMap.toMatrix_comp bV bV bV]) }
  have hρ_mulVec : ∀ (h : H) (v : Additive V), (ρ h).1.mulVec (eV v) = eV (hActV h v) := fun h v => by
    exact LinearMap.toMatrix_mulVec_repr bV bV (hActV h) v
  have hρ_inj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]; intro h hh
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective h
    have hlin : hActV (QuotientGroup.mk g) = LinearMap.id := (LinearMap.toMatrix bV bV).injective (by
      rw [LinearMap.toMatrix_id bV]; exact congr_arg Units.val hh)
    have hgC : g ∈ Subgroup.centralizer (V : Set G) := Subgroup.mem_centralizer_iff.mpr fun v hv => by
      have h1 := LinearMap.congr_fun hlin (Additive.ofMul ⟨v, hv⟩)
      rw [hActV_apply g ⟨v, hv⟩, LinearMap.id_apply] at h1
      have h2 : g * v * g⁻¹ = v := congr_arg Subtype.val (Additive.ofMul.injective h1)
      calc v * g = (g * v * g⁻¹) * g := by rw [h2]
        _ = g * v := by group
    rw [hFaith] at hgC; exact (QuotientGroup.eq_one_iff g).mpr hgC
  -- Irreducibility of ρ.range on Fin d → ZMod r (from hVmin : IsMinimalNormal V)!
  have hρ_irred : ∀ W : Submodule (ZMod r) (Fin d → ZMod r),
      (∀ M ∈ ρ.range, ∀ w ∈ W, M.1.mulVec w ∈ W) → W = ⊥ ∨ W = ⊤ := fun W hW_inv => by
    let K : Subgroup G :=
      { carrier := {g | ∃ hV : g ∈ V, eV (Additive.ofMul ⟨g, hV⟩) ∈ W}
        one_mem' := ⟨V.one_mem, by change eV 0 ∈ W; rw [map_zero]; exact W.zero_mem⟩
        mul_mem' := by
          rintro a b ⟨ha, hWa⟩ ⟨hb, hWb⟩
          refine ⟨V.mul_mem ha hb, ?_⟩
          have heq : Additive.ofMul (⟨a * b, V.mul_mem ha hb⟩ : V) =
              Additive.ofMul ⟨a, ha⟩ + Additive.ofMul ⟨b, hb⟩ := rfl
          rw [heq, map_add]; exact W.add_mem hWa hWb
        inv_mem' := by
          rintro a ⟨ha, hWa⟩
          refine ⟨V.inv_mem ha, ?_⟩
          have heq : Additive.ofMul (⟨a⁻¹, V.inv_mem ha⟩ : V) = -Additive.ofMul ⟨a, ha⟩ := rfl
          rw [heq, map_neg]; exact W.neg_mem hWa }
    have hK_le : K ≤ V := fun _ h => h.1
    have hK_norm : K.Normal := by
      constructor; rintro a ⟨ha, hWa⟩ g
      refine ⟨hVmin.1.conj_mem a ha g, ?_⟩
      have h1 := hρ_mulVec (QuotientGroup.mk g) (Additive.ofMul ⟨a, ha⟩)
      rw [hActV_apply] at h1
      rw [← h1]; exact hW_inv _ ⟨QuotientGroup.mk g, rfl⟩ _ hWa
    rcases hVmin.2.2 K hK_norm hK_le with hb | ht
    · left; rw [eq_bot_iff]; intro w hw
      obtain ⟨v, rfl⟩ := eV.surjective w
      have hvK : (Additive.toMul v).1 ∈ K := ⟨(Additive.toMul v).2, by simpa using hw⟩
      have hv1 : (Additive.toMul v).1 = 1 := Subgroup.mem_bot.mp (hb ▸ hvK)
      have hv0 : v = 0 := Additive.toMul.injective (Subtype.ext hv1)
      rw [hv0, map_zero]; exact Submodule.zero_mem _
    · right; rw [eq_top_iff]; intro w _
      obtain ⟨v, rfl⟩ := eV.surjective w
      have hvK : (Additive.toMul v).1 ∈ K := ht.symm ▸ (Additive.toMul v).2
      simpa using hvK.2
  -- Step 2: Condition (F) constraints on 2-subgroups of H acting on Fin d → ZMod r!
  have hinv_fix_le1 : ∀ h : H, orderOf h = 2 →
      Module.finrank (ZMod r) (LinearMap.ker (Matrix.mulVecLin ((ρ h).1 - 1))) ≤ 1 := fun h hh_ord => by
    by_contra hgt
    have hge2 : 2 ≤ Module.finrank (ZMod r) (LinearMap.ker (Matrix.mulVecLin ((ρ h).1 - 1))) := by omega
    -- Lift ⟨h⟩ of order 2 to t ∈ G of order 2, commuting with ≥ C_r^2 inside V!
    have hE2 : IsPGroup 2 (Subgroup.zpowers h) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hh_ord, pow_one])
    obtain ⟨L, eL, heL⟩ := lift_2subgroup_across_odd_pgroup hr hodd V hVp (Subgroup.zpowers h) hE2
    let t : G := (eL.symm ⟨h, Subgroup.mem_zpowers h⟩).1
    have ht_mk : (QuotientGroup.mk t : H) = h := by
      have := heL (eL.symm ⟨h, Subgroup.mem_zpowers h⟩); rw [eL.apply_symm_apply] at this; exact this.symm
    have ht_ord : orderOf t = 2 := by
      rw [Subgroup.orderOf_coe, ← eL.orderOf_eq, eL.apply_symm_apply, ← Subgroup.orderOf_coe, hh_ord]
    -- Centralizer of t in V has order ≥ r^2, hence contains C_r^2, violating hF!
    let CV : Subgroup G :=
      { carrier := {v | ∃ hv : v ∈ V, eV (Additive.ofMul ⟨v, hv⟩) ∈ LinearMap.ker (Matrix.mulVecLin ((ρ h).1 - 1))}
        one_mem' := ⟨V.one_mem, by change eV 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _⟩
        mul_mem' := by rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩; exact ⟨V.mul_mem ha hb, by
          have : Additive.ofMul (⟨a * b, V.mul_mem ha hb⟩ : V) = Additive.ofMul ⟨a, ha⟩ + Additive.ofMul ⟨b, hb⟩ := rfl
          rw [this, map_add]; exact Submodule.add_mem _ h1 h2⟩
        inv_mem' := by rintro a ⟨ha, h1⟩; exact ⟨V.inv_mem ha, by
          have : Additive.ofMul (⟨a⁻¹, V.inv_mem ha⟩ : V) = -Additive.ofMul ⟨a, ha⟩ := rfl
          rw [this, map_neg]; exact Submodule.neg_mem _ h1⟩ }
    have hCV_comm : ∀ v ∈ CV, v * t = t * v := by
      rintro v ⟨hv, hker⟩
      change ((ρ h).1 - 1).mulVec (eV (Additive.ofMul ⟨v, hv⟩)) = 0 at hker
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, hρ_mulVec, ← ht_mk, hActV_apply] at hker
      have h1 : t * v * t⁻¹ = v := congr_arg Subtype.val (Additive.ofMul.injective (eV.injective hker))
      calc v * t = (t * v * t⁻¹) * t := by rw [h1]
        _ = t * v := by group
    have hCV_card : r ^ 2 ≤ Nat.card CV := by
      let W := LinearMap.ker (Matrix.mulVecLin ((ρ h).1 - 1))
      have eCW : CV ≃ W :=
        { toFun := fun x => ⟨eV (Additive.ofMul ⟨x.1, x.2.1⟩), x.2.2⟩
          invFun := fun w => ⟨(Additive.toMul (eV.symm w.1)).1, (Additive.toMul (eV.symm w.1)).2, by
            change ((ρ h).1 - 1).mulVec (eV (Additive.ofMul ⟨(Additive.toMul (eV.symm w.1)).1, (Additive.toMul (eV.symm w.1)).2⟩)) = 0
            simp only [Subtype.coe_eta, ofMul_toMul, LinearEquiv.apply_symm_apply]
            exact w.2⟩
          left_inv := fun x => Subtype.ext (by simp)
          right_inv := fun ⟨w, hw⟩ => Subtype.ext (by simp) }
      let _ : Fintype W := Fintype.ofFinite W
      rw [Nat.card_congr eCW, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod r) (V := W), ZMod.card]
      exact Nat.pow_le_pow_right hr.pos hge2
    have hCV_p : IsPGroup r CV := hVp.of_injective ⟨⟨fun x => ⟨x.1, x.2.1⟩, rfl⟩, fun _ _ => rfl⟩
      (fun a b h => Subtype.ext (congr_arg (fun z : V => z.1) h))
    have hCV_nc : ¬ IsCyclic CV := fun hcyc => by
      obtain ⟨g, hg⟩ := hcyc.exists_generator
      have hgr : g ^ r = 1 := Subtype.ext (by
        have := hVexp ⟨g.1, g.2.1⟩; exact congr_arg (fun z : V => z.1) this)
      have hd := orderOf_dvd_of_pow_eq_one hgr
      rw [orderOf_eq_card_of_forall_mem_zpowers hg] at hd
      have hle := Nat.le_of_dvd hr.pos hd
      have : r < r ^ 2 := by have := hr.two_le; nlinarith
      omega
    -- CV ≤ C_G(t) is a noncyclic r-subgroup, violating hF at t (order 2)!
    have hCV_le : CV ≤ Subgroup.centralizer ({t} : Set G) := fun v hv =>
      Subgroup.mem_centralizer_iff.mpr fun _ h1 => h1 ▸ (hCV_comm v hv).symm
    obtain ⟨Sy, hSy⟩ := (hCV_p.of_injective ⟨⟨fun x => ⟨x.1.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩
      (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : CV => z.1) h))) :
      IsPGroup r (CV.subgroupOf (Subgroup.centralizer ({t} : Set G)))).exists_le_sylow
    have hr_dvd_G : r ∣ Nat.card G := dvd_trans (hV_card ▸ dvd_pow_self r (by omega)) (Subgroup.card_subgroup_dvd_card V)
    have ht_ne1 : t ≠ 1 := fun h1 => by rw [h1, orderOf_one] at ht_ord; omega
    have hSy_cyc : IsCyclic Sy := (hasConditionF_tfae_proved.1.mp hF) r hr hr_dvd_G t ht_ne1
      (by rw [ht_ord]; exact (Nat.coprime_primes Nat.prime_two hr).mpr hodd.symm) Sy
    exact hCV_nc (isCyclic_of_injective_hom_om hSy_cyc
      ⟨⟨fun x => ⟨⟨x.1, hCV_le x.2⟩, hSy x.2⟩, rfl⟩, fun _ _ => rfl⟩
      (fun a b h => Subtype.ext (congr_arg (fun z : Sy => z.1.1) h)))
  have h2grp_no_fixed : ∀ (E : Subgroup H), IsPGroup 2 E → ¬ IsCyclic E →
      ∀ v : Fin d → ZMod r, v ≠ 0 → (∀ h ∈ E, (ρ h).1.mulVec v = v) → False := by
    intro E hE2 hEnc v hv_ne hfix
    obtain ⟨L, eL, heL⟩ := lift_2subgroup_across_odd_pgroup hr hodd V hVp E hE2
    let vV : V := Additive.toMul (eV.symm v)
    have hvV_ne : vV ≠ 1 := fun h1 => hv_ne (by
      have : eV.symm v = 0 := Additive.toMul.injective h1
      exact eV.symm.injective (this.trans (map_zero _).symm))
    have hvV_ord : orderOf vV.1 = r := by
      rw [Subgroup.orderOf_coe]; exact orderOf_eq_prime (hVexp vV) hvV_ne
    have hL_comm : L ≤ Subgroup.centralizer ({vV.1} : Set G) := fun g hg =>
      Subgroup.mem_centralizer_iff.mpr fun _ h1 => h1 ▸ (by
        have hmk : QuotientGroup.mk g ∈ E := by rw [← heL ⟨g, hg⟩]; exact (eL ⟨g, hg⟩).2
        have hf := hfix _ hmk
        rw [show v = eV (Additive.ofMul vV) by simp [vV], hρ_mulVec, hActV_apply] at hf
        have hconj : g * vV.1 * g⁻¹ = vV.1 := congr_arg Subtype.val (Additive.ofMul.injective (eV.injective hf))
        calc vV.1 * g = (g * vV.1 * g⁻¹) * g := by rw [hconj]
          _ = g * vV.1 := by group)
    have hL2 : IsPGroup 2 L := hE2.of_injective eL.toMonoidHom eL.injective
    have hL_nc : ¬ IsCyclic L := fun hc => hEnc (isCyclic_of_surjective eL.toMonoidHom eL.surjective)
    obtain ⟨Sy, hSy⟩ := (hL2.of_injective ⟨⟨fun x => ⟨x.1.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩
      (fun a b h => Subtype.ext (Subtype.ext (congr_arg (fun z : L => z.1) h))) :
      IsPGroup 2 (L.subgroupOf (Subgroup.centralizer ({vV.1} : Set G)))).exists_le_sylow
    have h2_dvd_G : 2 ∣ Nat.card G := by
      obtain ⟨a, ha⟩ := hL2.exists_card_eq
      have ha1 : 1 ≤ a := by
        by_contra h0; push Not at h0
        have ha0 : a = 0 := by omega
        rw [ha0, pow_zero] at ha
        haveI : Subsingleton L := (Nat.card_eq_one_iff_unique.mp ha).1
        exact hL_nc isCyclic_of_subsingleton
      exact dvd_trans (dvd_pow_self 2 (by omega)) (ha ▸ Subgroup.card_subgroup_dvd_card L)
    have hvV1_ne : vV.1 ≠ 1 := fun h1 => hvV_ne (Subtype.ext h1)
    have hSy_cyc : IsCyclic Sy := (hasConditionF_tfae_proved.1.mp hF) 2 Nat.prime_two h2_dvd_G vV.1 hvV1_ne
      (by rw [hvV_ord]; exact (Nat.coprime_primes hr Nat.prime_two).mpr hodd) Sy
    exact hL_nc (isCyclic_of_injective_hom_om hSy_cyc
      ⟨⟨fun x => ⟨⟨x.1, hL_comm x.2⟩, hSy x.2⟩, rfl⟩, fun _ _ => rfl⟩
      (fun a b h => Subtype.ext (congr_arg (fun z : Sy => z.1.1) h)))
  -- Step 3: Get C_2^2 ≤ S ⇒ d ≤ 3 (simultaneous eigenspace decomposition), and d ≠ 2 (SL_2 has unique involution) ⇒ d = 3!
  obtain ⟨E_S, ⟨eE_S⟩⟩ := almostSimple_rukolaine_has_c2sq_in_socle hFT hAsch hATLAS H hRH S hAS_S
  let E_H : Subgroup H := E_S.map S.subtype
  let eE_H : E_H ≃* Multiplicative (Fin 2 → ZMod 2) :=
    (E_S.equivMapOfInjective S.subtype Subtype.val_injective).symm.trans eE_S
  have hEH_2 : IsPGroup 2 E_H := (IsPGroup.of_card (n := 2) (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin])).of_injective eE_H.toMonoidHom eE_H.injective
  have hEH_nc : ¬ IsCyclic E_H := fun hc => by
    have hC : IsCyclic (Multiplicative (Fin 2 → ZMod 2)) := isCyclic_of_surjective eE_H.toMonoidHom eE_H.surjective
    obtain ⟨g, hg⟩ := hC.exists_generator
    have h2 : g ^ 2 = 1 := Multiplicative.toAdd.injective (by rw [toAdd_pow, toAdd_one]; ext i; simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 from rfl])
    have hd := orderOf_dvd_of_pow_eq_one h2
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at hd
    have := Nat.le_of_dvd (by decide) hd; omega
  let h1 : H := (eE_H.symm (Multiplicative.ofAdd ![1, 0])).1
  let h2 : H := (eE_H.symm (Multiplicative.ofAdd ![0, 1])).1
  let h3 : H := h1 * h2
  have hh1_sq : h1 ^ 2 = 1 := by
    have hsq : (eE_H.symm (Multiplicative.ofAdd ![1, 0])) ^ 2 = 1 := eE_H.injective (by
      rw [map_pow, map_one, eE_H.apply_symm_apply]; apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_one]; ext i; fin_cases i <;>
        simp [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, show (2 : ZMod 2) = 0 from rfl])
    exact congr_arg Subtype.val hsq
  have hh2_sq : h2 ^ 2 = 1 := by
    have hsq : (eE_H.symm (Multiplicative.ofAdd ![0, 1])) ^ 2 = 1 := eE_H.injective (by
      rw [map_pow, map_one, eE_H.apply_symm_apply]; apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_one]; ext i; fin_cases i <;>
        simp [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, show (2 : ZMod 2) = 0 from rfl])
    exact congr_arg Subtype.val hsq
  have hh12_comm : h1 * h2 = h2 * h1 := by
    have hc : eE_H.symm (Multiplicative.ofAdd ![1, 0]) * eE_H.symm (Multiplicative.ofAdd ![0, 1]) =
        eE_H.symm (Multiplicative.ofAdd ![0, 1]) * eE_H.symm (Multiplicative.ofAdd ![1, 0]) := eE_H.injective (by
      rw [map_mul, map_mul, eE_H.apply_symm_apply, eE_H.apply_symm_apply]; apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_ofAdd]; ext i; fin_cases i <;> simp)
    exact congr_arg Subtype.val hc
  have hh3_sq : h3 ^ 2 = 1 := by dsimp only [h3]; rw [sq]; calc h1 * h2 * (h1 * h2) = h1 * (h2 * h1) * h2 := by group
    _ = (h1 * h1) * (h2 * h2) := by rw [← hh12_comm]; group
    _ = 1 := by rw [← sq, ← sq, hh1_sq, hh2_sq, mul_one]
  have hh1_ne1 : h1 ≠ 1 := fun h => by
    have := eE_H.symm.injective (Subtype.ext h |>.trans (map_one _).symm)
    have := congr_fun (Multiplicative.ofAdd.injective this) 0; simp at this
  have hh2_ne1 : h2 ≠ 1 := fun h => by
    have := eE_H.symm.injective (Subtype.ext h |>.trans (map_one _).symm)
    have := congr_fun (Multiplicative.ofAdd.injective this) 1; simp at this
  have hh3_ne1 : h3 ≠ 1 := fun h => by
    have h1' : eE_H.symm (Multiplicative.ofAdd ![1, 0]) * eE_H.symm (Multiplicative.ofAdd ![0, 1]) = 1 := Subtype.ext h
    rw [← map_mul] at h1'
    have := eE_H.symm.injective (h1'.trans (map_one _).symm)
    have := congr_fun (Multiplicative.ofAdd.injective this) 0; simp [toAdd_mul] at this
  have hd_le3 : d ≤ 3 := by
    let W1 := LinearMap.ker (Matrix.mulVecLin ((ρ h1).1 - 1))
    let W2 := LinearMap.ker (Matrix.mulVecLin ((ρ h2).1 - 1))
    let W3 := LinearMap.ker (Matrix.mulVecLin ((ρ h3).1 - 1))
    have hsup_top : W1 ⊔ W2 ⊔ W3 = ⊤ := by
      rw [eq_top_iff]; intro v _
      have hM1 : (ρ h1).1 * (ρ h1).1 = 1 := congr_arg Units.val (show ρ h1 * ρ h1 = 1 by rw [← map_mul, ← sq, hh1_sq, map_one])
      have hM2 : (ρ h2).1 * (ρ h2).1 = 1 := congr_arg Units.val (show ρ h2 * ρ h2 = 1 by rw [← map_mul, ← sq, hh2_sq, map_one])
      have hM12 : (ρ h1).1 * (ρ h2).1 = (ρ h2).1 * (ρ h1).1 := congr_arg Units.val (show ρ h1 * ρ h2 = ρ h2 * ρ h1 by rw [← map_mul, ← map_mul, hh12_comm])
      have hM3 : (ρ h3).1 = (ρ h1).1 * (ρ h2).1 := congr_arg Units.val (map_mul ρ h1 h2)
      -- v0 := v + h1 v + h2 v + h3 v is fixed by ALL of E_H, hence v0 = 0!
      let v0 := v + (ρ h1).1.mulVec v + (ρ h2).1.mulVec v + (ρ h3).1.mulVec v
      have hv0_fix : ∀ h ∈ E_H, (ρ h).1.mulVec v0 = v0 := fun h hh => by
        have h1_fix : (ρ h1).1.mulVec v0 = v0 := by
          dsimp only [v0]; simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hM1, hM3, ← Matrix.mul_assoc, Matrix.one_mul, Matrix.one_mulVec]
          abel
        have h2_fix : (ρ h2).1.mulVec v0 = v0 := by
          dsimp only [v0]; simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hM2, hM3, Matrix.one_mulVec]
          rw [← Matrix.mul_assoc, ← hM12, Matrix.mul_assoc, hM2, Matrix.mul_one]; abel
        have hcases : h = 1 ∨ h = h1 ∨ h = h2 ∨ h = h3 := by
          have := eE_H ⟨h, hh⟩
          generalize hz : Multiplicative.toAdd (eE_H ⟨h, hh⟩) = z
          have heq : (⟨h, hh⟩ : E_H) = eE_H.symm (Multiplicative.ofAdd z) := by rw [← hz, ofAdd_toAdd, eE_H.symm_apply_apply]
          have hz0 := z 0; have hz1 := z 1
          have hfin : z = ![0, 0] ∨ z = ![1, 0] ∨ z = ![0, 1] ∨ z = ![1, 1] := by
            generalize ha : z 0 = a; generalize hb : z 1 = b
            fin_cases a <;> fin_cases b
            · left; ext i; fin_cases i <;> (simp [ha, hb]; rfl)
            · right; right; left; ext i; fin_cases i <;> (simp [ha, hb]; rfl)
            · right; left; ext i; fin_cases i <;> (simp [ha, hb]; rfl)
            · right; right; right; ext i; fin_cases i <;> (simp [ha, hb]; rfl)
          have heq' : h = (eE_H.symm (Multiplicative.ofAdd z)).1 := congr_arg Subtype.val heq
          rcases hfin with rfl | rfl | rfl | rfl
          · left
            have h0 : Multiplicative.ofAdd (![0, 0] : Fin 2 → ZMod 2) = 1 :=
              Multiplicative.toAdd.injective (by rw [toAdd_ofAdd, toAdd_one]; ext i; fin_cases i <;> rfl)
            rw [heq', h0, map_one]; rfl
          · right; left; exact heq'
          · right; right; left; exact heq'
          · right; right; right
            have hsum : Multiplicative.ofAdd (![1, 1] : Fin 2 → ZMod 2) =
                Multiplicative.ofAdd ![1, 0] * Multiplicative.ofAdd ![0, 1] :=
              Multiplicative.toAdd.injective (by simp only [toAdd_mul, toAdd_ofAdd]; ext i; fin_cases i <;> simp)
            rw [heq', hsum, map_mul]; rfl
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [map_one]; exact Matrix.one_mulVec v0
        · exact h1_fix
        · exact h2_fix
        · rw [hM3, ← Matrix.mulVec_mulVec, h2_fix, h1_fix]
      have hv0_zero : v0 = 0 := by by_contra hne; exact h2grp_no_fixed E_H hEH_2 hEH_nc v0 hne hv0_fix
      -- Now 4 • v = (v + h1 v - h2 v - h3 v) + (v - h1 v + h2 v - h3 v) + (v - h1 v - h2 v + h3 v) + v0!
      let w1 := (4 : ZMod r)⁻¹ • (v + (ρ h1).1.mulVec v - (ρ h2).1.mulVec v - (ρ h3).1.mulVec v)
      let w2 := (4 : ZMod r)⁻¹ • (v - (ρ h1).1.mulVec v + (ρ h2).1.mulVec v - (ρ h3).1.mulVec v)
      let w3 := (4 : ZMod r)⁻¹ • (v - (ρ h1).1.mulVec v - (ρ h2).1.mulVec v + (ρ h3).1.mulVec v)
      have hw1 : w1 ∈ W1 := by
        change ((ρ h1).1 - 1).mulVec w1 = 0
        dsimp only [w1]; rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec]
        simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hM1, hM3, ← Matrix.mul_assoc, Matrix.one_mul, Matrix.one_mulVec]
        rw [show (ρ h1).1.mulVec v + v - ((ρ h1).1 * (ρ h2).1).mulVec v - (ρ h2).1.mulVec v -
            (v + (ρ h1).1.mulVec v - (ρ h2).1.mulVec v - ((ρ h1).1 * (ρ h2).1).mulVec v) = 0 by abel, smul_zero]
      have hw2 : w2 ∈ W2 := by
        change ((ρ h2).1 - 1).mulVec w2 = 0
        dsimp only [w2]; rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec]
        simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hM2, hM3, Matrix.one_mulVec]
        rw [← Matrix.mul_assoc, ← hM12, Matrix.mul_assoc, hM2, Matrix.mul_one]
        rw [show (ρ h2).1.mulVec v - ((ρ h1).1 * (ρ h2).1).mulVec v + v - (ρ h1).1.mulVec v -
            (v - (ρ h1).1.mulVec v + (ρ h2).1.mulVec v - ((ρ h1).1 * (ρ h2).1).mulVec v) = 0 by abel, smul_zero]
      have hw3 : w3 ∈ W3 := by
        change ((ρ h3).1 - 1).mulVec w3 = 0
        dsimp only [w3]; rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec]
        have hM31 : (ρ h3).1 * (ρ h1).1 = (ρ h2).1 := by rw [hM3, hM12, Matrix.mul_assoc, hM1, Matrix.mul_one]
        have hM32 : (ρ h3).1 * (ρ h2).1 = (ρ h1).1 := by rw [hM3, Matrix.mul_assoc, hM2, Matrix.mul_one]
        have hM33 : (ρ h3).1 * (ρ h3).1 = 1 := congr_arg Units.val (show ρ h3 * ρ h3 = 1 by rw [← map_mul, ← sq, hh3_sq, map_one])
        simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hM31, hM32, hM33, Matrix.one_mulVec]
        rw [show (ρ h3).1.mulVec v - (ρ h2).1.mulVec v - (ρ h1).1.mulVec v + v -
            (v - (ρ h1).1.mulVec v - (ρ h2).1.mulVec v + (ρ h3).1.mulVec v) = 0 by abel, smul_zero]
      have hsum : w1 + w2 + w3 = v := by
        have h4ne : (4 : ZMod r) ≠ 0 := by rw [show (4 : ZMod r) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne
        dsimp only [w1, w2, w3]; rw [← smul_add, ← smul_add]
        have hadd : (v + (ρ h1).1.mulVec v - (ρ h2).1.mulVec v - (ρ h3).1.mulVec v) +
            (v - (ρ h1).1.mulVec v + (ρ h2).1.mulVec v - (ρ h3).1.mulVec v) +
            (v - (ρ h1).1.mulVec v - (ρ h2).1.mulVec v + (ρ h3).1.mulVec v) = (4 : ZMod r) • v := by
          have hv0' : (ρ h1).1.mulVec v + (ρ h2).1.mulVec v + (ρ h3).1.mulVec v = -v := by
            have : v + ((ρ h1).1.mulVec v + (ρ h2).1.mulVec v + (ρ h3).1.mulVec v) = 0 := by
              simpa [v0, add_assoc] using hv0_zero
            exact eq_neg_of_add_eq_zero_right this
          ext k
          have hk := congr_fun hv0' k
          simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
          linear_combination -hk
        rw [hadd, smul_smul, inv_mul_cancel₀ h4ne, one_smul]
      rw [← hsum]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup hw1 hw2) hw3
    have hf1 := Submodule.finrank_sup_add_finrank_inf_eq (W1 ⊔ W2) W3
    have hf2 := Submodule.finrank_sup_add_finrank_inf_eq W1 W2
    rw [hsup_top, finrank_top, Module.finrank_fin_fun] at hf1
    have hw1_le : Module.finrank (ZMod r) W1 ≤ 1 := hinv_fix_le1 h1 (orderOf_eq_prime hh1_sq hh1_ne1)
    have hw2_le : Module.finrank (ZMod r) W2 ≤ 1 := hinv_fix_le1 h2 (orderOf_eq_prime hh2_sq hh2_ne1)
    have hw3_le : Module.finrank (ZMod r) W3 ≤ 1 := hinv_fix_le1 h3 (orderOf_eq_prime hh3_sq hh3_ne1)
    omega
  -- Rule out d = 2: S is perfect ⇒ ρ(S) ≤ SL(2, ZMod r), which has unique involution -I_2, contradicting C_2^2 ≤ S!
  have hd_eq3 : d = 3 := by
    by_contra hne3
    have hd2 : d = 2 := by omega
    subst hd2
    -- Since S is nonabelian simple, commutator S = ⊤, so det(ρ s) = 1 for all s ∈ S!
    have hS_perf : commutator S = ⊤ := by
      rcases hAS_S.2.1.eq_bot_or_eq_top_of_normal (commutator S) with hb | ht
      · exfalso; apply hAS_S.2.2.1
        haveI hS_ab : IsMulCommutative S := ⟨⟨fun a b => by
          have h1 : a * b * a⁻¹ * b⁻¹ ∈ commutator S := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
          rw [hb, Subgroup.mem_bot] at h1; calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
            _ = b * a := by rw [h1, one_mul]⟩⟩
        exact isSolvable_of_comm_om
      · exact ht
    have hdet1 : ∀ s : S, (ρ s.1).det = 1 := fun s => by
      let detS : S →* (ZMod r)ˣ := Matrix.GeneralLinearGroup.det.comp (ρ.comp S.subtype)
      have hcomm : commutator S ≤ detS.ker := Abelianization.commutator_subset_ker detS
      exact hcomm (hS_perf.symm ▸ Subgroup.mem_top s)
    -- Both h1, h2 ∈ S map into SL(2, ZMod r) with order 2, so ρ h1 = -1 = ρ h2, contradicting h1 ≠ h2!
    have hh1_S : h1 ∈ S := by
      rcases (eE_H.symm (Multiplicative.ofAdd ![1, 0])).2 with ⟨s, _, hs⟩; change s.1 = h1 at hs; exact hs ▸ s.2
    have hh2_S : h2 ∈ S := by
      rcases (eE_H.symm (Multiplicative.ofAdd ![0, 1])).2 with ⟨s, _, hs⟩; change s.1 = h2 at hs; exact hs ▸ s.2
    let M1 : SL(2, ZMod r) := ⟨(ρ h1).1, congr_arg Units.val (hdet1 ⟨h1, hh1_S⟩)⟩
    let M2 : SL(2, ZMod r) := ⟨(ρ h2).1, congr_arg Units.val (hdet1 ⟨h2, hh2_S⟩)⟩
    have hM1_sq : M1 ^ 2 = 1 := Subtype.ext (congr_arg Units.val (show ρ h1 ^ 2 = 1 by rw [← map_pow, hh1_sq, map_one]))
    have hM2_sq : M2 ^ 2 = 1 := Subtype.ext (congr_arg Units.val (show ρ h2 ^ 2 = 1 by rw [← map_pow, hh2_sq, map_one]))
    have hM1_ne : M1 ≠ 1 := fun h => hh1_ne1 (hρ_inj (Units.ext ((congr_arg Subtype.val h).trans (Units.val_one.symm.trans (congr_arg Units.val (map_one ρ).symm)))))
    have hM2_ne : M2 ≠ 1 := fun h => hh2_ne1 (hρ_inj (Units.ext ((congr_arg Subtype.val h).trans (Units.val_one.symm.trans (congr_arg Units.val (map_one ρ).symm)))))
    have hEq : ρ h1 = ρ h2 := Units.ext (congr_arg Subtype.val
      ((sl2_unique_involution h2ne M1 hM1_sq hM1_ne).trans (sl2_unique_involution h2ne M2 hM2_sq hM2_ne).symm))
    exact hh3_ne1 (by dsimp only [h3]; rw [← hρ_inj hEq, ← sq, hh1_sq])
  subst hd_eq3
  -- Step 4: No copy of SL(3, ZMod r) can lie in ρ.range (since Q_8 ≤ SL(3, ZMod r) fixes a nonzero vector)!
  have hno_SL3 : ¬ ∀ A : SL(3, ZMod r), Matrix.SpecialLinearGroup.toGL A ∈ ρ.range := fun hSL => by
    obtain ⟨φQ, hφQ_inj⟩ := exists_q8_in_sl3 r hodd
    obtain ⟨v0, hv0_ne, hv0_fix⟩ := q8_in_sl3_fixes_nonzero r hodd φQ hφQ_inj
    let eρ : H ≃* ρ.range := MulEquiv.ofBijective ρ.rangeRestrict
      ⟨fun a b h => hρ_inj (congr_arg Subtype.val h), ρ.rangeRestrict_surjective⟩
    let embQ : QuaternionGroup 2 →* H :=
      { toFun := fun q => eρ.symm ⟨Matrix.SpecialLinearGroup.toGL (φQ q), hSL (φQ q)⟩
        map_one' := by simp
        map_mul' := fun a b => by
          rw [← map_mul eρ.symm]; congr 1; apply Subtype.ext
          change Matrix.SpecialLinearGroup.toGL (φQ (a * b)) =
            Matrix.SpecialLinearGroup.toGL (φQ a) * Matrix.SpecialLinearGroup.toGL (φQ b)
          rw [map_mul, map_mul] }
    have hembQ_inj : Function.Injective embQ := fun a b h =>
      hφQ_inj (Subtype.ext (congr_arg (fun z : ρ.range => z.1.1) (eρ.symm.injective h)))
    have hQ2 : IsPGroup 2 embQ.range := (IsPGroup.of_card (n := 3) (by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; decide)).of_surjective _ embQ.rangeRestrict_surjective
    have hQ_nc : ¬ IsCyclic embQ.range := fun hc => by
      let eQ : QuaternionGroup 2 ≃* embQ.range := MulEquiv.ofBijective embQ.rangeRestrict
        ⟨fun a b h => hembQ_inj (congr_arg Subtype.val h), embQ.rangeRestrict_surjective⟩
      have hcomm : QuaternionGroup.a (1 : ZMod 4) * QuaternionGroup.xa 0 = QuaternionGroup.xa 0 * QuaternionGroup.a 1 :=
        eQ.injective (by rw [map_mul, map_mul]; exact (IsMulCommutative.is_comm (M := embQ.range)).comm _ _)
      revert hcomm; decide
    exact h2grp_no_fixed embQ.range hQ2 hQ_nc v0 hv0_ne (by
      rintro _ ⟨q, rfl⟩
      have hval : (ρ (embQ q)).1 = (φQ q).1 := by
        have := congr_arg (fun z : ρ.range => z.1.1) (eρ.apply_symm_apply ⟨Matrix.SpecialLinearGroup.toGL (φQ q), hSL (φQ q)⟩)
        exact this
      rw [hval]; exact hv0_fix q)
  -- Step 5: Split r = 3 vs r ≥ 5!
  by_cases hr3 : r = 3
  · subst hr3
    -- |GL(3, ZMod 3)| = 11232, |SL(3, ZMod 3)| = 5616; S is perfect ⇒ ρ(S) ≤ SL(3, ZMod 3), so |S| ∣ 5616!
    have hS_perf : commutator S = ⊤ := by
      rcases hAS_S.2.1.eq_bot_or_eq_top_of_normal (commutator S) with hb | ht
      · exfalso; apply hAS_S.2.2.1
        haveI hS_ab : IsMulCommutative S := ⟨⟨fun a b => by
          have h1 : a * b * a⁻¹ * b⁻¹ ∈ commutator S := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
          rw [hb, Subgroup.mem_bot] at h1; calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
            _ = b * a := by rw [h1, one_mul]⟩⟩
        exact isSolvable_of_comm_om
      · exact ht
    have hdet1 : ∀ s : S, (ρ s.1).det = 1 := fun s => by
      let detS : S →* (ZMod 3)ˣ := Matrix.GeneralLinearGroup.det.comp (ρ.comp S.subtype)
      exact Abelianization.commutator_subset_ker detS (hS_perf.symm ▸ Subgroup.mem_top s)
    let embSL : S →* SL(3, ZMod 3) :=
      { toFun := fun s => ⟨(ρ s.1).1, congr_arg Units.val (hdet1 s)⟩
        map_one' := Subtype.ext (congr_arg Units.val (map_one ρ))
        map_mul' := fun a b => Subtype.ext (congr_arg Units.val (map_mul ρ a.1 b.1)) }
    have hembSL_inj : Function.Injective embSL := fun a b h =>
      Subtype.ext (hρ_inj (Units.ext (congr_arg Subtype.val h)))
    have hSL3_card : Nat.card (SL(3, ZMod 3)) = 5616 := by
      have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 3)) = 11232 := by
        rw [Matrix.card_GL_field, Fin.prod_univ_three, ZMod.card]; decide
      let detH : Matrix.GeneralLinearGroup (Fin 3) (ZMod 3) →* (ZMod 3)ˣ := Matrix.GeneralLinearGroup.det
      have hsurj : Function.Surjective detH := fun u => ⟨⟨Matrix.diagonal ![(u : ZMod 3), 1, 1],
        Matrix.diagonal ![(u : ZMod 3)⁻¹, 1, 1],
        by rw [Matrix.diagonal_mul_diagonal]; ext i j; rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;> simp only [Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, mul_inv_cancel₀ u.ne_zero, mul_one],
        by rw [Matrix.diagonal_mul_diagonal]; ext i j; rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;> simp only [Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, inv_mul_cancel₀ u.ne_zero, mul_one]⟩,
        Units.ext (by change (Matrix.diagonal ![(u : ZMod 3), (1 : ZMod 3), 1]).det = u; rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp)⟩
      have hker_c : Nat.card detH.ker = Nat.card (SL(3, ZMod 3)) := Nat.card_congr
        { toFun := fun A => ⟨A.1.1, congr_arg Units.val A.2⟩
          invFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, Units.ext A.2⟩
          left_inv := fun _ => Subtype.ext (Units.ext rfl), right_inv := fun _ => Subtype.ext rfl }
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup detH.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detH hsurj).toEquiv, hker_c, hGL,
        Nat.card_eq_fintype_card, ZMod.card_units] at h1; omega
    have hS_dvd : Nat.card S ∣ 5616 := by
      rw [← hSL3_card, Nat.card_congr (MulEquiv.ofBijective embSL.rangeRestrict
        ⟨fun a b h => hembSL_inj (congr_arg Subtype.val h), embSL.rangeRestrict_surjective⟩).toEquiv]
      exact Subgroup.card_subgroup_dvd_card embSL.range
    -- Inspect H via Section 4 classification: ONLY PSL(3, ZMod 3) has |S| ∣ 5616, giving embSL surjective ⇒ SL(3, 3) ≤ ρ.range!
    have hFH : HasConditionF H := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
      (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hRH) q hq hdvd))
    have hS_list : InSimpleConditionFList S :=
      (prop_4_2_thin_F_forward hAsch hATLAS S hAS_S.2.1 hAS_S.2.2.1).2
        ((prop_4_2_thin_F_forward hAsch hATLAS S hAS_S.2.1 hAS_S.2.2.1).1 (hasConditionF_of_subgroup hFH S))
        (hasConditionF_of_subgroup hFH S)
    by_cases hS_psl2 : ∃ (p f : ℕ) (_ : Fact p.Prime), 1 ≤ f ∧ 4 ≤ p ^ f ∧ Nonempty (S ≃* PSL(2, GaloisField p f))
    · rcases hS_psl2 with ⟨p, f, hpF, hf1, hq4, ⟨eS⟩⟩
      let q := p ^ f
      have hq_card : Nat.card (GaloisField p f) = q := GaloisField.card p f (by omega)
      have hS_c : Nat.card S = q * (q ^ 2 - 1) ∨ 2 * Nat.card S = q * (q ^ 2 - 1) := by
        rw [Nat.card_congr eS.toEquiv]
        by_cases hp2 : p = 2
        · subst hp2; left
          have h1 := (card_PSL2_field_even (GaloisField 2 f) (CharP.cast_eq_zero _ 2)).2
          rwa [hq_card] at h1
        · right
          have hchar2 : (2 : GaloisField p f) ≠ 0 := fun h0 => hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).mp
            ((CharP.cast_eq_zero_iff (GaloisField p f) p 2).mp (by simpa using h0)))
          have h1 := (card_PSL2_field_odd (GaloisField p f) hchar2).1
          rwa [hq_card] at h1
      have hdiv2 : q * (q ^ 2 - 1) ∣ 11232 := by
        rcases hS_c with h1 | h1
        · rw [← h1]; exact dvd_trans hS_dvd ⟨2, by decide⟩
        · rw [← h1]; exact Nat.mul_dvd_mul_left 2 hS_dvd
      have hq_le : q ≤ 22 := by
        by_contra hgt; have h23 : 23 ≤ q := by omega
        have hle := Nat.le_of_dvd (by decide) hdiv2
        have hq2 : 23 ^ 2 - 1 ≤ q ^ 2 - 1 := by
          have : 23 ^ 2 ≤ q ^ 2 := by nlinarith
          omega
        have : 23 * (23 ^ 2 - 1) ≤ q * (q ^ 2 - 1) := Nat.mul_le_mul h23 hq2
        omega
      have hq_ge : 4 ≤ q := hq4
      interval_cases q <;> norm_num at hdiv2
    · rcases (prop_4_3_non_psl2_proved hATLAS H S hAS_S hS_list hS_psl2).mp hRH with ⟨⟨eH⟩⟩ | ⟨⟨eH⟩⟩ | ⟨⟨eH⟩⟩
      · -- H ≃* PSL(3, ZMod 3) ⇒ |S| = 5616 (same argument as above) ⇒ embSL.range = ⊤ ⇒ SL(3, 3) ≤ ρ.range!
        have hS_5616 : Nat.card S = 5616 := by
          have hH_5616 : Nat.card H = 5616 := by
            rw [Nat.card_congr eH.toEquiv]
            have hZ : Subgroup.center (SL(3, ZMod 3)) = ⊥ := by
              rw [eq_bot_iff]; intro A hA
              have hc := Subgroup.mem_center_iff.mp hA
              let E01 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
              let E12 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
              let E10 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
              let E21 : SL(3, ZMod 3) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]], by rw [Matrix.det_fin_three]; simp⟩
              have hE01 : E01.1 * A.1 = A.1 * E01.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E01)
              have hE12 : E12.1 * A.1 = A.1 * E12.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E12)
              have hE10 : E10.1 * A.1 = A.1 * E10.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E10)
              have hE21 : E21.1 * A.1 = A.1 * E21.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E21)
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
            rw [Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).toEquiv, hSL3_card]
          by_contra hne
          have hS_lt : Nat.card S < 5616 := by have := Nat.le_of_dvd (by decide) hS_dvd; omega
          rcases hS_list with
            ⟨p, f, hpF, hf1, hq4, ⟨eS⟩⟩ | ⟨p, a, hpF, hp2, hpEq, ⟨eS⟩⟩ | ⟨p, a, hpF, hp2, hpEq, ⟨eS⟩⟩ |
            ⟨eS⟩ | ⟨m, hm1, ⟨eS⟩⟩ | hTits | ⟨eS⟩ | ⟨eS⟩
          · exact hS_psl2 ⟨p, f, hpF, hf1, hq4, ⟨eS⟩⟩
          · have hp3 : 3 ≤ p := by have := hpF.out.two_le; omega
            have hZ : Subgroup.center (SL(3, ZMod p)) = ⊥ := by
              rw [eq_bot_iff]; intro A hA
              have hc := Subgroup.mem_center_iff.mp hA
              let E01 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
              let E12 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
              let E10 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
              let E21 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]], by rw [Matrix.det_fin_three]; simp⟩
              have hE01 : E01.1 * A.1 = A.1 * E01.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E01)
              have hE12 : E12.1 * A.1 = A.1 * E12.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E12)
              have hE10 : E10.1 * A.1 = A.1 * E10.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E10)
              have hE21 : E21.1 * A.1 = A.1 * E21.1 := by simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val (hc E21)
              have h10 : A.1 1 0 = 0 := by have := congr_fun (congr_fun hE01 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
              have h20 : A.1 2 0 = 0 := by have := congr_fun (congr_fun hE01 2) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
              have h21 : A.1 2 1 = 0 := by have := congr_fun (congr_fun hE12 2) 2; simp [E12, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
              have h01 : A.1 0 1 = 0 := by have := congr_fun (congr_fun hE10 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
              have h02 : A.1 0 2 = 0 := by have := congr_fun (congr_fun hE10 1) 2; simp [E10, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
              have h12 : A.1 1 2 = 0 := by have := congr_fun (congr_fun hE21 1) 1; simp [E21, Matrix.mul_apply, Fin.sum_univ_three] at this; exact this
              have hd01 : A.1 0 0 = A.1 1 1 := by have := congr_fun (congr_fun hE01 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_three, h01] at this; exact this.symm
              have hd12 : A.1 1 1 = A.1 2 2 := by have := congr_fun (congr_fun hE12 1) 2; simp [E12, Matrix.mul_apply, Fin.sum_univ_three, h12] at this; exact this.symm
              have hdet := A.2; rw [Matrix.det_fin_three, h01, h02, h10, h12, h20, h21, ← hd01, ← hd12, ← hd01] at hdet
              have hcube : A.1 0 0 ^ 3 = 1 := by linear_combination hdet
              have hne0 : A.1 0 0 ≠ 0 := fun h => by rw [h, zero_pow (by decide)] at hcube; exact zero_ne_one hcube
              let u : (ZMod p)ˣ := Units.mk0 (A.1 0 0) hne0
              have hu1 : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (((by decide : Nat.Coprime 3 2).pow_right a) ▸
                Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [u] using hcube)))
                  (orderOf_dvd_of_pow_eq_one (by rw [← hpEq, ← ZMod.card_units]; exact pow_card_eq_one))))
              have h00 : A.1 0 0 = 1 := congr_arg Units.val hu1
              apply Subtype.ext; ext i j; rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;>
                simp [h01, h02, h10, h12, h20, h21, ← hd01, ← hd12, h00]
            have hS_ge : 5616 ≤ Nat.card S := by
              rw [Nat.card_congr eS.toEquiv, Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).toEquiv]
              have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) = (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2) := by
                rw [Matrix.card_GL_field, Fin.prod_univ_three, ZMod.card]; simp
              let detH : Matrix.GeneralLinearGroup (Fin 3) (ZMod p) →* (ZMod p)ˣ := Matrix.GeneralLinearGroup.det
              have hsurj : Function.Surjective detH := fun u => ⟨⟨Matrix.diagonal ![(u : ZMod p), 1, 1],
                Matrix.diagonal ![(u : ZMod p)⁻¹, 1, 1],
                by rw [Matrix.diagonal_mul_diagonal]; ext i j; rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;> simp only [Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, mul_inv_cancel₀ u.ne_zero, mul_one],
                by rw [Matrix.diagonal_mul_diagonal]; ext i j; rcases fin3_cases_om i with rfl | rfl | rfl <;> rcases fin3_cases_om j with rfl | rfl | rfl <;> simp only [Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, inv_mul_cancel₀ u.ne_zero, mul_one]⟩,
                Units.ext (by change (Matrix.diagonal ![(u : ZMod p), (1 : ZMod p), 1]).det = u; rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp)⟩
              have hker_c : Nat.card detH.ker = Nat.card (SL(3, ZMod p)) := Nat.card_congr
                { toFun := fun A => ⟨A.1.1, congr_arg Units.val A.2⟩
                  invFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, Units.ext A.2⟩
                  left_inv := fun _ => Subtype.ext (Units.ext rfl), right_inv := fun _ => Subtype.ext rfl }
              have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup detH.ker
              rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detH hsurj).toEquiv, hker_c, hGL,
                Nat.card_eq_fintype_card, ZMod.card_units] at h1
              have hp2_ge : 9 ≤ p ^ 2 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hp3 2)
              have hp3_ge : 27 ≤ p ^ 3 := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_left hp3 3)
              have hpp3 : p ≤ p ^ 3 := le_trans (by nlinarith) (show p ^ 2 ≤ p ^ 3 by nlinarith)
              have hp2p3 : p ^ 2 ≤ p ^ 3 := by nlinarith
              have hfac : (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2) = (p - 1) * ((p ^ 2 + p + 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2)) := by
                have hcube_fac : p ^ 3 - 1 = (p - 1) * (p ^ 2 + p + 1) := by
                  zify [show 1 ≤ p by omega, show 1 ≤ p ^ 3 by omega]; ring
                rw [hcube_fac]; ring
              rw [hfac] at h1; rw [Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) h1.symm]
              have h1' : 13 ≤ p ^ 2 + p + 1 := by nlinarith
              have h2' : 24 ≤ p ^ 3 - p := by
                have h8 : 8 ≤ p ^ 2 - 1 := by omega
                have : p * (p ^ 2 - 1) = p ^ 3 - p := by zify [show 1 ≤ p ^ 2 by omega, hpp3]; ring
                have : 24 ≤ p * (p ^ 2 - 1) := by nlinarith
                omega
              have h3' : 18 ≤ p ^ 3 - p ^ 2 := by
                have h2p : 2 ≤ p - 1 := by omega
                have : p ^ 2 * (p - 1) = p ^ 3 - p ^ 2 := by zify [show 1 ≤ p by omega, hp2p3]; ring
                have : 18 ≤ p ^ 2 * (p - 1) := by nlinarith
                omega
              calc 5616 = 13 * 24 * 18 := by decide
                _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1' h2') h3'
            omega
          · exact absurd hRH (not_hasPropertyR_PSU3_mersenne_overgroup p a hp2 hpEq H S hAS_S eS)
          · exact absurd hRH (not_hasPropertyR_PSL3_4_overgroup H S hAS_S eS)
          · exact absurd hRH (not_hasPropertyR_Suzuki_overgroup m hm1 H S hAS_S eS)
          · exact absurd hRH (tits_not_hasPropertyR hATLAS S hAS_S hTits)
          · have htop := hATLAS.2.2.1.2.2.2.2.1 H S hAS_S eS
            obtain ⟨eS'⟩ := eS
            have hc := hATLAS.2.2.1.2.2.1; rw [← Nat.card_congr eS'.toEquiv, htop, Subgroup.card_top, hH_5616] at hc; omega
          · have htop := hATLAS.2.2.2.1.2.2.2.2.1 H S hAS_S eS
            obtain ⟨eS'⟩ := eS
            have hc := hATLAS.2.2.2.1.2.2.1; rw [← Nat.card_congr eS'.toEquiv, htop, Subgroup.card_top, hH_5616] at hc; omega
        have htop : embSL.range = ⊤ := Subgroup.eq_top_of_card_eq _ (by
          rw [← Nat.card_congr (MulEquiv.ofBijective embSL.rangeRestrict
            ⟨fun a b h => hembSL_inj (congr_arg Subtype.val h), embSL.rangeRestrict_surjective⟩).toEquiv,
            hS_5616, hSL3_card])
        apply hno_SL3; intro A
        rcases (htop.symm ▸ Subgroup.mem_top A) with ⟨s, hs⟩
        exact ⟨s.1, Units.ext (congr_arg Subtype.val hs)⟩
      · -- H ≃* M11Group: |M11| = 7920, so S = ⊤ ⇒ 7920 ∣ 5616, impossible!
        haveI : S.Normal := hAS_S.1
        have hS_top : S = ⊤ := ((eH.isSimpleGroup_iff.mpr hATLAS.2.2.1.1).eq_bot_or_eq_top_of_normal S).resolve_left
          (fun hb => hAS_S.2.2.1 (hb ▸ isSolvable_of_comm_om))
        rw [hS_top, Subgroup.card_top, Nat.card_congr eH.toEquiv, hATLAS.2.2.1.2.2.1] at hS_dvd
        omega
      · -- H ≃* J1Group: |J1| = 175560, impossible!
        haveI : S.Normal := hAS_S.1
        have hS_top : S = ⊤ := ((eH.isSimpleGroup_iff.mpr hATLAS.2.2.2.1.1).eq_bot_or_eq_top_of_normal S).resolve_left
          (fun hb => hAS_S.2.2.1 (hb ▸ isSolvable_of_comm_om))
        rw [hS_top, Subgroup.card_top, Nat.card_congr eH.toEquiv, hATLAS.2.2.2.1.2.2.1] at hS_dvd
        omega
  · -- Case r ≥ 5: apply hBloom to ρ.range ≤ GL(3, ZMod r)!
    have hr5 : 5 ≤ r := by
      have := hr.two_le; have hr4 : r ≠ 4 := fun h => by subst h; exact absurd hr (by decide)
      omega
    let eρ : H ≃* ρ.range := MulEquiv.ofBijective ρ.rangeRestrict
      ⟨fun a b h => hρ_inj (congr_arg Subtype.val h), ρ.rangeRestrict_surjective⟩
    have hAS_ρ : IsAlmostSimple ρ.range := by
      refine ⟨S.map eρ.toMonoidHom, ?_, ?_, ?_, ?_⟩
      · constructor; rintro _ ⟨s, hs, rfl⟩ y
        obtain ⟨h, rfl⟩ := eρ.surjective y
        exact ⟨h * s * h⁻¹, hAS_S.1.conj_mem s hs h, by simp [map_mul, map_inv]⟩
      · exact (S.equivMapOfInjective eρ.toMonoidHom eρ.injective).symm.isSimpleGroup_iff.mpr hAS_S.2.1
      · exact fun hs => hAS_S.2.2.1 (Group.isSolvable_of_surjective (f := (S.equivMapOfInjective eρ.toMonoidHom eρ.injective).symm.toMonoidHom) (S.equivMapOfInjective eρ.toMonoidHom eρ.injective).symm.surjective)
      · rw [eq_bot_iff]; intro y hy
        obtain ⟨h, rfl⟩ := eρ.surjective y
        have hhC : h ∈ Subgroup.centralizer (S : Set H) := Subgroup.mem_centralizer_iff.mpr fun s hs =>
          eρ.injective (by rw [map_mul, map_mul]; exact Subgroup.mem_centralizer_iff.mp hy (eρ s) ⟨s, hs, rfl⟩)
        rw [hAS_S.2.2.2, Subgroup.mem_bot] at hhC; rw [hhC, map_one]; exact Subgroup.mem_bot.mpr rfl
    have hrH_ρ : r ∣ Nat.card ρ.range := by rwa [← Nat.card_congr eρ.toEquiv]
    rcases hBloom r hr5 ρ.range hAS_ρ hrH_ρ hρ_irred with hSL | ⟨e_sl, he_sl⟩
    · exact hno_SL3 hSL
    · -- Branch 2: signed Ad(GL_2(r)) on sl_2(𝔽_r)!
      -- The r - 1 ≥ 4 nonzero determinants c ∈ (ZMod r)ˣ give ≥ 4 distinct G-classes with |C_G(v_c)|_r ≥ r^3 > r^2 = m(v_c)^2!
      have hdet_inv : ∀ (g : G) (v : V),
          (e_sl (eV (Additive.ofMul ⟨g * v.1 * g⁻¹, hVmin.1.conj_mem v.1 v.2 g⟩))).1.det =
          (e_sl (eV (Additive.ofMul v))).1.det := fun g v => by
        obtain ⟨ε, A, hε2, hA⟩ := he_sl (ρ (QuotientGroup.mk g)) ⟨QuotientGroup.mk g, rfl⟩
        have h1 := hρ_mulVec (QuotientGroup.mk g) (Additive.ofMul v)
        rw [hActV_apply] at h1
        rw [← h1, hA, Matrix.det_smul, Fintype.card_fin, hε2, one_mul, Matrix.det_mul, Matrix.det_mul]
        have hAdet : A.1.det * (A⁻¹).1.det = 1 := by
          rw [← Matrix.det_mul, show A.1 * (A⁻¹).1 = 1 from congr_arg Units.val (mul_inv_cancel A), Matrix.det_one]
        calc A.1.det * (e_sl (eV (Additive.ofMul v))).1.det * (A⁻¹).1.det
            = (A.1.det * (A⁻¹).1.det) * (e_sl (eV (Additive.ofMul v))).1.det := by ring
          _ = _ := by rw [hAdet, one_mul]
      -- Construct v_c ∈ V with e_sl(eV(v_c)) = [[0, -c], [1, 0]] (det = c ≠ 0) for each c ∈ (ZMod r)ˣ!
      let matC (c : (ZMod r)ˣ) : LinearMap.ker (Matrix.traceLinearMap (Fin 2) (ZMod r) (ZMod r)) :=
        ⟨Matrix.of ![![0, -(c : ZMod r)], ![1, 0]], by
          change (Matrix.of ![![0, -(c : ZMod r)], ![1, 0]]).trace = 0
          simp [Matrix.trace, Fin.sum_univ_two]⟩
      let vC (c : (ZMod r)ˣ) : V := Additive.toMul (eV.symm (e_sl.symm (matC c)))
      have hvC_det : ∀ c : (ZMod r)ˣ, (e_sl (eV (Additive.ofMul (vC c)))).1.det = (c : ZMod r) := fun c => by
        simp only [vC, ofMul_toMul, LinearEquiv.apply_symm_apply]
        change (Matrix.of ![![0, -(c : ZMod r)], ![1, 0]]).det = (c : ZMod r)
        rw [Matrix.det_fin_two]; simp
      -- Show maxCyclicOrder G r (vC c).1 ≤ r for every c ∈ (ZMod r)ˣ!
      have hm_le : ∀ c : (ZMod r)ˣ, maxCyclicOrder G r (vC c).1 ≤ r := fun c => by
        unfold maxCyclicOrder
        have hv_ne1 : (vC c).1 ≠ 1 := fun h1 => c.ne_zero (by
          have hv0 : Additive.ofMul (vC c) = 0 := congr_arg Additive.ofMul (Subtype.ext h1)
          have := hvC_det c; rw [hv0, map_zero, map_zero] at this; simpa using this.symm)
        have hv_ord : orderOf (vC c).1 = r := by rw [Subgroup.orderOf_coe]; exact orderOf_eq_prime (hVexp (vC c)) (fun h => hv_ne1 (congr_arg Subtype.val h))
        refine csSup_le ⟨r, Subgroup.zpowers (vC c).1, 1,
          IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hv_ord, pow_one]),
          inferInstance, by simpa using Subgroup.mem_zpowers (vC c).1, by rw [Nat.card_zpowers, hv_ord]⟩ ?_
        rintro n ⟨C, gC, hCp, hCcyc, hgv, rfl⟩
        obtain ⟨x0, hx0⟩ := hCcyc.exists_generator
        let x : G := gC⁻¹ * x0.1 * gC
        have hx_ord : orderOf x = Nat.card C := by
          have h1 := orderOf_injective (MulAut.conj gC⁻¹).toMonoidHom (MulAut.conj gC⁻¹).injective x0.1
          change orderOf (gC⁻¹ * x0.1 * gC⁻¹⁻¹) = orderOf x0.1 at h1
          rw [inv_inv] at h1
          rw [h1, Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hx0]
        obtain ⟨k, hk_card⟩ := hCp.exists_card_eq
        have hk : orderOf x = r ^ k := hx_ord.trans hk_card
        have hv_in : (vC c).1 ∈ Subgroup.zpowers x := by
          rcases hx0 ⟨gC * (vC c).1 * gC⁻¹, hgv⟩ with ⟨t, ht⟩
          dsimp only at ht
          refine ⟨t, ?_⟩
          have h1 : x0.1 ^ t = gC * (vC c).1 * gC⁻¹ := congr_arg Subtype.val ht
          have hcp := map_zpow (MulAut.conj gC⁻¹) x0.1 t
          simp only [MulAut.conj_apply, inv_inv] at hcp
          dsimp only [x]; rw [← hcp, h1]; group
        by_contra hgt
        have hk2 : 2 ≤ k := by
          have : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
          rcases this with rfl | rfl | h2
          · rw [pow_zero] at hk_card; omega
          · rw [pow_one] at hk_card; omega
          · exact h2
        -- Let y := x ^ (r ^ (k - 2)) (order r^2); then y^r ∈ zpowers (vC c).1 \ {1} (both are the unique subgroup of order r in ⟨x⟩)!
        let y : G := x ^ (r ^ (k - 2))
        have hy_ord : orderOf y = r ^ 2 := by
          dsimp only [y]; rw [orderOf_pow, hk, Nat.gcd_eq_right (Nat.pow_dvd_pow r (by omega : k - 2 ≤ k))]
          have h1 : r ^ k = r ^ (k - 2) * r ^ 2 := by rw [← pow_add, show k - 2 + 2 = k by omega]
          rw [h1, Nat.mul_div_cancel_left _ (pow_pos hr.pos (k - 2))]
        -- Since ⟨y^r⟩ and ⟨(vC c).1⟩ both have order r inside cyclic ⟨x⟩, y^r = (vC c).1 ^ m for some m ∈ {1, ..., r-1}!
        have hyr_ord : orderOf (y ^ r) = r := by
          rw [orderOf_pow, hy_ord, Nat.gcd_eq_right (dvd_pow_self r two_ne_zero), sq, Nat.mul_div_cancel_left r hr.pos]
        have hyr_in_v : ∃ m : (ZMod r)ˣ, y ^ r = (vC c).1 ^ m.val.val := by
          rcases hv_in with ⟨t, ht⟩
          -- ⟨(vC c).1⟩ ≤ ⟨x⟩ has order r, so it equals ⟨x ^ r^(k-1)⟩ = ⟨y^r⟩!
          have hv_in_yr : (vC c).1 ∈ Subgroup.zpowers (y ^ r) := by
            have h1 : (vC c).1 ^ r = 1 := by rw [← hv_ord]; exact pow_orderOf_eq_one _
            rw [← ht, ← zpow_natCast, ← zpow_mul] at h1
            have hdvd : (r ^ k : ℤ) ∣ t * (r : ℤ) := by
              rw [show ((r : ℤ) ^ k) = (orderOf x : ℤ) by rw [hk]; push_cast; rfl]
              exact orderOf_dvd_iff_zpow_eq_one.mpr h1
            have hfac : (r ^ k : ℤ) = (r ^ (k - 1) : ℤ) * (r : ℤ) := by rw [← pow_succ, show k - 1 + 1 = k by omega]
            rw [hfac] at hdvd
            rcases hdvd with ⟨s, hs⟩
            have ht_eq : t = (r ^ (k - 1) : ℤ) * s := mul_right_cancel₀ (Nat.cast_ne_zero.mpr hr.ne_zero) (by linear_combination hs)
            refine ⟨s, ?_⟩
            have hyr_eq : y ^ r = x ^ (r ^ (k - 1)) := by
              dsimp only [y]; rw [← pow_mul, ← pow_succ, show k - 2 + 1 = k - 1 by omega]
            dsimp only; rw [hyr_eq, ← ht, ht_eq, ← zpow_natCast x (r ^ (k - 1)), ← zpow_mul]; push_cast; rfl
          have heq_zp : Subgroup.zpowers (y ^ r) = Subgroup.zpowers (vC c).1 :=
            (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hv_in_yr) (by rw [Nat.card_zpowers, Nat.card_zpowers, hv_ord, hyr_ord])).symm
          have hyr_mem : y ^ r ∈ Subgroup.zpowers (vC c).1 := heq_zp ▸ Subgroup.mem_zpowers (y ^ r)
          rcases hyr_mem with ⟨s, hs⟩
          let m0 : ZMod r := (s : ZMod r)
          have hm0_eq : (vC c).1 ^ m0.val = y ^ r := by
            dsimp only at hs
            have hnn : 0 ≤ s % (r : ℤ) := Int.emod_nonneg s (Nat.cast_ne_zero.mpr hr.ne_zero)
            have hlt_z : s % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos s (Nat.cast_pos.mpr hr.pos)
            have hlt_n : (s % (r : ℤ)).toNat < r := (Int.toNat_lt hnn).mpr hlt_z
            have h1 : (vC c).1 ^ ((s % (r : ℤ)).toNat : ℤ) = (vC c).1 ^ s := by
              rw [Int.toNat_of_nonneg hnn]
              have hdiv := Int.emod_add_mul_ediv s (r : ℤ)
              have hvz : (vC c).1 ^ (r : ℤ) = 1 := by exact_mod_cast (hv_ord ▸ pow_orderOf_eq_one _)
              conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hvz, one_zpow, mul_one]
            have hval : m0.val = (s % (r : ℤ)).toNat := by
              dsimp only [m0]
              have hcast : (((s % (r : ℤ)).toNat : ℕ) : ZMod r) = (s : ZMod r) := by
                rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
                have hdiv := Int.emod_add_mul_ediv s (r : ℤ)
                have hrz : ((r : ℤ) : ZMod r) = 0 := by exact_mod_cast ZMod.natCast_self r
                conv_rhs => rw [← hdiv]; rw [Int.cast_add, Int.cast_mul, hrz, zero_mul, add_zero]
              rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_n]
            rw [hval, ← zpow_natCast, h1, hs]
          have hm0_ne0 : m0 ≠ 0 := fun h0 => by
            rw [h0, ZMod.val_zero, pow_zero] at hm0_eq; rw [← hm0_eq, orderOf_one] at hyr_ord; exact hr.ne_one hyr_ord.symm
          exact ⟨Units.mk0 m0 hm0_ne0, hm0_eq.symm⟩
        obtain ⟨m, hm_eq⟩ := hyr_in_v
        -- Now h := QuotientGroup.mk (y ^ 2) ∈ H has order r, fixes (vC c), and acts via +1 • (A * · * A⁻¹)!
        let h_y : H := QuotientGroup.mk y
        have hhy_pow_r : h_y ^ r = 1 := by
          dsimp only [h_y]; rw [← QuotientGroup.mk_pow, hm_eq]
          exact (QuotientGroup.eq_one_iff _).mpr (V.pow_mem (vC c).2 _)
        have hhy_ne1 : h_y ≠ 1 := fun h1 => by
          have hyV : y ∈ V := (QuotientGroup.eq_one_iff y).mp h1
          have hyr1 : y ^ r = 1 := congr_arg Subtype.val (hVexp ⟨y, hyV⟩)
          rw [hyr1, orderOf_one] at hyr_ord; exact hr.ne_one hyr_ord.symm
        have hhy_ord : orderOf h_y = r := orderOf_eq_prime hhy_pow_r hhy_ne1
        obtain ⟨ε, A, hε2, hA⟩ := he_sl (ρ h_y) ⟨h_y, rfl⟩
        -- Square h_y so ε^2 = 1 vanishes! Then B := A^2 commutes with matC c AND B^r is scalar!
        let B : Matrix.GeneralLinearGroup (Fin 2) (ZMod r) := A ^ 2
        have hB_act : ∀ w : Fin 3 → ZMod r, (e_sl ((ρ (h_y ^ 2)).1.mulVec w)).1 = B.1 * (e_sl w).1 * (B⁻¹).1 := fun w => by
          rw [map_pow, sq, Units.val_mul, ← Matrix.mulVec_mulVec, hA, hA]
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq, hε2, one_smul]
          dsimp only [B]; simp only [sq, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
        have hhy2_fix : (ρ (h_y ^ 2)).1.mulVec (eV (Additive.ofMul (vC c))) = eV (Additive.ofMul (vC c)) := by
          -- y commutes with y^r = (vC c)^m, hence with (vC c)!
          have hy_comm_v : y * (vC c).1 = (vC c).1 * y := by
            have h1 : y * y ^ r = y ^ r * y := by rw [← pow_succ', ← pow_succ]
            rw [hm_eq] at h1
            have hcop : Nat.Coprime m.val.val r := (hr.coprime_iff_not_dvd.mpr fun hd =>
              absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => m.ne_zero ((ZMod.val_eq_zero _).mp h0)) hd)
                (by have := m.val.val_lt; omega)).symm
            -- Express vC c as a power of (vC c)^m.val.val!
            let mi : (ZMod r)ˣ := m⁻¹
            have hpow_back : ((vC c).1 ^ m.val.val) ^ mi.val.val = (vC c).1 := by
              rw [← pow_mul]
              have hmod : (m.val.val * mi.val.val) % r = 1 := by
                rw [← ZMod.val_mul, show m.val * mi.val = 1 from congr_arg Units.val (mul_inv_cancel m), ZMod.val_one]
              conv_lhs => rw [← Nat.div_add_mod (m.val.val * mi.val.val) r, hmod]
              rw [pow_add, pow_mul, show (vC c).1 ^ r = 1 from congr_arg Subtype.val (hVexp (vC c)), one_pow, one_mul, pow_one]
            rw [← hpow_back]; exact (Commute.pow_right h1 mi.val.val).eq
          have hconj : y ^ 2 * (vC c).1 * (y ^ 2)⁻¹ = (vC c).1 := by
            have hc2 : y ^ 2 * (vC c).1 = (vC c).1 * y ^ 2 := (Commute.pow_left hy_comm_v 2).eq
            rw [hc2]; group
          rw [hρ_mulVec]; dsimp only [h_y]; rw [← QuotientGroup.mk_pow, hActV_apply]
          congr 2; exact Subtype.ext hconj
        have hB_comm_M : B.1 * (matC c).1 = (matC c).1 * B.1 := by
          have h1 := hB_act (eV (Additive.ofMul (vC c)))
          rw [hhy2_fix] at h1
          simp only [vC, ofMul_toMul, LinearEquiv.apply_symm_apply] at h1
          have h2 := congr_arg (· * B.1) h1
          rw [Matrix.mul_assoc, show (B⁻¹).1 * B.1 = 1 from congr_arg Units.val (inv_mul_cancel B), Matrix.mul_one] at h2
          exact h2.symm
        have hM_ns : ¬ ∃ lam : ZMod r, (matC c).1 = Matrix.scalar (Fin 2) lam := by
          rintro ⟨lam, hlam⟩; have := congr_fun (congr_fun hlam 1) 0; simp [matC, Matrix.scalar_apply] at this
        obtain ⟨a0, b0, hB_eq⟩ := mat2_comm_in_alg (matC c).1 B.1 hM_ns hB_comm_M
        -- B^r commutes with ALL of sl_2(𝔽_r) (since (h_y^2)^r = 1)!
        have hBr_cent : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod r), X.trace = 0 → (B ^ r).1 * X = X * (B ^ r).1 := fun X hX => by
          have hpow : ∀ n : ℕ, ∀ w : Fin 3 → ZMod r,
              (e_sl ((ρ ((h_y ^ 2) ^ n)).1.mulVec w)).1 = (B ^ n).1 * (e_sl w).1 * ((B ^ n)⁻¹).1 := fun n => by
            induction n with
            | zero => intro w; simp [Matrix.one_mulVec]
            | succ n ih =>
              intro w; rw [pow_succ', map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hB_act, ih]
              simp only [pow_succ', mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
          have hr1 : (h_y ^ 2) ^ r = 1 := by rw [← pow_mul, mul_comm, pow_mul, hhy_pow_r, one_pow]
          have h1 := hpow r (e_sl.symm ⟨X, hX⟩)
          rw [hr1, map_one, Units.val_one, Matrix.one_mulVec, LinearEquiv.apply_symm_apply] at h1
          have h2 := congr_arg (· * (B ^ r).1) h1
          rw [Matrix.mul_assoc, show ((B ^ r)⁻¹).1 * (B ^ r).1 = 1 from congr_arg Units.val (inv_mul_cancel _), Matrix.mul_one] at h2
          exact h2.symm
        -- Compute (B^r).1 = (a0 • 1 + b0 • M)^r = a0 • 1 + b0 * (-c)^((r-1)/2) • M by Frobenius in char r!
        have hM_sq : (matC c).1 * (matC c).1 = -(c : ZMod r) • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
          ext i j; rcases fin2_cases_om i with rfl | rfl <;> rcases fin2_cases_om j with rfl | rfl <;>
            simp [matC, Matrix.mul_apply, Fin.sum_univ_two]
        have hBr_val : (B ^ r).1 = a0 • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) +
            (b0 * (-(c : ZMod r)) ^ ((r - 1) / 2)) • (matC c).1 := by
          have hcoe : (B ^ r).1 = B.1 ^ r := by
            have h1 : ∀ n : ℕ, (B ^ n).1 = B.1 ^ n := fun n => by
              induction n with | zero => rfl | succ n ih => rw [pow_succ, pow_succ, Units.val_mul, ih]
            exact h1 r
          rw [hcoe, hB_eq]
          have hcomm : Commute (a0 • (1 : Matrix (Fin 2) (Fin 2) (ZMod r))) (b0 • (matC c).1) := by
            show (a0 • 1) * (b0 • (matC c).1) = (b0 • (matC c).1) * (a0 • 1)
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_comm]
          -- Binomial expansion in char r: middle terms vanish!
          have hpow_add : (a0 • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) + b0 • (matC c).1) ^ r =
              (a0 • (1 : Matrix (Fin 2) (Fin 2) (ZMod r))) ^ r + (b0 • (matC c).1) ^ r := by
            rw [hcomm.add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Matrix.mul_one, Nat.sub_self, pow_zero, Matrix.mul_one]
            have hrg : Finset.range r = Finset.range ((r - 1) + 1) := congr_arg Finset.range (Nat.sub_add_cancel hr.one_le).symm
            rw [hrg, Finset.sum_range_succ']
            simp only [pow_zero, Matrix.one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Matrix.mul_one]
            have hmid : ∑ j ∈ Finset.range (r - 1),
                (a0 • (1 : Matrix (Fin 2) (Fin 2) (ZMod r))) ^ (j + 1) * (b0 • (matC c).1) ^ (r - (j + 1)) *
                  ((r.choose (j + 1) : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod r)) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hlt : j + 1 < r := by have := Finset.mem_range.mp hj; omega
              have hdvd : r ∣ r.choose (j + 1) := by
                have hfac := Nat.choose_mul_factorial_mul_factorial hlt.le
                have hr_dvd_fac : r ∣ r.factorial := Nat.dvd_factorial hr.pos le_rfl
                rw [← hfac] at hr_dvd_fac
                have h1 : ¬ r ∣ (j + 1).factorial := fun h => by have := hr.dvd_factorial.mp h; omega
                have h2 : ¬ r ∣ (r - (j + 1)).factorial := fun h => by have := hr.dvd_factorial.mp h; omega
                exact ((hr.dvd_mul.mp ((hr.dvd_mul.mp hr_dvd_fac).resolve_right h2)).resolve_right h1)
              have hcast : ((r.choose (j + 1) : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod r)) = 0 := by
                rcases hdvd with ⟨t, ht⟩
                ext i₁ j₁; simp only [Matrix.natCast_apply, Matrix.zero_apply, Matrix.diagonal_apply]
                split_ifs
                · rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]
                · simp
              rw [hcast, mul_zero]
            rw [hmid, zero_add, add_comm]
          rw [hpow_add, smul_pow, smul_pow, one_pow, ZMod.pow_card, ZMod.pow_card]
          -- Compute M^r = (-c)^((r-1)/2) • M!
          have hMr : (matC c).1 ^ r = (-(c : ZMod r)) ^ ((r - 1) / 2) • (matC c).1 := by
            have hodd' : r = 2 * ((r - 1) / 2) + 1 := by rcases hr.odd_of_ne_two hodd with ⟨t, ht⟩; omega
            have hpow2 : ∀ t : ℕ, ((matC c).1 ^ 2) ^ t = (-(c : ZMod r)) ^ t • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := fun t => by
              induction t with
              | zero => simp
              | succ t ih => rw [pow_succ, ih, sq, hM_sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, pow_succ]
            conv_lhs => rw [show (matC c).1 ^ r = (matC c).1 ^ (2 * ((r - 1) / 2) + 1) from congr_arg ((matC c).1 ^ ·) hodd']
            rw [pow_succ, pow_mul, hpow2 ((r - 1) / 2)]
            rw [Matrix.smul_mul, Matrix.one_mul]
          rw [hMr, smul_smul]
        -- Commuting with diag(1, -1) ∈ sl_2(𝔽_r) kills the (1, 0) entry b0 * (-c)^((r-1)/2) of B^r!
        have hdiag_tr : (Matrix.of ![![(1 : ZMod r), 0], ![0, -1]]).trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two]
        have hc_diag := congr_fun (congr_fun (hBr_cent _ hdiag_tr) 1) 0
        rw [hBr_val] at hc_diag
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          matC, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at hc_diag
        have hcoeff0 : b0 * (-(c : ZMod r)) ^ ((r - 1) / 2) = 0 :=
          (mul_eq_zero.mp (by linear_combination hc_diag : (2 : ZMod r) * (b0 * (-(c : ZMod r)) ^ ((r - 1) / 2)) = 0)).resolve_left h2ne
        have hb0 : b0 = 0 := (mul_eq_zero.mp hcoeff0).resolve_right (pow_ne_zero _ (neg_ne_zero.mpr c.ne_zero))
        -- Therefore B = a0 • 1 is scalar, so ρ(h_y^2) = 1, contradicting orderOf h_y = r (odd)!
        have hρ_hy2 : ρ (h_y ^ 2) = 1 := by
          apply Units.ext; apply Matrix.toLin'.injective; apply LinearMap.ext; intro w
          apply e_sl.injective; apply Subtype.ext
          rw [Matrix.toLin'_apply, Units.val_one, Matrix.toLin'_one, LinearMap.id_apply, hB_act w, hB_eq, hb0, zero_smul, add_zero]
          have ha0_ne : a0 ≠ 0 := fun h0 => by
            have hB0 : B.1 = 0 := by rw [hB_eq, h0, hb0]; simp
            have h1 := congr_arg Units.val (mul_inv_cancel B)
            rw [Units.val_mul, Units.val_one, hB0, Matrix.zero_mul] at h1
            exact zero_ne_one (congr_fun (congr_fun h1 0) 0)
          have hBi : (B⁻¹).1 = a0⁻¹ • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
            have h1 := congr_arg Units.val (inv_mul_cancel B)
            rw [Units.val_mul, Units.val_one, hB_eq, hb0, zero_smul, add_zero, Matrix.mul_smul, Matrix.mul_one] at h1
            have h2 := congr_arg (a0⁻¹ • ·) h1; rw [smul_smul, inv_mul_cancel₀ ha0_ne, one_smul] at h2; exact h2
          rw [hBi, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ ha0_ne, one_smul]
        have hhy2_1 : h_y ^ 2 = 1 := hρ_inj (hρ_hy2.trans (map_one ρ).symm)
        have hdvd := orderOf_dvd_of_pow_eq_one hhy2_1; rw [hhy_ord] at hdvd
        exact hodd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdvd)
      -- Now apply lem_2_3_centralizer_proved.1 at prime r!
      have hr_dvd_G : r ∣ Nat.card G := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup V
        rw [h1]; exact dvd_mul_of_dvd_left hrH _
      obtain ⟨P_r⟩ := (inferInstance : Nonempty (Sylow r G))
      have hPr_nc : ¬ IsCyclic P_r := fun hc => by
        have hV_le : V ≤ (P_r : Subgroup G) := hVp.le_sylow_of_normal P_r
        exact hVnc (isCyclic_of_injective_hom_om hc ⟨⟨fun x => ⟨x.1, hV_le x.2⟩, rfl⟩, fun _ _ => rfl⟩
          (fun a b h => Subtype.ext (congr_arg (fun z : P_r => z.1) h)))
      have hloc_r : HasLocalPropertyR G r := (lem_2_1_basics_proved.2.2.mp hR) r hr hr_dvd_G
      have hbound := (lem_2_3_centralizer_proved r hr P_r hPr_nc hloc_r).1
      -- Map c ∈ (ZMod r)ˣ injectively into the set of high-centralizer conjugacy classes (size ≤ 2), contradicting r - 1 ≥ 4!
      let HighSet := {cl : ConjClasses G // ∀ x ∈ cl.carrier, IsPElement r x ∧
        (maxCyclicOrder G r x) ^ 2 < pPart r (Nat.card (Subgroup.centralizer ({x} : Set G)))}
      let f_cl : (ZMod r)ˣ → HighSet := fun c =>
        ⟨ConjClasses.mk (vC c).1, fun x hx => by
          rcases ConjClasses.mem_carrier_iff_mk_eq.mp hx |> Quotient.exact with ⟨gu, hgu⟩
          have hx_eq : x = gu.1⁻¹ * (vC c).1 * gu.1 := by
            have h1 : gu.1 * x = (vC c).1 * gu.1 := hgu
            calc x = gu.1⁻¹ * (gu.1 * x) := by group
              _ = gu.1⁻¹ * ((vC c).1 * gu.1) := by rw [h1]
              _ = gu.1⁻¹ * (vC c).1 * gu.1 := by group
          set g : G := gu.1⁻¹
          have hx_eq' : x = g * (vC c).1 * g⁻¹ := by dsimp only [g]; rwa [inv_inv]
          rw [hx_eq']
          -- g * (vC c).1 * g⁻¹ has the SAME properties as (vC c).1!
          have hx_r : IsPElement r (g * (vC c).1 * g⁻¹) := ⟨1, by
            rw [pow_one]
            have h1 : (g * (vC c).1 * g⁻¹) ^ r = 1 := by
              have hcp := map_pow (MulAut.conj g) (vC c).1 r
              change g * (vC c).1 ^ r * g⁻¹ = (g * (vC c).1 * g⁻¹) ^ r at hcp
              rw [← hcp, show (vC c).1 ^ r = 1 from congr_arg Subtype.val (hVexp (vC c))]; group
            have hne1 : g * (vC c).1 * g⁻¹ ≠ 1 := fun h0 => c.ne_zero (by
              have hv1 : (vC c).1 = 1 := by calc (vC c).1 = g⁻¹ * (g * (vC c).1 * g⁻¹) * g := by group
                _ = 1 := by rw [h0]; group
              have hv0 : Additive.ofMul (vC c) = 0 := congr_arg Additive.ofMul (Subtype.ext hv1)
              have := hvC_det c; rw [hv0, map_zero, map_zero] at this; simpa using this.symm)
            exact orderOf_eq_prime h1 hne1⟩
          refine ⟨hx_r, ?_⟩
          have hm_conj : maxCyclicOrder G r (g * (vC c).1 * g⁻¹) = maxCyclicOrder G r (vC c).1 := by
            unfold maxCyclicOrder; congr 1; ext n; constructor
            · rintro ⟨C, h, hCp, hCcyc, hmem, hcard⟩
              refine ⟨C, h * g, hCp, hCcyc, ?_, hcard⟩
              convert hmem using 1; group
            · rintro ⟨C, h, hCp, hCcyc, hmem, hcard⟩
              refine ⟨C, h * g⁻¹, hCp, hCcyc, ?_, hcard⟩
              convert hmem using 1; group
          have hV_le_C : V ≤ Subgroup.centralizer ({g * (vC c).1 * g⁻¹} : Set G) := fun w hw =>
            Subgroup.mem_centralizer_iff.mpr fun _ h1 => h1 ▸ congr_arg Subtype.val
              ((IsMulCommutative.is_comm (M := V)).comm ⟨g * (vC c).1 * g⁻¹, hVmin.1.conj_mem _ (vC c).2 g⟩ ⟨w, hw⟩)
          have hpp_ge : r ^ 3 ≤ pPart r (Nat.card (Subgroup.centralizer ({g * (vC c).1 * g⁻¹} : Set G))) := by
            have hdvd : r ^ 3 ∣ Nat.card (Subgroup.centralizer ({g * (vC c).1 * g⁻¹} : Set G)) := by
              rw [← hV_card]; exact Subgroup.card_dvd_of_le hV_le_C
            unfold pPart; exact Nat.pow_le_pow_right hr.pos ((Nat.Prime.pow_dvd_iff_le_factorization hr Nat.card_pos.ne').mp hdvd)
          have hm_le_r : maxCyclicOrder G r (g * (vC c).1 * g⁻¹) ≤ r := hm_conj ▸ hm_le c
          calc (maxCyclicOrder G r (g * (vC c).1 * g⁻¹)) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hm_le_r 2
            _ < r ^ 3 := Nat.pow_lt_pow_right hr.one_lt (by decide)
            _ ≤ pPart r (Nat.card (Subgroup.centralizer ({g * (vC c).1 * g⁻¹} : Set G))) := hpp_ge⟩
      have hf_inj : Function.Injective f_cl := fun c₁ c₂ h => by
        have hmk : ConjClasses.mk (vC c₁).1 = ConjClasses.mk (vC c₂).1 := congr_arg Subtype.val h
        rcases Quotient.exact hmk with ⟨gu, hgu⟩
        have hconj : gu.1 * (vC c₁).1 * gu.1⁻¹ = (vC c₂).1 := by
          have h1 : gu.1 * (vC c₁).1 = (vC c₂).1 * gu.1 := hgu
          calc gu.1 * (vC c₁).1 * gu.1⁻¹ = ((vC c₂).1 * gu.1) * gu.1⁻¹ := by rw [h1]
            _ = (vC c₂).1 := by group
        apply Units.ext
        have heqV : (⟨gu.1 * (vC c₁).1 * gu.1⁻¹, hVmin.1.conj_mem _ (vC c₁).2 gu.1⟩ : V) = vC c₂ := Subtype.ext hconj
        rw [← hvC_det c₁, ← hvC_det c₂, ← hdet_inv gu.1 (vC c₁), heqV]
      have hcard_le : Nat.card (ZMod r)ˣ ≤ Nat.card HighSet := Nat.card_le_card_of_injective f_cl hf_inj
      have hbound' : Nat.card HighSet ≤ 2 := hbound
      rw [Nat.card_eq_fintype_card, ZMod.card_units] at hcard_le
      omega

end OddModuleHelpers

end Rukolaine.Proofs
