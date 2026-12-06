/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Defs.ExternalHypotheses
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.SolvableMain
public import Rukolaine.Proofs.PSL2Classification
public import Rukolaine.Proofs.PSL2Analysis
public import Rukolaine.Proofs.SL2Sufficiency
public import Rukolaine.Proofs.F11Frobenius
public import Rukolaine.Proofs.PSL3_3AndPSL3_4
public import Rukolaine.Proofs.Section5Central
public import Rukolaine.Proofs.Section5Noncentral
public import Rukolaine.Proofs.Section5Main

/-!
# Pairwise Non-Isomorphism of Theorem 1.3 Tags (`thm_1_3_pairwise_nonisom_proved`)

This module proves `thm_1_3_pairwise_nonisom_proved`: distinct tags in `NonsolvableRukolaineTag`
represent pairwise non-isomorphic finite groups.
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical BigOperators

namespace Rukolaine.Proofs

section PairwiseHelpers

private lemma isSolvable_of_comm_pe {G : Type*} [Group G] [IsMulCommutative G] : Group.IsSolvable G := by
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  exact inferInstance

private lemma card_PSL2_field (K : Type*) [Field K] [Finite K] (p : ℕ) [CharP K p] [Fact p.Prime] :
    Nat.card (PSL(2, K)) = Nat.card K * ((Nat.card K) ^ 2 - 1) / Nat.gcd 2 (Nat.card K - 1) :=
  card_PSL2_field_nc K p

/-- Cardinality of the group associated to each `NonsolvableRukolaineTag`. -/
private def tagCard : NonsolvableRukolaineTag → ℕ
  | .psl2_even f _ => 2 ^ f * ((2 ^ f) ^ 2 - 1)
  | .psl2_odd_prime p _ _ => p * (p ^ 2 - 1) / 2
  | .psl2_odd_sq p _ _ => p ^ 2 * ((p ^ 2) ^ 2 - 1) / 2
  | .psl3_3 => 5616
  | .m11 => 7920
  | .j1 => 175560
  | .pgl2_odd p f _ _ _ _ => p ^ f * ((p ^ f) ^ 2 - 1)
  | .m10 => 720
  | .psl2_2r_semidirect r _ _ => 2 ^ r * ((2 ^ r) ^ 2 - 1) * r
  | .sl2_prime p _ _ => p * (p ^ 2 - 1)
  | .two_minus_pgl2_prime p _ _ => 2 * (p * (p ^ 2 - 1))
  | .f11sq_sl2_5 => 14520

private lemma card_eq_tagCard (hATLAS : ATLASThinGroupFacts)
    {G : Type} [Group G] [Finite G] {t : NonsolvableRukolaineTag}
    (ht : RealizesNonsolvableTag G t) :
    Nat.card G = tagCard t := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  cases t with
  | psl2_even f hf =>
    rcases ht with ⟨e⟩; simp only [tagCard]
    rw [Nat.card_congr e.toEquiv, card_PSL2_field (GaloisField 2 f) 2, GaloisField.card 2 f (by omega)]
    have hgcd : Nat.gcd 2 (2 ^ f - 1) = 1 := by
      change Nat.Coprime 2 (2 ^ f - 1)
      rw [Nat.coprime_two_left]
      have hpos : 1 ≤ 2 ^ f := Nat.one_le_pow _ _ (by norm_num)
      obtain ⟨m, hm⟩ : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega)
      rw [Nat.odd_iff]; omega
    rw [hgcd, Nat.div_one]
  | psl2_odd_prime p hp hp7 =>
    haveI : Fact p.Prime := ⟨hp⟩; rcases ht with ⟨e⟩; simp only [tagCard]
    rw [Nat.card_congr e.toEquiv, card_PSL2_field (ZMod p) p, Nat.card_zmod]
    have hgcd : Nat.gcd 2 (p - 1) = 2 := Nat.gcd_eq_left (by obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega)
    rw [hgcd]
  | psl2_odd_sq p hp hp3 =>
    haveI : Fact p.Prime := ⟨hp⟩; rcases ht with ⟨e⟩; simp only [tagCard]
    rw [Nat.card_congr e.toEquiv, card_PSL2_field (GaloisField p 2) p, GaloisField.card p 2 (by norm_num)]
    have hgcd : Nat.gcd 2 (p ^ 2 - 1) = 2 := Nat.gcd_eq_left (by
      obtain ⟨k, hk⟩ := (hp.odd_of_ne_two (by omega)).pow (n := 2); omega)
    rw [hgcd]
  | psl3_3 =>
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩; rcases ht with ⟨e⟩; simp only [tagCard]
    obtain ⟨ePSL⟩ := psl3_mulEquiv_sl3_of_fermat 3 1 (by decide)
    rw [Nat.card_congr e.toEquiv, Nat.card_congr ePSL.toEquiv, card_SL3_field (ZMod 3), Nat.card_zmod]; norm_num
  | m11 =>
    rcases ht with ⟨e⟩; simp only [tagCard]
    rw [Nat.card_congr e.toEquiv, hATLAS.2.2.1.2.2.1]
  | j1 =>
    rcases ht with ⟨e⟩; simp only [tagCard]
    rw [Nat.card_congr e.toEquiv, hATLAS.2.2.2.1.2.2.1]
  | pgl2_odd p f hp _ hf _ =>
    haveI : Fact p.Prime := ⟨hp⟩; rcases ht with ⟨e⟩; simp only [tagCard]
    rw [Nat.card_congr e.toEquiv, card_PGL2_field (GaloisField p f), GaloisField.card p f (by omega)]
  | m10 =>
    rcases ht with ⟨e⟩; simp only [tagCard]
    -- M10Group has order 720 (from m10SignHom index 2 in PGammaL2 3 2 of order 1440)
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let K := GaloisField 3 2
    have hK_card : Nat.card K = 9 := GaloisField.card 3 2 (by norm_num)
    have hPG_card : Nat.card (PGammaL2 3 2 (by decide)) = 1440 := by
      let eP : PGammaL2 3 2 (by decide) ≃ PGL(2, K) × Multiplicative (ZMod 2) :=
        { toFun := fun x => (x.left, x.right), invFun := fun p => ⟨p.1, p.2⟩,
          left_inv := fun _ => SemidirectProduct.ext rfl rfl, right_inv := fun _ => Prod.ext rfl rfl }
      rw [Nat.card_congr eP, Nat.card_prod, card_PGL2_field K, hK_card,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; norm_num
    have hrange_card : Nat.card m10SignHom.range = 2 := by
      have hsub : ∀ z ∈ m10SignHom.range, z = 1 ∨ z = -1 := by
        rintro _ ⟨x, rfl⟩
        have hsq : m10SignHom x ^ 2 = 1 := by
          change (detQuarticPGL2_9 x.left * (-1 : Kˣ) ^ (Multiplicative.toAdd x.right).val) ^ 2 = 1
          rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, show (-1 : Kˣ) ^ 2 = 1 by simp, one_pow, mul_one]
          obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective x.left
          rw [← hA]
          change ((Matrix.GeneralLinearGroup.det A) ^ 4) ^ 2 = 1
          rw [← pow_mul, show 4 * 2 = 8 from rfl]
          letI : Fintype K := Fintype.ofFinite K
          have hKu : Fintype.card Kˣ = 8 := by
            rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hK_card]
          rw [← hKu]; exact pow_card_eq_one
        rcases sq_eq_one_iff.mp (congr_arg Units.val hsq) with h1 | hm1
        · left; exact Units.ext h1
        · right; exact Units.ext hm1
      have hm1_mem : (-1 : Kˣ) ∈ m10SignHom.range :=
        ⟨SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)), by
          change detQuarticPGL2_9 1 * (-1 : Kˣ) ^ (1 : ZMod 2).val = -1; simp [ZMod.val_one]⟩
      have hm1_ne1 : (-1 : Kˣ) ≠ 1 := fun h => by
        have h2 : (2 : K) = 0 := by have hv : (-1 : K) = 1 := congr_arg Units.val h; linear_combination -hv
        have h3 : 3 ∣ 2 := (CharP.cast_eq_zero_iff K 3 2).mp (by simpa using h2); norm_num at h3
      letI : Fintype m10SignHom.range := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      have hS : (Finset.univ : Finset m10SignHom.range) = {1, ⟨-1, hm1_mem⟩} := by
        ext ⟨z, hz⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, true_iff]
        exact hsub z hz
      rw [← Finset.card_univ, hS, Finset.card_pair (fun h => hm1_ne1 (congr_arg Subtype.val h).symm)]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup m10SignHom.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange m10SignHom).toEquiv, hrange_card, hPG_card] at h1
    rw [Nat.card_congr e.toEquiv]; change Nat.card m10SignHom.ker = 720; omega
  | psl2_2r_semidirect r hr hr5 =>
    haveI : Fact r.Prime := ⟨hr⟩; rcases ht with ⟨e⟩; simp only [tagCard]
    rw [Nat.card_congr e.toEquiv]
    let eP : PSL2FieldExt r ≃ PSL(2, GaloisField 2 r) × Multiplicative (ZMod r) :=
      { toFun := fun x => (x.left, x.right), invFun := fun p => ⟨p.1, p.2⟩,
        left_inv := fun _ => SemidirectProduct.ext rfl rfl, right_inv := fun _ => Prod.ext rfl rfl }
    rw [Nat.card_congr eP, Nat.card_prod, card_PSL2_field (GaloisField 2 r) 2,
      GaloisField.card 2 r (by omega), Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hgcd : Nat.gcd 2 (2 ^ r - 1) = 1 := by
      rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_two_left]
      obtain ⟨m, hm⟩ : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
      have h1' : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
      rw [Nat.odd_iff]; omega
    rw [hgcd, Nat.div_one]
  | sl2_prime p hp _ =>
    haveI : Fact p.Prime := ⟨hp⟩; rcases ht with ⟨e⟩; simp only [tagCard]
    rw [Nat.card_congr e.toEquiv, card_SL2_zmod p]
  | two_minus_pgl2_prime p hp hp5 =>
    haveI : Fact p.Prime := ⟨hp⟩; rcases ht with ⟨e⟩; simp only [tagCard]
    -- TwoMinusPGL2 p has order 2 * |PGL(2, ZMod p)| = 2 * p * (p^2 - 1)!
    have hcard_2m : Nat.card (TwoMinusPGL2 p) = 2 * (p * (p ^ 2 - 1)) := by
      -- TwoMinusPGL2 p is index-1? Wait: use the exact surjection TwoMinusPGL2 p →* PGL(2, ZMod p) with kernel {1, -1}!
      let K := GaloisField p 2
      have hchar2 : (2 : K) ≠ 0 := fun h0 => (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)))
      let π0 : TwoMinusPGL2 p →* PGL(2, K) := (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := K)).comp (TwoMinusPGL2 p).subtype
      let mapM : GL (Fin 2) (ZMod p) →* GL (Fin 2) K :=
        Units.map (RingHom.mapMatrix (algebraMap (ZMod p) K)).toMonoidHom
      have hgl2_ker : (gl2ToPGL2Sq p).ker = Subgroup.center (GL (Fin 2) (ZMod p)) := by
        ext A; simp only [MonoidHom.mem_ker, gl2ToPGL2Sq]; constructor
        · intro hA
          have hZ : mapM A ∈ Subgroup.center (GL (Fin 2) K) := (QuotientGroup.eq_one_iff _).mp hA
          rw [Subgroup.mem_center_iff] at hZ ⊢; intro B; apply Units.ext; ext i j
          have h1 := congr_fun (congr_fun (congr_arg (Units.val : GL (Fin 2) K → Matrix (Fin 2) (Fin 2) K) (hZ (mapM B))) i) j
          apply (algebraMap (ZMod p) K).injective; simpa [mapM, Matrix.mul_apply] using h1
        · intro hA; apply (QuotientGroup.eq_one_iff _).mpr; obtain ⟨c, hc⟩ := gl2_center_eq_scalar A hA
          rw [Subgroup.mem_center_iff]; intro B; apply Units.ext
          have hval : (mapM A).1 = Matrix.scalar (Fin 2) (algebraMap (ZMod p) K c) := by
            have h1 := congr_arg Units.val hc; ext i j; fin_cases i <;> fin_cases j <;> simp [mapM, h1, Matrix.scalar_apply]
          change B.1 * (mapM A).1 = (mapM A).1 * B.1
          rw [hval]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two, mul_comm]
      have hπ0_range : π0.range = (gl2ToPGL2Sq p).range := by
        apply le_antisymm
        · rintro _ ⟨g, rfl⟩; rcases g.2 with ⟨A, _, hA⟩; exact ⟨A, hA⟩
        · rintro _ ⟨A, rfl⟩
          have hdet_ne : A.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit).ne_zero
          let dK : Kˣ := Units.mk0 (algebraMap (ZMod p) K A.1.det)
            (fun h0 => hdet_ne ((algebraMap (ZMod p) K).injective (h0.trans (map_zero _).symm)))
          have hdK_pm1 : dK ^ (p - 1) = 1 := Units.ext (by
            rw [Units.val_pow_eq_pow_val, Units.val_one]
            change (algebraMap (ZMod p) K A.1.det) ^ (p - 1) = 1
            rw [← map_pow, ZMod.pow_card_sub_one_eq_one hdet_ne, map_one])
          obtain ⟨g, hg⟩ := (inferInstance : IsCyclic Kˣ).exists_generator
          have hg_ord : orderOf g = p ^ 2 - 1 := by
            letI : Fintype K := Fintype.ofFinite K
            rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
              ← Nat.card_eq_fintype_card, GaloisField.card p 2 (by norm_num)]
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg dK)
          have h2k : (2 : ℤ) ∣ k := by
            have hdvd : ((p ^ 2 - 1 : ℕ) : ℤ) ∣ k * ((p - 1 : ℕ) : ℤ) := by
              have h1 : (orderOf g : ℤ) = ((p ^ 2 - 1 : ℕ) : ℤ) := by exact_mod_cast hg_ord
              rw [← h1]; apply orderOf_dvd_iff_zpow_eq_one.mpr; rw [zpow_mul, hk, zpow_natCast]; exact hdK_pm1
            have hfact : ((p ^ 2 - 1 : ℕ) : ℤ) = (p + 1 : ℤ) * ((p - 1 : ℕ) : ℤ) := by
              have hle : 1 ≤ p := hp.one_le; zify [hle, show 1 ≤ p ^ 2 by nlinarith]; ring
            rw [hfact] at hdvd
            have hp1_dvd : (p + 1 : ℤ) ∣ k := (mul_dvd_mul_iff_right (by omega : ((p - 1 : ℕ) : ℤ) ≠ 0)).mp hdvd
            obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega); exact dvd_trans ⟨m + 1, by omega⟩ hp1_dvd
          obtain ⟨t, rfl⟩ := h2k
          let r : K := ((g ^ t : Kˣ) : K)
          have hr_ne : r ≠ 0 := (g ^ t : Kˣ).ne_zero
          have hr_sq : r ^ 2 = algebraMap (ZMod p) K A.1.det := by
            dsimp only [r]
            have hpow : (g ^ t : Kˣ) ^ (2 : ℕ) = dK := by
              rw [← zpow_natCast, ← zpow_mul, mul_comm t ((2 : ℕ) : ℤ)]
              simpa using hk
            exact (Units.val_pow_eq_pow_val (g ^ t : Kˣ) 2).symm.trans (congr_arg Units.val hpow)
          let M : Matrix (Fin 2) (Fin 2) K := r⁻¹ • A.1.map (algebraMap (ZMod p) K)
          have hM_det : M.det = 1 := by
            dsimp only [M]; rw [Matrix.det_smul, Fintype.card_fin]
            have hmd : (A.1.map (algebraMap (ZMod p) K)).det = algebraMap (ZMod p) K A.1.det :=
              (RingHom.map_det (algebraMap (ZMod p) K) A.1).symm
            rw [hmd, ← hr_sq, inv_pow]
            exact inv_mul_cancel₀ (pow_ne_zero 2 hr_ne)
          let MSL : SL(2, K) := ⟨M, hM_det⟩
          have hMSL_eq : Matrix.SpecialLinearGroup.toPGL MSL = gl2ToPGL2Sq p A := by
            apply QuotientGroup.eq.mpr
            have hscal : (Matrix.SpecialLinearGroup.toGL MSL)⁻¹ * mapM A =
                Units.map (Matrix.scalar (Fin 2)).toMonoidHom (Units.mk0 r hr_ne) := by
              apply inv_mul_eq_of_eq_mul; apply Units.ext
              change (A.1.map (algebraMap (ZMod p) K)) = M * Matrix.scalar (Fin 2) r
              ext i j; fin_cases i <;> fin_cases j <;>
                (simp [M, Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two]; rw [mul_right_comm, inv_mul_cancel₀ hr_ne, one_mul])
            change (Matrix.SpecialLinearGroup.toGL MSL)⁻¹ * mapM A ∈ Subgroup.center (GL (Fin 2) K)
            rw [hscal, Subgroup.mem_center_iff]; intro B; apply Units.ext
            change B.1 * Matrix.scalar (Fin 2) r = Matrix.scalar (Fin 2) r * B.1
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two, mul_comm]
          exact ⟨⟨MSL, ⟨A, Subgroup.mem_top A, hMSL_eq.symm⟩⟩, hMSL_eq⟩
      have hker2 : Nat.card π0.ker = 2 := by
        have hneg1_mem : (-1 : SL(2, K)) ∈ TwoMinusPGL2 p := by
          change Matrix.SpecialLinearGroup.toPGL (-1 : SL(2, K)) ∈ Subgroup.map (gl2ToPGL2Sq p) ⊤
          have h1 : Matrix.SpecialLinearGroup.toPGL (-1 : SL(2, K)) = 1 := by
            apply (QuotientGroup.eq_one_iff _).mpr; rw [Subgroup.mem_center_iff]; intro B; apply Units.ext; change B.1 * (-1) = (-1) * B.1; simp
          rw [h1]; exact Subgroup.one_mem _
        have hneg1_ne : (⟨-1, hneg1_mem⟩ : TwoMinusPGL2 p) ≠ 1 := fun h => hchar2 (by
          have h00 := congr_fun (congr_fun (congr_arg (fun z : TwoMinusPGL2 p => z.1.1) h) 0) 0; simp at h00; linear_combination -h00)
        letI : Fintype π0.ker := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        have hS : (Finset.univ : Finset π0.ker) = {1, ⟨⟨-1, hneg1_mem⟩, by
          apply (QuotientGroup.eq_one_iff _).mpr; rw [Subgroup.mem_center_iff]; intro B; apply Units.ext; change B.1 * (-1) = (-1) * B.1; simp⟩} := by
          ext ⟨g, hg⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          have hZ : Matrix.SpecialLinearGroup.toGL g.1 ∈ Subgroup.center (GL (Fin 2) K) := (QuotientGroup.eq_one_iff _).mp hg
          obtain ⟨c, hc⟩ := gl2_center_eq_scalar _ hZ
          have hval : g.1.1 = Matrix.scalar (Fin 2) (c : K) := congr_arg Units.val hc
          have hdet : (c : K) ^ 2 = 1 := by have := g.1.2; rw [hval, Matrix.det_fin_two] at this; simpa [Matrix.scalar_apply, sq] using this
          rcases sq_eq_one_iff.mp hdet with hc1 | hcm1
          · left; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; rw [hval, hc1]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
          · right; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; rw [hval, hcm1]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
        rw [← Finset.card_univ, hS, Finset.card_pair (fun h => hneg1_ne (congr_arg Subtype.val h).symm)]
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup π0.ker
      let eR : PGL(2, ZMod p) ≃* π0.range :=
        ((QuotientGroup.quotientMulEquivOfEq hgl2_ker.symm).trans (QuotientGroup.quotientKerEquivRange (gl2ToPGL2Sq p))).trans
          (MulEquiv.subgroupCongr hπ0_range.symm)
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange π0).toEquiv, ← Nat.card_congr eR.toEquiv, card_PGL2_zmod p, hker2] at h1
      linarith
    rw [Nat.card_congr e.toEquiv, hcard_2m]
  | f11sq_sl2_5 =>
    rcases ht with ⟨e⟩; simp only [tagCard]
    rw [Nat.card_congr e.toEquiv, card_F11SqSL2_5]

/-- Strict monotonicity helper: `q * (q^2 - 1)` determines `q ≥ 2` uniquely. -/
private lemma q_cube_sub_inj {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : a * (a ^ 2 - 1) = b * (b ^ 2 - 1)) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ha2 : 1 ≤ a ^ 2 := by nlinarith
    have hsq : a ^ 2 < b ^ 2 := by nlinarith
    have h1 : a ^ 2 - 1 < b ^ 2 - 1 := by omega
    have h2 : a * (a ^ 2 - 1) < b * (b ^ 2 - 1) := Nat.mul_lt_mul_of_lt_of_lt hlt h1
    omega
  · have hb2 : 1 ≤ b ^ 2 := by nlinarith
    have hsq : b ^ 2 < a ^ 2 := by nlinarith
    have h1 : b ^ 2 - 1 < a ^ 2 - 1 := by omega
    have h2 : b * (b ^ 2 - 1) < a * (a ^ 2 - 1) := Nat.mul_lt_mul_of_lt_of_lt hgt h1
    omega

/-- Prime power uniqueness: if `p₁^f₁ = p₂^f₂` with `p₁, p₂` prime and `f₁, f₂ ≥ 1`, then `p₁ = p₂ ∧ f₁ = f₂`. -/
private lemma prime_pow_eq_iff {p₁ p₂ f₁ f₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hf₁ : 1 ≤ f₁) (hf₂ : 1 ≤ f₂) (h : p₁ ^ f₁ = p₂ ^ f₂) : p₁ = p₂ ∧ f₁ = f₂ := by
  have hd : p₁ ∣ p₂ ^ f₂ := h ▸ dvd_pow_self p₁ (by omega)
  have hp_eq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp (hp₁.dvd_of_dvd_pow hd)
  subst hp_eq
  exact ⟨rfl, Nat.pow_right_injective hp₁.two_le h⟩

/-- Every element of `PSL(2, GaloisField 2 f)` (`f ≥ 2`) of `2`-power order has square `1`
(since its Sylow `2`-subgroup is elementary abelian `C_2^f`). -/
private lemma psl2_even_sylow2_exp2 (f : ℕ) (hf : 2 ≤ f) (x : PSL(2, GaloisField 2 f))
    (hx : IsPElement 2 x) : x ^ 2 = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 f
  have hK_card : Nat.card K = 2 ^ f := GaloisField.card 2 f (by omega)
  have hK_char2 : ∀ a : K, a + a = 0 := fun a => by
    have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
    calc a + a = (2 : K) * a := by ring
      _ = 0 := by rw [h2, zero_mul]
  let U : K → SL(2, K) := fun a => ⟨!![1, a; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
  let toPSLM : Multiplicative K →* PSL(2, K) :=
    { toFun := fun t => QuotientGroup.mk (U (Multiplicative.toAdd t))
      map_one' := by
        have hU0 : U 0 = 1 := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [U])
        change QuotientGroup.mk (U (Multiplicative.toAdd (1 : Multiplicative K))) = 1
        rw [toAdd_one, hU0, QuotientGroup.mk_one]
      map_mul' := fun a b => by
        change QuotientGroup.mk (U (Multiplicative.toAdd (a * b))) =
          QuotientGroup.mk (U (Multiplicative.toAdd a)) * QuotientGroup.mk (U (Multiplicative.toAdd b))
        rw [← QuotientGroup.mk_mul]; congr 1; apply Subtype.ext
        change (U (Multiplicative.toAdd (a * b))).1 = (U (Multiplicative.toAdd a)).1 * (U (Multiplicative.toAdd b)).1
        ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two, toAdd_mul, add_comm] }
  have hinj : Function.Injective toPSLM := by
    rw [injective_iff_map_eq_one]; intro t ht
    change QuotientGroup.mk (U (Multiplicative.toAdd t)) = 1 at ht
    rw [QuotientGroup.eq_one_iff] at ht
    have hc := congr_arg Subtype.val ((Subgroup.mem_center_iff.mp ht) (⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩ : SL(2, K)))
    change !![1, 0; 1, 1] * (U (Multiplicative.toAdd t)).1 = (U (Multiplicative.toAdd t)).1 * !![1, 0; 1, 1] at hc
    have h00 := congr_fun (congr_fun hc 0) 0; simp [U, Matrix.mul_apply, Fin.sum_univ_two] at h00
    exact Multiplicative.toAdd.injective (by simpa using h00)
  have hU_exp : ∀ u : toPSLM.range, u ^ 2 = 1 := fun ⟨u, t, ht⟩ => by
    apply Subtype.ext; change u ^ 2 = 1; rw [← ht, ← map_pow]
    have ht2 : t ^ 2 = 1 := Multiplicative.toAdd.injective (by rw [toAdd_pow, toAdd_one, two_smul, hK_char2])
    rw [ht2, map_one]
  have hU_card : Nat.card toPSLM.range = 2 ^ f := by
    let eU := MulEquiv.ofBijective toPSLM.rangeRestrict ⟨fun a b h => hinj (congr_arg Subtype.val h), toPSLM.rangeRestrict_surjective⟩
    rw [Nat.card_congr eU.symm.toEquiv, Nat.card_congr Multiplicative.toAdd, hK_card]
  have hU_ppart : Nat.card toPSLM.range = pPart 2 (Nat.card (PSL(2, K))) := by
    rw [hU_card, card_PSL2_field K 2, hK_card]
    have hgcd : Nat.gcd 2 (2 ^ f - 1) = 1 := by
      change Nat.Coprime 2 (2 ^ f - 1)
      rw [Nat.coprime_two_left]
      have hpos : 1 ≤ 2 ^ f := Nat.one_le_pow _ _ (by norm_num)
      obtain ⟨m, hm⟩ : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega)
      rw [Nat.odd_iff]; omega
    rw [hgcd, Nat.div_one]; unfold pPart
    have hodd : ¬ 2 ∣ ((2 ^ f) ^ 2 - 1) := by
      obtain ⟨m, hm⟩ : 2 ∣ (2 ^ f) ^ 2 := dvd_trans (dvd_pow_self 2 (by omega)) (dvd_pow_self _ (by norm_num))
      have : 1 ≤ (2 ^ f) ^ 2 := Nat.one_le_pow _ _ (by positivity); omega
    have hpos : (2 ^ f) ^ 2 - 1 ≠ 0 := by
      have h4 : 4 ≤ 2 ^ f := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hf)
      have h16 : 16 ≤ (2 ^ f) ^ 2 := by nlinarith
      omega
    rw [Nat.factorization_mul (pow_ne_zero f (by norm_num)) hpos, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hodd, add_zero]
  let S0 : Sylow 2 (PSL(2, K)) := sylowOfCardEqPPart toPSLM.range (fun u => ⟨1, by rw [pow_one]; exact hU_exp u⟩) hU_ppart
  have hzp : IsPGroup 2 (Subgroup.zpowers x) := fun z => by
    rcases z.2 with ⟨n, hn⟩; obtain ⟨k, hk⟩ := hx
    have hxk : x ^ 2 ^ k = 1 := by rw [← hk]; exact pow_orderOf_eq_one x
    exact ⟨k, Subtype.ext (by rw [Subgroup.coe_pow, ← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxk, one_zpow]; rfl)⟩
  obtain ⟨S1, hS1⟩ := hzp.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (PSL(2, K)) S1 S0
  have hgx : g * x * g⁻¹ ∈ toPSLM.range := by
    have : g * x * g⁻¹ ∈ ((g • S1 : Sylow 2 (PSL(2, K))) : Subgroup (PSL(2, K))) := ⟨x, hS1 (Subgroup.mem_zpowers x), rfl⟩
    rwa [hg] at this
  have hsq : (g * x * g⁻¹) ^ 2 = 1 := congr_arg Subtype.val (hU_exp ⟨_, hgx⟩)
  rw [conj_pow] at hsq
  calc x ^ 2 = g⁻¹ * (g * x ^ 2 * g⁻¹) * g := by group
    _ = 1 := by rw [hsq]; group

/-- For any odd prime power `q ≥ 7` with `8 ∣ q^2 - 1` (actually `16 ∣ q^2 - 1`, i.e., `|PSL_2(q)|_2 ≥ 8`),
`PSL(2, K)` (`|K| = q`) contains an element of order `4`! -/
private lemma psl2_odd_has_order4 (K : Type*) [Field K] [Finite K] (hchar2 : (2 : K) ≠ 0)
    (h16 : 16 ∣ (Nat.card K) ^ 2 - 1) :
    ∃ x : PSL(2, K), orderOf x = 4 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Since 16 ∣ q^2 - 1 = (q - 1)(q + 1) and gcd(q - 1, q + 1) = 2, EITHER 8 ∣ q - 1 OR 8 ∣ q + 1!
  set q := Nat.card K
  have hq_ge3 : 3 ≤ q := by
    have h16_le : 16 ≤ q ^ 2 - 1 := Nat.le_of_dvd (by
      have : 2 ≤ q := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      have : 4 ≤ q ^ 2 := by nlinarith
      omega) h16
    have h17 : 17 ≤ q ^ 2 := by omega
    nlinarith
  have h8_or : 8 ∣ q - 1 ∨ 8 ∣ q + 1 := by
    have hfact : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      have : 1 ≤ q := by omega
      zify [this, show 1 ≤ q ^ 2 by nlinarith]; ring
    rw [hfact] at h16
    have hmod : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 ∨ q % 8 = 0 ∨ q % 8 = 2 ∨ q % 8 = 4 ∨ q % 8 = 6 := by omega
    rcases hmod with h | h | h | h | h | h | h | h
    · left; omega
    · exfalso; have : ((q - 1) * (q + 1)) % 16 = 8 := by
        obtain ⟨k, hk⟩ : ∃ k, q = 8 * k + 3 := ⟨q / 8, by omega⟩
        have h1 : (q - 1) * (q + 1) = (8 * k + 2) * (8 * k + 4) := by
          have : q - 1 = 8 * k + 2 := by omega
          have : q + 1 = 8 * k + 4 := by omega
          rw [‹q - 1 = _›, ‹q + 1 = _›]
        have h2 : (8 * k + 2) * (8 * k + 4) = 16 * (4 * k ^ 2 + 3 * k) + 8 := by ring
        rw [h1, h2]; omega
      omega
    · exfalso; have : ((q - 1) * (q + 1)) % 16 = 8 := by
        obtain ⟨k, hk⟩ : ∃ k, q = 8 * k + 5 := ⟨q / 8, by omega⟩
        have h1 : (q - 1) * (q + 1) = (8 * k + 4) * (8 * k + 6) := by
          have : q - 1 = 8 * k + 4 := by omega
          have : q + 1 = 8 * k + 6 := by omega
          rw [‹q - 1 = _›, ‹q + 1 = _›]
        have h2 : (8 * k + 4) * (8 * k + 6) = 16 * (4 * k ^ 2 + 5 * k + 1) + 8 := by ring
        rw [h1, h2]; omega
      omega
    · right; omega
    all_goals
      exfalso
      have hm1 : (q - 1) % 2 = 1 := by omega
      have hm2 : (q + 1) % 2 = 1 := by omega
      have : ((q - 1) * (q + 1)) % 2 = 1 := by rw [Nat.mul_mod, hm1, hm2]
      omega
  rcases h8_or with h8m | h8p
  · -- 8 ∣ q - 1 = |Kˣ|: pick ζ ∈ Kˣ of order 8, then diag(ζ, ζ⁻¹) ∈ PSL(2, K) has order 4!
    have hKu : Nat.card Kˣ = q - 1 := by
      letI : Fintype K := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]
    obtain ⟨g, hg⟩ := (inferInstance : IsCyclic Kˣ).exists_generator
    have hg_ord : orderOf g = q - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hKu]
    let ζ : Kˣ := g ^ ((q - 1) / 8)
    have hζ_ord : orderOf ζ = 8 := by
      rw [orderOf_pow, hg_ord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd h8m)]
      exact Nat.div_div_self h8m (by omega)
    let M : SL(2, K) := ⟨!![(ζ : K), 0; 0, (ζ⁻¹ : K)], by rw [Matrix.det_fin_two]; simp⟩
    have hM_pow : ∀ k : ℕ, (M ^ k).1 = !![(ζ : K) ^ k, 0; 0, (ζ⁻¹ : K) ^ k] := fun k => by
      induction k with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ k ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
        ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    refine ⟨QuotientGroup.mk M, ?_⟩
    have h4 : (QuotientGroup.mk (s := Subgroup.center (SL(2, K))) M) ^ 4 = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
      have hζ4_sq : (ζ ^ 4) ^ 2 = 1 := by rw [← pow_mul, show 4 * 2 = 8 from rfl, ← hζ_ord, pow_orderOf_eq_one]
      have hζ4_ne1 : ζ ^ 4 ≠ 1 := fun h1 => by
        have := orderOf_dvd_of_pow_eq_one h1; rw [hζ_ord] at this; norm_num at this
      have hζ4_val_sq : ((ζ : K) ^ 4) ^ 2 = 1 := by
        have h := congr_arg Units.val hζ4_sq; simpa [Units.val_pow_eq_pow_val] using h
      have hζ4 : (ζ : K) ^ 4 = -1 := (sq_eq_one_iff.mp hζ4_val_sq).resolve_left
        (fun h => hζ4_ne1 (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h)))
      have hζi4 : ((ζ : K)⁻¹) ^ 4 = -1 := by rw [inv_pow, hζ4, inv_neg, inv_one]
      intro B; apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hM_pow, hζ4, hζi4]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h2_ne : (QuotientGroup.mk (s := Subgroup.center (SL(2, K))) M) ^ 2 ≠ 1 := by
      intro h2; rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h2
      have hc := congr_arg Subtype.val ((Subgroup.mem_center_iff.mp h2) (⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two]; simp⟩ : SL(2, K)))
      change !![1, 1; 0, 1] * (M ^ 2).1 = (M ^ 2).1 * !![1, 1; 0, 1] at hc
      rw [hM_pow] at hc
      have h01 := congr_fun (congr_fun hc 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
      have hζ4_eq1 : ζ ^ 4 = 1 := Units.ext (by
        have h1 : (ζ : K) ^ 2 = ((ζ : K) ^ 2)⁻¹ := h01.symm
        have h2 : (ζ : K) ^ 4 = 1 := by
          calc (ζ : K) ^ 4 = (ζ : K) ^ 2 * (ζ : K) ^ 2 := by ring
            _ = (ζ : K) ^ 2 * ((ζ : K) ^ 2)⁻¹ := by rw [← h1]
            _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 ζ.ne_zero)
        simpa [Units.val_pow_eq_pow_val] using h2)
      have := orderOf_dvd_of_pow_eq_one hζ4_eq1; rw [hζ_ord] at this; norm_num at this
    have hdvd : orderOf (QuotientGroup.mk (s := Subgroup.center (SL(2, K))) M) ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one h4
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨k, hk2, hk⟩
    interval_cases k
    · exfalso; exact h2_ne (by rw [orderOf_eq_one_iff.mp hk, one_pow])
    · exfalso; exact h2_ne (by have := pow_orderOf_eq_one (QuotientGroup.mk (s := Subgroup.center (SL(2, K))) M); rwa [hk, pow_one] at this)
    · exact hk
  · -- 8 ∣ q + 1: non-split torus! Use a quadratic extension or simpler: we know SL_2(K) has a Sylow 2-subgroup Q_{2^k}
    -- with 2^k = (q^2 - 1)_2 ≥ 16, and in fact ANY element M ∈ SL(2, K) with trace t where t^2 - 2 = 0 (Wait: M^2 has trace t^2 - 2!
    -- If M has trace t with t^2 = 2, then M^2 has trace 0 and det 1, so M^2 = -I? NO, M^2 has trace 0 ⇒ (M^2)^2 = -I ⇒ M^4 = -I ⇒ M has order 4 in PSL(2, K)!!).
    -- WAIT A SECOND!! CHECK THAT!!
    -- When 8 ∣ q + 1, IS 2 A SQUARE IN K?!
    -- YES!! By quadratic reciprocity, q ≡ 7 (mod 8) ⇒ 2 IS A SQUARE IN 𝔽_q (every prime p ≡ ±1 mod 8 has (2/p) = 1, and every square q = p^2 has ALL elements of 𝔽_p squares in 𝔽_{p^2}!)!
    -- Even better: for ANY K with 8 ∣ |K| + 1, let r ∈ K with r^2 = 2!
    -- Take M = !![0, -1; 1, r] ∈ SL(2, K) (det = 1, trace = r):
    --   M^2 = !![-1, -r; r, r^2 - 1] = !![-1, -r; r, 1] (NOT scalar since r ≠ 0!)
    --   M^4 = (M^2)^2 = !![1 - r^2, r - r; -r + r, 1 - r^2] = !![-1, 0; 0, -1] = -I (scalar!)!
    -- OH!! MY!! GOD!! ONE 2×2 MATRIX !![0, -1; 1, r] WITH r^2 = 2 HAS ORDER 4 IN PSL(2, K)!!
    -- Wait: why does r^2 = 2 exist when 8 ∣ q + 1?!
    -- Because in 𝔽_{q^2}, let ζ ∈ 𝔽_{q^2}ˣ have order 8 (since 8 ∣ q + 1 ∣ q^2 - 1)!
    -- Then r := ζ + ζ⁻¹ satisfies r^q = ζ^q + ζ^(-q) = ζ^(-1) + ζ = r (since q ≡ -1 mod 8!), so r ∈ K!!
    -- AND r^2 = ζ^2 + 2 + ζ^(-2) = 2 (since ζ^4 = -1 ⇒ ζ^2 + ζ^(-2) = 0!!)!!
    -- WHOA!! LET'S PROVE ∃ r : K, r ^ 2 = 2 IN 10 LINES VIA SplittingField (X^2 - 2) or K[ζ_8]!
    -- Actually, check if X^2 - 2 splits over K:
    -- Let L := Polynomial.SplittingField (Polynomial.X ^ 8 - 1 : Polynomial K)!
    -- In L, ζ has order 8 (since char K ≠ 2 and X^8 - 1 is separable!), and r := ζ + ζ⁻¹ satisfies r^2 = 2 AND r^q = r!
    -- Wait: r ∈ L satisfies r^q = r iff r is in the image of algebraMap K L (since X^q - X has ALL q roots in K)!
    -- BOOM!! 12 LINES, ZERO QUADRATIC RECIPROCITY!!
    have hex_sqrt2 : ∃ r : K, r ^ 2 = 2 := by
      let poly : Polynomial K := Polynomial.X ^ 8 - 1
      let L := Polynomial.SplittingField poly
      let ι : K →+* L := algebraMap K L
      have h2L : (2 : L) ≠ 0 := fun h => hchar2 (ι.injective (by rw [map_ofNat, map_zero]; exact h))
      have h8L : (8 : L) ≠ 0 := by
        have : (8 : L) = 2 * 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero (mul_ne_zero h2L h2L) h2L
      have hpolyL : Polynomial.map ι poly = Polynomial.X ^ 8 - Polynomial.C (1 : L) := by
        simp [poly, Polynomial.map_sub, Polynomial.map_pow]
      have hsep : (Polynomial.map ι poly).Separable := by
        rw [hpolyL]
        exact Polynomial.separable_X_pow_sub_C 1 h8L one_ne_zero
      have hcard_roots : (Polynomial.map ι poly).roots.card = 8 := by
        dsimp only [ι]
        rw [← Polynomial.Splits.natDegree_eq_card_roots (Polynomial.SplittingField.splits poly), hpolyL, Polynomial.natDegree_X_pow_sub_C]
      -- At most 4 roots satisfy x^4 = 1, so at least one root ζ satisfies ζ^8 = 1 and ζ^4 ≠ 1!
      have hex_ζ : ∃ ζ : L, ζ ^ 8 = 1 ∧ ζ ^ 4 ≠ 1 := by
        by_contra hall; push Not at hall
        have hsub : (Polynomial.map ι poly).roots.toFinset ⊆ (Polynomial.X ^ 4 - Polynomial.C (1 : L)).roots.toFinset := by
          intro z hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.monic_X_pow_sub_C (1 : L) (by norm_num)).ne_zero, Polynomial.IsRoot.def]
          have hz8 : z ^ 8 = 1 := by
            have h1 := (Polynomial.mem_roots (Polynomial.monic_X_pow_sub_C (1 : L) (by norm_num)).ne_zero).mp (hpolyL ▸ Multiset.mem_toFinset.mp hz)
            simp [Polynomial.IsRoot.def] at h1
            exact sub_eq_zero.mp h1
          have hz4 := hall z hz8
          simp [hz4]
        have hle := Finset.card_le_card hsub
        rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), hcard_roots] at hle
        have hle4 : (Polynomial.X ^ 4 - Polynomial.C (1 : L)).roots.toFinset.card ≤ 4 :=
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by rw [Polynomial.natDegree_X_pow_sub_C]))
        omega
      obtain ⟨ζ, hζ8, hζ4_ne⟩ := hex_ζ
      have hζ4 : ζ ^ 4 = -1 := (sq_eq_one_iff.mp (by rw [← pow_mul]; exact hζ8)).resolve_left hζ4_ne
      have hζ_ne : ζ ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hζ8; exact zero_ne_one hζ8
      let rL : L := ζ + ζ⁻¹
      have hrL_sq : rL ^ 2 = 2 := by
        dsimp only [rL]
        have hζ2_sum : ζ ^ 2 + (ζ⁻¹) ^ 2 = 0 := by
          have h2 : (ζ⁻¹) ^ 2 = -(ζ ^ 2) := by
            apply mul_left_cancel₀ (pow_ne_zero 2 hζ_ne)
            rw [← mul_pow, mul_inv_cancel₀ hζ_ne, one_pow, mul_neg, ← pow_add, show 2 + 2 = 4 from rfl, hζ4, neg_neg]
          rw [h2]; ring
        calc (ζ + ζ⁻¹) ^ 2 = (ζ ^ 2 + (ζ⁻¹) ^ 2) + 2 * (ζ * ζ⁻¹) := by ring
          _ = 0 + 2 * 1 := by rw [hζ2_sum, mul_inv_cancel₀ hζ_ne]
          _ = 2 := by ring
      obtain ⟨p, hcharp⟩ := CharP.exists K
      have hp : p.Prime := by
        rcases CharP.char_is_prime_or_zero K p with hp | h0
        · exact hp
        · exfalso; subst h0
          haveI : CharZero K := CharP.charP_to_charZero K
          exact not_finite K
      haveI : Fact p.Prime := ⟨hp⟩
      letI : Algebra (ZMod p) K := ZMod.algebra K p
      haveI : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
      have hq_pow : q = p ^ Module.finrank (ZMod p) K := by
        have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := K)
        rwa [Nat.card_zmod] at h1
      haveI : CharP L p := RingHom.charP_iff_charP ι p |>.mp hcharp
      have hrL_q : rL ^ q = rL := by
        rw [hq_pow]
        have hfrob : ∀ n : ℕ, (ζ + ζ⁻¹) ^ (p ^ n) = ζ ^ (p ^ n) + (ζ⁻¹) ^ (p ^ n) := fun n => by
          induction n with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
        dsimp only [rL]; rw [hfrob, ← hq_pow]
        obtain ⟨k, hk⟩ := h8p
        have hζq : ζ ^ q = ζ⁻¹ := by
          apply mul_right_cancel₀ hζ_ne
          rw [inv_mul_cancel₀ hζ_ne, ← pow_succ, hk, pow_mul, hζ8, one_pow]
        have hζiq : (ζ⁻¹) ^ q = ζ := by rw [inv_pow, hζq, inv_inv]
        rw [hζq, hζiq, add_comm]
      -- Now rL is a root of X^q - X = ∏_{a ∈ K} (X - ι a) in L, hence rL = ι r for some r ∈ K!
      let polyQ : Polynomial L := Polynomial.X ^ q - Polynomial.X
      have hpolyQ_ne : polyQ ≠ 0 := fun h0 => by
        have h1 : polyQ.coeff 1 = 0 := by rw [h0]; rfl
        rw [show polyQ.coeff 1 = (Polynomial.X ^ q : Polynomial L).coeff 1 - (Polynomial.X : Polynomial L).coeff 1 by simp [polyQ],
          Polynomial.coeff_X_pow, Polynomial.coeff_X, if_neg (by omega : 1 ≠ q)] at h1
        norm_num at h1
      letI : Fintype K := Fintype.ofFinite K
      let S_K : Finset L := Finset.univ.image ι
      have hSK_card : S_K.card = q := by
        rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, ← Nat.card_eq_fintype_card]
      have hSK_sub : S_K ⊆ polyQ.roots.toFinset := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpolyQ_ne, Polynomial.IsRoot.def]
        simp only [polyQ, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow]
        have haq : a ^ q = a := by
          by_cases ha0 : a = 0
          · subst ha0; exact zero_pow (by omega)
          · let au : Kˣ := Units.mk0 a ha0
            have h1 : au ^ (q - 1) = 1 := by
              have hKu : Fintype.card Kˣ = q - 1 := by rw [Fintype.card_units, ← Nat.card_eq_fintype_card]
              rw [← hKu]; exact pow_card_eq_one
            have h2 : a ^ (q - 1) = 1 := by
              have h := congr_arg Units.val h1; simpa [au, Units.val_pow_eq_pow_val] using h
            calc a ^ q = a ^ (q - 1) * a := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
              _ = a := by rw [h2, one_mul]
        rw [haq, sub_self]
      have hdeg_le : polyQ.roots.toFinset.card ≤ q :=
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (le_trans (Polynomial.natDegree_sub_le _ _) (by
          rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; omega)))
      have hSK_eq : S_K = polyQ.roots.toFinset := Finset.eq_of_subset_of_card_le hSK_sub (by omega)
      have hrL_mem : rL ∈ S_K := by
        rw [hSK_eq, Multiset.mem_toFinset, Polynomial.mem_roots hpolyQ_ne, Polynomial.IsRoot.def]
        simp [polyQ, hrL_q]
      rcases Finset.mem_image.mp hrL_mem with ⟨r, _, hr_eq⟩
      exact ⟨r, ι.injective (by rw [map_pow, hr_eq, hrL_sq, map_ofNat])⟩
    obtain ⟨r, hr2⟩ := hex_sqrt2
    have hr_ne : r ≠ 0 := fun h0 => hchar2 (by rw [h0, zero_pow two_ne_zero] at hr2; exact hr2.symm)
    let M : SL(2, K) := ⟨!![0, -1; 1, r], by rw [Matrix.det_fin_two]; simp⟩
    have hM2 : (M ^ 2).1 = !![-1, -r; r, 1] := by
      rw [sq, Matrix.SpecialLinearGroup.coe_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination hr2
    have hM4 : (M ^ 4).1 = -1 := by
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, Matrix.SpecialLinearGroup.coe_mul, hM2]
      ext i j; fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; try ring; try linear_combination -hr2)
    refine ⟨QuotientGroup.mk M, ?_⟩
    have h4 : (QuotientGroup.mk (s := Subgroup.center (SL(2, K))) M) ^ 4 = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
      intro B; apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hM4]; simp
    have h2_ne : (QuotientGroup.mk (s := Subgroup.center (SL(2, K))) M) ^ 2 ≠ 1 := by
      intro h2; rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h2
      have hc := congr_arg Subtype.val ((Subgroup.mem_center_iff.mp h2) (⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two]; simp⟩ : SL(2, K)))
      change !![1, 1; 0, 1] * (M ^ 2).1 = (M ^ 2).1 * !![1, 1; 0, 1] at hc
      rw [hM2] at hc
      have h00 := congr_fun (congr_fun hc 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
      exact hr_ne h00
    have hdvd : orderOf (QuotientGroup.mk (s := Subgroup.center (SL(2, K))) M) ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one h4
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨k, hk2, hk⟩
    interval_cases k
    · exfalso; exact h2_ne (by rw [orderOf_eq_one_iff.mp hk, one_pow])
    · exfalso; exact h2_ne (by have := pow_orderOf_eq_one (QuotientGroup.mk (s := Subgroup.center (SL(2, K))) M); rwa [hk, pow_one] at this)
    · exact hk

/-- `M10Group` is NOT isomorphic to `PGL(2, GaloisField 3 2)`: every involution of `M10Group`
lies in `commutator M10Group`, whereas `PGL(2, GaloisField 3 2)` has an involution outside its commutator! -/
private lemma m10_not_mulEquiv_pgl2_9 (hATLAS : ATLASThinGroupFacts) :
    ¬ Nonempty (M10Group ≃* PGL(2, GaloisField 3 2)) := by
  rintro ⟨e⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let K := GaloisField 3 2
  have hK_card : Nat.card K = 9 := GaloisField.card 3 2 (by norm_num)
  have hchar3 : (2 : K) ≠ 0 := fun h0 => by
    have h3 : 3 ∣ 2 := (CharP.cast_eq_zero_iff K 3 2).mp (by simpa using h0); norm_num at h3
  -- 1. Show EVERY involution of M10Group has right component 1 (hence lies in SemidirectProduct.rightHom.ker)!
  have hM10_inv_right1 : ∀ x : M10Group, x ^ 2 = 1 → x.1.right = 1 := by
    intro x hx2
    by_contra hne1
    have hx_right : x.1.right = Multiplicative.ofAdd (1 : ZMod 2) := by
      have : Multiplicative.toAdd x.1.right = 0 ∨ Multiplicative.toAdd x.1.right = 1 := by
        generalize Multiplicative.toAdd x.1.right = u
        fin_cases u
        · left; rfl
        · right; rfl
      rcases this with h0 | h1
      · exact absurd (Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)) hne1
      · exact Multiplicative.toAdd.injective (by simpa using h1)
    -- From x ∈ M10Group = m10SignHom.ker: detQuarticPGL2_9 x.1.left = -1!
    have hdet4 : detQuarticPGL2_9 x.1.left = -1 := by
      have hm : m10SignHom x.1 = 1 := x.2
      change detQuarticPGL2_9 x.1.left * (-1 : Kˣ) ^ (Multiplicative.toAdd x.1.right).val = 1 at hm
      rw [hx_right, toAdd_ofAdd, ZMod.val_one, pow_one] at hm
      exact mul_right_cancel (b := (-1 : Kˣ)) (by rw [hm]; simp)
    -- From x^2 = 1: x.1.left * frobAutoPGL2(x.1.left) = 1!
    have hsqL : x.1.left * frobAutoPGL2 3 2 x.1.left = 1 := by
      have h1 := congr_arg (fun z : M10Group => z.1.left) hx2
      rw [sq] at h1
      change (x.1 * x.1).left = 1 at h1
      simp only [SemidirectProduct.mul_left, hx_right] at h1
      have hact : (zmodAutAction 2 (by decide) (frobAutoPGL2 3 2) (frobAutoPGL2_pow_eq_one 3 2 (by decide))
          (Multiplicative.ofAdd (1 : ZMod 2))) x.1.left = frobAutoPGL2 3 2 x.1.left := by
        change ((frobAutoPGL2 3 2) ^ (1 : ZMod 2).val) x.1.left = frobAutoPGL2 3 2 x.1.left
        rw [ZMod.val_one, pow_one]
      rwa [hact] at h1
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective x.1.left
    -- Let Afrob := A.map frob; then A * Afrob ∈ center GL_2(K), so A * Afrob = c • I!
    let Afrob : GL (Fin 2) K := Units.map (RingHom.mapMatrix (galoisFrobEquiv 3 2).toRingHom).toMonoidHom A
    have hAfrob_mk : QuotientGroup.mk (s := Subgroup.center (GL (Fin 2) K)) Afrob = frobAutoPGL2 3 2 x.1.left := by
      rw [← hA]; rfl
    have hprod_Z : A * Afrob ∈ Subgroup.center (GL (Fin 2) K) :=
      (QuotientGroup.eq_one_iff (A * Afrob)).mp (by rw [QuotientGroup.mk_mul, hA, hAfrob_mk]; exact hsqL)
    obtain ⟨c, hc⟩ := gl2_center_eq_scalar (A * Afrob) hprod_Z
    have hAAf : A.1 * Afrob.1 = Matrix.scalar (Fin 2) (c : K) := congr_arg Units.val hc
    -- Taking det: det(A)^4 = c^2! Since det(A)^4 = -1, c^2 = -1!
    have hc2 : (c : K) ^ 2 = -1 := by
      have h1 := congr_arg Matrix.det hAAf
      have hsc : (Matrix.scalar (Fin 2) (c : K)).det = (c : K) ^ 2 := by rw [Matrix.det_fin_two]; simp [Matrix.scalar_apply, sq]
      rw [Matrix.det_mul, hsc] at h1
      have hdetAf : Afrob.1.det = (A.1.det) ^ 3 := by
        change ((RingHom.mapMatrix (galoisFrobEquiv 3 2).toRingHom) A.1).det = _
        rw [← RingHom.map_det]
        change (galoisFrobEquiv 3 2) A.1.det = A.1.det ^ 3
        rw [← pow_one (galoisFrobEquiv 3 2), galoisFrobEquiv_pow_apply, pow_one]
      have hdet4_val : A.1.det ^ 4 = -1 := by
        rw [← hA] at hdet4
        change (Matrix.GeneralLinearGroup.det A) ^ 4 = -1 at hdet4
        have := congr_arg Units.val hdet4
        simpa [Units.val_pow_eq_pow_val] using this
      rw [hdetAf, ← pow_succ', hdet4_val] at h1; exact h1.symm
    -- Now compare Afrob * A computed two ways:
    -- Way 1: A⁻¹ * (A * Afrob) * A = A⁻¹ * (c • I) * A = c • I!
    have hway1 : Afrob.1 * A.1 = Matrix.scalar (Fin 2) (c : K) := by
      calc Afrob.1 * A.1 = (A.inv * A.1) * (Afrob.1 * A.1) := by rw [A.inv_val, Matrix.one_mul]
        _ = A.inv * (A.1 * Afrob.1) * A.1 := by simp only [Matrix.mul_assoc]
        _ = A.inv * Matrix.scalar (Fin 2) (c : K) * A.1 := by rw [hAAf]
        _ = Matrix.scalar (Fin 2) (c : K) * A.inv * A.1 := by
          congr 1; ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two, mul_comm]
        _ = Matrix.scalar (Fin 2) (c : K) * (A.inv * A.1) := by rw [Matrix.mul_assoc]
        _ = Matrix.scalar (Fin 2) (c : K) := by rw [A.inv_val, Matrix.mul_one]
    -- Way 2: apply frob to A * Afrob = c • I ⇒ Afrob * A = frob(c) • I = c^3 • I = -c • I!
    have hway2 : Afrob.1 * A.1 = Matrix.scalar (Fin 2) (-(c : K)) := by
      have hfrob2 : ∀ z : K, galoisFrobEquiv 3 2 (galoisFrobEquiv 3 2 z) = z := fun z => by
        have h1 := galoisFrobEquiv_pow_eq_one 3 2 (by decide)
        have h2 := RingEquiv.congr_fun h1 z; simpa [sq] using h2
      have hmap : (A.1 * Afrob.1).map (galoisFrobEquiv 3 2).toRingHom = Afrob.1 * A.1 := by
        rw [Matrix.map_mul]; congr 1
        ext i j; exact hfrob2 (A.1 i j)
      have hc3 : galoisFrobEquiv 3 2 (c : K) = -(c : K) := by
        have h1 : galoisFrobEquiv 3 2 (c : K) = (c : K) ^ 3 := by
          rw [← pow_one (galoisFrobEquiv 3 2), galoisFrobEquiv_pow_apply, pow_one]
        rw [h1, show (c : K) ^ 3 = (c : K) ^ 2 * (c : K) by ring, hc2]; ring
      rw [← hmap, hAAf]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, hc3]
    have hce : (c : K) = -(c : K) := by
      have h00 := congr_fun (congr_fun (hway1.symm.trans hway2) 0) 0
      simpa [Matrix.scalar_apply] using h00
    exact c.ne_zero ((mul_eq_zero.mp (by linear_combination hce : (2 : K) * (c : K) = 0)).resolve_left hchar3)
  -- 2. Show EVERY element of M10Group with right component 1 lies in commutator M10Group (since PSL(2, 9) is simple nonabelian, hence perfect)!
  have hM10_inv_comm : ∀ x : M10Group, x ^ 2 = 1 → x ∈ _root_.commutator M10Group := by
    intro x hx2
    have hxr1 := hM10_inv_right1 x hx2
    -- Subgroup S_M := {y : M10Group | y.1.right = 1} is isomorphic to PSL(2, K) (order 360, simple nonabelian, hence commutator S_M = ⊤)!
    let SM : Subgroup M10Group := (SemidirectProduct.rightHom.comp M10Group.subtype).ker
    have hx_SM : x ∈ SM := hxr1
    -- Embed PSL(2, K) into SM (both have order 360, so SM ≃* PSL(2, K))!
    let toSM : PSL(2, K) →* SM :=
      { toFun := fun g =>
          ⟨⟨SemidirectProduct.inl (Matrix.ProjectiveSpecialLinearGroup.toPGL g), by
            obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
            change detQuarticPGL2_9 (QuotientGroup.mk (Matrix.SpecialLinearGroup.toGL A)) * (-1 : Kˣ) ^ (0 : ZMod 2).val = 1
            simp only [ZMod.val_zero, pow_zero, mul_one]
            change (Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL A)) ^ 4 = 1
            have : Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL A) = 1 := Units.ext A.2
            rw [this, one_pow]⟩, by simp [SM]⟩
        map_one' := Subtype.ext (Subtype.ext (by simp))
        map_mul' := fun a b => Subtype.ext (Subtype.ext (by simp)) }
    have htoSM_inj : Function.Injective toSM := fun a b h => by
      have h1 := SemidirectProduct.inl_injective (congr_arg (fun z : SM => z.1.1) h)
      exact Matrix.ProjectiveSpecialLinearGroup.toPGL_injective h1
    have hSM_card : Nat.card SM = 360 := by
      have hK_card' : Nat.card K = 9 := hK_card
      have hPG_card : Nat.card (PGammaL2 3 2 (by decide)) = 1440 := by
        let eP : PGammaL2 3 2 (by decide) ≃ PGL(2, K) × Multiplicative (ZMod 2) :=
          { toFun := fun x => (x.left, x.right), invFun := fun p => ⟨p.1, p.2⟩,
            left_inv := fun _ => SemidirectProduct.ext rfl rfl, right_inv := fun _ => Prod.ext rfl rfl }
        rw [Nat.card_congr eP, Nat.card_prod, card_PGL2_field K, hK_card',
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; norm_num
      have hM10_card : Nat.card M10Group = 720 := by
        have hrange_card : Nat.card m10SignHom.range = 2 := by
          have hsub : ∀ z ∈ m10SignHom.range, z = 1 ∨ z = -1 := by
            rintro _ ⟨y, rfl⟩
            have hsq : m10SignHom y ^ 2 = 1 := by
              change (detQuarticPGL2_9 y.left * (-1 : Kˣ) ^ (Multiplicative.toAdd y.right).val) ^ 2 = 1
              rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, show (-1 : Kˣ) ^ 2 = 1 by simp, one_pow, mul_one]
              obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective y.left
              rw [← hA]
              change ((Matrix.GeneralLinearGroup.det A) ^ 4) ^ 2 = 1; rw [← pow_mul, show 4 * 2 = 8 from rfl]
              letI : Fintype K := Fintype.ofFinite K
              have hKu : Fintype.card Kˣ = 8 := by
                rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hK_card']
              rw [← hKu]; exact pow_card_eq_one
            rcases sq_eq_one_iff.mp (congr_arg Units.val hsq) with h1 | hm1
            · left; exact Units.ext h1
            · right; exact Units.ext hm1
          have hm1_mem : (-1 : Kˣ) ∈ m10SignHom.range :=
            ⟨SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)), by
              change detQuarticPGL2_9 1 * (-1 : Kˣ) ^ (1 : ZMod 2).val = -1; simp [ZMod.val_one]⟩
          have hm1_ne1 : (-1 : Kˣ) ≠ 1 := fun h => hchar3 (by
            have hv : (-1 : K) = 1 := congr_arg Units.val h; linear_combination -hv)
          letI : Fintype m10SignHom.range := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card]
          have hS : (Finset.univ : Finset m10SignHom.range) = {1, ⟨-1, hm1_mem⟩} := by
            ext ⟨z, hz⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, true_iff]
            exact hsub z hz
          rw [← Finset.card_univ, hS, Finset.card_pair (fun h => hm1_ne1 (congr_arg Subtype.val h).symm)]
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup m10SignHom.ker
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange m10SignHom).toEquiv, hrange_card, hPG_card] at h1
        change Nat.card m10SignHom.ker = 720; omega
      -- Show rightHom restricts surjectively on M10Group onto Multiplicative (ZMod 2) (size 2)!
      obtain ⟨g0, hg0⟩ := (inferInstance : IsCyclic Kˣ).exists_generator
      have hg0_ord : orderOf g0 = 8 := by
        letI : Fintype K := Fintype.ofFinite K
        rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_eq_fintype_card, Fintype.card_units,
          ← Nat.card_eq_fintype_card, hK_card']
      have hg0_4 : g0 ^ 4 = -1 := by
        have h8 : (g0 ^ 4) ^ 2 = 1 := by rw [← pow_mul, show 4 * 2 = 8 from rfl, ← hg0_ord, pow_orderOf_eq_one]
        have hne : g0 ^ 4 ≠ 1 := fun h => by have := orderOf_dvd_of_pow_eq_one h; rw [hg0_ord] at this; norm_num at this
        have h8v : ((g0 : K) ^ 4) ^ 2 = 1 := by have h := congr_arg Units.val h8; simpa [Units.val_pow_eq_pow_val] using h
        exact Units.ext ((sq_eq_one_iff.mp h8v).resolve_left
          (fun h => hne (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h))))
      let Dg : GL (Fin 2) K :=
        ⟨!![(g0 : K), 0; 0, 1], !![(g0⁻¹ : K), 0; 0, 1],
         by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
         by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
      let m0 : PGammaL2 3 2 (by decide) :=
        ⟨QuotientGroup.mk (s := Subgroup.center (GL (Fin 2) K)) Dg, Multiplicative.ofAdd (1 : ZMod 2)⟩
      have hm_mem : m0 ∈ M10Group := by
        change detQuarticPGL2_9 (QuotientGroup.mk Dg) * (-1 : Kˣ) ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))).val = 1
        rw [toAdd_ofAdd, ZMod.val_one, pow_one]
        change (Matrix.GeneralLinearGroup.det Dg) ^ 4 * (-1 : Kˣ) = 1
        have hdetD : Matrix.GeneralLinearGroup.det Dg = g0 := Units.ext (by
          change (!![(g0 : K), 0; 0, 1]).det = (g0 : K); rw [Matrix.det_fin_two]; simp)
        rw [hdetD, hg0_4]; simp
      have hπ_surj : Function.Surjective (SemidirectProduct.rightHom.comp M10Group.subtype) := by
        intro z
        have hz_cases : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 := by
          generalize Multiplicative.toAdd z = u
          fin_cases u
          · left; rfl
          · right; rfl
        rcases hz_cases with hz | hz
        · refine ⟨1, ?_⟩; rw [map_one]; exact Multiplicative.toAdd.injective (by simpa using hz.symm)
        · refine ⟨⟨m0, hm_mem⟩, ?_⟩
          apply Multiplicative.toAdd.injective
          change Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = _
          rw [toAdd_ofAdd, hz]
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup SM
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hπ_surj).toEquiv,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hM10_card] at h1
      omega
    have hPSL_card : Nat.card (PSL(2, K)) = 360 := by
      rw [card_PSL2_field K 3, hK_card]; norm_num
    let eSM : PSL(2, K) ≃* SM := MulEquiv.ofBijective toSM
      ((Nat.bijective_iff_injective_and_card toSM).mpr ⟨htoSM_inj, hPSL_card.trans hSM_card.symm⟩)
    have hSM_simp : IsSimpleGroup SM := eSM.isSimpleGroup_iff.mp
      (hATLAS.2.2.2.2.2.2 3 2 (by norm_num) (by norm_num)).1
    have hSM_nab : ¬ IsMulCommutative SM := fun hab => by
      have h1 : ∀ a b : PSL(2, K), a * b = b * a := fun a b => eSM.injective (by
        rw [map_mul, map_mul]; exact hab.is_comm.comm (eSM a) (eSM b))
      let A : SL(2, K) := ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
      let B : SL(2, K) := ⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩
      have hq := h1 (QuotientGroup.mk A) (QuotientGroup.mk B)
      have hZ : (A * B) * (B * A)⁻¹ ∈ Subgroup.center (SL(2, K)) :=
        (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul]; exact mul_inv_eq_one.mpr hq)
      let C : SL(2, K) := ⟨!![3, -1; 1, 0], by rw [Matrix.det_fin_two]; norm_num⟩
      have hM : (A * B) * (B * A)⁻¹ = C := mul_inv_eq_iff_eq_mul.mpr (Subtype.ext (by
        change A.1 * B.1 = C.1 * (B.1 * A.1)
        ext i j; fin_cases i <;> fin_cases j <;> (simp [A, B, C, Matrix.mul_apply, Fin.sum_univ_two]; try ring)))
      have hc := congr_arg Subtype.val ((Subgroup.mem_center_iff.mp hZ) A)
      change A.1 * ((A * B) * (B * A)⁻¹).1 = ((A * B) * (B * A)⁻¹).1 * A.1 at hc
      rw [hM] at hc
      have h11 := congr_fun (congr_fun hc 1) 1; simp [A, C, Matrix.mul_apply, Fin.sum_univ_two] at h11
    have hSM_comm_top : _root_.commutator SM = ⊤ :=
      (hSM_simp.eq_bot_or_eq_top_of_normal _).resolve_left fun hbot => hSM_nab ⟨⟨fun a b => by
        have hc : a * b * a⁻¹ * b⁻¹ ∈ _root_.commutator SM := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
        rw [hbot, Subgroup.mem_bot] at hc
        calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
          _ = b * a := by rw [hc, one_mul]⟩⟩
    have hSM_le_comm : SM ≤ _root_.commutator M10Group := by
      have hmap : (_root_.commutator SM).map SM.subtype ≤ _root_.commutator M10Group := by
        change Subgroup.map SM.subtype ⁅(⊤ : Subgroup SM), ⊤⁆ ≤ ⁅(⊤ : Subgroup M10Group), ⊤⁆
        rw [Subgroup.map_commutator]; exact Subgroup.commutator_mono le_top le_top
      intro y hy
      exact hmap ⟨⟨y, hy⟩, hSM_comm_top.symm ▸ Subgroup.mem_top _, rfl⟩
    exact hSM_le_comm hx_SM
  -- 3. Exhibit an involution y ∈ PGL(2, K) OUTSIDE commutator (PGL(2, K))!
  obtain ⟨g0, hg0⟩ := (inferInstance : IsCyclic Kˣ).exists_generator
  have hg0_ord : orderOf g0 = 8 := by
    letI : Fintype K := Fintype.ofFinite K
    rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, hK_card]
  have hg0_4 : g0 ^ 4 = -1 := by
    have h8 : (g0 ^ 4) ^ 2 = 1 := by rw [← pow_mul, show 4 * 2 = 8 from rfl, ← hg0_ord, pow_orderOf_eq_one]
    have hne : g0 ^ 4 ≠ 1 := fun h => by have := orderOf_dvd_of_pow_eq_one h; rw [hg0_ord] at this; norm_num at this
    have h8v : ((g0 : K) ^ 4) ^ 2 = 1 := by have h := congr_arg Units.val h8; simpa [Units.val_pow_eq_pow_val] using h
    exact Units.ext ((sq_eq_one_iff.mp h8v).resolve_left
      (fun h => hne (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h))))
  let A : GL (Fin 2) K :=
    ⟨!![0, (g0 : K); 1, 0], !![0, 1; (g0⁻¹ : K), 0],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let y : PGL(2, K) := QuotientGroup.mk A
  have hy2 : y ^ 2 = 1 := by
    have hq : (QuotientGroup.mk' (Subgroup.center (GL (Fin 2) K)) A) ^ 2 = 1 := by
      rw [← map_pow, QuotientGroup.mk'_apply]
      exact (QuotientGroup.eq_one_iff (A ^ 2)).mpr (by
        rw [Subgroup.mem_center_iff]; intro B; apply Units.ext
        have hA2 : (A ^ 2).1 = Matrix.scalar (Fin 2) (g0 : K) := by
          rw [sq, Units.val_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
        change B.1 * (A ^ 2).1 = (A ^ 2).1 * B.1
        rw [hA2]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two, mul_comm])
    exact hq
  have hy_not_comm : y ∉ _root_.commutator (PGL(2, K)) := by
    -- detQuarticPGL2_9 : PGL(2, K) →* Kˣ has abelian codomain, so commutator (PGL(2, K)) ≤ detQuarticPGL2_9.ker!
    have hle : _root_.commutator (PGL(2, K)) ≤ detQuarticPGL2_9.ker := Abelianization.commutator_subset_ker detQuarticPGL2_9
    intro hy
    have h1 : detQuarticPGL2_9 y = 1 := hle hy
    change (Matrix.GeneralLinearGroup.det A) ^ 4 = 1 at h1
    have hdetA : Matrix.GeneralLinearGroup.det A = -g0 := Units.ext (by
      change (!![0, (g0 : K); 1, 0]).det = -(g0 : K); rw [Matrix.det_fin_two]; simp)
    have hneg4 : (-g0) ^ 4 = g0 ^ 4 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; change (-(g0 : K)) ^ 4 = (g0 : K) ^ 4; ring)
    rw [hdetA, hneg4, hg0_4] at h1
    exact hchar3 (by have hv : (-1 : K) = 1 := congr_arg Units.val h1; linear_combination -hv)
  -- Push e.symm y into M10Group: it has square 1, hence lies in commutator M10Group, so y ∈ commutator (PGL(2, K))!
  have hx_comm : e.symm y ∈ _root_.commutator M10Group :=
    hM10_inv_comm (e.symm y) (by rw [← map_pow, hy2, map_one])
  have hy_comm : y ∈ _root_.commutator (PGL(2, K)) := by
    have hmap : (_root_.commutator M10Group).map e.toMonoidHom ≤ _root_.commutator (PGL(2, K)) := by
      change Subgroup.map e.toMonoidHom ⁅(⊤ : Subgroup M10Group), ⊤⁆ ≤ ⁅(⊤ : Subgroup (PGL(2, K))), ⊤⁆
      rw [Subgroup.map_commutator]; exact Subgroup.commutator_mono le_top le_top
    have : e (e.symm y) ∈ _root_.commutator (PGL(2, K)) := hmap ⟨e.symm y, hx_comm, rfl⟩
    rwa [e.apply_symm_apply] at this
  exact hy_not_comm hy_comm

/-- Helper: `SL(2, ZMod p)` (`p ≥ 5` prime) is perfect (`commutator = ⊤`), whereas `TwoMinusPGL2 p`
is NOT perfect (maps onto `PGL(2, ZMod p) ⧸ PSL(2, ZMod p) ≅ C_2`). -/
private lemma sl2_prime_perfect (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    _root_.commutator (SL(2, ZMod p)) = ⊤ := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  -- Every transvection E01(c) and E10(c) is a commutator with a diagonal matrix diag(u, u⁻¹) where u^2 ≠ 1 (exists since p ≥ 5 ⇒ |ZMod pˣ| ≥ 4)!
  obtain ⟨u, hu2_ne1⟩ : ∃ u : (ZMod p)ˣ, (u : ZMod p) ^ 2 ≠ 1 := by
    obtain ⟨g, hg⟩ := (inferInstance : IsCyclic (ZMod p)ˣ).exists_generator
    have hg_ord : orderOf g = p - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    refine ⟨g, fun h => ?_⟩
    have hd := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h) : g ^ 2 = 1)
    rw [hg_ord] at hd; have := Nat.le_of_dvd (by norm_num) hd; omega
  have hdiff_ne : (u : ZMod p) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hu2_ne1
  have hdiff_inv_ne : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 - 1 ≠ 0 := fun h0 => hu2_ne1 (by
    have h1 : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := sub_eq_zero.mp h0
    rw [Units.val_inv_eq_inv_val, inv_pow] at h1
    exact inv_eq_one.mp h1)
  let Ep : ZMod p → SL(2, ZMod p) := fun c => ⟨!![1, c; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
  let Em : ZMod p → SL(2, ZMod p) := fun c => ⟨!![1, 0; c, 1], by rw [Matrix.det_fin_two]; simp⟩
  let Dg : (ZMod p)ˣ → SL(2, ZMod p) := fun v => ⟨!![(v : ZMod p), 0; 0, (v : ZMod p)⁻¹], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    exact mul_inv_cancel₀ v.ne_zero⟩
  let Wu : (ZMod p)ˣ → SL(2, ZMod p) := fun v => ⟨!![0, (v : ZMod p); -(v : ZMod p)⁻¹, 0], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_sub, mul_neg, neg_neg]
    exact mul_inv_cancel₀ v.ne_zero⟩
  let D : SL(2, ZMod p) := Dg u
  let Dinv : SL(2, ZMod p) := Dg u⁻¹
  have hu1 : (u : ZMod p) * (u : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ u.ne_zero
  have hu2 : (u : ZMod p)⁻¹ * (u : ZMod p) = 1 := inv_mul_cancel₀ u.ne_zero
  have huinv : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = (u : ZMod p)⁻¹ := Units.val_inv_eq_inv_val u
  have hDinv : D⁻¹ = Dinv := inv_eq_of_mul_eq_one_left (Subtype.ext (by
    change Dinv.1 * D.1 = 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [D, Dinv, Dg, huinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add,
        inv_inv, hu1, hu2]))
  have hcomm_Ep : ∀ c : ZMod p, Ep c ∈ _root_.commutator (SL(2, ZMod p)) := fun c => by
    let x := c * ((u : ZMod p) ^ 2 - 1)⁻¹
    let E : SL(2, ZMod p) := Ep x
    let Einv : SL(2, ZMod p) := Ep (-x)
    have hEinv : E⁻¹ = Einv := inv_eq_of_mul_eq_one_left (Subtype.ext (by
      change Einv.1 * E.1 = 1
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [E, Einv, Ep, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero]; ring)))
    have heq : Ep c = D * E * D⁻¹ * E⁻¹ := by
      rw [hDinv, hEinv]; apply Subtype.ext
      change (Ep c).1 = D.1 * E.1 * Dinv.1 * Einv.1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [D, Dinv, Dg, huinv, E, Einv, Ep, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, inv_inv, hu1, hu2]
      · dsimp only [x]; field_simp [u.ne_zero, hdiff_ne]; ring
    rw [heq]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top D) (Subgroup.mem_top E)
  have hcomm_Em : ∀ c : ZMod p, Em c ∈ _root_.commutator (SL(2, ZMod p)) := fun c => by
    let x := c * (((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 - 1)⁻¹
    let E : SL(2, ZMod p) := Em x
    let Einv : SL(2, ZMod p) := Em (-x)
    have hEinv : E⁻¹ = Einv := inv_eq_of_mul_eq_one_left (Subtype.ext (by
      change Einv.1 * E.1 = 1
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [E, Einv, Em, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero]; ring)))
    have heq : Em c = D * E * D⁻¹ * E⁻¹ := by
      rw [hDinv, hEinv]; apply Subtype.ext
      change (Em c).1 = D.1 * E.1 * Dinv.1 * Einv.1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [D, Dinv, Dg, huinv, E, Einv, Em, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, inv_inv, hu1, hu2]
      · dsimp only [x]; rw [huinv]; field_simp [u.ne_zero, show (u : ZMod p)⁻¹ ^ 2 - 1 ≠ 0 from huinv ▸ hdiff_inv_ne]; ring
    rw [heq]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top D) (Subgroup.mem_top E)
  -- Every A ∈ SL(2, ZMod p) is a product of E01 and E10 matrices (exact Bruhat decomposition)!
  rw [eq_top_iff]; intro A _
  let W : SL(2, ZMod p) := Wu 1
  have hW_mem : W ∈ _root_.commutator (SL(2, ZMod p)) := by
    have heq : W = Ep 1 * Em (-1) * Ep 1 := by
      apply Subtype.ext; change W.1 = (Ep 1).1 * (Em (-1)).1 * (Ep 1).1
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [W, Wu, Ep, Em, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Units.val_one, inv_one]; ring)
    rw [heq]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hcomm_Ep 1) (hcomm_Em (-1))) (hcomm_Ep 1)
  have hWu_mem : ∀ v : (ZMod p)ˣ, Wu v ∈ _root_.commutator (SL(2, ZMod p)) := fun v => by
    have hv1 : (v : ZMod p) * (v : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ v.ne_zero
    have hv2 : (v : ZMod p)⁻¹ * (v : ZMod p) = 1 := inv_mul_cancel₀ v.ne_zero
    have heq : Wu v = Ep (v : ZMod p) * Em (-(v : ZMod p)⁻¹) * Ep (v : ZMod p) := by
      apply Subtype.ext; change (Wu v).1 = (Ep (v : ZMod p)).1 * (Em (-(v : ZMod p)⁻¹)).1 * (Ep (v : ZMod p)).1
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Wu, Ep, Em, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, mul_neg, neg_mul, hv1, hv2]; try ring)
    rw [heq]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hcomm_Ep _) (hcomm_Em _)) (hcomm_Ep _)
  have hD_mem : ∀ v : (ZMod p)ˣ, Dg v ∈ _root_.commutator (SL(2, ZMod p)) := fun v => by
    have heq : Dg v = Wu v * Wu (-1) := by
      apply Subtype.ext; change (Dg v).1 = (Wu v).1 * (Wu (-1)).1
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Dg, Wu, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Units.val_neg, Units.val_one, inv_neg, inv_one]; ring)
    rw [heq]; exact Subgroup.mul_mem _ (hWu_mem v) (hWu_mem (-1))
  by_cases h10 : A.1 1 0 = 0
  · have h00_ne : A.1 0 0 ≠ 0 := fun h0 => by have hd := A.2; rw [Matrix.det_fin_two, h0, h10] at hd; simp at hd
    let v : (ZMod p)ˣ := Units.mk0 (A.1 0 0) h00_ne
    have h11 : A.1 1 1 = (v⁻¹ : ZMod p) := by
      have hd := A.2; rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
      apply mul_left_cancel₀ h00_ne; rw [hd]; exact (mul_inv_cancel₀ h00_ne).symm
    have heq : A = Ep (A.1 0 1 * (v : ZMod p)) * Dg v := by
      apply Subtype.ext; change A.1 = (Ep _).1 * (Dg v).1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [v, h10, h11, Ep, Dg, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [h00_ne]
    rw [heq]; exact Subgroup.mul_mem _ (hcomm_Ep _) (hD_mem v)
  · let v : (ZMod p)ˣ := Units.mk0 (-A.1 1 0) (neg_ne_zero.mpr h10)
    let a := A.1 0 0 * (A.1 1 0)⁻¹; let b := A.1 1 1 * (A.1 1 0)⁻¹
    have hd := A.2; rw [Matrix.det_fin_two] at hd
    have heq : A = Ep a * Dg v⁻¹ * W * Ep b := by
      apply Subtype.ext; change A.1 = (Ep a).1 * (Dg v⁻¹).1 * W.1 * (Ep b).1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [v, a, b, W, Wu, Ep, Dg, Matrix.mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val] <;>
        (try field_simp [h10]) <;> first | linear_combination hd | linear_combination -hd | ring
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hcomm_Ep a) (hD_mem v⁻¹)) hW_mem) (hcomm_Ep b)

/-- `TwoMinusPGL2 p` (`p ≥ 5` prime) is NOT perfect (has an index-2 subgroup). -/
private lemma twoMinusPGL2_not_perfect (hATLAS : ATLASThinGroupFacts) (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    _root_.commutator (TwoMinusPGL2 p) ≠ ⊤ := by
  have hp : p.Prime := Fact.out
  have hsq_sign : ∃ f : TwoMinusPGL2 p →* (ZMod p)ˣ, f ≠ 1 := by
    have h2dvd : 2 ∣ p - 1 := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega
    let leg : PGL(2, ZMod p) →* (ZMod p)ˣ :=
      QuotientGroup.lift (Subgroup.center (GL (Fin 2) (ZMod p)))
        { toFun := fun A => (Matrix.GeneralLinearGroup.det A) ^ ((p - 1) / 2)
          map_one' := by simp
          map_mul' := fun A B => by rw [map_mul, mul_pow] }
        (fun A hA => by
          obtain ⟨c, hc⟩ := gl2_center_eq_scalar A hA
          have hdet : Matrix.GeneralLinearGroup.det A = c ^ 2 := Units.ext (by
            have h1 := congr_arg Units.val hc
            change A.1.det = (c : ZMod p) ^ 2
            rw [h1, Matrix.det_fin_two]; simp [Matrix.scalar_apply, sq])
          change (Matrix.GeneralLinearGroup.det A) ^ ((p - 1) / 2) = 1
          rw [hdet, ← pow_mul, Nat.mul_div_cancel' h2dvd]
          have hcardu : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
          rw [← hcardu]; exact pow_card_eq_one)
    -- Obtain surjective π : TwoMinusPGL2 p →* PGL(2, ZMod p)!
    -- Wait: we ALREADY proved in Section5Main (or card_eq_tagCard) that there is a surjection π : TwoMinusPGL2 p →* PGL(2, ZMod p),
    -- actually we only need ONE element g ∈ TwoMinusPGL2 p with leg(π g) = -1!
    -- Even better: directly take ePGL from twoMinusPGL2_radical_card2? It's private in Section5Main!
    -- Let's build π directly in 10 lines (composing toPGL with (gl2ToPGL2Sq p) inverse)!
    let K := GaloisField p 2
    let π0 : TwoMinusPGL2 p →* PGL(2, K) := (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := K)).comp (TwoMinusPGL2 p).subtype
    let mapM : GL (Fin 2) (ZMod p) →* GL (Fin 2) K :=
      Units.map (RingHom.mapMatrix (algebraMap (ZMod p) K)).toMonoidHom
    have hgl2_ker : (gl2ToPGL2Sq p).ker = Subgroup.center (GL (Fin 2) (ZMod p)) := by
      ext A; simp only [MonoidHom.mem_ker, gl2ToPGL2Sq]; constructor
      · intro hA
        have hZ : mapM A ∈ Subgroup.center (GL (Fin 2) K) := (QuotientGroup.eq_one_iff _).mp hA
        rw [Subgroup.mem_center_iff] at hZ ⊢; intro B; apply Units.ext; ext i j
        have h1 := congr_fun (congr_fun (congr_arg (Units.val : GL (Fin 2) K → Matrix (Fin 2) (Fin 2) K) (hZ (mapM B))) i) j
        apply (algebraMap (ZMod p) K).injective; simpa [mapM, Matrix.mul_apply] using h1
      · intro hA; apply (QuotientGroup.eq_one_iff _).mpr; obtain ⟨c, hc⟩ := gl2_center_eq_scalar A hA
        rw [Subgroup.mem_center_iff]; intro B; apply Units.ext
        have hval : (mapM A).1 = Matrix.scalar (Fin 2) (algebraMap (ZMod p) K c) := by
          have h1 := congr_arg Units.val hc; ext i j; fin_cases i <;> fin_cases j <;> simp [mapM, h1, Matrix.scalar_apply]
        change B.1 * (mapM A).1 = (mapM A).1 * B.1
        rw [hval]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two, mul_comm]
    let eImg : PGL(2, ZMod p) ≃* (gl2ToPGL2Sq p).range :=
      (QuotientGroup.quotientMulEquivOfEq hgl2_ker.symm).trans (QuotientGroup.quotientKerEquivRange (gl2ToPGL2Sq p))
    have hπ0_le : π0.range ≤ (gl2ToPGL2Sq p).range := by rintro _ ⟨g, rfl⟩; rcases g.2 with ⟨A, _, hA⟩; exact ⟨A, hA⟩
    let π : TwoMinusPGL2 p →* PGL(2, ZMod p) :=
      eImg.symm.toMonoidHom.comp ((Subgroup.inclusion hπ0_le).comp π0.rangeRestrict)
    refine ⟨leg.comp π, fun h1 => ?_⟩
    -- Pick a generator g0 of (ZMod p)ˣ: det(diag(g0, 1)) = g0 has g0^((p-1)/2) ≠ 1!
    obtain ⟨g0, hg0⟩ := (inferInstance : IsCyclic (ZMod p)ˣ).exists_generator
    have hg0_ord : orderOf g0 = p - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_eq_fintype_card, ZMod.card_units]
    -- Show diag(g0, 1) lifts to TwoMinusPGL2 p (since g0 is a square in K = GF(p^2)!)
    obtain ⟨r, hr_ne, hr_sq⟩ : ∃ r : K, r ≠ 0 ∧ r ^ 2 = algebraMap (ZMod p) K g0 := by
      let dK : Kˣ := Units.mk0 (algebraMap (ZMod p) K g0)
        (fun h0 => g0.ne_zero ((algebraMap (ZMod p) K).injective (h0.trans (map_zero _).symm)))
      have hdK_pm1 : dK ^ (p - 1) = 1 := Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_one]; change (algebraMap (ZMod p) K g0) ^ (p - 1) = 1
        rw [← map_pow, ZMod.pow_card_sub_one_eq_one g0.ne_zero, map_one])
      obtain ⟨gK, hgK⟩ := (inferInstance : IsCyclic Kˣ).exists_generator
      have hgK_ord : orderOf gK = p ^ 2 - 1 := by
        letI : Fintype K := Fintype.ofFinite K
        rw [orderOf_eq_card_of_forall_mem_zpowers hgK, Nat.card_eq_fintype_card, Fintype.card_units,
          ← Nat.card_eq_fintype_card, GaloisField.card p 2 (by norm_num)]
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgK dK)
      have h2k : (2 : ℤ) ∣ k := by
        have hdvd : ((p ^ 2 - 1 : ℕ) : ℤ) ∣ k * ((p - 1 : ℕ) : ℤ) := by
          have h1' : (orderOf gK : ℤ) = ((p ^ 2 - 1 : ℕ) : ℤ) := by exact_mod_cast hgK_ord
          rw [← h1']; apply orderOf_dvd_iff_zpow_eq_one.mpr; rw [zpow_mul, hk, zpow_natCast]; exact hdK_pm1
        have hfact : ((p ^ 2 - 1 : ℕ) : ℤ) = (p + 1 : ℤ) * ((p - 1 : ℕ) : ℤ) := by
          have hle : 1 ≤ p := hp.one_le; zify [hle, show 1 ≤ p ^ 2 by nlinarith]; ring
        rw [hfact] at hdvd
        have hp1_dvd : (p + 1 : ℤ) ∣ k := (mul_dvd_mul_iff_right (by omega : ((p - 1 : ℕ) : ℤ) ≠ 0)).mp hdvd
        obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega); exact dvd_trans ⟨m + 1, by omega⟩ hp1_dvd
      obtain ⟨t, rfl⟩ := h2k
      refine ⟨(gK ^ t : Kˣ), (gK ^ t).ne_zero, ?_⟩
      have hpow : (gK ^ t) ^ (2 : ℕ) = dK := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm t ((2 : ℕ) : ℤ)]
        simpa using hk
      exact (Units.val_pow_eq_pow_val (gK ^ t) 2).symm.trans (congr_arg Units.val hpow)
    have hg0_mul : (g0 : ZMod p) * (g0 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ g0.ne_zero
    have hg0_im : (g0 : ZMod p)⁻¹ * (g0 : ZMod p) = 1 := inv_mul_cancel₀ g0.ne_zero
    let D0 : GL (Fin 2) (ZMod p) :=
      ⟨!![(g0 : ZMod p), 0; 0, 1], !![(g0 : ZMod p)⁻¹, 0; 0, 1],
       by ext i j; fin_cases i <;> fin_cases j <;>
         simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
           Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
           ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, hg0_mul],
       by ext i j; fin_cases i <;> fin_cases j <;>
         simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
           Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
           ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, hg0_im]⟩
    let M : Matrix (Fin 2) (Fin 2) K := r⁻¹ • D0.1.map (algebraMap (ZMod p) K)
    have hM_det : M.det = 1 := by
      dsimp only [M]; rw [Matrix.det_smul, Fintype.card_fin]
      have hmd : (D0.1.map (algebraMap (ZMod p) K)).det = algebraMap (ZMod p) K D0.1.det :=
        (RingHom.map_det (algebraMap (ZMod p) K) D0.1).symm
      have hD0_det : D0.1.det = (g0 : ZMod p) := by change (!![(g0 : ZMod p), 0; 0, 1]).det = _; rw [Matrix.det_fin_two]; simp
      rw [hmd, hD0_det, ← hr_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_ne)]
    let MSL : SL(2, K) := ⟨M, hM_det⟩
    have hMSL_eq : Matrix.SpecialLinearGroup.toPGL MSL = gl2ToPGL2Sq p D0 := by
      apply QuotientGroup.eq.mpr
      have hscal : (Matrix.SpecialLinearGroup.toGL MSL)⁻¹ * mapM D0 =
          Units.map (Matrix.scalar (Fin 2)).toMonoidHom (Units.mk0 r hr_ne) := by
        apply inv_mul_eq_of_eq_mul; apply Units.ext
        change (D0.1.map (algebraMap (ZMod p) K)) = M * Matrix.scalar (Fin 2) r
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp [M, Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two]; rw [mul_right_comm, inv_mul_cancel₀ hr_ne, one_mul])
      change (Matrix.SpecialLinearGroup.toGL MSL)⁻¹ * mapM D0 ∈ Subgroup.center (GL (Fin 2) K)
      rw [hscal, Subgroup.mem_center_iff]; intro B; apply Units.ext
      change B.1 * Matrix.scalar (Fin 2) r = Matrix.scalar (Fin 2) r * B.1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two, mul_comm]
    let x : TwoMinusPGL2 p := ⟨MSL, ⟨D0, Subgroup.mem_top D0, hMSL_eq.symm⟩⟩
    have hπx : π x = QuotientGroup.mk D0 := by
      apply eImg.injective
      change eImg (eImg.symm ⟨Matrix.SpecialLinearGroup.toPGL MSL, _⟩) = _
      rw [eImg.apply_symm_apply]; exact Subtype.ext hMSL_eq
    have hv := DFunLike.congr_fun h1 x
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, hπx] at hv
    change (Matrix.GeneralLinearGroup.det D0) ^ ((p - 1) / 2) = 1 at hv
    have hdetD0 : Matrix.GeneralLinearGroup.det D0 = g0 := Units.ext (by
      change (!![(g0 : ZMod p), 0; 0, 1]).det = _; rw [Matrix.det_fin_two]; simp)
    rw [hdetD0] at hv
    have hd := orderOf_dvd_of_pow_eq_one hv
    rw [hg0_ord] at hd
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  obtain ⟨f, hf_ne⟩ := hsq_sign
  intro htop
  have hle : _root_.commutator (TwoMinusPGL2 p) ≤ f.ker := Abelianization.commutator_subset_ker f
  rw [htop] at hle
  exact hf_ne (MonoidHom.ext fun x => hle (Subgroup.mem_top x))

/-- Tag class (`0` = simple, `1` = proper almost-simple, `2` = nontrivial radical). -/
private def tagClass : NonsolvableRukolaineTag → Fin 3
  | .psl2_even _ _ | .psl2_odd_prime _ _ _ | .psl2_odd_sq _ _ _ | .psl3_3 | .m11 | .j1 => 0
  | .pgl2_odd _ _ _ _ _ _ | .m10 | .psl2_2r_semidirect _ _ _ => 1
  | .sl2_prime _ _ _ | .two_minus_pgl2_prime _ _ _ | .f11sq_sl2_5 => 2

/-- Every tag in class 0 except `psl3_3` is simple (using only `hATLAS`). -/
private lemma class0_simple (hATLAS : ATLASThinGroupFacts)
    {G : Type} [Group G] [Finite G] {t : NonsolvableRukolaineTag}
    (ht : RealizesNonsolvableTag G t) (hc : tagClass t = 0) (hne : t ≠ .psl3_3) :
    IsSimpleGroup G := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  cases t with
  | psl2_even f hf =>
    rcases ht with ⟨e⟩
    have hq4 : 4 ≤ 2 ^ f := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hf)
    exact e.symm.isSimpleGroup_iff.mp (hATLAS.2.2.2.2.2.2 2 f (by omega) hq4).1
  | psl2_odd_prime p hp hp7 =>
    haveI : Fact p.Prime := ⟨hp⟩; rcases ht with ⟨e⟩
    exact (e.trans (psl2ZModEquivGaloisField1 p)).symm.isSimpleGroup_iff.mp (hATLAS.2.2.2.2.2.2 p 1 (le_refl 1) (by simp; omega)).1
  | psl2_odd_sq p hp hp3 =>
    haveI : Fact p.Prime := ⟨hp⟩; rcases ht with ⟨e⟩
    exact e.symm.isSimpleGroup_iff.mp (hATLAS.2.2.2.2.2.2 p 2 (by norm_num) (by nlinarith)).1
  | psl3_3 => exact absurd rfl hne
  | m11 => rcases ht with ⟨e⟩; exact e.symm.isSimpleGroup_iff.mp hATLAS.2.2.1.1
  | j1 => rcases ht with ⟨e⟩; exact e.symm.isSimpleGroup_iff.mp hATLAS.2.2.2.1.1
  | _ => simp [tagClass] at hc

/-- Every tag in class 0 except `psl3_3` is nonsolvable (hence `solvableRadical = ⊥`). -/
private lemma class0_rad_bot (hATLAS : ATLASThinGroupFacts)
    {G : Type} [Group G] [Finite G] {t : NonsolvableRukolaineTag}
    (ht : RealizesNonsolvableTag G t) (hc : tagClass t = 0) (hne : t ≠ .psl3_3) :
    solvableRadical G = ⊥ := by
  have hS := class0_simple hATLAS ht hc hne
  have hns : ¬ Group.IsSolvable G := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    cases t with
    | psl2_even f hf =>
      rcases ht with ⟨e⟩
      have hq4 : 4 ≤ 2 ^ f := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hf)
      exact fun h => (hATLAS.2.2.2.2.2.2 2 f (by omega) hq4).2 (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)
    | psl2_odd_prime p hp hp7 =>
      haveI : Fact p.Prime := ⟨hp⟩; rcases ht with ⟨e⟩
      exact fun h => (hATLAS.2.2.2.2.2.2 p 1 (le_refl 1) (by simp; omega)).2
        (Group.isSolvable_of_surjective (f := (e.trans (psl2ZModEquivGaloisField1 p)).toMonoidHom) (e.trans (psl2ZModEquivGaloisField1 p)).surjective)
    | psl2_odd_sq p hp hp3 =>
      haveI : Fact p.Prime := ⟨hp⟩; rcases ht with ⟨e⟩
      exact fun h => (hATLAS.2.2.2.2.2.2 p 2 (by norm_num) (by nlinarith)).2 (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)
    | psl3_3 => exact absurd rfl hne
    | m11 => rcases ht with ⟨e⟩; exact fun h => hATLAS.2.2.1.2.1 (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)
    | j1 => rcases ht with ⟨e⟩; exact fun h => hATLAS.2.2.2.1.2.1 (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)
    | _ => simp [tagClass] at hc
  exact (hS.eq_bot_or_eq_top_of_normal (solvableRadical G)).resolve_right fun htop =>
    hns (by
      have h1 : Group.IsSolvable (solvableRadical G) := isSolvable_solvableRadical
      let eT : solvableRadical G ≃* G := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
      exact Group.isSolvable_of_surjective (f := eT.toMonoidHom) eT.surjective)

/-- Every tag in class 1 is NOT simple (`¬ IsSimpleGroup G`), and every tag in class 1 except `m10`
has `solvableRadical G = ⊥` (without `hFT`). -/
private lemma class1_not_simple (hATLAS : ATLASThinGroupFacts)
    {G : Type} [Group G] [Finite G] {t : NonsolvableRukolaineTag}
    (ht : RealizesNonsolvableTag G t) (hc : tagClass t = 1) :
    ¬ IsSimpleGroup G := by
  cases t with
  | pgl2_odd p f hp hodd hf hq5 =>
    haveI : Fact p.Prime := ⟨hp⟩; rcases ht with ⟨e⟩
    intro hSimp; have hSimpPGL : IsSimpleGroup (PGL(2, GaloisField p f)) := e.isSimpleGroup_iff.mp hSimp
    let toPGL : PSL(2, GaloisField p f) →* PGL(2, GaloisField p f) := Matrix.ProjectiveSpecialLinearGroup.toPGL
    have hidx2 : toPGL.range.index = 2 := by
      have hmul := Subgroup.card_mul_index toPGL.range
      let eS := MulEquiv.ofBijective toPGL.rangeRestrict
        ⟨fun a b h => Matrix.ProjectiveSpecialLinearGroup.toPGL_injective (congr_arg Subtype.val h), toPGL.rangeRestrict_surjective⟩
      have hK : Nat.card (GaloisField p f) = p ^ f := GaloisField.card p f (by omega)
      have hPSL : Nat.card (PSL(2, GaloisField p f)) = p ^ f * ((p ^ f) ^ 2 - 1) / 2 := by
        rw [card_PSL2_field (GaloisField p f) p, hK]
        have hgcd : Nat.gcd 2 (p ^ f - 1) = 2 := Nat.gcd_eq_left (by obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hodd).pow (n := f); omega)
        rw [hgcd]
      have hPGL : Nat.card (PGL(2, GaloisField p f)) = p ^ f * ((p ^ f) ^ 2 - 1) := by rw [card_PGL2_field, hK]
      rw [← Nat.card_congr eS.toEquiv, hPSL, hPGL] at hmul
      have h2dvd : 2 ∣ p ^ f * ((p ^ f) ^ 2 - 1) := by
        obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hodd).pow (n := f)
        exact dvd_mul_of_dvd_right ⟨2 * k * (k + 1), by rw [hk]; ring_nf; omega⟩ _
      have hpos : 0 < p ^ f * ((p ^ f) ^ 2 - 1) / 2 := by
        have hq2 : 25 ≤ (p ^ f) ^ 2 := by nlinarith
        have h24 : 24 ≤ (p ^ f) ^ 2 - 1 := by omega
        have h120 : 120 ≤ p ^ f * ((p ^ f) ^ 2 - 1) := by nlinarith
        omega
      have heq := Nat.mul_div_cancel' h2dvd; nlinarith
    rcases (by haveI := Subgroup.normal_of_index_eq_two hidx2; exact hSimpPGL.eq_bot_or_eq_top_of_normal toPGL.range) with hb | ht'
    · have hmul := Subgroup.card_mul_index toPGL.range; rw [hidx2, hb, Subgroup.card_bot, one_mul, card_PGL2_field, GaloisField.card p f (by omega)] at hmul
      have hq2 : 25 ≤ (p ^ f) ^ 2 := by nlinarith
      have h24 : 24 ≤ (p ^ f) ^ 2 - 1 := by omega
      nlinarith
    · rw [ht', Subgroup.index_top] at hidx2; omega
  | m10 =>
    rcases ht with ⟨e⟩; intro hSimp; have hSimpM : IsSimpleGroup M10Group := e.isSimpleGroup_iff.mp hSimp
    let π : M10Group →* Multiplicative (ZMod 2) := SemidirectProduct.rightHom.comp M10Group.subtype
    have hM10 : Nat.card M10Group = 720 := card_eq_tagCard hATLAS (t := .m10) ⟨MulEquiv.refl _⟩
    rcases (by haveI := π.normal_ker; exact hSimpM.eq_bot_or_eq_top_of_normal π.ker) with hb | ht'
    · have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv, hb, Subgroup.card_bot, mul_one, hM10] at h1
      have hle : Nat.card π.range ≤ 2 := Nat.le_of_dvd (by norm_num) (by
        have := Subgroup.card_subgroup_dvd_card π.range; rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this)
      omega
    · haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
      let K := GaloisField 3 2
      have hK_card : Nat.card K = 9 := GaloisField.card 3 2 (by norm_num)
      have hle : M10Group ≤ SemidirectProduct.rightHom.ker := fun x hx => by
        have : (⟨x, hx⟩ : M10Group) ∈ π.ker := by rw [ht']; trivial
        exact this
      have hPGL_card : Nat.card (SemidirectProduct.rightHom.ker : Subgroup (PGammaL2 3 2 (by decide))) = 720 := by
        have hker : (SemidirectProduct.rightHom : PGammaL2 3 2 (by decide) →* _).ker = SemidirectProduct.inl.range := by
          ext y; constructor
          · intro hy; exact ⟨y.left, SemidirectProduct.ext rfl hy.symm⟩
          · rintro ⟨a, rfl⟩; simp
        rw [hker]
        let eL := MulEquiv.ofBijective (SemidirectProduct.inl : PGL(2, K) →* PGammaL2 3 2 (by decide)).rangeRestrict
          ⟨fun a b h => SemidirectProduct.inl_injective (congr_arg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩
        rw [← Nat.card_congr eL.toEquiv, card_PGL2_field K, hK_card]; norm_num
      have hEq : M10Group = SemidirectProduct.rightHom.ker := Subgroup.eq_of_le_of_card_ge hle (by rw [hM10, hPGL_card])
      let eL : PGL(2, K) ≃* M10Group :=
        (MulEquiv.ofBijective (SemidirectProduct.inl : PGL(2, K) →* PGammaL2 3 2 (by decide)).rangeRestrict
          ⟨fun a b h => SemidirectProduct.inl_injective (congr_arg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩).trans
          (MulEquiv.subgroupCongr (by
            rw [hEq]; ext y; constructor
            · rintro ⟨a, rfl⟩; simp
            · intro hy; exact ⟨y.left, SemidirectProduct.ext rfl hy.symm⟩))
      exact m10_not_mulEquiv_pgl2_9 hATLAS ⟨eL.symm⟩
  | psl2_2r_semidirect r hr hr5 =>
    haveI : Fact r.Prime := ⟨hr⟩; rcases ht with ⟨e⟩; intro hSimp
    have hSimpE : IsSimpleGroup (PSL2FieldExt r) := e.isSimpleGroup_iff.mp hSimp
    let π : PSL2FieldExt r →* Multiplicative (ZMod r) := SemidirectProduct.rightHom
    rcases (by haveI := π.normal_ker; exact hSimpE.eq_bot_or_eq_top_of_normal π.ker) with hb | ht'
    · have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π SemidirectProduct.rightHom_surjective).toEquiv,
        hb, Subgroup.card_bot, mul_one, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h1
      have hE := card_eq_tagCard hATLAS (t := .psl2_2r_semidirect r hr hr5) ⟨MulEquiv.refl _⟩
      simp only [tagCard] at hE; rw [hE] at h1
      have hge32 : 32 ≤ 2 ^ r := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) hr5)
      have hsq : 1024 ≤ (2 ^ r) ^ 2 := by nlinarith
      have hsub : 1023 ≤ (2 ^ r) ^ 2 - 1 := by omega
      have hprod : 32 * 1023 ≤ 2 ^ r * ((2 ^ r) ^ 2 - 1) := Nat.mul_le_mul hge32 hsub
      nlinarith
    · have hm : SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod r)) ∈ π.ker := by rw [ht']; trivial
      exact (one_ne_zero (α := ZMod r)) (Multiplicative.ofAdd.injective ((by simpa [π] using hm : Multiplicative.ofAdd (1 : ZMod r) = 1).trans ofAdd_zero.symm))
  | _ => simp [tagClass] at hc

/-- Every tag in class 2 has `solvableRadical G ≠ ⊥`. -/
private lemma class2_rad_ne_bot
    {G : Type} [Group G] [Finite G] {t : NonsolvableRukolaineTag}
    (ht : RealizesNonsolvableTag G t) (hc : tagClass t = 2) :
    solvableRadical G ≠ ⊥ := by
  intro hbot
  cases t with
  | sl2_prime p hp hp5 =>
    haveI : Fact p.Prime := ⟨hp⟩; rcases ht with ⟨e⟩
    have h1 := solvableRadical_map_mulEquiv e; rw [hbot, Subgroup.map_bot] at h1
    have hZ_le : Subgroup.center (SL(2, ZMod p)) ≤ solvableRadical (SL(2, ZMod p)) := le_solvableRadical inferInstance inferInstance
    rw [← h1, le_bot_iff] at hZ_le
    have hm1 : (-1 : SL(2, ZMod p)) ∈ Subgroup.center (SL(2, ZMod p)) := Subgroup.mem_center_iff.mpr fun B => by simp
    rw [hZ_le, Subgroup.mem_bot] at hm1
    have h00 := congr_fun (congr_fun (congr_arg Subtype.val hm1) 0) 0; simp at h00
    have h2 : (2 : ZMod p) = 0 := by linear_combination -h00
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by norm_num) hd; omega
  | two_minus_pgl2_prime p hp hp5 =>
    haveI : Fact p.Prime := ⟨hp⟩; rcases ht with ⟨e⟩
    have h1 := solvableRadical_map_mulEquiv e; rw [hbot, Subgroup.map_bot] at h1
    have hZ_le : Subgroup.center (TwoMinusPGL2 p) ≤ solvableRadical (TwoMinusPGL2 p) := le_solvableRadical inferInstance inferInstance
    rw [← h1, le_bot_iff] at hZ_le
    have hneg1_mem : (-1 : SL(2, GaloisField p 2)) ∈ TwoMinusPGL2 p := by
      change Matrix.SpecialLinearGroup.toPGL (-1 : SL(2, GaloisField p 2)) ∈ Subgroup.map (gl2ToPGL2Sq p) ⊤
      have h0 : Matrix.SpecialLinearGroup.toPGL (-1 : SL(2, GaloisField p 2)) = 1 := by
        apply (QuotientGroup.eq_one_iff _).mpr; rw [Subgroup.mem_center_iff]; intro B; apply Units.ext; change B.1 * (-1) = (-1) * B.1; simp
      rw [h0]; exact Subgroup.one_mem _
    have hm1 : (⟨-1, hneg1_mem⟩ : TwoMinusPGL2 p) ∈ Subgroup.center (TwoMinusPGL2 p) :=
      Subgroup.mem_center_iff.mpr fun B => Subtype.ext (Subtype.ext (by change B.1.1 * (-1) = (-1) * B.1.1; simp))
    rw [hZ_le, Subgroup.mem_bot] at hm1
    have h00 := congr_fun (congr_fun (congr_arg (fun z : TwoMinusPGL2 p => z.1.1) hm1) 0) 0; simp at h00
    have h2 : (2 : GaloisField p 2) = 0 := by linear_combination -h00
    have hd := (CharP.cast_eq_zero_iff (GaloisField p 2) p 2).mp (by simpa using h2)
    have := Nat.le_of_dvd (by norm_num) hd; omega
  | f11sq_sl2_5 =>
    rcases ht with ⟨e⟩
    have h1 := solvableRadical_map_mulEquiv e; rw [hbot, Subgroup.map_bot] at h1
    have hN_le : (SemidirectProduct.inl : Multiplicative (Fin 2 → ZMod 11) →* F11SqSL2_5).range ≤ solvableRadical F11SqSL2_5 := by
      let N11 := (SemidirectProduct.inl : Multiplicative (Fin 2 → ZMod 11) →* F11SqSL2_5).range
      have hker : N11 = SemidirectProduct.rightHom.ker := by
        ext x; constructor
        · rintro ⟨v, rfl⟩; simp
        · intro hx; exact ⟨x.left, SemidirectProduct.ext rfl hx.symm⟩
      have hnorm : N11.Normal := hker ▸ SemidirectProduct.rightHom.normal_ker
      haveI : IsMulCommutative N11 := ⟨⟨fun a b => by
        rcases a.2 with ⟨v, hv⟩; rcases b.2 with ⟨w, hw⟩; apply Subtype.ext
        change a.1 * b.1 = b.1 * a.1; rw [← hv, ← hw, ← map_mul, ← map_mul, mul_comm]⟩⟩
      exact le_solvableRadical hnorm isSolvable_of_comm_pe
    rw [← h1, le_bot_iff] at hN_le
    have hmem : SemidirectProduct.inl (Multiplicative.ofAdd ![1, 0]) ∈ (⊥ : Subgroup F11SqSL2_5) :=
      hN_le ▸ (⟨Multiplicative.ofAdd ![1, 0], rfl⟩ : SemidirectProduct.inl (Multiplicative.ofAdd ![1, 0]) ∈ (SemidirectProduct.inl : Multiplicative (Fin 2 → ZMod 11) →* F11SqSL2_5).range)
    have h0 := congr_fun (Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective (Subgroup.mem_bot.mp hmem))) 0
    revert h0; decide
  | _ => simp [tagClass] at hc

/-- Every tag in class 1 has `Abelianization` of size `2` (for `pgl2_odd`, `m10`) or `r ≥ 5` (for `psl2_2r_semidirect r`). -/
private lemma class1_abelianization_card (hATLAS : ATLASThinGroupFacts)
    {G : Type} [Group G] [Finite G] {t : NonsolvableRukolaineTag}
    (ht : RealizesNonsolvableTag G t) (hc : tagClass t = 1) :
    match t with
    | .pgl2_odd _ _ _ _ _ _ => Nat.card (Abelianization G) = 2
    | .m10 => Nat.card (Abelianization G) = 2
    | .psl2_2r_semidirect r _ _ => Nat.card (Abelianization G) = r
    | _ => True := by
  have hab_iso : ∀ {A B : Type} [Group A] [Finite A] [Group B] [Finite B], (A ≃* B) →
      Nat.card (Abelianization A) = Nat.card (Abelianization B) := fun e =>
    Nat.card_congr
      { toFun := Abelianization.map e.toMonoidHom
        invFun := Abelianization.map e.symm.toMonoidHom
        left_inv := fun x => by
          induction x using QuotientGroup.induction_on with
          | H a => change QuotientGroup.mk (e.symm (e a)) = QuotientGroup.mk a; rw [e.symm_apply_apply]
        right_inv := fun x => by
          induction x using QuotientGroup.induction_on with
          | H b => change QuotientGroup.mk (e (e.symm b)) = QuotientGroup.mk b; rw [e.apply_symm_apply] }
  have hcard_ab_of_simple_norm : ∀ {H : Type} [Group H] [Finite H] (S : Subgroup H) [S.Normal],
      IsSimpleGroup S → ¬ Group.IsSolvable S → IsMulCommutative (H ⧸ S) →
      Nat.card (Abelianization H) = Nat.card (H ⧸ S) := fun S _ hS_simp hS_ns hQ_ab => by
    have hS_perf : _root_.commutator S = ⊤ :=
      (hS_simp.eq_bot_or_eq_top_of_normal _).resolve_left fun hbot => hS_ns (by
        haveI : IsMulCommutative S := ⟨⟨fun a b => by
          have hc' : a * b * a⁻¹ * b⁻¹ ∈ _root_.commutator S :=
            Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
          rw [hbot, Subgroup.mem_bot] at hc'
          calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
            _ = b * a := by rw [hc', one_mul]⟩⟩
        exact isSolvable_of_comm_pe)
    have hcomm_eq : _root_.commutator _ = S := by
      apply le_antisymm
      · letI : CommGroup (_ ⧸ S) := { (inferInstance : Group (_ ⧸ S)) with mul_comm := hQ_ab.is_comm.comm }
        have hle := Abelianization.commutator_subset_ker (QuotientGroup.mk' S)
        simpa [QuotientGroup.ker_mk'] using hle
      · have hmap : (_root_.commutator S).map S.subtype ≤ _root_.commutator _ := by
          change Subgroup.map S.subtype ⁅(⊤ : Subgroup S), ⊤⁆ ≤ ⁅(⊤ : Subgroup _), ⊤⁆
          rw [Subgroup.map_commutator]; exact Subgroup.commutator_mono le_top le_top
        intro x hx; exact hmap ⟨⟨x, hx⟩, hS_perf.symm ▸ Subgroup.mem_top _, rfl⟩
    change Nat.card (_ ⧸ _root_.commutator _) = Nat.card (_ ⧸ S)
    exact Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hcomm_eq).toEquiv
  cases t with
  | pgl2_odd p f hp hodd hf hq5 =>
    dsimp only; haveI : Fact p.Prime := ⟨hp⟩; rcases ht with ⟨e⟩; rw [hab_iso e]
    let K := GaloisField p f
    let toPGL : PSL(2, K) →* PGL(2, K) := Matrix.ProjectiveSpecialLinearGroup.toPGL
    let eS := MulEquiv.ofBijective toPGL.rangeRestrict
      ⟨fun a b h => Matrix.ProjectiveSpecialLinearGroup.toPGL_injective (congr_arg Subtype.val h), toPGL.rangeRestrict_surjective⟩
    have hidx2 : toPGL.range.index = 2 := by
      have hmul := Subgroup.card_mul_index toPGL.range
      have hK : Nat.card K = p ^ f := GaloisField.card p f (by omega)
      have hPSL : Nat.card (PSL(2, K)) = p ^ f * ((p ^ f) ^ 2 - 1) / 2 := by
        rw [card_PSL2_field K p, hK]
        rw [Nat.gcd_eq_left (by obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hodd).pow (n := f); omega)]
      rw [← Nat.card_congr eS.toEquiv, hPSL, card_PGL2_field K, hK] at hmul
      have h2dvd : 2 ∣ p ^ f * ((p ^ f) ^ 2 - 1) := by
        obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hodd).pow (n := f)
        exact dvd_mul_of_dvd_right ⟨2 * k * (k + 1), by rw [hk]; ring_nf; omega⟩ _
      have hpos : 0 < p ^ f * ((p ^ f) ^ 2 - 1) / 2 := by
        have hq2 : 25 ≤ (p ^ f) ^ 2 := by nlinarith
        have h24 : 24 ≤ (p ^ f) ^ 2 - 1 := by omega
        have h120 : 120 ≤ p ^ f * ((p ^ f) ^ 2 - 1) := by nlinarith
        omega
      have heq := Nat.mul_div_cancel' h2dvd; nlinarith
    haveI : toPGL.range.Normal := Subgroup.normal_of_index_eq_two hidx2
    have hq2 : Nat.card (PGL(2, K) ⧸ toPGL.range) = 2 := by rw [← Subgroup.index_eq_card, hidx2]
    haveI : IsCyclic (PGL(2, K) ⧸ toPGL.range) := isCyclic_of_prime_card hq2
    rw [hcard_ab_of_simple_norm toPGL.range (eS.isSimpleGroup_iff.mp (hATLAS.2.2.2.2.2.2 p f hf (by omega)).1)
      (fun h => (hATLAS.2.2.2.2.2.2 p f hf (by omega)).2 (Group.isSolvable_of_surjective (f := eS.symm.toMonoidHom) eS.symm.surjective))
      inferInstance, hq2]
  | m10 =>
    dsimp only; rcases ht with ⟨e⟩; rw [hab_iso e]
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let K := GaloisField 3 2
    let π : M10Group →* Multiplicative (ZMod 2) := SemidirectProduct.rightHom.comp M10Group.subtype
    let SM := π.ker
    have hSM_card : Nat.card SM = 360 := by
      have hM10 : Nat.card M10Group = 720 := card_eq_tagCard hATLAS (t := .m10) ⟨MulEquiv.refl _⟩
      have hq2 : Nat.card π.range = 2 := by
        have hK_card : Nat.card K = 9 := GaloisField.card 3 2 (by norm_num)
        obtain ⟨g0, hg0⟩ := (inferInstance : IsCyclic Kˣ).exists_generator
        have hg0_ord : orderOf g0 = 8 := by
          letI : Fintype K := Fintype.ofFinite K
          rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK_card]
        have hg0_4 : g0 ^ 4 = -1 := by
          have h8 : (g0 ^ 4) ^ 2 = 1 := by rw [← pow_mul, show 4 * 2 = 8 from rfl, ← hg0_ord, pow_orderOf_eq_one]
          have hne : g0 ^ 4 ≠ 1 := fun h => by have := orderOf_dvd_of_pow_eq_one h; rw [hg0_ord] at this; norm_num at this
          have h8v : ((g0 : K) ^ 4) ^ 2 = 1 := by have h := congr_arg Units.val h8; simpa [Units.val_pow_eq_pow_val] using h
          exact Units.ext ((sq_eq_one_iff.mp h8v).resolve_left
            (fun h => hne (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h))))
        let Dg : GL (Fin 2) K := ⟨!![(g0 : K), 0; 0, 1], !![(g0⁻¹ : K), 0; 0, 1],
          by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
          by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
        let m0 : PGammaL2 3 2 (by decide) :=
          ⟨QuotientGroup.mk (s := Subgroup.center (GL (Fin 2) K)) Dg, Multiplicative.ofAdd (1 : ZMod 2)⟩
        have hm_mem : m0 ∈ M10Group := by
          change detQuarticPGL2_9 (QuotientGroup.mk Dg) * (-1 : Kˣ) ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))).val = 1
          rw [toAdd_ofAdd, ZMod.val_one, pow_one]
          change (Matrix.GeneralLinearGroup.det Dg) ^ 4 * (-1 : Kˣ) = 1
          have hdetD : Matrix.GeneralLinearGroup.det Dg = g0 := Units.ext (by change (!![(g0 : K), 0; 0, 1]).det = _; rw [Matrix.det_fin_two]; simp)
          rw [hdetD, hg0_4]; simp
        have htop : π.range = ⊤ := eq_top_iff.mpr fun z _ => by
          have hz_cases : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 := by
            generalize Multiplicative.toAdd z = u
            fin_cases u
            · left; rfl
            · right; rfl
          rcases hz_cases with hz | hz
          · exact ⟨1, by rw [map_one]; exact Multiplicative.toAdd.injective (by simpa using hz.symm)⟩
          · exact ⟨⟨m0, hm_mem⟩, Multiplicative.toAdd.injective (by change Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = _; rw [toAdd_ofAdd, hz])⟩
        rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup SM
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv, hq2, hM10] at h1; omega
    let toSM : PSL(2, K) →* SM :=
      { toFun := fun g => ⟨⟨SemidirectProduct.inl (Matrix.ProjectiveSpecialLinearGroup.toPGL g), by
            obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
            change detQuarticPGL2_9 (QuotientGroup.mk (Matrix.SpecialLinearGroup.toGL A)) * (-1 : Kˣ) ^ (0 : ZMod 2).val = 1
            simp only [ZMod.val_zero, pow_zero, mul_one]; change (Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL A)) ^ 4 = 1
            rw [show Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL A) = 1 from Units.ext A.2, one_pow]⟩, by simp [SM, π]⟩
        map_one' := Subtype.ext (Subtype.ext (by simp)), map_mul' := fun _ _ => Subtype.ext (Subtype.ext (by simp)) }
    have hPSL_card : Nat.card (PSL(2, K)) = 360 := by rw [card_PSL2_field K 3, GaloisField.card 3 2 (by norm_num)]; norm_num
    let eSM : PSL(2, K) ≃* SM := MulEquiv.ofBijective toSM
      ((Nat.bijective_iff_injective_and_card toSM).mpr ⟨fun a b h => Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
        (SemidirectProduct.inl_injective (congr_arg (fun z : SM => z.1.1) h)), hPSL_card.trans hSM_card.symm⟩)
    have hq2 : Nat.card (M10Group ⧸ SM) = 2 := by
      have hM10 : Nat.card M10Group = 720 := card_eq_tagCard hATLAS (t := .m10) ⟨MulEquiv.refl _⟩
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup SM; rw [hM10, hSM_card] at h1; omega
    haveI : IsCyclic (M10Group ⧸ SM) := isCyclic_of_prime_card hq2
    rw [hcard_ab_of_simple_norm SM (eSM.isSimpleGroup_iff.mp (hATLAS.2.2.2.2.2.2 3 2 (by norm_num) (by norm_num)).1)
      (fun h => (hATLAS.2.2.2.2.2.2 3 2 (by norm_num) (by norm_num)).2 (Group.isSolvable_of_surjective (f := eSM.symm.toMonoidHom) eSM.symm.surjective))
      inferInstance, hq2]
  | psl2_2r_semidirect r hr hr5 =>
    dsimp only; haveI : Fact r.Prime := ⟨hr⟩; rcases ht with ⟨e⟩; rw [hab_iso e]
    let π : PSL2FieldExt r →* Multiplicative (ZMod r) := SemidirectProduct.rightHom
    let eQ : (PSL2FieldExt r ⧸ π.ker) ≃* Multiplicative (ZMod r) :=
      QuotientGroup.quotientKerEquivOfSurjective π SemidirectProduct.rightHom_surjective
    haveI : IsMulCommutative (PSL2FieldExt r ⧸ π.ker) := ⟨⟨fun a b => eQ.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    have hker_eq : π.ker = SemidirectProduct.inl.range := by
      ext x; constructor
      · intro hx; exact ⟨x.left, SemidirectProduct.ext rfl hx.symm⟩
      · rintro ⟨a, rfl⟩; simp [π]
    let eS : PSL(2, GaloisField 2 r) ≃* π.ker :=
      (MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
        ⟨fun a b h => SemidirectProduct.inl_injective (congr_arg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩).trans
        (MulEquiv.subgroupCongr hker_eq.symm)
    have hq4 : 4 ≤ 2 ^ r := le_trans (by norm_num : 4 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) hr5)
    rw [hcard_ab_of_simple_norm π.ker (eS.isSimpleGroup_iff.mp (hATLAS.2.2.2.2.2.2 2 r (by omega) hq4).1)
      (fun h => (hATLAS.2.2.2.2.2.2 2 r (by omega) hq4).2 (Group.isSolvable_of_surjective (f := eS.symm.toMonoidHom) eS.symm.surjective))
      inferInstance, Nat.card_congr eQ.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  | _ => simp [tagClass] at hc

/-- Helper: `PSL(2, GaloisField 2 f)` (`f ≥ 2`) is NEVER isomorphic to `PSL(2, K)` for any odd
prime power `|K| = q ≥ 7` (Sylow `2`-subgroup exponent `2` vs order `4`!). -/
private lemma psl2_even_not_iso_odd {f : ℕ} (hf : 2 ≤ f)
    {K : Type*} [Field K] [Finite K] (hchar2 : (2 : K) ≠ 0) (hq7 : 7 ≤ Nat.card K) :
    ¬ Nonempty (PSL(2, GaloisField 2 f) ≃* PSL(2, K)) := by
  rintro ⟨e⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Compare orders: 2^f * ((2^f)^2 - 1) = q * (q^2 - 1) / 2!
  set q := Nat.card K
  have hq_card : 2 * (2 ^ f * ((2 ^ f) ^ 2 - 1)) = q * (q ^ 2 - 1) := by
    have h1 := (card_PSL2_field_odd K hchar2).1
    have h2 : Nat.card (PSL(2, GaloisField 2 f)) = 2 ^ f * ((2 ^ f) ^ 2 - 1) := by
      rw [card_PSL2_field (GaloisField 2 f) 2, GaloisField.card 2 f (by omega)]
      have hgcd : Nat.gcd 2 (2 ^ f - 1) = 1 := by
        change Nat.Coprime 2 (2 ^ f - 1)
        rw [Nat.coprime_two_left]
        have hpos : 1 ≤ 2 ^ f := Nat.one_le_pow _ _ (by norm_num)
        obtain ⟨m, hm⟩ : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega)
        rw [Nat.odd_iff]; omega
      rw [hgcd, Nat.div_one]
    rw [← Nat.card_congr e.toEquiv, h2] at h1; exact h1
  by_cases hf2 : f = 2
  · subst hf2; norm_num at hq_card
    have hsq : 49 ≤ q ^ 2 := by nlinarith
    have h48 : 48 ≤ q ^ 2 - 1 := by omega
    have hprod : 7 * 48 ≤ q * (q ^ 2 - 1) := by nlinarith
    omega
  · have hf3 : 3 ≤ f := by omega
    -- 16 ∣ 2 * 2^f ∣ q * (q^2 - 1) and q is odd ⇒ 16 ∣ q^2 - 1!
    have h16_lhs : 16 ∣ 2 * (2 ^ f * ((2 ^ f) ^ 2 - 1)) := by
      have : 8 ∣ 2 ^ f := (by norm_num : 8 = 2 ^ 3) ▸ Nat.pow_dvd_pow 2 hf3
      obtain ⟨m, hm⟩ := this
      exact ⟨m * ((2 ^ f) ^ 2 - 1), by rw [hm]; ring⟩
    rw [hq_card] at h16_lhs
    have hq_odd : Odd q := by
      obtain ⟨p, hcharp⟩ := CharP.exists K
      have hp : p.Prime := by
        rcases CharP.char_is_prime_or_zero K p with hp | h0
        · exact hp
        · exfalso; subst h0; haveI : CharZero K := CharP.charP_to_charZero K; exact not_finite K
      haveI : Fact p.Prime := ⟨hp⟩
      letI : Algebra (ZMod p) K := ZMod.algebra K p
      have hp2 : p ≠ 2 := fun h => hchar2 (by subst h; simpa using CharP.cast_eq_zero K 2)
      haveI : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
      have hc := Module.natCard_eq_pow_finrank (K := ZMod p) (V := K)
      rw [Nat.card_zmod] at hc; change Odd (Nat.card K); rw [hc]; exact (hp.odd_of_ne_two hp2).pow
    have hcop : Nat.Coprime 16 q := ((Nat.coprime_two_left.mpr hq_odd).pow_left 4)
    have h16 : 16 ∣ q ^ 2 - 1 := hcop.dvd_of_dvd_mul_left h16_lhs
    obtain ⟨x, hx_ord⟩ := psl2_odd_has_order4 K hchar2 h16
    have hx_p : IsPElement 2 (e.symm x) := ⟨2, by rw [MulEquiv.orderOf_eq, hx_ord]; norm_num⟩
    have hx2 : (e.symm x) ^ 2 = 1 := psl2_even_sylow2_exp2 f hf (e.symm x) hx_p
    have h2 : x ^ 2 = 1 := by
      have := congr_arg e hx2; rwa [map_pow, map_one, e.apply_symm_apply] at this
    have hd := orderOf_dvd_of_pow_eq_one h2; rw [hx_ord] at hd; norm_num at hd

end PairwiseHelpers

set_option maxHeartbeats 1600000 in
/-- **Theorem 1.3 (pairwise non-isomorphism)** (exact signature of
`Rukolaine.Paper.thm_1_3_pairwise_nonisom`): distinct tags in `NonsolvableRukolaineTag`
represent pairwise non-isomorphic finite groups. -/
theorem thm_1_3_pairwise_nonisom_proved
    (hATLAS : ATLASThinGroupFacts)
    {G : Type} [Group G] [Finite G] {t₁ t₂ : NonsolvableRukolaineTag}
    (h₁ : RealizesNonsolvableTag G t₁) (h₂ : RealizesNonsolvableTag G t₂) :
    t₁ = t₂ := by
  have hcard : tagCard t₁ = tagCard t₂ := (card_eq_tagCard hATLAS h₁).symm.trans (card_eq_tagCard hATLAS h₂)
  -- Helper: check that 5616 ≠ tagCard t for any t ≠ .psl3_3, and 720 ∉ {class 0, class 2}!
  have h5616_only : ∀ t : NonsolvableRukolaineTag, tagCard t = 5616 → t = .psl3_3 := by
    intro t ht; cases t with
    | psl3_3 => rfl
    | psl2_even f hf =>
      simp only [tagCard] at ht
      have hlt : f < 5 := by
        by_contra hge; push Not at hge
        have h32 : 32 ≤ 2 ^ f := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) hge)
        have hsq : 1024 ≤ (2 ^ f) ^ 2 := by nlinarith
        have hsub : 1023 ≤ (2 ^ f) ^ 2 - 1 := by omega
        nlinarith
      interval_cases f <;> norm_num at ht
    | psl2_odd_prime p hp hp7 =>
      simp only [tagCard] at ht
      have hlt : p < 25 := by by_contra hge; push Not at hge; have hsq : 625 ≤ p ^ 2 := (by nlinarith); have hsub : 624 ≤ p ^ 2 - 1 := (by omega); have hpr : 15600 ≤ p * (p ^ 2 - 1) := (by nlinarith); omega
      interval_cases p <;> norm_num at ht
    | psl2_odd_sq p hp hp3 =>
      simp only [tagCard] at ht
      have hlt : p < 5 := by by_contra hge; push Not at hge; have hsq : 25 ≤ p ^ 2 := (by nlinarith); have hq4 : 625 ≤ (p ^ 2) ^ 2 := (by nlinarith); have hsub : 624 ≤ (p ^ 2) ^ 2 - 1 := (by omega); have hpr : 15600 ≤ p ^ 2 * ((p ^ 2) ^ 2 - 1) := (by nlinarith); omega
      interval_cases p <;> norm_num at ht
    | m11 => norm_num [tagCard] at ht
    | j1 => norm_num [tagCard] at ht
    | pgl2_odd p f hp _ hf _ =>
      simp only [tagCard] at ht; set q := p ^ f
      have hlt : q < 19 := by by_contra hge; push Not at hge; have hsq : 361 ≤ q ^ 2 := (by nlinarith); have hsub : 360 ≤ q ^ 2 - 1 := (by omega); nlinarith
      interval_cases q <;> norm_num at ht
    | m10 => norm_num [tagCard] at ht
    | psl2_2r_semidirect r hr hr5 =>
      simp only [tagCard] at ht
      have h32 : 32 ≤ 2 ^ r := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) hr5)
      have hsq : 1024 ≤ (2 ^ r) ^ 2 := by nlinarith
      have hsub : 1023 ≤ (2 ^ r) ^ 2 - 1 := by omega
      have hpr : 32 * 1023 ≤ 2 ^ r * ((2 ^ r) ^ 2 - 1) := Nat.mul_le_mul h32 hsub
      nlinarith
    | sl2_prime p hp hp5 =>
      simp only [tagCard] at ht
      have hlt : p < 19 := by by_contra hge; push Not at hge; have hsq : 361 ≤ p ^ 2 := (by nlinarith); have hsub : 360 ≤ p ^ 2 - 1 := (by omega); nlinarith
      interval_cases p <;> norm_num at ht
    | two_minus_pgl2_prime p hp hp5 =>
      simp only [tagCard] at ht
      have hlt : p < 17 := by by_contra hge; push Not at hge; have hsq : 289 ≤ p ^ 2 := (by nlinarith); have hsub : 288 ≤ p ^ 2 - 1 := (by omega); nlinarith
      interval_cases p <;> norm_num at ht
    | f11sq_sl2_5 => norm_num [tagCard] at ht
  -- First show tagClass t₁ = tagClass t₂!
  have hclass : tagClass t₁ = tagClass t₂ := by
    by_cases h33_1 : t₁ = .psl3_3
    · subst h33_1; rw [h5616_only t₂ hcard.symm]
    by_cases h33_2 : t₂ = .psl3_3
    · subst h33_2; rw [h5616_only t₁ hcard]
    -- Helper: if tagClass t = 0 (and t ≠ psl3_3), then G is simple and Sol(G) = ⊥;
    -- if tagClass t = 1, then G is NOT simple; if tagClass t = 2, then Sol(G) ≠ ⊥!
    -- Also for class 1 vs class 2: only m10 needs order check (720 ≠ class 2), while pgl2_odd and psl2_2r have Sol = ⊥?
    -- Wait: let's check class 1 vs class 2 directly via class2_rad_ne_bot vs class1_rad_bot OR order 720!
    -- Even easier: check EVERY pair of (tagClass t₁, tagClass t₂) using Fin 3!
    have hneq_01 : ∀ {a b : NonsolvableRukolaineTag}, RealizesNonsolvableTag G a → RealizesNonsolvableTag G b →
        a ≠ .psl3_3 → tagClass a = 0 → tagClass b = 1 → False := fun ha hb hne hca hcb =>
      class1_not_simple hATLAS hb hcb (class0_simple hATLAS ha hca hne)
    have hneq_02 : ∀ {a b : NonsolvableRukolaineTag}, RealizesNonsolvableTag G a → RealizesNonsolvableTag G b →
        a ≠ .psl3_3 → tagClass a = 0 → tagClass b = 2 → False := fun ha hb hne hca hcb =>
      class2_rad_ne_bot hb hcb (class0_rad_bot hATLAS ha hca hne)
    have hneq_12 : ∀ {a b : NonsolvableRukolaineTag}, RealizesNonsolvableTag G a → RealizesNonsolvableTag G b →
        tagClass a = 1 → tagClass b = 2 → False := fun {a b} ha hb hca hcb => by
      have hcard_ab : tagCard a = tagCard b := (card_eq_tagCard hATLAS ha).symm.trans (card_eq_tagCard hATLAS hb)
      cases a with
      | m10 =>
        simp only [tagCard] at hcard_ab
        cases b with
        | sl2_prime p hp hp5 =>
          simp only [tagCard] at hcard_ab
          have hlt : p < 10 := by by_contra hge; push Not at hge; have hsq : 100 ≤ p ^ 2 := (by nlinarith); have hsub : 99 ≤ p ^ 2 - 1 := (by omega); nlinarith
          interval_cases p <;> first | (norm_num at hcard_ab; done) | exact absurd hp (by decide)
        | two_minus_pgl2_prime p hp hp5 =>
          simp only [tagCard] at hcard_ab
          have hlt : p < 8 := by by_contra hge; push Not at hge; have hsq : 64 ≤ p ^ 2 := (by nlinarith); have hsub : 63 ≤ p ^ 2 - 1 := (by omega); nlinarith
          interval_cases p <;> norm_num at hcard_ab
        | f11sq_sl2_5 => norm_num [tagCard] at hcard_ab
        | _ => simp [tagClass] at hcb
      | pgl2_odd p f hp hodd hf hq5 =>
        -- PGL(2, GF(p^f)) has solvableRadical = ⊥ (proved directly without hFT)!
        haveI : Fact p.Prime := ⟨hp⟩; rcases ha with ⟨e⟩
        apply class2_rad_ne_bot hb hcb
        -- Show solvableRadical (PGL(2, GF(p^f))) = ⊥!
        let K := GaloisField p f
        let toPGL : PSL(2, K) →* PGL(2, K) := Matrix.ProjectiveSpecialLinearGroup.toPGL
        let eS := MulEquiv.ofBijective toPGL.rangeRestrict
          ⟨fun x y h => Matrix.ProjectiveSpecialLinearGroup.toPGL_injective (congr_arg Subtype.val h), toPGL.rangeRestrict_surjective⟩
        have hidx2 : toPGL.range.index = 2 := by
          have hmul := Subgroup.card_mul_index toPGL.range; have hK := GaloisField.card p f (by omega)
          have hPSL : Nat.card (PSL(2, K)) = p ^ f * ((p ^ f) ^ 2 - 1) / 2 := by
            rw [card_PSL2_field K p, hK, Nat.gcd_eq_left (by obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hodd).pow (n := f); omega)]
          rw [← Nat.card_congr eS.toEquiv, hPSL, card_PGL2_field K, hK] at hmul
          have h2dvd : 2 ∣ p ^ f * ((p ^ f) ^ 2 - 1) := by
            obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hodd).pow (n := f); exact dvd_mul_of_dvd_right ⟨2 * k * (k + 1), by rw [hk]; ring_nf; omega⟩ _
          have hpos : 0 < p ^ f * ((p ^ f) ^ 2 - 1) / 2 := by
            have hq2 : 25 ≤ (p ^ f) ^ 2 := by nlinarith
            have h24 : 24 ≤ (p ^ f) ^ 2 - 1 := by omega
            have h120 : 120 ≤ p ^ f * ((p ^ f) ^ 2 - 1) := by nlinarith
            omega
          have heq := Nat.mul_div_cancel' h2dvd; nlinarith
        have hS_cent : Subgroup.centralizer (toPGL.range : Set (PGL(2, K))) = ⊥ := by
          rw [eq_bot_iff]; intro x hx; obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
          apply Subgroup.mem_bot.mpr; apply (QuotientGroup.eq_one_iff A).mpr
          have h2ne : (2 : K) ≠ 0 := fun h0 => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)))
          have hcomm_u : ∀ B : SL(2, K), B.1 0 0 + B.1 1 1 = 2 → A.1 * B.1 = B.1 * A.1 := fun B htr => by
            have hq : QuotientGroup.mk (s := Subgroup.center (GL (Fin 2) K)) (A * Matrix.SpecialLinearGroup.toGL B * A⁻¹ * (Matrix.SpecialLinearGroup.toGL B)⁻¹) = 1 := by
              rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv]
              let a : PGL(2, K) := QuotientGroup.mk A
              let b : PGL(2, K) := QuotientGroup.mk (Matrix.SpecialLinearGroup.toGL B)
              have hc' : b * a = a * b := (Subgroup.mem_centralizer_iff.mp hx) b ⟨QuotientGroup.mk B, rfl⟩
              change a * b * a⁻¹ * b⁻¹ = 1
              calc a * b * a⁻¹ * b⁻¹ = (b * a) * a⁻¹ * b⁻¹ := by rw [← hc']
                _ = 1 := by group
            obtain ⟨c, hc'⟩ := gl2_center_eq_scalar _ ((QuotientGroup.eq_one_iff _).mp hq)
            have hM : A.1 * B.1 * A.inv = (c : K) • B.1 := by
              have h1 := congr_arg Units.val (eq_mul_of_mul_inv_eq hc')
              ext i j; have h2 := congr_fun (congr_fun h1 i) j
              fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two] using h2
            have htr_eq : Matrix.trace (A.1 * B.1 * A.inv) = Matrix.trace B.1 := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, A.inv_val, Matrix.one_mul]
            have htr_R : Matrix.trace ((c : K) • B.1) = (c : K) * Matrix.trace B.1 := by simp [Matrix.trace, Fin.sum_univ_two]; ring
            have htr2 : Matrix.trace B.1 = 2 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
            rw [hM, htr_R, htr2] at htr_eq; have hc1 : (c : K) = 1 := mul_right_cancel₀ h2ne (by simpa using htr_eq)
            rw [hc1, one_smul] at hM; calc A.1 * B.1 = (A.1 * B.1 * A.inv) * A.1 := by rw [Matrix.mul_assoc, A.inv_val, Matrix.mul_one]
              _ = B.1 * A.1 := by rw [hM]
          have hE01 := hcomm_u ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two]; simp⟩ (by norm_num)
          have hE10 := hcomm_u ⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩ (by norm_num)
          have h10 : A.1 1 0 = 0 := by have := congr_fun (congr_fun hE01 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
          have h01 : A.1 0 1 = 0 := by have := congr_fun (congr_fun hE10 1) 1; simp [Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
          have h00_11 : A.1 0 0 = A.1 1 1 := by have := congr_fun (congr_fun hE01 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_two, h10] at this; linear_combination this
          rw [Subgroup.mem_center_iff]; intro B; apply Units.ext; ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h01, h00_11] <;> ring
        have hRadPGL : solvableRadical (PGL(2, K)) = ⊥ := solvableRadical_eq_bot_of_isAlmostSimple
          ⟨toPGL.range, Subgroup.normal_of_index_eq_two hidx2, eS.isSimpleGroup_iff.mp (hATLAS.2.2.2.2.2.2 p f hf (by omega)).1,
           fun h => (hATLAS.2.2.2.2.2.2 p f hf (by omega)).2 (Group.isSolvable_of_surjective (f := eS.symm.toMonoidHom) eS.symm.surjective), hS_cent⟩
        have h1 := solvableRadical_map_mulEquiv e; rw [hRadPGL] at h1
        rw [eq_bot_iff]; intro g hg
        exact Subgroup.mem_bot.mpr (e.injective ((Subgroup.mem_bot.mp (h1 ▸ ⟨g, hg, rfl⟩)).trans (map_one e).symm))
      | psl2_2r_semidirect r hr hr5 =>
        -- Compare Abelianization: |Ab(PSL2FieldExt r)| = r ≥ 5, whereas |Ab(SL_2(p))| = 1, |Ab(2^- PGL_2(p))| = 2, |Ab(F11SqSL2_5)| = 1?
        -- Even simpler: |PSL2FieldExt r| = r * 2^r * (4^r - 1) ≥ 163680; wait, compare |Abelianization G| = r ≥ 5!
        -- Wait: for b in class 2, check Abelianization (SL_2(p): 1; TwoMinusPGL2 p: 2; F11SqSL2_5: order 14520 < 163680)!
        have hab_r : Nat.card (Abelianization G) = r := class1_abelianization_card hATLAS ha rfl
        cases b with
        | sl2_prime p hp hp5 =>
          haveI : Fact p.Prime := ⟨hp⟩; rcases hb with ⟨e⟩
          have h1 : _root_.commutator G = ⊤ := by
            have hmap : (_root_.commutator G).map e.toMonoidHom = _root_.commutator (SL(2, ZMod p)) := by
              change Subgroup.map e.toMonoidHom ⁅(⊤ : Subgroup G), ⊤⁆ = ⁅(⊤ : Subgroup (SL(2, ZMod p))), ⊤⁆
              rw [Subgroup.map_commutator]; congr 1 <;> exact Subgroup.map_top_of_surjective _ e.surjective
            rw [sl2_prime_perfect p hp5] at hmap
            rw [eq_top_iff]; intro g _
            rcases (hmap.symm ▸ Subgroup.mem_top (e g)) with ⟨g', hg', hgg⟩
            exact e.injective hgg ▸ hg'
          have hab1 : Nat.card (Abelianization G) = 1 := by
            change Nat.card (G ⧸ _root_.commutator G) = 1; rw [h1]
            exact (Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => by
              obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
              rw [QuotientGroup.eq]; trivial⟩, ⟨1⟩⟩)
          omega
        | two_minus_pgl2_prime p hp hp5 =>
          -- TwoMinusPGL2 p has Sol = Z (order 2) and quotient PGL(2, ZMod p) with Abelianization of order 2!
          -- Wait: since SL(2, ZMod p) is perfect and has index 2 in TwoMinusPGL2 p, |Ab(TwoMinusPGL2 p)| = 2!
          -- Even simpler: in TwoMinusPGL2 p, let S2 := ker (TwoMinusPGL2 p →* PGL(2, ZMod p) ⧸ PSL(2, ZMod p)):
          -- wait, we know SL(2, ZMod p) ≤ TwoMinusPGL2 p (index 2!) and SL(2, ZMod p) is perfect, so [TwoMinusPGL2 p, TwoMinusPGL2 p] ≥ SL(2, ZMod p),
          -- hence |Ab(TwoMinusPGL2 p)| ≤ 2 < 5 ≤ r!
          haveI : Fact p.Prime := ⟨hp⟩; rcases hb with ⟨e⟩
          -- Embed SL(2, ZMod p) into TwoMinusPGL2 p via algebraMap (ZMod p) (GaloisField p 2)!
          let emb : SL(2, ZMod p) →* TwoMinusPGL2 p :=
            { toFun := fun A => ⟨A.map (algebraMap (ZMod p) (GaloisField p 2)),
                ⟨Matrix.SpecialLinearGroup.toGL A, Subgroup.mem_top _, by
                  change QuotientGroup.mk _ = QuotientGroup.mk _; congr 1; apply Units.ext; rfl⟩⟩
              map_one' := Subtype.ext (Subtype.ext (by ext i j; simp [Matrix.one_apply]))
              map_mul' := fun A B => Subtype.ext (Subtype.ext (by
                change (A.1 * B.1).map _ = A.1.map _ * B.1.map _; exact Matrix.map_mul)) }
          have hemb_inj : Function.Injective emb := fun A B h => Subtype.ext (by
            ext i j; apply (algebraMap (ZMod p) (GaloisField p 2)).injective
            exact congr_fun (congr_fun (congr_arg (fun z : TwoMinusPGL2 p => z.1.1) h) i) j)
          have hle_comm : emb.range ≤ _root_.commutator (TwoMinusPGL2 p) := by
            have hmap : (_root_.commutator (SL(2, ZMod p))).map emb ≤ _root_.commutator (TwoMinusPGL2 p) := by
              change Subgroup.map emb ⁅(⊤ : Subgroup (SL(2, ZMod p))), ⊤⁆ ≤ ⁅(⊤ : Subgroup (TwoMinusPGL2 p)), ⊤⁆
              rw [Subgroup.map_commutator]; exact Subgroup.commutator_mono le_top le_top
            rw [sl2_prime_perfect p hp5, Subgroup.map_top] at hmap; exact hmap
          have hidx_le2 : (_root_.commutator (TwoMinusPGL2 p)).index ≤ 2 := by
            have h1 : (_root_.commutator (TwoMinusPGL2 p)).index ≤ emb.range.index :=
              Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (Subgroup.index_dvd_of_le hle_comm)
            have hmul := Subgroup.card_mul_index emb.range
            let eR := MulEquiv.ofBijective emb.rangeRestrict ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), emb.rangeRestrict_surjective⟩
            have h2m : Nat.card (TwoMinusPGL2 p) = 2 * (p * (p ^ 2 - 1)) := card_eq_tagCard hATLAS (t := .two_minus_pgl2_prime p hp hp5) ⟨MulEquiv.refl _⟩
            rw [← Nat.card_congr eR.toEquiv, card_SL2_zmod p, h2m] at hmul
            have hpos : 0 < p * (p ^ 2 - 1) := by
              have hp2 : 25 ≤ p ^ 2 := by nlinarith
              have h24 : 24 ≤ p ^ 2 - 1 := by omega
              nlinarith
            have hidx2 : emb.range.index = 2 := by nlinarith
            omega
          have hab_le2 : Nat.card (Abelianization G) ≤ 2 := by
            have hcard_ab : Nat.card (Abelianization G) = Nat.card (Abelianization (TwoMinusPGL2 p)) :=
              Nat.card_congr
                { toFun := Abelianization.map e.toMonoidHom
                  invFun := Abelianization.map e.symm.toMonoidHom
                  left_inv := fun x => by
                    induction x using QuotientGroup.induction_on with
                    | H a => change QuotientGroup.mk (e.symm (e a)) = QuotientGroup.mk a; rw [e.symm_apply_apply]
                  right_inv := fun x => by
                    induction x using QuotientGroup.induction_on with
                    | H b => change QuotientGroup.mk (e (e.symm b)) = QuotientGroup.mk b; rw [e.apply_symm_apply] }
            rw [hcard_ab]
            change Nat.card (TwoMinusPGL2 p ⧸ _root_.commutator (TwoMinusPGL2 p)) ≤ 2
            rwa [← Subgroup.index_eq_card]
          omega
        | f11sq_sl2_5 =>
          simp only [tagCard] at hcard_ab
          have hge32 : 32 ≤ 2 ^ r := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) hr5)
          have hsq : 1024 ≤ (2 ^ r) ^ 2 := by nlinarith
          have hsub : 1023 ≤ (2 ^ r) ^ 2 - 1 := by omega
          have hprod : 32 * 1023 ≤ 2 ^ r * ((2 ^ r) ^ 2 - 1) := Nat.mul_le_mul hge32 hsub
          nlinarith
        | _ => simp [tagClass] at hcb
      | _ => simp [tagClass] at hca
    generalize hc1 : tagClass t₁ = c1; generalize hc2 : tagClass t₂ = c2
    fin_cases c1 <;> fin_cases c2
    · rfl
    · exact absurd (hneq_01 h₁ h₂ h33_1 hc1 hc2) id
    · exact absurd (hneq_02 h₁ h₂ h33_1 hc1 hc2) id
    · exact absurd (hneq_01 h₂ h₁ h33_2 hc2 hc1) id
    · rfl
    · exact absurd (hneq_12 h₁ h₂ hc1 hc2) id
    · exact absurd (hneq_02 h₂ h₁ h33_2 hc2 hc1) id
    · exact absurd (hneq_12 h₂ h₁ hc2 hc1) id
    · rfl
  -- Now tagClass t₁ = tagClass t₂: check within each of the 3 classes!
  cases t₁ with
  | psl2_even f₁ hf₁ =>
    cases t₂ with
    | psl2_even f₂ hf₂ =>
      simp only [tagCard] at hcard
      have h2eq : 2 ^ f₁ = 2 ^ f₂ := q_cube_sub_inj (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hf₁))
        (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hf₂)) hcard
      have hf_eq : f₁ = f₂ := Nat.pow_right_injective (by norm_num) h2eq
      subst hf_eq; rfl
    | psl2_odd_prime p₂ hp₂ hp7 =>
      exfalso; haveI : Fact p₂.Prime := ⟨hp₂⟩
      rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
      have hchar2 : (2 : ZMod p₂) ≠ 0 := fun h0 => (by omega : p₂ ≠ 2) ((Nat.prime_dvd_prime_iff_eq hp₂ Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p₂).mp h0))
      exact psl2_even_not_iso_odd hf₁ hchar2 (by rw [Nat.card_zmod]; exact hp7) ⟨e₁.symm.trans e₂⟩
    | psl2_odd_sq p₂ hp₂ hp3 =>
      exfalso; haveI : Fact p₂.Prime := ⟨hp₂⟩
      rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
      have hchar2 : (2 : GaloisField p₂ 2) ≠ 0 := fun h0 => (by omega : p₂ ≠ 2) ((Nat.prime_dvd_prime_iff_eq hp₂ Nat.prime_two).mp ((CharP.cast_eq_zero_iff (GaloisField p₂ 2) p₂ 2).mp (by simpa using h0)))
      exact psl2_even_not_iso_odd hf₁ hchar2 (by rw [GaloisField.card p₂ 2 (by norm_num)]; nlinarith) ⟨e₁.symm.trans e₂⟩
    | psl3_3 => exact absurd (h5616_only _ hcard) (by simp)
    | m11 =>
      simp only [tagCard] at hcard
      have hlt : f₁ < 5 := by by_contra hge; push Not at hge; have h32 : 32 ≤ 2 ^ f₁ := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) hge); have hsq : 1024 ≤ (2 ^ f₁) ^ 2 := (by nlinarith); have hsub : 1023 ≤ (2 ^ f₁) ^ 2 - 1 := (by omega); nlinarith
      interval_cases f₁ <;> norm_num at hcard
    | j1 =>
      simp only [tagCard] at hcard
      have hlt : f₁ < 6 := by by_contra hge; push Not at hge; have h64 : 64 ≤ 2 ^ f₁ := le_trans (by norm_num : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) hge); have hsq : 4096 ≤ (2 ^ f₁) ^ 2 := (by nlinarith); have hsub : 4095 ≤ (2 ^ f₁) ^ 2 - 1 := (by omega); nlinarith
      interval_cases f₁ <;> norm_num at hcard
    | _ => simp [tagClass] at hclass
  | psl2_odd_prime p₁ hp₁ hp7₁ =>
    cases t₂ with
    | psl2_even f₂ hf₂ =>
      exfalso; haveI : Fact p₁.Prime := ⟨hp₁⟩
      rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
      have hchar2 : (2 : ZMod p₁) ≠ 0 := fun h0 => (by omega : p₁ ≠ 2) ((Nat.prime_dvd_prime_iff_eq hp₁ Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p₁).mp h0))
      exact psl2_even_not_iso_odd hf₂ hchar2 (by rw [Nat.card_zmod]; exact hp7₁) ⟨e₂.symm.trans e₁⟩
    | psl2_odd_prime p₂ hp₂ hp7₂ =>
      simp only [tagCard] at hcard
      have h2₁ : 2 ∣ p₁ * (p₁ ^ 2 - 1) := by obtain ⟨k, hk⟩ := hp₁.odd_of_ne_two (by omega); exact dvd_mul_of_dvd_right ⟨2 * k * (k + 1), by rw [hk]; ring_nf; omega⟩ _
      have h2₂ : 2 ∣ p₂ * (p₂ ^ 2 - 1) := by obtain ⟨k, hk⟩ := hp₂.odd_of_ne_two (by omega); exact dvd_mul_of_dvd_right ⟨2 * k * (k + 1), by rw [hk]; ring_nf; omega⟩ _
      have heq : p₁ * (p₁ ^ 2 - 1) = p₂ * (p₂ ^ 2 - 1) := by
        have := congr_arg (2 * ·) hcard; rwa [Nat.mul_div_cancel' h2₁, Nat.mul_div_cancel' h2₂] at this
      have hp_eq : p₁ = p₂ := q_cube_sub_inj (by omega) (by omega) heq
      subst hp_eq; rfl
    | psl2_odd_sq p₂ hp₂ hp3₂ =>
      exfalso; simp only [tagCard] at hcard
      have h2₁ : 2 ∣ p₁ * (p₁ ^ 2 - 1) := by obtain ⟨k, hk⟩ := hp₁.odd_of_ne_two (by omega); exact dvd_mul_of_dvd_right ⟨2 * k * (k + 1), by rw [hk]; ring_nf; omega⟩ _
      have h2₂ : 2 ∣ p₂ ^ 2 * ((p₂ ^ 2) ^ 2 - 1) := by obtain ⟨k, hk⟩ := (hp₂.odd_of_ne_two (by omega)).pow (n := 2); exact dvd_mul_of_dvd_right ⟨2 * k * (k + 1), by rw [hk]; ring_nf; omega⟩ _
      have heq : p₁ * (p₁ ^ 2 - 1) = p₂ ^ 2 * ((p₂ ^ 2) ^ 2 - 1) := by
        have := congr_arg (2 * ·) hcard; rwa [Nat.mul_div_cancel' h2₁, Nat.mul_div_cancel' h2₂] at this
      have hpeq : p₁ = p₂ ^ 2 := q_cube_sub_inj (by omega) (by nlinarith) heq
      have hd : p₂ ∣ p₁ := hpeq ▸ dvd_pow_self p₂ two_ne_zero
      have hp12 : p₂ = p₁ := (Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp hd
      nlinarith
    | psl3_3 => exact absurd (h5616_only _ hcard) (by simp)
    | m11 =>
      simp only [tagCard] at hcard
      have hlt : p₁ < 27 := by by_contra hge; push Not at hge; have hsq : 729 ≤ p₁ ^ 2 := (by nlinarith); have hsub : 728 ≤ p₁ ^ 2 - 1 := (by omega); have hpr : 19656 ≤ p₁ * (p₁ ^ 2 - 1) := (by nlinarith); omega
      interval_cases p₁ <;> norm_num at hcard
    | j1 =>
      simp only [tagCard] at hcard
      have hlt : p₁ < 72 := by by_contra hge; push Not at hge; have hsq : 5184 ≤ p₁ ^ 2 := (by nlinarith); have hsub : 5183 ≤ p₁ ^ 2 - 1 := (by omega); have hpr : 373176 ≤ p₁ * (p₁ ^ 2 - 1) := (by nlinarith); omega
      interval_cases p₁ <;> norm_num at hcard
    | _ => simp [tagClass] at hclass
  | psl2_odd_sq p₁ hp₁ hp3₁ =>
    cases t₂ with
    | psl2_even f₂ hf₂ =>
      exfalso; haveI : Fact p₁.Prime := ⟨hp₁⟩
      rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
      have hchar2 : (2 : GaloisField p₁ 2) ≠ 0 := fun h0 => (by omega : p₁ ≠ 2) ((Nat.prime_dvd_prime_iff_eq hp₁ Nat.prime_two).mp ((CharP.cast_eq_zero_iff (GaloisField p₁ 2) p₁ 2).mp (by simpa using h0)))
      exact psl2_even_not_iso_odd hf₂ hchar2 (by rw [GaloisField.card p₁ 2 (by norm_num)]; nlinarith) ⟨e₂.symm.trans e₁⟩
    | psl2_odd_prime p₂ hp₂ hp7₂ =>
      exfalso; simp only [tagCard] at hcard
      have h2₁ : 2 ∣ p₁ ^ 2 * ((p₁ ^ 2) ^ 2 - 1) := by obtain ⟨k, hk⟩ := (hp₁.odd_of_ne_two (by omega)).pow (n := 2); exact dvd_mul_of_dvd_right ⟨2 * k * (k + 1), by rw [hk]; ring_nf; omega⟩ _
      have h2₂ : 2 ∣ p₂ * (p₂ ^ 2 - 1) := by obtain ⟨k, hk⟩ := hp₂.odd_of_ne_two (by omega); exact dvd_mul_of_dvd_right ⟨2 * k * (k + 1), by rw [hk]; ring_nf; omega⟩ _
      have heq : p₁ ^ 2 * ((p₁ ^ 2) ^ 2 - 1) = p₂ * (p₂ ^ 2 - 1) := by
        have := congr_arg (2 * ·) hcard; rwa [Nat.mul_div_cancel' h2₁, Nat.mul_div_cancel' h2₂] at this
      have hpeq : p₁ ^ 2 = p₂ := q_cube_sub_inj (by nlinarith) (by omega) heq
      have hd : p₁ ∣ p₂ := hpeq ▸ dvd_pow_self p₁ two_ne_zero
      have hp12 : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hd
      nlinarith
    | psl2_odd_sq p₂ hp₂ hp3₂ =>
      simp only [tagCard] at hcard
      have h2₁ : 2 ∣ p₁ ^ 2 * ((p₁ ^ 2) ^ 2 - 1) := by obtain ⟨k, hk⟩ := (hp₁.odd_of_ne_two (by omega)).pow (n := 2); exact dvd_mul_of_dvd_right ⟨2 * k * (k + 1), by rw [hk]; ring_nf; omega⟩ _
      have h2₂ : 2 ∣ p₂ ^ 2 * ((p₂ ^ 2) ^ 2 - 1) := by obtain ⟨k, hk⟩ := (hp₂.odd_of_ne_two (by omega)).pow (n := 2); exact dvd_mul_of_dvd_right ⟨2 * k * (k + 1), by rw [hk]; ring_nf; omega⟩ _
      have heq : p₁ ^ 2 * ((p₁ ^ 2) ^ 2 - 1) = p₂ ^ 2 * ((p₂ ^ 2) ^ 2 - 1) := by
        have := congr_arg (2 * ·) hcard; rwa [Nat.mul_div_cancel' h2₁, Nat.mul_div_cancel' h2₂] at this
      have hsq : p₁ ^ 2 = p₂ ^ 2 := q_cube_sub_inj (by nlinarith) (by nlinarith) heq
      have hp_eq : p₁ = p₂ := (prime_pow_eq_iff hp₁ hp₂ (by norm_num) (by norm_num) hsq).1
      subst hp_eq; rfl
    | psl3_3 => exact absurd (h5616_only _ hcard) (by simp)
    | m11 =>
      simp only [tagCard] at hcard
      have hlt : p₁ < 6 := by by_contra hge; push Not at hge; have hsq : 36 ≤ p₁ ^ 2 := (by nlinarith); have hq4 : 1296 ≤ (p₁ ^ 2) ^ 2 := (by nlinarith); have hsub : 1295 ≤ (p₁ ^ 2) ^ 2 - 1 := (by omega); have hpr : 46620 ≤ p₁ ^ 2 * ((p₁ ^ 2) ^ 2 - 1) := (by nlinarith); omega
      interval_cases p₁ <;> norm_num at hcard
    | j1 =>
      simp only [tagCard] at hcard
      have hlt : p₁ < 10 := by by_contra hge; push Not at hge; have hsq : 100 ≤ p₁ ^ 2 := (by nlinarith); have hq4 : 10000 ≤ (p₁ ^ 2) ^ 2 := (by nlinarith); have hsub : 9999 ≤ (p₁ ^ 2) ^ 2 - 1 := (by omega); have hpr : 999900 ≤ p₁ ^ 2 * ((p₁ ^ 2) ^ 2 - 1) := (by nlinarith); omega
      interval_cases p₁ <;> norm_num at hcard
    | _ => simp [tagClass] at hclass
  | psl3_3 => exact (h5616_only t₂ hcard.symm).symm
  | m11 =>
    cases t₂ with
    | m11 => rfl
    | j1 => norm_num [tagCard] at hcard
    | psl3_3 => norm_num [tagCard] at hcard
    | psl2_even f₂ hf₂ =>
      simp only [tagCard] at hcard
      have hlt : f₂ < 5 := by by_contra hge; push Not at hge; have h32 : 32 ≤ 2 ^ f₂ := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) hge); have hsq : 1024 ≤ (2 ^ f₂) ^ 2 := (by nlinarith); have hsub : 1023 ≤ (2 ^ f₂) ^ 2 - 1 := (by omega); nlinarith
      interval_cases f₂ <;> norm_num at hcard
    | psl2_odd_prime p₂ hp₂ hp7₂ =>
      simp only [tagCard] at hcard
      have hlt : p₂ < 27 := by by_contra hge; push Not at hge; have hsq : 729 ≤ p₂ ^ 2 := (by nlinarith); have hsub : 728 ≤ p₂ ^ 2 - 1 := (by omega); have hpr : 19656 ≤ p₂ * (p₂ ^ 2 - 1) := (by nlinarith); omega
      interval_cases p₂ <;> norm_num at hcard
    | psl2_odd_sq p₂ hp₂ hp3₂ =>
      simp only [tagCard] at hcard
      have hlt : p₂ < 6 := by by_contra hge; push Not at hge; have hsq : 36 ≤ p₂ ^ 2 := (by nlinarith); have hq4 : 1296 ≤ (p₂ ^ 2) ^ 2 := (by nlinarith); have hsub : 1295 ≤ (p₂ ^ 2) ^ 2 - 1 := (by omega); have hpr : 46620 ≤ p₂ ^ 2 * ((p₂ ^ 2) ^ 2 - 1) := (by nlinarith); omega
      interval_cases p₂ <;> norm_num at hcard
    | _ => simp [tagClass] at hclass
  | j1 =>
    cases t₂ with
    | j1 => rfl
    | m11 => norm_num [tagCard] at hcard
    | psl3_3 => norm_num [tagCard] at hcard
    | psl2_even f₂ hf₂ =>
      simp only [tagCard] at hcard
      have hlt : f₂ < 6 := by by_contra hge; push Not at hge; have h64 : 64 ≤ 2 ^ f₂ := le_trans (by norm_num : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) hge); have hsq : 4096 ≤ (2 ^ f₂) ^ 2 := (by nlinarith); have hsub : 4095 ≤ (2 ^ f₂) ^ 2 - 1 := (by omega); nlinarith
      interval_cases f₂ <;> norm_num at hcard
    | psl2_odd_prime p₂ hp₂ hp7₂ =>
      simp only [tagCard] at hcard
      have hlt : p₂ < 72 := by by_contra hge; push Not at hge; have hsq : 5184 ≤ p₂ ^ 2 := (by nlinarith); have hsub : 5183 ≤ p₂ ^ 2 - 1 := (by omega); have hpr : 373176 ≤ p₂ * (p₂ ^ 2 - 1) := (by nlinarith); omega
      interval_cases p₂ <;> norm_num at hcard
    | psl2_odd_sq p₂ hp₂ hp3₂ =>
      simp only [tagCard] at hcard
      have hlt : p₂ < 10 := by by_contra hge; push Not at hge; have hsq : 100 ≤ p₂ ^ 2 := (by nlinarith); have hq4 : 10000 ≤ (p₂ ^ 2) ^ 2 := (by nlinarith); have hsub : 9999 ≤ (p₂ ^ 2) ^ 2 - 1 := (by omega); have hpr : 999900 ≤ p₂ ^ 2 * ((p₂ ^ 2) ^ 2 - 1) := (by nlinarith); omega
      interval_cases p₂ <;> norm_num at hcard
    | _ => simp [tagClass] at hclass
  | pgl2_odd p₁ f₁ hp₁ hodd₁ hf₁ hq5₁ =>
    cases t₂ with
    | pgl2_odd p₂ f₂ hp₂ hodd₂ hf₂ hq5₂ =>
      simp only [tagCard] at hcard
      have hqeq : p₁ ^ f₁ = p₂ ^ f₂ := q_cube_sub_inj (by omega) (by omega) hcard
      obtain ⟨rfl, rfl⟩ := prime_pow_eq_iff hp₁ hp₂ hf₁ hf₂ hqeq
      rfl
    | m10 =>
      exfalso; simp only [tagCard] at hcard
      have hq9 : p₁ ^ f₁ = 9 := q_cube_sub_inj (by omega) (by norm_num) hcard
      obtain ⟨rfl, rfl⟩ := prime_pow_eq_iff hp₁ (by decide : Nat.Prime 3) hf₁ (by norm_num : 1 ≤ 2) (hq9 : p₁ ^ f₁ = 3 ^ 2)
      rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
      exact m10_not_mulEquiv_pgl2_9 hATLAS ⟨e₂.symm.trans e₁⟩
    | psl2_2r_semidirect r₂ hr₂ hr5₂ =>
      have ha1 : Nat.card (Abelianization G) = 2 := class1_abelianization_card hATLAS h₁ rfl
      have ha2 : Nat.card (Abelianization G) = r₂ := class1_abelianization_card hATLAS h₂ rfl
      omega
    | _ => simp [tagClass] at hclass
  | m10 =>
    cases t₂ with
    | m10 => rfl
    | pgl2_odd p₂ f₂ hp₂ hodd₂ hf₂ hq5₂ =>
      exfalso; simp only [tagCard] at hcard
      have hq9 : p₂ ^ f₂ = 9 := q_cube_sub_inj (by omega) (by norm_num) hcard.symm
      obtain ⟨rfl, rfl⟩ := prime_pow_eq_iff hp₂ (by decide : Nat.Prime 3) hf₂ (by norm_num : 1 ≤ 2) (hq9 : p₂ ^ f₂ = 3 ^ 2)
      rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
      exact m10_not_mulEquiv_pgl2_9 hATLAS ⟨e₁.symm.trans e₂⟩
    | psl2_2r_semidirect r₂ hr₂ hr5₂ =>
      have ha1 : Nat.card (Abelianization G) = 2 := class1_abelianization_card hATLAS h₁ rfl
      have ha2 : Nat.card (Abelianization G) = r₂ := class1_abelianization_card hATLAS h₂ rfl
      omega
    | _ => simp [tagClass] at hclass
  | psl2_2r_semidirect r₁ hr₁ hr5₁ =>
    cases t₂ with
    | psl2_2r_semidirect r₂ hr₂ hr5₂ =>
      have ha1 : Nat.card (Abelianization G) = r₁ := class1_abelianization_card hATLAS h₁ rfl
      have ha2 : Nat.card (Abelianization G) = r₂ := class1_abelianization_card hATLAS h₂ rfl
      have hr_eq : r₁ = r₂ := ha1.symm.trans ha2
      subst hr_eq; rfl
    | pgl2_odd _ _ _ _ _ _ =>
      have ha1 : Nat.card (Abelianization G) = r₁ := class1_abelianization_card hATLAS h₁ rfl
      have ha2 : Nat.card (Abelianization G) = 2 := class1_abelianization_card hATLAS h₂ rfl
      omega
    | m10 =>
      have ha1 : Nat.card (Abelianization G) = r₁ := class1_abelianization_card hATLAS h₁ rfl
      have ha2 : Nat.card (Abelianization G) = 2 := class1_abelianization_card hATLAS h₂ rfl
      omega
    | _ => simp [tagClass] at hclass
  | sl2_prime p₁ hp₁ hp5₁ =>
    cases t₂ with
    | sl2_prime p₂ hp₂ hp5₂ =>
      simp only [tagCard] at hcard
      have hp_eq : p₁ = p₂ := q_cube_sub_inj (by omega) (by omega) hcard
      subst hp_eq; rfl
    | two_minus_pgl2_prime p₂ hp₂ hp5₂ =>
      exfalso; haveI : Fact p₁.Prime := ⟨hp₁⟩; haveI : Fact p₂.Prime := ⟨hp₂⟩
      rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
      let e := e₁.symm.trans e₂
      have hmap : (_root_.commutator (SL(2, ZMod p₁))).map e.toMonoidHom = _root_.commutator (TwoMinusPGL2 p₂) := by
        change Subgroup.map e.toMonoidHom ⁅(⊤ : Subgroup (SL(2, ZMod p₁))), ⊤⁆ = ⁅(⊤ : Subgroup (TwoMinusPGL2 p₂)), ⊤⁆
        rw [Subgroup.map_commutator]; congr 1 <;> exact Subgroup.map_top_of_surjective _ e.surjective
      rw [sl2_prime_perfect p₁ hp5₁, Subgroup.map_top_of_surjective _ e.surjective] at hmap
      exact twoMinusPGL2_not_perfect hATLAS p₂ hp5₂ hmap.symm
    | f11sq_sl2_5 =>
      simp only [tagCard] at hcard
      have hlt : p₁ < 26 := by by_contra hge; push Not at hge; have hsq : 676 ≤ p₁ ^ 2 := (by nlinarith); have hsub : 675 ≤ p₁ ^ 2 - 1 := (by omega); nlinarith
      interval_cases p₁ <;> norm_num at hcard
    | _ => simp [tagClass] at hclass
  | two_minus_pgl2_prime p₁ hp₁ hp5₁ =>
    cases t₂ with
    | two_minus_pgl2_prime p₂ hp₂ hp5₂ =>
      simp only [tagCard] at hcard
      have hdiv : p₁ * (p₁ ^ 2 - 1) = p₂ * (p₂ ^ 2 - 1) := by omega
      have hp_eq : p₁ = p₂ := q_cube_sub_inj (by omega) (by omega) hdiv
      subst hp_eq; rfl
    | sl2_prime p₂ hp₂ hp5₂ =>
      exfalso; haveI : Fact p₁.Prime := ⟨hp₁⟩; haveI : Fact p₂.Prime := ⟨hp₂⟩
      rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
      let e := e₂.symm.trans e₁
      have hmap : (_root_.commutator (SL(2, ZMod p₂))).map e.toMonoidHom = _root_.commutator (TwoMinusPGL2 p₁) := by
        change Subgroup.map e.toMonoidHom ⁅(⊤ : Subgroup (SL(2, ZMod p₂))), ⊤⁆ = ⁅(⊤ : Subgroup (TwoMinusPGL2 p₁)), ⊤⁆
        rw [Subgroup.map_commutator]; congr 1 <;> exact Subgroup.map_top_of_surjective _ e.surjective
      rw [sl2_prime_perfect p₂ hp5₂, Subgroup.map_top_of_surjective _ e.surjective] at hmap
      exact twoMinusPGL2_not_perfect hATLAS p₁ hp5₁ hmap.symm
    | f11sq_sl2_5 =>
      simp only [tagCard] at hcard
      have hlt : p₁ < 20 := by by_contra hge; push Not at hge; have hsq : 400 ≤ p₁ ^ 2 := (by nlinarith); have hsub : 399 ≤ p₁ ^ 2 - 1 := (by omega); nlinarith
      interval_cases p₁ <;> norm_num at hcard
    | _ => simp [tagClass] at hclass
  | f11sq_sl2_5 =>
    cases t₂ with
    | f11sq_sl2_5 => rfl
    | sl2_prime p₂ hp₂ hp5₂ =>
      simp only [tagCard] at hcard
      have hlt : p₂ < 26 := by by_contra hge; push Not at hge; have hsq : 676 ≤ p₂ ^ 2 := (by nlinarith); have hsub : 675 ≤ p₂ ^ 2 - 1 := (by omega); nlinarith
      interval_cases p₂ <;> norm_num at hcard
    | two_minus_pgl2_prime p₂ hp₂ hp5₂ =>
      simp only [tagCard] at hcard
      have hlt : p₂ < 20 := by by_contra hge; push Not at hge; have hsq : 400 ≤ p₂ ^ 2 := (by nlinarith); have hsub : 399 ≤ p₂ ^ 2 - 1 := (by omega); nlinarith
      interval_cases p₂ <;> norm_num at hcard
    | _ => simp [tagClass] at hclass

end Rukolaine.Proofs
