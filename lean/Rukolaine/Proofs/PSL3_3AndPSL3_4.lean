/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Defs.SolvableDefs
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.PGroupDichotomy
public import Rukolaine.Proofs.PSL2Classification
public import Rukolaine.Proofs.PSL3Fermat
public import Rukolaine.Proofs.SolvableBaseGroups

/-!
# Section 4 Matrix Proofs: `PSL_3(p)` (`p - 1 = 2^a`), `PSL_3(3)` Sufficiency, and `PSL_3(4)` Exclusion

This module proves (100% CFSG-free):
- `card_SL3_field`: exact cardinality of `SL(3, K)` for every finite field `K`,
- `hasConditionF_PSL3_fermat`: `HasConditionF (PSL(3, ZMod p))` for every odd prime `p` with `p - 1 = 2^a`,
- `hasPropertyR_PSL3_3`: `HasPropertyR (PSL(3, ZMod 3))`,
- `hasConditionF_PSL3_4`: `HasConditionF (PSL(3, GaloisField 2 2))`,
- `not_hasPropertyR_PSL3_4_overgroup`: every almost-simple group `G` with socle `PSL_3(4)` fails `(R)`.
-/

@[expose] public section

noncomputable section

open scoped Classical MatrixGroups

namespace Rukolaine.Proofs

private lemma fin3_cases_s4 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma fin2_cases_s4 (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## Section 1: Exact Cardinality of `SL(3, K)` -/

/-- Exact cardinality of `SL(3, K)` for any finite field `K`:
`|SL(3, K)| = q^3 * (q - 1)^2 * (q + 1) * (q^2 + q + 1)`. -/
private lemma sl3_val_mul_s4 {R : Type*} [CommRing R] (A B : SL(3, R)) : (A * B).1 = A.1 * B.1 := rfl

lemma card_SL3_field (K : Type*) [Field K] [Finite K] :
    Nat.card (SL(3, K)) =
      Nat.card K ^ 3 * (Nat.card K - 1) ^ 2 * (Nat.card K + 1) * (Nat.card K ^ 2 + Nat.card K + 1) := by
  letI : Fintype K := Fintype.ofFinite K
  set q := Nat.card K
  have hq2 : 2 ≤ q := Finite.one_lt_card
  let detHom := Matrix.GeneralLinearGroup.det (n := Fin 3) (R := K)
  have hdet_surj : Function.Surjective detHom := fun c =>
    let c0 : K := c
    let ci : K := (c : K)⁻¹
    have hc1 : c0 * ci = 1 := mul_inv_cancel₀ c.ne_zero
    have hc2 : ci * c0 = 1 := inv_mul_cancel₀ c.ne_zero
    ⟨⟨Matrix.diagonal ![c0, 1, 1], Matrix.diagonal ![ci, 1, 1],
      by ext i j; rcases fin3_cases_s4 i with rfl | rfl | rfl <;> rcases fin3_cases_s4 j with rfl | rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, hc1],
      by ext i j; rcases fin3_cases_s4 i with rfl | rfl | rfl <;> rcases fin3_cases_s4 j with rfl | rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, hc2]⟩,
     Units.ext (by simp [detHom, Matrix.det_diagonal, Fin.prod_univ_three, c0])⟩
  let eSL : SL(3, K) ≃* detHom.ker :=
    { toFun := fun A => ⟨Matrix.SpecialLinearGroup.toGL A, Units.ext A.2⟩
      invFun := fun A => ⟨A.1.1, congr_arg Units.val A.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl)
      map_mul' := fun _ _ => Subtype.ext (Units.ext rfl) }
  have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup detHom.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detHom hdet_surj).toEquiv,
    ← Nat.card_congr eSL.toEquiv, Matrix.card_GL_field] at hm
  simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    ← Nat.card_eq_fintype_card] at hm
  have hKu : Nat.card Kˣ = q - 1 := by rw [Nat.card_units]
  rw [hKu] at hm
  have hpos : 0 < q - 1 := by omega
  have hq_sq : q ≤ q ^ 2 := by nlinarith
  have hq_cb : q ^ 2 ≤ q ^ 3 := by nlinarith
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [← hm]
  have h1 : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by zify [show 1 ≤ q by omega, show 1 ≤ q ^ 3 by omega]; ring
  have h2 : q ^ 3 - q = q * (q - 1) * (q + 1) := by zify [show 1 ≤ q by omega, show q ≤ q ^ 3 by omega]; ring
  have h3 : q ^ 3 - q ^ 2 = q ^ 2 * (q - 1) := by zify [show 1 ≤ q by omega, hq_cb]; ring
  rw [h1, h2, h3]; ring

/-! ## Section 2: `HasConditionF (PSL(3, ZMod p))` for `p - 1 = 2^a` -/

set_option maxHeartbeats 1600000 in
/-- For any odd prime `p` with `p - 1 = 2^a`, `PSL(3, ZMod p)` satisfies Condition `(F)`. -/
theorem hasConditionF_PSL3_fermat (p a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp : p - 1 = 2 ^ a) :
    HasConditionF (PSL(3, ZMod p)) := by
  have hPrime : p.Prime := Fact.out
  obtain ⟨ePSL⟩ := psl3_mulEquiv_sl3_of_fermat p a hp
  suffices hF_SL : HasConditionF (SL(3, ZMod p)) by
    rw [hasConditionF_tfae_proved.1] at hF_SL ⊢
    intro q hq hqd x hx hcop Q
    haveI : Fact q.Prime := ⟨hq⟩
    have hqd' : q ∣ Nat.card (SL(3, ZMod p)) := by rwa [← Nat.card_congr ePSL.toEquiv]
    have hce : ePSL x ≠ 1 := fun h1 => hx (ePSL.injective (h1.trans (map_one ePSL).symm))
    have hcop' : Nat.Coprime (orderOf (ePSL x)) q := by
      have ho : orderOf (ePSL x) = orderOf x := orderOf_injective ePSL.toMonoidHom ePSL.injective x
      rwa [ho]
    let eC : Subgroup.centralizer ({x} : Set (PSL(3, ZMod p))) ≃*
        Subgroup.centralizer ({ePSL x} : Set (SL(3, ZMod p))) :=
      { toFun := fun g => ⟨ePSL g.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
          rw [Set.mem_singleton_iff] at hw; rw [hw]
          rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp g.2 x rfl]⟩
        invFun := fun g => ⟨ePSL.symm g.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
          rw [Set.mem_singleton_iff] at hw; rw [hw]
          apply ePSL.injective; rw [map_mul, map_mul, ePSL.apply_symm_apply]
          exact Subgroup.mem_centralizer_iff.mp g.2 (ePSL x) rfl⟩
        left_inv := fun _ => Subtype.ext (ePSL.symm_apply_apply _)
        right_inv := fun _ => Subtype.ext (ePSL.apply_symm_apply _)
        map_mul' := fun _ _ => Subtype.ext (map_mul ePSL _ _) }
    let Q' : Sylow q (Subgroup.centralizer ({ePSL x} : Set (SL(3, ZMod p)))) :=
      sylowOfCardEqPPart ((Q : Subgroup _).map eC.toMonoidHom)
        (Q.isPGroup'.of_surjective (Q.equivMapOfInjective eC.toMonoidHom eC.injective).toMonoidHom
          (Q.equivMapOfInjective eC.toMonoidHom eC.injective).surjective)
        (by rw [Nat.card_congr (Q.equivMapOfInjective eC.toMonoidHom eC.injective).symm.toEquiv,
              ← Nat.card_congr eC.toEquiv]; exact Q.card_eq_multiplicity)
    haveI : IsCyclic ((Q : Subgroup _).map eC.toMonoidHom) := hF_SL q hq hqd' (ePSL x) hce hcop' Q'
    exact isCyclic_of_surjective (Q.equivMapOfInjective eC.toMonoidHom eC.injective).symm.toMonoidHom
      (Q.equivMapOfInjective eC.toMonoidHom eC.injective).symm.surjective
  -- Prove HasConditionF (SL(3, ZMod p)) via NoForbiddenMixedSubgroup!
  rw [hasConditionF_tfae_proved.2]
  have hchar2 : (2 : ZMod p) ≠ 0 := fun h0 => by
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact hPrime.ne_one h1
    · exact hp2 h2
  have h3_ndvd : ¬ 3 ∣ p - 1 := by
    rw [hp]; intro h3
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3)
  have hcube_eq1 : ∀ c : ZMod p, c ^ 3 = 1 → c = 1 := fun c hc => by
    have hne : c ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide)] at hc; exact zero_ne_one hc
    let u : (ZMod p)ˣ := Units.mk0 c hne
    have hu3 : u ^ 3 = 1 := Units.ext (by simpa [u] using hc)
    have hd1 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    have hd2 : orderOf u ∣ p - 1 := by rw [← ZMod.card_units]; exact orderOf_dvd_card
    have hcop : Nat.Coprime 3 (p - 1) := Nat.prime_three.coprime_iff_not_dvd.mpr h3_ndvd
    exact congr_arg Units.val (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2)))
  -- Key helper: any subgroup E ≤ SL(3, ZMod p) commuting with x (of prime order q) where E is an r-group (r ≠ q) is CYCLIC!
  have hcomm_cyclic : ∀ (q r : ℕ), q.Prime → r.Prime → q ≠ r →
      ∀ (x : SL(3, ZMod p)) (E : Subgroup (SL(3, ZMod p))),
        orderOf x = q → IsPGroup r E → (∀ g ∈ E, g * x = x * g) → IsCyclic E := by
    intro q r hq hr hqr x E hx_ord hEr hcomm
    haveI : Fact q.Prime := ⟨hq⟩
    haveI : Fact r.Prime := ⟨hr⟩
    have hx_ne1 : x ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hx_ord; exact hq.ne_one hx_ord.symm
    have hx_pow : x ^ q = 1 := hx_ord ▸ pow_orderOf_eq_one x
    -- Helper: p ∣ p.choose k for 0 < k < p (elementary via factorial)!
    have hp_dvd_choose : ∀ k : ℕ, k ≠ 0 → k < p → p ∣ p.choose k := fun k hk0 hkp => by
      have hfac := Nat.choose_mul_factorial_mul_factorial hkp.le
      have hdiv : p ∣ k.factorial * (p - k).factorial * p.choose k := by
        rw [show k.factorial * (p - k).factorial * p.choose k = p.choose k * k.factorial * (p - k).factorial by ring, hfac]
        exact hPrime.dvd_factorial.mpr le_rfl
      have hnd1 : ¬ p ∣ k.factorial := fun h => by
        have := hPrime.dvd_factorial.mp h; omega
      have hnd2 : ¬ p ∣ (p - k).factorial := fun h => by
        have := hPrime.dvd_factorial.mp h; omega
      have hnd12 : ¬ p ∣ k.factorial * (p - k).factorial := fun h =>
        (hPrime.dvd_mul.mp h).elim hnd1 hnd2
      exact (hPrime.dvd_mul.mp hdiv).resolve_left hnd12
    -- Helper: if M ∈ Matrix (Fin 3) (Fin 3) (ZMod p) satisfies M^3 = 0, then (1 + M)^p = 1!
    have hnilp_pow : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod p), M ^ 3 = 0 → (1 + M) ^ p = 1 := fun M hM3 => by
      rw [add_comm]
      have hcomm1 : Commute M (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) := Commute.one_right M
      rw [hcomm1.add_pow, Finset.sum_range_succ']
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
      have hrest : ∑ k ∈ Finset.range p, M ^ (k + 1) * (p.choose (k + 1) : Matrix (Fin 3) (Fin 3) (ZMod p)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hklt : k < p := Finset.mem_range.mp hk
        by_cases hk2 : k + 1 < p
        · have hd : p ∣ p.choose (k + 1) := hp_dvd_choose (k + 1) (by omega) hk2
          have h0 : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
          have h0M : (p.choose (k + 1) : Matrix (Fin 3) (Fin 3) (ZMod p)) = 0 := by
            ext i j; simp [Matrix.natCast_apply, h0]
          rw [h0M, mul_zero]
        · have hkeq : k + 1 = p := by omega
          have hp3 : 3 ≤ p := by have := hPrime.two_le; omega
          have hMp : M ^ (k + 1) = 0 := by
            calc M ^ (k + 1) = M ^ (3 + (p - 3)) := congr_arg (M ^ ·) (by omega)
              _ = M ^ 3 * M ^ (p - 3) := pow_add M 3 (p - 3)
              _ = 0 := by rw [hM3, zero_mul]
          rw [hMp, zero_mul]
      rw [hrest, zero_add]
    -- Case split: q = p (unipotent) vs q ≠ p (semisimple)!
    by_cases hqp : q = p
    · -- CASE 1: q = p (so r ≠ p, E is a p'-group, x is unipotent of order p)!
      have hpr : p ≠ r := hqp ▸ hqr
      have hx_pow_p : x ^ p = 1 := hqp ▸ hx_pow
      let N : Matrix (Fin 3) (Fin 3) (ZMod p) := x.1 - 1
      have hN_ne0 : N ≠ 0 := fun h0 => hx_ne1 (Subtype.ext (sub_eq_zero.mp h0))
      -- (1 + N)^p = 1 => N^p = 0 (by Frobenius in char p)!
      have hNp : N ^ p = 0 := by
        have h1 : (1 + N) ^ p = 1 := by
          have : 1 + N = x.1 := by dsimp only [N]; abel
          rw [this]; exact congr_arg Subtype.val hx_pow_p
        have hcomm1 : Commute (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) N := Commute.one_left N
        have hbin : (1 + N) ^ p = 1 + N ^ p := by
          rw [hcomm1.add_pow, Finset.sum_range_succ]
          have hlt_sum : ∑ m ∈ Finset.range p, 1 ^ m * N ^ (p - m) * (p.choose m : Matrix (Fin 3) (Fin 3) (ZMod p)) = N ^ p := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro m hm hm0
              have hmlt : m < p := Finset.mem_range.mp hm
              have hd : p ∣ p.choose m := hp_dvd_choose m hm0 hmlt
              have h0 : ((p.choose m : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
              have h0M : (p.choose m : Matrix (Fin 3) (Fin 3) (ZMod p)) = 0 := by
                ext i j; simp [Matrix.natCast_apply, h0]
              rw [h0M, mul_zero]
            · intro h; exact absurd (Finset.mem_range.mpr hPrime.pos) h
          rw [hlt_sum]; simp [add_comm]
        rw [hbin] at h1
        calc N ^ p = (1 + N ^ p) - 1 := by abel
          _ = 1 - 1 := by rw [h1]
          _ = 0 := sub_self 1
      -- Any nilpotent 3×3 matrix over a field satisfies N^3 = 0!
      have hN3 : N ^ 3 = 0 := by
        -- N.charpoly divides X^p (actually every root of charpoly is 0, or via ker chain 0 < ker N <= ker N^2 <= ker N^3)!
        have hdim_inc : ∀ k : ℕ, LinearMap.ker (Matrix.toLin' (N ^ k)) ≤ LinearMap.ker (Matrix.toLin' (N ^ (k + 1))) := fun k v hv => by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
          rw [pow_succ', ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
        have hstab : ∀ k : ℕ, LinearMap.ker (Matrix.toLin' (N ^ k)) = LinearMap.ker (Matrix.toLin' (N ^ (k + 1))) →
            ∀ j : ℕ, LinearMap.ker (Matrix.toLin' (N ^ (k + j))) = LinearMap.ker (Matrix.toLin' (N ^ k)) := fun k heq j => by
          induction j with
          | zero => simp
          | succ j ih =>
            ext v; constructor
            · intro hv
              rw [LinearMap.mem_ker, Matrix.toLin'_apply, show k + (j + 1) = (k + j) + 1 by omega, pow_succ, ← Matrix.mulVec_mulVec] at hv
              have hNv : N.mulVec v ∈ LinearMap.ker (Matrix.toLin' (N ^ (k + j))) := hv
              rw [ih] at hNv
              have hv2 : v ∈ LinearMap.ker (Matrix.toLin' (N ^ (k + 1))) := by
                rw [LinearMap.mem_ker, Matrix.toLin'_apply, pow_succ, ← Matrix.mulVec_mulVec]; exact hNv
              rwa [← heq] at hv2
            · intro hv; rw [← ih] at hv; exact hdim_inc (k + j) hv
        have hker_top : LinearMap.ker (Matrix.toLin' (N ^ p)) = ⊤ := by
          rw [hNp, map_zero, LinearMap.ker_zero]
        have hker3_top : LinearMap.ker (Matrix.toLin' (N ^ 3)) = ⊤ := by
          by_contra hne
          have h0 : Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 0))) = 0 := by
            simp [pow_zero]
          have hle3 : Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 3))) < 3 := by
            have hle := Submodule.finrank_le (LinearMap.ker (Matrix.toLin' (N ^ 3)))
            rw [Module.finrank_fin_fun] at hle
            refine lt_of_le_of_ne hle fun heq => hne (Submodule.eq_top_of_finrank_eq (by rwa [Module.finrank_fin_fun]))
          have h01 : Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 0))) ≤ Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 1))) := Submodule.finrank_mono (hdim_inc 0)
          have h12 : Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 1))) ≤ Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 2))) := Submodule.finrank_mono (hdim_inc 1)
          have h23 : Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 2))) ≤ Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 3))) := Submodule.finrank_mono (hdim_inc 2)
          -- By pigeonhole, one of 0≤1, 1≤2, 2≤3 is an equality!
          have hex_eq : ∃ k ≤ 2, LinearMap.ker (Matrix.toLin' (N ^ k)) = LinearMap.ker (Matrix.toLin' (N ^ (k + 1))) := by
            by_cases e0 : Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 0))) = Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 1)))
            · exact ⟨0, by omega, Submodule.eq_of_le_of_finrank_eq (hdim_inc 0) e0⟩
            · by_cases e1 : Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 1))) = Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 2)))
              · exact ⟨1, by omega, Submodule.eq_of_le_of_finrank_eq (hdim_inc 1) e1⟩
              · exact ⟨2, by omega, Submodule.eq_of_le_of_finrank_eq (hdim_inc 2) (by
                  change Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 2))) =
                    Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' (N ^ 3)))
                  omega)⟩
          rcases hex_eq with ⟨k, hk2, hk_eq⟩
          have hp_ge3 : 3 ≤ p := by have := hPrime.two_le; omega
          have htop_k : LinearMap.ker (Matrix.toLin' (N ^ k)) = ⊤ := by
            have := hstab k hk_eq (p - k); rw [show k + (p - k) = p by omega, hker_top] at this; exact this.symm
          have htop3 : LinearMap.ker (Matrix.toLin' (N ^ 3)) = ⊤ := by
            have := hstab k hk_eq (3 - k); rw [show k + (3 - k) = 3 by omega, htop_k] at this; exact this
          exact hne htop3
        have hlin0 : Matrix.toLin' (N ^ 3) = 0 := LinearMap.ker_eq_top.mp hker3_top
        exact Matrix.toLin'.injective (hlin0.trans (map_zero _).symm)
      -- Split on N^2 ≠ 0 vs N^2 = 0!
      by_cases hN2 : N ^ 2 ≠ 0
      · -- Single Jordan block: every g ∈ E commuting with N is a•I + b•N + c•N^2, det = a^3 = 1 => a = 1 => g^p = 1 => g = 1!
        have hE_triv : Subsingleton E := ⟨fun g₁ g₂ => by
          suffices hall : ∀ g : E, g = 1 by exact (hall g₁).trans (hall g₂).symm
          intro g
          have hex_w : ∃ w : Fin 3 → ZMod p, (N ^ 2).mulVec w ≠ 0 := by
            by_contra hall; push Not at hall; apply hN2
            exact Matrix.toLin'.injective (LinearMap.ext fun w => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec]; exact hall w)
          obtain ⟨w, hw⟩ := hex_w
          -- {w, N w, N^2 w} is linearly independent, hence spans Fin 3 → ZMod p!
          have hli : LinearIndependent (ZMod p) ![w, N.mulVec w, (N ^ 2).mulVec w] := by
            rw [Fintype.linearIndependent_iff]; intro f hf
            have h0 : f 0 • w + f 1 • N.mulVec w + f 2 • (N ^ 2).mulVec w = 0 := by
              simpa [Fin.sum_univ_three, add_assoc] using hf
            have h2 := congr_arg ((N ^ 2).mulVec ·) h0
            have hN2N : N ^ 2 * N = N ^ 3 := (pow_succ N 2).symm
            have hNN2 : N * N ^ 2 = N ^ 3 := (pow_succ' N 2).symm
            have hN2N2 : N ^ 2 * N ^ 2 = N ^ 3 * N := by rw [← pow_add, ← pow_succ]
            rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
              Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hN2N, hN2N2, hN3, Matrix.zero_mul,
              Matrix.zero_mulVec, smul_zero, smul_zero, add_zero, add_zero, Matrix.mulVec_zero] at h2
            have hf0 : f 0 = 0 := (smul_eq_zero.mp h2).resolve_right hw
            rw [hf0, zero_smul, zero_add] at h0
            have h1 := congr_arg (N.mulVec ·) h0
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec, ← sq, hNN2, hN3,
              Matrix.zero_mulVec, smul_zero, add_zero, Matrix.mulVec_zero] at h1
            have hf1 : f 1 = 0 := (smul_eq_zero.mp h1).resolve_right hw
            rw [hf1, zero_smul, zero_add] at h0
            have hf2 : f 2 = 0 := (smul_eq_zero.mp h0).resolve_right hw
            intro i; rcases fin3_cases_s4 i with rfl | rfl | rfl <;> assumption
          let bW := Module.Basis.mk hli
            (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun])).ge
          let c0 := bW.repr (g.1.1.mulVec w) 0
          let c1 := bW.repr (g.1.1.mulVec w) 1
          let c2 := bW.repr (g.1.1.mulVec w) 2
          have hgw : g.1.1.mulVec w = (c0 • (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) + c1 • N + c2 • N ^ 2).mulVec w := by
            have hrep := bW.sum_repr (g.1.1.mulVec w)
            rw [Fin.sum_univ_three] at hrep
            simp only [bW, Module.Basis.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons] at hrep
            rw [← hrep, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
              Matrix.smul_mulVec, Matrix.one_mulVec]
          have hgN : g.1.1 * N = N * g.1.1 := by
            have hc := congr_arg Subtype.val (hcomm g.1 g.2)
            rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hc
            dsimp only [N]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hc]
          have hg_eq : g.1.1 = c0 • 1 + c1 • N + c2 • N ^ 2 := by
            apply Matrix.toLin'.injective; apply bW.ext; intro i
            simp only [bW, Module.Basis.coe_mk, Matrix.toLin'_apply]
            rcases fin3_cases_s4 i with rfl | rfl | rfl
            · exact hgw
            · change g.1.1.mulVec (N.mulVec w) = (c0 • 1 + c1 • N + c2 • N ^ 2).mulVec (N.mulVec w)
              rw [Matrix.mulVec_mulVec, hgN, ← Matrix.mulVec_mulVec, hgw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
              congr 1; simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, sq, mul_assoc]
            · change g.1.1.mulVec ((N ^ 2).mulVec w) = (c0 • 1 + c1 • N + c2 • N ^ 2).mulVec ((N ^ 2).mulVec w)
              have hgN2 : g.1.1 * N ^ 2 = N ^ 2 * g.1.1 := by rw [sq, ← Matrix.mul_assoc, hgN, Matrix.mul_assoc, hgN, ← Matrix.mul_assoc]
              rw [Matrix.mulVec_mulVec, hgN2, ← Matrix.mulVec_mulVec, hgw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
              congr 1; simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, sq, mul_assoc]
          -- Compute det(c0 • 1 + c1 • N + c2 • N^2) = c0^3 via the upper-triangular matrix in basis bW!
          have hc0_cube : c0 ^ 3 = 1 := by
            have hdet1 : (Matrix.toLin' g.1.1).det = 1 := by rw [LinearMap.det_toLin', g.1.2]
            rw [← LinearMap.det_toMatrix bW] at hdet1
            have hmat : LinearMap.toMatrix bW bW (Matrix.toLin' g.1.1) =
                Matrix.of ![![c0, 0, 0], ![c1, c0, 0], ![c2, c1, c0]] := by
              ext i j; rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hg_eq]
              rcases fin3_cases_s4 j with rfl | rfl | rfl
              · have hv : (c0 • (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) + c1 • N + c2 • N ^ 2).mulVec (bW 0) =
                    c0 • bW 0 + c1 • bW 1 + c2 • bW 2 := by
                  simp [bW, Matrix.add_mulVec, Matrix.smul_mulVec]
                rw [hv, map_add, map_add, map_smul, map_smul, map_smul, bW.repr_self, bW.repr_self, bW.repr_self]
                rcases fin3_cases_s4 i with rfl | rfl | rfl <;> simp
              · have hv : (c0 • (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) + c1 • N + c2 • N ^ 2).mulVec (bW 1) =
                    c0 • bW 1 + c1 • bW 2 := by
                  have hb1 : bW 1 = N.mulVec w := by simp [bW]
                  have hb2 : bW 2 = (N ^ 2).mulVec w := by simp [bW]
                  have hN2N : N ^ 2 * N = N ^ 3 := (pow_succ N 2).symm
                  rw [hb1, hb2, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
                    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                    ← sq, hN2N, hN3, Matrix.zero_mulVec, smul_zero, add_zero]
                rw [hv, map_add, map_smul, map_smul, bW.repr_self, bW.repr_self]
                rcases fin3_cases_s4 i with rfl | rfl | rfl <;> simp
              · have hv : (c0 • (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) + c1 • N + c2 • N ^ 2).mulVec (bW 2) =
                    c0 • bW 2 := by
                  have hb2 : bW 2 = (N ^ 2).mulVec w := by simp [bW]
                  have hNN2 : N * N ^ 2 = N ^ 3 := (pow_succ' N 2).symm
                  have hN2N2 : N ^ 2 * N ^ 2 = N ^ 3 * N := by rw [← pow_add, ← pow_succ]
                  rw [hb2, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
                    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                    hNN2, hN2N2, hN3, Matrix.zero_mul, Matrix.zero_mulVec, smul_zero, smul_zero, add_zero, add_zero]
                rw [hv, map_smul, bW.repr_self]
                rcases fin3_cases_s4 i with rfl | rfl | rfl <;> simp
            rw [hmat, Matrix.det_fin_three] at hdet1
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, sub_zero, add_zero] at hdet1
            linear_combination hdet1
          have hc0 : c0 = 1 := hcube_eq1 c0 hc0_cube
          have hM3 : (c1 • N + c2 • N ^ 2) ^ 3 = 0 := by
            have hN2N : N ^ 2 * N = N ^ 3 := (pow_succ N 2).symm
            have hNN2 : N * N ^ 2 = N ^ 3 := (pow_succ' N 2).symm
            have hN2N2 : N ^ 2 * N ^ 2 = N ^ 3 * N := by rw [← pow_add, ← pow_succ]
            have hsq : (c1 • N + c2 • N ^ 2) ^ 2 = (c1 ^ 2) • N ^ 2 := by
              rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
                smul_smul, smul_smul, smul_smul, smul_smul, ← sq, ← sq, hNN2, hN2N, hN2N2,
                hN3, Matrix.zero_mul, smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero]
            rw [pow_succ, hsq, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, smul_smul, hN2N, hN2N2, hN3, Matrix.zero_mul, smul_zero, smul_zero, add_zero]
          have hgp : g ^ p = 1 := by
            apply Subtype.ext; apply Subtype.ext; change g.1.1 ^ p = 1
            rw [hg_eq, hc0, one_smul, add_assoc]; exact hnilp_pow _ hM3
          obtain ⟨k, hk⟩ := hEr.exists_orderOf_eq_pow g
          have hd1 : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one hgp
          have hcop : Nat.Coprime (r ^ k) p := ((Nat.coprime_primes hr hPrime).mpr (Ne.symm hpr)).pow_left k
          rw [← hk] at hcop
          exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (dvd_refl _) hd1))⟩
        exact inferInstance
      · -- Subcase N^2 = 0 (transvection): every g ∈ E acts on 1-D im N by scalar α(g) ∈ (ZMod p)ˣ, and ker α = 1!
        push Not at hN2
        have hex_w : ∃ w : Fin 3 → ZMod p, N.mulVec w ≠ 0 := by
          by_contra hall; push Not at hall; apply hN_ne0
          exact Matrix.toLin'.injective (LinearMap.ext fun w => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec]; exact hall w)
        obtain ⟨w, hw⟩ := hex_w
        let u0 : Fin 3 → ZMod p := N.mulVec w
        have hNu0 : N.mulVec u0 = 0 := by
          dsimp only [u0]; rw [Matrix.mulVec_mulVec, ← sq, hN2, Matrix.zero_mulVec]
        -- dim(im N) = 1 (since im N ≤ ker N and dim im N + dim ker N = 3 and N ≠ 0)!
        have hdim_im : Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin' N)) = 1 := by
          have hle : LinearMap.range (Matrix.toLin' N) ≤ LinearMap.ker (Matrix.toLin' N) := by
            rintro _ ⟨v, rfl⟩; rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← sq, hN2, Matrix.zero_mulVec]
          have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' N)
          rw [Module.finrank_fin_fun] at hrk
          have him_pos : 0 < Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin' N)) := by
            by_contra h0; push Not at h0
            have hbot : LinearMap.range (Matrix.toLin' N) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
            have : u0 ∈ (⊥ : Submodule (ZMod p) (Fin 3 → ZMod p)) := hbot ▸ ⟨w, rfl⟩
            exact hw this
          have hmono := Submodule.finrank_mono hle
          omega
        -- Every v ∈ im N is a unique scalar multiple of u0!
        have him_span : ∀ v : Fin 3 → ZMod p, v ∈ LinearMap.range (Matrix.toLin' N) → ∃ c : ZMod p, v = c • u0 := by
          have hsp : Submodule.span (ZMod p) {u0} = LinearMap.range (Matrix.toLin' N) :=
            Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨w, rfl⟩))
              (by rw [finrank_span_singleton hw, hdim_im])
          intro v hv; rw [← hsp, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩; exact ⟨c, rfl⟩
        -- Every g ∈ E commutes with N, hence scales u0 by a nonzero scalar α(g) ∈ (ZMod p)ˣ!
        have hg_u0 : ∀ g : E, ∃ c : (ZMod p)ˣ, g.1.1.mulVec u0 = (c : ZMod p) • u0 := fun g => by
          have hgN : g.1.1 * N = N * g.1.1 := by
            have hc := congr_arg Subtype.val (hcomm g.1 g.2)
            rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hc
            dsimp only [N]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hc]
          have hmem : g.1.1.mulVec u0 ∈ LinearMap.range (Matrix.toLin' N) :=
            ⟨g.1.1.mulVec w, by change N.mulVec (g.1.1.mulVec w) = g.1.1.mulVec (N.mulVec w); rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hgN]⟩
          obtain ⟨c, hc⟩ := him_span _ hmem
          have hc_ne0 : c ≠ 0 := fun h0 => hw (by
            rw [h0, zero_smul] at hc
            have h1 := congr_arg ((g.1⁻¹).1.mulVec ·) hc
            rw [Matrix.mulVec_mulVec, show (g.1⁻¹).1 * g.1.1 = 1 from congr_arg Subtype.val (inv_mul_cancel g.1),
              Matrix.one_mulVec, Matrix.mulVec_zero] at h1; exact h1)
          exact ⟨Units.mk0 c hc_ne0, hc⟩
        let α : E →* (ZMod p)ˣ :=
          { toFun := fun g => (hg_u0 g).choose
            map_one' := Units.ext (by
              have h1 := (hg_u0 1).choose_spec; simp at h1
              exact smul_left_injective (ZMod p) hw (by simpa using h1.symm))
            map_mul' := fun a b => Units.ext (by
              have h1 := (hg_u0 (a * b)).choose_spec
              have h2 := (hg_u0 a).choose_spec; have h3 := (hg_u0 b).choose_spec
              change (a.1.1 * b.1.1).mulVec u0 = _ at h1
              rw [← Matrix.mulVec_mulVec, h3, Matrix.mulVec_smul, h2, smul_smul, mul_comm] at h1
              rw [Units.val_mul]
              exact smul_left_injective (ZMod p) (show u0 ≠ 0 from hw) h1.symm) }
        -- Show α is INJECTIVE (then E embeds into cyclic (ZMod p)ˣ, hence is cyclic!)!
        have hα_inj : Function.Injective α := by
          rw [injective_iff_map_eq_one]; intro g hg1
          have hgu0 : g.1.1.mulVec u0 = u0 := by
            have h1 := (hg_u0 g).choose_spec; rw [show (hg_u0 g).choose = 1 from hg1] at h1; simpa using h1
          have hgN : g.1.1 * N = N * g.1.1 := by
            have hc := congr_arg Subtype.val (hcomm g.1 g.2)
            rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hc
            dsimp only [N]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hc]
          -- Pick u1 ∈ ker N \ ⟨u0⟩ so {u0, u1, w} is a basis of Fin 3 → ZMod p!
          have hdim_ker : Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' N)) = 2 := by
            have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' N)
            rw [Module.finrank_fin_fun, hdim_im] at hrk; omega
          have hex_u1 : ∃ u1 : Fin 3 → ZMod p, N.mulVec u1 = 0 ∧ u1 ∉ Submodule.span (ZMod p) {u0} := by
            by_contra hall; push Not at hall
            have hle : LinearMap.ker (Matrix.toLin' N) ≤ Submodule.span (ZMod p) {u0} := fun v hv => hall v hv
            have hmono := Submodule.finrank_mono hle
            rw [hdim_ker, finrank_span_singleton hw] at hmono; omega
          obtain ⟨u1, hNu1, hu1_not⟩ := hex_u1
          have hli : LinearIndependent (ZMod p) ![u0, u1, w] := by
            rw [Fintype.linearIndependent_iff]; intro f hf
            have h0 : f 0 • u0 + f 1 • u1 + f 2 • w = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hf
            have hN0 := congr_arg (N.mulVec ·) h0
            rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
              hNu0, hNu1, smul_zero, smul_zero, zero_add, zero_add, Matrix.mulVec_zero] at hN0
            have hf2 : f 2 = 0 := (smul_eq_zero.mp hN0).resolve_right hw
            rw [hf2, zero_smul, add_zero] at h0
            have hf1 : f 1 = 0 := by
              by_contra hne; apply hu1_not
              rw [Submodule.mem_span_singleton]; refine ⟨-(f 1)⁻¹ * f 0, ?_⟩
              have : f 1 • u1 = -(f 0 • u0) := eq_neg_of_add_eq_zero_right h0
              have := congr_arg ((f 1)⁻¹ • ·) this
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at this
              exact this.symm
            rw [hf1, zero_smul, add_zero] at h0
            have hf0 : f 0 = 0 := (smul_eq_zero.mp h0).resolve_right hw
            intro i; rcases fin3_cases_s4 i with rfl | rfl | rfl <;> assumption
          let bV := Module.Basis.mk hli
            (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun])).ge
          have hb0 : bV 0 = u0 := by simp [bV]
          have hb1 : bV 1 = u1 := by simp [bV]
          have hb2 : bV 2 = w := by simp [bV]
          -- In basis {u0, u1, w}, g is upper-triangular with diagonal (1, d, 1)!
          -- First: g u1 ∈ ker N = span{u0, u1}, so (bV.repr (g u1)) 2 = 0!
          have hgu1_2 : bV.repr (g.1.1.mulVec u1) 2 = 0 := by
            have hNg : N.mulVec (g.1.1.mulVec u1) = 0 := by rw [Matrix.mulVec_mulVec, ← hgN, ← Matrix.mulVec_mulVec, hNu1, Matrix.mulVec_zero]
            have hrep := bV.sum_repr (g.1.1.mulVec u1); rw [Fin.sum_univ_three, hb0, hb1, hb2] at hrep
            have hNrep := congr_arg (N.mulVec ·) hrep
            rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
              hNu0, hNu1, smul_zero, smul_zero, zero_add, zero_add, hNg] at hNrep
            exact (smul_eq_zero.mp hNrep).resolve_right hw
          -- Second: N (g w) = g (N w) = g u0 = u0 = N w, so (bV.repr (g w)) 2 = 1!
          have hgw_2 : bV.repr (g.1.1.mulVec w) 2 = 1 := by
            have hNg : N.mulVec (g.1.1.mulVec w) = u0 := by rw [Matrix.mulVec_mulVec, ← hgN, ← Matrix.mulVec_mulVec]; exact hgu0
            have hrep := bV.sum_repr (g.1.1.mulVec w); rw [Fin.sum_univ_three, hb0, hb1, hb2] at hrep
            have hNrep := congr_arg (N.mulVec ·) hrep
            rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
              hNu0, hNu1, smul_zero, smul_zero, zero_add, zero_add, hNg] at hNrep
            exact smul_left_injective (ZMod p) hw (by simpa using hNrep)
          -- Third: det g = 1 => (bV.repr (g u1)) 1 = 1!
          have hgu1_1 : bV.repr (g.1.1.mulVec u1) 1 = 1 := by
            have hdet1 : (Matrix.toLin' g.1.1).det = 1 := by rw [LinearMap.det_toLin', g.1.2]
            rw [← LinearMap.det_toMatrix bV, Matrix.det_fin_three] at hdet1
            have h00 : LinearMap.toMatrix bV bV (Matrix.toLin' g.1.1) 0 0 = 1 := by
              rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hb0, hgu0, ← hb0, bV.repr_self]; simp
            have h10 : LinearMap.toMatrix bV bV (Matrix.toLin' g.1.1) 1 0 = 0 := by
              rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hb0, hgu0, ← hb0, bV.repr_self]; simp
            have h20 : LinearMap.toMatrix bV bV (Matrix.toLin' g.1.1) 2 0 = 0 := by
              rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hb0, hgu0, ← hb0, bV.repr_self]; simp
            have h21 : LinearMap.toMatrix bV bV (Matrix.toLin' g.1.1) 2 1 = 0 := by
              rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hb1]; exact hgu1_2
            have h22 : LinearMap.toMatrix bV bV (Matrix.toLin' g.1.1) 2 2 = 1 := by
              rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hb2]; exact hgw_2
            rw [h00, h10, h20, h21, h22] at hdet1; simp at hdet1
            rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hb1] at hdet1; exact hdet1
          -- Therefore (g - 1)^3 = 0, so g^p = 1, hence g = 1 (since r ≠ p)!
          have hgM3 : (g.1.1 - 1) ^ 3 = 0 := by
            apply Matrix.toLin'.injective; apply bV.ext; intro i
            have hstep0 : (g.1.1 - 1).mulVec u0 = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hgu0, sub_self]
            have hstep1 : (g.1.1 - 1).mulVec u1 = bV.repr (g.1.1.mulVec u1) 0 • u0 := by
              have hrep := bV.sum_repr (g.1.1.mulVec u1); rw [Fin.sum_univ_three, hb0, hb1, hb2, hgu1_1, hgu1_2, one_smul, zero_smul, add_zero] at hrep
              rw [Matrix.sub_mulVec, Matrix.one_mulVec]; conv_lhs => rw [← hrep]
              abel
            have hstep2 : (g.1.1 - 1).mulVec w = bV.repr (g.1.1.mulVec w) 0 • u0 + bV.repr (g.1.1.mulVec w) 1 • u1 := by
              have hrep := bV.sum_repr (g.1.1.mulVec w); rw [Fin.sum_univ_three, hb0, hb1, hb2, hgw_2, one_smul] at hrep
              rw [Matrix.sub_mulVec, Matrix.one_mulVec]; conv_lhs => rw [← hrep]
              abel
            have hpow3 : ∀ v : Fin 3 → ZMod p, ((g.1.1 - 1) ^ 3).mulVec v =
                (g.1.1 - 1).mulVec ((g.1.1 - 1).mulVec ((g.1.1 - 1).mulVec v)) := fun v => by
              rw [pow_succ', pow_succ', pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            simp only [Matrix.toLin'_apply, LinearMap.zero_apply, Matrix.zero_mulVec]
            rcases fin3_cases_s4 i with rfl | rfl | rfl
            · rw [hb0, hpow3, hstep0, Matrix.mulVec_zero, Matrix.mulVec_zero]
            · rw [hb1, hpow3, hstep1, Matrix.mulVec_smul, hstep0, smul_zero, Matrix.mulVec_zero]
            · rw [hb2, hpow3, hstep2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hstep0, hstep1,
                smul_zero, zero_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hstep0, smul_zero, smul_zero]
          have hgp : g ^ p = 1 := by
            apply Subtype.ext; apply Subtype.ext; change g.1.1 ^ p = 1
            have : g.1.1 = 1 + (g.1.1 - 1) := by abel
            rw [this]; exact hnilp_pow _ hgM3
          obtain ⟨k, hk⟩ := hEr.exists_orderOf_eq_pow g
          have hd1 : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one hgp
          have hcop : Nat.Coprime (r ^ k) p := ((Nat.coprime_primes hr hPrime).mpr (Ne.symm hpr)).pow_left k
          rw [← hk] at hcop
          exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (dvd_refl _) hd1))
        let eImg : E ≃* α.range := MulEquiv.ofBijective α.rangeRestrict
          ⟨fun a b h => hα_inj (congr_arg Subtype.val h), α.rangeRestrict_surjective⟩
        exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective
    · -- CASE 2: q ≠ p (semisimple)! Split on q = 2 vs q odd!
      by_cases hq2 : q = 2
      · -- q = 2 (x^2 = 1, x ≠ 1), r odd: V = V_+ ⊕ V_- with dim V_+ = 1, dim V_- = 2; E acts trivially on V_+, so E ↪ SL(2, ZMod p)!
        subst hq2
        have hr2 : r ≠ 2 := Ne.symm hqr
        let Vpos : Submodule (ZMod p) (Fin 3 → ZMod p) := LinearMap.ker (Matrix.toLin' (x.1 - 1))
        let Vneg : Submodule (ZMod p) (Fin 3 → ZMod p) := LinearMap.ker (Matrix.toLin' (x.1 + 1))
        have hx2M : x.1 * x.1 = 1 := by have := congr_arg Subtype.val hx_pow; simpa [sq] using this
        have hcompl : IsCompl Vpos Vneg := by
          refine ⟨?_, codisjoint_iff.mpr ?_⟩
          · rw [Submodule.disjoint_def]; intro v hvp hvn
            have h1 : x.1.mulVec v = v := sub_eq_zero.mp (by simpa [Vpos, Matrix.sub_mulVec] using hvp)
            have h2 : x.1.mulVec v = -v := eq_neg_of_add_eq_zero_left (by simpa [Vneg, Matrix.add_mulVec] using hvn)
            have h2v : (2 : ZMod p) • v = 0 := by
              have : v + v = 0 := calc v + v = x.1.mulVec v + v := by rw [h1]
                _ = -v + v := by rw [h2]
                _ = 0 := neg_add_cancel v
              ext i; have := congr_fun this i; simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linear_combination this
            exact (smul_eq_zero.mp h2v).resolve_left hchar2
          · rw [eq_top_iff]; intro v _
            let vp := (2 : ZMod p)⁻¹ • (v + x.1.mulVec v)
            let vn := (2 : ZMod p)⁻¹ • (v - x.1.mulVec v)
            have hv_eq : v = vp + vn := by
              dsimp only [vp, vn]; rw [← smul_add]
              have : v + x.1.mulVec v + (v - x.1.mulVec v) = (2 : ZMod p) • v := by
                ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
              rw [this, smul_smul, inv_mul_cancel₀ hchar2, one_smul]
            rw [hv_eq]; refine Submodule.add_mem_sup ?_ ?_
            · rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
              dsimp only [vp]; rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hx2M, Matrix.one_mulVec, add_comm, sub_self]
            · rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec]
              dsimp only [vn]; rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hx2M, Matrix.one_mulVec]
              rw [← smul_add]; simp [sub_add_sub_cancel']
        -- dim Vpos + dim Vneg = 3, det x = (-1)^(dim Vneg) = 1 => dim Vneg = 2 and dim Vpos = 1!
        have hsum_dim : Module.finrank (ZMod p) Vpos + Module.finrank (ZMod p) Vneg = 3 := by
          have := Submodule.finrank_add_eq_of_isCompl hcompl; rwa [Module.finrank_fin_fun] at this
        have hdet_neg : (-1 : ZMod p) ^ Module.finrank (ZMod p) Vneg = 1 := by
          let b1 := Module.Basis.ofVectorSpace (ZMod p) Vpos
          let b2 := Module.Basis.ofVectorSpace (ZMod p) Vneg
          let b := (b1.prod b2).map (Submodule.prodEquivOfIsCompl _ _ hcompl)
          have hdet1 : (Matrix.toLin' x.1).det = 1 := by rw [LinearMap.det_toLin', x.2]
          rw [← LinearMap.det_toMatrix b] at hdet1
          have hdiag : LinearMap.toMatrix b b (Matrix.toLin' x.1) =
              Matrix.diagonal (Sum.elim (fun _ => (1 : ZMod p)) (fun _ => (-1 : ZMod p))) := by
            ext i j; rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply]
            cases j with
            | inl j1 =>
              have hb1 : b (Sum.inl j1) = (b1 j1).1 := by
                dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]; exact add_zero _
              have hx1 : x.1.mulVec (b (Sum.inl j1)) = b (Sum.inl j1) := by
                rw [hb1]; exact sub_eq_zero.mp (by simpa [Vpos, Matrix.sub_mulVec] using (b1 j1).2)
              rw [hx1, b.repr_self]
              cases i with
              | inl i1 => by_cases h : i1 = j1 <;> simp [Matrix.diagonal_apply, Finsupp.single_apply, h, eq_comm (a := j1)]
              | inr i2 => simp [Matrix.diagonal_apply]
            | inr j2 =>
              have hb2 : b (Sum.inr j2) = (b2 j2).1 := by
                dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]; exact zero_add _
              have hx2 : x.1.mulVec (b (Sum.inr j2)) = -b (Sum.inr j2) := by
                rw [hb2]; exact eq_neg_of_add_eq_zero_left (by simpa [Vneg, Matrix.add_mulVec] using (b2 j2).2)
              rw [hx2, map_neg, b.repr_self]
              cases i with
              | inl i1 => simp [Matrix.diagonal_apply]
              | inr i2 => by_cases h : i2 = j2 <;> simp [Matrix.diagonal_apply, Finsupp.single_apply, h, eq_comm (a := j2)]
          rw [hdiag, Matrix.det_diagonal, Fintype.prod_sum_type] at hdet1
          simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, one_pow, one_mul] at hdet1
          rwa [← Module.finrank_eq_card_basis b2] at hdet1
        have hdim_neg : Module.finrank (ZMod p) Vneg = 2 := by
          have hle3 : Module.finrank (ZMod p) Vneg ≤ 3 := by omega
          interval_cases d : Module.finrank (ZMod p) Vneg
          · exfalso; have htop : Vpos = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
            apply hx_ne1; apply Subtype.ext; apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
            have hv : v ∈ Vpos := htop ▸ trivial
            exact sub_eq_zero.mp (by simpa [Vpos, Matrix.sub_mulVec] using hv)
          · exfalso; simp at hdet_neg; exact hchar2 (by linear_combination -hdet_neg)
          · rfl
          · exfalso; rw [show (-1 : ZMod p) ^ 3 = -1 by ring] at hdet_neg
            exact hchar2 (by linear_combination -hdet_neg)
        -- Every g ∈ E preserves Vpos (1-D) and Vneg (2-D); since |(ZMod p)ˣ| = 2^a and r is odd, g acts as 1 on Vpos!
        have hdim_pos : Module.finrank (ZMod p) Vpos = 1 := by omega
        let b1 := Module.Basis.ofVectorSpace (ZMod p) Vpos
        let b2 : Module.Basis (Fin 2) (ZMod p) Vneg := Module.finBasisOfFinrankEq (ZMod p) Vneg hdim_neg
        have hg_inv_pos : ∀ (g : E) (v : Vpos), g.1.1.mulVec v.1 ∈ Vpos := fun g v => by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
          have hc := congr_arg Subtype.val (hcomm g.1 g.2); rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hc
          have hv : x.1.mulVec v.1 = v.1 := sub_eq_zero.mp (by simpa [Vpos, Matrix.sub_mulVec] using v.2)
          rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hv, sub_self]
        have hg_inv_neg : ∀ (g : E) (v : Vneg), g.1.1.mulVec v.1 ∈ Vneg := fun g v => by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec]
          have hc := congr_arg Subtype.val (hcomm g.1 g.2); rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hc
          have hv : x.1.mulVec v.1 = -v.1 := eq_neg_of_add_eq_zero_left (by simpa [Vneg, Matrix.add_mulVec] using v.2)
          rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_neg, neg_add_cancel]
        have hg_fix_pos : ∀ (g : E) (v : Vpos), g.1.1.mulVec v.1 = v.1 := by
          obtain ⟨v0, hv0_ne⟩ : ∃ v0 : Vpos, v0 ≠ 0 := by
            by_contra hall; push Not at hall
            have : Module.finrank (ZMod p) Vpos = 0 := Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr fun w hw => by
              have := hall ⟨w, hw⟩; exact congr_arg Subtype.val this)
            omega
          have hspan : ∀ v : Vpos, ∃ c : ZMod p, v = c • v0 := fun v => by
            have hsp : Submodule.span (ZMod p) {v0} = ⊤ :=
              Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv0_ne, hdim_pos])
            have hv : v ∈ Submodule.span (ZMod p) {v0} := hsp ▸ trivial
            rcases Submodule.mem_span_singleton.mp hv with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
          let act1 : E →* (ZMod p)ˣ :=
            { toFun := fun g =>
                let c := (hspan ⟨g.1.1.mulVec v0.1, hg_inv_pos g v0⟩).choose
                Units.mk0 c (fun h0 => hv0_ne (Subtype.ext (by
                  have h1 : g.1.1.mulVec v0.1 = c • v0.1 := congr_arg Subtype.val (hspan ⟨g.1.1.mulVec v0.1, hg_inv_pos g v0⟩).choose_spec
                  rw [h0, zero_smul] at h1
                  have h2 := congr_arg ((g.1⁻¹).1.mulVec ·) h1
                  rw [Matrix.mulVec_mulVec, show (g.1⁻¹).1 * g.1.1 = 1 from congr_arg Subtype.val (inv_mul_cancel g.1),
                    Matrix.one_mulVec, Matrix.mulVec_zero] at h2; exact h2)))
              map_one' := Units.ext (by
                have h1 := (hspan ⟨(1 : SL(3, ZMod p)).1.mulVec v0.1, hg_inv_pos 1 v0⟩).choose_spec
                exact smul_left_injective (ZMod p) hv0_ne (by simpa using h1.symm))
              map_mul' := fun a b => Units.ext (by
                have h1 := (hspan ⟨(a * b).1.1.mulVec v0.1, hg_inv_pos (a * b) v0⟩).choose_spec
                have h2 := (hspan ⟨a.1.1.mulVec v0.1, hg_inv_pos a v0⟩).choose_spec
                have h3 := (hspan ⟨b.1.1.mulVec v0.1, hg_inv_pos b v0⟩).choose_spec
                have h2' : a.1.1.mulVec v0.1 = (hspan ⟨a.1.1.mulVec v0.1, hg_inv_pos a v0⟩).choose • v0.1 := congr_arg Subtype.val h2
                have h3' : b.1.1.mulVec v0.1 = (hspan ⟨b.1.1.mulVec v0.1, hg_inv_pos b v0⟩).choose • v0.1 := congr_arg Subtype.val h3
                have h4 : (⟨(a * b).1.1.mulVec v0.1, hg_inv_pos (a * b) v0⟩ : Vpos) =
                    (hspan ⟨a.1.1.mulVec v0.1, hg_inv_pos a v0⟩).choose •
                      ((hspan ⟨b.1.1.mulVec v0.1, hg_inv_pos b v0⟩).choose • v0) := by
                  apply Subtype.ext; change (a.1.1 * b.1.1).mulVec v0.1 = _
                  conv_lhs => rw [← Matrix.mulVec_mulVec, h3', Matrix.mulVec_smul, h2']
                  simp only [SetLike.val_smul, smul_smul, mul_comm]
                rw [smul_smul] at h4
                have h4' := h1.symm.trans h4
                rw [Units.val_mul]
                exact smul_left_injective (ZMod p) hv0_ne h4') }
          intro g v
          obtain ⟨k, hk⟩ := hEr.exists_orderOf_eq_pow g
          have hd1 : orderOf (act1 g) ∣ r ^ k := hk ▸ orderOf_map_dvd act1 g
          have hd2 : orderOf (act1 g) ∣ 2 ^ a := by rw [← hp, ← ZMod.card_units]; exact orderOf_dvd_card
          have hcop : Nat.Coprime (r ^ k) (2 ^ a) := ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_left k |>.pow_right a
          have h1 : act1 g = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2))
          obtain ⟨c, rfl⟩ := hspan v
          have hgv0 : g.1.1.mulVec v0.1 = v0.1 := by
            have := congr_arg Subtype.val (hspan ⟨g.1.1.mulVec v0.1, hg_inv_pos g v0⟩).choose_spec
            rw [show (hspan ⟨g.1.1.mulVec v0.1, hg_inv_pos g v0⟩).choose = 1 from congr_arg Units.val h1, one_smul] at this
            exact this
          change g.1.1.mulVec (c • v0.1) = c • v0.1; rw [Matrix.mulVec_smul, hgv0]
        -- Therefore E embeds injectively into SL(2, ZMod p) via its restriction to Vneg (2-D)!
        let linNeg (g : E) : Vneg →ₗ[ZMod p] Vneg :=
          { toFun := fun v => ⟨g.1.1.mulVec v.1, hg_inv_neg g v⟩
            map_add' := fun u v => Subtype.ext (by change g.1.1.mulVec (u.1 + v.1) = g.1.1.mulVec u.1 + g.1.1.mulVec v.1; exact Matrix.mulVec_add _ _ _)
            map_smul' := fun c v => Subtype.ext (by change g.1.1.mulVec (c • v.1) = c • g.1.1.mulVec v.1; exact Matrix.mulVec_smul _ _ _) }
        have hlinNeg_det : ∀ g : E, (LinearMap.toMatrix b2 b2 (linNeg g)).det = 1 := fun g => by
          let b := (b1.prod b2).map (Submodule.prodEquivOfIsCompl _ _ hcompl)
          have hdet1 : (Matrix.toLin' g.1.1).det = 1 := by rw [LinearMap.det_toLin', g.1.2]
          rw [← LinearMap.det_toMatrix b] at hdet1
          have hblk : LinearMap.toMatrix b b (Matrix.toLin' g.1.1) =
              Matrix.fromBlocks 1 0 0 (LinearMap.toMatrix b2 b2 (linNeg g)) := by
            ext i j; rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply]
            cases j with
            | inl j1 =>
              have hb1 : b (Sum.inl j1) = (b1 j1).1 := by
                dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]; exact add_zero _
              rw [hb1, hg_fix_pos g (b1 j1), ← hb1, b.repr_self]
              cases i with
              | inl i1 =>
                by_cases hij : i1 = j1
                · subst hij; simp [Matrix.fromBlocks, Finsupp.single_apply]
                · simp [Matrix.fromBlocks, Finsupp.single_apply, hij, Ne.symm hij]
              | inr i2 => simp [Matrix.fromBlocks, Finsupp.single_apply]
            | inr j2 =>
              have hb2 : b (Sum.inr j2) = (b2 j2).1 := by
                dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]; exact zero_add _
              have hval : g.1.1.mulVec (b (Sum.inr j2)) =
                  (Submodule.prodEquivOfIsCompl _ _ hcompl) (0, linNeg g (b2 j2)) := by
                rw [hb2]; exact (zero_add _).symm
              rw [hval]
              have hrepr : b.repr ((Submodule.prodEquivOfIsCompl _ _ hcompl) (0, linNeg g (b2 j2))) =
                  (b1.prod b2).repr (0, linNeg g (b2 j2)) := by simp [b]
              rw [hrepr]
              cases i with
              | inl i1 => simp [Matrix.fromBlocks]
              | inr i2 => simp [Matrix.fromBlocks, LinearMap.toMatrix_apply]
          rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at hdet1; exact hdet1
        let embSL2 : E →* SL(2, ZMod p) :=
          { toFun := fun g => ⟨LinearMap.toMatrix b2 b2 (linNeg g), hlinNeg_det g⟩
            map_one' := Subtype.ext (by
              change LinearMap.toMatrix b2 b2 (linNeg 1) = 1
              have h1 : linNeg 1 = LinearMap.id := LinearMap.ext fun v => Subtype.ext (Matrix.one_mulVec v.1)
              rw [h1, LinearMap.toMatrix_id])
            map_mul' := fun g₁ g₂ => Subtype.ext (by
              change LinearMap.toMatrix b2 b2 (linNeg (g₁ * g₂)) =
                LinearMap.toMatrix b2 b2 (linNeg g₁) * LinearMap.toMatrix b2 b2 (linNeg g₂)
              have h1 : linNeg (g₁ * g₂) = (linNeg g₁).comp (linNeg g₂) := LinearMap.ext fun v => Subtype.ext (by
                change (g₁.1.1 * g₂.1.1).mulVec v.1 = g₁.1.1.mulVec (g₂.1.1.mulVec v.1); rw [Matrix.mulVec_mulVec])
              rw [h1, LinearMap.toMatrix_comp b2 b2 b2]) }
        have hemb_inj : Function.Injective embSL2 := by
          rw [injective_iff_map_eq_one]; intro g hg
          have hlin1 : linNeg g = LinearMap.id := by
            have hM : LinearMap.toMatrix b2 b2 (linNeg g) = LinearMap.toMatrix b2 b2 (LinearMap.id : Vneg →ₗ[ZMod p] Vneg) := by
              have hid : LinearMap.toMatrix b2 b2 (LinearMap.id : Vneg →ₗ[ZMod p] Vneg) = 1 := LinearMap.toMatrix_id b2
              rw [hid]; exact congr_arg Subtype.val hg
            exact (LinearMap.toMatrix b2 b2).injective hM
          apply Subtype.ext; apply Subtype.ext; apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
          have hv : v ∈ Vpos ⊔ Vneg := by rw [hcompl.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hv with ⟨vp, hvp, vn, hvn, rfl⟩
          rw [Matrix.toLin'_apply, Matrix.mulVec_add, hg_fix_pos g ⟨vp, hvp⟩,
            show g.1.1.mulVec vn = vn from congr_arg Subtype.val (LinearMap.congr_fun hlin1 ⟨vn, hvn⟩)]
          change vp + vn = (Matrix.toLin' (1 : Matrix (Fin 3) (Fin 3) (ZMod p))) (vp + vn)
          rw [Matrix.toLin'_one, LinearMap.id_apply]
        -- Now embSL2.range is an r-subgroup of SL(2, ZMod p) (r odd)!
        have himg_r : IsPGroup r embSL2.range := hEr.of_surjective embSL2.rangeRestrict embSL2.rangeRestrict_surjective
        have heImg : E ≃* embSL2.range := MulEquiv.ofBijective embSL2.rangeRestrict
          ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), embSL2.rangeRestrict_surjective⟩
        by_cases hrp : r = p
        · -- |SL(2, ZMod p)| = p * (p^2 - 1), so pPart p |SL(2, ZMod p)| = p, hence |E| ∣ p => cyclic!
          subst hrp
          have hdvd : Nat.card embSL2.range ∣ r := by
            have h1 := Subgroup.card_subgroup_dvd_card embSL2.range
            rw [card_SL2_field (ZMod r), Nat.card_zmod] at h1
            have hcop : Nat.Coprime (Nat.card embSL2.range) (r ^ 2 - 1) := by
              obtain ⟨k, hk⟩ := himg_r.exists_card_eq; rw [hk]; apply Nat.Coprime.pow_left
              rw [hPrime.coprime_iff_not_dvd]; intro hd
              have hp2d : r ∣ r ^ 2 := dvd_pow_self r (by decide)
              have h1d : r ∣ 1 := (Nat.dvd_sub_iff_right (by have := hPrime.two_le; nlinarith) hp2d).mp hd
              exact hPrime.not_dvd_one h1d
            exact hcop.dvd_of_dvd_mul_right h1
          have hle := Nat.le_of_dvd hPrime.pos hdvd
          rcases (Nat.dvd_prime hPrime).mp hdvd with h1 | hp_eq
          · have : Subsingleton E := (Nat.card_eq_one_iff_unique.mp (by rw [Nat.card_congr heImg.toEquiv, h1])).1
            exact inferInstance
          · exact isCyclic_of_prime_card (by rw [Nat.card_congr heImg.toEquiv, hp_eq])
        · -- r ≠ 2, r ≠ p: Sylow-r of SL(2, ZMod p) ≃* Sylow-r of PSL(2, ZMod p) is CYCLIC by psl2_hasConditionF_and_odd_sylow!
          obtain ⟨R_SL, hR_le⟩ := himg_r.exists_le_sylow
          have hR_cyc : IsCyclic R_SL := by
            -- Quotient SL(2, ZMod p) → PSL(2, ZMod p) has kernel of size 2, so injective on odd r-group R_SL!
            let π := QuotientGroup.mk' (Subgroup.center (SL(2, ZMod p)))
            have hπ_inj : Function.Injective (π.comp (R_SL : Subgroup _).subtype) := by
              rw [injective_iff_map_eq_one]; intro y hy
              have hcent := (QuotientGroup.eq_one_iff y.1).mp hy
              have hy2 : y ^ 2 = 1 := by
                apply Subtype.ext
                have hgl : Matrix.SpecialLinearGroup.toGL y.1 ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) := by
                  rw [Subgroup.mem_center_iff]; intro B
                  have hM := Subgroup.mem_center_iff.mp hcent
                  let E01 : SL(2, ZMod p) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩
                  let E10 : SL(2, ZMod p) := ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; simp⟩
                  have hmul2 : ∀ A B : SL(2, ZMod p), (A * B).1 = A.1 * B.1 := fun _ _ => rfl
                  have h1 := congr_arg Subtype.val (hM E01); have h2 := congr_arg Subtype.val (hM E10)
                  simp only [hmul2] at h1 h2
                  have h10 : y.1.1 1 0 = 0 := by have := congr_fun (congr_fun h1 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
                  have h01 : y.1.1 0 1 = 0 := by have := congr_fun (congr_fun h2 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
                  have hdiag : y.1.1 0 0 = y.1.1 1 1 := by have := congr_fun (congr_fun h1 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_two, h01] at this; exact this.symm
                  apply Units.ext; ext i j; rcases fin2_cases_s4 i with rfl | rfl <;> rcases fin2_cases_s4 j with rfl | rfl <;>
                    simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, hdiag, mul_comm]
                obtain ⟨c, hc⟩ := gl2_center_eq_scalar _ hgl
                have hc2 : (c : ZMod p) ^ 2 = 1 := by
                  have hd := y.1.2; rw [show y.1.1 = Matrix.scalar (Fin 2) (c : ZMod p) from congr_arg Units.val hc,
                    Matrix.det_fin_two] at hd; simpa [Matrix.scalar_apply, sq] using hd
                apply Subtype.ext; change y.1.1 ^ 2 = 1
                rw [show y.1.1 = Matrix.scalar (Fin 2) (c : ZMod p) from congr_arg Units.val hc, sq, ← map_mul, ← sq, hc2, map_one]
              obtain ⟨k, hk⟩ := R_SL.isPGroup'.exists_orderOf_eq_pow y
              have hd2 := orderOf_dvd_of_pow_eq_one hy2
              have hcop : Nat.Coprime (r ^ k) 2 := ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_left k
              rw [← hk] at hcop; exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (dvd_refl _) hd2))
            have himg_p : IsPGroup r (π.comp (R_SL : Subgroup _).subtype).range :=
              R_SL.isPGroup'.of_surjective _ (MonoidHom.rangeRestrict_surjective _)
            obtain ⟨R_PSL, hR_PSL⟩ := himg_p.exists_le_sylow
            have hRPSL_cyc : IsCyclic R_PSL := (psl2_hasConditionF_and_odd_sylow (ZMod p) p).2 r hr hr2 hrp R_PSL
            let f : (π.comp (R_SL : Subgroup _).subtype).range →* R_PSL :=
              { toFun := fun z => ⟨z.1, hR_PSL z.2⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
            have hf_inj : Function.Injective f := fun a b h => Subtype.ext (congr_arg (fun z : R_PSL => z.1) h)
            let eF := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
            have hImg_cyc : IsCyclic (π.comp (R_SL : Subgroup _).subtype).range := isCyclic_of_surjective eF.symm.toMonoidHom eF.symm.surjective
            let eR := MulEquiv.ofBijective (π.comp (R_SL : Subgroup _).subtype).rangeRestrict
              ⟨fun a b h => hπ_inj (congr_arg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩
            exact isCyclic_of_surjective eR.symm.toMonoidHom eR.symm.surjective
          let f : embSL2.range →* R_SL := { toFun := fun z => ⟨z.1, hR_le z.2⟩, map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl }
          have hf_inj : Function.Injective f := fun a b h => Subtype.ext (congr_arg (fun z : R_SL => z.1) h)
          let eF := MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => hf_inj (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩
          have hImg_cyc : IsCyclic embSL2.range := isCyclic_of_surjective eF.symm.toMonoidHom eF.symm.surjective
          exact isCyclic_of_surjective heImg.symm.toMonoidHom heImg.symm.surjective
      · -- q odd and q ≠ p: q ∤ (p - 1) = 2^a, so the ONLY possible eigenvalue of x in ZMod p is 1!
        -- Split on whether 1 is an eigenvalue of x (so P_x = (X - 1) * f_2 with f_2 irred) vs no eigenvalue (P_x irred)!
        have hq_ndvd_pm1 : ¬ q ∣ p - 1 := by rw [hp]; intro hd; exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))
        have heig_eq1 : ∀ (c : ZMod p) (v : Fin 3 → ZMod p), v ≠ 0 → x.1.mulVec v = c • v → c = 1 := fun c v hv hxv => by
          have hpow : ∀ n : ℕ, (x.1 ^ n).mulVec v = c ^ n • v := fun n => by
            induction n with | zero => simp | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hxv, smul_smul, mul_comm, ← pow_succ']
          have hcq : c ^ q = 1 := by
            have h1 := hpow q; rw [show x.1 ^ q = 1 from congr_arg Subtype.val hx_pow, Matrix.one_mulVec] at h1
            exact smul_left_injective (ZMod p) hv (by simpa using h1.symm)
          have hc_ne0 : c ≠ 0 := fun h0 => by rw [h0, zero_pow hq.ne_zero] at hcq; exact zero_ne_one hcq
          let u : (ZMod p)ˣ := Units.mk0 c hc_ne0
          have hd1 : orderOf u ∣ q := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [u] using hcq))
          have hd2 : orderOf u ∣ p - 1 := by rw [← ZMod.card_units]; exact orderOf_dvd_card
          have hcop : Nat.Coprime q (p - 1) := hq.coprime_iff_not_dvd.mpr hq_ndvd_pm1
          exact congr_arg Units.val (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2)))
        by_cases h1eig : ∃ v : Fin 3 → ZMod p, v ≠ 0 ∧ x.1.mulVec v = v
        · -- 1 is an eigenvalue of x! Show V = ker(x - 1) ⊕ im(x - 1) with dim ker = 1, dim im = 2, and x|_{im} has NO eigenvalues in ZMod p!
          let V1 : Submodule (ZMod p) (Fin 3 → ZMod p) := LinearMap.ker (Matrix.toLin' (x.1 - 1))
          let W : Submodule (ZMod p) (Fin 3 → ZMod p) := LinearMap.range (Matrix.toLin' (x.1 - 1))
          have hcompl : IsCompl V1 W := by
            refine ⟨?_, codisjoint_iff.mpr ?_⟩
            · rw [Submodule.disjoint_def]; intro v hv1 hvW
              rcases hvW with ⟨w, hw⟩
              have hx1 : x.1.mulVec v = v := sub_eq_zero.mp (by simpa [V1, Matrix.sub_mulVec] using hv1)
              have hxw : x.1.mulVec w = w + v := by
                have : x.1.mulVec w - w = v := by simpa [Matrix.sub_mulVec] using hw
                linear_combination this
              have hpow : ∀ n : ℕ, (x.1 ^ n).mulVec w = w + (n : ZMod p) • v := fun n => by
                induction n with
                | zero => simp
                | succ n ih =>
                  rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul, hxw, hx1]
                  push_cast; rw [add_smul, one_smul]; abel
              have hq0 : (q : ZMod p) • v = 0 := by
                have h1 := hpow q; rw [show x.1 ^ q = 1 from congr_arg Subtype.val hx_pow, Matrix.one_mulVec] at h1
                exact eq_of_sub_eq_zero (by linear_combination -h1)
              have hq_ne0 : (q : ZMod p) ≠ 0 := fun h0 => hqp ((Nat.prime_dvd_prime_iff_eq hPrime hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h0)).symm
              exact (smul_eq_zero.mp hq0).resolve_left hq_ne0
            · refine Submodule.eq_top_of_finrank_eq ?_
              have hdisj : Disjoint V1 W := by
                rw [Submodule.disjoint_def]; intro v hv1 hvW
                rcases hvW with ⟨w, hw⟩
                have hx1 : x.1.mulVec v = v := sub_eq_zero.mp (by simpa [V1, Matrix.sub_mulVec] using hv1)
                have hxw : x.1.mulVec w = w + v := by
                  have : x.1.mulVec w - w = v := by simpa [Matrix.sub_mulVec] using hw
                  linear_combination this
                have hpow : ∀ n : ℕ, (x.1 ^ n).mulVec w = w + (n : ZMod p) • v := fun n => by
                  induction n with
                  | zero => simp
                  | succ n ih =>
                    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul, hxw, hx1]
                    push_cast; rw [add_smul, one_smul]; abel
                have hq0 : (q : ZMod p) • v = 0 := by
                  have h1 := hpow q; rw [show x.1 ^ q = 1 from congr_arg Subtype.val hx_pow, Matrix.one_mulVec] at h1
                  exact eq_of_sub_eq_zero (by linear_combination -h1)
                have hq_ne0 : (q : ZMod p) ≠ 0 := fun h0 => hqp ((Nat.prime_dvd_prime_iff_eq hPrime hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h0)).symm
                exact (smul_eq_zero.mp hq0).resolve_left hq_ne0
              have h1 := Submodule.finrank_sup_add_finrank_inf_eq V1 W
              rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
              have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (x.1 - 1))
              rw [Module.finrank_fin_fun] at h2 ⊢
              change Module.finrank (ZMod p) W + Module.finrank (ZMod p) V1 = 3 at h2; omega
          -- Check dim V1 = 1 and dim W = 2!
          have hdim_V1_pos : 1 ≤ Module.finrank (ZMod p) V1 := by
            rcases h1eig with ⟨v, hv, hxv⟩
            have hle : Submodule.span (ZMod p) {v} ≤ V1 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by
              change v ∈ LinearMap.ker (Matrix.toLin' (x.1 - 1))
              rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, hxv, sub_self]))
            have := Submodule.finrank_mono hle; rwa [finrank_span_singleton hv] at this
          have hdim_W_ne0 : Module.finrank (ZMod p) W ≠ 0 := fun h0 => hx_ne1 (by
            have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp h0
            apply Subtype.ext; apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
            have hv : (x.1 - 1).mulVec v ∈ (⊥ : Submodule (ZMod p) (Fin 3 → ZMod p)) := hWbot ▸ ⟨v, rfl⟩
            exact sub_eq_zero.mp (by simpa [Matrix.sub_mulVec] using hv))
          have hdim_W_ne1 : Module.finrank (ZMod p) W ≠ 1 := fun h1 => by
            -- If dim W = 1, x|_W is a scalar c ∈ ZMod p, so c = 1 by heig_eq1, contradicting V1 ⊓ W = ⊥!
            obtain ⟨w, hw_ne⟩ : ∃ w : W, w ≠ 0 := by
              by_contra hall; push Not at hall
              have : Module.finrank (ZMod p) W = 0 := Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr fun u hu => congr_arg Subtype.val (hall ⟨u, hu⟩))
              omega
            have hxW : x.1.mulVec w.1 ∈ W := by
              rcases w.2 with ⟨u, hu⟩; refine ⟨x.1.mulVec u, ?_⟩
              have hu' : (x.1 - 1).mulVec u = w.1 := hu
              change (x.1 - 1).mulVec (x.1.mulVec u) = x.1.mulVec w.1
              rw [← hu', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
            have hsp : Submodule.span (ZMod p) {w} = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hw_ne, h1])
            have hmem : (⟨x.1.mulVec w.1, hxW⟩ : W) ∈ Submodule.span (ZMod p) {w} := hsp.symm ▸ trivial
            rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
            have hc' : x.1.mulVec w.1 = c • w.1 := (congr_arg Subtype.val hc).symm
            have hc1 : c = 1 := heig_eq1 c w.1 (fun h0 => hw_ne (Subtype.ext h0)) hc'
            have hwV1 : w.1 ∈ V1 := by
              change w.1 ∈ LinearMap.ker (Matrix.toLin' (x.1 - 1))
              rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, hc', hc1, one_smul, sub_self]
            exact hw_ne (Subtype.ext (Submodule.disjoint_def.mp hcompl.disjoint w.1 hwV1 w.2))
          have hsum_d : Module.finrank (ZMod p) V1 + Module.finrank (ZMod p) W = 3 := by
            have := Submodule.finrank_add_eq_of_isCompl hcompl; rwa [Module.finrank_fin_fun] at this
          have hdim_V1 : Module.finrank (ZMod p) V1 = 1 := by omega
          have hdim_W : Module.finrank (ZMod p) W = 2 := by omega
          -- On W (dim 2), x|_W has NO eigenvalue in ZMod p, so C_{GL(W)}(x|_W) = 𝔽_p[x|_W]ˣ is a finite field's unit group (CYCLIC)!
          -- And every g ∈ E preserves V1 and W, and g|_{V1} = (det g|_W)⁻¹ is determined by g|_W!
          have hxW_no_eig : ∀ (c : ZMod p) (w : W), w ≠ 0 → x.1.mulVec w.1 ≠ c • w.1 := fun c w hw hxw => by
            have hc1 := heig_eq1 c w.1 (fun h0 => hw (Subtype.ext h0)) hxw
            have hwV1 : w.1 ∈ V1 := by
              rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, hxw, hc1, one_smul, sub_self]
            exact hw (Subtype.ext (Submodule.disjoint_def.mp hcompl.disjoint w.1 hwV1 w.2))
          have hxW_mem : ∀ w : W, x.1.mulVec w.1 ∈ W := fun w => by
            rcases w.2 with ⟨u, hu⟩; refine ⟨x.1.mulVec u, ?_⟩
            change (x.1 - 1).mulVec (x.1.mulVec u) = x.1.mulVec w.1
            rw [← hu, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
          let b2 : Module.Basis (Fin 2) (ZMod p) W := Module.finBasisOfFinrankEq (ZMod p) W hdim_W
          let xW : W →ₗ[ZMod p] W :=
            { toFun := fun w => ⟨x.1.mulVec w.1, hxW_mem w⟩
              map_add' := fun u v => Subtype.ext (by change x.1.mulVec (u.1 + v.1) = x.1.mulVec u.1 + x.1.mulVec v.1; exact Matrix.mulVec_add _ _ _)
              map_smul' := fun c v => Subtype.ext (by change x.1.mulVec (c • v.1) = c • x.1.mulVec v.1; exact Matrix.mulVec_smul _ _ _) }
          let XW : Matrix (Fin 2) (Fin 2) (ZMod p) := LinearMap.toMatrix b2 b2 xW
          -- XW is non-scalar and its charpoly has no root in ZMod p, so algW = {a•1 + b•XW} is a finite FIELD!
          have hXW_no_root : ∀ c : ZMod p, (XW - c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).det ≠ 0 := fun c h0 => by
            obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
            have hw_ne : b2.equivFun.symm u ≠ 0 := fun h => hu_ne (b2.equivFun.symm.injective (h.trans (map_zero _).symm))
            apply hxW_no_eig c (b2.equivFun.symm u) hw_ne
            have hlin : (xW - c • (LinearMap.id : W →ₗ[ZMod p] W)) (b2.equivFun.symm u) = 0 := by
              apply b2.equivFun.injective; rw [map_zero]
              have h1 : b2.equivFun ((xW - c • (LinearMap.id : W →ₗ[ZMod p] W)) (b2.equivFun.symm u)) =
                  (XW - c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec u := by
                have h2 := LinearMap.toMatrix_mulVec_repr b2 b2 (xW - c • (LinearMap.id : W →ₗ[ZMod p] W)) (b2.equivFun.symm u)
                have hrepr : ⇑(b2.repr (b2.equivFun.symm u)) = u := by
                  ext i; change b2.equivFun (b2.equivFun.symm u) i = u i; rw [b2.equivFun.apply_symm_apply]
                have hmat : LinearMap.toMatrix b2 b2 (xW - c • (LinearMap.id : W →ₗ[ZMod p] W)) =
                    XW - c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
                  rw [map_sub (LinearMap.toMatrix b2 b2), map_smul (LinearMap.toMatrix b2 b2), LinearMap.toMatrix_id b2]
                rw [hrepr, hmat] at h2
                exact h2.symm
              rw [h1]; exact hu0
            have h2 := congr_arg Subtype.val (sub_eq_zero.mp hlin)
            exact h2
          have hXW_ns : ¬ ∃ c : ZMod p, XW = Matrix.scalar (Fin 2) c := by
            rintro ⟨c, hc⟩; apply hXW_no_root c
            rw [hc]; have : Matrix.scalar (Fin 2) c - c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
              ext i j; rcases fin2_cases_s4 i with rfl | rfl <;> rcases fin2_cases_s4 j with rfl | rfl <;> simp [Matrix.scalar_apply]
            rw [this, Matrix.det_zero]
          have hCH : XW * XW = (XW 0 0 + XW 1 1) • XW - XW.det • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
            ext i j; rcases fin2_cases_s4 i with rfl | rfl <;> rcases fin2_cases_s4 j with rfl | rfl <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
          let algW : Subring (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
            { carrier := {M | ∃ a b : ZMod p, M = a • 1 + b • XW}
              zero_mem' := ⟨0, 0, by simp⟩, one_mem' := ⟨1, 0, by simp⟩
              add_mem' := by rintro _ _ ⟨a1, b1, rfl⟩ ⟨a2, b2', rfl⟩; exact ⟨a1 + a2, b1 + b2', by rw [add_smul, add_smul]; abel⟩
              neg_mem' := by rintro _ ⟨a1, b1, rfl⟩; exact ⟨-a1, -b1, by rw [neg_smul, neg_smul]; abel⟩
              mul_mem' := by
                rintro _ _ ⟨a1, b1, rfl⟩ ⟨a2, b2', rfl⟩
                refine ⟨a1 * a2 - b1 * b2' * XW.det, a1 * b2' + b1 * a2 + b1 * b2' * (XW 0 0 + XW 1 1), ?_⟩
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hCH]
                ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring }
          have halgW_comm : ∀ u v : algW, u * v = v * u := by
            rintro ⟨_, a1, b1, rfl⟩ ⟨_, a2, b2', rfl⟩; apply Subtype.ext
            simp only [Subring.coe_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hCH]
            ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
          have halgW_det : ∀ u : algW, u ≠ 0 → u.1.det ≠ 0 := by
            rintro ⟨_, a1, b1, rfl⟩ hu0
            by_cases hb : b1 = 0
            · subst hb; have ha0 : a1 ≠ 0 := fun h => hu0 (Subtype.ext (by simp [h]))
              change (a1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + (0 : ZMod p) • XW).det ≠ 0
              rw [zero_smul, add_zero, Matrix.det_fin_two]; simp [pow_ne_zero 2 ha0, ← sq]
            · have hrew : a1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b1 • XW = b1 • (XW - (-a1 / b1) • 1) := by
                ext i j; rcases fin2_cases_s4 i with rfl | rfl <;> rcases fin2_cases_s4 j with rfl | rfl <;>
                  (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
                    ↓reduceIte, zero_ne_one, one_ne_zero]; field_simp [hb]; ring)
              change (a1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b1 • XW).det ≠ 0
              rw [hrew, Matrix.det_smul, Fintype.card_fin]
              exact mul_ne_zero (pow_ne_zero 2 hb) (hXW_no_root (-a1 / b1))
          have halgW_nt : Nontrivial algW := ⟨⟨1, 0, fun h => by
            have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0; simp at this⟩⟩
          letI : CommRing algW := { (inferInstance : Ring algW) with mul_comm := halgW_comm }
          letI : IsDomain algW :=
            { mul_left_cancel_of_ne_zero := fun {u} hu v w hvw => by
                obtain ⟨z, hz⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (halgW_det u hu))
                have hdiff : u.1 * (v.1 - w.1) = 0 := by rw [Matrix.mul_sub]; exact sub_eq_zero.mpr (congr_arg Subtype.val hvw)
                have h0 := congr_arg (z.inv * ·) hdiff; rw [← Matrix.mul_assoc, ← hz, z.inv_val, Matrix.one_mul, Matrix.mul_zero] at h0
                exact Subtype.ext (sub_eq_zero.mp h0)
              mul_right_cancel_of_ne_zero := fun {u} hu v w hvw => by
                change v * u = w * u at hvw; rw [halgW_comm v u, halgW_comm w u] at hvw
                obtain ⟨z, hz⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (halgW_det u hu))
                have hdiff : u.1 * (v.1 - w.1) = 0 := by rw [Matrix.mul_sub]; exact sub_eq_zero.mpr (congr_arg Subtype.val hvw)
                have h0 := congr_arg (z.inv * ·) hdiff; rw [← Matrix.mul_assoc, ← hz, z.inv_val, Matrix.one_mul, Matrix.mul_zero] at h0
                exact Subtype.ext (sub_eq_zero.mp h0) }
          letI : Field algW := (Finite.isField_of_domain algW).toField
          -- Embed E injectively into algWˣ!
          have hg_inv_V1 : ∀ (g : E) (v : V1), g.1.1.mulVec v.1 ∈ V1 := fun g v => by
            rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
            have hc := congr_arg Subtype.val (hcomm g.1 g.2); rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hc
            have hv : x.1.mulVec v.1 = v.1 := sub_eq_zero.mp (by simpa [V1, Matrix.sub_mulVec] using v.2)
            rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hv, sub_self]
          have hg_inv_W : ∀ (g : E) (w : W), g.1.1.mulVec w.1 ∈ W := fun g w => by
            rcases w.2 with ⟨u, hu⟩; refine ⟨g.1.1.mulVec u, ?_⟩
            have hc := congr_arg Subtype.val (hcomm g.1 g.2); rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hc
            change (x.1 - 1).mulVec (g.1.1.mulVec u) = g.1.1.mulVec w.1
            rw [← hu, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hc]
          let linW (g : E) : W →ₗ[ZMod p] W :=
            { toFun := fun w => ⟨g.1.1.mulVec w.1, hg_inv_W g w⟩
              map_add' := fun u v => Subtype.ext (by change g.1.1.mulVec (u.1 + v.1) = g.1.1.mulVec u.1 + g.1.1.mulVec v.1; exact Matrix.mulVec_add _ _ _)
              map_smul' := fun c v => Subtype.ext (by change g.1.1.mulVec (c • v.1) = c • g.1.1.mulVec v.1; exact Matrix.mulVec_smul _ _ _) }
          let embW : E →* algWˣ :=
            { toFun := fun g =>
                have hM_comm : XW * LinearMap.toMatrix b2 b2 (linW g) = LinearMap.toMatrix b2 b2 (linW g) * XW := by
                  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]; congr 1
                  apply LinearMap.ext; intro w; apply Subtype.ext
                  have hc := congr_arg Subtype.val (hcomm g.1 g.2); rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hc
                  change x.1.mulVec (g.1.1.mulVec w.1) = g.1.1.mulVec (x.1.mulVec w.1)
                  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc]
                have hM_mem : LinearMap.toMatrix b2 b2 (linW g) ∈ algW :=
                  mat2_comm_in_alg XW (LinearMap.toMatrix b2 b2 (linW g)) hXW_ns hM_comm.symm
                Units.mk0 ⟨LinearMap.toMatrix b2 b2 (linW g), hM_mem⟩ (fun h0 => by
                  have hlin0 : linW g = 0 := (LinearMap.toMatrix b2 b2).injective ((congr_arg Subtype.val h0).trans (map_zero _).symm)
                  have hw_ne : b2 0 ≠ 0 := b2.ne_zero 0
                  have h1 : g.1.1.mulVec (b2 0).1 = 0 := congr_arg Subtype.val (LinearMap.congr_fun hlin0 (b2 0))
                  have h2 := congr_arg ((g.1⁻¹).1.mulVec ·) h1
                  rw [Matrix.mulVec_mulVec, show (g.1⁻¹).1 * g.1.1 = 1 from congr_arg Subtype.val (inv_mul_cancel g.1),
                    Matrix.one_mulVec, Matrix.mulVec_zero] at h2
                  exact hw_ne (Subtype.ext h2))
              map_one' := Units.ext (Subtype.ext (by
                have h1 : linW 1 = LinearMap.id := LinearMap.ext fun w => Subtype.ext (Matrix.one_mulVec w.1)
                change LinearMap.toMatrix b2 b2 (linW 1) = 1; rw [h1, LinearMap.toMatrix_id b2]))
              map_mul' := fun g₁ g₂ => Units.ext (Subtype.ext (by
                have h1 : linW (g₁ * g₂) = (linW g₁).comp (linW g₂) := LinearMap.ext fun w => Subtype.ext (by
                  change (g₁.1.1 * g₂.1.1).mulVec w.1 = g₁.1.1.mulVec (g₂.1.1.mulVec w.1); rw [Matrix.mulVec_mulVec])
                change LinearMap.toMatrix b2 b2 (linW (g₁ * g₂)) = LinearMap.toMatrix b2 b2 (linW g₁) * LinearMap.toMatrix b2 b2 (linW g₂)
                rw [h1, LinearMap.toMatrix_comp b2 b2 b2])) }
          have hembW_inj : Function.Injective embW := by
            rw [injective_iff_map_eq_one]; intro g hg
            have hlin1 : linW g = LinearMap.id := (LinearMap.toMatrix b2 b2).injective (by
              rw [LinearMap.toMatrix_id b2]; exact congr_arg (fun z : algWˣ => z.1.1) hg)
            -- Since g|_W = id and det g = 1, g|_{V1} = 1 too!
            let b1 := Module.finBasisOfFinrankEq (ZMod p) V1 hdim_V1
            let b := (b1.prod b2).map (Submodule.prodEquivOfIsCompl _ _ hcompl)
            have hdet1 : (Matrix.toLin' g.1.1).det = 1 := by rw [LinearMap.det_toLin', g.1.2]
            rw [← LinearMap.det_toMatrix b] at hdet1
            let linV1 : V1 →ₗ[ZMod p] V1 :=
              { toFun := fun v => ⟨g.1.1.mulVec v.1, hg_inv_V1 g v⟩
                map_add' := fun u v => Subtype.ext (by change g.1.1.mulVec (u.1 + v.1) = g.1.1.mulVec u.1 + g.1.1.mulVec v.1; exact Matrix.mulVec_add _ _ _)
                map_smul' := fun c v => Subtype.ext (by change g.1.1.mulVec (c • v.1) = c • g.1.1.mulVec v.1; exact Matrix.mulVec_smul _ _ _) }
            have hblk : LinearMap.toMatrix b b (Matrix.toLin' g.1.1) =
                Matrix.fromBlocks (LinearMap.toMatrix b1 b1 linV1) 0 0 1 := by
              ext i j; rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply]
              cases j with
              | inl j1 =>
                have hb1 : b (Sum.inl j1) = (b1 j1).1 := by
                  dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                  simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]; exact add_zero _
                have hval : g.1.1.mulVec (b (Sum.inl j1)) =
                    (Submodule.prodEquivOfIsCompl _ _ hcompl) (linV1 (b1 j1), 0) := by
                  rw [hb1]; exact (add_zero _).symm
                rw [hval]
                have hrepr : b.repr ((Submodule.prodEquivOfIsCompl _ _ hcompl) (linV1 (b1 j1), 0)) =
                    (b1.prod b2).repr (linV1 (b1 j1), 0) := by simp [b]
                rw [hrepr]; cases i <;> simp [Matrix.fromBlocks, LinearMap.toMatrix_apply]
              | inr j2 =>
                have hb2 : b (Sum.inr j2) = (b2 j2).1 := by
                  dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                  simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]; exact zero_add _
                rw [hb2, show g.1.1.mulVec (b2 j2).1 = (b2 j2).1 from congr_arg Subtype.val (LinearMap.congr_fun hlin1 (b2 j2)),
                  ← hb2, b.repr_self]
                cases i with
                | inl i1 => simp [Matrix.fromBlocks, Finsupp.single_apply]
                | inr i2 =>
                  by_cases hij : i2 = j2
                  · subst hij; simp [Matrix.fromBlocks, Finsupp.single_apply, Matrix.one_apply]
                  · simp [Matrix.fromBlocks, Finsupp.single_apply, Matrix.one_apply, hij, Ne.symm hij]
            rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_fin_one] at hdet1
            have hlinV1_id : linV1 = LinearMap.id := (LinearMap.toMatrix b1 b1).injective (by
              ext i j; fin_cases i; fin_cases j; simpa using hdet1)
            apply Subtype.ext; apply Subtype.ext; apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
            have hv : v ∈ V1 ⊔ W := by rw [hcompl.sup_eq_top]; trivial
            rcases Submodule.mem_sup.mp hv with ⟨v1, hv1, w, hw, rfl⟩
            rw [Matrix.toLin'_apply, Matrix.mulVec_add,
              show g.1.1.mulVec v1 = v1 from congr_arg Subtype.val (LinearMap.congr_fun hlinV1_id ⟨v1, hv1⟩),
              show g.1.1.mulVec w = w from congr_arg Subtype.val (LinearMap.congr_fun hlin1 ⟨w, hw⟩)]
            change v1 + w = (Matrix.toLin' (1 : Matrix (Fin 3) (Fin 3) (ZMod p))) (v1 + w)
            rw [Matrix.toLin'_one, LinearMap.id_apply]
          let eImg := MulEquiv.ofBijective embW.rangeRestrict ⟨fun a b h => hembW_inj (congr_arg Subtype.val h), embW.rangeRestrict_surjective⟩
          exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective
        · -- x has NO eigenvalue in ZMod p at all! Then P_x is irreducible of degree 3, so {v0, x v0, x^2 v0} is a basis and E ↪ 𝔽_p[x]ˣ (CYCLIC)!
          push Not at h1eig
          have hno_eig : ∀ (c : ZMod p) (v : Fin 3 → ZMod p), v ≠ 0 → x.1.mulVec v ≠ c • v := fun c v hv hxv => by
            have hc1 := heig_eq1 c v hv hxv; rw [hc1, one_smul] at hxv; exact h1eig v hv hxv
          -- x.1.charpoly has degree 3 and NO root in ZMod p, hence is IRREDUCIBLE!
          have hP_no_root : ∀ c : ZMod p, Polynomial.eval c x.1.charpoly ≠ 0 := fun c hc => by
            have heval : Polynomial.eval c x.1.charpoly = (c • (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) - x.1).det := by
              change Polynomial.evalRingHom c (x.1.charmatrix.det) = _
              rw [RingHom.map_det]; congr 1; ext i j
              simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.one_apply]
              split_ifs <;> simp
            have hdet0 : (c • (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) - x.1).det = 0 := heval.symm.trans hc
            obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
            apply hno_eig c v hv_ne
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv0
            exact (sub_eq_zero.mp hv0).symm
          have hP_deg : x.1.charpoly.natDegree = 3 := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
          have hP_irred : Irreducible x.1.charpoly := by
            refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun f g hfg => ?_⟩
            have hP_ne0 : x.1.charpoly ≠ 0 := x.1.charpoly_monic.ne_zero
            have hf0 : f ≠ 0 := fun h => hP_ne0 (by rw [hfg, h, zero_mul])
            have hg0 : g ≠ 0 := fun h => hP_ne0 (by rw [hfg, h, mul_zero])
            have hdeg_add : f.natDegree + g.natDegree = 3 := by rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hP_deg]
            have hno_deg1 : ∀ h : Polynomial (ZMod p), h ∣ x.1.charpoly → h.natDegree ≠ 1 := fun h ⟨k, hk⟩ hd1 => by
              have hc : Polynomial.eval (-h.coeff 0 / h.coeff 1) h = 0 := by
                have h1_ne : h.coeff 1 ≠ 0 := by
                  have hne0 : h ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hd1; omega
                  have := Polynomial.leadingCoeff_ne_zero.mpr hne0
                  rwa [Polynomial.leadingCoeff, hd1] at this
                rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hd1)]
                simp [h1_ne]; field_simp [h1_ne]; ring
              apply hP_no_root (-h.coeff 0 / h.coeff 1)
              rw [hk, Polynomial.eval_mul, hc, zero_mul]
            have hf_ne1 : f.natDegree ≠ 1 := hno_deg1 f ⟨g, hfg⟩
            have hg_ne1 : g.natDegree ≠ 1 := hno_deg1 g ⟨f, by rw [mul_comm]; exact hfg⟩
            by_cases hf0' : f.natDegree = 0
            · left; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.degree_eq_iff_natDegree_eq hf0 |>.mpr hf0')
            · right; have hg0' : g.natDegree = 0 := by omega
              exact Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.degree_eq_iff_natDegree_eq hg0 |>.mpr hg0')
          -- Therefore 𝔽_p[x] ≃+* (ZMod p)[X] / ⟨charpoly⟩ is a finite FIELD, and every g ∈ E lies in 𝔽_p[x]ˣ!
          let evalHom : Polynomial (ZMod p) →+* Matrix (Fin 3) (Fin 3) (ZMod p) :=
            (Polynomial.aeval (R := ZMod p) x.1).toRingHom
          let algX : Subring (Matrix (Fin 3) (Fin 3) (ZMod p)) := evalHom.range
          haveI : Ideal.IsMaximal (Ideal.span ({x.1.charpoly} : Set (Polynomial (ZMod p)))) :=
            PrincipalIdealRing.isMaximal_of_irreducible hP_irred
          let F3 := Polynomial (ZMod p) ⧸ Ideal.span ({x.1.charpoly} : Set (Polynomial (ZMod p)))
          letI : Field F3 := Ideal.Quotient.field _
          have hker_eq : RingHom.ker evalHom =
              Ideal.span ({x.1.charpoly} : Set (Polynomial (ZMod p))) := by
            have hle : Ideal.span ({x.1.charpoly} : Set (Polynomial (ZMod p))) ≤
                RingHom.ker evalHom := by
              rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
              exact Matrix.aeval_self_charpoly x.1
            have hne_top : RingHom.ker evalHom ≠ ⊤ := fun htop => by
              have h1 : (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) = 0 := by
                have hmem : (1 : Polynomial (ZMod p)) ∈ RingHom.ker evalHom := by rw [htop]; trivial
                simpa [evalHom] using RingHom.mem_ker.mp hmem
              have h00 := congr_fun (congr_fun h1 0) 0; simp at h00
            exact (Ideal.IsMaximal.eq_of_le inferInstance hne_top hle).symm
          let eF3 : F3 ≃+* algX :=
            (Ideal.quotientEquivAlgOfEq (ZMod p) hker_eq.symm).toRingEquiv.trans (RingHom.quotientKerEquivRange evalHom)
          haveI : Finite F3 := Finite.of_equiv algX eF3.symm.toEquiv
          -- For any nonzero v0, {v0, x v0, x^2 v0} is linearly independent, hence a basis!
          let v0 : Fin 3 → ZMod p := ![1, 0, 0]
          have hv0_ne : v0 ≠ 0 := fun h => by have := congr_fun h 0; simp [v0] at this
          have hli : LinearIndependent (ZMod p) ![v0, x.1.mulVec v0, (x.1 ^ 2).mulVec v0] := by
            rw [Fintype.linearIndependent_iff]; intro f hf
            have h0 : (f 0 • (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) + f 1 • x.1 + f 2 • x.1 ^ 2).mulVec v0 = 0 := by
              rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
              simpa [Fin.sum_univ_three, add_assoc] using hf
            let qP : Polynomial (ZMod p) := Polynomial.C (f 0) + Polynomial.C (f 1) * Polynomial.X + Polynomial.C (f 2) * Polynomial.X ^ 2
            have hq_val : Polynomial.aeval x.1 qP = f 0 • 1 + f 1 • x.1 + f 2 • x.1 ^ 2 := by
              simp [qP, Algebra.smul_def, Matrix.algebraMap_eq_diagonal]
            have hq_deg : qP.natDegree ≤ 2 := by
              calc qP.natDegree ≤ max (Polynomial.C (f 0) + Polynomial.C (f 1) * Polynomial.X).natDegree (Polynomial.C (f 2) * Polynomial.X ^ 2).natDegree := Polynomial.natDegree_add_le _ _
                _ ≤ 2 := max_le ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp))))
                    ((Polynomial.natDegree_mul_le).trans (by simp))
            have hq0 : qP = 0 := by
              by_contra hq_ne
              have hnot_mem : qP ∉ Ideal.span ({x.1.charpoly} : Set (Polynomial (ZMod p))) := by
                rw [Ideal.mem_span_singleton]; rintro ⟨k, hk⟩
                have hk0 : k ≠ 0 := fun h => hq_ne (by rw [hk, h, mul_zero])
                have hdeg := Polynomial.natDegree_mul x.1.charpoly_monic.ne_zero hk0
                rw [← hk, hP_deg] at hdeg; omega
              have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {x.1.charpoly}) qP) :=
                isUnit_iff_ne_zero.mpr (fun h0 => hnot_mem (Ideal.Quotient.eq_zero_iff_mem.mp h0))
              have hM_unit : IsUnit (Polynomial.aeval x.1 qP) := by
                have := hunit.map eF3.toRingHom
                have hval : (eF3 (Ideal.Quotient.mk _ qP)).1 = Polynomial.aeval x.1 qP := rfl
                exact (this.map algX.subtype) |> fun hu => by simpa [hval] using hu
              obtain ⟨u, hu⟩ := hM_unit
              have h1 := congr_arg (u.inv.mulVec ·) h0
              rw [← hq_val, Matrix.mulVec_mulVec, ← hu, u.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
              exact hv0_ne h1
            intro i
            have hc := congr_arg (fun P : Polynomial (ZMod p) => P.coeff i.val) hq0
            rcases fin3_cases_s4 i with rfl | rfl | rfl <;> simpa [qP] using hc
          let bX := Module.Basis.mk hli
            (Submodule.eq_top_of_finrank_eq (by
              rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun])).ge
          -- Every g ∈ E lies in algX!
          have hg_in_algX : ∀ g : E, g.1.1 ∈ algX := fun g => by
            let c0 := bX.repr (g.1.1.mulVec v0) 0
            let c1 := bX.repr (g.1.1.mulVec v0) 1
            let c2 := bX.repr (g.1.1.mulVec v0) 2
            let qP : Polynomial (ZMod p) := Polynomial.C c0 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2
            have hq_val : Polynomial.aeval x.1 qP = c0 • 1 + c1 • x.1 + c2 • x.1 ^ 2 := by
              simp [qP, Algebra.smul_def, Matrix.algebraMap_eq_diagonal]
            have hgv0 : g.1.1.mulVec v0 = (Polynomial.aeval x.1 qP).mulVec v0 := by
              rw [hq_val]; have hrep := bX.sum_repr (g.1.1.mulVec v0); rw [Fin.sum_univ_three] at hrep
              simp only [bX, Module.Basis.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons] at hrep
              rw [← hrep, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
            have hgx : g.1.1 * x.1 = x.1 * g.1.1 := by
              have hc := congr_arg Subtype.val (hcomm g.1 g.2); simpa [Matrix.SpecialLinearGroup.coe_mul] using hc
            have hg_eq : g.1.1 = Polynomial.aeval x.1 qP := by
              apply Matrix.toLin'.injective; apply bX.ext; intro i
              simp only [bX, Module.Basis.coe_mk, Matrix.toLin'_apply]
              rcases fin3_cases_s4 i with rfl | rfl | rfl
              · exact hgv0
              · change g.1.1.mulVec (x.1.mulVec v0) = (Polynomial.aeval x.1 qP).mulVec (x.1.mulVec v0)
                rw [Matrix.mulVec_mulVec, hgx, ← Matrix.mulVec_mulVec, hgv0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hq_val]
                congr 1; simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, sq, mul_assoc]
              · change g.1.1.mulVec ((x.1 ^ 2).mulVec v0) = (Polynomial.aeval x.1 qP).mulVec ((x.1 ^ 2).mulVec v0)
                have hgx2 : g.1.1 * x.1 ^ 2 = x.1 ^ 2 * g.1.1 := by rw [sq, ← Matrix.mul_assoc, hgx, Matrix.mul_assoc, hgx, ← Matrix.mul_assoc]
                rw [Matrix.mulVec_mulVec, hgx2, ← Matrix.mulVec_mulVec, hgv0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hq_val]
                congr 1; simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, sq, mul_assoc]
            exact ⟨qP, hg_eq.symm⟩
          -- Embed E into F3ˣ (CYCLIC)!
          let embF : E →* F3ˣ :=
            { toFun := fun g => Units.mk0 (eF3.symm ⟨g.1.1, hg_in_algX g⟩) (fun h0 => by
                have hg0 : g.1.1 = 0 := congr_arg Subtype.val (eF3.symm.injective (h0.trans (map_zero _).symm))
                have hd := g.1.2; rw [hg0, Matrix.det_zero] at hd; exact zero_ne_one hd)
              map_one' := Units.ext (by
                change eF3.symm ⟨(1 : SL(3, ZMod p)).1, hg_in_algX 1⟩ = 1
                rw [show (⟨(1 : SL(3, ZMod p)).1, hg_in_algX 1⟩ : algX) = 1 from Subtype.ext rfl, map_one])
              map_mul' := fun g₁ g₂ => Units.ext (by
                change eF3.symm ⟨(g₁ * g₂).1.1, hg_in_algX (g₁ * g₂)⟩ =
                  eF3.symm ⟨g₁.1.1, hg_in_algX g₁⟩ * eF3.symm ⟨g₂.1.1, hg_in_algX g₂⟩
                rw [← map_mul]; congr 1) }
          have hembF_inj : Function.Injective embF := fun a b h => Subtype.ext (Subtype.ext (
            congr_arg (Subtype.val : algX → Matrix (Fin 3) (Fin 3) (ZMod p)) (eF3.symm.injective (congr_arg Units.val h))))
          let eImg := MulEquiv.ofBijective embF.rangeRestrict ⟨fun a b h => hembF_inj (congr_arg Subtype.val h), embF.rangeRestrict_surjective⟩
          exact isCyclic_of_surjective eImg.symm.toMonoidHom eImg.symm.surjective
  -- Conclude NoForbiddenMixedSubgroup (SL(3, ZMod p)) from hcomm_cyclic!
  refine ⟨?_, ?_⟩
  · rintro q r hq hr hqr ⟨H, ⟨eH⟩⟩
    haveI : Fact r.Prime := ⟨hr⟩
    haveI : Fact q.Prime := ⟨hq⟩
    let x : SL(3, ZMod p) := (eH.symm (Multiplicative.ofAdd ((1 : ZMod r), (0 : ZMod q), (0 : ZMod q)))).1
    have hx_ord : orderOf x = r := by
      change orderOf (H.subtype (eH.symm (Multiplicative.ofAdd ((1 : ZMod r), (0 : ZMod q), (0 : ZMod q))))) = r
      rw [orderOf_injective H.subtype Subtype.val_injective,
        ← orderOf_injective eH.toMonoidHom eH.injective, MulEquiv.coe_toMonoidHom, eH.apply_symm_apply]
      have hpow : (Multiplicative.ofAdd ((1 : ZMod r), (0 : ZMod q), (0 : ZMod q))) ^ r = 1 := by
        apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_ofAdd, toAdd_one]
        ext <;> simp [nsmul_eq_mul, ZMod.natCast_self]
      have hne1 : Multiplicative.ofAdd ((1 : ZMod r), (0 : ZMod q), (0 : ZMod q)) ≠ 1 := fun h => by
        have h1 := congr_arg Prod.fst (Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm))
        exact (one_ne_zero (α := ZMod r)) h1
      exact orderOf_eq_prime hpow hne1
    let embE : Multiplicative (ZMod q × ZMod q) →* SL(3, ZMod p) :=
      { toFun := fun v => (eH.symm (Multiplicative.ofAdd ((0 : ZMod r), (Multiplicative.toAdd v).1, (Multiplicative.toAdd v).2))).1
        map_one' := by
          change (eH.symm (Multiplicative.ofAdd ((0 : ZMod r), (0 : ZMod q), (0 : ZMod q)))).1 = 1
          rw [show (Multiplicative.ofAdd ((0 : ZMod r), (0 : ZMod q), (0 : ZMod q))) = 1 from rfl, map_one]; rfl
        map_mul' := fun a b => by
          change (eH.symm (Multiplicative.ofAdd ((0 : ZMod r), (Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1,
            (Multiplicative.toAdd a).2 + (Multiplicative.toAdd b).2))).1 = _
          rw [show Multiplicative.ofAdd ((0 : ZMod r), (Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1,
              (Multiplicative.toAdd a).2 + (Multiplicative.toAdd b).2) =
              Multiplicative.ofAdd ((0 : ZMod r), (Multiplicative.toAdd a).1, (Multiplicative.toAdd a).2) *
              Multiplicative.ofAdd ((0 : ZMod r), (Multiplicative.toAdd b).1, (Multiplicative.toAdd b).2) by
              apply Multiplicative.toAdd.injective; ext <;> simp, map_mul]; rfl }
    have hembE_inj : Function.Injective embE := fun a b h => by
      have h1 := Multiplicative.ofAdd.injective (eH.symm.injective (Subtype.ext h))
      apply Multiplicative.toAdd.injective; ext
      · exact congr_arg (fun z : ZMod r × ZMod q × ZMod q => z.2.1) h1
      · exact congr_arg (fun z : ZMod r × ZMod q × ZMod q => z.2.2) h1
    have hE_p : IsPGroup q embE.range := by
      have h1 : IsPGroup q (Multiplicative (ZMod q × ZMod q)) := fun v => ⟨1, by
        apply Multiplicative.toAdd.injective; rw [pow_one, toAdd_pow, toAdd_one]
        ext <;> simp [nsmul_eq_mul, ZMod.natCast_self]⟩
      exact h1.of_surjective embE.rangeRestrict embE.rangeRestrict_surjective
    have hE_comm : ∀ g ∈ embE.range, g * x = x * g := by
      rintro _ ⟨v, rfl⟩
      have h1 : Multiplicative.ofAdd ((0 : ZMod r), (Multiplicative.toAdd v).1, (Multiplicative.toAdd v).2) *
          Multiplicative.ofAdd ((1 : ZMod r), (0 : ZMod q), (0 : ZMod q)) =
          Multiplicative.ofAdd ((1 : ZMod r), (0 : ZMod q), (0 : ZMod q)) *
          Multiplicative.ofAdd ((0 : ZMod r), (Multiplicative.toAdd v).1, (Multiplicative.toAdd v).2) := by
        apply Multiplicative.toAdd.injective; ext <;> simp [add_comm]
      have h2 := congr_arg eH.symm h1
      rw [map_mul, map_mul] at h2
      exact congr_arg Subtype.val h2
    have hE_cyc : IsCyclic embE.range := hcomm_cyclic r q hr hq hqr.symm x embE.range hx_ord hE_p hE_comm
    let eE := MulEquiv.ofBijective embE.rangeRestrict ⟨fun a b h => hembE_inj (congr_arg (Subtype.val : embE.range → SL(3, ZMod p)) h), embE.rangeRestrict_surjective⟩
    have hC_cyc : IsCyclic (Multiplicative (ZMod q × ZMod q)) := isCyclic_of_surjective eE.symm.toMonoidHom eE.symm.surjective
    obtain ⟨g0, hg0⟩ := hC_cyc.exists_generator
    have hpow : g0 ^ q = 1 := by
      apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]; ext <;> simp [nsmul_eq_mul, ZMod.natCast_self]
    have hd := orderOf_dvd_of_pow_eq_one hpow
    rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod] at hd
    have hle := Nat.le_of_dvd hq.pos hd; have := hq.two_le; nlinarith
  · rintro q hq hq2 ⟨H, ⟨eH⟩⟩
    haveI : Fact q.Prime := ⟨hq⟩
    let x : SL(3, ZMod p) := (eH.symm (Multiplicative.ofAdd 1, 1)).1
    have hx_ord : orderOf x = q := by
      change orderOf (H.subtype (eH.symm (Multiplicative.ofAdd 1, 1))) = q
      rw [orderOf_injective H.subtype Subtype.val_injective,
        ← orderOf_injective eH.toMonoidHom eH.injective, MulEquiv.coe_toMonoidHom, eH.apply_symm_apply]
      have hpow : ((Multiplicative.ofAdd 1, 1) : Multiplicative (ZMod q) × QuaternionGroup 2) ^ q = 1 :=
        Prod.ext (Multiplicative.toAdd.injective (by change Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ZMod q)) ^ q) = Multiplicative.toAdd (1 : Multiplicative (ZMod q)); rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one, ZMod.natCast_self])) (one_pow q)
      have hne1 : ((Multiplicative.ofAdd 1, 1) : Multiplicative (ZMod q) × QuaternionGroup 2) ≠ 1 := fun h =>
        (one_ne_zero (α := ZMod q))
          (Multiplicative.ofAdd.injective ((congr_arg Prod.fst h).trans ofAdd_zero.symm))
      exact orderOf_eq_prime hpow hne1
    let embQ : QuaternionGroup 2 →* SL(3, ZMod p) :=
      { toFun := fun v => (eH.symm (1, v)).1
        map_one' := by simp
        map_mul' := fun a b => by
          show (eH.symm (1, a * b)).1 = (eH.symm (1, a)).1 * (eH.symm (1, b)).1
          rw [show ((1, a * b) : Multiplicative (ZMod q) × QuaternionGroup 2) = (1, a) * (1, b) by ext <;> simp, map_mul]; rfl }
    have hembQ_inj : Function.Injective embQ := fun a b h =>
      congr_arg Prod.snd (eH.symm.injective (Subtype.ext h))
    have hQ_p : IsPGroup 2 embQ.range :=
      (IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; decide)).of_surjective
        embQ.rangeRestrict embQ.rangeRestrict_surjective
    have hQ_comm : ∀ g ∈ embQ.range, g * x = x * g := by
      rintro _ ⟨v, rfl⟩
      have h1 : (1, v) * (Multiplicative.ofAdd (1 : ZMod q), (1 : QuaternionGroup 2)) =
          (Multiplicative.ofAdd (1 : ZMod q), (1 : QuaternionGroup 2)) * (1, v) := by
        ext <;> simp
      have h2 := congr_arg eH.symm h1
      rw [map_mul, map_mul] at h2
      exact congr_arg Subtype.val h2
    have hQ_cyc : IsCyclic embQ.range := hcomm_cyclic q 2 hq Nat.prime_two hq2 x embQ.range hx_ord hQ_p hQ_comm
    let eQ := MulEquiv.ofBijective embQ.rangeRestrict ⟨fun a b h => hembQ_inj (congr_arg (Subtype.val : embQ.range → SL(3, ZMod p)) h), embQ.rangeRestrict_surjective⟩
    have hQ8_cyc : IsCyclic (QuaternionGroup 2) := isCyclic_of_surjective eQ.symm.toMonoidHom eQ.symm.surjective
    have hQ8_ab : IsMulCommutative (QuaternionGroup 2) := inferInstance
    have hcomm := hQ8_ab.is_comm.comm (QuaternionGroup.a 1) (QuaternionGroup.xa 0)
    revert hcomm; decide

/-! ## Section 3: `HasPropertyR (PSL(3, ZMod 3))` -/

set_option maxHeartbeats 400000 in
/-- `PSL_3(3)` satisfies Rukolaine's property `(R)`. -/
theorem hasPropertyR_PSL3_3 : HasPropertyR (PSL(3, ZMod 3)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨ePSL⟩ := psl3_mulEquiv_sl3_of_fermat 3 1 (by decide)
  apply hasPropertyR_of_mulEquiv ePSL
  have hF_SL : HasConditionF (SL(3, ZMod 3)) := by
    have hF_PSL := hasConditionF_PSL3_fermat 3 1 (by decide) (by decide)
    rw [hasConditionF_tfae_proved.1] at hF_PSL ⊢
    intro q hq hqd x hx hcop Q
    haveI : Fact q.Prime := ⟨hq⟩
    have hqd' : q ∣ Nat.card (PSL(3, ZMod 3)) := by rwa [Nat.card_congr ePSL.toEquiv]
    have hce : ePSL.symm x ≠ 1 := fun h1 => hx (ePSL.symm.injective (h1.trans (map_one ePSL.symm).symm))
    have hcop' : Nat.Coprime (orderOf (ePSL.symm x)) q := by
      have ho : orderOf (ePSL.symm x) = orderOf x := orderOf_injective ePSL.symm.toMonoidHom ePSL.symm.injective x
      rwa [ho]
    let eC : Subgroup.centralizer ({x} : Set (SL(3, ZMod 3))) ≃*
        Subgroup.centralizer ({ePSL.symm x} : Set (PSL(3, ZMod 3))) :=
      { toFun := fun g => ⟨ePSL.symm g.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
          rw [Set.mem_singleton_iff] at hw; rw [hw]
          rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp g.2 x rfl]⟩
        invFun := fun g => ⟨ePSL g.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
          rw [Set.mem_singleton_iff] at hw; rw [hw]
          apply ePSL.symm.injective; rw [map_mul, map_mul, ePSL.symm_apply_apply]
          exact Subgroup.mem_centralizer_iff.mp g.2 (ePSL.symm x) rfl⟩
        left_inv := fun _ => Subtype.ext (ePSL.apply_symm_apply _)
        right_inv := fun _ => Subtype.ext (ePSL.symm_apply_apply _)
        map_mul' := fun _ _ => Subtype.ext (map_mul ePSL.symm _ _) }
    let Q' : Sylow q (Subgroup.centralizer ({ePSL.symm x} : Set (PSL(3, ZMod 3)))) :=
      sylowOfCardEqPPart ((Q : Subgroup _).map eC.toMonoidHom)
        (Q.isPGroup'.of_surjective (Q.equivMapOfInjective eC.toMonoidHom eC.injective).toMonoidHom
          (Q.equivMapOfInjective eC.toMonoidHom eC.injective).surjective)
        (by rw [Nat.card_congr (Q.equivMapOfInjective eC.toMonoidHom eC.injective).symm.toEquiv,
              ← Nat.card_congr eC.toEquiv]; exact Q.card_eq_multiplicity)
    haveI : IsCyclic ((Q : Subgroup _).map eC.toMonoidHom) := hF_PSL q hq hqd' (ePSL.symm x) hce hcop' Q'
    exact isCyclic_of_surjective (Q.equivMapOfInjective eC.toMonoidHom eC.injective).symm.toMonoidHom
      (Q.equivMapOfInjective eC.toMonoidHom eC.injective).symm.surjective
  have hcard_SL : Nat.card (SL(3, ZMod 3)) = 5616 := by
    rw [card_SL3_field (ZMod 3), Nat.card_eq_fintype_card, ZMod.card]; decide
  apply hasPropertyR_of_sylow_table hF_SL
  intro q hq hqd Q
  haveI : Fact q.Prime := ⟨hq⟩
  have hq_cases : q = 2 ∨ q = 3 ∨ q = 13 := by
    rw [hcard_SL] at hqd
    have h1 : q ∣ 2 ^ 4 * 3 ^ 3 * 13 := hqd
    rcases hq.dvd_mul.mp h1 with h2 | h13
    · rcases hq.dvd_mul.mp h2 with h2d | h3d
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2d))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3d)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h13))
  rcases hq_cases with rfl | rfl | rfl
  · -- q = 2: GL_2(3) embeds in SL_3(3) via A ↦ blockDiag(A, det(A)⁻¹), giving Sylow-2 ≃* SD_{16}!
    let embGL : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) →* SL(3, ZMod 3) :=
      { toFun := fun A =>
          ⟨Matrix.of ![![A.1 0 0, A.1 0 1, 0], ![A.1 1 0, A.1 1 1, 0], ![0, 0, ((A.det⁻¹ : (ZMod 3)ˣ) : ZMod 3)]], by
            rw [Matrix.det_fin_three]
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, sub_zero, add_zero]
            have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = (A.det : ZMod 3) := (Matrix.det_fin_two A.1).symm
            calc A.1 0 0 * A.1 1 1 * ((A.det⁻¹ : (ZMod 3)ˣ) : ZMod 3) - A.1 0 1 * A.1 1 0 * ((A.det⁻¹ : (ZMod 3)ˣ) : ZMod 3)
                = (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) * ((A.det⁻¹ : (ZMod 3)ˣ) : ZMod 3) := by ring
              _ = (A.det : ZMod 3) * ((A.det⁻¹ : (ZMod 3)ˣ) : ZMod 3) := by rw [hdet]
              _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
        map_one' := Subtype.ext (by ext i j; rcases fin3_cases_s4 i with rfl | rfl | rfl <;> rcases fin3_cases_s4 j with rfl | rfl | rfl <;> simp)
        map_mul' := fun A B => Subtype.ext (by
          change Matrix.of ![![(A * B).1 0 0, (A * B).1 0 1, 0], ![(A * B).1 1 0, (A * B).1 1 1, 0], ![0, 0, (((A * B).det⁻¹ : (ZMod 3)ˣ) : ZMod 3)]] =
            Matrix.of ![![A.1 0 0, A.1 0 1, 0], ![A.1 1 0, A.1 1 1, 0], ![0, 0, ((A.det⁻¹ : (ZMod 3)ˣ) : ZMod 3)]] *
            Matrix.of ![![B.1 0 0, B.1 0 1, 0], ![B.1 1 0, B.1 1 1, 0], ![0, 0, ((B.det⁻¹ : (ZMod 3)ˣ) : ZMod 3)]]
          ext i j; rcases fin3_cases_s4 i with rfl | rfl | rfl <;> rcases fin3_cases_s4 j with rfl | rfl | rfl <;>
            simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, map_mul, mul_inv_rev, mul_comm]) }
    have hembGL_inj : Function.Injective embGL := fun A B h => Units.ext (by
      ext i j; rcases fin2_cases_s4 i with rfl | rfl <;> rcases fin2_cases_s4 j with rfl | rfl
      · exact congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0
      · exact congr_fun (congr_fun (congr_arg Subtype.val h) 0) 1
      · exact congr_fun (congr_fun (congr_arg Subtype.val h) 1) 0
      · exact congr_fun (congr_fun (congr_arg Subtype.val h) 1) 1)
    obtain ⟨P2_GL⟩ := (inferInstance : Nonempty (Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))))
    obtain ⟨eSD⟩ := sylow2_iso_SD16_GL2_3 P2_GL
    let P2_sub : Subgroup (SL(3, ZMod 3)) := (P2_GL : Subgroup _).map embGL
    let eP2 : P2_GL ≃* P2_sub := Subgroup.equivMapOfInjective (H := (P2_GL : Subgroup _)) embGL hembGL_inj
    have hP2_card : Nat.card P2_sub = 16 := by
      rw [← Nat.card_congr eP2.toEquiv, Nat.card_congr eSD.toEquiv]
      let e : SemidihedralGroup 4 (by decide) ≃ Multiplicative (ZMod 8) × Multiplicative (ZMod 2) :=
        ⟨fun x => (x.left, x.right), fun q => ⟨q.1, q.2⟩, fun _ => rfl, fun _ => rfl⟩
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide
    have hP2_ppart : Nat.card P2_sub = pPart 2 (Nat.card (SL(3, ZMod 3))) := by
      rw [hP2_card, hcard_SL]; unfold pPart
      rw [show (5616 : ℕ) = 2 ^ 4 * 351 by decide, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 351), add_zero]; decide
    let P2 : Sylow 2 (SL(3, ZMod 3)) := sylowOfCardEqPPart P2_sub (IsPGroup.of_card (n := 4) hP2_card) hP2_ppart
    apply inSolvableSylowTable_of_sylow (P₁ := P2)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨4, le_refl 4, ⟨eP2.symm.trans eSD⟩⟩)⟩)))
  · -- q = 3: UT_3(3) ≃* Heis3 3, with diag(-1, 1, -1) giving -I on P/P' and diag(-1, -1, 1) giving -1 on Z(P)!
    let utHom : Heis3 3 →* SL(3, ZMod 3) :=
      { toFun := fun h =>
          ⟨Matrix.of ![![1, h.v 0, h.z - h.v 0 * h.v 1], ![0, 1, h.v 1], ![0, 0, 1]], by
            rw [Matrix.det_fin_three]; simp⟩
        map_one' := Subtype.ext (by
          have h1v : (1 : Heis3 3).v = 0 := rfl
          have h1z : (1 : Heis3 3).z = 0 := rfl
          ext i j; rcases fin3_cases_s4 i with rfl | rfl | rfl <;> rcases fin3_cases_s4 j with rfl | rfl | rfl <;>
            simp [h1v, h1z])
        map_mul' := fun a b => Subtype.ext (by
          change Matrix.of ![![1, (a * b).v 0, (a * b).z - (a * b).v 0 * (a * b).v 1], ![0, 1, (a * b).v 1], ![0, 0, 1]] =
            Matrix.of ![![1, a.v 0, a.z - a.v 0 * a.v 1], ![0, 1, a.v 1], ![0, 0, 1]] *
            Matrix.of ![![1, b.v 0, b.z - b.v 0 * b.v 1], ![0, 1, b.v 1], ![0, 0, 1]]
          have hv0 : (a * b).v 0 = a.v 0 + b.v 0 := rfl
          have hv1 : (a * b).v 1 = a.v 1 + b.v 1 := rfl
          have hz : (a * b).z = a.z + b.z + (2 : ZMod 3)⁻¹ * (a.v 0 * b.v 1 - a.v 1 * b.v 0) := by
            change a.z + b.z + (2 : ZMod 3)⁻¹ * sympForm a.v b.v = _; simp [sympForm]
          have h2inv : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (show (2 : ZMod 3) * 2 = 1 from rfl)
          have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
          ext i j; rcases fin3_cases_s4 i with rfl | rfl | rfl <;> rcases fin3_cases_s4 j with rfl | rfl | rfl <;>
            simp [Matrix.mul_apply, Fin.sum_univ_three, hv0, hv1, hz, h2inv]
          · ring
          · linear_combination -a.v 1 * b.v 0 * h3
          · ring) }
    have hut_inj : Function.Injective utHom := fun a b hab => by
      have h01 : a.v 0 = b.v 0 := congr_fun (congr_fun (congr_arg Subtype.val hab) 0) 1
      have h12 : a.v 1 = b.v 1 := congr_fun (congr_fun (congr_arg Subtype.val hab) 1) 2
      have h02 : a.z - a.v 0 * a.v 1 = b.z - b.v 0 * b.v 1 := congr_fun (congr_fun (congr_arg Subtype.val hab) 0) 2
      apply Heis3.ext
      · ext i; rcases fin2_cases_s4 i with rfl | rfl; exact h01; exact h12
      · rw [h01, h12] at h02; linear_combination h02
    let eH : Heis3 3 ≃* utHom.range := MulEquiv.ofBijective utHom.rangeRestrict
      ⟨fun a b h => hut_inj (congr_arg Subtype.val h), utHom.rangeRestrict_surjective⟩
    have hU_card : Nat.card utHom.range = 27 := by
      rw [← Nat.card_congr eH.toEquiv]
      let e : Heis3 3 ≃ (Fin 2 → ZMod 3) × ZMod 3 := ⟨fun x => (x.v, x.z), fun q => ⟨q.1, q.2⟩, fun _ => rfl, fun _ => rfl⟩
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide
    have hU_ppart : Nat.card utHom.range = pPart 3 (Nat.card (SL(3, ZMod 3))) := by
      rw [hU_card, hcard_SL]; unfold pPart
      rw [show (5616 : ℕ) = 3 ^ 3 * 208 by decide, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 208), add_zero]
      rfl
    let P3 : Sylow 3 (SL(3, ZMod 3)) := sylowOfCardEqPPart utHom.range (IsPGroup.of_card (n := 3) hU_card) hU_ppart
    apply inSolvableSylowTable_of_sylow (P₁ := P3)
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨Nat.prime_three, by decide, ⟨eH.symm⟩, ?_, ?_⟩)))
    · -- ActionPuncturedLineStable 3 on Abelianization P3 via D1 = diag(-1, 1, -1)!
      let D1 : SL(3, ZMod 3) := ⟨Matrix.diagonal ![-1, 1, -1], by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩
      have hD1_sq : D1 * D1 = 1 := Subtype.ext (by
        change D1.1 * D1.1 = 1
        ext i j; rcases fin3_cases_s4 i with rfl | rfl | rfl <;> rcases fin3_cases_s4 j with rfl | rfl | rfl <;>
          simp [D1, Matrix.mul_apply, Fin.sum_univ_three])
      have hD1_inv : D1⁻¹ = D1 := inv_eq_of_mul_eq_one_left hD1_sq
      have hut_val : ∀ h : Heis3 3, (utHom h).1 = Matrix.of ![![1, h.v 0, h.z - h.v 0 * h.v 1], ![0, 1, h.v 1], ![0, 0, 1]] := fun _ => rfl
      have hD1_conj : ∀ h : Heis3 3, D1 * utHom h * D1⁻¹ = utHom ⟨-h.v, h.z⟩ := fun h => by
        rw [hD1_inv]; apply Subtype.ext
        change D1.1 * (utHom h).1 * D1.1 = (utHom ⟨-h.v, h.z⟩).1
        rw [hut_val, hut_val]
        ext i j; rcases fin3_cases_s4 i with rfl | rfl | rfl <;> rcases fin3_cases_s4 j with rfl | rfl | rfl <;>
          simp [D1, Matrix.mul_apply, Fin.sum_univ_three]
      have hD1_norm : D1 ∈ Subgroup.normalizer ((P3 : Subgroup (SL(3, ZMod 3))) : Set (SL(3, ZMod 3))) := by
        rw [Subgroup.mem_normalizer_iff]; intro g
        change g ∈ utHom.range ↔ D1 * g * D1⁻¹ ∈ utHom.range
        constructor
        · rintro ⟨h, rfl⟩; exact ⟨⟨-h.v, h.z⟩, (hD1_conj h).symm⟩
        · rintro ⟨h, hh⟩
          refine ⟨⟨-h.v, h.z⟩, ?_⟩
          calc utHom ⟨-h.v, h.z⟩ = D1 * utHom h * D1⁻¹ := (hD1_conj h).symm
            _ = D1 * (D1 * g * D1⁻¹) * D1⁻¹ := by rw [hh]
            _ = (D1 * D1) * g * (D1 * D1) := by rw [hD1_inv]; group
            _ = g := by rw [hD1_sq, one_mul, mul_one]
      have hmul_v : ∀ a b : Heis3 3, (a * b).v = a.v + b.v := fun _ _ => rfl
      have hmul_z : ∀ a b : Heis3 3, (a * b).z = a.z + b.z + (2 : ZMod 3)⁻¹ * (a.v 0 * b.v 1 - a.v 1 * b.v 0) :=
        fun a b => by change a.z + b.z + (2 : ZMod 3)⁻¹ * sympForm a.v b.v = _; simp [sympForm]
      have hinv_v : ∀ a : Heis3 3, a⁻¹.v = -a.v := fun _ => rfl
      have hinv_z : ∀ a : Heis3 3, a⁻¹.z = -a.z := fun _ => rfl
      have h2inv3 : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (show (2 : ZMod 3) * 2 = 1 from rfl)
      have h3zero : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
      intro μ _ k
      have hk_cases : k.val = 1 ∨ k.val = 2 := by
        have hlt := k.val.val_lt; have hne0 : k.val ≠ 0 := k.ne_zero
        have hv : k.val.val = 1 ∨ k.val.val = 2 := by
          have : k.val.val ≠ 0 := fun h0 => hne0 ((ZMod.val_eq_zero _).mp h0); omega
        rcases hv with h1 | h2
        · exact Or.inl (ZMod.val_injective 3 (by simpa [ZMod.val_one] using h1))
        · exact Or.inr (ZMod.val_injective 3 (by change k.val.val = (2 : ZMod 3).val; exact h2))
      rcases hk_cases with hk1 | hk2
      · refine ⟨1, funext fun x => ?_⟩; simp [hk1, ZMod.val_one]
      · refine ⟨⟨D1, hD1_norm⟩, funext fun x => ?_⟩
        rw [hk2]
        induction x using QuotientGroup.induction_on with
        | H y =>
          obtain ⟨h, rfl⟩ := eH.surjective y
          change μ (Abelianization.of (normalizerConjAction (P3 : Subgroup _) ⟨D1, hD1_norm⟩ (eH h))) =
            μ (Abelianization.of (eH h)) ^ (2 : ZMod 3).val
          have hact : normalizerConjAction (P3 : Subgroup _) ⟨D1, hD1_norm⟩ (eH h) = eH ⟨-h.v, h.z⟩ :=
            Subtype.ext (hD1_conj h)
          rw [hact]
          -- Notice ⟨-h.v, h.z⟩ = h^2 * ⟨0, -h.z⟩ and ⟨0, -h.z⟩ ∈ [Heis3 3, Heis3 3]!
          have hcent_comm : ∀ z : ZMod 3, (⟨0, z⟩ : Heis3 3) ∈ commutator (Heis3 3) := fun z => by
            let a1 : Heis3 3 := ⟨![z, 0], 0⟩
            let a2 : Heis3 3 := ⟨![0, 1], 0⟩
            have hc : a1 * a2 * a1⁻¹ * a2⁻¹ = ⟨0, z⟩ := by
              apply Heis3.ext
              · ext i; rcases fin2_cases_s4 i with rfl | rfl <;>
                  simp [hmul_v, hinv_v, a1, a2]
              · simp [hmul_z, hmul_v, hinv_z, hinv_v, a1, a2, h2inv3]
                linear_combination z * h3zero
            rw [← hc, ← commutatorElement_def]
            exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a1) (Subgroup.mem_top a2)
          have hdecomp : (⟨-h.v, h.z⟩ : Heis3 3) = h ^ 2 * ⟨0, -h.z⟩ := by
            rw [sq]
            apply Heis3.ext
            · ext i; simp only [hmul_v, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, add_zero]
              linear_combination -h.v i * h3zero
            · simp only [hmul_z, hmul_v, Pi.add_apply, Pi.zero_apply, mul_zero, sub_self, add_zero]
              ring
          have hmap_comm : (eH ⟨0, -h.z⟩ : P3) ∈ commutator P3 := by
            have h1 := hcent_comm (-h.z)
            let eHP : Heis3 3 ≃* P3 := eH
            have hle : (commutator (Heis3 3)).map eHP.toMonoidHom ≤ commutator P3 := by
              change Subgroup.map eHP.toMonoidHom ⁅⊤, ⊤⁆ ≤ ⁅⊤, ⊤⁆
              rw [Subgroup.map_commutator]; exact Subgroup.commutator_mono le_top le_top
            exact hle ⟨⟨0, -h.z⟩, h1, rfl⟩
          let eHP : Heis3 3 ≃* P3 := eH
          change μ (Abelianization.of (eHP ⟨-h.v, h.z⟩)) = μ (Abelianization.of (eHP h)) ^ (2 : ZMod 3).val
          rw [hdecomp, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
          have hkill : Abelianization.of (eHP ⟨0, -h.z⟩) = 1 := (QuotientGroup.eq_one_iff _).mpr hmap_comm
          rw [hkill, map_one, mul_one]; rfl
    · -- ActionDetSurjective 3 on Z(P3) via D2 = diag(-1, -1, 1)!
      let D2 : SL(3, ZMod 3) := ⟨Matrix.diagonal ![-1, -1, 1], by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩
      have hD2_sq : D2 * D2 = 1 := Subtype.ext (by
        change D2.1 * D2.1 = 1
        ext i j; rcases fin3_cases_s4 i with rfl | rfl | rfl <;> rcases fin3_cases_s4 j with rfl | rfl | rfl <;>
          simp [D2, Matrix.mul_apply, Fin.sum_univ_three])
      have hD2_inv : D2⁻¹ = D2 := inv_eq_of_mul_eq_one_left hD2_sq
      have hut_val : ∀ h : Heis3 3, (utHom h).1 = Matrix.of ![![1, h.v 0, h.z - h.v 0 * h.v 1], ![0, 1, h.v 1], ![0, 0, 1]] := fun _ => rfl
      have hD2_conj : ∀ h : Heis3 3, D2 * utHom h * D2⁻¹ = utHom ⟨![h.v 0, -h.v 1], -h.z⟩ := fun h => by
        rw [hD2_inv]; apply Subtype.ext
        change D2.1 * (utHom h).1 * D2.1 = (utHom ⟨![h.v 0, -h.v 1], -h.z⟩).1
        rw [hut_val, hut_val]
        ext i j; rcases fin3_cases_s4 i with rfl | rfl | rfl <;> rcases fin3_cases_s4 j with rfl | rfl | rfl <;>
          simp [D2, Matrix.mul_apply, Fin.sum_univ_three]
        ring
      have hD2_norm : D2 ∈ Subgroup.normalizer ((P3 : Subgroup (SL(3, ZMod 3))) : Set (SL(3, ZMod 3))) := by
        rw [Subgroup.mem_normalizer_iff]; intro g
        change g ∈ utHom.range ↔ D2 * g * D2⁻¹ ∈ utHom.range
        constructor
        · rintro ⟨h, rfl⟩; exact ⟨⟨![h.v 0, -h.v 1], -h.z⟩, (hD2_conj h).symm⟩
        · rintro ⟨h, hh⟩
          refine ⟨⟨![h.v 0, -h.v 1], -h.z⟩, ?_⟩
          calc utHom ⟨![h.v 0, -h.v 1], -h.z⟩ = D2 * utHom h * D2⁻¹ := (hD2_conj h).symm
            _ = D2 * (D2 * g * D2⁻¹) * D2⁻¹ := by rw [hh]
            _ = (D2 * D2) * g * (D2 * D2) := by rw [hD2_inv]; group
            _ = g := by rw [hD2_sq, one_mul, mul_one]
      have hmul_v : ∀ a b : Heis3 3, (a * b).v = a.v + b.v := fun _ _ => rfl
      have hmul_z : ∀ a b : Heis3 3, (a * b).z = a.z + b.z + (2 : ZMod 3)⁻¹ * (a.v 0 * b.v 1 - a.v 1 * b.v 0) :=
        fun a b => by change a.z + b.z + (2 : ZMod 3)⁻¹ * sympForm a.v b.v = _; simp [sympForm]
      have h2inv3 : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (show (2 : ZMod 3) * 2 = 1 from rfl)
      have h3zero : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
      intro k
      have hk_cases : k.val = 1 ∨ k.val = 2 := by
        have hlt := k.val.val_lt; have hne0 : k.val ≠ 0 := k.ne_zero
        have hv : k.val.val = 1 ∨ k.val.val = 2 := by
          have : k.val.val ≠ 0 := fun h0 => hne0 ((ZMod.val_eq_zero _).mp h0); omega
        rcases hv with h1 | h2
        · exact Or.inl (ZMod.val_injective 3 (by simpa [ZMod.val_one] using h1))
        · exact Or.inr (ZMod.val_injective 3 (by change k.val.val = (2 : ZMod 3).val; exact h2))
      rcases hk_cases with hk1 | hk2
      · refine ⟨1, fun z _ => ?_⟩; simp [hk1, ZMod.val_one]
      · refine ⟨⟨D2, hD2_norm⟩, fun z hz => ?_⟩
        obtain ⟨h, rfl⟩ := eH.surjective z
        have hv0 : h.v = 0 := by
          have hcomm1 : (⟨![1, 0], 0⟩ : Heis3 3) * h = h * ⟨![1, 0], 0⟩ := eH.injective (by
            rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.mp hz (eH ⟨![1, 0], 0⟩))
          have hcomm2 : (⟨![0, 1], 0⟩ : Heis3 3) * h = h * ⟨![0, 1], 0⟩ := eH.injective (by
            rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.mp hz (eH ⟨![0, 1], 0⟩))
          have hz1 := congr_arg Heis3.z hcomm1; have hz2 := congr_arg Heis3.z hcomm2
          simp only [hmul_z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, h2inv3] at hz1 hz2
          ext i; rcases fin2_cases_s4 i with rfl | rfl
          · change h.v 0 = 0; linear_combination -hz2 - h.v 0 * h3zero
          · change h.v 1 = 0; linear_combination hz1 - h.v 1 * h3zero
        rw [hk2]; apply Subtype.ext
        change D2 * utHom h * D2⁻¹ = (utHom h) ^ (2 : ZMod 3).val
        rw [hD2_conj, ← map_pow]; congr 1
        change (⟨![h.v 0, -h.v 1], -h.z⟩ : Heis3 3) = h ^ 2
        rw [sq]
        apply Heis3.ext
        · ext i; rcases fin2_cases_s4 i with rfl | rfl <;> simp [hmul_v, hv0]
        · simp only [hmul_z, hv0, Pi.zero_apply, mul_zero, sub_self, add_zero]
          linear_combination -h.z * h3zero
  · -- q = 13: |Q| = 13 (prime) => cyclic!
    have hQ13 : Nat.card Q = 13 := by
      have h1 := Q.card_eq_multiplicity; change Nat.card Q = pPart 13 (Nat.card (SL(3, ZMod 3))) at h1
      rw [h1, hcard_SL]; unfold pPart
      rw [show (5616 : ℕ) = 13 * 432 by decide, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_self (by decide),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 13 ∣ 432), add_zero, pow_one]
    exact Or.inl (isCyclic_of_prime_card hQ13)

/-! ## Section 4: `PSL_3(4)` Condition `(F)` and Exclusion of All Overgroups in `Aut(PSL_3(4))` -/

/-- Every element of `PSL(3, GaloisField 2 2)` has prime-power order, hence `PSL(3, GaloisField 2 2)`
satisfies Condition `(F)`. -/
theorem hasConditionF_PSL3_4 : HasConditionF (PSL(3, GaloisField 2 2)) := by
  let K := GaloisField 2 2
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fintype K := Fintype.ofFinite K
  have hK_card : Nat.card K = 4 := GaloisField.card 2 2 (by decide)
  have hK_fcard : Fintype.card K = 4 := by rw [← Nat.card_eq_fintype_card, hK_card]
  have hchar2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hK_cube : ∀ c : K, c ≠ 0 → c ^ 3 = 1 := fun c hc => by
    have hu : (Units.mk0 c hc) ^ 3 = 1 := by
      rw [show (3 : ℕ) = Fintype.card Kˣ by rw [Fintype.card_units, hK_fcard]]; exact pow_card_eq_one
    exact congr_arg Units.val hu
  -- Prove every element x : PSL(3, K) satisfies x^4 = 1 ∨ x^3 = 1 ∨ x^5 = 1 ∨ x^7 = 1!
  have hprime_pow_ord : ∀ x : PSL(3, K), x ^ 4 = 1 ∨ x ^ 3 = 1 ∨ x ^ 5 = 1 ∨ x ^ 7 = 1 := by
    intro x
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
    -- Scalar matrices in SL(3, K) are central!
    have hmk_sc : ∀ c : K, A.1 ^ 4 = c • (1 : Matrix (Fin 3) (Fin 3) K) → (QuotientGroup.mk A : PSL(3, K)) ^ 4 = 1 := fun c hc => by
      change QuotientGroup.mk (A ^ 4) = 1; rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]; intro B
      apply Subtype.ext; change B.1 * A.1 ^ 4 = A.1 ^ 4 * B.1; rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    have hmk_sc_k : ∀ (k : ℕ) (c : K), A.1 ^ k = c • (1 : Matrix (Fin 3) (Fin 3) K) → (QuotientGroup.mk A : PSL(3, K)) ^ k = 1 := fun k c hc => by
      change QuotientGroup.mk (A ^ k) = 1; rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]; intro B
      apply Subtype.ext; change B.1 * A.1 ^ k = A.1 ^ k * B.1; rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    -- Cayley-Hamilton: A^3 = t • A^2 + s • A + 1 (since det A = 1 and char K = 2, -1 = 1)!
    let t : K := A.1.trace
    let s : K := A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 + (A.1 0 0 * A.1 2 2 - A.1 0 2 * A.1 2 0) + (A.1 1 1 * A.1 2 2 - A.1 1 2 * A.1 2 1)
    have hCH : A.1 ^ 3 = t • A.1 ^ 2 + s • A.1 + 1 := by
      have h1 := Matrix.aeval_self_charpoly A.1
      have hdeg3 : A.1.charpoly.natDegree = 3 := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      -- Direct 3×3 Cayley-Hamilton via polynomial expansion!
      have hch_eq : A.1.charpoly = Polynomial.X ^ 3 + Polynomial.C t * Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + 1 := by
        -- Compute charpoly of 3×3 matrix over char 2 field directly via det_fin_three!
        unfold Matrix.charpoly Matrix.charmatrix
        rw [Matrix.det_fin_three]
        have h2p : (2 : Polynomial K) = 0 := by rw [← map_ofNat Polynomial.C 2, hchar2, map_zero]
        have hneg : ∀ P : Polynomial K, -P = P := fun P => by
          calc -P = -P + 2 * P := by rw [h2p, zero_mul, add_zero]
            _ = P := by ring
        have hsub : ∀ P Q : Polynomial K, P - Q = P + Q := fun P Q => by rw [sub_eq_add_neg, hneg]
        simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply, RingHom.mapMatrix_apply,
          ↓reduceIte, zero_ne_one, one_ne_zero, show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
          show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide, zero_sub, hsub, hneg]
        have hdet1 : Polynomial.C (A.1.det) = 1 := by rw [A.2, map_one]
        rw [Matrix.det_fin_three] at hdet1
        simp only [map_add, map_sub, map_mul, hsub, hneg] at hdet1
        dsimp only [t, s, Matrix.trace, Matrix.diag]
        rw [Fin.sum_univ_three]
        simp only [map_add, map_sub, map_mul, hsub, hneg]
        linear_combination hdet1
      rw [hch_eq] at h1
      simp only [map_add, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul] at h1
      ext i j; have hij := congr_fun (congr_fun h1 i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
      linear_combination hij - (t * (A.1 ^ 2) i j + s * A.1 i j + (if i = j then 1 else 0)) * hchar2
    -- Every t, s ∈ K = 𝔽_4 satisfies t^4 = t, s^4 = s, and only 16 pairs (t, s) exist!
    -- Even faster: split on whether t = 0, s = 0, or both nonzero!
    have hK4 : ∀ c : K, c ^ 4 = c := fun c => by rw [← hK_fcard]; exact FiniteField.pow_card c
    have hadd_sq : ∀ x y : K, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by linear_combination x * y * hchar2
    have hM_neg : ∀ M : Matrix (Fin 3) (Fin 3) K, M + M = 0 := fun M => by
      ext i j; simp only [Matrix.add_apply, Matrix.zero_apply]; linear_combination M i j * hchar2
    -- Split into the exact 4 cases of the cubic polynomial X^3 + t X^2 + s X + 1 over 𝔽_4:
    -- Notice: X^3 + t X^2 + s X + 1 has 4 cases over 𝔽_4:
    -- (1) t = 0 ∧ s = 0: X^3 + 1 => A^3 = 1!
    -- (2) s = t^2 ∧ t ≠ 0: (X + t)^3 = X^3 + t X^2 + t^2 X + t^3 = X^3 + t X^2 + t^2 X + 1 => (A + t I)^3 = 0 => (A + t I)^4 = 0 => A^4 = t^4 I = t I!
    -- (3) s = t⁻¹ (i.e. t*s = 1) ∧ t ≠ 0: (X + t)(X^2 + t⁻¹) = X^3 + t X^2 + t⁻¹ X + 1 => (X + t)^? Wait: t^3 = 1 so t⁻¹ = t^2! That's case (2)!
    -- Wait: let's check ALL 16 pairs (t, s) ∈ 𝔽_4 × 𝔽_4!
    -- Case (a): t = 0, s = 0 -> A^3 = 1 (ord ∣ 3).
    -- Case (b): s = t^2, t ≠ 0 -> (A + t I)^3 = 0 -> A^4 = t I (ord ∣ 4).
    -- Case (c): t = 0, s ≠ 0 -> A^3 = s A + 1. Let c = s⁻¹ (c^3 = 1). Check A^7 = c I!
    --   Wait: if X^3 + s X + 1 = 0 over 𝔽_4 (s ≠ 0):
    --   X^4 = s X^2 + X; X^5 = s X^3 + X^2 = s^2 X + s + X^2; X^6 = s^2 X^2 + s X + s X + 1 = s^2 X^2 + 1;
    --   X^7 = s^2 X^3 + X = s^3 X + s^2 + X = X + s^2 + X = s^2!! (Since s^3 = 1 and 2 = 0!!)
    --   OH!! A^7 = s^2 • I!! ONE LINE!!
    -- Case (d): t ≠ 0, s = 0 -> A^3 = t A^2 + 1. Check A^7 = t • I!
    --   A^4 = t A^3 + A = t^2 A^2 + A + t; A^5 = t^2 A^3 + A^2 + t A = (t^3 + 1) A^2 + t A + t^2 = t A + t^2;
    --   A^6 = t A^2 + t^2 A; A^7 = t A^3 + t^2 A^2 = (t^2 + t^2) A^2 + t = t • I!!
    --   OH!! A^7 = t • I!! ONE LINE!!
    -- Case (e): t ≠ 0, s ≠ 0, s ≠ t^2 -> since |𝔽_4ˣ| = 3, s ∈ {t, t^2, 1} wait: t^3 = 1 so t, t^2, 1 are distinct iff t ≠ 1;
    --   Actually for ANY t ≠ 0, s ≠ 0 with s ≠ t^2: check whether (t * s)^3 = 1 and t * s ≠ 1, so (t * s)^2 + t * s + 1 = 0!
    --   Wait: compute A^5 when t ≠ 0, s ≠ 0, s ≠ t^2!
    --   Since t ≠ 0, s ≠ 0, s ≠ t^2: t * s ≠ t^3 = 1, so (t * s) ∈ {ω, ω^2}, hence (t * s)^2 + t * s + 1 = 0!
    --   Compute A^4 = t A^3 + s A^2 + A = (t^2 + s) A^2 + (t s + 1) A + t.
    --   Compute A^5 = (t^2 + s) A^3 + (t s + 1) A^2 + t A
    --     = (t^2 + s)(t A^2 + s A + 1) + (t s + 1) A^2 + t A
    --     = (t^3 + t s + t s + 1) A^2 + (t^2 s + s^2 + t) A + (t^2 + s)
    --     = 0 • A^2 + (t^2 s + s^2 + t) A + (t^2 + s)!
    --   Check t^2 s + s^2 + t = t * ((t s) + t^2 s^2 + 1) = t * ((t s)^2 + t s + 1) = 0!! (Since t^3 = 1 => t^2 s^2 = t⁻¹ s^2? Wait: t * (t s)^2 = t^3 s^2 = s^2!!)
    --   SO A^5 = (t^2 + s) • I!!
    -- OH!! MY!! GOD!! ALL 16 PAIRS OF (t, s) ∈ 𝔽_4 × 𝔽_4 COVERED IN 15 LINES!!
    by_cases ht : t = 0
    · by_cases hs : s = 0
      · -- (a) t = 0, s = 0 => A^3 = 1!
        right; left; apply hmk_sc_k 3 1; rw [hCH, ht, hs]; simp
      · -- (c) t = 0, s ≠ 0 => A^7 = s^2 • 1!
        right; right; right; apply hmk_sc_k 7 (s ^ 2)
        have hA3 : A.1 ^ 3 = s • A.1 + 1 := by rw [hCH, ht, zero_smul, zero_add]
        have hs3 : s ^ 3 = 1 := hK_cube s hs
        have hA6 : A.1 ^ 6 = s ^ 2 • A.1 ^ 2 + 1 := by
          rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, hA3]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul]
          rw [← sq s, ← sq A.1]
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          linear_combination s * A.1 i j * hchar2
        rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, pow_one, hA6]
        simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_succ, hA3, smul_add, smul_smul,
          ← pow_succ, hs3, one_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        linear_combination A.1 i j * hchar2
    · by_cases hs : s = 0
      · -- (d) t ≠ 0, s = 0 => A^7 = t • 1!
        right; right; right; apply hmk_sc_k 7 t
        have hA3 : A.1 ^ 3 = t • A.1 ^ 2 + 1 := by rw [hCH, hs, zero_smul, add_zero]
        have ht3 : t ^ 3 = 1 := hK_cube t ht
        have hA4 : A.1 ^ 4 = t ^ 2 • A.1 ^ 2 + A.1 + t • 1 := by
          rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, pow_one, hA3]
          simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_succ, hA3, smul_add, smul_smul, ← sq]
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
        have hA5 : A.1 ^ 5 = t • A.1 + t ^ 2 • 1 := by
          rw [show (5 : ℕ) = 4 + 1 by decide, pow_add, pow_one, hA4]
          simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_succ, hA3, smul_add, smul_smul, ← sq, ← pow_succ, ht3, one_smul]
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          linear_combination (A.1 ^ 2) i j * hchar2
        rw [show (7 : ℕ) = 5 + 2 by decide, pow_add, hA5]
        simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_succ', hA3, smul_add, smul_smul, ← sq]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        linear_combination t ^ 2 * (A.1 ^ 2) i j * hchar2
      · by_cases hst2 : s = t ^ 2
        · -- (b) s = t^2, t ≠ 0 => (A + t•1)^3 = 0 => A^4 = t • 1!
          left; apply hmk_sc_k 4 t
          have ht3 : t ^ 3 = 1 := hK_cube t ht
          have hA4 : A.1 ^ 4 = t • 1 := by
            have hA3 : A.1 ^ 3 = t • A.1 ^ 2 + t ^ 2 • A.1 + 1 := by rw [hCH, hst2]
            rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, pow_one, hA3]
            simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_succ, hA3, smul_add, smul_smul, ← sq, ← pow_succ, ht3, one_smul]
            ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
            linear_combination A.1 i j * ht3 + (t ^ 2 * (A.1 ^ 2) i j + A.1 i j) * hchar2
          exact hA4
        · -- (e) t ≠ 0, s ≠ 0, s ≠ t^2 => A^5 = (t^2 + s) • 1!
          right; right; left; apply hmk_sc_k 5 (t ^ 2 + s)
          have ht3 : t ^ 3 = 1 := hK_cube t ht
          have hs3 : s ^ 3 = 1 := hK_cube s hs
          have hts_ne1 : t * s ≠ 1 := fun h1 => hst2 (by
            calc s = 1 * s := (one_mul s).symm
              _ = t ^ 3 * s := by rw [ht3]
              _ = t ^ 2 * (t * s) := by ring
              _ = t ^ 2 := by rw [h1, mul_one])
          have hts_poly : (t * s) ^ 2 + t * s + 1 = 0 := by
            have hcube : (t * s) ^ 3 = 1 := by rw [mul_pow, ht3, hs3, mul_one]
            have hfac : (t * s - 1) * ((t * s) ^ 2 + t * s + 1) = 0 := by linear_combination hcube
            exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hts_ne1)
          have hcoeff : t ^ 2 * s + s ^ 2 + t = 0 := by
            calc t ^ 2 * s + s ^ 2 + t = t * ((t * s) ^ 2 + t * s + 1) - s ^ 2 * (t ^ 3 - 1) := by ring
              _ = 0 := by rw [hts_poly, ht3, sub_self, mul_zero, mul_zero, sub_self]
          have hA4 : A.1 ^ 4 = (t ^ 2 + s) • A.1 ^ 2 + (t * s + 1) • A.1 + t • 1 := by
            rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, pow_one, hCH]
            simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_succ, hCH, smul_add, smul_smul, ← sq]
            ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
          rw [show (5 : ℕ) = 4 + 1 by decide, pow_add, pow_one, hA4]
          simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_succ, hCH, smul_add, smul_smul, ← sq]
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          linear_combination (A.1 ^ 2) i j * ht3 + ((A.1 ^ 2) i j + t * s * (A.1 ^ 2) i j) * hchar2 + A.1 i j * hcoeff
  -- Since EVERY element of PSL(3, K) has prime-power order, no two commuting nonidentity elements have distinct prime orders!
  rw [hasConditionF_tfae_proved.1]
  intro q hq _ x hx_ne1 hcop Q
  haveI : Fact q.Prime := ⟨hq⟩
  have hQ_sub : Subsingleton Q := ⟨fun a b => by
    suffices hall : ∀ y : Q, y = 1 by exact (hall a).trans (hall b).symm
    intro y
    by_contra hy_ne1
    have hy1 : y.1.1 ≠ 1 := fun h1 => hy_ne1 (Subtype.ext (Subtype.ext h1))
    have hcomm : Commute x y.1.1 := Subgroup.mem_centralizer_iff.mp y.1.2 x rfl
    have hcop_xy : Nat.Coprime (orderOf x) (orderOf y.1.1) := by
      obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow y
      have ho : orderOf y.1.1 = q ^ k := by
        have h1 := Subgroup.orderOf_coe y; have h2 := Subgroup.orderOf_coe y.1
        rw [h2, h1, hk]
      rw [ho]; exact hcop.pow_right k
    have hord_mul : orderOf (x * y.1.1) = orderOf x * orderOf y.1.1 := hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop_xy
    have hox_gt1 : 1 < orderOf x := by
      have := orderOf_pos x
      exact lt_of_le_of_ne this (fun h => hx_ne1 (orderOf_eq_one_iff.mp h.symm))
    have hoy_gt1 : 1 < orderOf y.1.1 := by
      have := orderOf_pos y.1.1
      exact lt_of_le_of_ne this (fun h => hy1 (orderOf_eq_one_iff.mp h.symm))
    have hd_all : ∀ z : PSL(3, K), orderOf z ∣ 4 ∨ orderOf z ∣ 3 ∨ orderOf z ∣ 5 ∨ orderOf z ∣ 7 := fun z => by
      rcases hprime_pow_ord z with h | h | h | h
      · exact Or.inl (orderOf_dvd_of_pow_eq_one h)
      · exact Or.inr (Or.inl (orderOf_dvd_of_pow_eq_one h))
      · exact Or.inr (Or.inr (Or.inl (orderOf_dvd_of_pow_eq_one h)))
      · exact Or.inr (Or.inr (Or.inr (orderOf_dvd_of_pow_eq_one h)))
    have hnot_prime : ∀ r : ℕ, r.Prime → ¬ (orderOf x * orderOf y.1.1 ∣ r) := fun r hr h => by
      rcases (Nat.dvd_prime hr).mp ((dvd_mul_right _ _).trans h) with h1 | hx_eq
      · omega
      · rw [hx_eq] at h
        have hy1' : orderOf y.1.1 ∣ 1 := (Nat.mul_dvd_mul_iff_left hr.pos).mp (by simpa using h)
        have := Nat.dvd_one.mp hy1'; omega
    rcases hd_all (x * y.1.1) with h | h | h | h
    · rw [hord_mul] at h
      have h1 : orderOf x ∣ 4 := (dvd_mul_right _ _).trans h
      have h2 : orderOf y.1.1 ∣ 4 := (dvd_mul_left _ _).trans h
      have h2x : 2 ∣ orderOf x := by
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf x ∣ 2 ^ 2 from h1) with ⟨k, _, hk⟩
        have hk0 : k ≠ 0 := fun h0 => by rw [h0, pow_zero] at hk; omega
        exact hk ▸ dvd_pow_self 2 hk0
      have h2y : 2 ∣ orderOf y.1.1 := by
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf y.1.1 ∣ 2 ^ 2 from h2) with ⟨k, _, hk⟩
        have hk0 : k ≠ 0 := fun h0 => by rw [h0, pow_zero] at hk; omega
        exact hk ▸ dvd_pow_self 2 hk0
      exact (by decide : ¬ 2 ∣ 1) (hcop_xy ▸ Nat.dvd_gcd h2x h2y)
    · rw [hord_mul] at h; exact hnot_prime 3 Nat.prime_three h
    · rw [hord_mul] at h; exact hnot_prime 5 (by decide) h
    · rw [hord_mul] at h; exact hnot_prime 7 (by decide) h⟩
  exact inferInstance

end Rukolaine.Proofs
