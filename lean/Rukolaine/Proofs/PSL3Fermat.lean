/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring
public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.Prop42And43Matrix

/-!
# Exclusion of `PSL_3(p)` for Fermat Primes `p = 2^a + 1 ≥ 5` (Proposition 4.3(1))

This CFSG-free module proves `not_hasPropertyR_PSL3_fermat`: for every prime `p` with
`p - 1 = 2^a` and `a ≥ 2` (`p ≥ 5`), `PSL(3, ZMod p)` does not satisfy `(R)`.

The proof follows Proposition 4.3(1) of the paper: inducing a faithful linear character `λ`
of the line-stabilizer scalar `(ZMod p)ˣ` from `M = Stab(⟨e₃⟩)` to `SL(3, ZMod p) ≃* PSL(3, ZMod p)`
and restricting to `U = A²` (`A ≃* C_{2^a}²` the diagonal torus), we prove the exact closed-form
identity `⟨Res_U(χ), μ₁⟩_U = 9` (odd), contradicting `Res_U(χ) ∈ ℤ · 1_U + 2 · R(U)`
(Lemma 2.5(1)).
-/

@[expose] public section

noncomputable section

open scoped Classical MatrixGroups BigOperators

namespace Rukolaine.Proofs

private lemma fin3_cases_f (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · left; rfl
  · right; left; rfl
  · right; right; rfl

/-- For a prime `p` with `p - 1 = 2^a` (`a ≥ 2`), `SL(3, ZMod p)` has trivial center,
so `PSL(3, ZMod p) ≃* SL(3, ZMod p)`. -/
lemma psl3_mulEquiv_sl3_of_fermat (p a : ℕ) [Fact p.Prime] (hp : p - 1 = 2 ^ a) :
    Nonempty (PSL(3, ZMod p) ≃* SL(3, ZMod p)) := by
  have hZ_bot : Subgroup.center (SL(3, ZMod p)) = ⊥ := by
    rw [eq_bot_iff]; intro M hM
    rw [Subgroup.mem_center_iff] at hM
    let E01 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
    let E12 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
    let E10 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩
    let E21 : SL(3, ZMod p) := ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]], by rw [Matrix.det_fin_three]; simp⟩
    have hE01 : E01.1 * M.1 = M.1 * E01.1 := congr_arg Subtype.val (hM E01)
    have hE12 : E12.1 * M.1 = M.1 * E12.1 := congr_arg Subtype.val (hM E12)
    have hE10 : E10.1 * M.1 = M.1 * E10.1 := congr_arg Subtype.val (hM E10)
    have hE21 : E21.1 * M.1 = M.1 * E21.1 := congr_arg Subtype.val (hM E21)
    have h10 : M.1 1 0 = 0 := by have := congr_fun (congr_fun hE01 1) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_three] at this; linear_combination this
    have h20 : M.1 2 0 = 0 := by have := congr_fun (congr_fun hE01 2) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_three] at this; linear_combination this
    have h21 : M.1 2 1 = 0 := by have := congr_fun (congr_fun hE12 2) 2; simp [E12, Matrix.mul_apply, Fin.sum_univ_three] at this; linear_combination this
    have h01 : M.1 0 1 = 0 := by have := congr_fun (congr_fun hE10 0) 0; simp [E10, Matrix.mul_apply, Fin.sum_univ_three] at this; linear_combination this
    have h02 : M.1 0 2 = 0 := by have := congr_fun (congr_fun hE21 0) 1; simp [E21, Matrix.mul_apply, Fin.sum_univ_three] at this; linear_combination this
    have h12 : M.1 1 2 = 0 := by have := congr_fun (congr_fun hE21 1) 1; simp [E21, Matrix.mul_apply, Fin.sum_univ_three] at this; linear_combination this
    have hd01 : M.1 0 0 = M.1 1 1 := by
      have := congr_fun (congr_fun hE01 0) 1; simp [E01, Matrix.mul_apply, Fin.sum_univ_three, h01, h10] at this; linear_combination -this
    have hd12 : M.1 1 1 = M.1 2 2 := by
      have := congr_fun (congr_fun hE12 1) 2; simp [E12, Matrix.mul_apply, Fin.sum_univ_three, h12, h21] at this; linear_combination -this
    have hc3 : (M.1 0 0) ^ 3 = 1 := by
      have hdet := M.2; rw [Matrix.det_fin_three, h01, h02, h10, h12, h20, h21, ← hd12, ← hd01] at hdet
      have h3 : M.1 0 0 * (M.1 0 0 * M.1 0 0) = 1 := by linear_combination hdet
      rwa [← pow_three] at h3
    have hc_ne0 : M.1 0 0 ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide)] at hc3; exact zero_ne_one hc3
    let c : (ZMod p)ˣ := Units.mk0 (M.1 0 0) hc_ne0
    have hc_ord3 : orderOf c ∣ 3 := orderOf_dvd_of_pow_eq_one (Units.ext hc3)
    have hc_ord2a : orderOf c ∣ 2 ^ a := by
      rw [← hp, ← ZMod.card_units]; exact orderOf_dvd_card
    have hcop : Nat.Coprime 3 (2 ^ a) := (by decide : Nat.Coprime 3 2).pow_right a
    have hc1 : M.1 0 0 = 1 := congr_arg Units.val (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hc_ord3 hc_ord2a)))
    rw [Subgroup.mem_bot]; apply Subtype.ext; ext i j
    rcases fin3_cases_f i with rfl | rfl | rfl <;> rcases fin3_cases_f j with rfl | rfl | rfl <;>
      simp [h01, h02, h10, h12, h20, h21, ← hd12, ← hd01, hc1]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hZ_bot).trans QuotientGroup.quotientBot⟩

/-- `SL(3, K)` acts transitively on nonzero vectors `K^3 \ {0}` for any field `K`. -/
lemma sl3_transitive_on_nonzero {K : Type*} [Field K] (v : Fin 3 → K) (hv : v ≠ 0) :
    ∃ g : SL(3, K), g.1.mulVec ![0, 0, 1] = v := by
  by_cases h2 : v 2 ≠ 0
  · refine ⟨⟨Matrix.of ![![1, 0, v 0], ![0, (v 2)⁻¹, v 1], ![0, 0, v 2]], by
      rw [Matrix.det_fin_three]; simp [inv_mul_cancel₀ h2]⟩, ?_⟩
    ext i; rcases fin3_cases_f i with rfl | rfl | rfl <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · push Not at h2
    by_cases h1 : v 1 ≠ 0
    · refine ⟨⟨Matrix.of ![![1, 0, v 0], ![0, 0, v 1], ![0, -(v 1)⁻¹, 0]], by
        rw [Matrix.det_fin_three]; simp [inv_mul_cancel₀ h1, mul_inv_cancel₀ h1]⟩, ?_⟩
      ext i; rcases fin3_cases_f i with rfl | rfl | rfl <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h2]
    · push Not at h1
      have h0 : v 0 ≠ 0 := fun h00 => hv (by ext i; rcases fin3_cases_f i with rfl | rfl | rfl <;> assumption)
      refine ⟨⟨Matrix.of ![![0, 0, v 0], ![1, 0, 0], ![0, (v 0)⁻¹, 0]], by
        rw [Matrix.det_fin_three]; simp [inv_mul_cancel₀ h0, mul_inv_cancel₀ h0]⟩, ?_⟩
      ext i; rcases fin3_cases_f i with rfl | rfl | rfl <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1, h2]

set_option maxHeartbeats 800000 in
/-- **Proposition 4.3(1) (`PSL_3(p)` for Fermat primes `p = 2^a + 1 ≥ 5`)**:
`PSL(3, ZMod p)` does not satisfy `(R)`. -/
theorem not_hasPropertyR_PSL3_fermat (p a : ℕ) [Fact p.Prime] (ha : 2 ≤ a) (hp : p - 1 = 2 ^ a) :
    ¬ HasPropertyR (PSL(3, ZMod p)) := by
  intro hR_PSL
  obtain ⟨ePSL⟩ := psl3_mulEquiv_sl3_of_fermat p a hp
  have hR : HasPropertyR (SL(3, ZMod p)) := hasPropertyR_of_mulEquiv ePSL.symm hR_PSL
  have hPrime : p.Prime := Fact.out
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G := SL(3, ZMod p)
  -- Diagonal torus A ≃* (ZMod p)ˣ × (ZMod p)ˣ and square subgroup U = A^2!
  let mkDiag (x y : (ZMod p)ˣ) : G :=
    ⟨Matrix.diagonal ![(x : ZMod p), (y : ZMod p), ((x * y)⁻¹ : ZMod p)], by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_inv_eq_inv_val, Units.val_mul]
      exact mul_inv_cancel₀ (mul_ne_zero x.ne_zero y.ne_zero)⟩
  let diagHom : (ZMod p)ˣ × (ZMod p)ˣ →* G :=
    { toFun := fun q => mkDiag q.1 q.2
      map_one' := Subtype.ext (by
        ext i j; rcases fin3_cases_f i with rfl | rfl | rfl <;> rcases fin3_cases_f j with rfl | rfl | rfl <;>
          simp [mkDiag, Matrix.diagonal_apply])
      map_mul' := fun q₁ q₂ => Subtype.ext (by
        change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
        rcases fin3_cases_f i with rfl | rfl | rfl
        · simp only [Matrix.cons_val_zero, Prod.fst_mul, Units.val_mul]
        · simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, Prod.snd_mul, Units.val_mul]
        · simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.fst_mul, Prod.snd_mul,
            Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev]; ring) }
  have hdiag_inj : Function.Injective diagHom := fun q₁ q₂ h => by
    have hM : (diagHom q₁).1 = (diagHom q₂).1 := congr_arg Subtype.val h
    have h0 : (q₁.1 : ZMod p) = (q₂.1 : ZMod p) := by
      have := congr_fun (congr_fun hM 0) 0
      simp only [diagHom, mkDiag, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_apply, ↓reduceIte,
        Matrix.cons_val_zero] at this
      exact this
    have h1 : (q₁.2 : ZMod p) = (q₂.2 : ZMod p) := by
      have := congr_fun (congr_fun hM 1) 1
      simp only [diagHom, mkDiag, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_apply, ↓reduceIte,
        Matrix.cons_val_one, Matrix.head_cons] at this
      exact this
    exact Prod.ext (Units.ext h0) (Units.ext h1)
  let A : Subgroup G := diagHom.range
  let eA : (ZMod p)ˣ × (ZMod p)ˣ ≃* A :=
    MulEquiv.ofBijective diagHom.rangeRestrict ⟨fun a b h => hdiag_inj (congr_arg Subtype.val h), diagHom.rangeRestrict_surjective⟩
  have hA_card : Nat.card A = 2 ^ (2 * a) := by
    rw [← Nat.card_congr eA.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card_units, hp, ← pow_add, two_mul]
  have hA_p2 : IsPGroup 2 A := IsPGroup.of_card (n := 2 * a) hA_card
  have hA_ab : IsMulCommutative A := ⟨⟨fun x y => eA.symm.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have hA_nc : ¬ IsCyclic A := fun hcyc => by
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hg_pow : g ^ (2 ^ a) = 1 := eA.symm.injective (by
      rw [map_pow, map_one]; apply Prod.ext
      · change (eA.symm g).1 ^ (2 ^ a) = 1; rw [← hp, ← ZMod.card_units]; exact pow_card_eq_one
      · change (eA.symm g).2 ^ (2 ^ a) = 1; rw [← hp, ← ZMod.card_units]; exact pow_card_eq_one)
    have hle : Nat.card A ≤ 2 ^ a := by
      rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
      exact Nat.le_of_dvd (pow_pos (by decide) a) (orderOf_dvd_of_pow_eq_one hg_pow)
    rw [hA_card] at hle
    have hlt : 2 ^ a < 2 ^ (2 * a) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  -- Pick generator g0 of (ZMod p)ˣ (order 2^a ≥ 4) and faithful linear character λ : (ZMod p)ˣ →* ℂˣ!
  obtain ⟨g0, hg0⟩ := (inferInstance : IsCyclic (ZMod p)ˣ).exists_generator
  have hg0_ord : orderOf g0 = 2 ^ a := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_eq_fintype_card, ZMod.card_units, hp]
  let n : ℕ := 2 ^ a
  have hn_ge4 : 4 ≤ n := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha)
  have hn_pos : 0 < n := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  let ζu : ℂˣ := Units.mk0 ζ (Complex.exp_ne_zero _)
  have hζ_pow : ζ ^ n = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn_pos.ne')]; exact Complex.exp_two_pi_mul_I
  have hζu_pow : ζu ^ n = 1 := Units.ext (by simpa [ζu] using hζ_pow)
  have hζu_ord : orderOf ζu = n := by
    apply orderOf_eq_of_pow_and_pow_div_prime hn_pos hζu_pow
    intro q hq hqd h1
    have h1c : ζ ^ (n / q) = 1 := congr_arg Units.val h1
    dsimp only [ζ] at h1c; rw [← Complex.exp_nat_mul] at h1c
    have heq : ((n / q : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / ↑n) =
        ↑(2 * Real.pi * ((n / q : ℕ) : ℝ) / (n : ℝ)) * Complex.I := by push_cast; ring
    rw [heq, Complex.exp_eq_one_iff] at h1c
    rcases h1c with ⟨k, hk⟩
    have him := congr_arg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
      mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im] at him
    have hdiv_pos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn_pos hqd) hq.pos
    have hdiv_lt : n / q < n := Nat.div_lt_self hn_pos hq.one_lt
    have hk_eq : (k : ℝ) = ((n / q : ℕ) : ℝ) / (n : ℝ) := by
      apply mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      have him' : 2 * Real.pi * ((n / q : ℕ) : ℝ) / (n : ℝ) = (k : ℝ) * (2 * Real.pi) := by simpa [mul_assoc] using him
      linear_combination -him'
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by rw [hk_eq]; positivity)
    have hk1 : k < 1 := by
      exact_mod_cast (show (k : ℝ) < 1 by rw [hk_eq]; exact (div_lt_one (Nat.cast_pos.mpr hn_pos)).mpr (Nat.cast_lt.mpr hdiv_lt))
    omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  let eUnits : Multiplicative (ZMod n) ≃* (ZMod p)ˣ :=
    MulEquiv.ofBijective
      ({ toFun := fun k => g0 ^ (Multiplicative.toAdd k).val
         map_one' := by simp
         map_mul' := fun x y => by
           change g0 ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val = _
           rw [ZMod.val_add, ← pow_add]
           have hmod := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) n
           have hgn : g0 ^ n = 1 := by
             have : n = orderOf g0 := hg0_ord.symm
             rw [this]; exact pow_orderOf_eq_one g0
           conv_rhs => rw [← hmod, pow_add, pow_mul, hgn, one_pow, one_mul] } : Multiplicative (ZMod n) →* (ZMod p)ˣ)
      (bijective_of_injective_of_card_eq
        (fun x y h => by
          have hmod := pow_eq_pow_iff_modEq.mp h
          rw [hg0_ord, Nat.ModEq, Nat.mod_eq_of_lt (Multiplicative.toAdd x).val_lt,
            Nat.mod_eq_of_lt (Multiplicative.toAdd y).val_lt] at hmod
          exact Multiplicative.toAdd.injective (ZMod.val_injective n hmod))
        (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units, hp]; simp [n, ZMod.card]))
  let lam : LinearChar (ZMod p)ˣ :=
    { toFun := fun c => ζu ^ (Multiplicative.toAdd (eUnits.symm c)).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul, toAdd_mul, ZMod.val_add, ← pow_add]
        have hmod := Nat.div_add_mod ((Multiplicative.toAdd (eUnits.symm x)).val + (Multiplicative.toAdd (eUnits.symm y)).val) n
        conv_rhs => rw [← hmod, pow_add, pow_mul, hζu_pow, one_pow, one_mul] }
  have hlam_inj : Function.Injective lam := by
    rw [injective_iff_map_eq_one]; intro c hc
    have hdvd : n ∣ (Multiplicative.toAdd (eUnits.symm c)).val := by
      have hd := orderOf_dvd_of_pow_eq_one hc; rwa [hζu_ord] at hd
    have h0 : (Multiplicative.toAdd (eUnits.symm c)).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)
    apply eUnits.symm.injective; rw [map_one]
    exact Multiplicative.toAdd.injective (by rw [toAdd_one]; exact ZMod.val_injective n (h0.trans ZMod.val_zero.symm))
  -- Stabilizer M of line ⟨e₃⟩ and linear character ψ : M →* ℂˣ sending g ↦ lam(g 2 2)!
  let M : Subgroup G :=
    { carrier := {g | g.1 0 2 = 0 ∧ g.1 1 2 = 0}
      one_mem' := ⟨rfl, rfl⟩
      mul_mem' := by
        rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
        exact ⟨by change (a.1 * b.1) 0 2 = 0; simp [Matrix.mul_apply, Fin.sum_univ_three, ha0, hb0, hb1],
               by change (a.1 * b.1) 1 2 = 0; simp [Matrix.mul_apply, Fin.sum_univ_three, ha1, hb0, hb1]⟩
      inv_mem' := by
        rintro a ⟨ha0, ha1⟩
        have hmul : a.1 * a⁻¹.1 = 1 := congr_arg Subtype.val (mul_inv_cancel a)
        have h22_ne : a.1 2 2 ≠ 0 := fun h22 => by
          have hdet := a.2; rw [Matrix.det_fin_three, ha0, ha1, h22] at hdet; simp at hdet
        have hinv0 := congr_fun (congr_fun hmul 0) 2
        have hinv1 := congr_fun (congr_fun hmul 1) 2
        have hinv2 := congr_fun (congr_fun hmul 2) 2
        simp [Matrix.mul_apply, Fin.sum_univ_three, ha0, ha1] at hinv0 hinv1 hinv2
        -- Wait: (a 0 0 * a⁻¹ 0 2 + a 0 1 * a⁻¹ 1 2 = 0) and (a 1 0 * a⁻¹ 0 2 + a 1 1 * a⁻¹ 1 2 = 0),
        -- while det(upper-left 2×2 block) * a 2 2 = det a = 1 => upper-left 2×2 block is invertible => a⁻¹ 0 2 = a⁻¹ 1 2 = 0!
        have hdet2 : a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0 ≠ 0 := fun h0 => by
          have hdet := a.2; rw [Matrix.det_fin_three, ha0, ha1] at hdet
          have : (a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0) * a.1 2 2 = 1 := by linear_combination hdet
          rw [h0, zero_mul] at this; exact zero_ne_one this
        have h1 : (a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0) * a⁻¹.1 0 2 = 0 := by
          linear_combination a.1 1 1 * hinv0 - a.1 0 1 * hinv1
        have h2 : (a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0) * a⁻¹.1 1 2 = 0 := by
          linear_combination -a.1 1 0 * hinv0 + a.1 0 0 * hinv1
        exact ⟨(mul_eq_zero.mp h1).resolve_left hdet2, (mul_eq_zero.mp h2).resolve_left hdet2⟩ }
  have hM_22_ne : ∀ g : M, g.1.1 2 2 ≠ 0 := fun g h22 => by
    have hdet := g.1.2; rw [Matrix.det_fin_three, g.2.1, g.2.2, h22] at hdet; simp at hdet
  let m22 : M →* (ZMod p)ˣ :=
    { toFun := fun g => Units.mk0 (g.1.1 2 2) (hM_22_ne g)
      map_one' := Units.ext rfl
      map_mul' := fun a b => Units.ext (by
        change (a.1.1 * b.1.1) 2 2 = a.1.1 2 2 * b.1.1 2 2
        simp [Matrix.mul_apply, Fin.sum_univ_three, b.2.1, b.2.2]) }
  let ψ : LinearChar M := lam.comp m22
  let χ : G → ℂ := indChar M ψ.toFunC
  have hχ_in : χ ∈ charRing G := indChar_mem_charRing M (linearChar_mem_charRing ψ)
  -- Apply HasPropertyR G + Lemma 2.5(1) to restrict χ to U = A^2!
  obtain ⟨k, hα_cyc⟩ := hR χ hχ_in
  let α : G → ℂ := χ - (k : ℂ) • trivChar G
  have hαA : resChar A α ∈ cyclicIndSubgroup A := lem_2_1_basics_proved.2.1 A α hα_cyc
  obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 G))
  have hP2_nc : ¬ IsCyclic P2 := by
    intro hcyc
    obtain ⟨Q2, hA_le⟩ := hA_p2.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P2 Q2
    have hQ2_cyc : IsCyclic Q2 := by
      let eC : P2 ≃* Q2 :=
        { toFun := fun y => ⟨g * y.1 * g⁻¹, by rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact ⟨y.1, y.2, rfl⟩⟩
          invFun := fun ⟨y, hy⟩ => ⟨g⁻¹ * y * g, by
            rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hy
            rcases hy with ⟨z, hz, heq⟩
            have hzy : g⁻¹ * y * g = z := by
              have h1 : g * z * g⁻¹ = y := heq
              rw [← h1, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, ← mul_assoc, inv_mul_cancel, one_mul]
            exact hzy ▸ hz⟩
          left_inv := fun x => Subtype.ext (by
            change g⁻¹ * (g * x.1 * g⁻¹) * g = x.1
            rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one, ← mul_assoc, inv_mul_cancel, one_mul])
          right_inv := fun x => Subtype.ext (by
            change g * (g⁻¹ * x.1 * g) * g⁻¹ = x.1
            rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc, mul_inv_cancel, one_mul])
          map_mul' := fun a b => Subtype.ext (by
            change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹)
            simp only [mul_assoc, inv_mul_cancel_left]) }
      exact isCyclic_of_surjective eC.toMonoidHom eC.surjective
    let emb : A ≃* A.subgroupOf (Q2 : Subgroup G) :=
      { toFun := fun x => ⟨⟨x.1, hA_le x.2⟩, x.2⟩, invFun := fun x => ⟨x.1.1, x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
    exact hA_nc (isCyclic_of_surjective emb.symm.toMonoidHom emb.symm.surjective)
  have h2_dvd_G : 2 ∣ Nat.card G :=
    (dvd_pow_self 2 (by omega : 2 * a ≠ 0)).trans (hA_card ▸ Subgroup.card_subgroup_dvd_card A)
  have hloc2 : HasLocalPropertyR G 2 := (lem_2_1_basics_proved.2.2.mp hR) 2 Nat.prime_two h2_dvd_G
  let U : Subgroup A := Subgroup.closure {y : A | ∃ x : A, y = x ^ 2}
  obtain ⟨β, hβ_char, hαU⟩ := (lem_2_5_small_support_proved 2 Nat.prime_two P2 hP2_nc hloc2).1 A hA_p2 hA_ab hA_nc (resChar A α) hαA
  -- Define nontrivial linear character μ₁ : LinearChar U sending diag(x^2, y^2, (xy)⁻²) ↦ lam(x^2)!
  let μ₁ : LinearChar U :=
    { toFun := fun u => lam (eA.symm u.1).1
      map_one' := by simp
      map_mul' := fun u₁ u₂ => by simp [map_mul] }
  have hμ₁_ne1 : μ₁ ≠ 1 := fun h1 => by
    let u0 : A := eA (g0, 1) ^ 2
    have hu0_mem : u0 ∈ U := Subgroup.subset_closure ⟨eA (g0, 1), rfl⟩
    have hv := DFunLike.congr_fun h1 ⟨u0, hu0_mem⟩
    have heq : (eA.symm u0).1 = g0 ^ 2 := by
      change (eA.symm (eA (g0, 1) ^ 2)).1 = g0 ^ 2
      rw [map_pow, eA.symm_apply_apply]; rfl
    change lam (eA.symm u0).1 = 1 at hv; rw [heq] at hv
    have hg02 : g0 ^ 2 = 1 := hlam_inj (hv.trans (map_one lam).symm)
    have hdvd := orderOf_dvd_of_pow_eq_one hg02; rw [hg0_ord] at hdvd
    have := Nat.le_of_dvd (by decide) hdvd; omega
  -- Inner product ⟨resChar U (resChar A χ), μ₁⟩_U is an EVEN integer (from resChar U (resChar A χ) = k•1_U + 2•β)!
  have hinner_even : ∃ m : ℤ, charInner (resChar U (resChar A χ)) μ₁.toFunC = (2 * m : ℂ) := by
    have hres_eq : resChar U (resChar A χ) = (k : ℂ) • trivChar U + (2 : ℂ) • β := by
      funext u
      have h1 := congr_fun hαU u
      change χ u.1.1 - (k : ℂ) * 1 = (2 : ℂ) * β u at h1
      change χ u.1.1 = (k : ℂ) * 1 + (2 : ℂ) * β u
      linear_combination h1
    rw [hres_eq]
    have hU_ab : IsMulCommutative U := ⟨⟨fun x y => Subtype.ext (hA_ab.is_comm.comm x.1 y.1)⟩⟩
    have htriv_orth : charInner (trivChar U) μ₁.toFunC = 0 := by
      unfold charInner trivChar LinearChar.toFunC
      have hsum : ∑ u : U, (1 : ℂ) * (μ₁ u⁻¹ : ℂ) = 0 := by
        obtain ⟨u₀, hu₀⟩ : ∃ u₀ : U, μ₁ u₀ ≠ 1 := by
          by_contra hall; push Not at hall; exact hμ₁_ne1 (MonoidHom.ext hall)
        have hshift : (μ₁ u₀⁻¹ : ℂ) * ∑ u : U, (μ₁ u⁻¹ : ℂ) = ∑ u : U, (μ₁ u⁻¹ : ℂ) := by
          rw [Finset.mul_sum]
          have hrew : ∀ u : U, (μ₁ u₀⁻¹ : ℂ) * (μ₁ u⁻¹ : ℂ) = (μ₁ (u * u₀)⁻¹ : ℂ) := fun u => by
            rw [mul_inv_rev, map_mul, Units.val_mul]
          simp_rw [hrew]; exact Fintype.sum_equiv (Equiv.mulRight u₀) _ _ (fun _ => rfl)
        have hne : (μ₁ u₀⁻¹ : ℂ) - 1 ≠ 0 := by
          intro h0; apply hu₀
          have h1 : (μ₁ u₀⁻¹ : ℂ) = 1 := sub_eq_zero.mp h0
          have h2 : μ₁ u₀⁻¹ = 1 := Units.ext h1
          rw [map_inv, inv_eq_one] at h2; exact h2
        have hmul0 : ((μ₁ u₀⁻¹ : ℂ) - 1) * ∑ u : U, (μ₁ u⁻¹ : ℂ) = 0 := by linear_combination hshift
        simpa using (mul_eq_zero.mp hmul0).resolve_left hne
      simp only [Pi.one_apply]
      exact mul_eq_zero_of_right _ (by convert hsum)
    have hβ_int : ∃ m : ℤ, charInner β μ₁.toFunC = (m : ℂ) := by
      have hact_int : ∀ φ, IsActualChar U φ → ∃ m : ℤ, charInner φ μ₁.toFunC = (m : ℂ) := by
        rintro φ ⟨d, ρ, rfl⟩
        let _ : Fintype U := Fintype.ofFinite U
        let fP : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
          (Nat.card U : ℂ)⁻¹ • ∑ u : U, (μ₁ u⁻¹ : ℂ) • ρ u
        have hfP_tr : LinearMap.trace ℂ (Fin d → ℂ) fP = charInner ρ.character μ₁.toFunC := by
          unfold fP charInner LinearChar.toFunC Representation.character
          rw [map_smul, map_sum, smul_eq_mul]
          congr 1; refine Finset.sum_congr rfl fun u _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]
        have hfP_idem : fP.comp fP = fP := by
          dsimp only [fP]
          rw [LinearMap.smul_comp, LinearMap.comp_smul]
          have hsum_comp : (∑ u : U, (μ₁ u⁻¹ : ℂ) • ρ u).comp (∑ v : U, (μ₁ v⁻¹ : ℂ) • ρ v) =
              ∑ u : U, ((μ₁ u⁻¹ : ℂ) • ρ u).comp (∑ v : U, (μ₁ v⁻¹ : ℂ) • ρ v) := by
            apply LinearMap.ext; intro v; simp only [LinearMap.comp_apply, LinearMap.sum_apply]
          rw [hsum_comp]
          have hinner : ∀ u : U, ((μ₁ u⁻¹ : ℂ) • ρ u).comp (∑ v : U, (μ₁ v⁻¹ : ℂ) • ρ v) =
              ∑ w : U, (μ₁ w⁻¹ : ℂ) • ρ w := fun u => by
            have hcomp_sum : ((μ₁ u⁻¹ : ℂ) • ρ u).comp (∑ v : U, (μ₁ v⁻¹ : ℂ) • ρ v) =
                ∑ v : U, ((μ₁ u⁻¹ : ℂ) • ρ u).comp ((μ₁ v⁻¹ : ℂ) • ρ v) := by
              apply LinearMap.ext; intro v
              simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, Finset.smul_sum]
            rw [hcomp_sum]
            have hrew : ∀ v : U, ((μ₁ u⁻¹ : ℂ) • ρ u).comp ((μ₁ v⁻¹ : ℂ) • ρ v) =
                (μ₁ (u * v)⁻¹ : ℂ) • ρ (u * v) := fun v => by
              rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, show (ρ u).comp (ρ v) = ρ (u * v) from (map_mul ρ u v).symm]
              congr 1; rw [mul_inv_rev, map_mul, Units.val_mul, mul_comm]
            simp_rw [hrew]; exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ (fun _ => rfl)
          simp_rw [hinner]
          rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
          have hne0 : (Nat.card U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
          rw [Nat.card_eq_fintype_card]; congr 1; field_simp [hne0]
        have htr_nat : LinearMap.trace ℂ (Fin d → ℂ) fP = (Module.finrank ℂ (LinearMap.range fP) : ℂ) := by
          have hdisj : Disjoint (LinearMap.range fP) (LinearMap.ker fP) := by
            rw [Submodule.disjoint_def]; rintro _ ⟨v, rfl⟩ hker
            have h1 : fP (fP v) = fP v := LinearMap.congr_fun hfP_idem v
            rw [LinearMap.mem_ker.mp hker] at h1; exact h1.symm
          have hcodisj : LinearMap.range fP ⊔ LinearMap.ker fP = ⊤ := by
            rw [eq_top_iff]; intro v _
            have hmem : v = fP v + (v - fP v) := by abel
            rw [hmem]; refine Submodule.add_mem_sup ⟨v, rfl⟩ ?_
            have h1 : fP (fP v) = fP v := LinearMap.congr_fun hfP_idem v
            rw [LinearMap.mem_ker, map_sub, h1, sub_self]
          have hisCompl : IsCompl (LinearMap.range fP) (LinearMap.ker fP) := ⟨hdisj, codisjoint_iff.mpr hcodisj⟩
          let b1 := Module.Basis.ofVectorSpace ℂ (LinearMap.range fP)
          let b2 := Module.Basis.ofVectorSpace ℂ (LinearMap.ker fP)
          let b := (b1.prod b2).map (Submodule.prodEquivOfIsCompl _ _ hisCompl)
          rw [LinearMap.trace_eq_matrix_trace ℂ b fP, Matrix.trace]
          simp only [Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
          have hsum1 : ∑ i, b.repr (fP (b (Sum.inl i))) (Sum.inl i) = (Fintype.card (Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.range fP)) : ℂ) := by
            have hterm : ∀ i, b.repr (fP (b (Sum.inl i))) (Sum.inl i) = 1 := fun i => by
              have hfix : fP (b (Sum.inl i)) = b (Sum.inl i) := by
                have hmem : b (Sum.inl i) ∈ LinearMap.range fP := by
                  have h1 : b (Sum.inl i) = (b1 i).1 := by
                    dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
                    exact add_zero (b1 i).1
                  rw [h1]; exact (b1 i).2
                rcases hmem with ⟨v, hv⟩; rw [← hv]; exact LinearMap.congr_fun hfP_idem v
              rw [hfix, b.repr_self, Finsupp.single_eq_same]
            simp [hterm]
          have hsum2 : ∑ j, b.repr (fP (b (Sum.inr j))) (Sum.inr j) = 0 := by
            have hterm : ∀ j, b.repr (fP (b (Sum.inr j))) (Sum.inr j) = 0 := fun j => by
              have h0 : fP (b (Sum.inr j)) = 0 := by
                have hmem : b (Sum.inr j) ∈ LinearMap.ker fP := by
                  have h1 : b (Sum.inr j) = (b2 j).1 := by
                    dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                    simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
                    exact zero_add (b2 j).1
                  rw [h1]; exact (b2 j).2
                exact LinearMap.mem_ker.mp hmem
              rw [h0, map_zero, Finsupp.zero_apply]
            simp [hterm]
          rw [hsum1, hsum2, add_zero]
          congr 1; rw [← Module.finrank_eq_card_basis b1]
        exact ⟨Module.finrank ℂ (LinearMap.range fP), by rw [← hfP_tr, htr_nat]; simp⟩
      refine AddSubgroup.closure_induction (p := fun f _ => ∃ m : ℤ, charInner f μ₁.toFunC = (m : ℂ)) ?_ ?_ ?_ ?_ hβ_char
      · exact hact_int
      · exact ⟨0, by unfold charInner; simp⟩
      · rintro f g _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
        refine ⟨m₁ + m₂, ?_⟩
        have hadd : charInner (f + g) μ₁.toFunC = charInner f μ₁.toFunC + charInner g μ₁.toFunC := by
          unfold charInner; simp [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
        rw [hadd, hm₁, hm₂]; push_cast; ring
      · rintro f _ ⟨m, hm⟩
        refine ⟨-m, ?_⟩
        have hneg : charInner (-f) μ₁.toFunC = -charInner f μ₁.toFunC := by
          unfold charInner; simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
        rw [hneg, hm]; push_cast; ring
    obtain ⟨m, hm⟩ := hβ_int
    refine ⟨m, ?_⟩
    have hlin : charInner ((k : ℂ) • trivChar U + (2 : ℂ) • β) μ₁.toFunC =
        (k : ℂ) * charInner (trivChar U) μ₁.toFunC + (2 : ℂ) * charInner β μ₁.toFunC := by
      unfold charInner
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
      ring
    rw [hlin, htriv_orth, mul_zero, zero_add, hm]
  -- Now prove the exact closed-form identity: charInner (resChar U (resChar A χ)) μ₁.toFunC = 9!
  have hinner_eq9 : charInner (resChar U (resChar A χ)) μ₁.toFunC = 9 := by
    let _ : Fintype G := Fintype.ofFinite G
    let _ : Fintype U := Fintype.ofFinite U
    let _ : Fintype M := Fintype.ofFinite M
    -- Characterize U explicitly as {diag(x, y, (xy)⁻¹) | x, y ∈ squares of (ZMod p)ˣ}!
    let Sq : Subgroup (ZMod p)ˣ := (powMonoidHom 2).range
    have hSq_card : Nat.card Sq = 2 ^ (a - 1) := by
      have hker : (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).ker = Subgroup.zpowers (g0 ^ (2 ^ (a - 1))) := by
        ext c; simp only [MonoidHom.mem_ker, powMonoidHom_apply]
        constructor
        · intro hc2
          obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hg0 c)
          have h2t : g0 ^ (2 * t) = 1 := by rw [mul_comm, zpow_mul, ht]; exact_mod_cast hc2
          have hdvd : (2 ^ a : ℤ) ∣ 2 * t := by
            have hg0_int : (orderOf g0 : ℤ) = 2 ^ a := by exact_mod_cast hg0_ord
            rw [← hg0_int]; exact orderOf_dvd_iff_zpow_eq_one.mpr h2t
          have hdvd' : (2 ^ (a - 1) : ℤ) ∣ t := by
            rw [show (2 ^ a : ℤ) = 2 * 2 ^ (a - 1) by rw [← pow_succ', show a - 1 + 1 = a by omega]] at hdvd
            exact (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hdvd
          rcases hdvd' with ⟨s, rfl⟩
          exact ⟨s, by change (g0 ^ (2 ^ (a - 1))) ^ s = _; rw [← zpow_natCast, ← zpow_mul]; exact ht⟩
        · rintro ⟨s, rfl⟩
          have hg0_pow : g0 ^ (2 ^ a) = 1 := hg0_ord ▸ pow_orderOf_eq_one g0
          have h1 : (g0 ^ (2 ^ (a - 1))) ^ 2 = 1 := by
            rw [← pow_mul, show 2 ^ (a - 1) * 2 = 2 ^ a by rw [← pow_succ, show a - 1 + 1 = a by omega], hg0_pow]
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h1, one_zpow]
      have hker_card : Nat.card (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).ker = 2 := by
        rw [hker, Nat.card_zpowers, orderOf_pow, hg0_ord,
          show 2 ^ a = 2 ^ (a - 1) * 2 by rw [← pow_succ, show a - 1 + 1 = a by omega],
          Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by positivity)]
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv, hker_card, Nat.card_eq_fintype_card, ZMod.card_units, hp,
        show 2 ^ a = 2 ^ (a - 1) * 2 by rw [← pow_succ, show a - 1 + 1 = a by omega]] at h1
      exact Nat.eq_of_mul_eq_mul_right (by decide) h1.symm
    let eU : Sq × Sq ≃* U :=
      { toFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ⟨eA (x, y), by
          rcases hx with ⟨x0, rfl⟩; rcases hy with ⟨y0, rfl⟩
          have : eA (x0 ^ 2, y0 ^ 2) = eA (x0, y0) ^ 2 := by rw [← map_pow]; rfl
          change eA (x0 ^ 2, y0 ^ 2) ∈ U
          rw [this]; exact Subgroup.subset_closure ⟨eA (x0, y0), rfl⟩⟩
        invFun := fun u =>
          have hmem : ∀ w ∈ U, (eA.symm w).1 ∈ Sq ∧ (eA.symm w).2 ∈ Sq := fun w hw => by
            induction hw using Subgroup.closure_induction with
            | mem z hz =>
              rcases hz with ⟨v, rfl⟩
              rw [map_pow]; exact ⟨⟨(eA.symm v).1, rfl⟩, ⟨(eA.symm v).2, rfl⟩⟩
            | one => simp
            | mul a b _ _ ha hb => rw [map_mul]; exact ⟨Sq.mul_mem ha.1 hb.1, Sq.mul_mem ha.2 hb.2⟩
            | inv a _ ha => rw [map_inv]; exact ⟨Sq.inv_mem ha.1, Sq.inv_mem ha.2⟩
          (⟨(eA.symm u.1).1, (hmem u.1 u.2).1⟩, ⟨(eA.symm u.1).2, (hmem u.1 u.2).2⟩)
        left_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => by simp [eA.symm_apply_apply]
        right_inv := fun u => Subtype.ext (eA.apply_symm_apply u.1)
        map_mul' := fun a b => Subtype.ext (by
          change eA (a.1.1 * b.1.1, a.2.1 * b.2.1) = eA (a.1.1, a.2.1) * eA (b.1.1, b.2.1)
          exact map_mul eA (a.1.1, a.2.1) (b.1.1, b.2.1)) }
    have hU_card : Nat.card U = 2 ^ (2 * a - 2) := by
      rw [← Nat.card_congr eU.toEquiv, Nat.card_prod, hSq_card, ← pow_add]; congr 1; omega
    -- Fiber cardinality: for every nonzero v : Fin 3 → ZMod p, |{g : G // g e₃ = v}| * (p - 1) = |M|!
    let col2 (g : G) : Fin 3 → ZMod p := g.1.mulVec ![0, 0, 1]
    have hcol2_apply : ∀ g : G, col2 g = ![g.1 0 2, g.1 1 2, g.1 2 2] := fun g => by
      ext i; rcases fin3_cases_f i with rfl | rfl | rfl <;> simp [col2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hcol2_ne0 : ∀ g : G, col2 g ≠ 0 := fun g h0 => by
      have hdet := g.2
      have h02 : g.1 0 2 = 0 := by have := congr_fun h0 0; rwa [hcol2_apply] at this
      have h12 : g.1 1 2 = 0 := by have := congr_fun h0 1; rwa [hcol2_apply] at this
      have h22 : g.1 2 2 = 0 := by have := congr_fun h0 2; rwa [hcol2_apply] at this
      rw [Matrix.det_fin_three, h02, h12, h22] at hdet; simp at hdet
    have hM_iff_col2 : ∀ g : G, g ∈ M ↔ ∃ c : (ZMod p)ˣ, col2 g = (c : ZMod p) • ![0, 0, 1] := fun g => by
      constructor
      · intro hg
        refine ⟨Units.mk0 (g.1 2 2) (hM_22_ne ⟨g, hg⟩), ?_⟩
        rw [hcol2_apply]; ext i; rcases fin3_cases_f i with rfl | rfl | rfl <;> simp [hg.1, hg.2]
      · rintro ⟨c, hc⟩
        have h0 := congr_fun hc 0; have h1 := congr_fun hc 1
        rw [hcol2_apply] at h0 h1; simp at h0 h1; exact ⟨h0, h1⟩
    -- For every g : G and u : U, g⁻¹ * u * g ∈ M iff u.1.1.mulVec (col2 g) = c • col2 g for some c, and then ψ(g⁻¹ u g) = lam c!
    have hconj_M_iff : ∀ (g : G) (u : U),
        g⁻¹ * u.1.1 * g ∈ M ↔ ∃ c : (ZMod p)ˣ, u.1.1.1.mulVec (col2 g) = (c : ZMod p) • col2 g := fun g u => by
      rw [hM_iff_col2]
      have hcol : col2 (g⁻¹ * u.1.1 * g) = g⁻¹.1.mulVec (u.1.1.1.mulVec (col2 g)) := by
        dsimp only [col2]
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hcol]; constructor
      · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩
        have h1 := congr_arg (g.1.mulVec ·) hc
        rw [Matrix.mulVec_mulVec, show g.1 * g⁻¹.1 = 1 from congr_arg Subtype.val (mul_inv_cancel g),
          Matrix.one_mulVec, Matrix.mulVec_smul] at h1
        exact h1
      · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩
        dsimp only [col2] at hc ⊢
        rw [hc, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          show g⁻¹.1 * g.1 = 1 from congr_arg Subtype.val (inv_mul_cancel g), Matrix.one_mulVec]
    have hconj_ψ : ∀ (g : G) (u : U) (h : g⁻¹ * u.1.1 * g ∈ M) (c : (ZMod p)ˣ),
        u.1.1.1.mulVec (col2 g) = (c : ZMod p) • col2 g → ψ ⟨g⁻¹ * u.1.1 * g, h⟩ = lam c := by
      intro g u h c hc
      change lam (m22 ⟨g⁻¹ * u.1.1 * g, h⟩) = lam c
      congr 1; apply Units.ext
      have h1 : col2 (g⁻¹ * u.1.1 * g) = (c : ZMod p) • ![0, 0, 1] := by
        dsimp only [col2] at hc ⊢
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          show g⁻¹.1 * g.1 = 1 from congr_arg Subtype.val (inv_mul_cancel g), Matrix.one_mulVec]
      have h2 := congr_fun h1 2
      change (g⁻¹ * u.1.1 * g).1 2 2 = (c : ZMod p)
      have h3 : (g⁻¹ * u.1.1 * g).1 2 2 = col2 (g⁻¹ * u.1.1 * g) 2 := by rw [hcol2_apply]; rfl
      rw [h3]; simpa using h2
    -- Define the vector-dependent character sum S(v) for any nonzero v : Fin 3 → ZMod p!
    let S (v : {v : Fin 3 → ZMod p // v ≠ 0}) : ℂ :=
      ∑ u : U, if h : ∃ c : (ZMod p)ˣ, u.1.1.1.mulVec v.1 = (c : ZMod p) • v.1
               then (lam h.choose : ℂ) * (μ₁ u⁻¹ : ℂ) else 0
    have hS_eq : ∀ g : G,
        (∑ u : U, (if h : g⁻¹ * u.1.1 * g ∈ M then (ψ ⟨g⁻¹ * u.1.1 * g, h⟩ : ℂ) else 0) * (μ₁ u⁻¹ : ℂ)) =
        S ⟨col2 g, hcol2_ne0 g⟩ := fun g => by
      dsimp only [S]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hM : g⁻¹ * u.1.1 * g ∈ M
      · have hE : ∃ c : (ZMod p)ˣ, u.1.1.1.mulVec (col2 g) = (c : ZMod p) • col2 g := (hconj_M_iff g u).mp hM
        rw [dite_eq_left hM, dite_eq_left hE, hconj_ψ g u hM hE.choose hE.choose_spec]
      · have hnotE : ¬ ∃ c : (ZMod p)ˣ, u.1.1.1.mulVec (col2 g) = (c : ZMod p) • col2 g :=
          fun hE => hM ((hconj_M_iff g u).mpr hE)
        rw [dite_eq_right hM, dite_eq_right hnotE, zero_mul]
    -- Fiber size: every v ≠ 0 has exact fiber size Fintype.card M / (p - 1)!
    have hfiber : ∀ v : {v : Fin 3 → ZMod p // v ≠ 0},
        ((Finset.univ.filter (fun g : G => col2 g = v.1)).card : ℂ) = (Nat.card M : ℂ) / (n : ℂ) := fun v => by
      obtain ⟨g0, hg0⟩ := sl3_transitive_on_nonzero v.1 v.2
      -- Map M → (ZMod p)ˣ × {g // col2 g = v} via m ↦ (m22 m, g0 * m * diag(1, m22 m, (m22 m)⁻¹))?
      -- Even simpler: {m : M // m22 m = 1} ≃ {g : G // col2 g = v} via m ↦ g0 * m!
      let M1 : Subgroup G :=
        { carrier := {m | col2 m = ![0, 0, 1]}
          one_mem' := by change col2 1 = ![0, 0, 1]; ext i; rw [hcol2_apply]; rcases fin3_cases_f i with rfl | rfl | rfl <;> rfl
          mul_mem' := by
            intro a b ha hb; change col2 (a * b) = ![0, 0, 1]; dsimp only [col2] at ha hb ⊢
            rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hb, ha]
          inv_mem' := by
            intro a ha; change col2 a⁻¹ = ![0, 0, 1]; dsimp only [col2] at ha ⊢
            have h1 := congr_arg (a⁻¹.1.mulVec ·) ha
            rw [Matrix.mulVec_mulVec, show a⁻¹.1 * a.1 = 1 from congr_arg Subtype.val (inv_mul_cancel a),
              Matrix.one_mulVec] at h1
            exact h1.symm }
      have hM1_eq_ker : M1 = m22.ker.map M.subtype := by
        ext m; simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype]
        constructor
        · intro hm
          have h0 := congr_fun hm 0; have h1 := congr_fun hm 1; have h2 := congr_fun hm 2
          rw [hcol2_apply] at h0 h1 h2; simp at h0 h1 h2
          exact ⟨⟨m, h0, h1⟩, Units.ext h2, rfl⟩
        · rintro ⟨⟨m', hm0, hm1⟩, hm2, rfl⟩
          change col2 m' = ![0, 0, 1]
          ext i; rw [hcol2_apply]; rcases fin3_cases_f i with rfl | rfl | rfl
          · exact hm0
          · exact hm1
          · exact congr_arg Units.val hm2
      have hm22_surj : Function.Surjective m22 := fun c =>
        ⟨⟨⟨Matrix.diagonal ![1, ((c⁻¹ : (ZMod p)ˣ) : ZMod p), (c : ZMod p)], by
          rw [Matrix.det_diagonal, Fin.prod_univ_three]
          change (1 : ZMod p) * ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * (c : ZMod p) = 1
          rw [one_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]⟩,
          ⟨Matrix.diagonal_apply_ne _ (by decide), Matrix.diagonal_apply_ne _ (by decide)⟩⟩,
         Units.ext (show Matrix.diagonal ![1, ((c⁻¹ : (ZMod p)ˣ) : ZMod p), (c : ZMod p)] 2 2 = (c : ZMod p) by
           rw [Matrix.diagonal_apply_eq]; rfl)⟩
      have hM1_card : (Nat.card M1 : ℂ) = (Nat.card M : ℂ) / (n : ℂ) := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup m22.ker
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective m22 hm22_surj).toEquiv,
          show Nat.card (ZMod p)ˣ = n by rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card, hp],
          Nat.card_congr (m22.ker.equivMapOfInjective M.subtype Subtype.val_injective).toEquiv, ← hM1_eq_ker] at h1
        have hne0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        rw [eq_div_iff hne0]; exact_mod_cast (by linarith : Nat.card M1 * n = Nat.card M)
      let eFib : M1 ≃ {g : G // col2 g = v.1} :=
        { toFun := fun m => ⟨g0 * m.1, by
            dsimp only [col2]; rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
            exact (congr_arg (g0.1.mulVec ·) m.2).trans hg0⟩
          invFun := fun g => ⟨g0⁻¹ * g.1, by
            change col2 (g0⁻¹ * g.1) = ![0, 0, 1]; dsimp only [col2]
            rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, show g.1.1.mulVec ![0, 0, 1] = v.1 from g.2,
              ← hg0, Matrix.mulVec_mulVec,
              show g0⁻¹.1 * g0.1 = 1 from congr_arg Subtype.val (inv_mul_cancel g0), Matrix.one_mulVec]⟩
          left_inv := fun m => Subtype.ext (by group)
          right_inv := fun g => Subtype.ext (by group) }
      have hcard_eq : (Finset.univ.filter (fun g : G => col2 g = v.1)).card = Nat.card M1 := by
        rw [Nat.card_congr eFib, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hcard_eq, hM1_card]
    -- Rewrite charInner as (|U| * n)⁻¹ * ∑_{v ≠ 0} S(v)!
    have hinner_sum : charInner (resChar U (resChar A χ)) μ₁.toFunC =
        ((Nat.card U : ℂ) * (n : ℂ))⁻¹ * ∑ v : {v : Fin 3 → ZMod p // v ≠ 0}, S v := by
      unfold charInner resChar χ indChar LinearChar.toFunC
      have hswap : ∑ u : U, (Nat.card U : ℂ)⁻¹ *
            ((Nat.card M : ℂ)⁻¹ * ∑ g : G, (if h : g⁻¹ * u.1.1 * g ∈ M then (ψ ⟨g⁻¹ * u.1.1 * g, h⟩ : ℂ) else 0) * (μ₁ u⁻¹ : ℂ)) =
          (Nat.card U : ℂ)⁻¹ * (Nat.card M : ℂ)⁻¹ * ∑ g : G, S ⟨col2 g, hcol2_ne0 g⟩ := by
        simp_rw [← hS_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun g _ => ?_
        ring
      have hbase : (Nat.card U : ℂ)⁻¹ * ∑ u : U,
            ((Nat.card M : ℂ)⁻¹ * ∑ g : G, if h : g⁻¹ * u.1.1 * g ∈ M then (ψ ⟨g⁻¹ * u.1.1 * g, h⟩ : ℂ) else 0) * (μ₁ u⁻¹ : ℂ) =
          (Nat.card U : ℂ)⁻¹ * (Nat.card M : ℂ)⁻¹ * ∑ g : G, S ⟨col2 g, hcol2_ne0 g⟩ := by
        rw [← hswap, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [mul_assoc, Finset.sum_mul]
      rw [hbase]
      -- Group ∑ g : G by v = ⟨col2 g, hcol2_ne0 g⟩!
      let NZ := {v : Fin 3 → ZMod p // v ≠ 0}
      have hgroup : ∑ g : G, S ⟨col2 g, hcol2_ne0 g⟩ =
          ∑ v : NZ, ((Finset.univ.filter (fun g : G => col2 g = v.1)).card : ℂ) * S v := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset NZ)) (g := fun g : G => (⟨col2 g, hcol2_ne0 g⟩ : NZ))
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hfilt : Finset.univ.filter (fun g : G => (⟨col2 g, hcol2_ne0 g⟩ : NZ) = v) =
            Finset.univ.filter (fun g : G => col2 g = v.1) := by
          ext g; simp [Subtype.ext_iff]
        rw [hfilt]
        have hconst : ∀ g ∈ Finset.univ.filter (fun g : G => col2 g = v.1), S ⟨col2 g, hcol2_ne0 g⟩ = S v := fun g hg => by
          congr 1; exact Subtype.ext (Finset.mem_filter.mp hg).2
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hgroup]
      simp_rw [hfiber, div_eq_mul_inv]
      have hM_ne : (Nat.card M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      rw [← Finset.mul_sum]
      calc (Nat.card U : ℂ)⁻¹ * (Nat.card M : ℂ)⁻¹ * ((Nat.card M : ℂ) * (n : ℂ)⁻¹ * ∑ v : NZ, S v)
          = ((Nat.card U : ℂ) * (n : ℂ))⁻¹ * ((Nat.card M : ℂ)⁻¹ * (Nat.card M : ℂ)) * ∑ v : NZ, S v := by
              rw [mul_inv]; ring
        _ = ((Nat.card U : ℂ) * (n : ℂ))⁻¹ * ∑ v : NZ, S v := by rw [inv_mul_cancel₀ hM_ne, mul_one]
    -- Evaluate S(v) on each of the 7 nonempty support patterns of v ∈ (Fin 3 → ZMod p) \ {0}!
    -- Helper: ∑_{x ∈ Sq} lam(x)^k = |Sq| if k = 0 (mod 2^(a-1)), else 0!
    have hsum_Sq_zero : ∀ k : ℕ, (k = 1 ∨ k = 3) → ∑ x : Sq, ((lam x.1 : ℂ) ^ k) = 0 := fun k hk => by
      have hne1 : (lam (g0 ^ 2) : ℂ) ^ k ≠ 1 := by
        intro h1
        have hu1 : lam ((g0 ^ 2) ^ k) = 1 := Units.ext (by simpa [map_pow] using h1)
        have hg1 : g0 ^ (2 * k) = 1 := by rw [pow_mul]; exact hlam_inj (hu1.trans (map_one lam).symm)
        have hdvd := orderOf_dvd_of_pow_eq_one hg1; rw [hg0_ord] at hdvd
        have h4 : 4 ∣ 2 ^ a := dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 ha)
        have h4k := h4.trans hdvd
        rcases hk with rfl | rfl <;> exact (by decide : ¬ 4 ∣ _) h4k
      let s0 : Sq := ⟨g0 ^ 2, ⟨g0, rfl⟩⟩
      have hshift : (lam s0.1 : ℂ) ^ k * ∑ x : Sq, (lam x.1 : ℂ) ^ k = ∑ x : Sq, (lam x.1 : ℂ) ^ k := by
        rw [Finset.mul_sum]
        have hrew : ∀ x : Sq, (lam s0.1 : ℂ) ^ k * (lam x.1 : ℂ) ^ k = (lam (s0 * x).1 : ℂ) ^ k := fun x => by
          rw [← mul_pow, Subgroup.coe_mul, map_mul, Units.val_mul]
        simp_rw [hrew]; exact Fintype.sum_equiv (Equiv.mulLeft s0) _ _ (fun _ => rfl)
      have hmul0 : ((lam s0.1 : ℂ) ^ k - 1) * ∑ x : Sq, (lam x.1 : ℂ) ^ k = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)
    have hsum_Sq_inv : ∑ x : Sq, (lam x.1⁻¹ : ℂ) = 0 := by
      have hrew : ∀ x : Sq, (lam x.1⁻¹ : ℂ) = (lam (x⁻¹).1 : ℂ) ^ 1 := fun x => by rw [pow_one]; rfl
      simp_rw [hrew]
      rw [Fintype.sum_equiv (Equiv.inv Sq) (fun x : Sq => (lam (x⁻¹).1 : ℂ) ^ 1) (fun x : Sq => (lam x.1 : ℂ) ^ 1) (fun _ => by simp)]
      exact hsum_Sq_zero 1 (Or.inl rfl)
    -- Rewrite S(v) over Sq × Sq via eU!
    have hS_eval : ∀ v : {v : Fin 3 → ZMod p // v ≠ 0},
        S v =
          if v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 = 0 then (Nat.card U : ℂ)
          else if v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 = 0 then (2 ^ (a - 1) : ℂ)
          else if v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 ≠ 0 then (2 ^ (a - 1) : ℂ)
          else if v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 ≠ 0 then 1
          else 0 := fun v => by
      dsimp only [S]
      rw [← Fintype.sum_equiv eU.toEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
      -- Simplify the summand for (x, y) : Sq × Sq!
      have hterm : ∀ x y : Sq,
          (if h : ∃ c : (ZMod p)ˣ, (eU (x, y)).1.1.1.mulVec v.1 = (c : ZMod p) • v.1
           then (lam h.choose : ℂ) * (μ₁ (eU (x, y))⁻¹ : ℂ) else 0) =
          (if h : ∃ c : (ZMod p)ˣ,
              (x.1 : ZMod p) * v.1 0 = (c : ZMod p) * v.1 0 ∧
              (y.1 : ZMod p) * v.1 1 = (c : ZMod p) * v.1 1 ∧
              (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * v.1 2 = (c : ZMod p) * v.1 2
           then (lam h.choose : ℂ) * (lam x.1⁻¹ : ℂ) else 0) := fun x y => by
        have hdiag_mul : ∀ i : Fin 3, (eU (x, y)).1.1.1.mulVec v.1 i =
            ![(x.1 : ZMod p), (y.1 : ZMod p), (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p)] i * v.1 i := fun i => by
          have hmat : (eU (x, y)).1.1.1 = Matrix.diagonal ![(x.1 : ZMod p), (y.1 : ZMod p), ((x.1 : ZMod p) * (y.1 : ZMod p))⁻¹] := rfl
          rw [hmat, Matrix.mulVec_diagonal]
          rcases fin3_cases_f i with rfl | rfl | rfl
          · rfl
          · rfl
          · change ((x.1 : ZMod p) * (y.1 : ZMod p))⁻¹ * v.1 2 = (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * v.1 2
            congr 1; exact (Units.val_inv_eq_inv_val (x.1 * y.1)).symm
        have hiff : (∃ c : (ZMod p)ˣ, (eU (x, y)).1.1.1.mulVec v.1 = (c : ZMod p) • v.1) ↔
            (∃ c : (ZMod p)ˣ,
              (x.1 : ZMod p) * v.1 0 = (c : ZMod p) * v.1 0 ∧
              (y.1 : ZMod p) * v.1 1 = (c : ZMod p) * v.1 1 ∧
              (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * v.1 2 = (c : ZMod p) * v.1 2) := by
          constructor <;> rintro ⟨c, hc⟩ <;> refine ⟨c, ?_⟩
          · refine ⟨by have := congr_fun hc 0; rw [hdiag_mul 0] at this; exact this,
                    by have := congr_fun hc 1; rw [hdiag_mul 1] at this; exact this,
                    by have := congr_fun hc 2; rw [hdiag_mul 2] at this; exact this⟩
          · ext i; rw [hdiag_mul i]; rcases fin3_cases_f i with rfl | rfl | rfl
            · exact hc.1
            · exact hc.2.1
            · exact hc.2.2
        by_cases h1 : ∃ c : (ZMod p)ˣ, (eU (x, y)).1.1.1.mulVec v.1 = (c : ZMod p) • v.1
        · have h2 := hiff.mp h1
          rw [dite_eq_left h1, dite_eq_left h2]
          have hceq : h1.choose = h2.choose := by
            have hc1 := h1.choose_spec; have hc2 := h2.choose_spec
            have hne : ∃ i : Fin 3, v.1 i ≠ 0 := by by_contra hall; push Not at hall; exact v.2 (funext hall)
            rcases hne with ⟨i, hi⟩
            have he1 := congr_fun hc1 i; rw [hdiag_mul i] at he1
            rcases fin3_cases_f i with rfl | rfl | rfl
            · exact Units.ext (mul_right_cancel₀ hi (he1.symm.trans hc2.1))
            · exact Units.ext (mul_right_cancel₀ hi (he1.symm.trans hc2.2.1))
            · exact Units.ext (mul_right_cancel₀ hi (he1.symm.trans hc2.2.2))
          have hμ_eq : μ₁ (eU (x, y))⁻¹ = lam x.1⁻¹ := by
            rw [map_inv]; change (lam (eA.symm (eA (x.1, y.1))).1)⁻¹ = lam x.1⁻¹
            rw [eA.symm_apply_apply, map_inv]
          rw [hceq, hμ_eq]
        · have h2 : ¬ ∃ c : (ZMod p)ˣ,
              (x.1 : ZMod p) * v.1 0 = (c : ZMod p) * v.1 0 ∧
              (y.1 : ZMod p) * v.1 1 = (c : ZMod p) * v.1 1 ∧
              (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * v.1 2 = (c : ZMod p) * v.1 2 := fun h2 => h1 (hiff.mpr h2)
          rw [dite_eq_right h1, dite_eq_right h2]
      refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y).trans ?_
      -- Case split on the 3 coordinates v.1 0, v.1 1, v.1 2 being zero or nonzero!
      by_cases hv0 : v.1 0 = 0 <;> by_cases hv1 : v.1 1 = 0 <;> by_cases hv2 : v.1 2 = 0
      · exfalso; exact v.2 (by ext i; rcases fin3_cases_f i with rfl | rfl | rfl <;> assumption)
      · -- {2}: c = (xy)⁻¹, summand = lam(x⁻² y⁻¹) = lam(x⁻¹)^2 * lam(y⁻¹), sums to 0 over y!
        conv_rhs => simp [hv0, hv1, hv2]
        simp only [hv0, hv1]
        have hstep : ∀ x y : Sq,
            (if h : ∃ c : (ZMod p)ˣ, (x.1 : ZMod p) * 0 = (c : ZMod p) * 0 ∧ (y.1 : ZMod p) * 0 = (c : ZMod p) * 0 ∧
                (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * v.1 2 = (c : ZMod p) * v.1 2
             then (lam h.choose : ℂ) * (lam x.1⁻¹ : ℂ) else 0) = (lam x.1⁻¹ : ℂ) ^ 2 * (lam y.1⁻¹ : ℂ) := fun x y => by
          have hex : ∃ c : (ZMod p)ˣ, (x.1 : ZMod p) * 0 = (c : ZMod p) * 0 ∧ (y.1 : ZMod p) * 0 = (c : ZMod p) * 0 ∧
              (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * v.1 2 = (c : ZMod p) * v.1 2 :=
            ⟨(x.1 * y.1)⁻¹, (mul_zero _).trans (mul_zero _).symm, (mul_zero _).trans (mul_zero _).symm, rfl⟩
          rw [dite_eq_left hex]
          have hceq : hex.choose = (x.1 * y.1)⁻¹ := Units.ext (mul_right_cancel₀ hv2 hex.choose_spec.2.2.symm)
          rw [hceq, mul_inv_rev, map_mul, Units.val_mul]; ring
        simp_rw [hstep, ← Finset.mul_sum, hsum_Sq_inv, mul_zero, Finset.sum_const_zero]
      · -- {1}: c = y, summand = lam(y) * lam(x⁻¹), sums to 0 over x!
        conv_rhs => simp [hv0, hv1, hv2]
        simp only [hv0, hv2]
        have hstep : ∀ x y : Sq,
            (if h : ∃ c : (ZMod p)ˣ, (x.1 : ZMod p) * 0 = (c : ZMod p) * 0 ∧ (y.1 : ZMod p) * v.1 1 = (c : ZMod p) * v.1 1 ∧
                (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * 0 = (c : ZMod p) * 0
             then (lam h.choose : ℂ) * (lam x.1⁻¹ : ℂ) else 0) = (lam y.1 : ℂ) * (lam x.1⁻¹ : ℂ) := fun x y => by
          have hex : ∃ c : (ZMod p)ˣ, (x.1 : ZMod p) * 0 = (c : ZMod p) * 0 ∧ (y.1 : ZMod p) * v.1 1 = (c : ZMod p) * v.1 1 ∧
              (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * 0 = (c : ZMod p) * 0 :=
            ⟨y.1, (mul_zero _).trans (mul_zero _).symm, rfl, (mul_zero _).trans (mul_zero _).symm⟩
          rw [dite_eq_left hex]
          have hceq : hex.choose = y.1 := Units.ext (mul_right_cancel₀ hv1 hex.choose_spec.2.1.symm)
          rw [hceq]
        simp_rw [hstep]
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hsum_Sq_inv, mul_zero, Finset.sum_const_zero]
      · -- {1, 2}: requires y = (xy)⁻¹ <=> x = y⁻², c = y, summand = lam(y) * lam(y²) = lam(y)³ -> sums to 0!
        conv_rhs => simp [hv0, hv1, hv2]
        simp only [hv0]
        rw [Finset.sum_comm]
        have hinner : ∀ y : Sq,
            ∑ x : Sq, (if h : ∃ c : (ZMod p)ˣ, (x.1 : ZMod p) * 0 = (c : ZMod p) * 0 ∧
                (y.1 : ZMod p) * v.1 1 = (c : ZMod p) * v.1 1 ∧
                (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * v.1 2 = (c : ZMod p) * v.1 2
              then (lam h.choose : ℂ) * (lam x.1⁻¹ : ℂ) else 0) = (lam y.1 : ℂ) ^ 3 := fun y => by
          rw [Finset.sum_eq_single (y⁻¹ ^ 2)]
          · have hex : ∃ c : (ZMod p)ˣ, (((y⁻¹ ^ 2 : Sq).1 : ZMod p) * 0 = (c : ZMod p) * 0 ∧
                (y.1 : ZMod p) * v.1 1 = (c : ZMod p) * v.1 1 ∧
                ((((y⁻¹ ^ 2 : Sq).1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * v.1 2 = (c : ZMod p) * v.1 2) := by
              refine ⟨y.1, (mul_zero _).trans (mul_zero _).symm, rfl, ?_⟩
              have : ((y⁻¹ ^ 2 : Sq).1 * y.1)⁻¹ = y.1 := by
                change ((y.1⁻¹ ^ 2) * y.1)⁻¹ = y.1; group
              rw [this]
            rw [dite_eq_left hex]
            have hceq : hex.choose = y.1 := Units.ext (mul_right_cancel₀ hv1 hex.choose_spec.2.1.symm)
            rw [hceq]
            have hxinv : (y⁻¹ ^ 2 : Sq).1⁻¹ = y.1 ^ 2 := by change (y.1⁻¹ ^ 2)⁻¹ = y.1 ^ 2; group
            rw [hxinv, map_pow, Units.val_pow_eq_pow_val]; ring
          · intro x _ hne
            have hnot : ¬ ∃ c : (ZMod p)ˣ, (x.1 : ZMod p) * 0 = (c : ZMod p) * 0 ∧
                (y.1 : ZMod p) * v.1 1 = (c : ZMod p) * v.1 1 ∧
                (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * v.1 2 = (c : ZMod p) * v.1 2 := by
              rintro ⟨c, _, hc1, hc2⟩
              have hcy : c = y.1 := Units.ext (mul_right_cancel₀ hv1 hc1.symm)
              have hxy : (x.1 * y.1)⁻¹ = y.1 := Units.ext ((mul_right_cancel₀ hv2 hc2).trans (congr_arg Units.val hcy))
              apply hne; apply Subtype.ext; change x.1 = y.1⁻¹ ^ 2
              calc x.1 = ((x.1 * y.1)⁻¹)⁻¹ * y.1⁻¹ := by group
                _ = y.1⁻¹ ^ 2 := by rw [hxy, sq]
            rw [dite_eq_right hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner]; exact hsum_Sq_zero 3 (Or.inr rfl)
      · -- {0}: c = x, summand = lam(x) * lam(x⁻¹) = 1 -> sum = |U|!
        conv_rhs => simp [hv0, hv1, hv2]
        simp only [hv1, hv2]
        have hstep : ∀ x y : Sq,
            (if h : ∃ c : (ZMod p)ˣ, (x.1 : ZMod p) * v.1 0 = (c : ZMod p) * v.1 0 ∧
                (y.1 : ZMod p) * 0 = (c : ZMod p) * 0 ∧ (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * 0 = (c : ZMod p) * 0
             then (lam h.choose : ℂ) * (lam x.1⁻¹ : ℂ) else 0) = 1 := fun x y => by
          have hex : ∃ c : (ZMod p)ˣ, (x.1 : ZMod p) * v.1 0 = (c : ZMod p) * v.1 0 ∧
              (y.1 : ZMod p) * 0 = (c : ZMod p) * 0 ∧ (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * 0 = (c : ZMod p) * 0 :=
            ⟨x.1, rfl, (mul_zero _).trans (mul_zero _).symm, (mul_zero _).trans (mul_zero _).symm⟩
          rw [dite_eq_left hex]
          have hceq : hex.choose = x.1 := Units.ext (mul_right_cancel₀ hv0 hex.choose_spec.1.symm)
          rw [hceq, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
        simp_rw [hstep, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.cast_mul]
        congr 1; simp_rw [← Nat.card_eq_fintype_card, hSq_card]; rw [hU_card, ← pow_add]; congr 1; omega
      · -- {0, 2}: requires x = (xy)⁻¹ <=> y = x⁻², c = x, summand = 1 -> sum = |Sq| = 2^(a-1)!
        conv_rhs => simp [hv0, hv1, hv2]
        simp only [hv1]
        have hinner : ∀ x : Sq,
            ∑ y : Sq, (if h : ∃ c : (ZMod p)ˣ, (x.1 : ZMod p) * v.1 0 = (c : ZMod p) * v.1 0 ∧
                (y.1 : ZMod p) * 0 = (c : ZMod p) * 0 ∧
                (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * v.1 2 = (c : ZMod p) * v.1 2
              then (lam h.choose : ℂ) * (lam x.1⁻¹ : ℂ) else 0) = 1 := fun x => by
          rw [Finset.sum_eq_single (x⁻¹ ^ 2)]
          · have hex : ∃ c : (ZMod p)ˣ, (x.1 : ZMod p) * v.1 0 = (c : ZMod p) * v.1 0 ∧
                ((x⁻¹ ^ 2 : Sq).1 : ZMod p) * 0 = (c : ZMod p) * 0 ∧
                (((x.1 * (x⁻¹ ^ 2 : Sq).1)⁻¹ : (ZMod p)ˣ) : ZMod p) * v.1 2 = (c : ZMod p) * v.1 2 := by
              refine ⟨x.1, rfl, (mul_zero _).trans (mul_zero _).symm, ?_⟩
              have : (x.1 * (x⁻¹ ^ 2 : Sq).1)⁻¹ = x.1 := by change (x.1 * x.1⁻¹ ^ 2)⁻¹ = x.1; group
              rw [this]
            rw [dite_eq_left hex]
            have hceq : hex.choose = x.1 := Units.ext (mul_right_cancel₀ hv0 hex.choose_spec.1.symm)
            rw [hceq, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
          · intro y _ hne
            have hnot : ¬ ∃ c : (ZMod p)ˣ, (x.1 : ZMod p) * v.1 0 = (c : ZMod p) * v.1 0 ∧
                (y.1 : ZMod p) * 0 = (c : ZMod p) * 0 ∧
                (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * v.1 2 = (c : ZMod p) * v.1 2 := by
              rintro ⟨c, hc0, _, hc2⟩
              have hcx : c = x.1 := Units.ext (mul_right_cancel₀ hv0 hc0.symm)
              have hxy : (x.1 * y.1)⁻¹ = x.1 := Units.ext ((mul_right_cancel₀ hv2 hc2).trans (congr_arg Units.val hcx))
              apply hne; apply Subtype.ext; change y.1 = x.1⁻¹ ^ 2
              calc y.1 = x.1⁻¹ * ((x.1 * y.1)⁻¹)⁻¹ := by group
                _ = x.1⁻¹ ^ 2 := by rw [hxy, sq]
            rw [dite_eq_right hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, hSq_card]
        push_cast; rfl
      · -- {0, 1}: requires y = x, c = x, summand = 1 -> sum = |Sq| = 2^(a-1)!
        conv_rhs => simp [hv0, hv1, hv2]
        simp only [hv2]
        have hinner : ∀ x : Sq,
            ∑ y : Sq, (if h : ∃ c : (ZMod p)ˣ, (x.1 : ZMod p) * v.1 0 = (c : ZMod p) * v.1 0 ∧
                (y.1 : ZMod p) * v.1 1 = (c : ZMod p) * v.1 1 ∧
                (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * 0 = (c : ZMod p) * 0
              then (lam h.choose : ℂ) * (lam x.1⁻¹ : ℂ) else 0) = 1 := fun x => by
          rw [Finset.sum_eq_single x]
          · have hex : ∃ c : (ZMod p)ˣ, (x.1 : ZMod p) * v.1 0 = (c : ZMod p) * v.1 0 ∧
                (x.1 : ZMod p) * v.1 1 = (c : ZMod p) * v.1 1 ∧
                (((x.1 * x.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * 0 = (c : ZMod p) * 0 :=
              ⟨x.1, rfl, rfl, (mul_zero _).trans (mul_zero _).symm⟩
            rw [dite_eq_left hex]
            have hceq : hex.choose = x.1 := Units.ext (mul_right_cancel₀ hv0 hex.choose_spec.1.symm)
            rw [hceq, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
          · intro y _ hne
            have hnot : ¬ ∃ c : (ZMod p)ˣ, (x.1 : ZMod p) * v.1 0 = (c : ZMod p) * v.1 0 ∧
                (y.1 : ZMod p) * v.1 1 = (c : ZMod p) * v.1 1 ∧
                (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * 0 = (c : ZMod p) * 0 := by
              rintro ⟨c, hc0, hc1, _⟩
              have hcx : c = x.1 := Units.ext (mul_right_cancel₀ hv0 hc0.symm)
              have hcy : c = y.1 := Units.ext (mul_right_cancel₀ hv1 hc1.symm)
              exact hne (Subtype.ext (hcy.symm.trans hcx))
            rw [dite_eq_right hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, hSq_card]
        push_cast; rfl
      · -- {0, 1, 2}: requires x = y = (xy)⁻¹ <=> x^3 = 1 <=> x = 1 (since gcd(3, 2^a) = 1) => sum = 1!
        conv_rhs => simp [hv0, hv1, hv2]
        rw [Finset.sum_eq_single 1]
        · rw [Finset.sum_eq_single 1]
          · have hex : ∃ c : (ZMod p)ˣ, ((1 : Sq).1 : ZMod p) * v.1 0 = (c : ZMod p) * v.1 0 ∧
                ((1 : Sq).1 : ZMod p) * v.1 1 = (c : ZMod p) * v.1 1 ∧
                ((((1 : Sq).1 * (1 : Sq).1)⁻¹ : (ZMod p)ˣ) : ZMod p) * v.1 2 = (c : ZMod p) * v.1 2 :=
              ⟨1, rfl, rfl, by simp⟩
            rw [dite_eq_left hex]
            have hceq : hex.choose = 1 := Units.ext (mul_right_cancel₀ hv0 hex.choose_spec.1.symm)
            rw [hceq, map_one]; simp
          · intro y _ hne
            have hnot : ¬ ∃ c : (ZMod p)ˣ, ((1 : Sq).1 : ZMod p) * v.1 0 = (c : ZMod p) * v.1 0 ∧
                (y.1 : ZMod p) * v.1 1 = (c : ZMod p) * v.1 1 ∧
                ((((1 : Sq).1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * v.1 2 = (c : ZMod p) * v.1 2 := by
              rintro ⟨c, hc0, hc1, _⟩
              have hc1' : c = 1 := Units.ext (mul_right_cancel₀ hv0 hc0.symm)
              have hy1 : y.1 = 1 := Units.ext ((mul_right_cancel₀ hv1 hc1).trans (congr_arg Units.val hc1'))
              exact hne (Subtype.ext hy1)
            rw [dite_eq_right hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hne
          refine Finset.sum_eq_zero fun y _ => ?_
          have hnot : ¬ ∃ c : (ZMod p)ˣ, (x.1 : ZMod p) * v.1 0 = (c : ZMod p) * v.1 0 ∧
              (y.1 : ZMod p) * v.1 1 = (c : ZMod p) * v.1 1 ∧
              (((x.1 * y.1)⁻¹ : (ZMod p)ˣ) : ZMod p) * v.1 2 = (c : ZMod p) * v.1 2 := by
            rintro ⟨c, hc0, hc1, hc2⟩
            have hcx : c = x.1 := Units.ext (mul_right_cancel₀ hv0 hc0.symm)
            have hcy : y.1 = x.1 := Units.ext ((mul_right_cancel₀ hv1 hc1).trans (congr_arg Units.val hcx))
            have hx3 : x.1 ^ 3 = 1 := by
              have h2 : (x.1 * y.1)⁻¹ = x.1 := Units.ext ((mul_right_cancel₀ hv2 hc2).trans (congr_arg Units.val hcx))
              rw [hcy] at h2
              calc x.1 ^ 3 = (x.1 * x.1) * x.1 := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, sq, pow_one]
                _ = (x.1 * x.1) * (x.1 * x.1)⁻¹ := by rw [h2]
                _ = 1 := mul_inv_cancel _
            have hdvd3 : orderOf x.1 ∣ 3 := orderOf_dvd_of_pow_eq_one hx3
            have hdvd2a : orderOf x.1 ∣ 2 ^ a := by rw [← hp, ← ZMod.card_units]; exact orderOf_dvd_card
            have hcop : Nat.Coprime 3 (2 ^ a) := (by decide : Nat.Coprime 3 2).pow_right a
            exact hne (Subtype.ext (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hdvd3 hdvd2a))))
          rw [dite_eq_right hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
    -- Sum S(v) over all nonzero v ∈ Fin 3 → ZMod p!
    rw [hinner_sum]
    simp_rw [hS_eval]
    -- Count each of the 4 nonzero cases in NZ = {v : Fin 3 → ZMod p // v ≠ 0}!
    let NZ := {v : Fin 3 → ZMod p // v ≠ 0}
    let P1 : Finset NZ := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 = 0
    let P2 : Finset NZ := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 = 0
    let P3 : Finset NZ := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 ≠ 0
    let P4 : Finset NZ := Finset.univ.filter fun v => v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 ≠ 0
    have hP1_card : P1.card = n := by
      let f : (ZMod p)ˣ → NZ := fun c => ⟨![(c : ZMod p), 0, 0], fun h => c.ne_zero (congr_fun h 0)⟩
      have hbij : P1.card = Fintype.card (ZMod p)ˣ := by
        refine Finset.card_bij (fun v hv => Units.mk0 (v.1 0) (Finset.mem_filter.mp hv).2.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro v₁ hv₁ v₂ hv₂ h
          have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
          apply Subtype.ext; ext i; rcases fin3_cases_f i with rfl | rfl | rfl
          · exact congr_arg Units.val h
          · exact h1.2.1.trans h2.2.1.symm
          · exact h1.2.2.trans h2.2.2.symm
        · intro c _; refine ⟨f c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.ne_zero, rfl, rfl⟩, Units.ext rfl⟩
      rw [hbij, ZMod.card_units, hp]
    have hP2_card : P2.card = n ^ 2 := by
      have hbij : P2.card = Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) := by
        refine Finset.card_bij (fun v hv => (Units.mk0 (v.1 0) (Finset.mem_filter.mp hv).2.1,
            Units.mk0 (v.1 1) (Finset.mem_filter.mp hv).2.2.1))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro v₁ hv₁ v₂ hv₂ h
          have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
          apply Subtype.ext; ext i; rcases fin3_cases_f i with rfl | rfl | rfl
          · exact congr_arg (fun q => (q.1 : ZMod p)) h
          · exact congr_arg (fun q => (q.2 : ZMod p)) h
          · exact h1.2.2.trans h2.2.2.symm
        · rintro ⟨c₁, c₂⟩ _
          refine ⟨⟨![(c₁ : ZMod p), (c₂ : ZMod p), 0], fun h => c₁.ne_zero (congr_fun h 0)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, c₁.ne_zero, c₂.ne_zero, rfl⟩, Prod.ext (Units.ext rfl) (Units.ext rfl)⟩
      rw [hbij, Fintype.card_prod, ZMod.card_units, hp, sq]
    have hP3_card : P3.card = n ^ 2 := by
      have hbij : P3.card = Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) := by
        refine Finset.card_bij (fun v hv => (Units.mk0 (v.1 0) (Finset.mem_filter.mp hv).2.1,
            Units.mk0 (v.1 2) (Finset.mem_filter.mp hv).2.2.2))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro v₁ hv₁ v₂ hv₂ h
          have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
          apply Subtype.ext; ext i; rcases fin3_cases_f i with rfl | rfl | rfl
          · exact congr_arg (fun q => (q.1 : ZMod p)) h
          · exact h1.2.1.trans h2.2.1.symm
          · exact congr_arg (fun q => (q.2 : ZMod p)) h
        · rintro ⟨c₁, c₂⟩ _
          refine ⟨⟨![(c₁ : ZMod p), 0, (c₂ : ZMod p)], fun h => c₁.ne_zero (congr_fun h 0)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, c₁.ne_zero, rfl, c₂.ne_zero⟩, Prod.ext (Units.ext rfl) (Units.ext rfl)⟩
      rw [hbij, Fintype.card_prod, ZMod.card_units, hp, sq]
    have hP4_card : P4.card = n ^ 3 := by
      have hbij : P4.card = Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ) := by
        refine Finset.card_bij (fun v hv => (Units.mk0 (v.1 0) (Finset.mem_filter.mp hv).2.1,
            Units.mk0 (v.1 1) (Finset.mem_filter.mp hv).2.2.1,
            Units.mk0 (v.1 2) (Finset.mem_filter.mp hv).2.2.2))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro v₁ hv₁ v₂ hv₂ h
          apply Subtype.ext; ext i; rcases fin3_cases_f i with rfl | rfl | rfl
          · exact congr_arg (fun q => (q.1 : ZMod p)) h
          · exact congr_arg (fun q => (q.2.1 : ZMod p)) h
          · exact congr_arg (fun q => (q.2.2 : ZMod p)) h
        · rintro ⟨c₁, c₂, c₃⟩ _
          refine ⟨⟨![(c₁ : ZMod p), (c₂ : ZMod p), (c₃ : ZMod p)], fun h => c₁.ne_zero (congr_fun h 0)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, c₁.ne_zero, c₂.ne_zero, c₃.ne_zero⟩,
            Prod.ext (Units.ext rfl) (Prod.ext (Units.ext rfl) (Units.ext rfl))⟩
      rw [hbij, Fintype.card_prod, Fintype.card_prod, ZMod.card_units, hp]; ring
    have hsum_val : ∑ v : NZ,
        (if v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 = 0 then (Nat.card U : ℂ)
         else if v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 = 0 then (2 ^ (a - 1) : ℂ)
         else if v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 ≠ 0 then (2 ^ (a - 1) : ℂ)
         else if v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 ≠ 0 then 1
         else 0) =
        (P1.card : ℂ) * (Nat.card U : ℂ) + (P2.card : ℂ) * (2 ^ (a - 1) : ℂ) +
        (P3.card : ℂ) * (2 ^ (a - 1) : ℂ) + (P4.card : ℂ) * 1 := by
      have hdecomp : ∀ v : NZ,
          (if v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 = 0 then (Nat.card U : ℂ)
           else if v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 = 0 then (2 ^ (a - 1) : ℂ)
           else if v.1 0 ≠ 0 ∧ v.1 1 = 0 ∧ v.1 2 ≠ 0 then (2 ^ (a - 1) : ℂ)
           else if v.1 0 ≠ 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 ≠ 0 then 1
           else 0) =
          (if v ∈ P1 then (Nat.card U : ℂ) else 0) +
          (if v ∈ P2 then (2 ^ (a - 1) : ℂ) else 0) +
          (if v ∈ P3 then (2 ^ (a - 1) : ℂ) else 0) +
          (if v ∈ P4 then (1 : ℂ) else 0) := fun v => by
        simp only [P1, P2, P3, P4, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h0 : v.1 0 = 0 <;> by_cases h1 : v.1 1 = 0 <;> by_cases h2 : v.1 2 = 0 <;> simp [h0, h1, h2]
      simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_val, hP1_card, hP2_card, hP3_card, hP4_card, hU_card]
    have hpow_rel1 : (n : ℂ) = 2 * (2 : ℂ) ^ (a - 1) := by
      dsimp only [n]; rw [show 2 ^ a = 2 * 2 ^ (a - 1) by rw [← pow_succ', show a - 1 + 1 = a by omega]]; push_cast; ring
    have hpow_rel2 : ((2 ^ (2 * a - 2) : ℕ) : ℂ) = ((2 : ℂ) ^ (a - 1)) ^ 2 := by
      rw [← pow_mul]; push_cast; congr 1; omega
    have hne_U : ((2 ^ (2 * a - 2) : ℕ) : ℂ) * (n : ℂ) ≠ 0 := by
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))) (Nat.cast_ne_zero.mpr hn_pos.ne')
    rw [inv_mul_eq_iff_eq_mul₀ hne_U, hpow_rel2]
    push_cast
    rw [hpow_rel1]
    ring
  -- Contradiction: 9 = 2 * m in ℂ implies 9 = 2 * m in ℤ!
  obtain ⟨m, hm⟩ := hinner_even
  rw [hinner_eq9] at hm
  have hm_int : (9 : ℤ) = 2 * m := by exact_mod_cast hm
  omega

end Rukolaine.Proofs
