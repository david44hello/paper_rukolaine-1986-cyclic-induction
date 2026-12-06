/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.PSL2Classification
public import Rukolaine.Proofs.PSU3Mersenne
public import Rukolaine.Proofs.Theorem11

/-!
# Section 4: `PSU_3(p)` (`p + 1 = 2^a ≥ 4`) — Condition `(F)` and Overgroup Exclusion

This module proves (100% CFSG-free):
1. Explicit anti-diagonal Hermitian model `SU3J p ≃* SU3 p 1` (`p + 1 = 2^a ≥ 4`), its Bruhat
   decomposition `SU3J p = B_J ⊔ B_J * w_J * P_J`, exact cardinality `p^3 (p^2 - 1) (p^3 + 1)`,
   and `aut_SU3_mersenne`: every automorphism of `SU3 p 1` is either inner or inner composed with
   entrywise Frobenius `σ(x) = x^p`.
2. `hasConditionF_PSU3_mersenne`: `HasConditionF (PSU3 p 1)` for every odd prime `p` with
   `p + 1 = 2^a`.
3. `not_hasPropertyR_PSU3_mersenne_overgroup`: no almost-simple group `G` with socle
   `S ≃* PSU3 p 1` (`p + 1 = 2^a`) satisfies Property `(R)` (for `G = S` by `PSU3Mersenne`;
   for `G > S` by `⟨c, s⟩ ≅ Q_8` centralizing an explicit order-`p` unipotent element of `SU_2(p)`,
   violating Condition `(F)`).
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical BigOperators Matrix

namespace Rukolaine.Proofs

section PSU3FieldHelpers

private abbrev U3K (p : ℕ) [Fact p.Prime] : Type := GaloisField p 2

private abbrev u3Sig (p : ℕ) [Fact p.Prime] : U3K p ≃+* U3K p := galoisFrobEquiv p 2

private lemma u3K_card (p : ℕ) [Fact p.Prime] : Nat.card (U3K p) = p ^ 2 :=
  GaloisField.card p 2 (by decide)

private lemma u3Sig_apply (p : ℕ) [Fact p.Prime] (x : U3K p) : u3Sig p x = x ^ p := by
  have h := galoisFrobEquiv_pow_apply p 2 1 x; simpa using h

private lemma u3Sig_sig (p : ℕ) [Fact p.Prime] (x : U3K p) : u3Sig p (u3Sig p x) = x := by
  have h := congr_arg (fun f : U3K p ≃+* U3K p => f x) (galoisFrobEquiv_pow_eq_one p 2 (by decide))
  simpa [sq] using h

private lemma u3_two_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : U3K p) ≠ 0 := by
  intro h2
  have hp_prime : p.Prime := Fact.out
  haveI : CharP (U3K p) p := inferInstance
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (U3K p) p 2).mp (by simpa using h2)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hdvd)

private lemma fin3_cases_u (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma u3_val_mul {p : ℕ} [Fact p.Prime] (A B : SL(3, U3K p)) : (A * B).1 = A.1 * B.1 := rfl
private lemma u3_su3_val_mul {p : ℕ} [Fact p.Prime] (A B : SU3 p 1) : (A * B).1.1 = A.1.1 * B.1.1 := rfl

private lemma isCyclic_of_injective_hom_u {G1 G2 : Type*} [Group G1] [Group G2]
    (hG2 : IsCyclic G2) (f : G1 →* G2) (hf : Function.Injective f) : IsCyclic G1 := by
  haveI : IsCyclic G2 := hG2
  have hR : IsCyclic f.range := inferInstance
  obtain ⟨g0, hg0⟩ := hR.exists_generator
  obtain ⟨p0, hp0⟩ := f.rangeRestrict_surjective g0
  refine ⟨p0, fun y => ?_⟩
  rcases hg0 (f.rangeRestrict y) with ⟨k, hk⟩
  exact ⟨k, hf (by
    have h1 : f.rangeRestrict (p0 ^ k) = f.rangeRestrict y := by rw [map_zpow, hp0]; exact hk
    exact congr_arg Subtype.val h1)⟩

private def u3SylowOfCardEqPPart {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (H : Subgroup G) (hHp : IsPGroup p H) (hHcard : Nat.card H = pPart p (Nat.card G)) :
    Sylow p G :=
  let P := hHp.exists_le_sylow.choose
  have hle : H ≤ (P : Subgroup G) := hHp.exists_le_sylow.choose_spec
  have heq : (P : Subgroup G) = H := (Subgroup.eq_of_le_of_card_ge hle (by
    have h1 := P.card_eq_multiplicity; change Nat.card P = pPart p (Nat.card G) at h1
    rw [h1, hHcard])).symm
  { toSubgroup := H
    isPGroup' := hHp
    is_maximal' := fun {Q} hQp hHQ => by
      rw [← heq] at hHQ ⊢; exact P.is_maximal' hQp hHQ }

/-- For odd prime `p` with `p + 1 = 2^a` (hence `a ≥ 2`), `U3K p` has an element `i` with
`i^2 = -1` and `σ(i) = -i`, and an element `α` with `α * σ(α) = -1`. -/
private lemma u3_exists_i_and_norm_neg_one (p a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp : p + 1 = 2 ^ a) :
    (∃ i : U3K p, i ^ 2 = -1 ∧ u3Sig p i = -i) ∧
    (∃ α : U3K p, α * u3Sig p α = -1) := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> omega
  let _ : Fintype (U3K p) := Fintype.ofFinite _
  have hcard_u : Nat.card (U3K p)ˣ = p ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, u3K_card p]
  obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := (U3K p)ˣ)
  have hord_g0 : orderOf g0 = p ^ 2 - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg0, hcard_u]
  have hfact : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]; ring
  have h4_dvd : 4 ∣ p ^ 2 - 1 := by
    rw [hfact, hp]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 ha2) (p - 1)
  constructor
  · let iu : (U3K p)ˣ := g0 ^ ((p ^ 2 - 1) / 4)
    have hiu_ord : orderOf iu = 4 := by
      rw [orderOf_pow, hord_g0, Nat.gcd_eq_right (Nat.div_dvd_of_dvd h4_dvd)]
      exact Nat.div_div_self h4_dvd (Nat.sub_ne_zero_of_lt (by nlinarith : 1 < p ^ 2))
    have hi2 : (iu : U3K p) ^ 2 = -1 := by
      have hi4 : (iu : U3K p) ^ 4 = 1 := by
        have := pow_orderOf_eq_one iu; rw [hiu_ord] at this; simpa using congr_arg Units.val this
      have hsq : ((iu : U3K p) ^ 2) ^ 2 = 1 := by linear_combination hi4
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exfalso
        have h2 : iu ^ 2 = 1 := Units.ext (by simpa using h1)
        have := orderOf_dvd_of_pow_eq_one h2; rw [hiu_ord] at this; exact (by decide : ¬ 4 ∣ 2) this
      · exact hm1
    have hsig_i : u3Sig p (iu : U3K p) = -(iu : U3K p) := by
      rw [u3Sig_apply]
      have h4_dvd_p1 : 4 ∣ p + 1 := by rw [hp]; exact Nat.pow_dvd_pow 2 ha2
      rcases h4_dvd_p1 with ⟨t, ht⟩
      have hp_eq : p = 4 * (t - 1) + 3 := by omega
      have hi4 : (iu : U3K p) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hi2]; ring
      have hi_pow : (iu : U3K p) ^ p = (iu : U3K p) ^ (4 * (t - 1) + 3) := congr_arg ((iu : U3K p) ^ ·) hp_eq
      rw [hi_pow, pow_add, pow_mul, hi4, one_pow, one_mul, pow_succ, hi2]; ring
    exact ⟨(iu : U3K p), hi2, hsig_i⟩
  · -- (-1 : (U3K p)ˣ) has order 2, and (p^2 - 1) / 2 = (p - 1) * 2^(a - 1) is divisible by (p + 1) when...
    -- WAIT: (p - 1) is EVEN, so (p - 1) / 2 * (p + 1) = (p^2 - 1) / 2!
    -- Therefore α := g0 ^ ((p - 1) / 2) has α^(p + 1) = g0 ^ ((p^2 - 1) / 2) = -1!!
    have h2_dvd_pm1 : 2 ∣ p - 1 := by
      have h2_p1 : 2 ∣ p + 1 := by rw [hp]; exact dvd_pow_self 2 (by omega)
      omega
    let αu : (U3K p)ˣ := g0 ^ ((p - 1) / 2)
    have hα_norm : αu ^ (p + 1) = -1 := by
      have hexp : (p - 1) / 2 * (p + 1) = (p ^ 2 - 1) / 2 := by
        rw [hfact]; exact Nat.div_mul_right_comm h2_dvd_pm1 (p + 1)
      rw [← pow_mul, hexp]
      have h2_dvd_p2 : 2 ∣ p ^ 2 - 1 := by rw [hfact]; exact dvd_mul_of_dvd_left h2_dvd_pm1 _
      have hord2 : orderOf (g0 ^ ((p ^ 2 - 1) / 2)) = 2 := by
        rw [orderOf_pow, hord_g0, Nat.gcd_eq_right (Nat.div_dvd_of_dvd h2_dvd_p2)]
        exact Nat.div_div_self h2_dvd_p2 (Nat.sub_ne_zero_of_lt (by nlinarith : 1 < p ^ 2))
      have hsq : ((g0 ^ ((p ^ 2 - 1) / 2) : (U3K p)ˣ) : U3K p) ^ 2 = 1 := by
        have := pow_orderOf_eq_one (g0 ^ ((p ^ 2 - 1) / 2)); rw [hord2] at this
        simpa using congr_arg Units.val this
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exfalso
        have h1' : g0 ^ ((p ^ 2 - 1) / 2) = 1 := Units.ext h1
        rw [h1', orderOf_one] at hord2; exact (by decide : 1 ≠ 2) hord2
      · exact Units.ext hm1
    refine ⟨(αu : U3K p), ?_⟩
    rw [u3Sig_apply, ← pow_succ']
    have := congr_arg Units.val hα_norm
    simpa [Units.val_pow_eq_pow_val] using this

end PSU3FieldHelpers

section SU3AntiDiagBruhat

/-- Anti-diagonal Hermitian form `J = [[0,0,1],[0,1,0],[1,0,0]]`. -/
private def u3J (p : ℕ) [Fact p.Prime] : Matrix (Fin 3) (Fin 3) (U3K p) :=
  Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]

/-- The anti-diagonal special unitary group `SU3J p ≤ SL(3, U3K p)`:
matrices `A` satisfying `Aᵀ * J * σ(A) = J`. -/
private def SU3J (p : ℕ) [Fact p.Prime] : Subgroup (SL(3, U3K p)) where
  carrier := {A | (A.1)ᵀ * u3J p * Matrix.map A.1 (u3Sig p).toRingHom = u3J p}
  one_mem' := by
    show (1 : Matrix (Fin 3) (Fin 3) (U3K p))ᵀ * u3J p * Matrix.map 1 (u3Sig p).toRingHom = u3J p
    simp
  mul_mem' {A B} hA hB := by
    show (A.1 * B.1)ᵀ * u3J p * Matrix.map (A.1 * B.1) (u3Sig p).toRingHom = u3J p
    rw [Matrix.transpose_mul, Matrix.map_mul]
    calc B.1ᵀ * A.1ᵀ * u3J p * (Matrix.map A.1 (u3Sig p).toRingHom * Matrix.map B.1 (u3Sig p).toRingHom)
        = B.1ᵀ * (A.1ᵀ * u3J p * Matrix.map A.1 (u3Sig p).toRingHom) * Matrix.map B.1 (u3Sig p).toRingHom := by
          simp only [Matrix.mul_assoc]
      _ = B.1ᵀ * u3J p * Matrix.map B.1 (u3Sig p).toRingHom := by rw [hA]
      _ = u3J p := hB
  inv_mem' {A} hA := by
    change A.1ᵀ * u3J p * Matrix.map A.1 (u3Sig p).toRingHom = u3J p at hA
    show A⁻¹.1ᵀ * u3J p * Matrix.map A⁻¹.1 (u3Sig p).toRingHom = u3J p
    have hmul : A.1 * A⁻¹.1 = 1 := congr_arg Subtype.val (mul_inv_cancel A)
    have hT : A⁻¹.1ᵀ * A.1ᵀ = 1 := by rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    have hM : Matrix.map A.1 (u3Sig p).toRingHom * Matrix.map A⁻¹.1 (u3Sig p).toRingHom = 1 := by
      rw [← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
    calc A⁻¹.1ᵀ * u3J p * Matrix.map A⁻¹.1 (u3Sig p).toRingHom
        = A⁻¹.1ᵀ * (A.1ᵀ * u3J p * Matrix.map A.1 (u3Sig p).toRingHom) * Matrix.map A⁻¹.1 (u3Sig p).toRingHom := by rw [hA]
      _ = (A⁻¹.1ᵀ * A.1ᵀ) * u3J p * (Matrix.map A.1 (u3Sig p).toRingHom * Matrix.map A⁻¹.1 (u3Sig p).toRingHom) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * u3J p * 1 := by rw [hT, hM]
      _ = u3J p := by simp

/-- Explicit isomorphism `SU3 p 1 ≃* SU3J p` via `C = [[1, 0, 1/2], [0, 1, 0], [α, 0, -α/2]]`
with `α * σ(α) = -1` (so `Cᵀ * σ(C) = J`). -/
private lemma su3_mulEquiv_su3J (p a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp : p + 1 = 2 ^ a) :
    Nonempty (SU3 p 1 ≃* SU3J p) := by
  have h2ne : (2 : U3K p) ≠ 0 := u3_two_ne_zero p hp2
  obtain ⟨_, α, hα⟩ := u3_exists_i_and_norm_neg_one p a hp2 hp
  have hα_ne : α ≠ 0 := fun h => by rw [h, zero_mul] at hα; exact zero_ne_one (by linear_combination -hα)
  have hσα_ne : u3Sig p α ≠ 0 := fun h => by rw [h, mul_zero] at hα; exact zero_ne_one (by linear_combination -hα)
  let C : Matrix (Fin 3) (Fin 3) (U3K p) := Matrix.of ![![1, 0, 2⁻¹], ![0, 1, 0], ![α, 0, -(α * 2⁻¹)]]
  let Cinv : Matrix (Fin 3) (Fin 3) (U3K p) := Matrix.of ![![2⁻¹, 0, (2 * α)⁻¹], ![0, 1, 0], ![1, 0, -α⁻¹]]
  have hCCinv : C * Cinv = 1 := by
    ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
      simp [C, Cinv, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [h2ne, hα_ne] <;> ring
  have hCinvC : Cinv * C = 1 := by
    ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
      simp [C, Cinv, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [h2ne, hα_ne] <;> ring
  have hC_det_mul : Cinv.det * C.det = 1 := by rw [← Matrix.det_mul, hCinvC, Matrix.det_one]
  have hC_herm : Cᵀ * Matrix.map C (u3Sig p).toRingHom = u3J p := by
    have hsig2 : u3Sig p (2⁻¹ : U3K p) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
    ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
      simp [C, u3J, Matrix.mul_apply, Fin.sum_univ_three, hsig2, map_neg, map_mul] <;>
      first | field_simp [h2ne]; linear_combination hα | field_simp [h2ne]; linear_combination -hα
  have hC_herm_inv : Cinvᵀ * u3J p * Matrix.map Cinv (u3Sig p).toRingHom = 1 := by
    have hT : Cinvᵀ * Cᵀ = 1 := by rw [← Matrix.transpose_mul, hCCinv, Matrix.transpose_one]
    have hM : Matrix.map C (u3Sig p).toRingHom * Matrix.map Cinv (u3Sig p).toRingHom = 1 := by
      rw [← Matrix.map_mul, hCCinv, Matrix.map_one _ (map_zero _) (map_one _)]
    calc Cinvᵀ * u3J p * Matrix.map Cinv (u3Sig p).toRingHom
        = Cinvᵀ * (Cᵀ * Matrix.map C (u3Sig p).toRingHom) * Matrix.map Cinv (u3Sig p).toRingHom := by rw [hC_herm]
      _ = (Cinvᵀ * Cᵀ) * (Matrix.map C (u3Sig p).toRingHom * Matrix.map Cinv (u3Sig p).toRingHom) := by simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [hT, hM]
      _ = 1 := Matrix.one_mul 1
  -- Map A ∈ SU3 p 1 to Cinv * A * C ∈ SU3J p!
  refine ⟨{
    toFun := fun A =>
      ⟨⟨Cinv * A.1.1 * C, by
        have hAdet : A.1.1.det = 1 := A.1.2
        rw [Matrix.det_mul, Matrix.det_mul, hAdet, mul_one, hC_det_mul]⟩, by
        change (Cinv * A.1.1 * C)ᵀ * u3J p * Matrix.map (Cinv * A.1.1 * C) (u3Sig p).toRingHom = u3J p
        have hA : A.1.1ᵀ * Matrix.map A.1.1 (u3Sig p).toRingHom = 1 := by
          have := A.2; simpa [SU3, pow_one] using this
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.map_mul, Matrix.map_mul]
        calc Cᵀ * (A.1.1ᵀ * Cinvᵀ) * u3J p *
              (Matrix.map Cinv (u3Sig p).toRingHom * Matrix.map A.1.1 (u3Sig p).toRingHom * Matrix.map C (u3Sig p).toRingHom)
            = Cᵀ * A.1.1ᵀ * (Cinvᵀ * u3J p * Matrix.map Cinv (u3Sig p).toRingHom) *
              Matrix.map A.1.1 (u3Sig p).toRingHom * Matrix.map C (u3Sig p).toRingHom := by simp only [Matrix.mul_assoc]
          _ = Cᵀ * (A.1.1ᵀ * Matrix.map A.1.1 (u3Sig p).toRingHom) * Matrix.map C (u3Sig p).toRingHom := by
              rw [hC_herm_inv]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = Cᵀ * Matrix.map C (u3Sig p).toRingHom := by rw [hA, Matrix.mul_one]
          _ = u3J p := hC_herm⟩
    invFun := fun B =>
      ⟨⟨C * B.1.1 * Cinv, by
        have hBdet : B.1.1.det = 1 := B.1.2
        have h1 : C.det * 1 * Cinv.det = Cinv.det * C.det := by ring
        rw [Matrix.det_mul, Matrix.det_mul, hBdet, h1, hC_det_mul]⟩, by
        change (C * B.1.1 * Cinv)ᵀ * Matrix.map (C * B.1.1 * Cinv) ((u3Sig p) ^ 1).toRingHom = 1
        rw [pow_one]
        have hB : B.1.1ᵀ * u3J p * Matrix.map B.1.1 (u3Sig p).toRingHom = u3J p := B.2
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.map_mul, Matrix.map_mul]
        calc Cinvᵀ * (B.1.1ᵀ * Cᵀ) *
              (Matrix.map C (u3Sig p).toRingHom * Matrix.map B.1.1 (u3Sig p).toRingHom * Matrix.map Cinv (u3Sig p).toRingHom)
            = Cinvᵀ * (B.1.1ᵀ * (Cᵀ * Matrix.map C (u3Sig p).toRingHom) * Matrix.map B.1.1 (u3Sig p).toRingHom) *
              Matrix.map Cinv (u3Sig p).toRingHom := by simp only [Matrix.mul_assoc]
          _ = Cinvᵀ * u3J p * Matrix.map Cinv (u3Sig p).toRingHom := by rw [hC_herm, hB]
          _ = 1 := hC_herm_inv⟩
    left_inv := fun A => Subtype.ext (Subtype.ext (by
      change C * (Cinv * A.1.1 * C) * Cinv = A.1.1
      calc C * (Cinv * A.1.1 * C) * Cinv = (C * Cinv) * A.1.1 * (C * Cinv) := by simp only [Matrix.mul_assoc]
        _ = A.1.1 := by rw [hCCinv, Matrix.one_mul, Matrix.mul_one]))
    right_inv := fun B => Subtype.ext (Subtype.ext (by
      change Cinv * (C * B.1.1 * Cinv) * C = B.1.1
      calc Cinv * (C * B.1.1 * Cinv) * C = (Cinv * C) * B.1.1 * (Cinv * C) := by simp only [Matrix.mul_assoc]
        _ = B.1.1 := by rw [hCinvC, Matrix.one_mul, Matrix.mul_one]))
    map_mul' := fun A B => Subtype.ext (Subtype.ext (by
      change Cinv * (A.1.1 * B.1.1) * C = (Cinv * A.1.1 * C) * (Cinv * B.1.1 * C)
      calc Cinv * (A.1.1 * B.1.1) * C = Cinv * A.1.1 * 1 * B.1.1 * C := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = Cinv * A.1.1 * (C * Cinv) * B.1.1 * C := by rw [hCCinv]
        _ = (Cinv * A.1.1 * C) * (Cinv * B.1.1 * C) := by simp only [Matrix.mul_assoc])) }⟩

/-- Unipotent element `U(u, v) = [[1, u, v], [0, 1, -σ u], [0, 0, 1]] ∈ SU3J p`
for `v + σ v + u * σ u = 0`. -/
private def u3U (p : ℕ) [Fact p.Prime] (u v : U3K p) (huv : v + u3Sig p v + u * u3Sig p u = 0) : SU3J p :=
  ⟨⟨Matrix.of ![![1, u, v], ![0, 1, -(u3Sig p u)], ![0, 0, 1]], by rw [Matrix.det_fin_three]; simp⟩, by
    change (Matrix.of ![![1, u, v], ![0, 1, -(u3Sig p u)], ![0, 0, 1]])ᵀ * u3J p *
      Matrix.map (Matrix.of ![![1, u, v], ![0, 1, -(u3Sig p u)], ![0, 0, 1]]) (u3Sig p).toRingHom = u3J p
    ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
      simp [u3J, Matrix.mul_apply, Fin.sum_univ_three, u3Sig_sig]
    linear_combination huv⟩

/-- Diagonal torus element `D(λ) = diag(λ, σ λ / λ, (σ λ)⁻¹) ∈ SU3J p` for `λ ∈ (U3K p)ˣ`. -/
private def u3D (p : ℕ) [Fact p.Prime] (lam : (U3K p)ˣ) : SU3J p :=
  have hsig_ne : u3Sig p (lam : U3K p) ≠ 0 := fun h => lam.ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))
  ⟨⟨Matrix.diagonal ![(lam : U3K p), u3Sig p (lam : U3K p) / (lam : U3K p), (u3Sig p (lam : U3K p))⁻¹], by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      change (lam : U3K p) * (u3Sig p (lam : U3K p) / (lam : U3K p)) * (u3Sig p (lam : U3K p))⁻¹ = 1
      field_simp [lam.ne_zero, hsig_ne]⟩, by
    change (Matrix.diagonal _)ᵀ * u3J p * Matrix.map (Matrix.diagonal _) (u3Sig p).toRingHom = u3J p
    ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
      simp [u3J, Matrix.mul_apply, Fin.sum_univ_three, u3Sig_sig] <;> field_simp [lam.ne_zero, hsig_ne]⟩

/-- Weyl involution `w_J = [[0, 0, 1], [0, -1, 0], [1, 0, 0]] ∈ SU3J p`. -/
private def u3W (p : ℕ) [Fact p.Prime] : SU3J p :=
  ⟨⟨Matrix.of ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]], by rw [Matrix.det_fin_three]; simp⟩, by
    change (Matrix.of ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]])ᵀ * u3J p *
      Matrix.map (Matrix.of ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]]) (u3Sig p).toRingHom = u3J p
    ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
      simp [u3J, Matrix.mul_apply, Fin.sum_univ_three]⟩

private lemma u3U_mul (p : ℕ) [Fact p.Prime] {u₁ v₁ u₂ v₂ : U3K p}
    (h1 : v₁ + u3Sig p v₁ + u₁ * u3Sig p u₁ = 0) (h2 : v₂ + u3Sig p v₂ + u₂ * u3Sig p u₂ = 0) :
    u3U p u₁ v₁ h1 * u3U p u₂ v₂ h2 =
      u3U p (u₁ + u₂) (v₁ + v₂ - u₁ * u3Sig p u₂) (by
        simp only [map_add, map_sub, map_mul, u3Sig_sig]
        linear_combination h1 + h2) := by
  apply Subtype.ext; apply Subtype.ext; ext i j
  simp only [Subgroup.coe_mul, u3_val_mul]
  rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
    simp [u3U, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma u3U_zero (p : ℕ) [Fact p.Prime] :
    u3U p 0 0 (by simp) = 1 := by
  apply Subtype.ext; apply Subtype.ext; ext i j
  rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;> simp [u3U]

private lemma u3U_inv (p : ℕ) [Fact p.Prime] {u v : U3K p} (h : v + u3Sig p v + u * u3Sig p u = 0) :
    (u3U p u v h)⁻¹ = u3U p (-u) (u3Sig p v) (by
      simp only [u3Sig_sig, map_neg, neg_mul, mul_neg, neg_neg]; linear_combination h) := by
  apply inv_eq_of_mul_eq_one_left
  rw [u3U_mul]
  apply Subtype.ext; apply Subtype.ext; ext i j
  rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
    simp [u3U] <;> linear_combination h

private lemma u3U_inj (p : ℕ) [Fact p.Prime] {u₁ v₁ u₂ v₂ : U3K p}
    {h1 : v₁ + u3Sig p v₁ + u₁ * u3Sig p u₁ = 0} {h2 : v₂ + u3Sig p v₂ + u₂ * u3Sig p u₂ = 0}
    (heq : u3U p u₁ v₁ h1 = u3U p u₂ v₂ h2) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hm := congr_arg (fun z : SU3J p => z.1.1) heq
  exact ⟨by simpa [u3U] using congr_fun (congr_fun hm 0) 1,
    by simpa [u3U] using congr_fun (congr_fun hm 0) 2⟩

private lemma u3D_mul (p : ℕ) [Fact p.Prime] (x y : (U3K p)ˣ) :
    u3D p x * u3D p y = u3D p (x * y) := by
  apply Subtype.ext; apply Subtype.ext; ext i j
  simp only [Subgroup.coe_mul, u3_val_mul]
  rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
    (simp [u3D, Matrix.mul_apply, Fin.sum_univ_three, Units.val_mul,
      map_mul, mul_div_mul_comm, mul_inv]; try ring)

private lemma u3D_one (p : ℕ) [Fact p.Prime] : u3D p 1 = 1 := by
  apply Subtype.ext; apply Subtype.ext; ext i j
  rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;> simp [u3D]

private lemma u3D_inv (p : ℕ) [Fact p.Prime] (x : (U3K p)ˣ) : (u3D p x)⁻¹ = u3D p x⁻¹ :=
  inv_eq_of_mul_eq_one_left (by rw [u3D_mul, inv_mul_cancel, u3D_one])

private lemma u3D_inj (p : ℕ) [Fact p.Prime] : Function.Injective (u3D p) := fun x y h => by
  have hm := congr_fun (congr_fun (congr_arg (fun z : SU3J p => z.1.1) h) 0) 0
  exact Units.ext (by simpa [u3D] using hm)

private lemma u3W_sq (p : ℕ) [Fact p.Prime] : u3W p * u3W p = 1 := by
  apply Subtype.ext; apply Subtype.ext; ext i j
  simp only [Subgroup.coe_mul, u3_val_mul]
  rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
    simp [u3W, Matrix.mul_apply, Fin.sum_univ_three]

private lemma u3W_inv (p : ℕ) [Fact p.Prime] : (u3W p)⁻¹ = u3W p :=
  inv_eq_of_mul_eq_one_left (u3W_sq p)

private lemma u3D_conj_U (p : ℕ) [Fact p.Prime] (lam : (U3K p)ˣ) {u v : U3K p}
    (h : v + u3Sig p v + u * u3Sig p u = 0) :
    u3D p lam * u3U p u v h * (u3D p lam)⁻¹ =
      u3U p (((lam : U3K p) ^ 2 / u3Sig p (lam : U3K p)) * u) (((lam : U3K p) * u3Sig p (lam : U3K p)) * v) (by
        have hsig_ne : u3Sig p (lam : U3K p) ≠ 0 := fun h0 => lam.ne_zero ((u3Sig p).injective (h0.trans (map_zero _).symm))
        simp only [map_mul, map_div₀, map_pow, u3Sig_sig]
        field_simp [lam.ne_zero, hsig_ne]
        linear_combination (lam : U3K p) * u3Sig p (lam : U3K p) * h) := by
  have hsig_ne : u3Sig p (lam : U3K p) ≠ 0 := fun h0 => lam.ne_zero ((u3Sig p).injective (h0.trans (map_zero _).symm))
  have hinv : ((lam⁻¹ : (U3K p)ˣ) : U3K p) = (lam : U3K p)⁻¹ := Units.val_inv_eq_inv_val lam
  rw [u3D_inv]
  apply Subtype.ext; apply Subtype.ext; ext i j
  simp only [Subgroup.coe_mul, u3_val_mul]
  rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
    simp [u3D, u3U, Matrix.mul_apply, Fin.sum_univ_three, hinv,
      map_inv₀, map_div₀, map_pow, u3Sig_sig] <;> field_simp [lam.ne_zero, hsig_ne] <;> ring

private lemma u3W_conj_D (p : ℕ) [Fact p.Prime] (lam : (U3K p)ˣ) :
    u3W p * u3D p lam * u3W p =
      u3D p (Units.mk0 (u3Sig p (lam : U3K p))⁻¹ (inv_ne_zero fun h => lam.ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm)))) := by
  have hsig_ne : u3Sig p (lam : U3K p) ≠ 0 := fun h => lam.ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))
  apply Subtype.ext; apply Subtype.ext; ext i j
  simp only [Subgroup.coe_mul, u3_val_mul]
  rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
    simp [u3W, u3D, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      map_inv₀, u3Sig_sig] <;> field_simp [lam.ne_zero, hsig_ne]

/-- Exact 9-entry Bruhat identity for `SU3J p`:
for `v ≠ 0`, `w_J * U(u, v) * w_J = U(-u / σ v, v⁻¹) * D((σ v)⁻¹) * w_J * U(-u / v, v⁻¹)`. -/
private lemma u3_bruhat_identity (p : ℕ) [Fact p.Prime] {u v : U3K p}
    (h : v + u3Sig p v + u * u3Sig p u = 0) (hv : v ≠ 0) :
    have hσv : u3Sig p v ≠ 0 := fun h0 => hv ((u3Sig p).injective (h0.trans (map_zero _).symm))
    have h1 : v⁻¹ + u3Sig p v⁻¹ + (-u / u3Sig p v) * u3Sig p (-u / u3Sig p v) = 0 := by
      simp only [map_inv₀, map_div₀, map_neg, u3Sig_sig]
      field_simp [hv, hσv]; linear_combination h
    have h2 : v⁻¹ + u3Sig p v⁻¹ + (-u / v) * u3Sig p (-u / v) = 0 := by
      simp only [map_inv₀, map_div₀, map_neg, u3Sig_sig]
      field_simp [hv, hσv]; linear_combination h
    u3W p * u3U p u v h * u3W p =
      u3U p (-u / u3Sig p v) v⁻¹ h1 * u3D p (Units.mk0 (u3Sig p v)⁻¹ (inv_ne_zero hσv)) *
      u3W p * u3U p (-u / v) v⁻¹ h2 := by
  intro hσv h1 h2
  apply Subtype.ext; apply Subtype.ext
  simp only [Subgroup.coe_mul, u3_val_mul]
  ext i j
  rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
    simp [u3W, u3U, u3D, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      map_inv₀, map_div₀, map_neg, u3Sig_sig, Units.val_mk0, Units.val_inv_eq_inv_val] <;>
    (try field_simp [hv, hσv]) <;>
    (first | linear_combination h | linear_combination -h | ring)

/-- The Sylow `p`-subgroup `P_J = {U(u, v)} ≤ SU3J p`, torus `T_J = {D(λ)}`, and Borel `B_J = P_J ⋊ T_J`. -/
private def u3P (p : ℕ) [Fact p.Prime] : Subgroup (SU3J p) where
  carrier := {g | ∃ (u v : U3K p) (h : v + u3Sig p v + u * u3Sig p u = 0), g = u3U p u v h}
  one_mem' := ⟨0, 0, by simp, (u3U_zero p).symm⟩
  mul_mem' := by rintro _ _ ⟨u₁, v₁, h1, rfl⟩ ⟨u₂, v₂, h2, rfl⟩; exact ⟨_, _, _, u3U_mul p h1 h2⟩
  inv_mem' := by rintro _ ⟨u, v, h, rfl⟩; exact ⟨_, _, _, u3U_inv p h⟩

private def u3T (p : ℕ) [Fact p.Prime] : Subgroup (SU3J p) where
  carrier := {g | ∃ lam : (U3K p)ˣ, g = u3D p lam}
  one_mem' := ⟨1, (u3D_one p).symm⟩
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, u3D_mul p x y⟩
  inv_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨x⁻¹, u3D_inv p x⟩

private def u3B (p : ℕ) [Fact p.Prime] : Subgroup (SU3J p) where
  carrier := {g | ∃ (u v : U3K p) (h : v + u3Sig p v + u * u3Sig p u = 0) (lam : (U3K p)ˣ),
    g = u3U p u v h * u3D p lam}
  one_mem' := ⟨0, 0, by simp, 1, by rw [u3U_zero, u3D_one, mul_one]⟩
  mul_mem' := by
    rintro _ _ ⟨u₁, v₁, h1, x, rfl⟩ ⟨u₂, v₂, h2, y, rfl⟩
    have hconj := u3D_conj_U p x h2
    have hswap : u3D p x * u3U p u₂ v₂ h2 = (u3D p x * u3U p u₂ v₂ h2 * (u3D p x)⁻¹) * u3D p x := by group
    rw [hconj] at hswap
    set u₂' := ((x : U3K p) ^ 2 / u3Sig p (x : U3K p)) * u₂
    set v₂' := ((x : U3K p) * u3Sig p (x : U3K p)) * v₂
    have h2' : v₂' + u3Sig p v₂' + u₂' * u3Sig p u₂' = 0 := by
      have hsig_ne : u3Sig p (x : U3K p) ≠ 0 := fun h0 => x.ne_zero ((u3Sig p).injective (h0.trans (map_zero _).symm))
      dsimp only [u₂', v₂']
      simp only [map_mul, map_div₀, map_pow, u3Sig_sig]
      field_simp [x.ne_zero, hsig_ne]
      linear_combination (x : U3K p) * u3Sig p (x : U3K p) * h2
    refine ⟨u₁ + u₂', v₁ + v₂' - u₁ * u3Sig p u₂', by
        simp only [map_add, map_sub, map_mul, u3Sig_sig]; linear_combination h1 + h2', x * y, ?_⟩
    have hswap' : u3D p x * u3U p u₂ v₂ h2 = u3U p u₂' v₂' h2' * u3D p x := hswap
    calc u3U p u₁ v₁ h1 * u3D p x * (u3U p u₂ v₂ h2 * u3D p y)
        = u3U p u₁ v₁ h1 * (u3D p x * u3U p u₂ v₂ h2) * u3D p y := by simp only [mul_assoc]
      _ = (u3U p u₁ v₁ h1 * u3U p u₂' v₂' h2') * (u3D p x * u3D p y) := by rw [hswap']; simp only [mul_assoc]
      _ = _ := by rw [u3U_mul, u3D_mul]
  inv_mem' := by
    rintro _ ⟨u, v, h, x, rfl⟩
    rw [mul_inv_rev, u3D_inv, u3U_inv]
    have h' : u3Sig p v + u3Sig p (u3Sig p v) + (-u) * u3Sig p (-u) = 0 := by
      simp only [u3Sig_sig, map_neg, neg_mul, mul_neg, neg_neg]; linear_combination h
    have hconj := u3D_conj_U p x⁻¹ h'
    have hswap : u3D p x⁻¹ * u3U p (-u) (u3Sig p v) h' =
        (u3D p x⁻¹ * u3U p (-u) (u3Sig p v) h' * (u3D p x⁻¹)⁻¹) * u3D p x⁻¹ := by group
    rw [hconj] at hswap
    exact ⟨_, _, _, x⁻¹, hswap⟩

/-- Every element of `SU3J p` lies in `u3B p` or `u3B p * w_J * u3P p` (direct matrix Bruhat decomposition!). -/
private lemma su3J_bruhat (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (A : SU3J p) :
    A ∈ u3B p ∨ ∃ (b : u3B p) (u v : U3K p) (h : v + u3Sig p v + u * u3Sig p u = 0),
      A = b.1 * u3W p * u3U p u v h := by
  have hA_herm : A.1.1ᵀ * u3J p * Matrix.map A.1.1 (u3Sig p).toRingHom = u3J p := A.2
  have hA_herm2 : Matrix.map A.1.1 (u3Sig p).toRingHom * u3J p * A.1.1ᵀ = u3J p := by
    -- Wait: A⁻¹ ∈ SU3J p ⇒ A⁻¹ = J * σ(A)ᵀ * J! So A * J * σ(A)ᵀ = J!
    have hinv_eq : A⁻¹.1.1 = u3J p * (Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ * u3J p := by
      have hJ2 : u3J p * u3J p = 1 := by
        ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
          simp [u3J, Matrix.mul_apply, Fin.sum_univ_three]
      have hmul : (u3J p * (Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ * u3J p) * A.1.1 = 1 := by
        have hT := congr_arg Matrix.transpose hA_herm
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          show (u3J p)ᵀ = u3J p by ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;> simp [u3J],
          ← Matrix.mul_assoc] at hT
        calc u3J p * (Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ * u3J p * A.1.1
            = u3J p * ((Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ * u3J p * A.1.1) := by simp only [Matrix.mul_assoc]
          _ = u3J p * u3J p := by rw [hT]
          _ = 1 := hJ2
      have hAinv_mul : A.1.1 * A⁻¹.1.1 = 1 := congr_arg Subtype.val (mul_inv_cancel A.1)
      calc A⁻¹.1.1 = 1 * A⁻¹.1.1 := (Matrix.one_mul _).symm
        _ = (u3J p * (Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ * u3J p * A.1.1) * A⁻¹.1.1 := by rw [hmul]
        _ = u3J p * (Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ * u3J p * (A.1.1 * A⁻¹.1.1) := by simp only [Matrix.mul_assoc]
        _ = u3J p * (Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ * u3J p := by rw [hAinv_mul, Matrix.mul_one]
    have hmulR : A.1.1 * (u3J p * (Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ * u3J p) = 1 := by
      rw [← hinv_eq]; exact congr_arg Subtype.val (mul_inv_cancel A.1)
    have hJ2 : u3J p * u3J p = 1 := by
      ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp [u3J, Matrix.mul_apply, Fin.sum_univ_three]
    have h1 : A.1.1 * u3J p * (Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ = u3J p := by
      calc A.1.1 * u3J p * (Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ
          = (A.1.1 * (u3J p * (Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ * u3J p)) * u3J p := by
            simp only [Matrix.mul_assoc, hJ2, Matrix.mul_one]
        _ = 1 * u3J p := by rw [hmulR]
        _ = u3J p := Matrix.one_mul _
    have h2 := congr_arg (fun M => Matrix.map M (u3Sig p).toRingHom) h1
    rw [Matrix.map_mul, Matrix.map_mul] at h2
    have hJsig : Matrix.map (u3J p) (u3Sig p).toRingHom = u3J p := by
      ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;> simp [u3J]
    have hAsig2 : Matrix.map (Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ (u3Sig p).toRingHom = A.1.1ᵀ := by
      ext i j; simp [u3Sig_sig]
    rwa [hJsig, hAsig2] at h2
  -- Case split on whether A.1.1 2 0 = 0!
  by_cases h20 : A.1.1 2 0 = 0
  · -- A 2 0 = 0 ⇒ column 0 has form [λ, a, 0]ᵀ with norm a * σ a = 0 ⇒ a = 0 (since ⟨col 0, col 0⟩ = 0)!
    -- And then A 2 1 = 0 (since ⟨col 0, col 1⟩ = 0)! So A is UPPER TRIANGULAR, hence A ∈ u3B p!
    left
    have h10 : A.1.1 1 0 = 0 := by
      have hm := congr_fun (congr_fun hA_herm 0) 0
      simp [u3J, Matrix.mul_apply, Fin.sum_univ_three, h20] at hm
      exact hm
    have h00_ne : A.1.1 0 0 ≠ 0 := fun h00 => by
      have hdet := A.1.2; rw [Matrix.det_fin_three, h00, h10, h20] at hdet; simp at hdet
    have h21 : A.1.1 2 1 = 0 := by
      have hm := congr_fun (congr_fun hA_herm 0) 1
      simp [u3J, Matrix.mul_apply, Fin.sum_univ_three, h10, h20] at hm
      exact hm.resolve_left h00_ne
    let lam : (U3K p)ˣ := Units.mk0 (A.1.1 0 0) h00_ne
    have hsig_lam : u3Sig p (lam : U3K p) ≠ 0 := fun h => h00_ne ((u3Sig p).injective (h.trans (map_zero _).symm))
    have h22 : A.1.1 2 2 = (u3Sig p (lam : U3K p))⁻¹ := by
      have hm := congr_fun (congr_fun hA_herm 0) 2
      simp [u3J, Matrix.mul_apply, Fin.sum_univ_three, h10, h20] at hm
      have h1 : (lam : U3K p) * u3Sig p (A.1.1 2 2) = 1 := hm
      have h2 := congr_arg (u3Sig p) h1; rw [map_mul, map_one, u3Sig_sig] at h2
      apply mul_left_cancel₀ hsig_lam; rw [h2, mul_inv_cancel₀ hsig_lam]
    have h11 : A.1.1 1 1 = u3Sig p (lam : U3K p) / (lam : U3K p) := by
      have hdet := A.1.2; rw [Matrix.det_fin_three, h10, h20, h21, h22] at hdet
      simp only [mul_zero, zero_mul, sub_zero, add_zero] at hdet
      change (lam : U3K p) * A.1.1 1 1 * (u3Sig p (lam : U3K p))⁻¹ = 1 at hdet
      field_simp [h00_ne, hsig_lam] at hdet ⊢; linear_combination hdet
    -- Now A * (u3D p lam)⁻¹ is upper unitriangular in SU3J p, hence equals u3U p u v h!
    set U := A * (u3D p lam)⁻¹
    have hU_00 : U.1.1 0 0 = 1 := by
      dsimp only [U]; rw [u3D_inv]; simp only [Subgroup.coe_mul, u3_val_mul]
      simp [u3D, lam, Matrix.mul_apply, Fin.sum_univ_three,
        h10, h20, Units.val_inv_eq_inv_val, mul_inv_cancel₀ h00_ne]
    have hU_11 : U.1.1 1 1 = 1 := by
      dsimp only [U]; rw [u3D_inv]; simp only [Subgroup.coe_mul, u3_val_mul]
      simp [u3D, Matrix.mul_apply, Fin.sum_univ_three,
        h10, h20, h21, h11, Units.val_inv_eq_inv_val, map_inv₀]
      field_simp [h00_ne, hsig_lam]
    have hU_22 : U.1.1 2 2 = 1 := by
      dsimp only [U]; rw [u3D_inv]; simp only [Subgroup.coe_mul, u3_val_mul]
      simp [u3D, Matrix.mul_apply, Fin.sum_univ_three,
        h20, h21, h22, Units.val_inv_eq_inv_val, map_inv₀]
    have hU_10 : U.1.1 1 0 = 0 := by
      dsimp only [U]; rw [u3D_inv]; simp only [Subgroup.coe_mul, u3_val_mul]
      simp [u3D, Matrix.mul_apply, Fin.sum_univ_three, h10]
    have hU_20 : U.1.1 2 0 = 0 := by
      dsimp only [U]; rw [u3D_inv]; simp only [Subgroup.coe_mul, u3_val_mul]
      simp [u3D, Matrix.mul_apply, Fin.sum_univ_three, h20]
    have hU_21 : U.1.1 2 1 = 0 := by
      dsimp only [U]; rw [u3D_inv]; simp only [Subgroup.coe_mul, u3_val_mul]
      simp [u3D, Matrix.mul_apply, Fin.sum_univ_three, h21]
    have hU_herm : U.1.1ᵀ * u3J p * Matrix.map U.1.1 (u3Sig p).toRingHom = u3J p := U.2
    have hU_12 : U.1.1 1 2 = -(u3Sig p (U.1.1 0 1)) := by
      have hm := congr_fun (congr_fun hU_herm 1) 2
      simp [u3J, Matrix.mul_apply, Fin.sum_univ_three, hU_00, hU_11, hU_22, hU_10, hU_20, hU_21] at hm
      have h2 := congr_arg (u3Sig p) hm; rw [map_add, map_zero, u3Sig_sig] at h2
      linear_combination h2
    have hU_cond : U.1.1 0 2 + u3Sig p (U.1.1 0 2) + U.1.1 0 1 * u3Sig p (U.1.1 0 1) = 0 := by
      have hm := congr_fun (congr_fun hU_herm 2) 2
      simp [u3J, Matrix.mul_apply, Fin.sum_univ_three, hU_00, hU_11, hU_22, hU_10, hU_20, hU_21, hU_12, u3Sig_sig] at hm
      linear_combination hm
    have hU_eq : U = u3U p (U.1.1 0 1) (U.1.1 0 2) hU_cond := by
      apply Subtype.ext; apply Subtype.ext; ext i j
      rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
        simp [u3U, hU_00, hU_11, hU_22, hU_10, hU_20, hU_21, hU_12]
    exact ⟨U.1.1 0 1, U.1.1 0 2, hU_cond, lam, by rw [← hU_eq]; dsimp only [U]; group⟩
  · -- A 2 0 ≠ 0! Look at Row 2 of A: [v0, a, b] with v0 ≠ 0!
    -- Choose u := a / v0, v := b / v0: from A * J * σ(A)ᵀ = J entry (2, 2) = 0,
    -- v0 * σ(b) + a * σ(a) + b * σ(v0) = 0 ⇒ v + σ(v) + u * σ(u) = 0!
    -- Wait: let's check (A * (u3U p u v h)⁻¹ * u3W p) has (2, 0) entry = 0, so it lies in u3B p!
    right
    set v0 := A.1.1 2 0
    have hv0_ne : v0 ≠ 0 := h20
    have hσv0_ne : u3Sig p v0 ≠ 0 := fun h => hv0_ne ((u3Sig p).injective (h.trans (map_zero _).symm))
    let u : U3K p := A.1.1 2 1 / v0
    let v : U3K p := A.1.1 2 2 / v0
    have hσ20_ne : u3Sig p (A.1.1 2 0) ≠ 0 := hσv0_ne
    have huv : v + u3Sig p v + u * u3Sig p u = 0 := by
      have hm := congr_fun (congr_fun hA_herm2 2) 2
      simp only [u3J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add,
        mul_one, one_mul] at hm
      have h20' : A.1.1 2 0 ≠ 0 := h20
      dsimp only [u, v, v0]; simp only [map_div₀]
      field_simp [h20', hσ20_ne]; linear_combination hm
    -- Compute (A * (u3U p u v huv)⁻¹ * u3W p) (2, 0) = (A * (u3U p u v huv)⁻¹) (2, 2) = 0!
    set B := A * (u3U p u v huv)⁻¹ * u3W p
    have hB_20 : B.1.1 2 0 = 0 := by
      dsimp only [B]; rw [u3U_inv]; simp only [Subgroup.coe_mul, u3_val_mul]
      simp only [u3U, u3W, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
      have h20' : A.1.1 2 0 ≠ 0 := h20
      dsimp only [u, v, v0]; simp only [map_neg, map_div₀]
      have hm := congr_fun (congr_fun hA_herm2 2) 2
      simp only [u3J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add,
        mul_one, one_mul] at hm
      field_simp [h20', hσ20_ne]
      linear_combination hm
    -- Therefore B ∈ u3B p (repeating the h20 = 0 argument on B)!
    have hB_in : B ∈ u3B p := by
      have hB_herm := B.2
      have h10 : B.1.1 1 0 = 0 := by
        have hm := congr_fun (congr_fun hB_herm 0) 0
        simp [u3J, Matrix.mul_apply, Fin.sum_univ_three, hB_20] at hm
        exact hm
      have h00_ne : B.1.1 0 0 ≠ 0 := fun h00 => by
        have hdet := B.1.2; rw [Matrix.det_fin_three, h00, h10, hB_20] at hdet; simp at hdet
      have h21 : B.1.1 2 1 = 0 := by
        have hm := congr_fun (congr_fun hB_herm 0) 1
        simp [u3J, Matrix.mul_apply, Fin.sum_univ_three, h10, hB_20] at hm
        exact hm.resolve_left h00_ne
      let lam : (U3K p)ˣ := Units.mk0 (B.1.1 0 0) h00_ne
      have hsig_lam : u3Sig p (lam : U3K p) ≠ 0 := fun h => h00_ne ((u3Sig p).injective (h.trans (map_zero _).symm))
      have h22 : B.1.1 2 2 = (u3Sig p (lam : U3K p))⁻¹ := by
        have hm := congr_fun (congr_fun hB_herm 0) 2
        simp [u3J, Matrix.mul_apply, Fin.sum_univ_three, h10, hB_20] at hm
        have h1 : (lam : U3K p) * u3Sig p (B.1.1 2 2) = 1 := hm
        have h2 := congr_arg (u3Sig p) h1; rw [map_mul, map_one, u3Sig_sig] at h2
        apply mul_left_cancel₀ hsig_lam; rw [h2, mul_inv_cancel₀ hsig_lam]
      have h11 : B.1.1 1 1 = u3Sig p (lam : U3K p) / (lam : U3K p) := by
        have hdet := B.1.2; rw [Matrix.det_fin_three, h10, hB_20, h21, h22] at hdet
        simp only [mul_zero, zero_mul, sub_zero, add_zero] at hdet
        change (lam : U3K p) * B.1.1 1 1 * (u3Sig p (lam : U3K p))⁻¹ = 1 at hdet
        field_simp [h00_ne, hsig_lam] at hdet ⊢; linear_combination hdet
      set U := B * (u3D p lam)⁻¹
      have hU_00 : U.1.1 0 0 = 1 := by
        dsimp only [U]; rw [u3D_inv]; simp only [Subgroup.coe_mul, u3_val_mul]
        simp [u3D, lam, Matrix.mul_apply, Fin.sum_univ_three,
          h10, hB_20, Units.val_inv_eq_inv_val, mul_inv_cancel₀ h00_ne]
      have hU_11 : U.1.1 1 1 = 1 := by
        dsimp only [U]; rw [u3D_inv]; simp only [Subgroup.coe_mul, u3_val_mul]
        simp [u3D, Matrix.mul_apply, Fin.sum_univ_three,
          h10, hB_20, h21, h11, Units.val_inv_eq_inv_val, map_inv₀]; field_simp [h00_ne, hsig_lam]
      have hU_22 : U.1.1 2 2 = 1 := by
        dsimp only [U]; rw [u3D_inv]; simp only [Subgroup.coe_mul, u3_val_mul]
        simp [u3D, Matrix.mul_apply, Fin.sum_univ_three,
          hB_20, h21, h22, Units.val_inv_eq_inv_val, map_inv₀]
      have hU_10 : U.1.1 1 0 = 0 := by
        dsimp only [U]; rw [u3D_inv]; simp only [Subgroup.coe_mul, u3_val_mul]
        simp [u3D, Matrix.mul_apply, Fin.sum_univ_three, h10]
      have hU_20 : U.1.1 2 0 = 0 := by
        dsimp only [U]; rw [u3D_inv]; simp only [Subgroup.coe_mul, u3_val_mul]
        simp [u3D, Matrix.mul_apply, Fin.sum_univ_three, hB_20]
      have hU_21 : U.1.1 2 1 = 0 := by
        dsimp only [U]; rw [u3D_inv]; simp only [Subgroup.coe_mul, u3_val_mul]
        simp [u3D, Matrix.mul_apply, Fin.sum_univ_three, h21]
      have hU_12 : U.1.1 1 2 = -(u3Sig p (U.1.1 0 1)) := by
        have hm := congr_fun (congr_fun U.2 1) 2
        simp [u3J, Matrix.mul_apply, Fin.sum_univ_three, hU_00, hU_11, hU_22, hU_10, hU_20, hU_21] at hm
        have h2 := congr_arg (u3Sig p) hm; rw [map_add, map_zero, u3Sig_sig] at h2; linear_combination h2
      have hU_cond : U.1.1 0 2 + u3Sig p (U.1.1 0 2) + U.1.1 0 1 * u3Sig p (U.1.1 0 1) = 0 := by
        have hm := congr_fun (congr_fun U.2 2) 2
        simp [u3J, Matrix.mul_apply, Fin.sum_univ_three, hU_00, hU_11, hU_22, hU_10, hU_20, hU_21, hU_12, u3Sig_sig] at hm
        linear_combination hm
      have hU_eq : U = u3U p (U.1.1 0 1) (U.1.1 0 2) hU_cond := by
        apply Subtype.ext; apply Subtype.ext; ext i j
        rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
          simp [u3U, hU_00, hU_11, hU_22, hU_10, hU_20, hU_21, hU_12]
      exact ⟨U.1.1 0 1, U.1.1 0 2, hU_cond, lam, by rw [← hU_eq]; dsimp only [U]; group⟩
    refine ⟨⟨B, hB_in⟩, u, v, huv, ?_⟩
    dsimp only [B]
    calc A = A * (u3U p u v huv)⁻¹ * (u3W p * u3W p) * u3U p u v huv := by rw [u3W_sq]; group
      _ = A * (u3U p u v huv)⁻¹ * u3W p * u3W p * u3U p u v huv := by group

private lemma u3P_card (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : Nat.card (u3P p) = p ^ 3 := by
  have h2ne : (2 : U3K p) ≠ 0 := u3_two_ne_zero p hp2
  -- Parameterize u3P p by (u : U3K p, z : {z : U3K p // z + σ z = 0}) via v = z - (u * σ u) / 2!
  let Zset := {z : U3K p // z + u3Sig p z = 0}
  have hZcard : Nat.card Zset = p := by
    -- The trace map tr(x) = x + σ x is an 𝔽_p-linear map U3K p → U3K p whose image is Fixed(σ) = 𝔽_p (size p),
    -- so ker(tr) = Zset has size p^2 / p = p!
    let tr : U3K p →+ U3K p :=
      { toFun := fun x => x + u3Sig p x
        map_zero' := by simp
        map_add' := fun x y => by rw [map_add]; ring }
    have hker_eq : Zset ≃ tr.ker := Equiv.refl _
    have himg_eq : tr.range = (algebraMap (ZMod p) (U3K p)).range.toAddSubgroup := by
      ext y; constructor
      · rintro ⟨x, rfl⟩
        -- tr x = x + x^p satisfies (tr x)^p = tr x, hence is a root of X^p - X, so lies in ZMod p!
        have hyp : (x + u3Sig p x) ^ p = x + u3Sig p x := by
          have : u3Sig p (x + u3Sig p x) = x + u3Sig p x := by rw [map_add, u3Sig_sig, add_comm]
          rwa [u3Sig_apply] at this
        -- Since {y : U3K p | y^p = y} has size ≤ p and contains range (algebraMap (ZMod p) (U3K p)) (size p), they are equal!
        let _ : Fintype (U3K p) := Fintype.ofFinite _
        have hsub : (Finset.univ.image (algebraMap (ZMod p) (U3K p))) ⊆
            Finset.univ.filter (fun z : U3K p => z ^ p = z) := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨c, _, rfl⟩
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [← map_pow, ZMod.pow_card]
        have hcard_im : (Finset.univ.image (algebraMap (ZMod p) (U3K p))).card = p := by
          rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
        have hcard_filt : (Finset.univ.filter (fun z : U3K p => z ^ p = z)).card ≤ p := by
          -- Roots of X^p - X in field U3K p: at most deg(X^p - X) = p!
          have hp_ne : (Polynomial.X ^ p - Polynomial.X : Polynomial (U3K p)) ≠ 0 := by
            intro h0
            have h1 := congr_arg (fun f : Polynomial (U3K p) => f.coeff 1) h0
            have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
            simp [Polynomial.coeff_X_pow, hp_gt1.ne, hp_gt1.ne'] at h1
          have hsub_roots : Finset.univ.filter (fun z : U3K p => z ^ p = z) ⊆
              (Polynomial.X ^ p - Polynomial.X : Polynomial (U3K p)).roots.toFinset := by
            intro z hz; rw [Finset.mem_filter] at hz
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
            simp [hz.2]
          refine (Finset.card_le_card hsub_roots).trans ?_
          refine (Multiset.toFinset_card_le _).trans ?_
          refine (Polynomial.card_roots' _).trans ?_
          have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
          have hdeg : (Polynomial.X ^ p - Polynomial.X : Polynomial (U3K p)).natDegree = p := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
            · exact Polynomial.natDegree_X_pow p
            · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hp_gt1
          exact le_of_eq hdeg
        have heq_set : Finset.univ.image (algebraMap (ZMod p) (U3K p)) =
            Finset.univ.filter (fun z : U3K p => z ^ p = z) :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hmem : tr x ∈ Finset.univ.image (algebraMap (ZMod p) (U3K p)) := by
          rw [heq_set, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hyp⟩
        rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩
        exact ⟨c, hc⟩
      · rintro ⟨c, rfl⟩
        -- Since 2 ≠ 0, x := algebraMap (c / 2) has tr(x) = algebraMap c!
        refine ⟨algebraMap (ZMod p) (U3K p) (c * (2 : ZMod p)⁻¹), ?_⟩
        change algebraMap (ZMod p) (U3K p) (c * 2⁻¹) + u3Sig p (algebraMap (ZMod p) (U3K p) (c * 2⁻¹)) = _
        have h2z_ne : (2 : ZMod p) ≠ 0 := fun h => by
          have h' := congr_arg (algebraMap (ZMod p) (U3K p)) h
          rw [map_ofNat, map_zero] at h'; exact h2ne h'
        rw [u3Sig_apply, ← map_pow, ZMod.pow_card, ← map_add, ← two_mul, mul_left_comm,
          mul_inv_cancel₀ h2z_ne, mul_one]
    have hcard_range : Nat.card tr.range = p := by
      rw [himg_eq]
      let e : ZMod p ≃ (algebraMap (ZMod p) (U3K p)).range.toAddSubgroup :=
        Equiv.ofBijective (fun c => ⟨algebraMap (ZMod p) (U3K p) c, ⟨c, rfl⟩⟩)
          ⟨fun a b h => RingHom.injective _ (congr_arg Subtype.val h), fun ⟨_, c, hc⟩ => ⟨c, Subtype.ext hc⟩⟩
      rw [← Nat.card_congr e, Nat.card_zmod]
    have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup tr.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange tr).toEquiv, hcard_range, u3K_card p] at hmul
    rw [Nat.card_congr hker_eq]
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    nlinarith
  have hq_cond : ∀ q : U3K p × Zset,
      (q.2.1 - q.1 * u3Sig p q.1 * 2⁻¹) + u3Sig p (q.2.1 - q.1 * u3Sig p q.1 * 2⁻¹) +
        q.1 * u3Sig p q.1 = 0 := fun q => by
    have hsig2 : u3Sig p (2⁻¹ : U3K p) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
    simp only [map_sub, map_mul, hsig2, u3Sig_sig]
    have hz := q.2.2
    field_simp [h2ne]; linear_combination 2 * hz
  let e : (U3K p × Zset) ≃ u3P p :=
    Equiv.ofBijective
      (fun q => ⟨u3U p q.1 (q.2.1 - q.1 * u3Sig p q.1 * 2⁻¹) (hq_cond q), ⟨_, _, _, rfl⟩⟩)
      ⟨fun q₁ q₂ h => by
        have h' : u3U p q₁.1 (q₁.2.1 - q₁.1 * u3Sig p q₁.1 * 2⁻¹) (hq_cond q₁) =
            u3U p q₂.1 (q₂.2.1 - q₂.1 * u3Sig p q₂.1 * 2⁻¹) (hq_cond q₂) := congr_arg Subtype.val h
        obtain ⟨hu, hv⟩ := u3U_inj p h'
        have hz : q₁.2 = q₂.2 := Subtype.ext (by rw [hu] at hv; linear_combination hv)
        exact Prod.ext hu hz,
       fun ⟨_, u, v, h, rfl⟩ => by
        refine ⟨(u, ⟨v + u * u3Sig p u * 2⁻¹, ?_⟩), Subtype.ext ?_⟩
        · have hsig2 : u3Sig p (2⁻¹ : U3K p) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
          simp only [map_add, map_mul, hsig2, u3Sig_sig]
          field_simp [h2ne]; linear_combination 2 * h
        · apply Subtype.ext; apply Subtype.ext; ext i j
          rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
            simp [u3U] <;> ring⟩
  rw [← Nat.card_congr e, Nat.card_prod, u3K_card p, hZcard]; ring

private lemma u3B_entry20 (p : ℕ) [Fact p.Prime] {u v : U3K p} (h : v + u3Sig p v + u * u3Sig p u = 0)
    (lam : (U3K p)ˣ) : (u3U p u v h * u3D p lam).1.1 2 0 = 0 := by
  simp only [Subgroup.coe_mul, u3_val_mul]
  simp [u3U, u3D, Matrix.mul_apply, Fin.sum_univ_three]

private lemma u3BWP_entry20 (p : ℕ) [Fact p.Prime] {u₁ v₁ u₂ v₂ : U3K p}
    (h1 : v₁ + u3Sig p v₁ + u₁ * u3Sig p u₁ = 0) (h2 : v₂ + u3Sig p v₂ + u₂ * u3Sig p u₂ = 0)
    (lam : (U3K p)ˣ) :
    (u3U p u₁ v₁ h1 * u3D p lam * u3W p * u3U p u₂ v₂ h2).1.1 2 0 = (u3Sig p (lam : U3K p))⁻¹ := by
  simp only [Subgroup.coe_mul, u3_val_mul]
  simp [u3U, u3D, u3W, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

private lemma u3B_inj (p : ℕ) [Fact p.Prime] {u₁ v₁ u₂ v₂ : U3K p}
    {h1 : v₁ + u3Sig p v₁ + u₁ * u3Sig p u₁ = 0} {h2 : v₂ + u3Sig p v₂ + u₂ * u3Sig p u₂ = 0}
    {x₁ x₂ : (U3K p)ˣ}
    (heq : u3U p u₁ v₁ h1 * u3D p x₁ = u3U p u₂ v₂ h2 * u3D p x₂) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ x₁ = x₂ := by
  have h00 := congr_fun (congr_fun (congr_arg (fun z : SU3J p => z.1.1) heq) 0) 0
  simp only [Subgroup.coe_mul, u3_val_mul] at h00
  have hx : x₁ = x₂ := Units.ext (by simpa [u3U, u3D, Matrix.mul_apply, Fin.sum_univ_three] using h00)
  subst hx
  obtain ⟨hu, hv⟩ := u3U_inj p (mul_right_cancel heq)
  exact ⟨hu, hv, rfl⟩

private lemma u3BWP_inj (p : ℕ) [Fact p.Prime] {u₁ v₁ w₁ z₁ u₂ v₂ w₂ z₂ : U3K p}
    {h1 : v₁ + u3Sig p v₁ + u₁ * u3Sig p u₁ = 0} {h2 : z₁ + u3Sig p z₁ + w₁ * u3Sig p w₁ = 0}
    {h3 : v₂ + u3Sig p v₂ + u₂ * u3Sig p u₂ = 0} {h4 : z₂ + u3Sig p z₂ + w₂ * u3Sig p w₂ = 0}
    {x₁ x₂ : (U3K p)ˣ}
    (heq : u3U p u₁ v₁ h1 * u3D p x₁ * u3W p * u3U p w₁ z₁ h2 =
           u3U p u₂ v₂ h3 * u3D p x₂ * u3W p * u3U p w₂ z₂ h4) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ x₁ = x₂ ∧ w₁ = w₂ ∧ z₁ = z₂ := by
  have h20 := congr_fun (congr_fun (congr_arg (fun z : SU3J p => z.1.1) heq) 2) 0
  rw [u3BWP_entry20, u3BWP_entry20] at h20
  have hx : x₁ = x₂ := Units.ext ((u3Sig p).injective (inv_injective h20))
  subst hx
  have hσx_ne : u3Sig p (x₁ : U3K p) ≠ 0 := fun h => x₁.ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))
  have hcol0 : ∀ (a b c d : U3K p) (ha : b + u3Sig p b + a * u3Sig p a = 0) (hc : d + u3Sig p d + c * u3Sig p c = 0),
      (u3U p a b ha * u3D p x₁ * u3W p * u3U p c d hc).1.1 0 0 = b * (u3Sig p (x₁ : U3K p))⁻¹ ∧
      (u3U p a b ha * u3D p x₁ * u3W p * u3U p c d hc).1.1 1 0 = -(u3Sig p a) * (u3Sig p (x₁ : U3K p))⁻¹ := by
    intro a b c d ha hc
    constructor <;> (simp only [Subgroup.coe_mul, u3_val_mul]; simp [u3U, u3D, u3W, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three])
  have h00 := congr_fun (congr_fun (congr_arg (fun z : SU3J p => z.1.1) heq) 0) 0
  have h10 := congr_fun (congr_fun (congr_arg (fun z : SU3J p => z.1.1) heq) 1) 0
  rw [(hcol0 u₁ v₁ w₁ z₁ h1 h2).1, (hcol0 u₂ v₂ w₂ z₂ h3 h4).1] at h00
  rw [(hcol0 u₁ v₁ w₁ z₁ h1 h2).2, (hcol0 u₂ v₂ w₂ z₂ h3 h4).2] at h10
  have hv : v₁ = v₂ := mul_right_cancel₀ (inv_ne_zero hσx_ne) h00
  have hu : u₁ = u₂ := (u3Sig p).injective (neg_injective (mul_right_cancel₀ (inv_ne_zero hσx_ne) h10))
  subst hu; subst hv
  obtain ⟨hw, hz⟩ := u3U_inj p (mul_left_cancel heq)
  exact ⟨rfl, rfl, rfl, hw, hz⟩

private lemma su3J_card (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card (SU3J p) = p ^ 3 * (p ^ 2 - 1) * (p ^ 3 + 1) := by
  have hB_card : Nat.card (u3B p) = p ^ 3 * (p ^ 2 - 1) := by
    let e : (u3P p × (U3K p)ˣ) ≃ u3B p :=
      Equiv.ofBijective (fun q => ⟨q.1.1 * u3D p q.2, by
          rcases q.1.2 with ⟨u, v, h, hu⟩; exact ⟨u, v, h, q.2, by rw [hu]⟩⟩)
        ⟨fun q₁ q₂ heq => by
          rcases q₁.1.2 with ⟨u₁, v₁, h1, hu1⟩; rcases q₂.1.2 with ⟨u₂, v₂, h2, hu2⟩
          have h1' : u3U p u₁ v₁ h1 * u3D p q₁.2 = u3U p u₂ v₂ h2 * u3D p q₂.2 := by
            have := congr_arg Subtype.val heq; simpa [hu1, hu2] using this
          obtain ⟨rfl, rfl, hq2⟩ := u3B_inj p h1'
          exact Prod.ext (Subtype.ext (hu1.trans hu2.symm)) hq2,
         fun ⟨_, u, v, h, x, rfl⟩ => ⟨(⟨u3U p u v h, ⟨u, v, h, rfl⟩⟩, x), rfl⟩⟩
    let _ : Fintype (U3K p) := Fintype.ofFinite _
    rw [← Nat.card_congr e, Nat.card_prod, u3P_card p hp2, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, u3K_card p]
  let e : (u3B p ⊕ (u3B p × u3P p)) ≃ SU3J p :=
    Equiv.ofBijective (Sum.elim (fun b => b.1) (fun q => q.1.1 * u3W p * q.2.1))
      ⟨fun x y hxy => by
        cases x with
        | inl b₁ =>
          cases y with
          | inl b₂ => exact congr_arg Sum.inl (Subtype.ext hxy)
          | inr q₂ =>
            exfalso
            rcases b₁.2 with ⟨u₁, v₁, h1, x₁, hb1⟩
            rcases q₂.1.2 with ⟨u₂, v₂, h2, x₂, hb2⟩
            rcases q₂.2.2 with ⟨w₂, z₂, h3, hp2'⟩
            have h20 := congr_fun (congr_fun (congr_arg (fun z : SU3J p => z.1.1) hxy) 2) 0
            dsimp only [Sum.elim_inl, Sum.elim_inr] at h20
            rw [hb1, hb2, hp2', u3B_entry20, u3BWP_entry20] at h20
            exact inv_ne_zero (fun h0 => x₂.ne_zero ((u3Sig p).injective (h0.trans (map_zero _).symm))) h20.symm
        | inr q₁ =>
          cases y with
          | inl b₂ =>
            exfalso
            rcases q₁.1.2 with ⟨u₁, v₁, h1, x₁, hb1⟩
            rcases q₁.2.2 with ⟨w₁, z₁, h2, hp1'⟩
            rcases b₂.2 with ⟨u₂, v₂, h3, x₂, hb2⟩
            have h20 := congr_fun (congr_fun (congr_arg (fun z : SU3J p => z.1.1) hxy) 2) 0
            dsimp only [Sum.elim_inl, Sum.elim_inr] at h20
            rw [hb1, hb2, hp1', u3B_entry20, u3BWP_entry20] at h20
            exact inv_ne_zero (fun h0 => x₁.ne_zero ((u3Sig p).injective (h0.trans (map_zero _).symm))) h20
          | inr q₂ =>
            rcases q₁.1.2 with ⟨u₁, v₁, h1, x₁, hb1⟩; rcases q₁.2.2 with ⟨w₁, z₁, h2, hp1'⟩
            rcases q₂.1.2 with ⟨u₂, v₂, h3, x₂, hb2⟩; rcases q₂.2.2 with ⟨w₂, z₂, h4, hp2'⟩
            dsimp only [Sum.elim_inr] at hxy
            rw [hb1, hb2, hp1', hp2'] at hxy
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := u3BWP_inj p hxy
            exact congr_arg Sum.inr (Prod.ext (Subtype.ext (hb1.trans hb2.symm)) (Subtype.ext (hp1'.trans hp2'.symm))),
       fun A => by
        rcases su3J_bruhat p hp2 A with hb | ⟨b, u, v, h, rfl⟩
        · exact ⟨Sum.inl ⟨A, hb⟩, rfl⟩
        · exact ⟨Sum.inr (b, ⟨u3U p u v h, ⟨u, v, h, rfl⟩⟩), rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_prod, hB_card, u3P_card p hp2]; ring

end SU3AntiDiagBruhat

section PSU3ConditionF

set_option maxHeartbeats 4000000 in
/-- **Proposition 4.2 (`PSU_3(p)` Mersenne case)**: for every odd prime `p` with `p + 1 = 2^a`,
`PSU3 p 1` satisfies Condition `(F)`. -/
theorem hasConditionF_PSU3_mersenne (p a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp : p + 1 = 2 ^ a) :
    HasConditionF (PSU3 p 1) := by
  obtain ⟨ePSU⟩ := psu3_mulEquiv_su3_of_mersenne p a hp
  -- Transfer HasConditionF from SU3 p 1 via ePSU!
  suffices hF : HasConditionF (SU3 p 1) by
    rw [hasConditionF_tfae_proved.1] at hF ⊢
    intro r hr hdvd x hx_ne1 hx_cop Q
    haveI : Fact r.Prime := ⟨hr⟩
    have hdvd' : r ∣ Nat.card (SU3 p 1) := by rwa [← Nat.card_congr ePSU.toEquiv]
    have hx'_ne1 : ePSU x ≠ 1 := fun h => hx_ne1 (ePSU.injective (h.trans (map_one ePSU).symm))
    have hx'_cop : Nat.Coprime (orderOf (ePSU x)) r := by
      have ho : orderOf (ePSU x) = orderOf x := orderOf_injective ePSU.toMonoidHom ePSU.injective x
      rwa [ho]
    let eC : Subgroup.centralizer ({x} : Set (PSU3 p 1)) ≃* Subgroup.centralizer ({ePSU x} : Set (SU3 p 1)) :=
      { toFun := fun g => ⟨ePSU g.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
          rw [Set.mem_singleton_iff] at hw; rw [hw]
          rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp g.2 x rfl]⟩
        invFun := fun g => ⟨ePSU.symm g.1, Subgroup.mem_centralizer_iff.mpr fun w hw => by
          rw [Set.mem_singleton_iff] at hw; rw [hw]
          apply ePSU.injective; rw [map_mul, map_mul, ePSU.apply_symm_apply]
          exact Subgroup.mem_centralizer_iff.mp g.2 (ePSU x) rfl⟩
        left_inv := fun g => Subtype.ext (ePSU.symm_apply_apply g.1)
        right_inv := fun g => Subtype.ext (ePSU.apply_symm_apply g.1)
        map_mul' := fun _ _ => Subtype.ext (map_mul ePSU _ _) }
    have hQ_img : IsPGroup r ((Q : Subgroup _).map eC.toMonoidHom) :=
      Q.isPGroup'.of_surjective (Q.equivMapOfInjective eC.toMonoidHom eC.injective).toMonoidHom
        (Q.equivMapOfInjective eC.toMonoidHom eC.injective).surjective
    obtain ⟨Q', hQ'⟩ := hQ_img.exists_le_sylow
    have hQ'_cyc : IsCyclic Q' := hF r hr hdvd' (ePSU x) hx'_ne1 hx'_cop Q'
    let emb : Q →* Q' :=
      { toFun := fun g => ⟨eC g.1, hQ' ⟨g.1, g.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one eC)
        map_mul' := fun _ _ => Subtype.ext (map_mul eC _ _) }
    exact isCyclic_of_injective_hom_u hQ'_cyc emb fun a b h =>
      Subtype.ext (eC.injective (congr_arg Subtype.val h))
  -- Now prove HasConditionF (SU3 p 1) directly via linear algebra on (U3K p)^3 with Hermitian form ⟨u, v⟩ = ∑ u_i * σ(v_i)!
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have ha2 : 2 ≤ a := by
    by_contra hlt; have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have h2ne : (2 : U3K p) ≠ 0 := u3_two_ne_zero p hp2
  -- Hermitian inner product on Fin 3 → U3K p:
  let hform : (Fin 3 → U3K p) → (Fin 3 → U3K p) → U3K p := fun u v => ∑ i : Fin 3, u i * u3Sig p (v i)
  have hhform_pres : ∀ (A : SU3 p 1) (u v : Fin 3 → U3K p),
      hform (A.1.1.mulVec u) (A.1.1.mulVec v) = hform u v := by
    intro A u v
    have hA : A.1.1ᵀ * Matrix.map A.1.1 (u3Sig p).toRingHom = 1 := by
      have := A.2; simpa [SU3, pow_one] using this
    dsimp only [hform]
    have h1 : ∑ i : Fin 3, (A.1.1.mulVec u) i * u3Sig p ((A.1.1.mulVec v) i) =
        ∑ j : Fin 3, ∑ k : Fin 3, u j * ((A.1.1ᵀ * Matrix.map A.1.1 (u3Sig p).toRingHom) j k) * u3Sig p (v k) := by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hA]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Matrix.one_apply, hkj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hhform_add_left : ∀ u₁ u₂ v, hform (u₁ + u₂) v = hform u₁ v + hform u₂ v := fun u₁ u₂ v => by
    simp only [hform, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hhform_smul_left : ∀ (c : U3K p) u v, hform (c • u) v = c * hform u v := fun c u v => by
    simp only [hform, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  have hhform_symm : ∀ u v, hform v u = u3Sig p (hform u v) := fun u v => by
    simp only [hform, map_sum, map_mul, u3Sig_sig]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hhform_nondeg : ∀ u : Fin 3 → U3K p, (∀ v, hform u v = 0) → u = 0 := fun u hu => by
    ext i; have h1 := hu (Pi.single i 1)
    dsimp only [hform] at h1
    rw [Finset.sum_eq_single i] at h1
    · simpa using h1
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hscal_mulVec : ∀ (c : U3K p) (v : Fin 3 → U3K p), (Matrix.scalar (Fin 3) c).mulVec v = c • v := fun c v => by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  -- No nonidentity scalar matrix lies in SU3 p 1 (since c^3 = 1 and c^(p+1) = 1 with gcd(3, 2^a) = 1)!
  have hno_scalar : ∀ (A : SU3 p 1) (c : U3K p), A.1.1 = Matrix.scalar (Fin 3) c → A = 1 := by
    intro A c hAc
    have hdet : c ^ 3 = 1 := by
      have := A.1.2; rw [hAc, Matrix.det_fin_three] at this
      simp [Matrix.scalar_apply] at this; linear_combination this
    have hc_ne : c ≠ 0 := fun h => by rw [h, zero_pow (by decide)] at hdet; exact zero_ne_one hdet
    have hnorm : c ^ (p + 1) = 1 := by
      have hA : A.1.1ᵀ * Matrix.map A.1.1 (u3Sig p).toRingHom = 1 := by have := A.2; simpa [SU3, pow_one] using this
      have h00 := congr_fun (congr_fun hA 0) 0
      rw [hAc] at h00; simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.scalar_apply, u3Sig_apply] at h00
      rwa [← pow_succ'] at h00
    let u : (U3K p)ˣ := Units.mk0 c hc_ne
    have hu3 : u ^ 3 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hdet)
    have hu2a : u ^ (2 ^ a) = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one, ← hp]; exact hnorm)
    have hcop : Nat.Coprime 3 (2 ^ a) := (by decide : Nat.Coprime 3 2).pow_right a
    have hu1 : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu3) (orderOf_dvd_of_pow_eq_one hu2a)))
    have hc1 : c = 1 := congr_arg Units.val hu1
    apply Subtype.ext; apply Subtype.ext; rw [hAc, hc1]; simp
  rw [hasConditionF_tfae_proved.1]
  intro r hr _hdvd x hx_ne1 hx_cop Q
  haveI : Fact r.Prime := ⟨hr⟩
  have hord_ne1 : orderOf x ≠ 1 := fun h => hx_ne1 (orderOf_eq_one_iff.mp h)
  obtain ⟨ℓ, hℓ, hℓ_dvd⟩ := Nat.exists_prime_and_dvd hord_ne1
  have hℓ_ne_r : ℓ ≠ r := fun hEq => by
    subst hEq; have h1 := Nat.dvd_gcd hℓ_dvd (dvd_refl ℓ); rw [hx_cop] at h1; exact hℓ.ne_one (Nat.dvd_one.mp h1)
  let y : SU3 p 1 := x ^ (orderOf x / ℓ)
  have hy_ord : orderOf y = ℓ := by
    rw [orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hℓ_dvd)]
    exact Nat.div_div_self hℓ_dvd (orderOf_pos x).ne'
  have hy_ne1 : y ≠ 1 := fun h => hℓ.ne_one (by rw [h, orderOf_one] at hy_ord; exact hy_ord.symm)
  have hCx_le_Cy : Subgroup.centralizer ({x} : Set (SU3 p 1)) ≤ Subgroup.centralizer ({y} : Set (SU3 p 1)) := fun g hg => by
    rw [Subgroup.mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff] at hw; subst hw
    exact Commute.pow_left (Subgroup.mem_centralizer_iff.mp hg x rfl) _
  -- Helper: elementary `p ∣ p.choose k` for `0 < k < p` and prime `p`.
  have hp_dvd_choose : ∀ k : ℕ, 0 < k → k < p → p ∣ Nat.choose p k := fun k hk0 hkp => by
    have hfac := Nat.choose_mul_factorial_mul_factorial (le_of_lt hkp)
    have hp_dvd_prod : p ∣ Nat.choose p k * k.factorial * (p - k).factorial := by
      rw [hfac]; exact Nat.dvd_factorial hp_prime.pos (le_refl p)
    have hnot_k : ¬ p ∣ k.factorial := fun h => by
      have := (hp_prime.dvd_factorial).mp h; omega
    have hnot_pk : ¬ p ∣ (p - k).factorial := fun h => by
      have := (hp_prime.dvd_factorial).mp h; omega
    rcases hp_prime.dvd_mul.mp hp_dvd_prod with h1 | h2
    · rcases hp_prime.dvd_mul.mp h1 with h3 | h4
      · exact h3
      · exact absurd h4 hnot_k
    · exact absurd h2 hnot_pk
  -- Helper: if A ∈ SU3 p 1 satisfies (A.1.1 - 1)^3 = 0, then A^p = 1!
  have hunip_pow_p : ∀ A : SU3 p 1, (A.1.1 - 1) ^ 3 = 0 → A ^ p = 1 := fun A h3 => by
    haveI : CharP (U3K p) p := inferInstance
    have hp3' : 3 ≤ p := hp3
    have hpow : (A.1.1 - 1) ^ p = 0 := by
      have hp_eq : (A.1.1 - 1) ^ p = (A.1.1 - 1) ^ (3 + (p - 3)) :=
        congr_arg ((A.1.1 - 1) ^ ·) (show p = 3 + (p - 3) by omega)
      rw [hp_eq, pow_add, h3, zero_mul]
    have hAp : (A ^ p).1.1 = 1 := by
      have h1 : (A.1.1 - 1 + 1) ^ p = (A.1.1 - 1) ^ p + 1 ^ p := by
        have hcomm : Commute (A.1.1 - 1) (1 : Matrix (Fin 3) (Fin 3) (U3K p)) := Commute.one_right _
        rw [hcomm.add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Matrix.mul_one,
          Nat.sub_self, pow_zero, Matrix.mul_one]
        have hrange : Finset.range p = Finset.range ((p - 1) + 1) :=
          congr_arg Finset.range (Nat.sub_add_cancel hp_prime.one_le).symm
        rw [hrange, Finset.sum_range_succ']
        simp only [pow_zero, Matrix.one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Matrix.mul_one]
        have hmid : ∑ k ∈ Finset.range (p - 1),
            (A.1.1 - 1) ^ (k + 1) * (1 : Matrix (Fin 3) (Fin 3) (U3K p)) ^ (p - (k + 1)) *
              ((p.choose (k + 1) : ℕ) : Matrix (Fin 3) (Fin 3) (U3K p)) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hlt : k + 1 < p := by have := Finset.mem_range.mp hk; omega
          have hdvd : p ∣ Nat.choose p (k + 1) := hp_dvd_choose (k + 1) (Nat.succ_pos k) hlt
          have hcast : ((Nat.choose p (k + 1) : ℕ) : Matrix (Fin 3) (Fin 3) (U3K p)) = 0 := by
            rcases hdvd with ⟨t, ht⟩
            ext i j; simp only [Matrix.natCast_apply, Matrix.zero_apply, Matrix.diagonal_apply]
            split_ifs
            · rw [ht, Nat.cast_mul, CharP.cast_eq_zero (U3K p) p, zero_mul]
            · simp
          rw [hcast, mul_zero]
        rw [hmid, zero_add, add_comm]
      simp only [sub_add_cancel, hpow, zero_add, one_pow] at h1
      have hcoe : (A ^ p).1.1 = A.1.1 ^ p := by
        have h2 : ∀ k : ℕ, (A ^ k).1.1 = A.1.1 ^ k := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ, pow_succ, u3_su3_val_mul, ih]
        exact h2 p
      rw [hcoe, h1]
    exact Subtype.ext (Subtype.ext hAp)
  -- Helper: if K^3 is irreducible under y, then C_{GL_3(K)}(y) = K[y]ˣ is cyclic!
  have hirred_cyclic : (∀ W : Submodule (U3K p) (Fin 3 → U3K p), (∀ w ∈ W, y.1.1.mulVec w ∈ W) → W = ⊥ ∨ W = ⊤) →
      IsCyclic Q := by
    intro hirred
    let Ssub : Subalgebra (U3K p) (Matrix (Fin 3) (Fin 3) (U3K p)) := Algebra.adjoin (U3K p) {y.1.1}
    let v0 : Fin 3 → U3K p := Pi.single (0 : Fin 3) (1 : U3K p)
    have hv0_ne : v0 ≠ 0 := fun h => (one_ne_zero (α := U3K p)) (by simpa [v0] using congr_fun h 0)
    have hE_inj : ∀ M : Matrix (Fin 3) (Fin 3) (U3K p), M * y.1.1 = y.1.1 * M → M.mulVec v0 = 0 → M = 0 := by
      intro M hMy hMv0
      have hker_inv : ∀ w ∈ LinearMap.ker (Matrix.mulVecLin M), y.1.1.mulVec w ∈ LinearMap.ker (Matrix.mulVecLin M) := by
        intro w hw; change M.mulVec (y.1.1.mulVec w) = 0
        rw [Matrix.mulVec_mulVec, hMy, ← Matrix.mulVec_mulVec]; change M.mulVec w = 0 at hw; rw [hw, Matrix.mulVec_zero]
      rcases hirred (LinearMap.ker (Matrix.mulVecLin M)) hker_inv with hb | ht
      · exfalso; exact hv0_ne ((Submodule.mem_bot (U3K p)).mp (hb ▸ hMv0))
      · ext i j
        have hmem : Pi.single j (1 : U3K p) ∈ LinearMap.ker (Matrix.mulVecLin M) := ht.symm ▸ trivial
        change M.mulVec (Pi.single j 1) = 0 at hmem
        simpa [Matrix.mulVec_single] using congr_fun hmem i
    have hSsub_comm : ∀ A ∈ Ssub, A * y.1.1 = y.1.1 * A := by
      intro A hA
      induction hA using Algebra.adjoin_induction with
      | mem z hz => rw [Set.mem_singleton_iff] at hz; rw [hz]
      | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
      | add x z _ _ ihx ihz => rw [add_mul, mul_add, ihx, ihz]
      | mul x z _ _ ihx ihz => rw [mul_assoc, ihz, ← mul_assoc, ihx, mul_assoc]
    have hSsub_comm_all : ∀ A ∈ Ssub, ∀ B ∈ Ssub, A * B = B * A := by
      intro A hA
      induction hA using Algebra.adjoin_induction with
      | mem z hz => rw [Set.mem_singleton_iff] at hz; subst hz; intro B hB; exact (hSsub_comm B hB).symm
      | algebraMap c => intro B _; simp [Algebra.algebraMap_eq_smul_one]
      | add x z _ _ ihx ihz => intro B hB; rw [add_mul, mul_add, ihx B hB, ihz B hB]
      | mul x z _ _ ihx ihz => intro B hB; rw [mul_assoc, ihz B hB, ← mul_assoc, ihx B hB, mul_assoc]
    have hSsub_surj : ∀ w : Fin 3 → U3K p, ∃ A ∈ Ssub, A.mulVec v0 = w := by
      let W : Submodule (U3K p) (Fin 3 → U3K p) :=
        { carrier := {w | ∃ A ∈ Ssub, A.mulVec v0 = w}
          add_mem' := by rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩; exact ⟨A + B, Ssub.add_mem hA hB, Matrix.add_mulVec A B v0⟩
          zero_mem' := ⟨0, Ssub.zero_mem, Matrix.zero_mulVec v0⟩
          smul_mem' := by rintro c _ ⟨A, hA, rfl⟩; exact ⟨c • A, Ssub.smul_mem hA c, Matrix.smul_mulVec c A v0⟩ }
      have hW_inv : ∀ w ∈ W, y.1.1.mulVec w ∈ W := by
        rintro _ ⟨A, hA, rfl⟩
        exact ⟨y.1.1 * A, Ssub.mul_mem (Algebra.subset_adjoin rfl) hA, (Matrix.mulVec_mulVec v0 y.1.1 A).symm⟩
      have hW_top : W = ⊤ := (hirred W hW_inv).resolve_left (fun hb => hv0_ne ((Submodule.mem_bot (U3K p)).mp (hb ▸ ⟨1, Ssub.one_mem, Matrix.one_mulVec v0⟩)))
      intro w; change w ∈ W; rw [hW_top]; trivial
    have hE_le : ∀ M : Matrix (Fin 3) (Fin 3) (U3K p), M * y.1.1 = y.1.1 * M → M ∈ Ssub := fun M hMy => by
      obtain ⟨A, hA, hAv0⟩ := hSsub_surj (M.mulVec v0)
      have hMA : M = A := sub_eq_zero.mp (hE_inj (M - A) (by rw [sub_mul, mul_sub, hMy, hSsub_comm A hA])
        (by rw [Matrix.sub_mulVec, hAv0, sub_self]))
      rwa [hMA]
    letI : CommRing Ssub := { (inferInstance : Ring Ssub) with mul_comm := fun A B => Subtype.ext (hSsub_comm_all A.1 A.2 B.1 B.2) }
    have hdom : ∀ A B : Ssub, A * B = 0 → A = 0 ∨ B = 0 := fun A B hAB => by
      by_cases hA : A = 0
      · exact Or.inl hA
      · right
        have hAB0 : A.1.mulVec (B.1.mulVec v0) = 0 := by
          rw [Matrix.mulVec_mulVec]; have := congr_arg Subtype.val hAB; change A.1 * B.1 = 0 at this; rw [this, Matrix.zero_mulVec]
        have hker_inv : ∀ w ∈ LinearMap.ker (Matrix.mulVecLin A.1), y.1.1.mulVec w ∈ LinearMap.ker (Matrix.mulVecLin A.1) := by
          intro w hw; change A.1.mulVec (y.1.1.mulVec w) = 0
          rw [Matrix.mulVec_mulVec, hSsub_comm A.1 A.2, ← Matrix.mulVec_mulVec]; change A.1.mulVec w = 0 at hw; rw [hw, Matrix.mulVec_zero]
        have hA_bot : LinearMap.ker (Matrix.mulVecLin A.1) = ⊥ := (hirred _ hker_inv).resolve_right (fun ht => hA (Subtype.ext (by
          ext i j; have hmem : Pi.single j (1 : U3K p) ∈ LinearMap.ker (Matrix.mulVecLin A.1) := ht.symm ▸ trivial
          change A.1.mulVec (Pi.single j 1) = 0 at hmem; simpa [Matrix.mulVec_single] using congr_fun hmem i)))
        exact Subtype.ext (hE_inj B.1 (hSsub_comm B.1 B.2) ((Submodule.mem_bot (U3K p)).mp (hA_bot ▸ hAB0)))
    haveI : Nontrivial Ssub := ⟨⟨1, 0, fun h => one_ne_zero (congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0)⟩⟩
    haveI : NoZeroDivisors Ssub := ⟨fun {a b} h => hdom a b h⟩
    haveI : IsDomain Ssub := NoZeroDivisors.to_isDomain _
    letI : Field Ssub := (Finite.isField_of_domain Ssub).toField
    let emb : Q →* Ssubˣ :=
      { toFun := fun g =>
          have h1 : g.1.1.1.1 * y.1.1 = y.1.1 * g.1.1.1.1 :=
            (congr_arg (fun z : SU3 p 1 => z.1.1) (Subgroup.mem_centralizer_iff.mp (hCx_le_Cy g.1.2) y rfl)).symm
          have h2 : (g.1.1⁻¹).1.1 * y.1.1 = y.1.1 * (g.1.1⁻¹).1.1 :=
            (congr_arg (fun z : SU3 p 1 => z.1.1) (Subgroup.mem_centralizer_iff.mp ((Subgroup.centralizer _).inv_mem (hCx_le_Cy g.1.2)) y rfl)).symm
          ⟨⟨g.1.1.1.1, hE_le _ h1⟩, ⟨(g.1.1⁻¹).1.1, hE_le _ h2⟩,
            Subtype.ext (congr_arg (fun z : SU3 p 1 => z.1.1) (mul_inv_cancel g.1.1)),
            Subtype.ext (congr_arg (fun z : SU3 p 1 => z.1.1) (inv_mul_cancel g.1.1))⟩
        map_one' := Units.ext (Subtype.ext rfl)
        map_mul' := fun _ _ => Units.ext (Subtype.ext rfl) }
    exact isCyclic_of_injective_hom_u inferInstance emb fun a b h =>
      Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (congr_arg (fun z : Ssubˣ => z.1.1) h))))
  -- Case split: ℓ = p (unipotent y) vs ℓ ≠ p (semisimple y)!
  by_cases hℓp : ℓ = p
  · -- Case 1: ℓ = p, so y^p = 1 and r ≠ p!
    subst hℓp
    have hy_p : y.1.1 ^ ℓ = 1 := by
      have h1 := pow_orderOf_eq_one y; rw [hy_ord] at h1
      have hcoe : ∀ k : ℕ, (y ^ k).1.1 = y.1.1 ^ k := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ, pow_succ, u3_su3_val_mul, ih]
      rw [← hcoe ℓ, h1]; rfl
    have hy_nilp : (y.1.1 - 1) ^ ℓ = 0 := by
      haveI : CharP (U3K ℓ) ℓ := inferInstance
      have hcomm : Commute y.1.1 (-1 : Matrix (Fin 3) (Fin 3) (U3K ℓ)) := Commute.neg_right (Commute.one_right _)
      rw [sub_eq_add_neg, hcomm.add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Matrix.mul_one,
        Nat.sub_self, pow_zero, Matrix.mul_one, hy_p]
      have hrange : Finset.range ℓ = Finset.range ((ℓ - 1) + 1) :=
        congr_arg Finset.range (Nat.sub_add_cancel hp_prime.one_le).symm
      rw [hrange, Finset.sum_range_succ']
      simp only [pow_zero, Matrix.one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Matrix.mul_one]
      have hmid : ∑ k ∈ Finset.range (ℓ - 1),
          y.1.1 ^ (k + 1) * (-1 : Matrix (Fin 3) (Fin 3) (U3K ℓ)) ^ (ℓ - (k + 1)) *
            ((ℓ.choose (k + 1) : ℕ) : Matrix (Fin 3) (Fin 3) (U3K ℓ)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hlt : k + 1 < ℓ := by have := Finset.mem_range.mp hk; omega
        have hdvd : ℓ ∣ Nat.choose ℓ (k + 1) := hp_dvd_choose (k + 1) (Nat.succ_pos k) hlt
        have hcast : ((Nat.choose ℓ (k + 1) : ℕ) : Matrix (Fin 3) (Fin 3) (U3K ℓ)) = 0 := by
          rcases hdvd with ⟨t, ht⟩
          ext i j; simp only [Matrix.natCast_apply, Matrix.zero_apply, Matrix.diagonal_apply]
          split_ifs
          · rw [ht, Nat.cast_mul, CharP.cast_eq_zero (U3K ℓ) ℓ, zero_mul]
          · simp
        rw [hcast, mul_zero]
      have hneg_odd : (-1 : Matrix (Fin 3) (Fin 3) (U3K ℓ)) ^ ℓ = -1 :=
        Odd.neg_one_pow (hp_prime.odd_of_ne_two hp2)
      rw [hmid, zero_add, hneg_odd, neg_add_cancel]
    -- ker(y - 1) has dimension 1 or 2!
    let V1 : Submodule (U3K ℓ) (Fin 3 → U3K ℓ) := LinearMap.ker (Matrix.mulVecLin (y.1.1 - 1))
    have hV1_ne_bot : V1 ≠ ⊥ := by
      intro hb
      have hker0 : ∀ k : ℕ, LinearMap.ker (Matrix.mulVecLin ((y.1.1 - 1) ^ k)) = ⊥ := fun k => by
        induction k with
        | zero => rw [pow_zero, eq_bot_iff]; intro v hv; change (1 : Matrix _ _ _).mulVec v = 0 at hv; simpa using hv
        | succ k ih =>
          rw [eq_bot_iff]; intro v hv; change ((y.1.1 - 1) ^ k * (y.1.1 - 1)).mulVec v = 0 at hv
          rw [← Matrix.mulVec_mulVec] at hv
          have h1 : (y.1.1 - 1).mulVec v = 0 := (Submodule.mem_bot (U3K ℓ)).mp (ih ▸ hv)
          exact (Submodule.mem_bot (U3K ℓ)).mp (hb ▸ h1)
      have htop : LinearMap.ker (Matrix.mulVecLin ((y.1.1 - 1) ^ ℓ)) = ⊤ := by rw [hy_nilp]; ext v; simp
      have : (⊤ : Submodule (U3K ℓ) (Fin 3 → U3K ℓ)) = ⊥ := htop.symm.trans (hker0 ℓ)
      have htop_mem : (Pi.single 0 (1 : U3K ℓ) : Fin 3 → U3K ℓ) ∈ (⊥ : Submodule (U3K ℓ) (Fin 3 → U3K ℓ)) := by
        rw [← this]; trivial
      exact one_ne_zero (congr_fun ((Submodule.mem_bot (U3K ℓ)).mp htop_mem) 0)
    have hV1_ne_top : V1 ≠ ⊤ := fun ht => hy_ne1 (Subtype.ext (Subtype.ext (by
      ext i j; have hmem : Pi.single j (1 : U3K ℓ) ∈ V1 := ht.symm ▸ trivial
      change (y.1.1 - 1).mulVec (Pi.single j 1) = 0 at hmem
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmem
      have hi := congr_fun hmem i
      simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply] using hi)))
    have hV1_dim : Module.finrank (U3K ℓ) V1 = 1 ∨ Module.finrank (U3K ℓ) V1 = 2 := by
      have hpos : 0 < Module.finrank (U3K ℓ) V1 := Nat.pos_of_ne_zero (fun h0 => hV1_ne_bot (Submodule.finrank_eq_zero.mp h0))
      have hlt : Module.finrank (U3K ℓ) V1 < 3 := by
        have hle := Submodule.finrank_le V1; rw [Module.finrank_fin_fun] at hle
        by_contra hge; exact hV1_ne_top (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
      omega
    -- In BOTH dim V1 = 1 and dim V1 = 2, every g ∈ Q preserves a complete flag 0 < L < L^⊥ < K^3
    -- where L = im(y - 1) ∩ ker(y - 1) (dim 1, isotropic!) and L^⊥ (dim 2)!
    -- Let L := V1 (if dim V1 = 1) or im(y - 1) (if dim V1 = 2), so dim L = 1, L is Q-invariant and isotropic!
    have hex_flag : ∃ L : Submodule (U3K ℓ) (Fin 3 → U3K ℓ),
        Module.finrank (U3K ℓ) L = 1 ∧ (∀ u ∈ L, ∀ v ∈ L, hform u v = 0) ∧
        (∀ g : Q, ∀ u ∈ L, g.1.1.1.1.mulVec u ∈ L) := by
      rcases hV1_dim with hdim1 | hdim2
      · -- dim V1 = 1: check V1 is isotropic (if hform v v ≠ 0, then K^3 = V1 ⊕ V1^⊥, so y preserves V1^⊥,
        -- hence ker(y - 1)|_{V1^⊥} ≠ ⊥ since (y - 1)^ℓ = 0, contradicting dim V1 = 1)!
        refine ⟨V1, hdim1, ?_, fun g u hu => ?_⟩
        · intro u hu v hv
          -- Show every u ∈ V1 has hform u u = 0!
          have hiso : ∀ w ∈ V1, hform w w = 0 := fun w hw => by
            by_contra hne
            let W : Submodule (U3K ℓ) (Fin 3 → U3K ℓ) :=
              { carrier := {z | hform z w = 0}
                add_mem' := fun {a b} ha hb => by change hform (a + b) w = 0; rw [hhform_add_left, ha, hb, add_zero]
                zero_mem' := by change hform 0 w = 0; simp [hform]
                smul_mem' := fun c {a} ha => by change hform (c • a) w = 0; rw [hhform_smul_left, ha, mul_zero] }
            have hW_inv : ∀ z ∈ W, y.1.1.mulVec z ∈ W := fun z hz => by
              change hform (y.1.1.mulVec z) w = 0
              have hyw : y.1.1.mulVec w = w := by
                change (y.1.1 - 1).mulVec w = 0 at hw
                rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw; exact hw
              rw [← hyw, hhform_pres y z w]; exact hz
            have hW_ne_bot : W ≠ ⊥ := by
              -- ker of nonzero linear functional (· ↦ hform · w) has dim = 3 - 1 = 2 > 0!
              let φ : (Fin 3 → U3K ℓ) →ₗ[U3K ℓ] U3K ℓ :=
                { toFun := fun z => hform z w, map_add' := fun a b => hhform_add_left a b w,
                  map_smul' := fun c a => hhform_smul_left c a w }
              have hW_ker : W = LinearMap.ker φ := rfl
              have hrn := LinearMap.finrank_range_add_finrank_ker φ
              rw [Module.finrank_fin_fun] at hrn
              have hr_le : Module.finrank (U3K ℓ) (LinearMap.range φ) ≤ 1 := by
                have := Submodule.finrank_le (LinearMap.range φ); rwa [Module.finrank_self] at this
              intro hb; rw [← hW_ker, hb, finrank_bot] at hrn; omega
            -- Pick a nonzero z ∈ W: since (y - 1)^ℓ = 0, some (y - 1)^k z ≠ 0 lies in V1 ∩ W!
            have hex_nz : ∃ z ∈ W, z ≠ 0 := by
              by_contra hall; push Not at hall; exact hW_ne_bot (eq_bot_iff.mpr hall)
            obtain ⟨z0, hz0W, hz0_ne⟩ := hex_nz
            have hpow_W : ∀ k : ℕ, ((y.1.1 - 1) ^ k).mulVec z0 ∈ W := fun k => by
              induction k with
              | zero => simpa using hz0W
              | succ k ih =>
                rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
                exact W.sub_mem (hW_inv _ ih) ih
            have hex_k : ∃ k : ℕ, ((y.1.1 - 1) ^ k).mulVec z0 ≠ 0 ∧ ((y.1.1 - 1) ^ (k + 1)).mulVec z0 = 0 := by
              by_contra hall; push Not at hall
              have hall_ne : ∀ k : ℕ, ((y.1.1 - 1) ^ k).mulVec z0 ≠ 0 := fun k => by
                induction k with
                | zero => simpa using hz0_ne
                | succ k ih => exact hall k ih
              exact hall_ne ℓ (by rw [hy_nilp, Matrix.zero_mulVec])
            obtain ⟨k, hk_ne, hk_0⟩ := hex_k
            let w' := ((y.1.1 - 1) ^ k).mulVec z0
            have hw'_V1 : w' ∈ V1 := by
              change (y.1.1 - 1).mulVec (((y.1.1 - 1) ^ k).mulVec z0) = 0
              rw [Matrix.mulVec_mulVec, ← pow_succ']; exact hk_0
            have hw'_W : w' ∈ W := hpow_W k
            -- Since dim V1 = 1 and w ≠ 0, w' = c • w for some c ≠ 0, contradicting hform w' w = 0 and hform w w ≠ 0!
            have hw_ne : w ≠ 0 := fun h0 => hne (by rw [h0]; simp [hform])
            have hspan : Submodule.span (U3K ℓ) {w} = V1 := Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))
              (by rw [hdim1, finrank_span_singleton hw_ne])
            rcases Submodule.mem_span_singleton.mp (hspan.symm ▸ hw'_V1) with ⟨c, hc⟩
            have hc_ne : c ≠ 0 := fun hc0 => hk_ne (by change w' = 0; rw [← hc, hc0, zero_smul])
            have h0 : hform (c • w) w = 0 := hc ▸ hw'_W
            rw [hhform_smul_left] at h0
            exact (mul_eq_zero.mp h0).elim hc_ne hne
          -- Since dim V1 = 1, either u = 0 or v = c • u, so hform u v = 0!
          by_cases hu0 : u = 0
          · rw [hu0]; simp [hform]
          · have hspan : Submodule.span (U3K ℓ) {u} = V1 := Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))
              (by rw [hdim1, finrank_span_singleton hu0])
            rcases Submodule.mem_span_singleton.mp (hspan.symm ▸ hv) with ⟨c, rfl⟩
            rw [hhform_symm, hhform_smul_left, hiso u hu, mul_zero, map_zero]
        · have hgy : g.1.1.1.1 * y.1.1 = y.1.1 * g.1.1.1.1 :=
            (congr_arg (fun z : SU3 ℓ 1 => z.1.1) (Subgroup.mem_centralizer_iff.mp (hCx_le_Cy g.1.2) y rfl)).symm
          change (y.1.1 - 1).mulVec (g.1.1.1.1.mulVec u) = 0
          have hcomm_sub : (y.1.1 - 1) * g.1.1.1.1 = g.1.1.1.1 * (y.1.1 - 1) := by
            rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hgy]
          rw [Matrix.mulVec_mulVec, hcomm_sub, ← Matrix.mulVec_mulVec]
          change (y.1.1 - 1).mulVec u = 0 at hu; rw [hu, Matrix.mulVec_zero]
      · -- dim V1 = 2: L := range(y - 1) has dim = 3 - 2 = 1 and L = V1^⊥ ≤ V1 is isotropic and Q-invariant!
        let L := LinearMap.range (Matrix.mulVecLin (y.1.1 - 1))
        have hL_dim : Module.finrank (U3K ℓ) L = 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (y.1.1 - 1))
          rw [Module.finrank_fin_fun] at hrn; change Module.finrank (U3K ℓ) L + Module.finrank (U3K ℓ) V1 = 3 at hrn; omega
        have hL_orth_V1 : ∀ u ∈ L, ∀ w ∈ V1, hform u w = 0 := by
          rintro _ ⟨z, rfl⟩ w hw
          have hyw : y.1.1.mulVec w = w := by
            change (y.1.1 - 1).mulVec w = 0 at hw
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw; exact hw
          change hform ((y.1.1 - 1).mulVec z) w = 0
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, show y.1.1.mulVec z - z = y.1.1.mulVec z + (-1 : U3K ℓ) • z by
            simp [sub_eq_add_neg], hhform_add_left, hhform_smul_left]
          conv_lhs => arg 1; rw [← hyw, hhform_pres y z w]
          ring
        -- Since L ≤ V1 (Wait: if L ≰ V1, then L ⊓ V1 = ⊥ so L ⊕ V1 = ⊤ and every u ∈ L is orthogonal to V1 AND L...
        -- Actually check: (y - 1)^2 = 0? If L ≰ V1, pick 0 ≠ u = (y-1)z ∈ L \ V1; then (y-1)u ∈ L and (y-1)u = c • u (dim L = 1)
        -- with (y-1)^ℓ u = 0 ⇒ c^ℓ = 0 ⇒ c = 0 ⇒ (y-1)u = 0 ⇒ u ∈ V1!! Contradiction!!)
        have hL_le_V1 : L ≤ V1 := by
          intro u hu
          by_cases hu0 : u = 0
          · rw [hu0]; exact V1.zero_mem
          · have hspan : Submodule.span (U3K ℓ) {u} = L := Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))
              (by rw [hL_dim, finrank_span_singleton hu0])
            have hmem : (y.1.1 - 1).mulVec u ∈ L := ⟨u, rfl⟩
            rcases Submodule.mem_span_singleton.mp (hspan.symm ▸ hmem) with ⟨c, hc⟩
            have hpow : ∀ k : ℕ, ((y.1.1 - 1) ^ k).mulVec u = c ^ k • u := fun k => by
              induction k with
              | zero => simp
              | succ k ih =>
                rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, ← hc, smul_smul, ← pow_succ]
            have h0 : c ^ ℓ • u = 0 := by rw [← hpow ℓ, hy_nilp, Matrix.zero_mulVec]
            have hc0 : c = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0).resolve_right hu0)
            change (y.1.1 - 1).mulVec u = 0; rw [← hc, hc0, zero_smul]
        refine ⟨L, hL_dim, fun u hu v hv => hL_orth_V1 u hu v (hL_le_V1 hv), fun g u hu => ?_⟩
        rcases hu with ⟨z, rfl⟩
        have hgy : g.1.1.1.1 * y.1.1 = y.1.1 * g.1.1.1.1 :=
          (congr_arg (fun z : SU3 ℓ 1 => z.1.1) (Subgroup.mem_centralizer_iff.mp (hCx_le_Cy g.1.2) y rfl)).symm
        refine ⟨g.1.1.1.1.mulVec z, ?_⟩
        change (y.1.1 - 1).mulVec (g.1.1.1.1.mulVec z) = g.1.1.1.1.mulVec ((y.1.1 - 1).mulVec z)
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hgy]
    -- Now from the Q-invariant 1-dim isotropic line L, define eigenvalue homomorphism λ₁ : Q →* (U3K ℓ)ˣ!
    -- Any g ∈ ker λ₁ has eigenvalues (1, 1, 1) on the flag 0 < L < L^⊥ < K^3, so (g - 1)^3 = 0 ⇒ g^ℓ = 1 ⇒ g = 1 (since r ≠ ℓ)!
    obtain ⟨L, hL_dim, hL_iso, hL_inv⟩ := hex_flag
    have hL_ne_bot : L ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hL_dim; omega
    obtain ⟨u0, hu0L, hu0_ne⟩ : ∃ u0 ∈ L, u0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hL_ne_bot (eq_bot_iff.mpr hall)
    have hL_span : Submodule.span (U3K ℓ) {u0} = L := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu0L))
      (by rw [hL_dim, finrank_span_singleton hu0_ne])
    have heig : ∀ g : Q, ∃ c : U3K ℓ, g.1.1.1.1.mulVec u0 = c • u0 := fun g =>
      (Submodule.mem_span_singleton.mp (hL_span.symm ▸ hL_inv g u0 hu0L)).imp fun c hc => hc.symm
    let lam1 : Q →* (U3K ℓ)ˣ :=
      { toFun := fun g => Units.mk0 (heig g).choose (fun h0 => hu0_ne (by
          have h1 : g.1.1.1.1.mulVec u0 = 0 := by rw [(heig g).choose_spec, h0, zero_smul]
          have hinv : (g.1.1⁻¹).1.1 * g.1.1.1.1 = 1 :=
            congr_arg (fun z : SU3 ℓ 1 => z.1.1) (inv_mul_cancel g.1.1)
          calc u0 = ((g.1.1⁻¹).1.1 * g.1.1.1.1).mulVec u0 := by rw [hinv, Matrix.one_mulVec]
            _ = (g.1.1⁻¹).1.1.mulVec (g.1.1.1.1.mulVec u0) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [h1, Matrix.mulVec_zero]))
        map_one' := Units.ext (by
          have h1 := (heig 1).choose_spec
          change (1 : Matrix _ _ _).mulVec u0 = (heig 1).choose • u0 at h1
          rw [Matrix.one_mulVec] at h1
          have hsub : ((heig 1).choose - 1) • u0 = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu0_ne))
        map_mul' := fun g₁ g₂ => Units.ext (by
          have h12 := (heig (g₁ * g₂)).choose_spec
          have h1 := (heig g₁).choose_spec
          have h2 := (heig g₂).choose_spec
          have hmul : (g₁ * g₂).1.1.1.1.mulVec u0 = ((heig g₁).choose * (heig g₂).choose) • u0 := by
            change (g₁.1.1.1.1 * g₂.1.1.1.1).mulVec u0 = _
            conv_lhs => rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, h1]
            rw [smul_smul, mul_comm (heig g₂).choose (heig g₁).choose]
          have hsub : ((heig (g₁ * g₂)).choose - (heig g₁).choose * (heig g₂).choose) • u0 = 0 := by
            rw [sub_smul, ← h12, ← hmul, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu0_ne)) }
    have hlam1_inj : Function.Injective lam1 := by
      rw [injective_iff_map_eq_one]; intro g hg
      have hgu0 : g.1.1.1.1.mulVec u0 = u0 := by
        have h1 : (heig g).choose = 1 := congr_arg Units.val hg
        rw [(heig g).choose_spec, h1, one_smul]
      -- Since g preserves L^⊥ (dim 2) and fixes u0 ∈ L, g acts on K^3 / L^⊥ by σ(1)⁻¹ = 1, and since det g = 1,
      -- g acts on L^⊥ / L by 1 as well! Thus (g - 1)^3 = 0 ⇒ g^ℓ = 1 ⇒ g = 1!
      let Lperp : Submodule (U3K ℓ) (Fin 3 → U3K ℓ) :=
        { carrier := {w | hform w u0 = 0}
          add_mem' := fun {a b} ha hb => by change hform (a + b) u0 = 0; rw [hhform_add_left, ha, hb, add_zero]
          zero_mem' := by change hform 0 u0 = 0; simp [hform]
          smul_mem' := fun c {a} ha => by change hform (c • a) u0 = 0; rw [hhform_smul_left, ha, mul_zero] }
      have hgu0_perp : ∀ w : Fin 3 → U3K ℓ, (g.1.1.1.1 - 1).mulVec w ∈ Lperp := fun w => by
        change hform ((g.1.1.1.1 - 1).mulVec w) u0 = 0
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, show g.1.1.1.1.mulVec w - w = g.1.1.1.1.mulVec w + (-1 : U3K ℓ) • w by
          simp [sub_eq_add_neg], hhform_add_left, hhform_smul_left]
        conv_lhs => arg 1; rw [← hgu0, hhform_pres g.1.1 w u0]
        ring
      -- Compute the scalar μ of g on the 1-dim quotient Lperp / L: det g = 1 * μ * 1 = μ = 1!
      have hL_le_Lp : L ≤ Lperp := fun w hw => hL_iso w hw u0 hu0L
      have hLp_dim : Module.finrank (U3K ℓ) Lperp = 2 := by
        let φ : (Fin 3 → U3K ℓ) →ₗ[U3K ℓ] U3K ℓ :=
          { toFun := fun z => hform z u0, map_add' := fun a b => hhform_add_left a b u0,
            map_smul' := fun c a => hhform_smul_left c a u0 }
        have hsurj : LinearMap.range φ = ⊤ := by
          have hex : ∃ v, hform v u0 ≠ 0 := by
            by_contra hall; push Not at hall
            exact hu0_ne (hhform_nondeg u0 fun v => by rw [hhform_symm, hall v, map_zero])
          rcases hex with ⟨v, hv⟩
          rw [eq_top_iff]; intro c _; exact ⟨(c / hform v u0) • v, by change hform _ u0 = c; rw [hhform_smul_left]; field_simp [hv]⟩
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
        change 1 + Module.finrank (U3K ℓ) Lperp = 3 at hrn; omega
      -- Pick a basis (u0, u1, u2) of K^3 with u1 ∈ Lperp \ L and u2 ∉ Lperp!
      have hex_u1 : ∃ u1 ∈ Lperp, u1 ∉ L := by
        by_contra hall; push Not at hall
        have hle : Lperp ≤ L := hall
        have : Module.finrank (U3K ℓ) Lperp ≤ Module.finrank (U3K ℓ) L := Submodule.finrank_mono hle
        omega
      have hex_u2 : ∃ u2 : Fin 3 → U3K ℓ, u2 ∉ Lperp := by
        by_contra hall; push Not at hall
        have htop : Lperp = ⊤ := eq_top_iff.mpr fun z _ => hall z
        rw [htop, finrank_top, Module.finrank_fin_fun] at hLp_dim; omega
      obtain ⟨u1, hu1_Lp, hu1_nL⟩ := hex_u1
      obtain ⟨u2, hu2_nLp⟩ := hex_u2
      have hg_Lp : g.1.1.1.1.mulVec u1 ∈ Lperp := by
        change hform (g.1.1.1.1.mulVec u1) u0 = 0
        rw [← hgu0, hhform_pres g.1.1 u1 u0]; exact hu1_Lp
      -- Write Lperp = span {u0, u1}, so g u1 = a1 • u0 + μ • u1, and g u2 = a2 • u0 + b2 • u1 + u2!
      have hLp_span : Submodule.span (U3K ℓ) ({u0, u1} : Set (Fin 3 → U3K ℓ)) = Lperp := by
        have hle : Submodule.span (U3K ℓ) ({u0, u1} : Set (Fin 3 → U3K ℓ)) ≤ Lperp :=
          Submodule.span_le.mpr (by rintro z (rfl | rfl); exact hu0L |> hL_le_Lp; exact hu1_Lp)
        have hli : LinearIndependent (U3K ℓ) ![u0, u1] := by
          rw [Fintype.linearIndependent_iff]; intro c hc i
          have h0 : c 0 • u0 + c 1 • u1 = 0 := by simpa [Fin.sum_univ_two] using hc
          have hc1 : c 1 = 0 := by
            by_contra h1ne
            have hu1_in : u1 ∈ L := by
              have : u1 = (-(c 0) / c 1) • u0 := by
                have h2 : c 1 • u1 = (-c 0) • u0 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
                calc u1 = (c 1)⁻¹ • (c 1 • u1) := by rw [smul_smul, inv_mul_cancel₀ h1ne, one_smul]
                  _ = (c 1)⁻¹ • ((-c 0) • u0) := by rw [h2]
                  _ = (-(c 0) / c 1) • u0 := by rw [smul_smul, div_eq_inv_mul]
              rw [this]; exact L.smul_mem _ hu0L
            exact hu1_nL hu1_in
          have hc0 : c 0 = 0 := by rw [hc1, zero_smul, add_zero] at h0; exact (smul_eq_zero.mp h0).resolve_right hu0_ne
          fin_cases i <;> assumption
        have hdim : Module.finrank (U3K ℓ) (Submodule.span (U3K ℓ) ({u0, u1} : Set (Fin 3 → U3K ℓ))) = 2 := by
          rw [show ({u0, u1} : Set (Fin 3 → U3K ℓ)) = Set.range ![u0, u1] by
            ext z; simp [Fin.exists_fin_two]; tauto, finrank_span_eq_card hli, Fintype.card_fin]
        exact Submodule.eq_of_le_of_finrank_eq hle (hdim.trans hLp_dim.symm)
      have hbasis_li : LinearIndependent (U3K ℓ) ![u0, u1, u2] := by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        have h0 : c 0 • u0 + c 1 • u1 + c 2 • u2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hc
        have hc2 : c 2 = 0 := by
          by_contra h2ne
          have hu2_in : u2 ∈ Lperp := by
            have h2 : c 2 • u2 = (-c 0) • u0 + (-c 1) • u1 := by
              rw [neg_smul, neg_smul, ← neg_add]; exact eq_neg_of_add_eq_zero_right h0
            have : u2 = (c 2)⁻¹ • ((-c 0) • u0 + (-c 1) • u1) := by
              rw [← h2, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
            rw [this]; exact Lperp.smul_mem _ (Lperp.add_mem (Lperp.smul_mem _ (hL_le_Lp hu0L)) (Lperp.smul_mem _ hu1_Lp))
          exact hu2_nLp hu2_in
        rw [hc2, zero_smul, add_zero] at h0
        have hc1 : c 1 = 0 := by
          by_contra h1ne
          have hu1_in : u1 ∈ L := by
            have h2 : c 1 • u1 = (-c 0) • u0 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
            have : u1 = (c 1)⁻¹ • ((-c 0) • u0) := by rw [← h2, smul_smul, inv_mul_cancel₀ h1ne, one_smul]
            rw [this]; exact L.smul_mem _ (L.smul_mem _ hu0L)
          exact hu1_nL hu1_in
        have hc0 : c 0 = 0 := by rw [hc1, zero_smul, add_zero] at h0; exact (smul_eq_zero.mp h0).resolve_right hu0_ne
        fin_cases i <;> assumption
      let b : Module.Basis (Fin 3) (U3K ℓ) (Fin 3 → U3K ℓ) := basisOfLinearIndependentOfCardEqFinrank hbasis_li (by simp)
      have hLp_coords : ∀ w ∈ Lperp, ∃ c0 c1 : U3K ℓ, w = c0 • u0 + c1 • u1 := fun w hw => by
        rw [← hLp_span, Submodule.mem_span_pair] at hw; rcases hw with ⟨a, b, hab⟩; exact ⟨a, b, hab.symm⟩
      obtain ⟨a1, μ, hgu1⟩ := hLp_coords _ hg_Lp
      obtain ⟨a2, b2, hgu2⟩ := hLp_coords _ (hgu0_perp u2)
      -- Matrix of g in basis b is upper triangular with diagonal (1, μ, 1), so det g = μ = 1!
      have hM_g : LinearMap.toMatrix b b (Matrix.mulVecLin g.1.1.1.1) =
          Matrix.of ![![1, a1, a2], ![0, μ, b2], ![0, 0, 1]] := by
        have hb0 : b 0 = u0 := by simp [b]
        have hb1 : b 1 = u1 := by simp [b]
        have hb2 : b 2 = u2 := by simp [b]
        have hcol0 : g.1.1.1.1.mulVec (b 0) = (1 : U3K ℓ) • b 0 + 0 • b 1 + 0 • b 2 := by rw [hb0, hgu0]; simp
        have hcol1 : g.1.1.1.1.mulVec (b 1) = a1 • b 0 + μ • b 1 + 0 • b 2 := by rw [hb0, hb1, hgu1]; simp
        have hcol2 : g.1.1.1.1.mulVec (b 2) = a2 • b 0 + b2 • b 1 + (1 : U3K ℓ) • b 2 := by
          rw [hb0, hb1, hb2]; change (g.1.1.1.1 - 1).mulVec u2 = a2 • u0 + b2 • u1 at hgu2
          rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hgu2; rw [one_smul, ← hgu2]; abel
        ext i j; rw [LinearMap.toMatrix_apply]
        rcases fin3_cases_u j with rfl | rfl | rfl
        · change (b.repr (g.1.1.1.1.mulVec (b 0))) i = _; rw [hcol0]; simp only [map_add, map_smul, b.repr_self]
          rcases fin3_cases_u i with rfl | rfl | rfl <;> simp
        · change (b.repr (g.1.1.1.1.mulVec (b 1))) i = _; rw [hcol1]; simp only [map_add, map_smul, b.repr_self]
          rcases fin3_cases_u i with rfl | rfl | rfl <;> simp
        · change (b.repr (g.1.1.1.1.mulVec (b 2))) i = _; rw [hcol2]; simp only [map_add, map_smul, b.repr_self]
          rcases fin3_cases_u i with rfl | rfl | rfl <;> simp
      have hμ1 : μ = 1 := by
        have hdet : (LinearMap.toMatrix b b (Matrix.mulVecLin g.1.1.1.1)).det = 1 := by
          change (LinearMap.toMatrix b b (Matrix.toLin' g.1.1.1.1)).det = 1
          rw [LinearMap.det_toMatrix, LinearMap.det_toLin']; exact g.1.1.1.2
        rw [hM_g, Matrix.det_fin_three] at hdet; simpa using hdet
      -- Therefore (g - 1)^3 = 0 in basis b, hence (g.1.1.1.1 - 1)^3 = 0, so g^ℓ = 1 ⇒ g = 1!
      have hg_nilp : (g.1.1.1.1 - 1) ^ 3 = 0 := by
        have hsub_lin : Matrix.mulVecLin (g.1.1.1.1 - 1) = Matrix.mulVecLin g.1.1.1.1 - 1 := by
          ext v i; simp [Matrix.sub_mulVec]
        have hM_sub : LinearMap.toMatrix b b (Matrix.mulVecLin (g.1.1.1.1 - 1)) =
            Matrix.of ![![0, a1, a2], ![0, 0, b2], ![0, 0, 0]] := by
          rw [hsub_lin, map_sub, hM_g, hμ1, LinearMap.toMatrix_one]
          ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;> simp
        have hM3 : (LinearMap.toMatrix b b (Matrix.mulVecLin (g.1.1.1.1 - 1))) ^ 3 = 0 := by
          rw [hM_sub, pow_three]; ext i j
          rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
            simp [Matrix.mul_apply, Fin.sum_univ_three]
        have hlin3 : Matrix.mulVecLin ((g.1.1.1.1 - 1) ^ 3) = 0 := by
          apply (LinearMap.toMatrix b b).injective
          rw [map_zero, ← hM3, pow_three, pow_three]
          have hm : Matrix.mulVecLin ((g.1.1.1.1 - 1) * ((g.1.1.1.1 - 1) * (g.1.1.1.1 - 1))) =
              Matrix.mulVecLin (g.1.1.1.1 - 1) * (Matrix.mulVecLin (g.1.1.1.1 - 1) * Matrix.mulVecLin (g.1.1.1.1 - 1)) := by
            ext v i; simp [Matrix.mulVec_mulVec]
          rw [hm, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul]
        ext i j; have h := congr_fun (LinearMap.congr_fun hlin3 (Pi.single j 1)) i
        simpa [Matrix.mulVec_single] using h
      have hg_pow_ℓ : g ^ ℓ = 1 := Subtype.ext (Subtype.ext (hunip_pow_p g.1.1 hg_nilp))
      obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow g
      have hdvd : r ^ k ∣ ℓ := hk ▸ orderOf_dvd_of_pow_eq_one hg_pow_ℓ
      have hk0 : k = 0 := by
        by_contra hk_ne
        have hrℓ : r ∣ ℓ := (dvd_pow_self r hk_ne).trans hdvd
        exact hℓ_ne_r ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp hrℓ).symm
      rw [hk0, pow_zero] at hk; exact orderOf_eq_one_iff.mp hk
    exact isCyclic_of_injective_hom_u inferInstance lam1 hlam1_inj
  · -- Case 2: ℓ ≠ p (semisimple y of prime order ℓ ≠ p)!
    -- Either K^3 is irreducible under y (hirred_cyclic!), OR y has a proper nonzero invariant subspace,
    -- which (by Maschke since ℓ ≠ p!) gives a 1-dim eigenvector v, and even a NON-ISOTROPIC eigenvector v0!
    by_cases hirr : ∀ W : Submodule (U3K p) (Fin 3 → U3K p), (∀ w ∈ W, y.1.1.mulVec w ∈ W) → W = ⊥ ∨ W = ⊤
    · exact hirred_cyclic hirr
    · push Not at hirr
      obtain ⟨W0, hW0_inv, hW0_bot, hW0_top⟩ := hirr
      -- Maschke complement for any y-invariant subspace W (since ℓ ≠ p ⇒ (ℓ : U3K p) ≠ 0)!
      have hℓ_ne0 : (ℓ : U3K p) ≠ 0 := by
        intro h0; haveI : CharP (U3K p) p := inferInstance
        exact hℓp ((Nat.prime_dvd_prime_iff_eq hp_prime hℓ).mp ((CharP.cast_eq_zero_iff (U3K p) p ℓ).mp h0)).symm
      have hmaschke : ∀ W : Submodule (U3K p) (Fin 3 → U3K p), (∀ w ∈ W, y.1.1.mulVec w ∈ W) →
          ∃ W' : Submodule (U3K p) (Fin 3 → U3K p), (∀ w ∈ W', y.1.1.mulVec w ∈ W') ∧ IsCompl W W' := by
        intro W hW_inv
        obtain ⟨W1, hW1⟩ := Submodule.exists_isCompl W
        let π0 : (Fin 3 → U3K p) →ₗ[U3K p] (Fin 3 → U3K p) := W.subtype.comp (Submodule.linearProjOfIsCompl W W1 hW1)
        let π : (Fin 3 → U3K p) →ₗ[U3K p] (Fin 3 → U3K p) :=
          (ℓ : U3K p)⁻¹ • ∑ k : Fin ℓ, (Matrix.mulVecLin ((y ^ k.val).1.1)).comp (π0.comp (Matrix.mulVecLin ((y⁻¹ ^ k.val).1.1)))
        have hπ_img : ∀ v, π v ∈ W := fun v => by
          dsimp only [π]; rw [LinearMap.smul_apply, LinearMap.sum_apply]
          refine W.smul_mem _ (W.sum_mem fun k _ => ?_)
          have hpowW : ∀ n : ℕ, ∀ w ∈ W, (y ^ n).1.1.mulVec w ∈ W := fun n => by
            induction n with
            | zero => intro w hw; simpa using hw
            | succ n ih =>
              intro w hw
              rw [pow_succ', u3_su3_val_mul, ← Matrix.mulVec_mulVec]
              exact hW_inv _ (ih w hw)
          exact hpowW k.val _ (Submodule.linearProjOfIsCompl W W1 hW1 _).2
        have hπ_fix : ∀ w ∈ W, π w = w := fun w hw => by
          have hyinv_W : ∀ z ∈ W, (y⁻¹).1.1.mulVec z ∈ W := fun z hz => by
            have hinv_pow : y⁻¹ = y ^ (ℓ - 1) :=
              inv_eq_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hℓ.pos, ← hy_ord, pow_orderOf_eq_one])
            rw [hinv_pow]
            have hpowW : ∀ n : ℕ, ∀ u ∈ W, (y ^ n).1.1.mulVec u ∈ W := fun n => by
              induction n with
              | zero => intro u hu; simpa using hu
              | succ n ih =>
                intro u hu
                rw [pow_succ', u3_su3_val_mul, ← Matrix.mulVec_mulVec]
                exact hW_inv _ (ih u hu)
            exact hpowW (ℓ - 1) z hz
          have hterm : ∀ k : Fin ℓ, (Matrix.mulVecLin ((y ^ k.val).1.1)) (π0 ((Matrix.mulVecLin ((y⁻¹ ^ k.val).1.1)) w)) = w := fun k => by
            have hmem : (y⁻¹ ^ k.val).1.1.mulVec w ∈ W := by
              induction k.val with
              | zero => simpa using hw
              | succ n ih =>
                rw [pow_succ', u3_su3_val_mul, ← Matrix.mulVec_mulVec]
                exact hyinv_W _ ih
            have hπ0 : π0 ((y⁻¹ ^ k.val).1.1.mulVec w) = (y⁻¹ ^ k.val).1.1.mulVec w := by
              dsimp only [π0]; rw [LinearMap.comp_apply, Submodule.coe_subtype]
              exact congr_arg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hW1 ⟨_, hmem⟩)
            change (y ^ k.val).1.1.mulVec (π0 ((y⁻¹ ^ k.val).1.1.mulVec w)) = w
            rw [hπ0, Matrix.mulVec_mulVec]
            have h1 : (y ^ k.val).1.1 * (y⁻¹ ^ k.val).1.1 = 1 :=
              congr_arg (fun z : SU3 p 1 => z.1.1) (show y ^ k.val * y⁻¹ ^ k.val = 1 by rw [inv_pow, mul_inv_cancel])
            rw [h1, Matrix.one_mulVec]
          dsimp only [π]; rw [LinearMap.smul_apply, LinearMap.sum_apply]
          simp only [LinearMap.comp_apply]; simp_rw [hterm]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul (U3K p), smul_smul,
            inv_mul_cancel₀ hℓ_ne0, one_smul]
        have hπ_comm : ∀ v, π (y.1.1.mulVec v) = y.1.1.mulVec (π v) := fun v => by
          dsimp only [π]; simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
          rw [Matrix.mulVec_smul, Matrix.mulVec_sum]; congr 1
          let σ : Fin ℓ ≃ Fin ℓ :=
            have hσ_inj : Function.Injective (fun k : Fin ℓ => (⟨(k.val + 1) % ℓ, Nat.mod_lt _ hℓ.pos⟩ : Fin ℓ)) := by
              intro a b hab
              have hv : (a.val + 1) % ℓ = (b.val + 1) % ℓ := congr_arg Fin.val hab
              apply Fin.ext
              by_cases ha : a.val + 1 < ℓ <;> by_cases hb : b.val + 1 < ℓ
              · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
              · have hb0 : (b.val + 1) % ℓ = 0 := by rw [show b.val + 1 = ℓ by omega, Nat.mod_self]
                rw [Nat.mod_eq_of_lt ha, hb0] at hv; omega
              · have ha0 : (a.val + 1) % ℓ = 0 := by rw [show a.val + 1 = ℓ by omega, Nat.mod_self]
                rw [ha0, Nat.mod_eq_of_lt hb] at hv; omega
              · omega
            Equiv.ofBijective (fun k => ⟨(k.val + 1) % ℓ, Nat.mod_lt _ hℓ.pos⟩)
              ⟨hσ_inj, Finite.injective_iff_surjective.mp hσ_inj⟩
          refine (Fintype.sum_equiv σ _ _ fun k => ?_).symm
          change y.1.1.mulVec ((y ^ k.val).1.1.mulVec (π0 ((y⁻¹ ^ k.val).1.1.mulVec v))) =
            (y ^ ((k.val + 1) % ℓ)).1.1.mulVec (π0 ((y⁻¹ ^ ((k.val + 1) % ℓ)).1.1.mulVec (y.1.1.mulVec v)))
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          have hpow1 : y.1.1 * (y ^ k.val).1.1 = (y ^ ((k.val + 1) % ℓ)).1.1 := by
            have h1 : y * y ^ k.val = y ^ ((k.val + 1) % ℓ) := by
              rw [← pow_succ']
              by_cases hk : k.val + 1 < ℓ
              · rw [Nat.mod_eq_of_lt hk]
              · have hk_eq : k.val + 1 = ℓ := by omega
                rw [hk_eq, Nat.mod_self, pow_zero, ← hy_ord, pow_orderOf_eq_one]
            exact congr_arg (fun z : SU3 p 1 => z.1.1) h1
          have hpow2 : (y⁻¹ ^ ((k.val + 1) % ℓ)).1.1 * y.1.1 = (y⁻¹ ^ k.val).1.1 := by
            have h1 : y⁻¹ ^ ((k.val + 1) % ℓ) * y = y⁻¹ ^ k.val := by
              by_cases hk : k.val + 1 < ℓ
              · rw [Nat.mod_eq_of_lt hk, pow_succ, mul_assoc, inv_mul_cancel, mul_one (y⁻¹ ^ k.val)]
              · have hk_eq : k.val + 1 = ℓ := by omega
                rw [hk_eq, Nat.mod_self, pow_zero, one_mul, inv_pow]
                apply Eq.symm; apply inv_eq_of_mul_eq_one_left
                rw [← pow_succ', hk_eq, ← hy_ord, pow_orderOf_eq_one]
            exact congr_arg (fun z : SU3 p 1 => z.1.1) h1
          rw [hpow1, hpow2]
        refine ⟨LinearMap.ker π, fun w hw => by change π (y.1.1.mulVec w) = 0; rw [hπ_comm, hw, Matrix.mulVec_zero], ?_⟩
        constructor
        · rw [disjoint_iff, eq_bot_iff]; intro v ⟨hvW, hvK⟩
          have : π v = v := hπ_fix v hvW; rw [← this]; exact hvK
        · rw [codisjoint_iff, eq_top_iff]; intro v _
          have h1 : v = π v + (v - π v) := by abel
          rw [h1]; exact Submodule.add_mem_sup (hπ_img v) (by
            change π (v - π v) = 0; rw [map_sub, hπ_fix _ (hπ_img v), sub_self])
      -- From proper nonzero W0 (dim 1 or 2), obtain a 1-dim y-invariant line (either W0 itself or its Maschke complement)!
      have hex_line : ∃ v : Fin 3 → U3K p, v ≠ 0 ∧ ∃ lam : U3K p, y.1.1.mulVec v = lam • v := by
        have hW0_dim : Module.finrank (U3K p) W0 = 1 ∨ Module.finrank (U3K p) W0 = 2 := by
          have hpos : 0 < Module.finrank (U3K p) W0 := Nat.pos_of_ne_zero (fun h0 => hW0_bot (Submodule.finrank_eq_zero.mp h0))
          have hlt : Module.finrank (U3K p) W0 < 3 := by
            have hle := Submodule.finrank_le W0; rw [Module.finrank_fin_fun] at hle
            by_contra hge; exact hW0_top (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
          omega
        have hex_dim1 : ∃ L : Submodule (U3K p) (Fin 3 → U3K p), (∀ w ∈ L, y.1.1.mulVec w ∈ L) ∧ Module.finrank (U3K p) L = 1 := by
          rcases hW0_dim with h1 | h2
          · exact ⟨W0, hW0_inv, h1⟩
          · obtain ⟨W1, hW1_inv, hcomp⟩ := hmaschke W0 hW0_inv
            have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
            rw [Module.finrank_fin_fun] at hsum; exact ⟨W1, hW1_inv, by omega⟩
        rcases hex_dim1 with ⟨L, hL_inv, hL_dim⟩
        obtain ⟨v, hvL, hv_ne⟩ : ∃ v ∈ L, v ≠ 0 := by
          by_contra hall; push Not at hall
          have hb : L = ⊥ := eq_bot_iff.mpr hall; rw [hb, finrank_bot] at hL_dim; omega
        have hspan : Submodule.span (U3K p) {v} = L := Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)) (by rw [hL_dim, finrank_span_singleton hv_ne])
        rcases Submodule.mem_span_singleton.mp (hspan.symm ▸ hL_inv v hvL) with ⟨lam, hlam⟩
        exact ⟨v, hv_ne, lam, hlam.symm⟩
      -- Upgrade to a NON-ISOTROPIC eigenvector v0 (hform v0 v0 ≠ 0)!
      have hex_noniso : ∃ v0 : Fin 3 → U3K p, hform v0 v0 ≠ 0 ∧ ∃ lam : U3K p, y.1.1.mulVec v0 = lam • v0 := by
        obtain ⟨v, hv_ne, lam, hlam⟩ := hex_line
        by_cases hvv : hform v v ≠ 0
        · exact ⟨v, hvv, lam, hlam⟩
        · push Not at hvv
          -- v is isotropic; L := span {v} has dim 1, L^⊥ has dim 2 (containing L) and is y-invariant!
          -- By Maschke, L has a y-invariant complement W (dim 2); then L^⊥ ∩ W has dim 1, is y-invariant, and is NON-ISOTROPIC!
          let L := Submodule.span (U3K p) {v}
          have hL_inv : ∀ w ∈ L, y.1.1.mulVec w ∈ L := fun w hw => by
            rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
            rw [Matrix.mulVec_smul, hlam, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          obtain ⟨W, hW_inv, hcomp⟩ := hmaschke L hL_inv
          let Lperp : Submodule (U3K p) (Fin 3 → U3K p) :=
            { carrier := {z | hform z v = 0}
              add_mem' := fun {a b} ha hb => by change hform (a + b) v = 0; rw [hhform_add_left, ha, hb, add_zero]
              zero_mem' := by change hform 0 v = 0; simp [hform]
              smul_mem' := fun c {a} ha => by change hform (c • a) v = 0; rw [hhform_smul_left, ha, mul_zero] }
          have hLp_inv : ∀ z ∈ Lperp, y.1.1.mulVec z ∈ Lperp := fun z hz => by
            have hlam_ne : lam ≠ 0 := fun h0 => hv_ne (by
              have h1 : y.1.1.mulVec v = 0 := by rw [hlam, h0, zero_smul]
              have hinv : (y⁻¹).1.1 * y.1.1 = 1 := congr_arg (fun z : SU3 p 1 => z.1.1) (inv_mul_cancel y)
              calc v = ((y⁻¹).1.1 * y.1.1).mulVec v := by rw [hinv, Matrix.one_mulVec]
                _ = (y⁻¹).1.1.mulVec (y.1.1.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
                _ = 0 := by rw [h1, Matrix.mulVec_zero])
            change hform (y.1.1.mulVec z) v = 0
            have h1 : hform (y.1.1.mulVec z) (lam • v) = 0 := by rw [← hlam, hhform_pres y z v]; exact hz
            have h1' : hform (lam • v) (y.1.1.mulVec z) = 0 := by
              rw [hhform_symm, h1, map_zero]
            rw [hhform_smul_left] at h1'
            have h2 := (mul_eq_zero.mp h1').resolve_left hlam_ne
            rw [hhform_symm, h2, map_zero]
          have hLp_dim : Module.finrank (U3K p) Lperp = 2 := by
            let φ : (Fin 3 → U3K p) →ₗ[U3K p] U3K p :=
              { toFun := fun z => hform z v, map_add' := fun a b => hhform_add_left a b v,
                map_smul' := fun c a => hhform_smul_left c a v }
            have hsurj : LinearMap.range φ = ⊤ := by
              have hex : ∃ z, hform z v ≠ 0 := by
                by_contra hall; push Not at hall
                exact hv_ne (hhform_nondeg v fun z => by rw [hhform_symm, hall z, map_zero])
              rcases hex with ⟨z, hz⟩
              rw [eq_top_iff]; intro c _; exact ⟨(c / hform z v) • z, by change hform _ v = c; rw [hhform_smul_left]; field_simp [hz]⟩
            have hrn := LinearMap.finrank_range_add_finrank_ker φ
            rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
            change 1 + Module.finrank (U3K p) Lperp = 3 at hrn; omega
          have hW_dim : Module.finrank (U3K p) W = 2 := by
            have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
            rw [Module.finrank_fin_fun, finrank_span_singleton hv_ne] at hsum; omega
          have hI_dim : Module.finrank (U3K p) (Lperp ⊓ W : Submodule (U3K p) (Fin 3 → U3K p)) = 1 := by
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq Lperp W
            have hsup : Lperp ⊔ W = ⊤ := by
              have hL_le : L ≤ Lperp := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvv)
              exact eq_top_iff.mpr (hcomp.codisjoint.eq_top ▸ sup_le_sup_right hL_le W)
            rw [hsup, finrank_top, Module.finrank_fin_fun, hLp_dim, hW_dim] at h1; omega
          obtain ⟨v0, hv0I, hv0_ne⟩ : ∃ v0 ∈ (Lperp ⊓ W : Submodule (U3K p) (Fin 3 → U3K p)), v0 ≠ 0 := by
            by_contra hall; push Not at hall
            have hb : (Lperp ⊓ W : Submodule (U3K p) (Fin 3 → U3K p)) = ⊥ := eq_bot_iff.mpr hall
            rw [hb, finrank_bot] at hI_dim; omega
          have hI_span : Submodule.span (U3K p) {v0} = Lperp ⊓ W := Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv0I)) (by rw [hI_dim, finrank_span_singleton hv0_ne])
          have hv0_memI : y.1.1.mulVec v0 ∈ (Lperp ⊓ W : Submodule (U3K p) (Fin 3 → U3K p)) :=
            ⟨hLp_inv v0 hv0I.1, hW_inv v0 hv0I.2⟩
          rcases Submodule.mem_span_singleton.mp (by rw [hI_span]; exact hv0_memI) with ⟨μ, hμ⟩
          -- Check hform v0 v0 ≠ 0! Since v0 ∈ Lperp \ L, {v, v0} spans Lperp; if hform v0 v0 = 0, then v0 is orthogonal to ALL of Lperp,
          -- so v0 ∈ (Lperp)^⊥ = L (contradicting v0 ∈ W and L ⊓ W = ⊥)!
          have hv0_ni : hform v0 v0 ≠ 0 := fun h0 => by
            -- Lperp = span {v, v0}, and every w ∈ Lperp has hform v0 w = 0, so Lperp ≤ {z | hform z v0 = 0} (both dim 2 ⇒ equal)!
            -- Hence the linear functionals (· ↦ hform · v) and (· ↦ hform · v0) have the same kernel, so v0 = c • v ∈ L!
            have hvnL : v0 ∉ L := fun hL => hv0_ne ((Submodule.mem_bot (U3K p)).mp (by
              have hmem : v0 ∈ L ⊓ W := ⟨hL, hv0I.2⟩
              rwa [hcomp.disjoint.eq_bot] at hmem))
            let φ1 : (Fin 3 → U3K p) →ₗ[U3K p] U3K p :=
              { toFun := fun z => hform z v, map_add' := fun a b => hhform_add_left a b v, map_smul' := fun c a => hhform_smul_left c a v }
            let φ2 : (Fin 3 → U3K p) →ₗ[U3K p] U3K p :=
              { toFun := fun z => hform z v0, map_add' := fun a b => hhform_add_left a b v0, map_smul' := fun c a => hhform_smul_left c a v0 }
            have hLp_eq_span : Submodule.span (U3K p) ({v, v0} : Set (Fin 3 → U3K p)) = Lperp := by
              have hli : LinearIndependent (U3K p) ![v, v0] := by
                rw [Fintype.linearIndependent_iff]; intro c hc i
                have hsum : c 0 • v + c 1 • v0 = 0 := by simpa [Fin.sum_univ_two] using hc
                have hc1 : c 1 = 0 := by
                  by_contra h1ne; apply hvnL
                  have : v0 = (-(c 0) / c 1) • v := by
                    have h2 : c 1 • v0 = (-c 0) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
                    calc v0 = (c 1)⁻¹ • (c 1 • v0) := by rw [smul_smul, inv_mul_cancel₀ h1ne, one_smul]
                      _ = (c 1)⁻¹ • ((-c 0) • v) := by rw [h2]
                      _ = (-(c 0) / c 1) • v := by rw [smul_smul, div_eq_inv_mul]
                  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
                have hc0 : c 0 = 0 := by rw [hc1, zero_smul, add_zero] at hsum; exact (smul_eq_zero.mp hsum).resolve_right hv_ne
                fin_cases i <;> assumption
              exact Submodule.eq_of_le_of_finrank_eq
                (Submodule.span_le.mpr (by rintro z (rfl | rfl); exact hvv; exact hv0I.1))
                (by rw [show ({v, v0} : Set (Fin 3 → U3K p)) = Set.range ![v, v0] by ext z; simp [Fin.exists_fin_two]; tauto,
                  finrank_span_eq_card hli, Fintype.card_fin, hLp_dim])
            have hker_le : LinearMap.ker φ1 ≤ LinearMap.ker φ2 := fun z hz => by
              have hz' : z ∈ Submodule.span (U3K p) ({v, v0} : Set (Fin 3 → U3K p)) := by rw [hLp_eq_span]; exact hz
              rcases Submodule.mem_span_pair.mp hz' with ⟨c1, c2, hcz⟩
              rw [← hcz]
              change hform (c1 • v + c2 • v0) v0 = 0
              rw [hhform_add_left, hhform_smul_left, hhform_smul_left, h0, mul_zero, add_zero,
                hhform_symm, hv0I.1, map_zero, mul_zero]
            -- Pick z0 with φ1 z0 ≠ 0; then φ2 = (φ2 z0 / φ1 z0) • φ1, so hform z (v0 - σ(c) • v) = 0 for all z ⇒ v0 ∈ L!
            have hex_z : ∃ z0, φ1 z0 ≠ 0 := by
              by_contra hall; push Not at hall
              exact hv_ne (hhform_nondeg v fun z => by
                have hz0 : hform z v = 0 := hall z
                rw [hhform_symm, hz0, map_zero])
            obtain ⟨z0, hz0⟩ := hex_z
            let c := φ2 z0 / φ1 z0
            have hφ_eq : ∀ z, hform z v0 = c * hform z v := fun z => by
              have hmem : z - (φ1 z / φ1 z0) • z0 ∈ LinearMap.ker φ1 := by
                change φ1 (z - (φ1 z / φ1 z0) • z0) = 0
                rw [map_sub, map_smul, smul_eq_mul]; field_simp [hz0]; ring
              have h2 := hker_le hmem
              change φ2 (z - (φ1 z / φ1 z0) • z0) = 0 at h2
              rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
              change φ2 z = (φ2 z0 / φ1 z0) * φ1 z; rw [h2]; ring
            have hdiff : v0 - u3Sig p c • v = 0 := hhform_nondeg _ fun z => by
              rw [hhform_symm]
              have h1 : hform z (v0 - u3Sig p c • v) = 0 := by
                rw [show v0 - u3Sig p c • v = v0 + (-u3Sig p c) • v by simp [sub_eq_add_neg]]
                rw [hhform_symm (v0 + (-u3Sig p c) • v) z, hhform_add_left, hhform_smul_left, map_add, map_mul,
                  map_neg, u3Sig_sig, ← hhform_symm, ← hhform_symm, hφ_eq z]; ring
              rw [h1, map_zero]
            exact hvnL (by rw [sub_eq_zero.mp hdiff]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
          exact ⟨v0, hv0_ni, μ, hμ.symm⟩
      -- Now we have a NON-ISOTROPIC eigenvector v0 of y with eigenvalue lam (lam^ℓ = 1, lam^(p+1) = 1)!
      obtain ⟨v0, hv0_ni, lam, hlam⟩ := hex_noniso
      have hv0_ne : v0 ≠ 0 := fun h0 => hv0_ni (by rw [h0]; simp [hform])
      have hlam_norm : lam * u3Sig p lam = 1 := by
        have h1 := hhform_pres y v0 v0
        have h2 : hform (lam • v0) (lam • v0) = (lam * u3Sig p lam) * hform v0 v0 := by
          simp only [hform, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hlam, h2] at h1
        exact mul_right_cancel₀ hv0_ni (by simpa using h1)
      have hlam_pow_ℓ : lam ^ ℓ = 1 := by
        have hpow : ∀ k : ℕ, (y ^ k).1.1.mulVec v0 = lam ^ k • v0 := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', u3_su3_val_mul, ← Matrix.mulVec_mulVec, ih,
              Matrix.mulVec_smul, hlam, smul_smul, ← pow_succ]
        have h1 : lam ^ ℓ • v0 = v0 := by rw [← hpow ℓ, ← hy_ord, pow_orderOf_eq_one]; simp
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, h1, sub_self])).resolve_right hv0_ne)
      -- Now inspect the eigenspace Vlam := ker(y - lam • 1) (dim 1 or 2, since y is not scalar)!
      let Vlam : Submodule (U3K p) (Fin 3 → U3K p) := LinearMap.ker (Matrix.mulVecLin (y.1.1 - Matrix.scalar (Fin 3) lam))
      have hv0_Vlam : v0 ∈ Vlam := by
        change (y.1.1 - Matrix.scalar (Fin 3) lam).mulVec v0 = 0
        rw [Matrix.sub_mulVec, hlam, hscal_mulVec, sub_self]
      have hVlam_ne_top : Vlam ≠ ⊤ := fun ht => hy_ne1 (hno_scalar y lam (by
        ext i j; have hmem : Pi.single j (1 : U3K p) ∈ Vlam := ht.symm ▸ trivial
        change (y.1.1 - Matrix.scalar (Fin 3) lam).mulVec (Pi.single j 1) = 0 at hmem
        rw [Matrix.sub_mulVec, sub_eq_zero] at hmem
        have hi := congr_fun hmem i
        simpa [Matrix.mulVec_single, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.single_apply, Matrix.diagonal_apply] using hi))
      have hVlam_dim : Module.finrank (U3K p) Vlam = 1 ∨ Module.finrank (U3K p) Vlam = 2 := by
        have hpos : 0 < Module.finrank (U3K p) Vlam := Nat.pos_of_ne_zero (fun h0 => hv0_ne ((Submodule.mem_bot (U3K p)).mp ((Submodule.finrank_eq_zero.mp h0) ▸ hv0_Vlam)))
        have hlt : Module.finrank (U3K p) Vlam < 3 := by
          have hle := Submodule.finrank_le Vlam; rw [Module.finrank_fin_fun] at hle
          by_contra hge; exact hVlam_ne_top (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
        omega
      -- Helper: if ANY eigenspace V_μ of y has dim = 2, then ℓ = 2 (so r is odd) and Q embeds into GU_2(p), hence is cyclic!
      have hdim2_cyclic : ∀ (μ : U3K p),
          Module.finrank (U3K p) (LinearMap.ker (Matrix.mulVecLin (y.1.1 - Matrix.scalar (Fin 3) μ))) = 2 →
          IsCyclic Q := by
        intro μ hμ_dim
        let Vμ := LinearMap.ker (Matrix.mulVecLin (y.1.1 - Matrix.scalar (Fin 3) μ))
        -- Vμ is nondegenerate? Wait: if Vμ were degenerate, its radical L = Vμ ∩ Vμ^⊥ (dim 1) would be y-invariant,
        -- so Vμ^⊥ = L (dim 1). Yet K^3 = Vμ ⊕ W (dim W = 1, y-invariant, eigenvalue ν ≠ μ); pick 0 ≠ w ∈ W!
        -- Wait: if Vμ is nondegenerate, Vμ^⊥ has dim 1, eigenvalue μ⁻² ≠ μ!
        -- In fact Vμ IS ALWAYS NONDEGENERATE because W (y-invariant complement of Vμ, dim 1, eigenvalue ν ≠ μ)
        -- satisfies hform u w = 0 for all u ∈ Vμ, w ∈ W (wait: ⟨y u, y w⟩ = μ σ(ν) ⟨u, w⟩ = ⟨u, w⟩!
        -- Wait: could μ σ(ν) = 1 while μ ≠ ν? Yes if μ ≠ σ(μ)⁻¹!
        -- Let's check BOTH: if ∃ u ∈ Vμ with hform u u ≠ 0, then μ * σ(μ) = 1 ⇒ μ^(p+1) = 1!
        -- And if EVERY u ∈ Vμ has hform u u = 0, then Vμ is totally isotropic of dim 2, IMPOSSIBLE for a nondegenerate Hermitian form on K^3 (max Witt index is 1: dim(Vμ) + dim(Vμ^⊥) = 3 ⇒ if Vμ ≤ Vμ^⊥ then 2 + 2 ≤ 3, contradiction!!)!
        have hex_ni_μ : ∃ u ∈ Vμ, hform u u ≠ 0 := by
          by_contra hall; push Not at hall
          -- Polarization in char ≠ 2: hform u₁ u₂ = 0 for all u₁, u₂ ∈ Vμ!
          have horth : ∀ u₁ ∈ Vμ, ∀ u₂ ∈ Vμ, hform u₁ u₂ = 0 := fun u₁ h1 u₂ h2 => by
            -- Evaluate at u₁ + α • u₂ for α ∈ {1, i} (with σ i = -i)!
            obtain ⟨⟨i0, hi0_sq, hi0_sig⟩, _⟩ := u3_exists_i_and_norm_neg_one p a hp2 hp
            have hi0_ne : i0 ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero] at hi0_sq; exact zero_ne_one (by linear_combination -hi0_sq)
            have hadd2 := hall (u₁ + i0 • u₂) (Vμ.add_mem h1 (Vμ.smul_mem i0 h2))
            have h_exp : ∀ c : U3K p, hform (u₁ + c • u₂) (u₁ + c • u₂) =
                u3Sig p c * hform u₁ u₂ + c * hform u₂ u₁ := fun c => by
              have h00 : hform u₁ u₁ = 0 := hall u₁ h1
              have h11 : hform u₂ u₂ = 0 := hall u₂ h2
              simp only [hform, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul] at h00 h11 ⊢
              calc ∑ k : Fin 3, (u₁ k + c * u₂ k) * (u3Sig p (u₁ k) + u3Sig p c * u3Sig p (u₂ k))
                  = (∑ k : Fin 3, u₁ k * u3Sig p (u₁ k)) + u3Sig p c * (∑ k : Fin 3, u₁ k * u3Sig p (u₂ k)) +
                    c * (∑ k : Fin 3, u₂ k * u3Sig p (u₁ k)) + (c * u3Sig p c) * (∑ k : Fin 3, u₂ k * u3Sig p (u₂ k)) := by
                    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun k _ => by ring
                _ = u3Sig p c * (∑ k : Fin 3, u₁ k * u3Sig p (u₂ k)) + c * (∑ k : Fin 3, u₂ k * u3Sig p (u₁ k)) := by
                    rw [h00, h11, zero_add, mul_zero, add_zero]
            have he1 : hform u₁ u₂ + hform u₂ u₁ = 0 := by
              have := h_exp 1; rw [one_smul, map_one, one_mul, one_mul] at this; rw [← this]; exact hall _ (Vμ.add_mem h1 h2)
            have he2 : -i0 * hform u₁ u₂ + i0 * hform u₂ u₁ = 0 := by
              have := h_exp i0; rw [hi0_sig] at this; rw [← this]; exact hadd2
            have h2i : (2 * i0) * hform u₁ u₂ = 0 := by linear_combination i0 * he1 - he2
            exact (mul_eq_zero.mp h2i).resolve_left (mul_ne_zero h2ne hi0_ne)
          -- Contradiction: ker of (z ↦ (hform z b0, hform z b1)) has dim ≥ 3 - 2 = 1 and contains Vμ (dim 2),
          -- impossible since the map K^3 → (Vμ →ₗ K) is surjective (by nondegeneracy of hform) so dim(Vμ^⊥) = 3 - 2 = 1 < 2!
          let bV := Module.finBasis (U3K p) Vμ
          have hb_dim : Fintype.card (Fin (Module.finrank (U3K p) Vμ)) = 2 := by rw [Fintype.card_fin, hμ_dim]
          let e2 : Fin 2 ≃ Fin (Module.finrank (U3K p) Vμ) := Fin.castOrderIso hμ_dim.symm |>.toEquiv
          let φ : (Fin 3 → U3K p) →ₗ[U3K p] (Fin 2 → U3K p) :=
            { toFun := fun z i => hform z (bV (e2 i)).1
              map_add' := fun a b => funext fun i => hhform_add_left a b _
              map_smul' := fun c a => funext fun i => hhform_smul_left c a _ }
          have hV_le_ker : Vμ ≤ LinearMap.ker φ := fun z hz => funext fun i => horth z hz _ (bV (e2 i)).2
          have hker_dim : 2 ≤ Module.finrank (U3K p) (LinearMap.ker φ) :=
            le_trans (le_of_eq hμ_dim.symm) (Submodule.finrank_mono hV_le_ker)
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [Module.finrank_fin_fun] at hrn
          have hrange_lt : Module.finrank (U3K p) (LinearMap.range φ) < 2 := by omega
          -- Since range φ < K^2, ∃ (c0, c1) ≠ 0 with c0 * hform z (bV (e2 0)) + c1 * hform z (bV (e2 1)) = 0 for all z!
          have hrange_ne_top : LinearMap.range φ ≠ ⊤ := fun ht => by
            rw [ht, finrank_top, Module.finrank_fin_fun] at hrange_lt; omega
          -- So φ is not surjective, hence its dual is not injective, i.e., ∃ c : Fin 2 → U3K p, c ≠ 0 ∧ ∀ z, ∑ i, c i * φ z i = 0!
          obtain ⟨W_c, hW_c⟩ := Submodule.exists_isCompl (LinearMap.range φ)
          have hWc_ne : W_c ≠ ⊥ := fun hb => hrange_ne_top (by have := hW_c.codisjoint.eq_top; rwa [hb, sup_bot_eq] at this)
          obtain ⟨w0, hw0, hw0_ne⟩ : ∃ w0 ∈ W_c, w0 ≠ 0 := by by_contra h; push Not at h; exact hWc_ne (eq_bot_iff.mpr h)
          -- Actually simpler: linear functional ψ : (Fin 2 → U3K p) →ₗ[U3K p] U3K p vanishing on range φ and nonzero on w0!
          let ψ_sub : (Fin 2 → U3K p) →ₗ[U3K p] W_c := Submodule.linearProjOfIsCompl W_c (LinearMap.range φ) hW_c.symm
          obtain ⟨j0, hj0⟩ : ∃ j0 : Fin 2, w0 j0 ≠ 0 := by by_contra h; push Not at h; exact hw0_ne (funext h)
          let c0 : U3K p := (ψ_sub (Pi.single 0 1)).1 j0
          let c1 : U3K p := (ψ_sub (Pi.single 1 1)).1 j0
          have hc_ne : c0 ≠ 0 ∨ c1 ≠ 0 := by
            by_contra h0; push Not at h0
            have hw0_eq : w0 = w0 0 • Pi.single 0 1 + w0 1 • Pi.single 1 1 := by
              ext i; fin_cases i <;> simp
            have hval : (ψ_sub w0).1 j0 = 0 := by
              rw [hw0_eq, map_add, map_smul, map_smul]; change w0 0 * c0 + w0 1 * c1 = 0; rw [h0.1, h0.2]; ring
            have hfix : ψ_sub w0 = ⟨w0, hw0⟩ := Submodule.linearProjOfIsCompl_apply_left hW_c.symm ⟨w0, hw0⟩
            rw [hfix] at hval; exact hj0 hval
          have hall0 : ∀ z, hform z (u3Sig p c0 • (bV (e2 0)).1 + u3Sig p c1 • (bV (e2 1)).1) = 0 := fun z => by
            have hφz : ψ_sub (φ z) = 0 := Submodule.linearProjOfIsCompl_apply_right hW_c.symm ⟨φ z, ⟨z, rfl⟩⟩
            have hφ_eq : φ z = φ z 0 • Pi.single 0 1 + φ z 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
            have hval : (ψ_sub (φ z)).1 j0 = 0 := by rw [hφz]; rfl
            rw [hφ_eq, map_add, map_smul, map_smul] at hval
            change φ z 0 * c0 + φ z 1 * c1 = 0 at hval
            rw [hhform_symm, hhform_add_left, hhform_smul_left, hhform_smul_left, map_add, map_mul, map_mul,
              u3Sig_sig, u3Sig_sig, ← hhform_symm, ← hhform_symm]
            linear_combination hval
          have hlin0 : u3Sig p c0 • (bV (e2 0)).1 + u3Sig p c1 • (bV (e2 1)).1 = 0 :=
            hhform_nondeg _ fun z => by rw [hhform_symm, hall0 z, map_zero]
          have hlin_V : u3Sig p c0 • bV (e2 0) + u3Sig p c1 • bV (e2 1) = 0 := Subtype.ext hlin0
          have h0 := congr_arg (fun w => bV.repr w (e2 0)) hlin_V
          have h1 := congr_arg (fun w => bV.repr w (e2 1)) hlin_V
          simp only [map_add, map_smul, map_zero, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply,
            bV.repr_self, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (e2.injective.ne (by decide : (0 : Fin 2) ≠ 1)),
            Finsupp.single_eq_of_ne (e2.injective.ne (by decide : (1 : Fin 2) ≠ 0)),
            smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h0 h1
          exact hc_ne.elim (fun h => h ((u3Sig p).injective (h0.trans (map_zero _).symm)))
            (fun h => h ((u3Sig p).injective (h1.trans (map_zero _).symm)))
        -- From non-isotropic u ∈ Vμ, get μ * σ(μ) = 1, hence μ^(p+1) = 1!
        obtain ⟨u_ni, hu_Vμ, hu_ni⟩ := hex_ni_μ
        have hμ_norm : μ * u3Sig p μ = 1 := by
          have hyu : y.1.1.mulVec u_ni = μ • u_ni := by
            have h1 : (y.1.1 - Matrix.scalar (Fin 3) μ).mulVec u_ni = 0 := hu_Vμ
            rw [Matrix.sub_mulVec, hscal_mulVec, sub_eq_zero] at h1; exact h1
          have h1 := hhform_pres y u_ni u_ni
          have h2 : hform (μ • u_ni) (μ • u_ni) = (μ * u3Sig p μ) * hform u_ni u_ni := by
            simp only [hform, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hyu, h2] at h1; exact mul_right_cancel₀ hu_ni (by simpa using h1)
        have hμ_pow_ℓ : μ ^ ℓ = 1 := by
          have hyu : y.1.1.mulVec u_ni = μ • u_ni := by
            have h1 : (y.1.1 - Matrix.scalar (Fin 3) μ).mulVec u_ni = 0 := hu_Vμ
            rw [Matrix.sub_mulVec, hscal_mulVec, sub_eq_zero] at h1; exact h1
          have hpow : ∀ k : ℕ, (y ^ k).1.1.mulVec u_ni = μ ^ k • u_ni := fun k => by
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ', u3_su3_val_mul, ← Matrix.mulVec_mulVec, ih,
                Matrix.mulVec_smul, hyu, smul_smul, ← pow_succ]
          have hu_ne : u_ni ≠ 0 := fun h0 => hu_ni (by rw [h0]; simp [hform])
          have h1 : μ ^ ℓ • u_ni = u_ni := by rw [← hpow ℓ, ← hy_ord, pow_orderOf_eq_one]; simp
          exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, h1, sub_self])).resolve_right hu_ne)
        -- Also μ ≠ 1 (else det y = 1 forces the 3rd eigenvalue = 1, so y = 1 since y is semisimple of order ℓ ≠ p)!
        have hμ_ne1 : μ ≠ 1 := by
          intro h1; subst h1
          have hμ_dim' : Module.finrank (U3K p) Vμ = 2 := hμ_dim
          obtain ⟨W1, hW1_inv, hcomp⟩ := hmaschke Vμ (fun w hw => by
            have hyw : y.1.1.mulVec w = w := by
              have h' : (y.1.1 - Matrix.scalar (Fin 3) 1).mulVec w = 0 := hw
              rw [Matrix.sub_mulVec, hscal_mulVec, one_smul, sub_eq_zero] at h'; exact h'
            rwa [hyw])
          have hW1_dim : Module.finrank (U3K p) W1 = 1 := by
            have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
            have h3 : Module.finrank (U3K p) (Fin 3 → U3K p) = 3 := Module.finrank_fin_fun (U3K p)
            change Module.finrank (U3K p) Vμ + Module.finrank (U3K p) W1 = Module.finrank (U3K p) (Fin 3 → U3K p) at hsum
            rw [h3, hμ_dim'] at hsum; omega
          obtain ⟨w1, hw1, hw1_ne⟩ : ∃ w1 ∈ W1, w1 ≠ 0 := by
            by_contra h; push Not at h; have hb : W1 = ⊥ := eq_bot_iff.mpr h; rw [hb, finrank_bot] at hW1_dim; omega
          have hspan : Submodule.span (U3K p) {w1} = W1 := Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw1)) (by rw [hW1_dim, finrank_span_singleton hw1_ne])
          rcases Submodule.mem_span_singleton.mp (by rw [hspan]; exact hW1_inv w1 hw1) with ⟨ν, hν⟩
          -- det y = 1 * 1 * ν = 1 ⇒ ν = 1 ⇒ y = 1!
          let bV := Module.finBasis (U3K p) Vμ
          let bW := Module.finBasis (U3K p) W1
          let b := (bV.prod bW).map (Submodule.prodEquivOfIsCompl Vμ W1 hcomp)
          have hdet_y : LinearMap.det (Matrix.mulVecLin y.1.1) = ν := by
            rw [← LinearMap.det_toMatrix b]
            have hM : LinearMap.toMatrix b b (Matrix.mulVecLin y.1.1) =
                Matrix.diagonal (Sum.elim (fun _ => (1 : U3K p)) (fun _ => ν)) := by
              ext i j; rw [LinearMap.toMatrix_apply]
              cases j with
              | inl j1 =>
                have hbj : b (Sum.inl j1) = (bV j1).1 := by
                  dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                  simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]; exact add_zero _
                have hyb : y.1.1.mulVec (b (Sum.inl j1)) = b (Sum.inl j1) := by
                  rw [hbj]; have h' : (y.1.1 - Matrix.scalar (Fin 3) 1).mulVec (bV j1).1 = 0 := (bV j1).2
                  rw [Matrix.sub_mulVec, hscal_mulVec, one_smul, sub_eq_zero] at h'; exact h'
                change (b.repr (y.1.1.mulVec (b (Sum.inl j1)))) i = _
                rw [hyb, b.repr_self]
                cases i with
                | inl i1 =>
                  by_cases hij : i1 = j1
                  · subst hij; simp [Matrix.diagonal_apply, Finsupp.single_apply]
                  · simp [Matrix.diagonal_apply, Finsupp.single_apply, hij, Ne.symm hij]
                | inr i2 => simp [Matrix.diagonal_apply, Finsupp.single_apply]
              | inr j2 =>
                have hbj : b (Sum.inr j2) = (bW j2).1 := by
                  dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                  simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]; exact zero_add _
                have hyb : y.1.1.mulVec (b (Sum.inr j2)) = ν • b (Sum.inr j2) := by
                  rw [hbj]; rcases Submodule.mem_span_singleton.mp (by rw [hspan]; exact (bW j2).2) with ⟨c, hc⟩
                  rw [← hc, Matrix.mulVec_smul, ← hν, smul_smul, mul_comm c ν, ← smul_smul]
                change (b.repr (y.1.1.mulVec (b (Sum.inr j2)))) i = _
                rw [hyb, map_smul, b.repr_self]
                cases i with
                | inl i1 => simp [Matrix.diagonal_apply, Finsupp.single_apply]
                | inr i2 =>
                  by_cases hij : i2 = j2
                  · subst hij; simp [Matrix.diagonal_apply, Finsupp.single_apply]
                  · simp [Matrix.diagonal_apply, Finsupp.single_apply, hij, Ne.symm hij]
            rw [hM, Matrix.det_diagonal, Fintype.prod_sum_type]
            simp [Finset.prod_const, hW1_dim]
          have hν1 : ν = 1 := by
            have hdet1 : LinearMap.det (Matrix.mulVecLin y.1.1) = 1 := by
              change LinearMap.det (Matrix.toLin' y.1.1) = 1; rw [LinearMap.det_toLin']; exact y.1.2
            exact hdet_y.symm.trans hdet1
          have hy1 : y = 1 := Subtype.ext (Subtype.ext (by
            have hlin : Matrix.mulVecLin y.1.1 = LinearMap.id := b.ext fun idx => by
              cases idx with
              | inl j1 =>
                have hbj : b (Sum.inl j1) = (bV j1).1 := by
                  dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                  simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]; exact add_zero _
                rw [hbj]; have h' : (y.1.1 - Matrix.scalar (Fin 3) 1).mulVec (bV j1).1 = 0 := (bV j1).2
                rw [Matrix.sub_mulVec, hscal_mulVec, one_smul, sub_eq_zero] at h'; exact h'
              | inr j2 =>
                have hbj : b (Sum.inr j2) = (bW j2).1 := by
                  dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                  simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]; exact zero_add _
                rw [hbj]; rcases Submodule.mem_span_singleton.mp (by rw [hspan]; exact (bW j2).2) with ⟨c, hc⟩
                change y.1.1.mulVec _ = _; rw [← hc, Matrix.mulVec_smul, ← hν, hν1, one_smul]; rfl
            ext i j; have := congr_fun (LinearMap.congr_fun hlin (Pi.single j 1)) i
            simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply] using this))
          exact hy_ne1 hy1
        -- Since μ ≠ 1, μ^ℓ = 1, μ^(p+1) = 1, and p + 1 = 2^a, we MUST have ℓ = 2, hence r ≠ 2 (r is ODD)!
        have hℓ2 : ℓ = 2 := by
          haveI : Fact ℓ.Prime := ⟨hℓ⟩
          have hμ_ne0 : μ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hμ_norm; exact zero_ne_one hμ_norm
          let μu : (U3K p)ˣ := Units.mk0 μ hμ_ne0
          have hord_ℓ : orderOf μu = ℓ := orderOf_eq_prime (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hμ_pow_ℓ)) (fun h => hμ_ne1 (congr_arg Units.val h))
          have hdvd_2a : ℓ ∣ 2 ^ a := by
            rw [← hord_ℓ, ← hp]; exact orderOf_dvd_of_pow_eq_one (Units.ext (by
              rw [Units.val_pow_eq_pow_val, Units.val_one, pow_succ', ← u3Sig_apply]; exact hμ_norm))
          exact (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow hdvd_2a)
        have hr_odd : r ≠ 2 := hℓ2 ▸ hℓ_ne_r.symm
        have hμ_neg1 : μ = -1 := by
          rw [hℓ2] at hμ_pow_ℓ; exact (sq_eq_one_iff.mp hμ_pow_ℓ).resolve_left hμ_ne1
        -- Map Q →* GL(Fin 2, U3K p) via action on Vμ!
        have hVμ_inv : ∀ g : Q, ∀ w ∈ Vμ, g.1.1.1.1.mulVec w ∈ Vμ := fun g w hw => by
          have hgy : g.1.1.1.1 * y.1.1 = y.1.1 * g.1.1.1.1 :=
            (congr_arg (fun z : SU3 p 1 => z.1.1) (Subgroup.mem_centralizer_iff.mp (hCx_le_Cy g.1.2) y rfl)).symm
          have hcomm_s : (y.1.1 - Matrix.scalar (Fin 3) μ) * g.1.1.1.1 = g.1.1.1.1 * (y.1.1 - Matrix.scalar (Fin 3) μ) := by
            have hs : Matrix.scalar (Fin 3) μ * g.1.1.1.1 = g.1.1.1.1 * Matrix.scalar (Fin 3) μ := by
              ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
            rw [sub_mul, mul_sub, hgy, hs]
          change (y.1.1 - Matrix.scalar (Fin 3) μ).mulVec (g.1.1.1.1.mulVec w) = 0
          rw [Matrix.mulVec_mulVec, hcomm_s, ← Matrix.mulVec_mulVec]; change (y.1.1 - Matrix.scalar (Fin 3) μ).mulVec w = 0 at hw
          rw [hw, Matrix.mulVec_zero]
        -- Also Q preserves W1 := ker(y - 1) (dim 1, complementary to Vμ since μ = -1 ≠ 1)!
        let W1 := LinearMap.ker (Matrix.mulVecLin (y.1.1 - 1))
        have hcomp_Vμ : IsCompl Vμ W1 := by
          have hy2 : y.1.1 * y.1.1 = 1 := by
            have h1 := pow_orderOf_eq_one y; rw [hy_ord, hℓ2, sq] at h1
            exact congr_arg (fun z : SU3 p 1 => z.1.1) h1
          constructor
          · rw [disjoint_iff, eq_bot_iff]; intro v ⟨h1, h2⟩
            have hv1 : y.1.1.mulVec v = -v := by
              change (y.1.1 - Matrix.scalar (Fin 3) μ).mulVec v = 0 at h1
              rw [hμ_neg1, Matrix.sub_mulVec, hscal_mulVec, neg_one_smul, sub_eq_zero] at h1; exact h1
            have hv2 : y.1.1.mulVec v = v := by
              change (y.1.1 - 1).mulVec v = 0 at h2
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h2; exact h2
            have h2v : (2 : U3K p) • v = 0 := by
              ext k; have hk := congr_fun (hv2.symm.trans hv1) k
              change v k = -v k at hk
              simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; linear_combination hk
            exact (smul_eq_zero.mp h2v).resolve_left h2ne
          · rw [codisjoint_iff, eq_top_iff]; intro v _
            have h1 : (2 : U3K p)⁻¹ • (v - y.1.1.mulVec v) ∈ Vμ := by
              change (y.1.1 - Matrix.scalar (Fin 3) μ).mulVec _ = 0
              rw [hμ_neg1, Matrix.mulVec_smul, Matrix.sub_mulVec, hscal_mulVec, neg_one_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hy2, Matrix.one_mulVec]
              ext k; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]; ring
            have h2 : (2 : U3K p)⁻¹ • (v + y.1.1.mulVec v) ∈ W1 := by
              change (y.1.1 - 1).mulVec _ = 0
              rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, hy2, Matrix.one_mulVec]
              ext k; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul]; ring
            have hsum : v = (2 : U3K p)⁻¹ • (v - y.1.1.mulVec v) + (2 : U3K p)⁻¹ • (v + y.1.1.mulVec v) := by
              ext k; simp; field_simp [h2ne]; ring
            rw [hsum]; exact Submodule.add_mem_sup h1 h2
        have hW1_inv : ∀ g : Q, ∀ w ∈ W1, g.1.1.1.1.mulVec w ∈ W1 := fun g w hw => by
          have hgy : g.1.1.1.1 * y.1.1 = y.1.1 * g.1.1.1.1 :=
            (congr_arg (fun z : SU3 p 1 => z.1.1) (Subgroup.mem_centralizer_iff.mp (hCx_le_Cy g.1.2) y rfl)).symm
          have hcomm_sub : (y.1.1 - 1) * g.1.1.1.1 = g.1.1.1.1 * (y.1.1 - 1) := by
            rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hgy]
          change (y.1.1 - 1).mulVec (g.1.1.1.1.mulVec w) = 0
          rw [Matrix.mulVec_mulVec, hcomm_sub, ← Matrix.mulVec_mulVec]
          change (y.1.1 - 1).mulVec w = 0 at hw; rw [hw, Matrix.mulVec_zero]
        -- Build faithful homomorphism ρ2 : Q →* GL(Fin 2, U3K p) via restriction to Vμ!
        let bV := (Module.finBasis (U3K p) Vμ).reindex (Fin.castOrderIso hμ_dim).toEquiv
        let bW := Module.finBasis (U3K p) W1
        let b3 := (bV.prod bW).map (Submodule.prodEquivOfIsCompl Vμ W1 hcomp_Vμ)
        have hW1_dim : Module.finrank (U3K p) W1 = 1 := by
          have hsum := Submodule.finrank_add_eq_of_isCompl hcomp_Vμ
          have h3 : Module.finrank (U3K p) (Fin 3 → U3K p) = 3 := Module.finrank_fin_fun (U3K p)
          change Module.finrank (U3K p) Vμ + Module.finrank (U3K p) W1 = Module.finrank (U3K p) (Fin 3 → U3K p) at hsum
          rw [h3, hμ_dim] at hsum; omega
        let linG (g : Q) : Vμ →ₗ[U3K p] Vμ :=
          { toFun := fun w => ⟨g.1.1.1.1.mulVec w.1, hVμ_inv g w.1 w.2⟩
            map_add' := fun a b => Subtype.ext (by change g.1.1.1.1.mulVec (a.1 + b.1) = _; exact Matrix.mulVec_add _ _ _)
            map_smul' := fun c a => Subtype.ext (by change g.1.1.1.1.mulVec (c • a.1) = _; exact Matrix.mulVec_smul _ _ _) }
        have hlinG_one : linG 1 = LinearMap.id := LinearMap.ext fun w => Subtype.ext (Matrix.one_mulVec w.1)
        have hlinG_mul : ∀ g₁ g₂ : Q, linG (g₁ * g₂) = (linG g₁).comp (linG g₂) := fun g₁ g₂ =>
          LinearMap.ext fun w => Subtype.ext (by
            change (g₁.1.1.1.1 * g₂.1.1.1.1).mulVec w.1 = g₁.1.1.1.1.mulVec (g₂.1.1.1.1.mulVec w.1)
            exact (Matrix.mulVec_mulVec w.1 g₁.1.1.1.1 g₂.1.1.1.1).symm)
        let resMap : Q →* Matrix.GeneralLinearGroup (Fin 2) (U3K p) :=
          { toFun := fun g =>
              ⟨LinearMap.toMatrix bV bV (linG g), LinearMap.toMatrix bV bV (linG g⁻¹),
                by rw [← LinearMap.toMatrix_comp bV bV bV, ← hlinG_mul, mul_inv_cancel, hlinG_one, LinearMap.toMatrix_id bV],
                by rw [← LinearMap.toMatrix_comp bV bV bV, ← hlinG_mul, inv_mul_cancel, hlinG_one, LinearMap.toMatrix_id bV]⟩
            map_one' := Units.ext (by change LinearMap.toMatrix bV bV (linG 1) = 1; rw [hlinG_one, LinearMap.toMatrix_id bV])
            map_mul' := fun g₁ g₂ => Units.ext (by
              change LinearMap.toMatrix bV bV (linG (g₁ * g₂)) =
                LinearMap.toMatrix bV bV (linG g₁) * LinearMap.toMatrix bV bV (linG g₂)
              rw [hlinG_mul, LinearMap.toMatrix_comp bV bV bV]) }
        have hres_inj : Function.Injective resMap := by
          rw [injective_iff_map_eq_one]; intro g hg
          have hgV : ∀ w ∈ Vμ, g.1.1.1.1.mulVec w = w := fun w hw => by
            have hid : LinearMap.toMatrix bV bV (LinearMap.id : Vμ →ₗ[U3K p] Vμ) = 1 := LinearMap.toMatrix_id bV
            have h1 : LinearMap.toMatrix bV bV (linG g) = LinearMap.toMatrix bV bV (LinearMap.id : Vμ →ₗ[U3K p] Vμ) := by
              rw [hid]; exact congr_arg Units.val hg
            exact congr_arg Subtype.val (LinearMap.congr_fun ((LinearMap.toMatrix bV bV).injective h1) ⟨w, hw⟩)
          -- On W1 (dim 1), g scales by scalar ν; since det g = 1 * 1 * ν = 1, ν = 1, so g = 1!
          obtain ⟨w1, hw1, hw1_ne⟩ : ∃ w1 ∈ W1, w1 ≠ 0 := by
            by_contra h; push Not at h; have hb : W1 = ⊥ := eq_bot_iff.mpr h; rw [hb, finrank_bot] at hW1_dim; omega
          have hspanW : Submodule.span (U3K p) {w1} = W1 := Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw1)) (by rw [hW1_dim, finrank_span_singleton hw1_ne])
          rcases Submodule.mem_span_singleton.mp (by rw [hspanW]; exact hW1_inv g w1 hw1) with ⟨ν, hν⟩
          have hdet_g : LinearMap.det (Matrix.mulVecLin g.1.1.1.1) = ν := by
            rw [← LinearMap.det_toMatrix b3]
            have hM : LinearMap.toMatrix b3 b3 (Matrix.mulVecLin g.1.1.1.1) =
                Matrix.diagonal (Sum.elim (fun _ => (1 : U3K p)) (fun _ => ν)) := by
              ext i j; rw [LinearMap.toMatrix_apply]
              cases j with
              | inl j1 =>
                have hbj : b3 (Sum.inl j1) = (bV j1).1 := by
                  dsimp only [b3]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                  simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]; exact add_zero _
                change (b3.repr (g.1.1.1.1.mulVec (b3 (Sum.inl j1)))) i = _
                rw [hbj, hgV _ (bV j1).2, ← hbj, b3.repr_self]
                cases i with
                | inl i1 =>
                  by_cases hij : i1 = j1
                  · subst hij; simp [Matrix.diagonal_apply, Finsupp.single_apply]
                  · simp [Matrix.diagonal_apply, Finsupp.single_apply, hij, Ne.symm hij]
                | inr i2 => simp [Matrix.diagonal_apply, Finsupp.single_apply]
              | inr j2 =>
                have hbj : b3 (Sum.inr j2) = (bW j2).1 := by
                  dsimp only [b3]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                  simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]; exact zero_add _
                have hgw : g.1.1.1.1.mulVec (b3 (Sum.inr j2)) = ν • b3 (Sum.inr j2) := by
                  rw [hbj]; rcases Submodule.mem_span_singleton.mp (by rw [hspanW]; exact (bW j2).2) with ⟨c, hc⟩
                  rw [← hc, Matrix.mulVec_smul, ← hν, smul_smul, mul_comm c ν, ← smul_smul]
                change (b3.repr (g.1.1.1.1.mulVec (b3 (Sum.inr j2)))) i = _
                rw [hgw, map_smul, b3.repr_self]
                cases i with
                | inl i1 => simp [Matrix.diagonal_apply, Finsupp.single_apply]
                | inr i2 =>
                  by_cases hij : i2 = j2
                  · subst hij; simp [Matrix.diagonal_apply, Finsupp.single_apply]
                  · simp [Matrix.diagonal_apply, Finsupp.single_apply, hij, Ne.symm hij]
            rw [hM, Matrix.det_diagonal, Fintype.prod_sum_type]; simp [Finset.prod_const, hW1_dim]
          have hν1 : ν = 1 := by
            have hdet1 : LinearMap.det (Matrix.mulVecLin g.1.1.1.1) = 1 := by
              change LinearMap.det (Matrix.toLin' g.1.1.1.1) = 1; rw [LinearMap.det_toLin']; exact g.1.1.1.2
            exact hdet_g.symm.trans hdet1
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
          have hlin : Matrix.mulVecLin g.1.1.1.1 = LinearMap.id := b3.ext fun idx => by
            cases idx with
            | inl j1 =>
              have hbj : b3 (Sum.inl j1) = (bV j1).1 := by
                dsimp only [b3]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]; exact add_zero _
              rw [hbj]; exact hgV _ (bV j1).2
            | inr j2 =>
              have hbj : b3 (Sum.inr j2) = (bW j2).1 := by
                dsimp only [b3]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]; exact zero_add _
              rw [hbj]; rcases Submodule.mem_span_singleton.mp (by rw [hspanW]; exact (bW j2).2) with ⟨c, hc⟩
              change g.1.1.1.1.mulVec _ = _; rw [← hc, Matrix.mulVec_smul, ← hν, hν1, one_smul]; rfl
          ext i j; have := congr_fun (LinearMap.congr_fun hlin (Pi.single j 1)) i
          simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply] using this
        -- Now compose resMap with Matrix.ProjGenLinGroup.mk : GL_2(K) →* PGL_2(K)!
        -- Any g ∈ ker (mk ∘ resMap) acts on Vμ as a scalar c • I_2 with c * σ(c) = 1 (since u_ni ∈ Vμ has hform u_ni u_ni ≠ 0),
        -- so c^(p+1) = 1 (2-power order!), whereas g is an r-element with r ODD ⇒ c = 1 ⇒ resMap g = 1 ⇒ g = 1!
        let projMap : Q →* PGL(2, U3K p) := Matrix.ProjGenLinGroup.mk.comp resMap
        have hproj_inj : Function.Injective projMap := by
          rw [injective_iff_map_eq_one]; intro g hg
          have hcent : resMap g ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (U3K p)) :=
            (QuotientGroup.eq_one_iff (resMap g)).mp hg
          obtain ⟨c, hc⟩ := gl2_center_eq_scalar (resMap g) hcent
          -- Since resMap g = c • I_2, g acts on u_ni ∈ Vμ as c • u_ni, so c * σ(c) = 1 ⇒ c^(2^a) = 1!
          have hgu : g.1.1.1.1.mulVec u_ni = (c : U3K p) • u_ni := by
            have h1 : LinearMap.toMatrix bV bV (linG g) = Matrix.scalar (Fin 2) (c : U3K p) := congr_arg Units.val hc
            have h2 : LinearMap.toMatrix bV bV (linG g) = LinearMap.toMatrix bV bV ((c : U3K p) • LinearMap.id) := by
              rw [h1, map_smul, LinearMap.toMatrix_id bV]; ext i j
              by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
            exact congr_arg Subtype.val (LinearMap.congr_fun ((LinearMap.toMatrix bV bV).injective h2) ⟨u_ni, hu_Vμ⟩)
          have hc_norm : (c : U3K p) ^ (2 ^ a) = 1 := by
            have h1 := hhform_pres g.1.1 u_ni u_ni
            have h2 : hform ((c : U3K p) • u_ni) ((c : U3K p) • u_ni) = ((c : U3K p) * u3Sig p (c : U3K p)) * hform u_ni u_ni := by
              simp only [hform, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [hgu, h2] at h1
            have hn : (c : U3K p) * u3Sig p (c : U3K p) = 1 := mul_right_cancel₀ hu_ni (by simpa using h1)
            rwa [u3Sig_apply, ← pow_succ', hp] at hn
          have hc2a : c ^ (2 ^ a) = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hc_norm)
          obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow g
          have hcrk : c ^ (r ^ k) = 1 := by
            have h1 : resMap g ^ (r ^ k) = 1 := by rw [← map_pow, ← hk, pow_orderOf_eq_one, map_one]
            have hc_val : (resMap g).1 = Matrix.scalar (Fin 2) (c : U3K p) := congr_arg Units.val hc
            have hpow_scal : ∀ n : ℕ, (resMap g ^ n).1 = Matrix.scalar (Fin 2) ((c : U3K p) ^ n) := fun n => by
              induction n with
              | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
              | succ n ih =>
                rw [pow_succ, Units.val_mul, ih, hc_val, pow_succ]
                ext i j; fin_cases i <;> fin_cases j <;>
                  simp [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two]
            have h2 := congr_fun (congr_fun ((hpow_scal (r ^ k)).symm.trans (congr_arg Units.val h1)) 0) 0
            exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; simpa [Matrix.scalar_apply] using h2)
          have hcop : Nat.Coprime (r ^ k) (2 ^ a) := ((Nat.coprime_primes hr Nat.prime_two).mpr hr_odd).pow k a
          have hc1 : c = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hcrk) (orderOf_dvd_of_pow_eq_one hc2a)))
          exact hres_inj (by rw [hc, hc1, map_one, map_one])
        -- Now either r ≠ p (so Sylow r of PGL_2(U3K p) is cyclic by pgl2_centralizer_structure!),
        -- OR r = p (then |Q| ∣ p because Q ≤ GU_2(p) has Sylow p of order p: in fact |Q| ≤ p directly!).
        by_cases hrp : r = p
        · -- r = p: every nonidentity g ∈ Q is unipotent on Vμ, so all of Q fixes a 1-dim isotropic line in Vμ,
          -- and in a hyperbolic basis of Vμ, any unipotent preserving hform has the form [[1, t], [0, 1]] with t + σ(t) = 0 (order p)!
          subst hrp
          -- Embed Q into the additive group {t : U3K r // t + σ t = 0} (order r, hence cyclic!)!
          -- First check: Q is a finite r-group acting on the finite non-empty set of isotropic lines?
          -- Even easier: |Q| ∣ |GU_2(r)| = r * (r+1)^2 * (r-1), OR directly since Q embeds in GL(Vμ) as a r-group,
          -- Q fixes a nonzero vector u ∈ Vμ (by fixed-point theorem of an r-group on Vμ \ {0} of size r^4 - 1 ≡ -1 mod r)!
          -- Wait: if u is NON-ISOTROPIC (hform u u ≠ 0), then Q fixes u and preserves u^⊥ ∩ Vμ (dim 1), so Q acts by scalars on u^⊥ ∩ Vμ of r-power order dividing (r+1) = 2^a ⇒ Q = ⊥!
          -- If u is ISOTROPIC (hform u u = 0), pick w ∈ Vμ with hform u w = 1 and hform w w = 0:
          -- then every g ∈ Q has g u = u and g w = t • u + w with t + σ(t) = 0, giving an INJECTIVE homomorphism Q →* {t // t + σ t = 0} (card r, cyclic!)!
          by_cases hQ_triv : Subsingleton Q
          · exact inferInstance
          · -- Show Q fixes a nonzero vector u ∈ Vμ (standard orbit-stabilizer on Vμ \ {0}, size r^4 - 1 not div by r)!
            have hVμ_card : Nat.card Vμ = r ^ 4 := by
              rw [Nat.card_congr bV.equivFun.toEquiv, Nat.card_fun, Nat.card_fin, u3K_card r]; ring
            have hQ_fix : ∃ u : Vμ, u ≠ 0 ∧ ∀ g : Q, g.1.1.1.1.mulVec u.1 = u.1 := by
              -- Use MulAction Q Vμ via resMap; number of fixed points ≡ |Vμ| = r^4 ≡ 0 (mod r), and 0 is fixed, so ≥ r fixed points!
              letI : MulAction Q Vμ :=
                { smul := fun g u => ⟨g.1.1.1.1.mulVec u.1, hVμ_inv g u.1 u.2⟩
                  one_smul := fun u => Subtype.ext (Matrix.one_mulVec u.1)
                  mul_smul := fun g₁ g₂ u => Subtype.ext (by
                    change (g₁.1.1.1.1 * g₂.1.1.1.1).mulVec u.1 = g₁.1.1.1.1.mulVec (g₂.1.1.1.1.mulVec u.1)
                    exact (Matrix.mulVec_mulVec u.1 g₁.1.1.1.1 g₂.1.1.1.1).symm) }
              have h0_fix : (0 : Vμ) ∈ MulAction.fixedPoints Q Vμ := fun g =>
                Subtype.ext (by change g.1.1.1.1.mulVec 0 = 0; exact Matrix.mulVec_zero _)
              have hr_dvd_V : r ∣ Nat.card Vμ := by rw [hVμ_card]; exact dvd_pow_self r (by decide)
              obtain ⟨u, hu_fix, hu_ne⟩ := Q.isPGroup'.exists_fixed_point_of_prime_dvd_card_of_fixed_point Vμ hr_dvd_V h0_fix
              exact ⟨u, hu_ne.symm, fun g => congr_arg Subtype.val (hu_fix g)⟩
            obtain ⟨u, hu_ne, hu_fix⟩ := hQ_fix
            by_cases hu_iso : hform u.1 u.1 = 0
            · -- u is isotropic in Vμ! Pick w ∈ Vμ with hform w u.1 = 1!
              have hex_w : ∃ w ∈ Vμ, hform w u.1 = 1 := by
                -- Since Vμ is nondegenerate (u_ni ∈ Vμ has hform u_ni u_ni ≠ 0 and u_ni ∉ span{u}), ∃ w ∈ Vμ with hform w u ≠ 0!
                have hne : ∃ w ∈ Vμ, hform w u.1 ≠ 0 := by
                  by_contra hall; push Not at hall
                  -- If every w ∈ Vμ has hform w u = 0, then u ∈ Vμ^⊥ = W1 (contradicting Vμ ⊓ W1 = ⊥)!
                  -- Check: Vμ ⊥ W1 (since μ = -1, y fixes W1 and negates Vμ, so ⟨v, w⟩ = ⟨-v, w⟩ = -⟨v, w⟩ ⇒ ⟨v, w⟩ = 0)!
                  have horth_W1 : ∀ z ∈ W1, hform z u.1 = 0 := fun z hz => by
                    have h1 := hhform_pres y z u.1
                    have hyz : y.1.1.mulVec z = z := by
                      change (y.1.1 - 1).mulVec z = 0 at hz
                      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz; exact hz
                    have hyu : y.1.1.mulVec u.1 = -u.1 := by
                      have h' : (y.1.1 - Matrix.scalar (Fin 3) μ).mulVec u.1 = 0 := u.2
                      rw [hμ_neg1, Matrix.sub_mulVec, hscal_mulVec, neg_one_smul, sub_eq_zero] at h'; exact h'
                    rw [hyz, hyu, show -u.1 = (-1 : U3K r) • u.1 by simp, hhform_symm, hhform_smul_left, map_mul, map_neg, map_one,
                      ← hhform_symm] at h1
                    exact (mul_eq_zero.mp (by linear_combination -h1 : (2 : U3K r) * hform z u.1 = 0)).resolve_left h2ne
                  have hall_K3 : ∀ z : Fin 3 → U3K r, hform z u.1 = 0 := fun z => by
                    have hmem : z ∈ Vμ ⊔ W1 := hcomp_Vμ.codisjoint.eq_top.symm ▸ trivial
                    rcases Submodule.mem_sup.mp hmem with ⟨z1, hz1, z2, hz2, rfl⟩
                    rw [hhform_add_left, hall z1 hz1, horth_W1 z2 hz2, add_zero]
                  exact hu_ne (Subtype.ext (hhform_nondeg u.1 fun z => by rw [hhform_symm, hall_K3 z, map_zero]))
                rcases hne with ⟨w, hw, hwu⟩
                exact ⟨(hform w u.1)⁻¹ • w, Vμ.smul_mem _ hw, by rw [hhform_smul_left, inv_mul_cancel₀ hwu]⟩
              obtain ⟨w, hwV, hwu⟩ := hex_w
              -- Replace w by w' := w - (hform w w / 2) • u.1 so hform w' u = 1 AND hform w' w' = 0!
              let w' : Fin 3 → U3K r := w - (hform w w * 2⁻¹) • u.1
              have hw'V : w' ∈ Vμ := Vμ.sub_mem hwV (Vμ.smul_mem _ u.2)
              have hw'u : hform w' u.1 = 1 := by
                dsimp only [w']; rw [show w - (hform w w * 2⁻¹) • u.1 = w + (-(hform w w * 2⁻¹)) • u.1 by simp [sub_eq_add_neg],
                  hhform_add_left, hhform_smul_left, hu_iso, mul_zero, add_zero, hwu]
              have hw'w' : hform w' w' = 0 := by
                have hww_sig : u3Sig r (hform w w) = hform w w := (hhform_symm w w).symm
                have hsig2 : u3Sig r (2⁻¹ : U3K r) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
                have huw : hform u.1 w = 1 := by rw [hhform_symm, hwu, map_one]
                dsimp only [w']
                calc hform (w - (hform w w * 2⁻¹) • u.1) (w - (hform w w * 2⁻¹) • u.1)
                    = hform w w - u3Sig r (hform w w * 2⁻¹) * hform w u.1 - (hform w w * 2⁻¹) * hform u.1 w +
                      (hform w w * 2⁻¹) * u3Sig r (hform w w * 2⁻¹) * hform u.1 u.1 := by
                        simp only [hform, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
                          Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun k _ => by ring
                  _ = hform w w - hform w w * 2⁻¹ * 1 - hform w w * 2⁻¹ * 1 + 0 := by
                        rw [map_mul, hww_sig, hsig2, hwu, huw, hu_iso, mul_zero]
                  _ = 0 := by field_simp [h2ne]; ring
              -- Every g ∈ Q has g w' = w' + t(g) • u.1 with t(g) + σ(t(g)) = 0!
              -- And t : Q →* Multiplicative {t : U3K r // t + σ t = 0} is INJECTIVE, and target has prime card r ⇒ Q is cyclic!
              have hgw' : ∀ g : Q, ∃ t : U3K r, g.1.1.1.1.mulVec w' = w' + t • u.1 ∧ t + u3Sig r t = 0 := fun g => by
                -- Write Vμ = span {u.1, w'}!
                have hli : LinearIndependent (U3K r) ![u.1, w'] := by
                  rw [Fintype.linearIndependent_iff]; intro c hc i
                  have hsum : c 0 • u.1 + c 1 • w' = 0 := by simpa [Fin.sum_univ_two] using hc
                  have hc1 : c 1 = 0 := by
                    have := congr_arg (fun z => hform z u.1) hsum
                    rw [hhform_add_left, hhform_smul_left, hhform_smul_left, hu_iso, hw'u, mul_zero, zero_add, mul_one] at this
                    simpa [hform] using this
                  have hc0 : c 0 = 0 := by rw [hc1, zero_smul, add_zero] at hsum; exact (smul_eq_zero.mp hsum).resolve_right (fun h => hu_ne (Subtype.ext h))
                  fin_cases i <;> assumption
                have hspan : Submodule.span (U3K r) ({u.1, w'} : Set (Fin 3 → U3K r)) = Vμ :=
                  Submodule.eq_of_le_of_finrank_eq
                    (Submodule.span_le.mpr (by rintro z (rfl | rfl); exact u.2; exact hw'V))
                    (by
                      have hset : ({u.1, w'} : Set (Fin 3 → U3K r)) = Set.range ![u.1, w'] := by
                        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
                          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
                        exact ⟨fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
                          fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
                      rw [hset, finrank_span_eq_card hli, Fintype.card_fin, hμ_dim])
                rcases Submodule.mem_span_pair.mp (hspan.symm ▸ hVμ_inv g w' hw'V) with ⟨t, c, htc⟩
                have hc1 : c = 1 := by
                  have h1 := hhform_pres g.1.1 w' u.1
                  rw [hu_fix g, ← htc, hhform_add_left, hhform_smul_left, hhform_smul_left, hu_iso, hw'u, mul_zero, zero_add, mul_one] at h1
                  exact h1
                subst hc1; rw [one_smul, add_comm] at htc
                refine ⟨t, htc.symm, ?_⟩
                have h1 := hhform_pres g.1.1 w' w'
                rw [← htc, hw'w'] at h1
                have huw' : hform u.1 w' = 1 := by rw [hhform_symm, hw'u, map_one]
                have hexp : hform (w' + t • u.1) (w' + t • u.1) = u3Sig r t + t := by
                  simp only [hform, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul] at hw'w' hu_iso hw'u huw' ⊢
                  calc ∑ k : Fin 3, (w' k + t * u.1 k) * (u3Sig r (w' k) + u3Sig r t * u3Sig r (u.1 k))
                      = (∑ k : Fin 3, w' k * u3Sig r (w' k)) + u3Sig r t * (∑ k : Fin 3, w' k * u3Sig r (u.1 k)) +
                        t * (∑ k : Fin 3, u.1 k * u3Sig r (w' k)) + (t * u3Sig r t) * (∑ k : Fin 3, u.1 k * u3Sig r (u.1 k)) := by
                        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
                    _ = 0 + u3Sig r t * 1 + t * 1 + (t * u3Sig r t) * 0 := by rw [hw'w', hw'u, huw', hu_iso]
                    _ = u3Sig r t + t := by ring
                rw [hexp] at h1; linear_combination h1
              let Zadd : AddSubgroup (U3K r) :=
                { carrier := {t | t + u3Sig r t = 0}
                  zero_mem' := by simp
                  add_mem' := fun {a b} ha hb => by
                    change a + u3Sig r a = 0 at ha; change b + u3Sig r b = 0 at hb
                    change a + b + u3Sig r (a + b) = 0; rw [map_add]; linear_combination ha + hb
                  neg_mem' := fun {a} ha => by
                    change a + u3Sig r a = 0 at ha
                    change -a + u3Sig r (-a) = 0; rw [map_neg]; linear_combination -ha }
              let tHom : Q →* Multiplicative Zadd :=
                { toFun := fun g => Multiplicative.ofAdd ⟨(hgw' g).choose, (hgw' g).choose_spec.2⟩
                  map_one' := by
                    apply Multiplicative.toAdd.injective; apply Subtype.ext
                    have h1 := (hgw' 1).choose_spec.1
                    change (1 : Matrix _ _ _).mulVec w' = w' + (hgw' 1).choose • u.1 at h1
                    rw [Matrix.one_mulVec] at h1
                    have h0 : (hgw' 1).choose • u.1 = 0 := by
                      have := congr_arg (fun z => z - w') h1.symm; simpa using this
                    exact (smul_eq_zero.mp h0).resolve_right (fun h => hu_ne (Subtype.ext h))
                  map_mul' := fun g₁ g₂ => by
                    apply Multiplicative.toAdd.injective; apply Subtype.ext
                    have h12 := (hgw' (g₁ * g₂)).choose_spec.1
                    set t1 := (hgw' g₁).choose; set t2 := (hgw' g₂).choose
                    have h1 : g₁.1.1.1.1.mulVec w' = w' + t1 • u.1 := (hgw' g₁).choose_spec.1
                    have h2 : g₂.1.1.1.1.mulVec w' = w' + t2 • u.1 := (hgw' g₂).choose_spec.1
                    have hmul : (g₁ * g₂).1.1.1.1.mulVec w' = w' + (t1 + t2) • u.1 := by
                      change (g₁.1.1.1.1 * g₂.1.1.1.1).mulVec w' = _
                      rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_add, Matrix.mulVec_smul, h1, hu_fix g₁, add_smul, add_assoc]
                    have h0 : ((hgw' (g₁ * g₂)).choose - (t1 + t2)) • u.1 = 0 := by
                      rw [sub_smul]
                      have := congr_arg (fun z => z - w') (h12.symm.trans hmul)
                      simp only [add_sub_cancel_left] at this; rw [this, sub_self]
                    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right (fun h => hu_ne (Subtype.ext h))) }
              have ht_inj : Function.Injective tHom := by
                rw [injective_iff_map_eq_one]; intro g hg
                have ht0 : (hgw' g).choose = 0 := congr_arg Subtype.val (Multiplicative.ofAdd.injective hg)
                have hgw_fix : g.1.1.1.1.mulVec w' = w' := by rw [(hgw' g).choose_spec.1, ht0, zero_smul, add_zero]
                -- g fixes BOTH u.1 and w' (which span Vμ!), so resMap g = 1 ⇒ g = 1!
                have hli : LinearIndependent (U3K r) ![u.1, w'] := by
                  rw [Fintype.linearIndependent_iff]; intro c hc i
                  have hsum : c 0 • u.1 + c 1 • w' = 0 := by simpa [Fin.sum_univ_two] using hc
                  have hc1 : c 1 = 0 := by
                    have := congr_arg (fun z => hform z u.1) hsum
                    rw [hhform_add_left, hhform_smul_left, hhform_smul_left, hu_iso, hw'u, mul_zero, zero_add, mul_one] at this
                    simpa [hform] using this
                  have hc0 : c 0 = 0 := by rw [hc1, zero_smul, add_zero] at hsum; exact (smul_eq_zero.mp hsum).resolve_right (fun h => hu_ne (Subtype.ext h))
                  fin_cases i <;> assumption
                have hspan : Submodule.span (U3K r) ({u.1, w'} : Set (Fin 3 → U3K r)) = Vμ :=
                  Submodule.eq_of_le_of_finrank_eq
                    (Submodule.span_le.mpr (by rintro z (rfl | rfl); exact u.2; exact hw'V))
                    (by
                      have hset : ({u.1, w'} : Set (Fin 3 → U3K r)) = Set.range ![u.1, w'] := by
                        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
                          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
                        exact ⟨fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
                          fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
                      rw [hset, finrank_span_eq_card hli, Fintype.card_fin, hμ_dim])
                apply hres_inj; rw [map_one]; apply Units.ext
                change LinearMap.toMatrix bV bV _ = 1
                rw [← LinearMap.toMatrix_id bV]; congr 1; apply LinearMap.ext; intro z; apply Subtype.ext
                have hz_mem : z.1 ∈ Submodule.span (U3K r) {u.1, w'} := by rw [hspan]; exact z.2
                rcases Submodule.mem_span_pair.mp hz_mem with ⟨c1, c2, hzc⟩
                change g.1.1.1.1.mulVec z.1 = z.1
                rw [← hzc, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu_fix g, hgw_fix]
              -- Nat.card (Multiplicative Zadd) = r (prime!), hence cyclic!
              have hZadd_card : Nat.card (Multiplicative Zadd) = r := by
                have hP := u3P_card r hp2
                -- Reuse the exact card = r computation: Zadd has size r (since {t | t + t^r = 0} has size ≤ r and contains i0 * 𝔽_r of size r)!
                obtain ⟨⟨i0, hi0_sq, hi0_sig⟩, _⟩ := u3_exists_i_and_norm_neg_one r a hp2 hp
                have hi0_ne : i0 ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero] at hi0_sq; exact zero_ne_one (by linear_combination -hi0_sq)
                let _ : Fintype (U3K r) := Fintype.ofFinite _
                have hcard_le : Nat.card Zadd ≤ r := by
                  have hpoly_ne : (Polynomial.X ^ r + Polynomial.X : Polynomial (U3K r)) ≠ 0 := by
                    intro h0; have h1 := congr_arg (fun f : Polynomial (U3K r) => f.coeff 1) h0
                    have hr_gt1 : 1 < r := hp_prime.one_lt
                    simp [Polynomial.coeff_X_pow, hr_gt1.ne] at h1
                  have hsub : Finset.univ.filter (fun z : U3K r => z + u3Sig r z = 0) ⊆
                      (Polynomial.X ^ r + Polynomial.X : Polynomial (U3K r)).roots.toFinset := by
                    intro z hz; rw [Finset.mem_filter] at hz
                    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
                    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
                    rw [u3Sig_apply] at hz; linear_combination hz.2
                  have hcard_f : Nat.card Zadd = (Finset.univ.filter (fun z : U3K r => z + u3Sig r z = 0)).card := by
                    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
                  rw [hcard_f]
                  refine (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_))
                  have hr_gt1 : 1 < r := hp_prime.one_lt
                  have hdeg : (Polynomial.X ^ r + Polynomial.X : Polynomial (U3K r)).natDegree = r := by
                    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
                    · exact Polynomial.natDegree_X_pow r
                    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hr_gt1
                  exact le_of_eq hdeg
                have hcard_ge : r ≤ Nat.card Zadd := by
                  let embF : ZMod r → Zadd := fun c =>
                    ⟨algebraMap (ZMod r) (U3K r) c * i0, by
                      change algebraMap (ZMod r) (U3K r) c * i0 + u3Sig r (algebraMap (ZMod r) (U3K r) c * i0) = 0
                      rw [map_mul, hi0_sig, u3Sig_apply, ← map_pow, ZMod.pow_card]; ring⟩
                  have hembF_inj : Function.Injective embF := fun c₁ c₂ h => by
                    have h1 : algebraMap (ZMod r) (U3K r) c₁ * i0 = algebraMap (ZMod r) (U3K r) c₂ * i0 := congr_arg Subtype.val h
                    exact RingHom.injective _ (mul_right_cancel₀ hi0_ne h1)
                  have := Nat.card_le_card_of_injective embF hembF_inj
                  rwa [Nat.card_zmod] at this
                rw [Nat.card_congr Multiplicative.toAdd]; omega
              exact isCyclic_of_injective_hom_u (isCyclic_of_prime_card hZadd_card) tHom ht_inj
            · -- u is NON-ISOTROPIC in Vμ! Then Q fixes u and preserves L2 := u^⊥ ∩ Vμ (dim 1),
              -- so Q embeds into (U3K r)ˣ of order r^2 - 1 (coprime to r!), hence Q = ⊥ (cyclic)!
              let L2 : Submodule (U3K r) (Fin 3 → U3K r) :=
                { carrier := {w | w ∈ Vμ ∧ hform w u.1 = 0}
                  add_mem' := fun {a b} ha hb => ⟨Vμ.add_mem ha.1 hb.1, by rw [hhform_add_left, ha.2, hb.2, add_zero]⟩
                  zero_mem' := ⟨Vμ.zero_mem, by simp [hform]⟩
                  smul_mem' := fun c {a} ha => ⟨Vμ.smul_mem c ha.1, by rw [hhform_smul_left, ha.2, mul_zero]⟩ }
              have hL2_inv : ∀ g : Q, ∀ w ∈ L2, g.1.1.1.1.mulVec w ∈ L2 := fun g w hw =>
                ⟨hVμ_inv g w hw.1, by rw [← hu_fix g, hhform_pres g.1.1 w u.1]; exact hw.2⟩
              have hL2_dim : Module.finrank (U3K r) L2 = 1 := by
                let φu : Vμ →ₗ[U3K r] U3K r :=
                  { toFun := fun z => hform z.1 u.1
                    map_add' := fun a b => hhform_add_left a.1 b.1 u.1
                    map_smul' := fun c a => hhform_smul_left c a.1 u.1 }
                have hsurj : LinearMap.range φu = ⊤ := by
                  rw [eq_top_iff]; intro c _
                  exact ⟨(c / hform u.1 u.1) • u, by change hform ((c / hform u.1 u.1) • u.1) u.1 = c; rw [hhform_smul_left]; field_simp [hu_iso]⟩
                have hrn := LinearMap.finrank_range_add_finrank_ker φu
                rw [hsurj, finrank_top, Module.finrank_self, hμ_dim] at hrn
                let eKer : LinearMap.ker φu ≃ₗ[U3K r] L2 :=
                  { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
                    invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl
                    map_add' := fun _ _ => rfl
                    map_smul' := fun _ _ => rfl }
                rw [← LinearEquiv.finrank_eq eKer]; omega
              obtain ⟨w2, hw2, hw2_ne⟩ : ∃ w2 ∈ L2, w2 ≠ 0 := by
                by_contra h; push Not at h; have hb : L2 = ⊥ := eq_bot_iff.mpr h; rw [hb, finrank_bot] at hL2_dim; omega
              have hL2_span : Submodule.span (U3K r) {w2} = L2 := Submodule.eq_of_le_of_finrank_eq
                (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw2)) (by rw [hL2_dim, finrank_span_singleton hw2_ne])
              have hgw2 : ∀ g : Q, ∃ c : (U3K r)ˣ, g.1.1.1.1.mulVec w2 = (c : U3K r) • w2 := fun g => by
                rcases Submodule.mem_span_singleton.mp (hL2_span.symm ▸ hL2_inv g w2 hw2) with ⟨c, hc⟩
                have hc_ne : c ≠ 0 := fun h0 => hw2_ne (by
                  have hinv : (g.1.1⁻¹).1.1 * g.1.1.1.1 = 1 :=
                    congr_arg (fun z : SU3 r 1 => z.1.1) (inv_mul_cancel g.1.1)
                  calc w2 = ((g.1.1⁻¹).1.1 * g.1.1.1.1).mulVec w2 := by rw [hinv, Matrix.one_mulVec]
                    _ = (g.1.1⁻¹).1.1.mulVec (g.1.1.1.1.mulVec w2) := (Matrix.mulVec_mulVec _ _ _).symm
                    _ = (g.1.1⁻¹).1.1.mulVec 0 := by rw [← hc, h0, zero_smul]
                    _ = 0 := Matrix.mulVec_zero _)
                exact ⟨Units.mk0 c hc_ne, hc.symm⟩
              let cHom : Q →* (U3K r)ˣ :=
                { toFun := fun g => (hgw2 g).choose
                  map_one' := Units.ext (by
                    have h1 := (hgw2 1).choose_spec
                    change (1 : Matrix _ _ _).mulVec w2 = _ at h1; rw [Matrix.one_mulVec] at h1
                    have h0 : (((hgw2 1).choose : U3K r) - 1) • w2 = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
                    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hw2_ne))
                  map_mul' := fun g₁ g₂ => Units.ext (by
                    have h12 := (hgw2 (g₁ * g₂)).choose_spec
                    set c1 := (hgw2 g₁).choose; set c2 := (hgw2 g₂).choose
                    have h1 : g₁.1.1.1.1.mulVec w2 = (c1 : U3K r) • w2 := (hgw2 g₁).choose_spec
                    have h2 : g₂.1.1.1.1.mulVec w2 = (c2 : U3K r) • w2 := (hgw2 g₂).choose_spec
                    have hmul : (g₁ * g₂).1.1.1.1.mulVec w2 = ((c1 : U3K r) * (c2 : U3K r)) • w2 := by
                      change (g₁.1.1.1.1 * g₂.1.1.1.1).mulVec w2 = _
                      rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, h1, smul_smul, mul_comm (c2 : U3K r) (c1 : U3K r)]
                    have h0 : (((hgw2 (g₁ * g₂)).choose : U3K r) - ((c1 : U3K r) * (c2 : U3K r))) • w2 = 0 := by
                      rw [sub_smul, ← h12, ← hmul, sub_self]
                    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hw2_ne)) }
              have hc_inj : Function.Injective cHom := by
                rw [injective_iff_map_eq_one]; intro g hg
                have hgw2_fix : g.1.1.1.1.mulVec w2 = w2 := by
                  have h1 := (hgw2 g).choose_spec
                  have hc1 : ((hgw2 g).choose : U3K r) = 1 := congr_arg Units.val hg
                  rw [hc1, one_smul] at h1; exact h1
                have hVμ_fix : ∀ z ∈ Vμ, g.1.1.1.1.mulVec z = z := fun z hz => by
                  let c := hform z u.1 / hform u.1 u.1
                  have hz2 : z - c • u.1 ∈ L2 := ⟨Vμ.sub_mem hz (Vμ.smul_mem c u.2), by
                    rw [show z - c • u.1 = z + (-c) • u.1 by simp [sub_eq_add_neg], hhform_add_left, hhform_smul_left]
                    dsimp only [c]; field_simp [hu_iso]; ring⟩
                  rcases Submodule.mem_span_singleton.mp (hL2_span.symm ▸ hz2) with ⟨d, hd⟩
                  have hz_eq : z = c • u.1 + d • w2 := by rw [hd]; abel
                  rw [hz_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu_fix g, hgw2_fix]
                apply hres_inj; rw [map_one]; apply Units.ext
                change LinearMap.toMatrix bV bV _ = 1
                rw [← LinearMap.toMatrix_id bV]; congr 1; apply LinearMap.ext; intro z; apply Subtype.ext
                exact hVμ_fix z.1 z.2
              exact isCyclic_of_injective_hom_u inferInstance cHom hc_inj
        · -- r ≠ p (and r ≠ 2): PGL(2, U3K p) has cyclic Sylow r-subgroup by pgl2_centralizer_structure!
          have hodd_PGL := (pgl2_centralizer_structure (U3K p) p).2 r hr hr_odd hrp
          have himg_r : IsPGroup r projMap.range := Q.isPGroup'.of_surjective projMap.rangeRestrict projMap.rangeRestrict_surjective
          obtain ⟨P_r, hP_r⟩ := himg_r.exists_le_sylow
          have hP_r_cyc : IsCyclic P_r := hodd_PGL P_r
          let emb2 : Q →* P_r :=
            { toFun := fun g => ⟨projMap g, hP_r ⟨g, rfl⟩⟩
              map_one' := Subtype.ext (map_one projMap)
              map_mul' := fun _ _ => Subtype.ext (map_mul projMap _ _) }
          exact isCyclic_of_injective_hom_u hP_r_cyc emb2 fun a b h => hproj_inj (congr_arg Subtype.val h)
      -- Back to hVlam_dim : dim Vlam = 1 ∨ dim Vlam = 2!
      rcases hVlam_dim with hdim1 | hdim2
      · -- dim Vlam = 1: K^3 = Vlam ⊕ W2 where Vlam = span {v0} (non-isotropic), W2 = Vlam^⊥ (dim 2), BOTH Q- and y-invariant!
        have hVlam_span : Submodule.span (U3K p) {v0} = Vlam := Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv0_Vlam))
          (by rw [hdim1, finrank_span_singleton hv0_ne])
        let W2 : Submodule (U3K p) (Fin 3 → U3K p) :=
          { carrier := {w | hform w v0 = 0}
            add_mem' := fun {a b} ha hb => by change hform (a + b) v0 = 0; rw [hhform_add_left, ha, hb, add_zero]
            zero_mem' := by change hform 0 v0 = 0; simp [hform]
            smul_mem' := fun c {a} ha => by change hform (c • a) v0 = 0; rw [hhform_smul_left, ha, mul_zero] }
        have hcomp_Vlam : IsCompl Vlam W2 := by
          constructor
          · rw [disjoint_iff, eq_bot_iff]; intro z ⟨hz1, hz2⟩
            rcases Submodule.mem_span_singleton.mp (hVlam_span.symm ▸ hz1) with ⟨c, rfl⟩
            change hform (c • v0) v0 = 0 at hz2; rw [hhform_smul_left] at hz2
            rw [(mul_eq_zero.mp hz2).resolve_right hv0_ni, zero_smul]; exact Submodule.zero_mem ⊥
          · rw [codisjoint_iff, eq_top_iff]; intro z _
            let c := hform z v0 / hform v0 v0
            have hz1 : c • v0 ∈ Vlam := Vlam.smul_mem c hv0_Vlam
            have hz2 : z - c • v0 ∈ W2 := by
              change hform (z - c • v0) v0 = 0
              rw [show z - c • v0 = z + (-c) • v0 by simp [sub_eq_add_neg], hhform_add_left, hhform_smul_left]
              dsimp only [c]; field_simp [hv0_ni]; ring
            have hsum : z = c • v0 + (z - c • v0) := by abel
            rw [hsum]; exact Submodule.add_mem_sup hz1 hz2
        have hW2_dim : Module.finrank (U3K p) W2 = 2 := by
          have hsum := Submodule.finrank_add_eq_of_isCompl hcomp_Vlam
          rw [Module.finrank_fin_fun, hdim1] at hsum; omega
        have hVlam_inv_Q : ∀ g : Q, ∀ w ∈ Vlam, g.1.1.1.1.mulVec w ∈ Vlam := fun g w hw => by
          have hgy : g.1.1.1.1 * y.1.1 = y.1.1 * g.1.1.1.1 :=
            (congr_arg (fun z : SU3 p 1 => z.1.1) (Subgroup.mem_centralizer_iff.mp (hCx_le_Cy g.1.2) y rfl)).symm
          have hcomm_s : (y.1.1 - Matrix.scalar (Fin 3) lam) * g.1.1.1.1 = g.1.1.1.1 * (y.1.1 - Matrix.scalar (Fin 3) lam) := by
            have hs : Matrix.scalar (Fin 3) lam * g.1.1.1.1 = g.1.1.1.1 * Matrix.scalar (Fin 3) lam := by
              ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
            rw [sub_mul, mul_sub, hgy, hs]
          change (y.1.1 - Matrix.scalar (Fin 3) lam).mulVec (g.1.1.1.1.mulVec w) = 0
          rw [Matrix.mulVec_mulVec, hcomm_s, ← Matrix.mulVec_mulVec]; change (y.1.1 - Matrix.scalar (Fin 3) lam).mulVec w = 0 at hw
          rw [hw, Matrix.mulVec_zero]
        have hlam_ne0 : lam ≠ 0 := fun h0 => by rw [h0, zero_mul] at hlam_norm; exact zero_ne_one hlam_norm
        have hW2_inv_y : ∀ w ∈ W2, y.1.1.mulVec w ∈ W2 := fun w hw => by
          change hform (y.1.1.mulVec w) v0 = 0
          have h1 : hform (y.1.1.mulVec w) (lam • v0) = 0 := by rw [← hlam, hhform_pres y w v0]; exact hw
          rw [hhform_symm, hhform_smul_left] at h1
          have h1' : lam * hform v0 (y.1.1.mulVec w) = 0 := (u3Sig p).injective (h1.trans (map_zero _).symm)
          have h2 := (mul_eq_zero.mp h1').resolve_left hlam_ne0
          rw [hhform_symm, h2, map_zero]
        have hW2_inv_Q : ∀ g : Q, ∀ w ∈ W2, g.1.1.1.1.mulVec w ∈ W2 := fun g w hw => by
          rcases Submodule.mem_span_singleton.mp (hVlam_span.symm ▸ hVlam_inv_Q g v0 hv0_Vlam) with ⟨c, hc⟩
          have hc_ne : c ≠ 0 := fun h0 => hv0_ne (by
            have hinv : (g.1.1⁻¹).1.1 * g.1.1.1.1 = 1 :=
              congr_arg (fun z : SU3 p 1 => z.1.1) (inv_mul_cancel g.1.1)
            calc v0 = ((g.1.1⁻¹).1.1 * g.1.1.1.1).mulVec v0 := by rw [hinv, Matrix.one_mulVec]
              _ = (g.1.1⁻¹).1.1.mulVec (g.1.1.1.1.mulVec v0) := (Matrix.mulVec_mulVec _ _ _).symm
              _ = (g.1.1⁻¹).1.1.mulVec 0 := by rw [← hc, h0, zero_smul]
              _ = 0 := Matrix.mulVec_zero _)
          change hform (g.1.1.1.1.mulVec w) v0 = 0
          have h1 : hform (g.1.1.1.1.mulVec w) (c • v0) = 0 := by rw [hc, hhform_pres g.1.1 w v0]; exact hw
          rw [hhform_symm, hhform_smul_left] at h1
          have h1' : c * hform v0 (g.1.1.1.1.mulVec w) = 0 := (u3Sig p).injective (h1.trans (map_zero _).symm)
          have h2 := (mul_eq_zero.mp h1').resolve_left hc_ne
          rw [hhform_symm, h2, map_zero]
        -- Helper: g ∈ Q acting as 1 on W2 must equal 1 (since det g = 1 forces its scalar on Vlam = 1)!
        have hresW2_inj : ∀ g : Q, (∀ w ∈ W2, g.1.1.1.1.mulVec w = w) → g = 1 := fun g hgW2 => by
          rcases Submodule.mem_span_singleton.mp (hVlam_span.symm ▸ hVlam_inv_Q g v0 hv0_Vlam) with ⟨c, hc⟩
          let bV := Module.finBasis (U3K p) Vlam
          let bW := Module.finBasis (U3K p) W2
          let b3 := (bV.prod bW).map (Submodule.prodEquivOfIsCompl Vlam W2 hcomp_Vlam)
          have hdet_g : LinearMap.det (Matrix.mulVecLin g.1.1.1.1) = c := by
            rw [← LinearMap.det_toMatrix b3]
            have hM : LinearMap.toMatrix b3 b3 (Matrix.mulVecLin g.1.1.1.1) =
                Matrix.diagonal (Sum.elim (fun _ => c) (fun _ => (1 : U3K p))) := by
              ext i j; rw [LinearMap.toMatrix_apply]
              cases j with
              | inl j1 =>
                have hbj : b3 (Sum.inl j1) = (bV j1).1 := by
                  dsimp only [b3]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                  simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]; exact add_zero _
                have hgv : g.1.1.1.1.mulVec (b3 (Sum.inl j1)) = c • b3 (Sum.inl j1) := by
                  rw [hbj]; rcases Submodule.mem_span_singleton.mp (by rw [hVlam_span]; exact (bV j1).2) with ⟨d, hd⟩
                  rw [← hd, Matrix.mulVec_smul, ← hc, smul_smul, mul_comm d c, ← smul_smul]
                change (b3.repr (g.1.1.1.1.mulVec (b3 (Sum.inl j1)))) i = _
                rw [hgv, map_smul, b3.repr_self]
                cases i with
                | inl i1 =>
                  by_cases hij : i1 = j1
                  · subst hij; simp [Matrix.diagonal_apply, Finsupp.single_apply]
                  · simp [Matrix.diagonal_apply, Finsupp.single_apply, hij, Ne.symm hij]
                | inr i2 => simp [Matrix.diagonal_apply, Finsupp.single_apply]
              | inr j2 =>
                have hbj : b3 (Sum.inr j2) = (bW j2).1 := by
                  dsimp only [b3]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                  simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]; exact zero_add _
                change (b3.repr (g.1.1.1.1.mulVec (b3 (Sum.inr j2)))) i = _
                rw [hbj, hgW2 _ (bW j2).2, ← hbj, b3.repr_self]
                cases i with
                | inl i1 => simp [Matrix.diagonal_apply, Finsupp.single_apply]
                | inr i2 =>
                  by_cases hij : i2 = j2
                  · subst hij; simp [Matrix.diagonal_apply, Finsupp.single_apply]
                  · simp [Matrix.diagonal_apply, Finsupp.single_apply, hij, Ne.symm hij]
            rw [hM, Matrix.det_diagonal, Fintype.prod_sum_type]; simp [Finset.prod_const, hdim1]
          have hc1 : c = 1 := by
            have hdet1 : LinearMap.det (Matrix.mulVecLin g.1.1.1.1) = 1 := by
              change LinearMap.det (Matrix.toLin' g.1.1.1.1) = 1; rw [LinearMap.det_toLin']; exact g.1.1.1.2
            exact hdet_g.symm.trans hdet1
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
          have hlin : Matrix.mulVecLin g.1.1.1.1 = LinearMap.id := b3.ext fun idx => by
            cases idx with
            | inl j1 =>
              have hbj : b3 (Sum.inl j1) = (bV j1).1 := by
                dsimp only [b3]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]; exact add_zero _
              rw [hbj]; rcases Submodule.mem_span_singleton.mp (by rw [hVlam_span]; exact (bV j1).2) with ⟨d, hd⟩
              change g.1.1.1.1.mulVec (bV j1).1 = (bV j1).1; rw [← hd, Matrix.mulVec_smul, ← hc, hc1, one_smul]
            | inr j2 =>
              have hbj : b3 (Sum.inr j2) = (bW j2).1 := by
                dsimp only [b3]; rw [Module.Basis.map_apply, Module.Basis.prod_apply]
                simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]; exact zero_add _
              rw [hbj]; exact hgW2 _ (bW j2).2
          ext i j; have := congr_fun (LinearMap.congr_fun hlin (Pi.single j 1)) i
          simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply] using this
        -- Split on whether y|_{W2} has an eigenvector in W2!
        by_cases hex_eig : ∃ v1 ∈ W2, v1 ≠ 0 ∧ ∃ μ : U3K p, y.1.1.mulVec v1 = μ • v1
        · obtain ⟨v1, hv1W2, hv1_ne, μ, hμ⟩ := hex_eig
          have hμ_ne_lam : μ ≠ lam := fun hEq => hv1_ne ((Submodule.mem_bot (U3K p)).mp (by
            have hmem : v1 ∈ Vlam ⊓ W2 := ⟨by
              change (y.1.1 - Matrix.scalar (Fin 3) lam).mulVec v1 = 0
              rw [Matrix.sub_mulVec, hμ, hEq, hscal_mulVec, sub_self], hv1W2⟩
            rwa [hcomp_Vlam.disjoint.eq_bot] at hmem))
          have hμ_ne0 : μ ≠ 0 := fun h0 => hv1_ne (by
            have hinv : (y⁻¹).1.1 * y.1.1 = 1 :=
              congr_arg (fun z : SU3 p 1 => z.1.1) (inv_mul_cancel y)
            calc v1 = ((y⁻¹).1.1 * y.1.1).mulVec v1 := by rw [hinv, Matrix.one_mulVec]
              _ = (y⁻¹).1.1.mulVec (y.1.1.mulVec v1) := (Matrix.mulVec_mulVec _ _ _).symm
              _ = (y⁻¹).1.1.mulVec 0 := by rw [hμ, h0, zero_smul]
              _ = 0 := Matrix.mulVec_zero _)
          by_cases hv1_ni : hform v1 v1 ≠ 0
          · -- Subcase 2B(i): v1 is NON-ISOTROPIC! Then W2 = span{v1} ⊕ span{v2} orthonormal eigenbasis (lam, μ, ν)!
            let L2 : Submodule (U3K p) (Fin 3 → U3K p) :=
              { carrier := {w | w ∈ W2 ∧ hform w v1 = 0}
                add_mem' := fun {a b} ha hb => ⟨W2.add_mem ha.1 hb.1, by rw [hhform_add_left, ha.2, hb.2, add_zero]⟩
                zero_mem' := ⟨W2.zero_mem, by simp [hform]⟩
                smul_mem' := fun c {a} ha => ⟨W2.smul_mem c ha.1, by rw [hhform_smul_left, ha.2, mul_zero]⟩ }
            have hL2_dim : Module.finrank (U3K p) L2 = 1 := by
              let φ1 : W2 →ₗ[U3K p] U3K p :=
                { toFun := fun z => hform z.1 v1, map_add' := fun a b => hhform_add_left a.1 b.1 v1,
                  map_smul' := fun c a => hhform_smul_left c a.1 v1 }
              have hsurj : LinearMap.range φ1 = ⊤ := by
                rw [eq_top_iff]; intro c _
                exact ⟨(c / hform v1 v1) • ⟨v1, hv1W2⟩, by change hform ((c / hform v1 v1) • v1) v1 = c; rw [hhform_smul_left]; field_simp [hv1_ni]⟩
              have hrn := LinearMap.finrank_range_add_finrank_ker φ1
              rw [hsurj, finrank_top, Module.finrank_self, hW2_dim] at hrn
              let eKer : LinearMap.ker φ1 ≃ₗ[U3K p] L2 :=
                { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩, invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩,
                  left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
              rw [← LinearEquiv.finrank_eq eKer]; omega
            obtain ⟨v2, hv2L2, hv2_ne⟩ : ∃ v2 ∈ L2, v2 ≠ 0 := by
              by_contra h; push Not at h; have hb : L2 = ⊥ := eq_bot_iff.mpr h; rw [hb, finrank_bot] at hL2_dim; omega
            have hL2_span : Submodule.span (U3K p) {v2} = L2 := Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv2L2)) (by rw [hL2_dim, finrank_span_singleton hv2_ne])
            have hL2_inv_y : ∀ w ∈ L2, y.1.1.mulVec w ∈ L2 := fun w hw => by
              refine ⟨hW2_inv_y w hw.1, ?_⟩
              have h1 : hform (y.1.1.mulVec w) (μ • v1) = 0 := by rw [← hμ, hhform_pres y w v1]; exact hw.2
              rw [hhform_symm, hhform_smul_left] at h1
              have h1' : μ * hform v1 (y.1.1.mulVec w) = 0 := (u3Sig p).injective (h1.trans (map_zero _).symm)
              have h2 := (mul_eq_zero.mp h1').resolve_left hμ_ne0
              rw [hhform_symm, h2, map_zero]
            rcases Submodule.mem_span_singleton.mp (hL2_span.symm ▸ hL2_inv_y v2 hv2L2) with ⟨ν, hν⟩
            have hν' : y.1.1.mulVec v2 = ν • v2 := hν.symm
            -- v2 is also non-isotropic (since {v0, v1, v2} is pairwise orthogonal and spans K^3)!
            have hspan3 : ∀ z : Fin 3 → U3K p, ∃ c0 c1 c2 : U3K p, z = c0 • v0 + c1 • v1 + c2 • v2 := fun z => by
              let c0 := hform z v0 / hform v0 v0
              have hzW2 : z - c0 • v0 ∈ W2 := by
                change hform (z - c0 • v0) v0 = 0
                rw [show z - c0 • v0 = z + (-c0) • v0 by simp [sub_eq_add_neg], hhform_add_left, hhform_smul_left]
                dsimp only [c0]; field_simp [hv0_ni]; ring
              let c1 := hform (z - c0 • v0) v1 / hform v1 v1
              have hzL2 : (z - c0 • v0) - c1 • v1 ∈ L2 := ⟨W2.sub_mem hzW2 (W2.smul_mem c1 hv1W2), by
                rw [show (z - c0 • v0) - c1 • v1 = (z - c0 • v0) + (-c1) • v1 by simp [sub_eq_add_neg], hhform_add_left, hhform_smul_left]
                dsimp only [c1]; field_simp [hv1_ni]; ring⟩
              rcases Submodule.mem_span_singleton.mp (hL2_span.symm ▸ hzL2) with ⟨c2, hc2⟩
              exact ⟨c0, c1, c2, by rw [hc2]; abel⟩
            have hv2_ni : hform v2 v2 ≠ 0 := fun h0 => hv2_ne (hhform_nondeg v2 fun z => by
              obtain ⟨c0, c1, c2, rfl⟩ := hspan3 z
              have h02 : hform v0 v2 = 0 := by rw [hhform_symm, hv2L2.1, map_zero]
              have h12 : hform v1 v2 = 0 := by rw [hhform_symm, hv2L2.2, map_zero]
              rw [hhform_symm, hhform_add_left, hhform_add_left, hhform_smul_left, hhform_smul_left, hhform_smul_left,
                h02, h12, h0, mul_zero, mul_zero, mul_zero, add_zero, add_zero, map_zero])
            -- All 3 eigenvalues satisfy x * σ(x) = 1 and x^ℓ = 1!
            have heig_props : ∀ (w : Fin 3 → U3K p) (c : U3K p), hform w w ≠ 0 → y.1.1.mulVec w = c • w →
                c * u3Sig p c = 1 ∧ c ^ ℓ = 1 := fun w c hwni hcw => by
              have hw_ne : w ≠ 0 := fun h0 => hwni (by rw [h0]; simp [hform])
              constructor
              · have h1 := hhform_pres y w w
                have h2 : hform (c • w) (c • w) = (c * u3Sig p c) * hform w w := by
                  simp only [hform, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
                rw [hcw, h2] at h1; exact mul_right_cancel₀ hwni (by simpa using h1)
              · have hpow : ∀ k : ℕ, (y ^ k).1.1.mulVec w = c ^ k • w := fun k => by
                  induction k with
                  | zero => simp
                  | succ k ih => rw [pow_succ', u3_su3_val_mul, ← Matrix.mulVec_mulVec, ih,
                      Matrix.mulVec_smul, hcw, smul_smul, ← pow_succ]
                have h1 : c ^ ℓ • w = w := by rw [← hpow ℓ, ← hy_ord, pow_orderOf_eq_one]; simp
                exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, h1, sub_self])).resolve_right hw_ne)
            obtain ⟨hμ_norm, hμ_pow_ℓ⟩ := heig_props v1 μ hv1_ni hμ
            obtain ⟨hν_norm, hν_pow_ℓ⟩ := heig_props v2 ν hv2_ni hν'
            have hex_ne1 : lam ≠ 1 ∨ μ ≠ 1 ∨ ν ≠ 1 := by
              by_contra hall; push Not at hall
              apply hy_ne1; apply Subtype.ext; apply Subtype.ext
              have hall_fix : ∀ z : Fin 3 → U3K p, y.1.1.mulVec z = z := fun z => by
                obtain ⟨c0, c1, c2, rfl⟩ := hspan3 z
                rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
                  hlam, hμ, hν', hall.1, hall.2.1, hall.2.2, one_smul, one_smul, one_smul]
              ext i j; have := congr_fun (hall_fix (Pi.single j 1)) i
              simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply] using this
            have hℓ2 : ℓ = 2 := by
              haveI : Fact ℓ.Prime := ⟨hℓ⟩
              have hfrom : ∀ c : U3K p, c ≠ 1 → c * u3Sig p c = 1 → c ^ ℓ = 1 → ℓ = 2 := fun c hc1 hcn hcℓ => by
                have hc0 : c ≠ 0 := fun h0 => by rw [h0, zero_mul] at hcn; exact zero_ne_one hcn
                let cu : (U3K p)ˣ := Units.mk0 c hc0
                have hord : orderOf cu = ℓ := orderOf_eq_prime (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hcℓ)) (fun h => hc1 (congr_arg Units.val h))
                have hdvd : ℓ ∣ 2 ^ a := by rw [← hord, ← hp]; exact orderOf_dvd_of_pow_eq_one (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one, pow_succ', ← u3Sig_apply]; exact hcn))
                exact (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow hdvd)
              rcases hex_ne1 with h1 | h2 | h3
              · exact hfrom lam h1 hlam_norm hlam_pow_ℓ
              · exact hfrom μ h2 hμ_norm hμ_pow_ℓ
              · exact hfrom ν h3 hν_norm hν_pow_ℓ
            -- Since ℓ = 2, lam, μ, ν ∈ {1, -1}, and ν ≠ lam (since v2 ∈ W2) ⇒ ν = μ ⇒ dim V_μ = 2!
            have hν_ne_lam : ν ≠ lam := fun hEq => hv2_ne ((Submodule.mem_bot (U3K p)).mp (by
              have hmem : v2 ∈ Vlam ⊓ W2 := ⟨by
                change (y.1.1 - Matrix.scalar (Fin 3) lam).mulVec v2 = 0
                rw [Matrix.sub_mulVec, hν', hEq, hscal_mulVec, sub_self], hv2L2.1⟩
              rwa [hcomp_Vlam.disjoint.eq_bot] at hmem))
            have hν_eq_μ : ν = μ := by
              rw [hℓ2] at hlam_pow_ℓ hμ_pow_ℓ hν_pow_ℓ
              rcases sq_eq_one_iff.mp hlam_pow_ℓ with h1 | h1 <;>
                rcases sq_eq_one_iff.mp hμ_pow_ℓ with h2 | h2 <;>
                rcases sq_eq_one_iff.mp hν_pow_ℓ with h3 | h3
              · exact h3.trans h2.symm
              · exact absurd (h2.trans h1.symm) hμ_ne_lam
              · exact absurd (h3.trans h1.symm) hν_ne_lam
              · exact h3.trans h2.symm
              · exact h3.trans h2.symm
              · exact absurd (h3.trans h1.symm) hν_ne_lam
              · exact absurd (h2.trans h1.symm) hμ_ne_lam
              · exact h3.trans h2.symm
            apply hdim2_cyclic μ
            let Vμ := LinearMap.ker (Matrix.mulVecLin (y.1.1 - Matrix.scalar (Fin 3) μ))
            have hv1_Vμ : v1 ∈ Vμ := by
              change (y.1.1 - Matrix.scalar (Fin 3) μ).mulVec v1 = 0
              rw [Matrix.sub_mulVec, hμ, hscal_mulVec, sub_self]
            have hv2_Vμ : v2 ∈ Vμ := by
              change (y.1.1 - Matrix.scalar (Fin 3) μ).mulVec v2 = 0
              rw [Matrix.sub_mulVec, hν', hν_eq_μ, hscal_mulVec, sub_self]
            have hli : LinearIndependent (U3K p) ![v1, v2] := by
              rw [Fintype.linearIndependent_iff]; intro c hc i
              have hsum : c 0 • v1 + c 1 • v2 = 0 := by simpa [Fin.sum_univ_two] using hc
              have hc0 : c 0 = 0 := by
                have := congr_arg (fun z => hform z v1) hsum
                rw [hhform_add_left, hhform_smul_left, hhform_smul_left, hv2L2.2, mul_zero, add_zero] at this
                exact (mul_eq_zero.mp (by simpa [hform] using this)).resolve_right hv1_ni
              have hc1 : c 1 = 0 := by rw [hc0, zero_smul, zero_add] at hsum; exact (smul_eq_zero.mp hsum).resolve_right hv2_ne
              fin_cases i <;> assumption
            have hge2 : 2 ≤ Module.finrank (U3K p) Vμ := by
              have hle := Submodule.finrank_mono (Submodule.span_le.mpr (show ({v1, v2} : Set (Fin 3 → U3K p)) ⊆ Vμ by rintro z (rfl | rfl); exact hv1_Vμ; exact hv2_Vμ))
              rw [show ({v1, v2} : Set (Fin 3 → U3K p)) = Set.range ![v1, v2] by ext z; simp [Fin.exists_fin_two]; tauto,
                finrank_span_eq_card hli, Fintype.card_fin] at hle; exact hle
            have hlt3 : Module.finrank (U3K p) Vμ < 3 := by
              by_contra hge
              have htop : Vμ = ⊤ := Submodule.eq_top_of_finrank_eq (by
                have hle : Module.finrank (U3K p) Vμ ≤ 3 := by
                  simpa [Module.finrank_fin_fun] using Submodule.finrank_le (R := U3K p) Vμ
                have hge3 : 3 ≤ Module.finrank (U3K p) Vμ := Nat.le_of_not_lt hge
                rw [Module.finrank_fin_fun]; exact le_antisymm hle hge3)
              exact hy_ne1 (hno_scalar y μ (by
                ext i j; have hmem : Pi.single j (1 : U3K p) ∈ Vμ := htop.symm ▸ trivial
                change (y.1.1 - Matrix.scalar (Fin 3) μ).mulVec (Pi.single j 1) = 0 at hmem
                rw [Matrix.sub_mulVec, sub_eq_zero] at hmem
                by_cases hij : i = j
                · subst hij; simpa [Matrix.mulVec_single, Matrix.scalar_apply] using congr_fun hmem i
                · simpa [Matrix.mulVec_single, Matrix.scalar_apply, hij, Ne.symm hij] using congr_fun hmem i))
            change Module.finrank (U3K p) Vμ = 2; omega
          · -- Subcase 2B(ii): v1 is ISOTROPIC (hform v1 v1 = 0)!
            push Not at hv1_ni
            let L1 := Submodule.span (U3K p) {v1}
            let M2 := Vlam ⊔ L1
            have hM2_inv : ∀ w ∈ M2, y.1.1.mulVec w ∈ M2 := fun w hw => by
              rcases Submodule.mem_sup.mp hw with ⟨w1, hw1, w2, hw2, rfl⟩
              rw [Matrix.mulVec_add]; apply Submodule.add_mem_sup
              · rcases Submodule.mem_span_singleton.mp (hVlam_span.symm ▸ hw1) with ⟨c, rfl⟩
                rw [Matrix.mulVec_smul, hlam, smul_smul]; exact Vlam.smul_mem _ hv0_Vlam
              · rcases Submodule.mem_span_singleton.mp hw2 with ⟨c, rfl⟩
                rw [Matrix.mulVec_smul, hμ, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
            have hM2_dim : Module.finrank (U3K p) M2 = 2 := by
              have hdisj : Disjoint Vlam L1 := by
                rw [disjoint_iff, eq_bot_iff]; intro z ⟨hz1, hz2⟩
                have hzW2 : z ∈ W2 := by rcases Submodule.mem_span_singleton.mp hz2 with ⟨c, rfl⟩; exact W2.smul_mem c hv1W2
                exact (Submodule.mem_bot (U3K p)).mp (hcomp_Vlam.disjoint.eq_bot ▸ ⟨hz1, hzW2⟩)
              have h1 := Submodule.finrank_sup_add_finrank_inf_eq Vlam L1
              rw [hdisj.eq_bot, finrank_bot, add_zero, hdim1, finrank_span_singleton hv1_ne] at h1; exact h1
            obtain ⟨U, hU_inv, hcomp_M2⟩ := hmaschke M2 hM2_inv
            have hU_dim : Module.finrank (U3K p) U = 1 := by
              have hsum := Submodule.finrank_add_eq_of_isCompl hcomp_M2; rw [Module.finrank_fin_fun, hM2_dim] at hsum; omega
            obtain ⟨v2, hv2U, hv2_ne⟩ : ∃ v2 ∈ U, v2 ≠ 0 := by
              by_contra h; push Not at h; have hb : U = ⊥ := eq_bot_iff.mpr h; rw [hb, finrank_bot] at hU_dim; omega
            have hU_span : Submodule.span (U3K p) {v2} = U := Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv2U)) (by rw [hU_dim, finrank_span_singleton hv2_ne])
            rcases Submodule.mem_span_singleton.mp (hU_span.symm ▸ hU_inv v2 hv2U) with ⟨ν, hν⟩
            have hν' : y.1.1.mulVec v2 = ν • v2 := hν.symm
            -- v2 ∉ Vlam (since Vlam ≤ M2 and M2 ⊓ U = ⊥), so ν ≠ lam, hence hform v2 v0 = 0 (v2 ∈ W2)!
            have hν_ne_lam : ν ≠ lam := fun hEq => hv2_ne ((Submodule.mem_bot (U3K p)).mp (by
              have hmem : v2 ∈ M2 ⊓ U := ⟨Submodule.mem_sup_left (by
                change (y.1.1 - Matrix.scalar (Fin 3) lam).mulVec v2 = 0
                rw [Matrix.sub_mulVec, hν', hEq, hscal_mulVec, sub_self]), hv2U⟩
              rwa [hcomp_M2.disjoint.eq_bot] at hmem))
            have hv2W2 : v2 ∈ W2 := by
              change hform v2 v0 = 0
              have h1 := hhform_pres y v2 v0
              have h2 : hform (ν • v2) (lam • v0) = (ν * u3Sig p lam) * hform v2 v0 := by
                simp only [hform, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
              rw [hν', hlam, h2] at h1
              have h3 : (ν - lam) * hform v2 v0 = 0 := by
                have h4 := congr_arg (fun t => lam * t) h1
                have : lam * (ν * u3Sig p lam * hform v2 v0) = ν * (lam * u3Sig p lam) * hform v2 v0 := by ring
                rw [this, hlam_norm, mul_one] at h4; linear_combination h4
              exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hν_ne_lam)
            -- Linear independence of {v0, v1, v2} (since M2 = Vlam ⊕ L1 and K^3 = M2 ⊕ U)!
            have hli3 : LinearIndependent (U3K p) ![v0, v1, v2] := by
              rw [Fintype.linearIndependent_iff]; intro c hc i
              have hsum : c 0 • v0 + c 1 • v1 + c 2 • v2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hc
              have hc2v : c 2 • v2 ∈ M2 ⊓ U := ⟨by
                have h1 : c 2 • v2 = (-c 0) • v0 + (-c 1) • v1 := by
                  rw [neg_smul, neg_smul, ← neg_add]; exact eq_neg_of_add_eq_zero_right hsum
                rw [h1]; exact Submodule.add_mem_sup (Vlam.smul_mem _ hv0_Vlam) (Submodule.smul_mem _ _ (Submodule.subset_span rfl)),
                U.smul_mem _ hv2U⟩
              have hc2 : c 2 = 0 := (smul_eq_zero.mp ((Submodule.mem_bot (U3K p)).mp (hcomp_M2.disjoint.eq_bot ▸ hc2v))).resolve_right hv2_ne
              rw [hc2, zero_smul, add_zero] at hsum
              have hc0v : c 0 • v0 ∈ Vlam ⊓ W2 := ⟨Vlam.smul_mem _ hv0_Vlam, by
                have h1 : c 0 • v0 = (-c 1) • v1 := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hsum
                rw [h1]; exact W2.smul_mem _ hv1W2⟩
              have hc0 : c 0 = 0 := (smul_eq_zero.mp ((Submodule.mem_bot (U3K p)).mp (hcomp_Vlam.disjoint.eq_bot ▸ hc0v))).resolve_right hv0_ne
              have hc1 : c 1 = 0 := by rw [hc0, zero_smul, zero_add] at hsum; exact (smul_eq_zero.mp hsum).resolve_right hv1_ne
              fin_cases i <;> assumption
            have hli12 : LinearIndependent (U3K p) ![v1, v2] := by
              rw [Fintype.linearIndependent_iff]; intro c hc i
              have hsum : c 0 • v1 + c 1 • v2 = 0 := by simpa [Fin.sum_univ_two] using hc
              have h3 := Fintype.linearIndependent_iff.mp hli3 ![0, c 0, c 1] (by simpa [Fin.sum_univ_three] using hsum)
              fin_cases i
              · exact h3 1
              · exact h3 2
            by_cases hνμ : ν = μ
            · -- ν = μ ⇒ dim V_μ = 2 ⇒ hdim2_cyclic μ!
              apply hdim2_cyclic μ
              let Vμ := LinearMap.ker (Matrix.mulVecLin (y.1.1 - Matrix.scalar (Fin 3) μ))
              have hv1_Vμ : v1 ∈ Vμ := by
                change (y.1.1 - Matrix.scalar (Fin 3) μ).mulVec v1 = 0
                rw [Matrix.sub_mulVec, hμ, hscal_mulVec, sub_self]
              have hv2_Vμ : v2 ∈ Vμ := by
                change (y.1.1 - Matrix.scalar (Fin 3) μ).mulVec v2 = 0
                rw [Matrix.sub_mulVec, hν', hνμ, hscal_mulVec, sub_self]
              have hge2 : 2 ≤ Module.finrank (U3K p) Vμ := by
                have hle := Submodule.finrank_mono (Submodule.span_le.mpr (show ({v1, v2} : Set (Fin 3 → U3K p)) ⊆ Vμ by rintro z (rfl | rfl); exact hv1_Vμ; exact hv2_Vμ))
                rw [show ({v1, v2} : Set (Fin 3 → U3K p)) = Set.range ![v1, v2] by ext z; simp [Fin.exists_fin_two]; tauto,
                  finrank_span_eq_card hli12, Fintype.card_fin] at hle; exact hle
              have hlt3 : Module.finrank (U3K p) Vμ < 3 := by
                by_contra hge
                have htop : Vμ = ⊤ := Submodule.eq_top_of_finrank_eq (by
                  have hle : Module.finrank (U3K p) Vμ ≤ 3 := by
                    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (R := U3K p) Vμ
                  have hge3 : 3 ≤ Module.finrank (U3K p) Vμ := Nat.le_of_not_lt hge
                  rw [Module.finrank_fin_fun]; exact le_antisymm hle hge3)
                exact hy_ne1 (hno_scalar y μ (by
                  ext i j; have hmem : Pi.single j (1 : U3K p) ∈ Vμ := htop.symm ▸ trivial
                  change (y.1.1 - Matrix.scalar (Fin 3) μ).mulVec (Pi.single j 1) = 0 at hmem
                  rw [Matrix.sub_mulVec, sub_eq_zero] at hmem
                  by_cases hij : i = j
                  · subst hij; simpa [Matrix.mulVec_single, Matrix.scalar_apply] using congr_fun hmem i
                  · simpa [Matrix.mulVec_single, Matrix.scalar_apply, hij, Ne.symm hij] using congr_fun hmem i))
              change Module.finrank (U3K p) Vμ = 2; omega
            · -- Pairwise distinct eigenvalues lam, μ, ν ⇒ Q acts diagonally on basis {v0, v1, v2} with c1 * σ(c2) = 1 and c0 * c1 * c2 = 1!
              let b3 : Module.Basis (Fin 3) (U3K p) (Fin 3 → U3K p) :=
                Module.Basis.mk hli3 (le_of_eq (Submodule.eq_top_of_finrank_eq (by
                  rw [finrank_span_eq_card hli3, Fintype.card_fin, Module.finrank_fin_fun])).symm)
              have hb3_0 : b3 0 = v0 := by simp [b3]
              have hb3_1 : b3 1 = v1 := by simp [b3]
              have hb3_2 : b3 2 = v2 := by simp [b3]
              have hv1v2_ne : hform v1 v2 ≠ 0 := fun h0 => hv1_ne (hhform_nondeg v1 fun z => by
                have hz : z = (b3.repr z 0) • v0 + (b3.repr z 1) • v1 + (b3.repr z 2) • v2 := by
                  have := (b3.sum_repr z).symm
                  rw [Fin.sum_univ_three, hb3_0, hb3_1, hb3_2] at this; exact this
                have hv0v1 : hform v0 v1 = 0 := by rw [hhform_symm v1 v0, hv1W2, map_zero]
                have hv2v1 : hform v2 v1 = 0 := by rw [hhform_symm v1 v2, h0, map_zero]
                rw [hz, hhform_symm, hhform_add_left, hhform_add_left, hhform_smul_left, hhform_smul_left, hhform_smul_left,
                  hv0v1, hv1_ni, hv2v1]
                simp)
              -- Each eigenspace V_lam, V_μ, V_ν is 1-dim (spanned by v0, v1, v2) and Q-invariant!
              have hQ_diag : ∀ g : Q, ∃ c0 c1 c2 : (U3K p)ˣ,
                  g.1.1.1.1.mulVec v0 = (c0 : U3K p) • v0 ∧
                  g.1.1.1.1.mulVec v1 = (c1 : U3K p) • v1 ∧
                  g.1.1.1.1.mulVec v2 = (c2 : U3K p) • v2 := fun g => by
                have hgy : g.1.1.1.1 * y.1.1 = y.1.1 * g.1.1.1.1 :=
                  (congr_arg (fun z : SU3 p 1 => z.1.1) (Subgroup.mem_centralizer_iff.mp (hCx_le_Cy g.1.2) y rfl)).symm
                have hscale : ∀ (j : Fin 3) (e : U3K p),
                    (∀ k : Fin 3, y.1.1.mulVec (b3 k) = (![lam, μ, ν] k) • b3 k) →
                    e = ![lam, μ, ν] j → (∀ k : Fin 3, k ≠ j → ![lam, μ, ν] k ≠ e) →
                    ∃ c : (U3K p)ˣ, g.1.1.1.1.mulVec (b3 j) = (c : U3K p) • b3 j := fun j e hy_all he hdist => by
                  set w := g.1.1.1.1.mulVec (b3 j)
                  have hyw : y.1.1.mulVec w = e • w := by
                    dsimp only [w]; rw [Matrix.mulVec_mulVec, ← hgy, ← Matrix.mulVec_mulVec, hy_all j, ← he, Matrix.mulVec_smul]
                  have hw_eq := (b3.sum_repr w).symm
                  have hcoord : ∀ k : Fin 3, k ≠ j → b3.repr w k = 0 := fun k hkj => by
                    have h1 : y.1.1.mulVec w = ∑ m : Fin 3, (b3.repr w m * ![lam, μ, ν] m) • b3 m := by
                      conv_lhs => rw [hw_eq]
                      change (Matrix.mulVecLin y.1.1) (∑ m : Fin 3, b3.repr w m • b3 m) = _
                      rw [map_sum]
                      refine Finset.sum_congr rfl fun m _ => ?_
                      change y.1.1.mulVec (b3.repr w m • b3 m) = _
                      rw [Matrix.mulVec_smul, hy_all m, smul_smul]
                    have h2 : e • w = ∑ m : Fin 3, (e * b3.repr w m) • b3 m := by
                      conv_lhs => rw [hw_eq, Finset.smul_sum]
                      refine Finset.sum_congr rfl fun m _ => by rw [smul_smul]
                    have h3 := congr_arg (fun z => b3.repr z k) (h1.symm.trans (hyw.trans h2))
                    simp only [map_sum, map_smul, b3.repr_self, Finsupp.finset_sum_apply, Finsupp.smul_apply,
                      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
                      Finset.mem_univ, ↓reduceIte] at h3
                    have h4 : (![lam, μ, ν] k - e) * b3.repr w k = 0 := by linear_combination h3
                    exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr (hdist k hkj))
                  have hw_c : w = b3.repr w j • b3 j := by
                    conv_lhs => rw [hw_eq]
                    exact Finset.sum_eq_single j (fun k _ hkj => by rw [hcoord k hkj, zero_smul])
                      (fun h => absurd (Finset.mem_univ j) h)
                  have hc_ne : b3.repr w j ≠ 0 := fun h0 => by
                    have hw0 : w = 0 := by rw [hw_c, h0, zero_smul]
                    have hinv : (g.1.1⁻¹).1.1 * g.1.1.1.1 = 1 :=
                      congr_arg (fun z : SU3 p 1 => z.1.1) (inv_mul_cancel g.1.1)
                    have hbj0 : b3 j = 0 := calc b3 j = ((g.1.1⁻¹).1.1 * g.1.1.1.1).mulVec (b3 j) := by rw [hinv, Matrix.one_mulVec]
                      _ = (g.1.1⁻¹).1.1.mulVec w := (Matrix.mulVec_mulVec _ _ _).symm
                      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
                    exact b3.ne_zero j hbj0
                  exact ⟨Units.mk0 (b3.repr w j) hc_ne, hw_c⟩
                have hy_all : ∀ k : Fin 3, y.1.1.mulVec (b3 k) = (![lam, μ, ν] k) • b3 k := fun k => by
                  rcases fin3_cases_u k with rfl | rfl | rfl
                  · simpa [hb3_0] using hlam
                  · simpa [hb3_1] using hμ
                  · simpa [hb3_2] using hν'
                obtain ⟨c0, hc0⟩ := hscale 0 lam hy_all rfl (fun k hk => by
                  rcases fin3_cases_u k with rfl | rfl | rfl
                  · exact absurd rfl hk
                  · exact hμ_ne_lam
                  · exact hν_ne_lam)
                obtain ⟨c1, hc1⟩ := hscale 1 μ hy_all rfl (fun k hk => by
                  rcases fin3_cases_u k with rfl | rfl | rfl
                  · exact hμ_ne_lam.symm
                  · exact absurd rfl hk
                  · exact hνμ)
                obtain ⟨c2, hc2⟩ := hscale 2 ν hy_all rfl (fun k hk => by
                  rcases fin3_cases_u k with rfl | rfl | rfl
                  · exact hν_ne_lam.symm
                  · exact Ne.symm hνμ
                  · exact absurd rfl hk)
                exact ⟨c0, c1, c2, by simpa [hb3_0] using hc0, by simpa [hb3_1] using hc1, by simpa [hb3_2] using hc2⟩
              let c1Hom : Q →* (U3K p)ˣ :=
                { toFun := fun g => (hQ_diag g).choose_spec.choose
                  map_one' := Units.ext (by
                    have h1 := (hQ_diag 1).choose_spec.choose_spec.choose_spec.2.1
                    change (1 : Matrix _ _ _).mulVec v1 = _ at h1; rw [Matrix.one_mulVec] at h1
                    have h0 : (((hQ_diag 1).choose_spec.choose : U3K p) - 1) • v1 = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
                    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv1_ne))
                  map_mul' := fun g₁ g₂ => Units.ext (by
                    have h12 := (hQ_diag (g₁ * g₂)).choose_spec.choose_spec.choose_spec.2.1
                    set k1 := (hQ_diag g₁).choose_spec.choose
                    set k2 := (hQ_diag g₂).choose_spec.choose
                    have h1 : g₁.1.1.1.1.mulVec v1 = (k1 : U3K p) • v1 := (hQ_diag g₁).choose_spec.choose_spec.choose_spec.2.1
                    have h2 : g₂.1.1.1.1.mulVec v1 = (k2 : U3K p) • v1 := (hQ_diag g₂).choose_spec.choose_spec.choose_spec.2.1
                    have hmul : (g₁ * g₂).1.1.1.1.mulVec v1 = ((k1 : U3K p) * (k2 : U3K p)) • v1 := by
                      change (g₁.1.1.1.1 * g₂.1.1.1.1).mulVec v1 = _
                      rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, h1, smul_smul, mul_comm (k2 : U3K p) (k1 : U3K p)]
                    have h0 : (((hQ_diag (g₁ * g₂)).choose_spec.choose : U3K p) - ((k1 : U3K p) * (k2 : U3K p))) • v1 = 0 := by
                      rw [sub_smul, ← h12, ← hmul, sub_self]
                    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv1_ne)) }
              have hc1_inj : Function.Injective c1Hom := by
                rw [injective_iff_map_eq_one]; intro g hg
                obtain ⟨c0, hc0, c1, hc1, c2, hc2⟩ : ∃ c0, g.1.1.1.1.mulVec v0 = (c0 : U3K p) • v0 ∧
                    ∃ c1, g.1.1.1.1.mulVec v1 = (c1 : U3K p) • v1 ∧
                    ∃ c2, g.1.1.1.1.mulVec v2 = (c2 : U3K p) • v2 := by
                  have hs := (hQ_diag g).choose_spec.choose_spec.choose_spec
                  exact ⟨_, hs.1, _, hs.2.1, _, hs.2.2⟩
                have hc1_eq : (c1 : U3K p) = 1 := by
                  have h1 := (hQ_diag g).choose_spec.choose_spec.choose_spec.2.1
                  have h2 : ((hQ_diag g).choose_spec.choose : U3K p) = 1 := congr_arg Units.val hg
                  rw [h2, one_smul] at h1
                  have h0 : ((c1 : U3K p) - 1) • v1 = 0 := by rw [sub_smul, one_smul, ← hc1, h1, sub_self]
                  exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv1_ne)
                have hc2_eq : (c2 : U3K p) = 1 := by
                  have h1 := hhform_pres g.1.1 v1 v2
                  have h2 : hform ((c1 : U3K p) • v1) ((c2 : U3K p) • v2) = ((c1 : U3K p) * u3Sig p (c2 : U3K p)) * hform v1 v2 := by
                    simp only [hform, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
                  rw [hc1, hc2, h2, hc1_eq, one_mul] at h1
                  have hsig1 : u3Sig p (c2 : U3K p) = 1 := mul_right_cancel₀ hv1v2_ne (by simpa using h1)
                  exact (u3Sig p).injective (hsig1.trans (map_one _).symm)
                have hdet_g : LinearMap.det (Matrix.mulVecLin g.1.1.1.1) = (c0 : U3K p) * (c1 : U3K p) * (c2 : U3K p) := by
                  rw [← LinearMap.det_toMatrix b3]
                  have hM : LinearMap.toMatrix b3 b3 (Matrix.mulVecLin g.1.1.1.1) =
                      Matrix.diagonal ![(c0 : U3K p), (c1 : U3K p), (c2 : U3K p)] := by
                    ext i j; rw [LinearMap.toMatrix_apply]
                    change (b3.repr (g.1.1.1.1.mulVec (b3 j))) i = _
                    rcases fin3_cases_u j with rfl | rfl | rfl
                    · rw [hb3_0, hc0, ← hb3_0, map_smul, b3.repr_self]; fin_cases i <;> simp [Matrix.diagonal_apply]
                    · rw [hb3_1, hc1, ← hb3_1, map_smul, b3.repr_self]; fin_cases i <;> simp [Matrix.diagonal_apply]
                    · rw [hb3_2, hc2, ← hb3_2, map_smul, b3.repr_self]; fin_cases i <;> simp [Matrix.diagonal_apply]
                  rw [hM, Matrix.det_diagonal, Fin.prod_univ_three]; simp [mul_assoc]
                have hc0_eq : (c0 : U3K p) = 1 := by
                  have hdet1 : LinearMap.det (Matrix.mulVecLin g.1.1.1.1) = 1 := by
                    change LinearMap.det (Matrix.toLin' g.1.1.1.1) = 1; rw [LinearMap.det_toLin']; exact g.1.1.1.2
                  have h1 : (c0 : U3K p) * (c1 : U3K p) * (c2 : U3K p) = 1 := hdet_g.symm.trans hdet1
                  rw [hc1_eq, hc2_eq, mul_one, mul_one] at h1; exact h1
                apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
                have hlin : Matrix.mulVecLin g.1.1.1.1 = LinearMap.id := b3.ext fun j => by
                  rcases fin3_cases_u j with rfl | rfl | rfl
                  · change g.1.1.1.1.mulVec (b3 0) = b3 0; rw [hb3_0, hc0, hc0_eq, one_smul]
                  · change g.1.1.1.1.mulVec (b3 1) = b3 1; rw [hb3_1, hc1, hc1_eq, one_smul]
                  · change g.1.1.1.1.mulVec (b3 2) = b3 2; rw [hb3_2, hc2, hc2_eq, one_smul]
                ext i j; have := congr_fun (LinearMap.congr_fun hlin (Pi.single j 1)) i
                by_cases hij : i = j
                · subst hij; simpa [Matrix.mulVec_single, Matrix.one_apply] using this
                · simpa [Matrix.mulVec_single, Matrix.one_apply, hij, Ne.symm hij] using this
              exact isCyclic_of_injective_hom_u inferInstance c1Hom hc1_inj
        · -- Subcase 2A: y|_{W2} has NO eigenvector in W2, so W2 is y-irreducible!
          -- By Schur's lemma, K[y|_{W2}] in End(W2) is a finite field and Q embeds into K[y|_{W2}]ˣ (cyclic)!
          push Not at hex_eig
          let yW2 : Module.End (U3K p) W2 :=
            { toFun := fun w => ⟨y.1.1.mulVec w.1, hW2_inv_y w.1 w.2⟩
              map_add' := fun a b => Subtype.ext (Matrix.mulVec_add y.1.1 a.1 b.1)
              map_smul' := fun c a => Subtype.ext (Matrix.mulVec_smul y.1.1 c a.1) }
          have hW2_irred : ∀ U : Submodule (U3K p) W2, (∀ w ∈ U, yW2 w ∈ U) → U = ⊥ ∨ U = ⊤ := fun U hU_inv => by
            by_contra hneither; push Not at hneither
            have hpos : 0 < Module.finrank (U3K p) U := Nat.pos_of_ne_zero (fun h0 => hneither.1 (Submodule.finrank_eq_zero.mp h0))
            have hlt : Module.finrank (U3K p) U < 2 := by
              have hle := Submodule.finrank_le U; rw [hW2_dim] at hle
              by_contra hge; exact hneither.2 (Submodule.eq_top_of_finrank_eq (by rw [hW2_dim]; omega))
            have hdimU : Module.finrank (U3K p) U = 1 := by omega
            obtain ⟨u, huU, hu_ne⟩ : ∃ u ∈ U, u ≠ 0 := by
              by_contra h; push Not at h; exact hneither.1 (eq_bot_iff.mpr h)
            have hspanU : Submodule.span (U3K p) {u} = U := Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huU)) (by rw [hdimU, finrank_span_singleton hu_ne])
            rcases Submodule.mem_span_singleton.mp (hspanU.symm ▸ hU_inv u huU) with ⟨μ, hμ⟩
            exact hex_eig u.1 u.2 (fun h0 => hu_ne (Subtype.ext h0)) μ (congr_arg Subtype.val hμ).symm
          obtain ⟨w0, hw0_ne⟩ : ∃ w0 : W2, w0 ≠ 0 := by
            by_contra h; push Not at h
            have hsub : Subsingleton W2 := ⟨fun a b => by rw [h a, h b]⟩
            have : Module.finrank (U3K p) W2 = 0 := Module.finrank_zero_of_subsingleton
            omega
          letI : Ring (Module.End (U3K p) W2) :=
            { (inferInstance : Semiring (Module.End (U3K p) W2)),
              (inferInstance : AddCommGroup (Module.End (U3K p) W2)) with
              intCast := Int.castDef
              intCast_ofNat := fun _ => rfl
              intCast_negSucc := fun _ => rfl }
          let S2 : Subalgebra (U3K p) (Module.End (U3K p) W2) := Algebra.adjoin (U3K p) {yW2}
          have hS2_inj : ∀ f : Module.End (U3K p) W2, f * yW2 = yW2 * f → f w0 = 0 → f = 0 := fun f hfy hfw0 => by
            have hker_inv : ∀ w ∈ LinearMap.ker f, yW2 w ∈ LinearMap.ker f := fun w hw => by
              change f (yW2 w) = 0; have := LinearMap.congr_fun hfy w
              change f (yW2 w) = yW2 (f w) at this; rw [this]; change f w = 0 at hw; rw [hw, map_zero]
            rcases hW2_irred (LinearMap.ker f) hker_inv with hb | ht
            · exfalso; exact hw0_ne ((Submodule.mem_bot (U3K p)).mp (hb ▸ hfw0))
            · apply LinearMap.ext; intro w; exact LinearMap.mem_ker.mp (by rw [ht]; trivial)
          have hS2_comm : ∀ f ∈ S2, f * yW2 = yW2 * f := fun f hf => by
            induction hf using Algebra.adjoin_induction with
            | mem z hz => rw [Set.mem_singleton_iff] at hz; rw [hz]
            | algebraMap c => ext w; simp [Algebra.algebraMap_eq_smul_one]
            | add a b _ _ iha ihb => rw [add_mul, mul_add, iha, ihb]
            | mul a b _ _ iha ihb => rw [mul_assoc, ihb, ← mul_assoc, iha, mul_assoc]
          have hS2_comm_all : ∀ f ∈ S2, ∀ g ∈ S2, f * g = g * f := fun f hf => by
            induction hf using Algebra.adjoin_induction with
            | mem z hz => rw [Set.mem_singleton_iff] at hz; subst hz; intro g hg; exact (hS2_comm g hg).symm
            | algebraMap c => intro g _; ext w; simp [Algebra.algebraMap_eq_smul_one]
            | add a b _ _ iha ihb => intro g hg; rw [add_mul, mul_add, iha g hg, ihb g hg]
            | mul a b _ _ iha ihb => intro g hg; rw [mul_assoc, ihb g hg, ← mul_assoc, iha g hg, mul_assoc]
          have hS2_surj : ∀ w : W2, ∃ f ∈ S2, f w0 = w := by
            let U : Submodule (U3K p) W2 :=
              { carrier := {w | ∃ f ∈ S2, f w0 = w}
                add_mem' := by rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f + g, S2.add_mem hf hg, rfl⟩
                zero_mem' := ⟨0, S2.zero_mem, rfl⟩
                smul_mem' := by rintro c _ ⟨f, hf, rfl⟩; exact ⟨c • f, S2.smul_mem hf c, rfl⟩ }
            have hU_inv : ∀ w ∈ U, yW2 w ∈ U := by rintro _ ⟨f, hf, rfl⟩; exact ⟨yW2 * f, S2.mul_mem (Algebra.subset_adjoin rfl) hf, rfl⟩
            have hU_top : U = ⊤ := (hW2_irred U hU_inv).resolve_left (fun hb => hw0_ne ((Submodule.mem_bot (U3K p)).mp (hb ▸ ⟨1, S2.one_mem, rfl⟩)))
            intro w; change w ∈ U; rw [hU_top]; trivial
          have hS2_le : ∀ f : Module.End (U3K p) W2, f * yW2 = yW2 * f → f ∈ S2 := fun f hfy => by
            obtain ⟨g, hg, hgw0⟩ := hS2_surj (f w0)
            have hfg : f = g := sub_eq_zero.mp (hS2_inj (f - g) (by
                apply LinearMap.ext; intro w; change (f - g) (yW2 w) = yW2 ((f - g) w)
                simp only [LinearMap.sub_apply, map_sub]
                have h1 := LinearMap.congr_fun hfy w
                have h2 := LinearMap.congr_fun (hS2_comm g hg) w
                change f (yW2 w) = yW2 (f w) at h1
                change g (yW2 w) = yW2 (g w) at h2
                rw [h1, h2])
              (by change f w0 - g w0 = 0; rw [hgw0, sub_self]))
            rwa [hfg]
          letI : CommRing S2 := { S2.toRing with mul_comm := fun a b => Subtype.ext (hS2_comm_all a.1 a.2 b.1 b.2) }
          have hdom : ∀ a b : S2, a * b = 0 → a = 0 ∨ b = 0 := fun a b hab => by
            by_cases ha : a = 0
            · exact Or.inl ha
            · right
              have hab0 : a.1 (b.1 w0) = 0 := by
                have := LinearMap.congr_fun (congr_arg Subtype.val hab) w0; exact this
              have hker_inv : ∀ w ∈ LinearMap.ker a.1, yW2 w ∈ LinearMap.ker a.1 := fun w hw => by
                change a.1 (yW2 w) = 0; have := LinearMap.congr_fun (hS2_comm a.1 a.2) w
                change a.1 (yW2 w) = yW2 (a.1 w) at this; rw [this]; change a.1 w = 0 at hw; rw [hw, map_zero]
              have ha_bot : LinearMap.ker a.1 = ⊥ := (hW2_irred _ hker_inv).resolve_right (fun ht => ha (Subtype.ext (by
                apply LinearMap.ext; intro w; exact LinearMap.mem_ker.mp (by rw [ht]; trivial))))
              exact Subtype.ext (hS2_inj b.1 (hS2_comm b.1 b.2) ((Submodule.mem_bot (U3K p)).mp (ha_bot ▸ hab0)))
          haveI : Nontrivial S2 := ⟨⟨1, 0, fun h => hw0_ne (by
            have := LinearMap.congr_fun (congr_arg Subtype.val h) w0; exact this)⟩⟩
          haveI : NoZeroDivisors S2 := ⟨fun {a b} h => hdom a b h⟩
          haveI : IsDomain S2 := NoZeroDivisors.to_isDomain S2
          haveI : Finite (Module.End (U3K p) W2) :=
            Finite.of_injective (fun f : Module.End (U3K p) W2 => (f : W2 → W2)) DFunLike.coe_injective
          letI : Field S2 := (Finite.isField_of_domain S2).toField
          let embS2 : Q →* S2ˣ :=
            { toFun := fun g =>
                let f : Module.End (U3K p) W2 :=
                  { toFun := fun w => ⟨g.1.1.1.1.mulVec w.1, hW2_inv_Q g w.1 w.2⟩
                    map_add' := fun a b => Subtype.ext (Matrix.mulVec_add g.1.1.1.1 a.1 b.1)
                    map_smul' := fun c a => Subtype.ext (Matrix.mulVec_smul g.1.1.1.1 c a.1) }
                let finv : Module.End (U3K p) W2 :=
                  { toFun := fun w => ⟨(g.1.1⁻¹).1.1.mulVec w.1, hW2_inv_Q g⁻¹ w.1 w.2⟩
                    map_add' := fun a b => Subtype.ext (Matrix.mulVec_add (g.1.1⁻¹).1.1 a.1 b.1)
                    map_smul' := fun c a => Subtype.ext (Matrix.mulVec_smul (g.1.1⁻¹).1.1 c a.1) }
                have hfy : f * yW2 = yW2 * f := by
                  ext w; change (g.1.1.1.1.mulVec (y.1.1.mulVec w.1)) _ = (y.1.1.mulVec (g.1.1.1.1.mulVec w.1)) _
                  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
                  have hgy : g.1.1.1.1 * y.1.1 = y.1.1 * g.1.1.1.1 :=
                    (congr_arg (fun z : SU3 p 1 => z.1.1) (Subgroup.mem_centralizer_iff.mp (hCx_le_Cy g.1.2) y rfl)).symm
                  rw [hgy]
                have hfinvy : finv * yW2 = yW2 * finv := by
                  ext w; change ((g.1.1⁻¹).1.1.mulVec (y.1.1.mulVec w.1)) _ = (y.1.1.mulVec ((g.1.1⁻¹).1.1.mulVec w.1)) _
                  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
                  have hgy : (g.1.1⁻¹).1.1 * y.1.1 = y.1.1 * (g.1.1⁻¹).1.1 :=
                    (congr_arg (fun z : SU3 p 1 => z.1.1) (Subgroup.mem_centralizer_iff.mp ((Subgroup.centralizer _).inv_mem (hCx_le_Cy g.1.2)) y rfl)).symm
                  rw [hgy]
                ⟨⟨f, hS2_le f hfy⟩, ⟨finv, hS2_le finv hfinvy⟩,
                  Subtype.ext (by ext w; change (g.1.1.1.1.mulVec ((g.1.1⁻¹).1.1.mulVec w.1)) _ = w.1 _
                                  rw [Matrix.mulVec_mulVec]; have h1 : g.1.1.1.1 * (g.1.1⁻¹).1.1 = 1 :=
                                    congr_arg (fun z : SU3 p 1 => z.1.1) (mul_inv_cancel g.1.1)
                                  rw [h1, Matrix.one_mulVec]),
                  Subtype.ext (by ext w; change ((g.1.1⁻¹).1.1.mulVec (g.1.1.1.1.mulVec w.1)) _ = w.1 _
                                  rw [Matrix.mulVec_mulVec]; have h1 : (g.1.1⁻¹).1.1 * g.1.1.1.1 = 1 :=
                                    congr_arg (fun z : SU3 p 1 => z.1.1) (inv_mul_cancel g.1.1)
                                  rw [h1, Matrix.one_mulVec])⟩
              map_one' := Units.ext (Subtype.ext (by ext w; simp))
              map_mul' := fun g₁ g₂ => Units.ext (Subtype.ext (by
                ext w; change ((g₁.1.1.1.1 * g₂.1.1.1.1).mulVec w.1) _ = (g₁.1.1.1.1.mulVec (g₂.1.1.1.1.mulVec w.1)) _
                rw [Matrix.mulVec_mulVec])) }
          have hemb_inj : Function.Injective embS2 := by
            rw [injective_iff_map_eq_one]; intro g hg
            exact hresW2_inj g fun w hw => congr_arg Subtype.val (LinearMap.congr_fun (congr_arg (fun z : S2ˣ => z.1.1) hg) ⟨w, hw⟩)
          exact isCyclic_of_injective_hom_u inferInstance embS2 hemb_inj
      · exact hdim2_cyclic lam hdim2

end PSU3ConditionF

section PSU3Automorphisms

/-- Entrywise Frobenius automorphism `σ : A ↦ A.map (u3Sig p)` on `SU3J p`. -/
private def u3FrobAut (p : ℕ) [Fact p.Prime] : MulAut (SU3J p) where
  toFun A :=
    ⟨⟨Matrix.map A.1.1 (u3Sig p).toRingHom, by
        change (RingHom.mapMatrix (u3Sig p).toRingHom A.1.1).det = 1
        rw [← RingHom.map_det, A.1.2, map_one]⟩, by
      show (Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ * u3J p *
          Matrix.map (Matrix.map A.1.1 (u3Sig p).toRingHom) (u3Sig p).toRingHom = u3J p
      have hA : A.1.1ᵀ * u3J p * Matrix.map A.1.1 (u3Sig p).toRingHom = u3J p := A.2
      have hmap := congr_arg (fun M => Matrix.map M (u3Sig p).toRingHom) hA
      have hJ : Matrix.map (u3J p) (u3Sig p).toRingHom = u3J p := by
        ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
          simp [u3J]
      have hinv : Matrix.map (Matrix.map A.1.1 (u3Sig p).toRingHom) (u3Sig p).toRingHom = A.1.1 := by
        ext i j; simp [u3Sig_sig]
      have hT : (Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ = Matrix.map A.1.1ᵀ (u3Sig p).toRingHom := by
        ext i j; rfl
      rw [Matrix.map_mul, Matrix.map_mul, hJ, hinv] at hmap
      rw [hT, hinv]; exact hmap⟩
  invFun A :=
    ⟨⟨Matrix.map A.1.1 (u3Sig p).toRingHom, by
        change (RingHom.mapMatrix (u3Sig p).toRingHom A.1.1).det = 1
        rw [← RingHom.map_det, A.1.2, map_one]⟩, by
      show (Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ * u3J p *
          Matrix.map (Matrix.map A.1.1 (u3Sig p).toRingHom) (u3Sig p).toRingHom = u3J p
      have hA : A.1.1ᵀ * u3J p * Matrix.map A.1.1 (u3Sig p).toRingHom = u3J p := A.2
      have hmap := congr_arg (fun M => Matrix.map M (u3Sig p).toRingHom) hA
      have hJ : Matrix.map (u3J p) (u3Sig p).toRingHom = u3J p := by
        ext i j; rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
          simp [u3J]
      have hinv : Matrix.map (Matrix.map A.1.1 (u3Sig p).toRingHom) (u3Sig p).toRingHom = A.1.1 := by
        ext i j; simp [u3Sig_sig]
      have hT : (Matrix.map A.1.1 (u3Sig p).toRingHom)ᵀ = Matrix.map A.1.1ᵀ (u3Sig p).toRingHom := by
        ext i j; rfl
      rw [Matrix.map_mul, Matrix.map_mul, hJ, hinv] at hmap
      rw [hT, hinv]; exact hmap⟩
  left_inv A := Subtype.ext (Subtype.ext (by ext i j; simp [u3Sig_sig]))
  right_inv A := Subtype.ext (Subtype.ext (by ext i j; simp [u3Sig_sig]))
  map_mul' A B := Subtype.ext (Subtype.ext (by
    change Matrix.map (A.1.1 * B.1.1) (u3Sig p).toRingHom =
      Matrix.map A.1.1 (u3Sig p).toRingHom * Matrix.map B.1.1 (u3Sig p).toRingHom
    exact Matrix.map_mul))

private lemma u3FrobAut_invol (p : ℕ) [Fact p.Prime] (A : SU3J p) :
    u3FrobAut p (u3FrobAut p A) = A := (u3FrobAut p).left_inv A

private lemma u3FrobAut_U (p : ℕ) [Fact p.Prime] {u v : U3K p}
    (h : v + u3Sig p v + u * u3Sig p u = 0) :
    u3FrobAut p (u3U p u v h) = u3U p (u3Sig p u) (u3Sig p v) (by
      rw [u3Sig_sig, u3Sig_sig, add_comm (u3Sig p v), mul_comm (u3Sig p u)]; exact h) := by
  apply Subtype.ext; apply Subtype.ext; ext i j
  rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
    simp [u3FrobAut, u3U, u3Sig_sig]

private lemma u3FrobAut_D (p : ℕ) [Fact p.Prime] (x : (U3K p)ˣ) :
    u3FrobAut p (u3D p x) = u3D p (Units.map (u3Sig p).toMonoidHom x) := by
  apply Subtype.ext; apply Subtype.ext; ext i j
  rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
    simp [u3FrobAut, u3D, u3Sig_sig, map_div₀, map_inv₀]

private lemma u3FrobAut_W (p : ℕ) [Fact p.Prime] :
    u3FrobAut p (u3W p) = u3W p := by
  apply Subtype.ext; apply Subtype.ext; ext i j
  rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
    simp [u3FrobAut, u3W]

/-- Surjectivity of the norm `c ↦ c * σ(c)` onto `𝔽_pˣ = {d ∈ (U3K p)ˣ | σ d = d}`. -/
private lemma u3_norm_surj (p : ℕ) [Fact p.Prime] (d : (U3K p)ˣ)
    (hd : u3Sig p (d : U3K p) = (d : U3K p)) :
    ∃ c : (U3K p)ˣ, (c : U3K p) * u3Sig p (c : U3K p) = (d : U3K p) := by
  have hp_prime : p.Prime := Fact.out
  haveI : Fintype (U3K p) := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (U3K p)ˣ)
  have hcard_u : Nat.card (U3K p)ˣ = p ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, u3K_card p]
  have hord_g : orderOf g = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard_u]
  obtain ⟨k, hk⟩ := hg d
  have hpos : 0 < p ^ 2 - 1 := Nat.sub_pos_of_lt (by have := hp_prime.two_le; nlinarith : 1 < p ^ 2)
  let m : ℤ := ((p ^ 2 - 1 : ℕ) : ℤ)
  have hm_pos : 0 < m := Int.natCast_pos.mpr hpos
  let r : ℕ := (k % m).toNat
  have hr_eq : g ^ r = d := by
    have h1 : g ^ (r : ℤ) = g ^ k := by
      dsimp only [r]; rw [Int.toNat_of_nonneg (Int.emod_nonneg k hm_pos.ne')]
      have hdiv := Int.emod_add_mul_ediv k m
      have hgp : g ^ m = 1 := by
        dsimp only [m]; rw [zpow_natCast, ← hord_g, pow_orderOf_eq_one]
      conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hgp, one_zpow, mul_one]
    rw [zpow_natCast] at h1
    exact h1.trans hk
  have hd_pow : d ^ (p - 1) = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
    have h1 : (d : U3K p) ^ p = (d : U3K p) := by rw [← u3Sig_apply]; exact hd
    have h2 : (d : U3K p) ^ (p - 1) * (d : U3K p) = 1 * (d : U3K p) := by
      rw [← pow_succ, Nat.sub_add_cancel hp_prime.one_le, h1, one_mul]
    exact mul_right_cancel₀ d.ne_zero h2
  have hg_pow : g ^ (r * (p - 1)) = 1 := by rw [pow_mul, hr_eq, hd_pow]
  have hdvd : (p ^ 2 - 1) ∣ r * (p - 1) := by
    rw [← hord_g]; exact orderOf_dvd_of_pow_eq_one hg_pow
  have hfac : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    have := hp_prime.one_le; zify [this, show 1 ≤ p ^ 2 by nlinarith]; ring
  rw [hfac] at hdvd
  have hp1_pos : 0 < p - 1 := by have := hp_prime.two_le; omega
  have hdvd2 : (p + 1) ∣ r := (Nat.mul_dvd_mul_iff_right hp1_pos).mp hdvd
  rcases hdvd2 with ⟨t, ht⟩
  refine ⟨g ^ t, ?_⟩
  rw [u3Sig_apply, ← pow_succ', Units.val_pow_eq_pow_val, ← pow_mul, mul_comm t (p + 1), ← ht,
    ← Units.val_pow_eq_pow_val, hr_eq]

/-- For `p + 1 = 2^a`, every norm-1 element `x ∈ (U3K p)ˣ` has a norm-1 cube root `s` (`s^3 = x`). -/
private lemma u3_norm_one_cube_root (p a : ℕ) [Fact p.Prime] (hp : p + 1 = 2 ^ a)
    (x : (U3K p)ˣ) (hx : (x : U3K p) * u3Sig p (x : U3K p) = 1) :
    ∃ s : (U3K p)ˣ, (s : U3K p) * u3Sig p (s : U3K p) = 1 ∧ s ^ 3 = x := by
  have hx_pow : x ^ (2 ^ a) = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one, ← hp, pow_succ', ← u3Sig_apply]
    exact hx
  have hcop : Nat.Coprime 3 (2 ^ a) :=
    ((Nat.coprime_primes Nat.prime_three Nat.prime_two).mpr (by decide)).pow_right a
  have hpos : 0 < 2 ^ a := pow_pos (by decide) a
  haveI : NeZero (2 ^ a) := ⟨hpos.ne'⟩
  have hu : IsUnit (3 : ZMod (2 ^ a)) := (ZMod.isUnit_iff_coprime 3 (2 ^ a)).mpr hcop
  let k : ℕ := ((hu.unit⁻¹ : (ZMod (2 ^ a))ˣ) : ZMod (2 ^ a)).val
  have h3k_mod : (3 * k) % (2 ^ a) = 1 % (2 ^ a) := by
    have hmul : (3 : ZMod (2 ^ a)) * (k : ZMod (2 ^ a)) = 1 := by
      dsimp only [k]; rw [ZMod.natCast_zmod_val]; exact hu.mul_val_inv
    have hmul' : ((3 * k : ℕ) : ZMod (2 ^ a)) = ((1 : ℕ) : ZMod (2 ^ a)) := by
      simpa [Nat.cast_mul] using hmul
    have hval := congr_arg ZMod.val hmul'
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
  refine ⟨x ^ k, ?_, ?_⟩
  · rw [Units.val_pow_eq_pow_val, map_pow, ← mul_pow, hx, one_pow]
  · rw [← pow_mul, mul_comm k 3]
    have hdiv := Nat.div_add_mod (3 * k) (2 ^ a)
    have hdiv1 := Nat.div_add_mod 1 (2 ^ a)
    calc x ^ (3 * k) = x ^ (2 ^ a * (3 * k / 2 ^ a) + (3 * k) % 2 ^ a) := by rw [hdiv]
      _ = (x ^ (2 ^ a)) ^ (3 * k / 2 ^ a) * x ^ ((3 * k) % 2 ^ a) := by rw [pow_add, pow_mul]
      _ = x ^ (1 % 2 ^ a) := by rw [hx_pow, one_pow, one_mul, h3k_mod]
      _ = (x ^ (2 ^ a)) ^ (1 / 2 ^ a) * x ^ (1 % 2 ^ a) := by rw [hx_pow, one_pow, one_mul]
      _ = x ^ (2 ^ a * (1 / 2 ^ a) + 1 % 2 ^ a) := by rw [pow_add, pow_mul]
      _ = x := by rw [hdiv1, pow_one]

/-- For `p` odd prime with `p + 1 = 2^a`, `x ↦ x^2 / σ(x)` is injective on `(U3K p)ˣ`. -/
private lemma u3_alpha_inj (p a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp : p + 1 = 2 ^ a) :
    Function.Injective (fun x : (U3K p)ˣ => (x : U3K p) ^ 2 / u3Sig p (x : U3K p)) := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hcop : Nat.Coprime (p - 2) (p ^ 2 - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hq1 : q ∣ p - 2 := hq_dvd.trans (Nat.gcd_dvd_left _ _)
    have hq2 : q ∣ p ^ 2 - 1 := hq_dvd.trans (Nat.gcd_dvd_right _ _)
    have hrel : p ^ 2 - 1 = (p - 2) * (p + 2) + 3 := by
      zify [show 1 ≤ p ^ 2 by nlinarith, show 2 ≤ p by omega]; ring
    have hq3 : q ∣ 3 := by
      rw [hrel] at hq2
      exact (Nat.dvd_add_right (hq1.mul_right (p + 2))).mp hq2
    have hq_eq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_three).mp hq3
    subst hq_eq3
    have h3_p1 : 3 ∣ p + 1 := by
      have : p + 1 = (p - 2) + 3 := by omega
      rw [this]; exact dvd_add hq1 (dvd_refl 3)
    rw [hp] at h3_p1
    exact (by decide : ¬ 3 ∣ 2) (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3_p1)
  haveI : Fintype (U3K p) := Fintype.ofFinite _
  intro x y hxy
  have hz : ((x * y⁻¹ : (U3K p)ˣ) : U3K p) ^ 2 / u3Sig p ((x * y⁻¹ : (U3K p)ˣ) : U3K p) = 1 := by
    have hσx : u3Sig p (x : U3K p) ≠ 0 := fun h => x.ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))
    have hσy : u3Sig p (y : U3K p) ≠ 0 := fun h => y.ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, mul_pow, inv_pow]
    field_simp [x.ne_zero, y.ne_zero, hσx, hσy] at hxy ⊢
    linear_combination hxy
  set z : (U3K p)ˣ := x * y⁻¹
  have hz_pm2 : z ^ (p - 2) = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hσz : u3Sig p (z : U3K p) ≠ 0 := fun h => z.ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))
    have h1 : (z : U3K p) ^ 2 = (z : U3K p) ^ p := by
      rw [← u3Sig_apply]; exact (div_eq_one_iff_eq hσz).mp hz
    have h2 : (z : U3K p) ^ (p - 2) * (z : U3K p) ^ 2 = 1 * (z : U3K p) ^ 2 := by
      rw [← pow_add, show p - 2 + 2 = p by omega, ← h1, one_mul]
    exact mul_right_cancel₀ (pow_ne_zero 2 z.ne_zero) h2
  have hz_card : z ^ (p ^ 2 - 1) = 1 := by
    have hcard_u : Nat.card (U3K p)ˣ = p ^ 2 - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, u3K_card p]
    rw [← hcard_u, Nat.card_eq_fintype_card]; exact pow_card_eq_one
  have hz1 : z = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz_pm2) (orderOf_dvd_of_pow_eq_one hz_card)))
  exact mul_inv_eq_one.mp hz1

/-- Any additive endomorphism of `U3K p` fixing `1` and `i` (with `i^2 = -1, σ i = -i`) is the identity. -/
private lemma u3_fixed_span (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (i : U3K p)
    (hi2 : i ^ 2 = -1) (hσi : u3Sig p i = -i)
    (L : U3K p →+ U3K p) (hL1 : L 1 = 1) (hLi : L i = i) :
    ∀ u : U3K p, L u = u := by
  have hp_prime : p.Prime := Fact.out
  have h2ne : (2 : U3K p) ≠ 0 := u3_two_ne_zero p hp2
  have hi_ne : i ≠ 0 := fun h => by rw [h, zero_pow two_ne_zero] at hi2; exact zero_ne_one (by linear_combination -hi2)
  -- Every c ∈ U3K p with σ c = c is a Nat cast (k : U3K p) for some k : ℕ!
  have hfixed_nat : ∀ c : U3K p, u3Sig p c = c → ∃ k : ℕ, (k : U3K p) = c := by
    -- The polynomial X^p - X has at most p roots in U3K p, and the p distinct casts {0, ..., p-1} are all roots!
    let P : Polynomial (U3K p) := Polynomial.X ^ p - Polynomial.X
    have hP_ne0 : P ≠ 0 := fun h0 => by
      have hc := congr_arg (fun q : Polynomial (U3K p) => q.coeff p) h0
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, hp_prime.ne_one, hp_prime.ne_one.symm] at hc
    have hP_deg : P.natDegree ≤ p := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_X_pow]
      · rw [Polynomial.natDegree_X]; exact hp_prime.one_le
    let S : Finset (U3K p) := Finset.univ.image (fun k : Fin p => (k.val : U3K p))
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have hch : CharP (U3K p) p := inferInstance
        have hd : (a.val : ZMod p) = (b.val : ZMod p) := by
          have := (ZMod.castHom (dvd_refl p) (U3K p)).injective
          exact this (by simpa using hab)
        have hv := congr_arg ZMod.val hd
        rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv
        exact Fin.ext hv
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      have hcast : ((k.val : U3K p) ^ p) = (k.val : U3K p) := by
        have h1 := congr_arg (ZMod.castHom (dvd_refl p) (U3K p)) (ZMod.pow_card (k.val : ZMod p))
        rw [map_pow, map_natCast] at h1; exact h1
      rw [hcast, sub_self]
    have hroots_le : P.roots.toFinset.card ≤ p :=
      (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hP_deg)
    have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (by omega)
    intro c hc
    have hc_root : c ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← u3Sig_apply, hc, sub_self]
    rw [← hS_eq] at hc_root
    rcases Finset.mem_image.mp hc_root with ⟨k, _, hk⟩
    exact ⟨k.val, hk⟩
  have hL_fixed : ∀ c x : U3K p, u3Sig p c = c → L (c * x) = c * L x := fun c x hc => by
    obtain ⟨k, rfl⟩ := hfixed_nat c hc
    have h1 : (k : U3K p) * x = k • x := (nsmul_eq_mul k x).symm
    have h2 : (k : U3K p) * L x = k • L x := (nsmul_eq_mul k (L x)).symm
    rw [h1, h2, map_nsmul]
  intro u
  let c1 : U3K p := (u + u3Sig p u) * 2⁻¹
  let c2 : U3K p := (u - u3Sig p u) * (2 * i)⁻¹
  have hc1 : u3Sig p c1 = c1 := by
    dsimp only [c1]; simp only [map_mul, map_add, map_inv₀, map_ofNat, u3Sig_sig, add_comm]
  have hc2 : u3Sig p c2 = c2 := by
    dsimp only [c2]; simp only [map_mul, map_sub, map_inv₀, map_ofNat, u3Sig_sig, hσi]
    field_simp [h2ne, hi_ne]; ring
  have hu_eq : u = c1 * 1 + c2 * i := by
    dsimp only [c1, c2]; field_simp [h2ne, hi_ne]; ring
  rw [hu_eq, map_add, hL_fixed c1 1 hc1, hL_fixed c2 i hc2, hL1, hLi]

/-- `Z(SU3J p) = ⊥` when `p + 1 = 2^a` (`p` odd prime, so `gcd(3, p + 1) = 1`). -/
private lemma u3_center_trivial (p a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp : p + 1 = 2 ^ a) :
    Subgroup.center (SU3J p) = ⊥ := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have h2ne : (2 : U3K p) ≠ 0 := u3_two_ne_zero p hp2
  rw [eq_bot_iff]; intro A hA
  have hcomm := Subgroup.mem_center_iff.mp hA
  haveI : Fintype (U3K p) := Fintype.ofFinite _
  obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := (U3K p)ˣ)
  have hord_g0 : orderOf g0 = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, u3K_card p]
  have hσg0_ne : u3Sig p (g0 : U3K p) ≠ 0 := fun h => g0.ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))
  have hp2_sub : p ^ 2 - 1 + 1 = p ^ 2 := Nat.sub_add_cancel (by nlinarith)
  -- The three diagonal entries of D(g0) are pairwise distinct!
  have hd01 : (g0 : U3K p) ≠ u3Sig p (g0 : U3K p) / (g0 : U3K p) := fun h => by
    have h1 : g0 ^ (p - 2) = 1 := by
      apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
      have h2 : (g0 : U3K p) ^ 2 = (g0 : U3K p) ^ p := by
        rw [← u3Sig_apply]; field_simp [g0.ne_zero] at h; linear_combination h
      have h3 : (g0 : U3K p) ^ (p - 2) * (g0 : U3K p) ^ 2 = 1 * (g0 : U3K p) ^ 2 := by
        rw [← pow_add, show p - 2 + 2 = p by omega, ← h2, one_mul]
      exact mul_right_cancel₀ (pow_ne_zero 2 g0.ne_zero) h3
    have hdvd := orderOf_dvd_of_pow_eq_one h1; rw [hord_g0] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hsub : p - 2 + 2 = p := by omega
    nlinarith
  have hd02 : (g0 : U3K p) ≠ (u3Sig p (g0 : U3K p))⁻¹ := fun h => by
    have h1 : g0 ^ (p + 1) = 1 := by
      apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one, pow_succ', ← u3Sig_apply]
      field_simp [hσg0_ne] at h; linear_combination h
    have hdvd := orderOf_dvd_of_pow_eq_one h1; rw [hord_g0] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd; nlinarith
  have hd12 : u3Sig p (g0 : U3K p) / (g0 : U3K p) ≠ (u3Sig p (g0 : U3K p))⁻¹ := fun h => by
    have h1 : g0 ^ (2 * p - 1) = 1 := by
      apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
      have h2 : (g0 : U3K p) ^ (2 * p) = (g0 : U3K p) := by
        rw [mul_comm, pow_mul, ← u3Sig_apply]; field_simp [g0.ne_zero, hσg0_ne] at h; linear_combination h
      have h3 : (g0 : U3K p) ^ (2 * p - 1) * (g0 : U3K p) = 1 * (g0 : U3K p) := by
        rw [← pow_succ, show 2 * p - 1 + 1 = 2 * p by omega, h2, one_mul]
      exact mul_right_cancel₀ g0.ne_zero h3
    have hdvd := orderOf_dvd_of_pow_eq_one h1; rw [hord_g0] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hsub : 2 * p - 1 + 1 = 2 * p := by omega
    nlinarith
  -- Commuting with D(g0) forces A to be diagonal!
  have hAD := congr_arg (fun z : SU3J p => z.1.1) (hcomm (u3D p g0))
  have hdiag : ∀ i j : Fin 3, i ≠ j → A.1.1 i j = 0 := by
    intro i j hij
    have he := congr_fun (congr_fun hAD i) j
    simp only [Subgroup.coe_mul, u3_val_mul] at he
    rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
      try exact absurd rfl hij
    all_goals
      simp only [u3D, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, zero_ne_one, one_ne_zero,
        show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide,
        mul_zero, zero_mul, add_zero, zero_add] at he
    · exact (mul_eq_zero.mp (by linear_combination he : ((g0 : U3K p) - u3Sig p (g0 : U3K p) / (g0 : U3K p)) * A.1.1 0 1 = 0)).resolve_left (sub_ne_zero.mpr hd01)
    · exact (mul_eq_zero.mp (by linear_combination he : ((g0 : U3K p) - (u3Sig p (g0 : U3K p))⁻¹) * A.1.1 0 2 = 0)).resolve_left (sub_ne_zero.mpr hd02)
    · exact (mul_eq_zero.mp (by linear_combination -he : ((g0 : U3K p) - u3Sig p (g0 : U3K p) / (g0 : U3K p)) * A.1.1 1 0 = 0)).resolve_left (sub_ne_zero.mpr hd01)
    · exact (mul_eq_zero.mp (by linear_combination he : (u3Sig p (g0 : U3K p) / (g0 : U3K p) - (u3Sig p (g0 : U3K p))⁻¹) * A.1.1 1 2 = 0)).resolve_left (sub_ne_zero.mpr hd12)
    · exact (mul_eq_zero.mp (by linear_combination -he : ((g0 : U3K p) - (u3Sig p (g0 : U3K p))⁻¹) * A.1.1 2 0 = 0)).resolve_left (sub_ne_zero.mpr hd02)
    · exact (mul_eq_zero.mp (by linear_combination -he : (u3Sig p (g0 : U3K p) / (g0 : U3K p) - (u3Sig p (g0 : U3K p))⁻¹) * A.1.1 2 1 = 0)).resolve_left (sub_ne_zero.mpr hd12)
  -- Commuting with U(1, -1/2) gives A 0 0 = A 1 1 = A 2 2!
  have h12 : -(2 : U3K p)⁻¹ + u3Sig p (-(2 : U3K p)⁻¹) + 1 * u3Sig p 1 = 0 := by
    simp only [map_neg, map_inv₀, map_ofNat, map_one, mul_one]; field_simp [h2ne]; ring
  have hAU := congr_arg (fun z : SU3J p => z.1.1) (hcomm (u3U p 1 (-(2 : U3K p)⁻¹) h12))
  have h01_eq : A.1.1 0 0 = A.1.1 1 1 := by
    have he := congr_fun (congr_fun hAU 0) 1
    simp only [Subgroup.coe_mul, u3_val_mul] at he
    simp only [u3U, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hdiag 0 1 (by decide), hdiag 0 2 (by decide),
      hdiag 1 0 (by decide), hdiag 2 0 (by decide), hdiag 1 2 (by decide), hdiag 2 1 (by decide),
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at he
    exact he.symm
  have h12_eq : A.1.1 1 1 = A.1.1 2 2 := by
    have he := congr_fun (congr_fun hAU 1) 2
    simp only [Subgroup.coe_mul, u3_val_mul] at he
    simp only [u3U, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_one, hdiag 0 1 (by decide), hdiag 0 2 (by decide),
      hdiag 1 0 (by decide), hdiag 2 0 (by decide), hdiag 1 2 (by decide), hdiag 2 1 (by decide),
      mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_mul, mul_one, one_mul] at he
    linear_combination he
  -- Now A = c • 1 with c^3 = det A = 1 and c * σ(c) = 1 (from Aᵀ J σ(A) = J at (1, 1))!
  set c : U3K p := A.1.1 0 0
  have hc3 : c ^ 3 = 1 := by
    have hdet := A.1.2
    rw [Matrix.det_fin_three, hdiag 0 1 (by decide), hdiag 0 2 (by decide), hdiag 1 0 (by decide),
      hdiag 2 0 (by decide), hdiag 1 2 (by decide), hdiag 2 1 (by decide), ← h12_eq, ← h01_eq] at hdet
    linear_combination hdet
  have hc_norm : c * u3Sig p c = 1 := by
    have hJ := congr_fun (congr_fun A.2 1) 1
    simp only [u3J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hdiag 0 1 (by decide), hdiag 0 2 (by decide),
      hdiag 1 0 (by decide), hdiag 2 0 (by decide), hdiag 1 2 (by decide), hdiag 2 1 (by decide),
      ← h01_eq, map_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at hJ
    exact hJ
  have hc_ne : c ≠ 0 := fun h => by rw [h, zero_mul] at hc_norm; exact zero_ne_one hc_norm
  let cu : (U3K p)ˣ := Units.mk0 c hc_ne
  have hcu3 : cu ^ 3 = 1 := Units.ext (by simpa [cu] using hc3)
  have hcu2a : cu ^ (2 ^ a) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one, ← hp, pow_succ', ← u3Sig_apply]; exact hc_norm)
  have hcop : Nat.Coprime 3 (2 ^ a) :=
    ((Nat.coprime_primes Nat.prime_three Nat.prime_two).mpr (by decide)).pow_right a
  have hcu1 : cu = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hcu3) (orderOf_dvd_of_pow_eq_one hcu2a)))
  have hc1 : c = 1 := congr_arg Units.val hcu1
  rw [Subgroup.mem_bot]; apply Subtype.ext; apply Subtype.ext; ext i j
  rcases fin3_cases_u i with rfl | rfl | rfl <;> rcases fin3_cases_u j with rfl | rfl | rfl <;>
    simp [hdiag 0 1 (by decide), hdiag 0 2 (by decide), hdiag 1 0 (by decide),
      hdiag 2 0 (by decide), hdiag 1 2 (by decide), hdiag 2 1 (by decide), ← h12_eq, ← h01_eq, c, hc1]

set_option maxHeartbeats 4000000 in
/-- **Automorphisms of `SU3J p` (`p + 1 = 2^a`, `p` odd prime)**: every automorphism is inner or
inner composed with entrywise Frobenius `u3FrobAut p`. -/
private lemma aut_SU3J_mersenne (p a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp : p + 1 = 2 ^ a)
    (φ : MulAut (SU3J p)) :
    (∃ A : SU3J p, φ = MulAut.conj A) ∨
    (∃ A : SU3J p, φ = (MulAut.conj A).trans (u3FrobAut p)) := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have h2ne : (2 : U3K p) ≠ 0 := u3_two_ne_zero p hp2
  haveI : Fintype (U3K p) := Fintype.ofFinite _
  -- Step 1: Sylow p-subgroup conjugacy ⇒ φ1 stabilizes u3P p!
  have hP_ppart : Nat.card (u3P p) = pPart p (Nat.card (SU3J p)) := by
    rw [u3P_card p hp2, su3J_card p hp2]; unfold pPart
    have hnd1 : ¬ p ∣ (p ^ 2 - 1) := fun hd => by
      have hd1 : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
      have hsub : p ∣ p ^ 2 - (p ^ 2 - 1) := Nat.dvd_sub hd1 hd
      rw [Nat.sub_sub_self (by nlinarith : 1 ≤ p ^ 2)] at hsub
      exact hp_prime.not_dvd_one hsub
    have hnd2 : ¬ p ∣ (p ^ 3 + 1) := fun hd => by
      have hd1 : p ∣ p ^ 3 := dvd_pow_self p (by decide)
      exact hp_prime.not_dvd_one ((Nat.dvd_add_right hd1).mp hd)
    have hnd : ¬ p ∣ (p ^ 2 - 1) * (p ^ 3 + 1) := fun h => (hp_prime.dvd_mul.mp h).elim hnd1 hnd2
    have hpos1 : (p ^ 2 - 1) * (p ^ 3 + 1) ≠ 0 :=
      mul_ne_zero (Nat.sub_ne_zero_of_lt (by nlinarith : 1 < p ^ 2)) (by positivity)
    rw [mul_assoc, Nat.factorization_mul (pow_ne_zero 3 hp_prime.ne_zero) hpos1, Finsupp.add_apply,
      Nat.Prime.factorization_pow hp_prime, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  have hP_pgrp : IsPGroup p (u3P p) := IsPGroup.of_card (u3P_card p hp2)
  let P0 : Sylow p (SU3J p) := u3SylowOfCardEqPPart (u3P p) hP_pgrp hP_ppart
  have hφP_card : Nat.card ((u3P p).map φ.toMonoidHom) = p ^ 3 := by
    rw [← Nat.card_congr ((u3P p).equivMapOfInjective φ.toMonoidHom φ.injective).toEquiv, u3P_card p hp2]
  have hφP_ppart : Nat.card ((u3P p).map φ.toMonoidHom) = pPart p (Nat.card (SU3J p)) := by
    rw [hφP_card, ← u3P_card p hp2, hP_ppart]
  let P1 : Sylow p (SU3J p) := u3SylowOfCardEqPPart ((u3P p).map φ.toMonoidHom) (IsPGroup.of_card hφP_card) hφP_ppart
  obtain ⟨A1, hA1⟩ := MulAction.exists_smul_eq (SU3J p) P1 P0
  let φ1 : MulAut (SU3J p) := φ.trans (MulAut.conj A1)
  have hφ1_P : ∀ x : SU3J p, x ∈ u3P p ↔ φ1 x ∈ u3P p := fun x => by
    have hsub : (P0 : Subgroup (SU3J p)) = u3P p := rfl
    have hsub1 : (P1 : Subgroup (SU3J p)) = (u3P p).map φ.toMonoidHom := rfl
    have hmem_iff : φ1 x ∈ (P0 : Subgroup (SU3J p)) ↔ x ∈ u3P p := by
      rw [← hA1, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hsub1]
      change A1⁻¹ * (A1 * φ x * A1⁻¹) * A1 ∈ (u3P p).map φ.toMonoidHom ↔ x ∈ u3P p
      rw [show A1⁻¹ * (A1 * φ x * A1⁻¹) * A1 = φ x by group]
      exact ⟨by rintro ⟨y, hy, hyx⟩; exact φ.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    exact hmem_iff.symm
  -- Step 2: N_{SU3J}(u3P p) = u3B p ⇒ φ1 stabilizes u3B p!
  obtain ⟨⟨i, hi2, hσi⟩, ⟨b_norm, hb_norm⟩⟩ := u3_exists_i_and_norm_neg_one p a hp2 hp
  have hi_ne : i ≠ 0 := fun h => by rw [h, zero_pow two_ne_zero] at hi2; exact zero_ne_one (by linear_combination -hi2)
  have hi_h : i + u3Sig p i + 0 * u3Sig p 0 = 0 := by rw [hσi]; ring
  have hnorm_P : ∀ g : SU3J p, (∀ x ∈ u3P p, g * x * g⁻¹ ∈ u3P p) ↔ g ∈ u3B p := fun g => by
    constructor
    · intro hg
      by_contra hnotB
      rcases su3J_bruhat p hp2 g with hB | ⟨b_b, u2, v2, h2, rfl⟩
      · exact hnotB hB
      · rcases b_b.2 with ⟨u1, v1, h1, lam, hb_eq⟩
        have hmem := hg (u3U p 0 i hi_h) ⟨0, i, hi_h, rfl⟩
        rw [hb_eq] at hmem
        -- Since u3U u1 v1 * u3D lam ∈ u3B p normalizes u3P p, w_J * (u3U u2 v2 * u3U 0 i * u3U u2 v2⁻¹) * w_J ∈ u3P p!
        have hB_norm : ∀ (b : SU3J p), b ∈ u3B p → ∀ x ∈ u3P p, b * x * b⁻¹ ∈ u3P p := by
          rintro _ ⟨ub, vb, hb, lb, rfl⟩ _ ⟨ux, vx, hx, rfl⟩
          have h1' : u3U p ub vb hb * u3D p lb * u3U p ux vx hx * (u3U p ub vb hb * u3D p lb)⁻¹ =
              u3U p ub vb hb * (u3D p lb * u3U p ux vx hx * (u3D p lb)⁻¹) * (u3U p ub vb hb)⁻¹ := by group
          rw [h1', u3D_conj_U]
          exact (u3P p).mul_mem ((u3P p).mul_mem ⟨ub, vb, hb, rfl⟩ ⟨_, _, _, rfl⟩) ((u3P p).inv_mem ⟨ub, vb, hb, rfl⟩)
        have hBinv : (u3U p u1 v1 h1 * u3D p lam)⁻¹ ∈ u3B p := (u3B p).inv_mem ⟨u1, v1, h1, lam, rfl⟩
        have hW_mem := hB_norm _ hBinv _ hmem
        have hU0i_comm : u3U p u2 v2 h2 * u3U p 0 i hi_h * (u3U p u2 v2 h2)⁻¹ = u3U p 0 i hi_h := by
          rw [u3U_mul, u3U_inv, u3U_mul]
          apply Subtype.ext; apply Subtype.ext; ext r s
          rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
            simp [u3U] <;> linear_combination h2
        have hconj_eq : (u3U p u1 v1 h1 * u3D p lam)⁻¹ *
            ((u3U p u1 v1 h1 * u3D p lam * u3W p * u3U p u2 v2 h2) * u3U p 0 i hi_h *
              (u3U p u1 v1 h1 * u3D p lam * u3W p * u3U p u2 v2 h2)⁻¹) *
            (u3U p u1 v1 h1 * u3D p lam) = u3W p * u3U p 0 i hi_h * u3W p := by
          have hW_inv := u3W_inv p
          calc _ = u3W p * (u3U p u2 v2 h2 * u3U p 0 i hi_h * (u3U p u2 v2 h2)⁻¹) * (u3W p)⁻¹ := by group
            _ = u3W p * u3U p 0 i hi_h * u3W p := by rw [hU0i_comm, hW_inv]
        rw [inv_inv] at hW_mem
        rw [hconj_eq] at hW_mem
        rcases hW_mem with ⟨u3, v3, h3, hW_eq⟩
        have h20 := congr_fun (congr_fun (congr_arg (fun z : SU3J p => z.1.1) hW_eq) 2) 0
        have hLHS20 : (u3W p * u3U p 0 i hi_h * u3W p).1.1 2 0 = i := by
          simp only [Subgroup.coe_mul, u3_val_mul]
          simp [u3W, u3U, Matrix.mul_apply, Fin.sum_univ_three]
        have hRHS20 : (u3U p u3 v3 h3).1.1 2 0 = 0 := by simp [u3U]
        rw [hLHS20, hRHS20] at h20
        exact hi_ne h20
    · rintro ⟨ub, vb, hb, lb, rfl⟩ _ ⟨ux, vx, hx, rfl⟩
      have h1' : u3U p ub vb hb * u3D p lb * u3U p ux vx hx * (u3U p ub vb hb * u3D p lb)⁻¹ =
          u3U p ub vb hb * (u3D p lb * u3U p ux vx hx * (u3D p lb)⁻¹) * (u3U p ub vb hb)⁻¹ := by group
      rw [h1', u3D_conj_U]
      exact (u3P p).mul_mem ((u3P p).mul_mem ⟨ub, vb, hb, rfl⟩ ⟨_, _, _, rfl⟩) ((u3P p).inv_mem ⟨ub, vb, hb, rfl⟩)
  have hφ1_B : ∀ g : SU3J p, g ∈ u3B p ↔ φ1 g ∈ u3B p := fun g => by
    rw [← hnorm_P g, ← hnorm_P (φ1 g)]
    constructor
    · intro h x hx
      have hpre : φ1.symm x ∈ u3P p := (hφ1_P _).mpr (by simpa using hx)
      have h1 := (hφ1_P _).mp (h _ hpre)
      simpa [map_mul, map_inv] using h1
    · intro h x hx
      have h1 := h (φ1 x) ((hφ1_P x).mp hx)
      exact (hφ1_P _).mpr (by simpa [map_mul, map_inv] using h1)
  -- Step 3: Conjugate φ1 by U0 ∈ u3P p so φ2 stabilizes u3T p!
  obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := (U3K p)ˣ)
  have hord_g0 : orderOf g0 = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, u3K_card p]
  obtain ⟨u0, v0, h0, y0, hy0_eq⟩ := (hφ1_B (u3D p g0)).mp ⟨0, 0, by simp, g0, by rw [u3U_zero, one_mul]⟩
  -- Show orderOf y0 = p^2 - 1 (via projection B → (U3K p)ˣ whose kernel is P of order p^3)!
  let u3D_hom : (U3K p)ˣ →* SU3J p :=
    { toFun := u3D p
      map_one' := u3D_one p
      map_mul' := fun x y => (u3D_mul p x y).symm }
  have hord_y0 : orderOf y0 = p ^ 2 - 1 := by
    have hD_ord : orderOf (u3D p g0) = p ^ 2 - 1 := by
      rw [← hord_g0]
      exact orderOf_injective u3D_hom (u3D_inj p) g0
    have hφ1_ord : orderOf (φ1 (u3D p g0)) = p ^ 2 - 1 := by
      change orderOf (φ1.toMonoidHom (u3D p g0)) = p ^ 2 - 1
      rw [orderOf_injective φ1.toMonoidHom φ1.injective, hD_ord]
    -- Upper bound: orderOf y0 ∣ p^2 - 1 (since |(U3K p)ˣ| = p^2 - 1)!
    have hdvd_up : orderOf y0 ∣ p ^ 2 - 1 := by
      have hcard_u : Nat.card (U3K p)ˣ = p ^ 2 - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, u3K_card p]
      rw [← hcard_u, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    -- Lower bound: (φ1 (u3D p g0)) ^ (orderOf y0) ∈ u3P p, so (p^2 - 1) ∣ orderOf y0 * p^3, hence (p^2 - 1) ∣ orderOf y0!
    have hpow_P : ∀ n : ℕ, ∃ (un vn : U3K p) (hn : vn + u3Sig p vn + un * u3Sig p un = 0),
        (u3U p u0 v0 h0 * u3D p y0) ^ n = u3U p un vn hn * u3D p (y0 ^ n) := fun n => by
      induction n with
      | zero => exact ⟨0, 0, by simp, by rw [pow_zero, pow_zero, u3U_zero, u3D_one, mul_one]⟩
      | succ n ih =>
        rcases ih with ⟨un, vn, hn, heq⟩
        rw [pow_succ, heq]
        have hstep : u3U p un vn hn * u3D p (y0 ^ n) * (u3U p u0 v0 h0 * u3D p y0) =
            u3U p un vn hn * (u3D p (y0 ^ n) * u3U p u0 v0 h0 * (u3D p (y0 ^ n))⁻¹) * (u3D p (y0 ^ n) * u3D p y0) := by group
        rw [hstep, u3D_conj_U, u3U_mul, u3D_mul, ← pow_succ]
        exact ⟨_, _, _, rfl⟩
    rcases hpow_P (orderOf y0) with ⟨un, vn, hn, hpow_eq⟩
    rw [pow_orderOf_eq_one, u3D_one, mul_one, ← hy0_eq] at hpow_eq
    have hpow_in_P : (φ1 (u3D p g0)) ^ (orderOf y0) ∈ u3P p := ⟨un, vn, hn, hpow_eq⟩
    have hpow_p3 : ((φ1 (u3D p g0)) ^ (orderOf y0)) ^ (p ^ 3) = 1 := by
      have hcardP : Fintype.card (u3P p) = p ^ 3 := by
        rw [← Nat.card_eq_fintype_card, u3P_card p hp2]
      have := pow_card_eq_one (x := (⟨(φ1 (u3D p g0)) ^ (orderOf y0), hpow_in_P⟩ : u3P p))
      rw [hcardP] at this; exact congr_arg Subtype.val this
    rw [← pow_mul] at hpow_p3
    have hdvd_lo : (p ^ 2 - 1) ∣ orderOf y0 * p ^ 3 := by
      rw [← hφ1_ord]; exact orderOf_dvd_of_pow_eq_one hpow_p3
    have hcop : Nat.Coprime (p ^ 2 - 1) (p ^ 3) := by
      refine (Nat.Coprime.pow_right 3 ?_)
      rw [Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]
      intro hd
      have hsub : p ∣ p ^ 2 - (p ^ 2 - 1) := Nat.dvd_sub (dvd_pow_self p two_ne_zero) hd
      rw [Nat.sub_sub_self (by nlinarith : 1 ≤ p ^ 2)] at hsub
      exact hp_prime.not_dvd_one hsub
    exact Nat.dvd_antisymm hdvd_up (hcop.dvd_of_dvd_mul_right hdvd_lo)
  have hσy0_ne : u3Sig p (y0 : U3K p) ≠ 0 := fun h => y0.ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))
  let α0 : U3K p := (y0 : U3K p) ^ 2 / u3Sig p (y0 : U3K p)
  let β0 : U3K p := (y0 : U3K p) * u3Sig p (y0 : U3K p)
  have hα0_ne1 : α0 ≠ 1 := fun h => by
    have h1 : y0 ^ (p - 2) = 1 := by
      apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
      have h2 : (y0 : U3K p) ^ 2 = (y0 : U3K p) ^ p := by
        rw [← u3Sig_apply]; exact (div_eq_one_iff_eq hσy0_ne).mp h
      have h3 : (y0 : U3K p) ^ (p - 2) * (y0 : U3K p) ^ 2 = 1 * (y0 : U3K p) ^ 2 := by
        rw [← pow_add, show p - 2 + 2 = p by omega, ← h2, one_mul]
      exact mul_right_cancel₀ (pow_ne_zero 2 y0.ne_zero) h3
    have hdvd := orderOf_dvd_of_pow_eq_one h1; rw [hord_y0] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    zify [show 1 ≤ p ^ 2 by nlinarith, show 2 ≤ p by omega] at hle; nlinarith
  have hβ0_ne1 : β0 ≠ 1 := fun h => by
    have h1 : y0 ^ (p + 1) = 1 := by
      apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one, pow_succ', ← u3Sig_apply]; exact h
    have hdvd := orderOf_dvd_of_pow_eq_one h1; rw [hord_y0] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    zify [show 1 ≤ p ^ 2 by nlinarith] at hle; nlinarith
  -- Step 3a: conjugate by U(a_c, b_c) to kill the u-entry of U(u0, v0) * D(y0)!
  let a_c : U3K p := u0 / (α0 - 1)
  let b_c : U3K p := -(a_c * u3Sig p a_c) * 2⁻¹
  have hbc : b_c + u3Sig p b_c + a_c * u3Sig p a_c = 0 := by
    dsimp only [b_c]; simp only [map_mul, map_neg, map_inv₀, map_ofNat, u3Sig_sig]
    field_simp [h2ne]; ring
  have hconj1 : ∃ (w0 : U3K p) (hw0 : w0 + u3Sig p w0 + 0 * u3Sig p 0 = 0),
      u3U p a_c b_c hbc * (u3U p u0 v0 h0 * u3D p y0) * (u3U p a_c b_c hbc)⁻¹ =
        u3U p 0 w0 hw0 * u3D p y0 := by
    have hrearr : u3U p a_c b_c hbc * (u3U p u0 v0 h0 * u3D p y0) * (u3U p a_c b_c hbc)⁻¹ =
        u3U p a_c b_c hbc * u3U p u0 v0 h0 * (u3D p y0 * (u3U p a_c b_c hbc)⁻¹ * (u3D p y0)⁻¹) * u3D p y0 := by group
    rw [hrearr, u3U_inv, u3D_conj_U, u3U_mul, u3U_mul]
    have hu_zero : a_c + u0 + α0 * -a_c = 0 := by
      dsimp only [a_c]; field_simp [sub_ne_zero.mpr hα0_ne1]; ring
    refine ⟨b_c + v0 - a_c * u3Sig p u0 + β0 * u3Sig p b_c - (a_c + u0) * u3Sig p (α0 * -a_c), ?_, ?_⟩
    · simp only [zero_mul, add_zero]
      have hfull : (b_c + v0 - a_c * u3Sig p u0 + β0 * u3Sig p b_c - (a_c + u0) * u3Sig p (α0 * -a_c)) +
          u3Sig p (b_c + v0 - a_c * u3Sig p u0 + β0 * u3Sig p b_c - (a_c + u0) * u3Sig p (α0 * -a_c)) +
          (a_c + u0 + α0 * -a_c) * u3Sig p (a_c + u0 + α0 * -a_c) = 0 := by
        have h2 : β0 * u3Sig p b_c + u3Sig p (β0 * u3Sig p b_c) + (α0 * -a_c) * u3Sig p (α0 * -a_c) = 0 := by
          have hσβ : u3Sig p β0 = β0 := by dsimp only [β0]; simp [u3Sig_sig, mul_comm]
          have hα_norm : α0 * u3Sig p α0 = β0 := by
            have hy0_ne : (y0 : U3K p) ≠ 0 := y0.ne_zero
            dsimp only [α0, β0]; simp only [map_div₀, map_pow, u3Sig_sig]
            field_simp [hy0_ne, hσy0_ne]
          simp only [map_mul, map_neg, u3Sig_sig, hσβ]
          calc β0 * u3Sig p b_c + β0 * b_c + α0 * -a_c * (u3Sig p α0 * -u3Sig p a_c)
              = β0 * u3Sig p b_c + β0 * b_c + (α0 * u3Sig p α0) * (a_c * u3Sig p a_c) := by ring
            _ = β0 * (b_c + u3Sig p b_c + a_c * u3Sig p a_c) := by rw [hα_norm]; ring
            _ = 0 := by rw [hbc, mul_zero]
        simp only [map_add, map_sub, map_mul, map_neg, u3Sig_sig] at h2 ⊢
        linear_combination hbc + h0 + h2
      rw [hu_zero, zero_mul, add_zero] at hfull; exact hfull
    · congr 1; apply Subtype.ext; apply Subtype.ext; ext r s
      have hσu_zero : u3Sig p (a_c + u0 + α0 * -a_c) = 0 := by rw [hu_zero, map_zero]
      dsimp only [α0, β0] at hu_zero hσu_zero ⊢
      simp only [map_add, map_mul, map_neg, map_div₀, map_pow] at hσu_zero
      rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
        simp [u3U] <;> first | linear_combination hu_zero | linear_combination -hσu_zero
  obtain ⟨w0, hw0, hconj1_eq⟩ := hconj1
  -- Step 3b: conjugate by U(0, z_c) to kill w0!
  let z_c : U3K p := w0 / (β0 - 1)
  have hzc : z_c + u3Sig p z_c + 0 * u3Sig p 0 = 0 := by
    have hσβ : u3Sig p β0 = β0 := by dsimp only [β0]; simp [u3Sig_sig, mul_comm]
    have hσw0 : u3Sig p w0 = -w0 := by simp at hw0; linear_combination hw0
    dsimp only [z_c]; simp only [zero_mul, add_zero, map_div₀, map_sub, map_one, hσβ, hσw0]
    field_simp [sub_ne_zero.mpr hβ0_ne1]; ring
  let U0 : SU3J p := u3U p 0 z_c hzc * u3U p a_c b_c hbc
  have hU0_P : U0 ∈ u3P p := (u3P p).mul_mem ⟨0, z_c, hzc, rfl⟩ ⟨a_c, b_c, hbc, rfl⟩
  let φ2 : MulAut (SU3J p) := φ1.trans (MulAut.conj U0)
  have hφ2_P : ∀ x : SU3J p, x ∈ u3P p ↔ φ2 x ∈ u3P p := fun x => by
    change x ∈ u3P p ↔ U0 * φ1 x * U0⁻¹ ∈ u3P p
    rw [hφ1_P x]
    exact ⟨fun h => (u3P p).mul_mem ((u3P p).mul_mem hU0_P h) ((u3P p).inv_mem hU0_P),
      fun h => by
        have := (u3P p).mul_mem ((u3P p).mul_mem ((u3P p).inv_mem hU0_P) h) hU0_P
        simpa [mul_assoc] using this⟩
  have hφ2_B : ∀ g : SU3J p, g ∈ u3B p ↔ φ2 g ∈ u3B p := fun g => by
    have hU0_B : U0 ∈ u3B p := by
      rcases hU0_P with ⟨u, v, h, hu⟩; exact ⟨u, v, h, 1, by rw [u3D_one, mul_one, hu]⟩
    change g ∈ u3B p ↔ U0 * φ1 g * U0⁻¹ ∈ u3B p
    rw [hφ1_B g]
    exact ⟨fun h => (u3B p).mul_mem ((u3B p).mul_mem hU0_B h) ((u3B p).inv_mem hU0_B),
      fun h => by
        have := (u3B p).mul_mem ((u3B p).mul_mem ((u3B p).inv_mem hU0_B) h) hU0_B
        simpa [mul_assoc] using this⟩
  have hφ2_g0 : φ2 (u3D p g0) = u3D p y0 := by
    change (u3U p 0 z_c hzc * u3U p a_c b_c hbc) * φ1 (u3D p g0) * (u3U p 0 z_c hzc * u3U p a_c b_c hbc)⁻¹ = u3D p y0
    rw [hy0_eq]
    have h1 : (u3U p 0 z_c hzc * u3U p a_c b_c hbc) * (u3U p u0 v0 h0 * u3D p y0) *
        (u3U p 0 z_c hzc * u3U p a_c b_c hbc)⁻¹ =
        u3U p 0 z_c hzc * (u3U p a_c b_c hbc * (u3U p u0 v0 h0 * u3D p y0) * (u3U p a_c b_c hbc)⁻¹) *
        (u3U p 0 z_c hzc)⁻¹ := by group
    rw [h1, hconj1_eq]
    have h2 : u3U p 0 z_c hzc * (u3U p 0 w0 hw0 * u3D p y0) * (u3U p 0 z_c hzc)⁻¹ =
        u3U p 0 z_c hzc * u3U p 0 w0 hw0 * (u3D p y0 * (u3U p 0 z_c hzc)⁻¹ * (u3D p y0)⁻¹) * u3D p y0 := by group
    rw [h2, u3U_inv, u3D_conj_U, u3U_mul, u3U_mul]
    have hσz : u3Sig p z_c = -z_c := by simp at hzc; linear_combination hzc
    have hv_zero : z_c + w0 - 0 * u3Sig p 0 + β0 * u3Sig p z_c - (0 + 0) * u3Sig p (α0 * -0) = 0 := by
      rw [hσz]; dsimp only [z_c]; field_simp [sub_ne_zero.mpr hβ0_ne1]; ring
    dsimp only [α0, β0] at hv_zero
    simp only [map_zero, zero_add, neg_zero, mul_zero, add_zero, sub_zero] at hv_zero
    have hU_eq1 : u3U p (0 + 0 + ((y0 : U3K p) ^ 2 / u3Sig p (y0 : U3K p)) * -0)
        (z_c + w0 - 0 * u3Sig p 0 + ((y0 : U3K p) * u3Sig p (y0 : U3K p)) * u3Sig p z_c -
          (0 + 0) * u3Sig p (((y0 : U3K p) ^ 2 / u3Sig p (y0 : U3K p)) * -0))
        (by simp only [map_zero, zero_add, neg_zero, mul_zero, add_zero, sub_zero]; rw [hv_zero, map_zero, add_zero]) = 1 := by
      rw [← u3U_zero p]; apply Subtype.ext; apply Subtype.ext; ext r s
      rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
        simp [u3U, hv_zero]
    rw [hU_eq1, one_mul]
  have hφ2_T : ∀ x : SU3J p, x ∈ u3T p ↔ φ2 x ∈ u3T p := by
    have hfwd : ∀ lam : (U3K p)ˣ, φ2 (u3D p lam) ∈ u3T p := fun lam => by
      obtain ⟨k, rfl⟩ := hg0 lam
      have hpow : u3D p (g0 ^ k) = (u3D p g0) ^ k := map_zpow u3D_hom g0 k
      rw [hpow, map_zpow, hφ2_g0]
      exact (u3T p).zpow_mem ⟨y0, rfl⟩ k
    have hcard_T : Nat.card (u3T p) = p ^ 2 - 1 := by
      let eT : (U3K p)ˣ ≃ u3T p := Equiv.ofBijective (fun x => ⟨u3D p x, x, rfl⟩)
        ⟨fun a b h => u3D_inj p (congr_arg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx.symm⟩⟩
      rw [← Nat.card_congr eT, Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, u3K_card p]
    have hmap_eq : (u3T p).map φ2.toMonoidHom = u3T p := Subgroup.eq_of_le_of_card_ge
      (by rintro _ ⟨_, ⟨lam, rfl⟩, rfl⟩; exact hfwd lam)
      (by rw [← Nat.card_congr ((u3T p).equivMapOfInjective φ2.toMonoidHom φ2.injective).toEquiv])
    intro x
    exact ⟨fun hx => hmap_eq ▸ ⟨x, hx, rfl⟩, fun hx => by
      rw [← hmap_eq] at hx; rcases hx with ⟨y, hy, hyx⟩; exact φ2.injective hyx ▸ hy⟩
  -- Step 4: φ2(w_J) = D(d0) * w_J with σ(d0) = d0; conjugate by D(c) to get φ3(w_J) = w_J!
  have hW_notB : u3W p ∉ u3B p := by
    rintro ⟨u, v, h, lam, hEq⟩
    have h20 := congr_fun (congr_fun (congr_arg (fun z : SU3J p => z.1.1) hEq) 2) 0
    have hL : (u3W p).1.1 2 0 = 1 := by simp [u3W]
    rw [hL, u3B_entry20 p h lam] at h20
    exact one_ne_zero h20
  have hφ2W_notB : φ2 (u3W p) ∉ u3B p := fun h => hW_notB ((hφ2_B _).mpr h)
  rcases su3J_bruhat p hp2 (φ2 (u3W p)) with hB | ⟨b_b, u2, v2, h2, hφ2W_raw⟩
  · exact absurd hB hφ2W_notB
  rcases b_b.2 with ⟨u1, v1, h1, d0, hb_eq⟩
  have hφ2W_eq : φ2 (u3W p) = u3U p u1 v1 h1 * u3D p d0 * u3W p * u3U p u2 v2 h2 := by
    rw [hφ2W_raw, hb_eq]
  -- Since w_J normalizes u3T p, φ2(w_J) normalizes u3T p, forcing u1 = v1 = u2 = v2 = 0!
  have hφ2W_norm_T : ∃ y1 : (U3K p)ˣ, φ2 (u3W p) * u3D p y0 * (φ2 (u3W p))⁻¹ = u3D p y1 := by
    have hmem : u3W p * u3D p g0 * (u3W p)⁻¹ ∈ u3T p := by
      rw [u3W_inv, u3W_conj_D]; exact ⟨_, rfl⟩
    have hmem2 := (hφ2_T _).mp hmem
    rw [map_mul, map_mul, map_inv, hφ2_g0] at hmem2
    rcases hmem2 with ⟨y1, hy1⟩; exact ⟨y1, hy1⟩
  obtain ⟨y1, hy1_eq⟩ := hφ2W_norm_T
  have hord_y1 : orderOf y1 = p ^ 2 - 1 := by
    have h1' : orderOf (u3D p y1) = orderOf (u3D p y0) := by
      rw [← hy1_eq]
      exact orderOf_injective (MulAut.conj (φ2 (u3W p))).toMonoidHom (MulAut.conj _).injective (u3D p y0)
    have h2' := orderOf_injective u3D_hom (u3D_inj p)
    change orderOf (u3D_hom y1) = orderOf (u3D_hom y0) at h1'
    rw [h2' y1, h2' y0] at h1'; exact h1'.trans hord_y0
  have hcomm_W : φ2 (u3W p) * u3D p y0 = u3D p y1 * φ2 (u3W p) := by
    calc φ2 (u3W p) * u3D p y0 = (φ2 (u3W p) * u3D p y0 * (φ2 (u3W p))⁻¹) * φ2 (u3W p) := by group
      _ = u3D p y1 * φ2 (u3W p) := by rw [hy1_eq]
  rw [hφ2W_eq] at hcomm_W
  -- Rewrite LHS and RHS into canonical B*W*P form and apply u3BWP_inj!
  have hL_u2 : ((((y0⁻¹ : (U3K p)ˣ) : U3K p) * u3Sig p ((y0⁻¹ : (U3K p)ˣ) : U3K p)) * v2) +
      u3Sig p ((((y0⁻¹ : (U3K p)ˣ) : U3K p) * u3Sig p ((y0⁻¹ : (U3K p)ˣ) : U3K p)) * v2) +
      ((((y0⁻¹ : (U3K p)ˣ) : U3K p) ^ 2 / u3Sig p ((y0⁻¹ : (U3K p)ˣ) : U3K p)) * u2) *
        u3Sig p ((((y0⁻¹ : (U3K p)ˣ) : U3K p) ^ 2 / u3Sig p ((y0⁻¹ : (U3K p)ˣ) : U3K p)) * u2) = 0 := by
    have hσyi : u3Sig p ((y0⁻¹ : (U3K p)ˣ) : U3K p) ≠ 0 :=
      fun h => (y0⁻¹).ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))
    simp only [map_mul, map_div₀, map_pow, u3Sig_sig]
    field_simp [(y0⁻¹).ne_zero, hσyi]
    linear_combination (((y0⁻¹ : (U3K p)ˣ) : U3K p) * u3Sig p ((y0⁻¹ : (U3K p)ˣ) : U3K p)) * h2
  have hR_u1 : (((y1 : U3K p) * u3Sig p (y1 : U3K p)) * v1) +
      u3Sig p (((y1 : U3K p) * u3Sig p (y1 : U3K p)) * v1) +
      (((y1 : U3K p) ^ 2 / u3Sig p (y1 : U3K p)) * u1) *
        u3Sig p (((y1 : U3K p) ^ 2 / u3Sig p (y1 : U3K p)) * u1) = 0 := by
    have hσy1 : u3Sig p (y1 : U3K p) ≠ 0 :=
      fun h => y1.ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))
    simp only [map_mul, map_div₀, map_pow, u3Sig_sig]
    field_simp [y1.ne_zero, hσy1]
    linear_combination ((y1 : U3K p) * u3Sig p (y1 : U3K p)) * h1
  have hL_form : u3U p u1 v1 h1 * u3D p d0 * u3W p * u3U p u2 v2 h2 * u3D p y0 =
      u3U p u1 v1 h1 * u3D p (d0 * Units.mk0 (u3Sig p (y0 : U3K p))⁻¹ (inv_ne_zero hσy0_ne)) * u3W p *
      u3U p ((((y0⁻¹ : (U3K p)ˣ) : U3K p) ^ 2 / u3Sig p ((y0⁻¹ : (U3K p)ˣ) : U3K p)) * u2)
            ((((y0⁻¹ : (U3K p)ˣ) : U3K p) * u3Sig p ((y0⁻¹ : (U3K p)ˣ) : U3K p)) * v2) hL_u2 := by
    have hstep1 : u3U p u2 v2 h2 * u3D p y0 = u3D p y0 * (u3D p y0⁻¹ * u3U p u2 v2 h2 * (u3D p y0⁻¹)⁻¹) := by
      rw [← u3D_inv]; group
    have hstep2 : u3W p * u3D p y0 = u3D p (Units.mk0 (u3Sig p (y0 : U3K p))⁻¹ (inv_ne_zero hσy0_ne)) * u3W p := by
      rw [← u3W_conj_D, mul_assoc, u3W_sq, mul_one]
    calc u3U p u1 v1 h1 * u3D p d0 * u3W p * u3U p u2 v2 h2 * u3D p y0
        = u3U p u1 v1 h1 * u3D p d0 * (u3W p * u3D p y0) * (u3D p y0⁻¹ * u3U p u2 v2 h2 * (u3D p y0⁻¹)⁻¹) := by
          rw [mul_assoc (u3U p u1 v1 h1 * u3D p d0 * u3W p), hstep1]; group
      _ = _ := by rw [hstep2, u3D_conj_U]; rw [mul_assoc (u3U p u1 v1 h1), ← mul_assoc (u3D p d0), u3D_mul]; group
  have hR_form : u3D p y1 * (u3U p u1 v1 h1 * u3D p d0 * u3W p * u3U p u2 v2 h2) =
      u3U p (((y1 : U3K p) ^ 2 / u3Sig p (y1 : U3K p)) * u1) (((y1 : U3K p) * u3Sig p (y1 : U3K p)) * v1) hR_u1 *
      u3D p (y1 * d0) * u3W p * u3U p u2 v2 h2 := by
    calc u3D p y1 * (u3U p u1 v1 h1 * u3D p d0 * u3W p * u3U p u2 v2 h2)
        = (u3D p y1 * u3U p u1 v1 h1 * (u3D p y1)⁻¹) * (u3D p y1 * u3D p d0) * u3W p * u3U p u2 v2 h2 := by group
      _ = _ := by rw [u3D_conj_U, u3D_mul]
  rw [hL_form, hR_form] at hcomm_W
  obtain ⟨hu1_eq, hv1_eq, _, hu2_eq, hv2_eq⟩ := u3BWP_inj p hcomm_W
  have hσy1_ne : u3Sig p (y1 : U3K p) ≠ 0 := fun h => y1.ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))
  have hα1_ne1 : (y1 : U3K p) ^ 2 / u3Sig p (y1 : U3K p) ≠ 1 := fun h => by
    have h1' : y1 ^ (p - 2) = 1 := by
      apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
      have h2' : (y1 : U3K p) ^ 2 = (y1 : U3K p) ^ p := by rw [← u3Sig_apply]; exact (div_eq_one_iff_eq hσy1_ne).mp h
      have h3' : (y1 : U3K p) ^ (p - 2) * (y1 : U3K p) ^ 2 = 1 * (y1 : U3K p) ^ 2 := by
        rw [← pow_add, show p - 2 + 2 = p by omega, ← h2', one_mul]
      exact mul_right_cancel₀ (pow_ne_zero 2 y1.ne_zero) h3'
    have hdvd := orderOf_dvd_of_pow_eq_one h1'; rw [hord_y1] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    zify [show 1 ≤ p ^ 2 by nlinarith, show 2 ≤ p by omega] at hle; nlinarith
  have hβ1_ne1 : (y1 : U3K p) * u3Sig p (y1 : U3K p) ≠ 1 := fun h => by
    have h1' : y1 ^ (p + 1) = 1 := by
      apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one, pow_succ', ← u3Sig_apply]; exact h
    have hdvd := orderOf_dvd_of_pow_eq_one h1'; rw [hord_y1] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    zify [show 1 ≤ p ^ 2 by nlinarith] at hle; nlinarith
  have hu1_0 : u1 = 0 := (mul_eq_zero.mp (by linear_combination -hu1_eq : ((y1 : U3K p) ^ 2 / u3Sig p (y1 : U3K p) - 1) * u1 = 0)).resolve_left (sub_ne_zero.mpr hα1_ne1)
  have hv1_0 : v1 = 0 := (mul_eq_zero.mp (by linear_combination -hv1_eq : ((y1 : U3K p) * u3Sig p (y1 : U3K p) - 1) * v1 = 0)).resolve_left (sub_ne_zero.mpr hβ1_ne1)
  have hα0_inv_ne1 : ((y0⁻¹ : (U3K p)ˣ) : U3K p) ^ 2 / u3Sig p ((y0⁻¹ : (U3K p)ˣ) : U3K p) ≠ 1 := fun h => hα0_ne1 (by
    dsimp only [α0]; simp only [Units.val_inv_eq_inv_val, inv_pow, map_inv₀] at h
    field_simp [y0.ne_zero, hσy0_ne] at h ⊢; linear_combination -h)
  have hβ0_inv_ne1 : ((y0⁻¹ : (U3K p)ˣ) : U3K p) * u3Sig p ((y0⁻¹ : (U3K p)ˣ) : U3K p) ≠ 1 := fun h => hβ0_ne1 (by
    dsimp only [β0]; simp only [Units.val_inv_eq_inv_val, map_inv₀] at h
    field_simp [y0.ne_zero, hσy0_ne] at h ⊢; linear_combination -h)
  have hu2_0 : u2 = 0 := (mul_eq_zero.mp (by linear_combination hu2_eq : (((y0⁻¹ : (U3K p)ˣ) : U3K p) ^ 2 / u3Sig p ((y0⁻¹ : (U3K p)ˣ) : U3K p) - 1) * u2 = 0)).resolve_left (sub_ne_zero.mpr hα0_inv_ne1)
  have hv2_0 : v2 = 0 := (mul_eq_zero.mp (by linear_combination hv2_eq : (((y0⁻¹ : (U3K p)ˣ) : U3K p) * u3Sig p ((y0⁻¹ : (U3K p)ˣ) : U3K p) - 1) * v2 = 0)).resolve_left (sub_ne_zero.mpr hβ0_inv_ne1)
  have hφ2W_D : φ2 (u3W p) = u3D p d0 * u3W p := by
    rw [hφ2W_eq]
    have hU1_1 : u3U p u1 v1 h1 = 1 := by
      rw [← u3U_zero p]; apply Subtype.ext; apply Subtype.ext; ext r s
      rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;> simp [u3U, hu1_0, hv1_0]
    have hU2_1 : u3U p u2 v2 h2 = 1 := by
      rw [← u3U_zero p]; apply Subtype.ext; apply Subtype.ext; ext r s
      rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;> simp [u3U, hu2_0, hv2_0]
    rw [hU1_1, hU2_1, one_mul, mul_one]
  -- From w_J^2 = 1, deduce σ(d0) = d0!
  have hd0_fixed : u3Sig p (d0 : U3K p) = (d0 : U3K p) := by
    have hsq : φ2 (u3W p) * φ2 (u3W p) = 1 := by rw [← map_mul, u3W_sq, map_one]
    rw [hφ2W_D] at hsq
    have hσd0_ne : u3Sig p (d0 : U3K p) ≠ 0 := fun h => d0.ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))
    have h1' : u3D p d0 * u3W p * (u3D p d0 * u3W p) = u3D p d0 * (u3W p * u3D p d0 * u3W p) := by group
    rw [h1', u3W_conj_D, u3D_mul, ← u3D_one p] at hsq
    have hd_eq := congr_arg Units.val (u3D_inj p hsq)
    simp only [Units.val_mul, Units.val_mk0, Units.val_one] at hd_eq
    field_simp [hσd0_ne] at hd_eq; linear_combination -hd_eq
  -- Pick c ∈ (U3K p)ˣ with c * σ(c) = d0⁻¹; conjugate φ2 by D(c) to get φ3(w_J) = w_J!
  have hd0_inv_fixed : u3Sig p ((d0⁻¹ : (U3K p)ˣ) : U3K p) = ((d0⁻¹ : (U3K p)ˣ) : U3K p) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hd0_fixed]
  obtain ⟨c_w, hc_w⟩ := u3_norm_surj p d0⁻¹ hd0_inv_fixed
  let φ3 : MulAut (SU3J p) := φ2.trans (MulAut.conj (u3D p c_w))
  have hφ3_P : ∀ x : SU3J p, x ∈ u3P p ↔ φ3 x ∈ u3P p := fun x => by
    dsimp only [φ3, MulEquiv.trans_apply, MulAut.conj_apply]
    rw [hφ2_P x]
    constructor
    · rintro ⟨u, v, h, heq⟩; rw [heq, u3D_conj_U]; exact ⟨_, _, _, rfl⟩
    · intro h
      rcases h with ⟨u, v, hv, heq⟩
      have h1' : φ2 x = u3D p c_w⁻¹ * u3U p u v hv * (u3D p c_w⁻¹)⁻¹ := by
        rw [← u3D_inv, ← heq]; group
      rw [h1', u3D_conj_U]; exact ⟨_, _, _, rfl⟩
  have hφ3_T : ∀ x : SU3J p, x ∈ u3T p ↔ φ3 x ∈ u3T p := fun x => by
    dsimp only [φ3, MulEquiv.trans_apply, MulAut.conj_apply]
    rw [hφ2_T x]
    exact ⟨fun h => (u3T p).mul_mem ((u3T p).mul_mem ⟨c_w, rfl⟩ h) ((u3T p).inv_mem ⟨c_w, rfl⟩),
      fun h => by
        have := (u3T p).mul_mem ((u3T p).mul_mem ((u3T p).inv_mem ⟨c_w, rfl⟩) h) ⟨c_w, rfl⟩
        simpa [mul_assoc] using this⟩
  have hφ3_W : φ3 (u3W p) = u3W p := by
    dsimp only [φ3, MulEquiv.trans_apply, MulAut.conj_apply]
    rw [hφ2W_D, u3D_inv]
    have h1' : u3D p c_w * (u3D p d0 * u3W p) * u3D p c_w⁻¹ =
        u3D p c_w * u3D p d0 * (u3W p * u3D p c_w⁻¹ * u3W p) * u3W p := by
      have hW2 := u3W_sq p
      calc u3D p c_w * (u3D p d0 * u3W p) * u3D p c_w⁻¹
          = u3D p c_w * u3D p d0 * u3W p * u3D p c_w⁻¹ * (u3W p * u3W p) := by rw [hW2, mul_one]; group
        _ = _ := by group
    rw [h1', u3W_conj_D, u3D_mul, u3D_mul]
    have hprod1 : c_w * d0 * Units.mk0 (u3Sig p ((c_w⁻¹ : (U3K p)ˣ) : U3K p))⁻¹
        (inv_ne_zero fun h => (c_w⁻¹).ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))) = 1 := by
      apply Units.ext; simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, map_inv₀, inv_inv, Units.val_one]
      have hcd : (c_w : U3K p) * u3Sig p (c_w : U3K p) = (d0 : U3K p)⁻¹ := by
        simpa [Units.val_inv_eq_inv_val] using hc_w
      calc (c_w : U3K p) * (d0 : U3K p) * u3Sig p (c_w : U3K p)
          = (d0 : U3K p) * ((c_w : U3K p) * u3Sig p (c_w : U3K p)) := by ring
        _ = (d0 : U3K p) * (d0 : U3K p)⁻¹ := by rw [hcd]
        _ = 1 := mul_inv_cancel₀ d0.ne_zero
    rw [hprod1, u3D_one, one_mul]
  -- Step 5: Center of u3P p is {U(0, z)}; Bruhat on U(0, i) fixes U(0, i) and D(i) up to u3FrobAut p!
  have hZP : ∀ x ∈ u3P p, (∀ y ∈ u3P p, x * y = y * x) → ∃ (z : U3K p) (hz : z + u3Sig p z + 0 * u3Sig p 0 = 0), x = u3U p 0 z hz := by
    rintro _ ⟨u, v, hv, rfl⟩ hcomm
    have h12 : -(2 : U3K p)⁻¹ + u3Sig p (-(2 : U3K p)⁻¹) + 1 * u3Sig p 1 = 0 := by
      simp only [map_neg, map_inv₀, map_ofNat, map_one, mul_one]; field_simp [h2ne]; ring
    have hi12 : -(2 : U3K p)⁻¹ + u3Sig p (-(2 : U3K p)⁻¹) + i * u3Sig p i = 0 := by
      simp only [map_neg, map_inv₀, map_ofNat, hσi]; field_simp [h2ne]; linear_combination -hi2 * 2
    have hc1 := hcomm (u3U p 1 (-(2 : U3K p)⁻¹) h12) ⟨1, _, h12, rfl⟩
    have hc2 := hcomm (u3U p i (-(2 : U3K p)⁻¹) hi12) ⟨i, _, hi12, rfl⟩
    rw [u3U_mul, u3U_mul] at hc1 hc2
    have he1 := (u3U_inj p hc1).2
    have he2 := (u3U_inj p hc2).2
    simp only [map_one, mul_one, one_mul, hσi] at he1 he2
    have hu_eq_σu : u = u3Sig p u := by linear_combination -he1
    have hu_neg_σu : u = -(u3Sig p u) := by
      have : i * (u + u3Sig p u) = 0 := by linear_combination he2
      have h0' := (mul_eq_zero.mp this).resolve_left hi_ne
      linear_combination h0'
    have hu0 : u = 0 := (mul_eq_zero.mp (by linear_combination hu_eq_σu + hu_neg_σu : (2 : U3K p) * u = 0)).resolve_left h2ne
    subst hu0; exact ⟨v, hv, rfl⟩
  have hU0i_Z : ∀ y ∈ u3P p, u3U p 0 i hi_h * y = y * u3U p 0 i hi_h := by
    rintro _ ⟨u, v, hv, rfl⟩
    rw [u3U_mul, u3U_mul]; apply Subtype.ext; apply Subtype.ext; ext r s
    rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
      simp [u3U] <;> ring
  have hφ3_U0i_Z : ∀ y ∈ u3P p, φ3 (u3U p 0 i hi_h) * y = y * φ3 (u3U p 0 i hi_h) := fun y hy => by
    have hpre : φ3.symm y ∈ u3P p := (hφ3_P _).mpr (by simpa using hy)
    have := congr_arg φ3 (hU0i_Z (φ3.symm y) hpre)
    simpa [map_mul] using this
  obtain ⟨z1, hz1, hφ3_U0i⟩ := hZP _ ((hφ3_P _).mp ⟨0, i, hi_h, rfl⟩) hφ3_U0i_Z
  have hz1_ne : z1 ≠ 0 := fun h0 => hi_ne (by
    have h1' : φ3 (u3U p 0 i hi_h) = 1 := by
      rw [hφ3_U0i, ← u3U_zero p]; apply Subtype.ext; apply Subtype.ext; ext r s
      rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;> simp [u3U, h0]
    have h2' : u3U p 0 i hi_h = u3U p 0 0 (by simp) :=
      φ3.injective (h1'.trans ((map_one φ3).symm.trans (congr_arg φ3 (u3U_zero p).symm)))
    exact (u3U_inj p h2').2)
  let μ : U3K p := z1 * i⁻¹
  have hμ_ne : μ ≠ 0 := mul_ne_zero hz1_ne (inv_ne_zero hi_ne)
  have hμ_fixed : u3Sig p μ = μ := by
    have hσz1 : u3Sig p z1 = -z1 := by simp at hz1; linear_combination hz1
    dsimp only [μ]; rw [map_mul, map_inv₀, hσz1, hσi]; field_simp [hi_ne]
  have hz1_eq : z1 = μ * i := by dsimp only [μ]; field_simp [hi_ne]
  -- Apply φ3 to Bruhat identity on U(0, i): W * U(0, i) * W = U(0, -i) * D(i) * W * U(0, -i)!
  let i_u : (U3K p)ˣ := Units.mk0 i hi_ne
  obtain ⟨di_u, hφ3_Di⟩ := (hφ3_T (u3D p i_u)).mp ⟨i_u, rfl⟩
  have hμ_sq : μ ^ 2 = 1 ∧ (di_u : U3K p) = μ * i := by
    have hbr_i := u3_bruhat_identity p hi_h hi_ne
    have hbr_z1 := u3_bruhat_identity p hz1 hz1_ne
    have hmap := congr_arg φ3 hbr_i
    simp only [map_mul, hφ3_W, hφ3_U0i] at hmap
    -- Note U(0, -i) = (U(0, i))⁻¹ and D((σ i)⁻¹) = D(i_u)!
    have hUi_inv : (u3U p 0 i hi_h)⁻¹ = u3U p (-0 / u3Sig p i) i⁻¹ (by simp [hσi, hi2]) := by
      rw [u3U_inv]; apply Subtype.ext; apply Subtype.ext; ext r s
      rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
        simp [u3U, hσi]
      field_simp [hi_ne]; linear_combination -hi2
    have hUi_inv2 : (u3U p 0 i hi_h)⁻¹ = u3U p (-0 / i) i⁻¹ (by simp [hσi, hi2]) := by
      rw [u3U_inv]; apply Subtype.ext; apply Subtype.ext; ext r s
      rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
        simp [u3U, hσi]
      field_simp [hi_ne]; linear_combination -hi2
    have hD_σi : Units.mk0 (u3Sig p i)⁻¹ (inv_ne_zero (by rw [hσi]; exact neg_ne_zero.mpr hi_ne)) = i_u := by
      apply Units.ext; change (u3Sig p i)⁻¹ = i; rw [hσi]; field_simp [hi_ne]; linear_combination -hi2
    rw [← hUi_inv, ← hUi_inv2, hD_σi, map_inv, hφ3_U0i, hφ3_Di, u3U_inv, hbr_z1] at hmap
    obtain ⟨_, hv_eq, hd_eq, _, _⟩ := u3BWP_inj p hmap
    have hσz1 : u3Sig p z1 = -z1 := by simp at hz1; linear_combination hz1
    have h1' : z1⁻¹ = -z1 := by rw [hv_eq, hσz1]
    have h2' : μ ^ 2 = 1 := by
      rw [hz1_eq] at h1'; field_simp [hμ_ne, hi_ne] at h1'
      rw [hi2, mul_neg_one, neg_neg] at h1'; exact h1'.symm
    have h3' : (di_u : U3K p) = μ * i := by
      have hd' := congr_arg Units.val hd_eq
      change (u3Sig p z1)⁻¹ = (di_u : U3K p) at hd'
      rw [hσz1, inv_neg, h1', neg_neg, hz1_eq] at hd'
      exact hd'.symm
    exact ⟨h2', h3'⟩
  -- Compose with u3FrobAut p if μ = -1, giving φ4 fixing W, U(0, i), and D(i)!
  let φ4 : MulAut (SU3J p) := if μ = 1 then φ3 else φ3.trans (u3FrobAut p)
  have hμ_cases : μ = 1 ∨ μ = -1 := sq_eq_one_iff.mp hμ_sq.1
  have hφ4_P : ∀ x : SU3J p, x ∈ u3P p ↔ φ4 x ∈ u3P p := fun x => by
    dsimp only [φ4]; split_ifs
    · exact hφ3_P x
    · rw [hφ3_P x]; constructor
      · rintro ⟨u, v, h, heq⟩; change u3FrobAut p (φ3 x) ∈ u3P p; rw [heq, u3FrobAut_U]; exact ⟨_, _, _, rfl⟩
      · intro h; rcases h with ⟨u, v, hv, heq⟩
        have h1' : φ3 x = u3FrobAut p (u3U p u v hv) := by
          have := congr_arg (u3FrobAut p) heq; simpa [u3FrobAut_invol] using this
        rw [h1', u3FrobAut_U]; exact ⟨_, _, _, rfl⟩
  have hφ4_T : ∀ x : SU3J p, x ∈ u3T p ↔ φ4 x ∈ u3T p := fun x => by
    dsimp only [φ4]; split_ifs
    · exact hφ3_T x
    · rw [hφ3_T x]; constructor
      · rintro ⟨lam, heq⟩; change u3FrobAut p (φ3 x) ∈ u3T p; rw [heq, u3FrobAut_D]; exact ⟨_, rfl⟩
      · rintro ⟨lam, heq⟩
        have h1' : φ3 x = u3FrobAut p (u3D p lam) := by
          have := congr_arg (u3FrobAut p) heq; simpa [u3FrobAut_invol] using this
        rw [h1', u3FrobAut_D]; exact ⟨_, rfl⟩
  have hφ4_W : φ4 (u3W p) = u3W p := by
    dsimp only [φ4]; split_ifs
    · exact hφ3_W
    · change u3FrobAut p (φ3 (u3W p)) = u3W p; rw [hφ3_W, u3FrobAut_W]
  have hφ4_U0i : φ4 (u3U p 0 i hi_h) = u3U p 0 i hi_h := by
    dsimp only [φ4]; split_ifs with hμ1
    · rw [hφ3_U0i]; apply Subtype.ext; apply Subtype.ext; ext r s
      rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
        simp [u3U, hz1_eq, hμ1]
    · have hμm1 : μ = -1 := hμ_cases.resolve_left hμ1
      change u3FrobAut p (φ3 (u3U p 0 i hi_h)) = u3U p 0 i hi_h
      rw [hφ3_U0i, u3FrobAut_U]; apply Subtype.ext; apply Subtype.ext; ext r s
      rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
        simp [u3U, hz1_eq, hμm1, hσi]
  have hφ4_Di : φ4 (u3D p i_u) = u3D p i_u := by
    dsimp only [φ4]; split_ifs with hμ1
    · rw [hφ3_Di]; congr 1; apply Units.ext; rw [hμ_sq.2, hμ1, one_mul]; rfl
    · have hμm1 : μ = -1 := hμ_cases.resolve_left hμ1
      change u3FrobAut p (φ3 (u3D p i_u)) = u3D p i_u
      rw [hφ3_Di, u3FrobAut_D]; congr 1; apply Units.ext
      change u3Sig p (di_u : U3K p) = i; rw [hμ_sq.2, hμm1, neg_one_mul, map_neg, hσi, neg_neg]
  -- φ4 fixes every element of Z(u3P p) pointwise!
  have hφ4_Z_fix : ∀ (z : U3K p) (hz : z + u3Sig p z + 0 * u3Sig p 0 = 0),
      φ4 (u3U p 0 z hz) = u3U p 0 z hz := by
    intro z hz
    have hσz : u3Sig p z = -z := by simp at hz; linear_combination hz
    have hc_fixed : u3Sig p (z * i⁻¹) = z * i⁻¹ := by
      rw [map_mul, map_inv₀, hσz, hσi]; field_simp [hi_ne]
    -- z * i⁻¹ is fixed by σ, hence a Nat cast k!
    have hnat : ∃ k : ℕ, (k : U3K p) = z * i⁻¹ := by
      -- Reuse polynomial root count via u3_fixed_span's fixed-field characterization:
      -- Direct 1-line proof using u3_fixed_span? Wait: prove directly via char p!
      let P : Polynomial (U3K p) := Polynomial.X ^ p - Polynomial.X
      have hP_ne0 : P ≠ 0 := fun h0 => by
        have hc := congr_arg (fun q : Polynomial (U3K p) => q.coeff p) h0
        simp [P, Polynomial.coeff_X, hp_prime.ne_one.symm] at hc
      have hP_deg : P.natDegree ≤ p := le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (by rw [Polynomial.natDegree_X_pow]) (by rw [Polynomial.natDegree_X]; exact hp_prime.one_le))
      let S : Finset (U3K p) := Finset.univ.image (fun k : Fin p => (k.val : U3K p))
      have hS_card : S.card = p := by
        rw [Finset.card_image_of_injective]; simp
        intro a b hab
        have hd : (a.val : ZMod p) = (b.val : ZMod p) :=
          (ZMod.castHom (dvd_refl p) (U3K p)).injective (by simpa using hab)
        have hv := congr_arg ZMod.val hd
        rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv
        exact Fin.ext hv
      have hS_sub : S ⊆ P.roots.toFinset := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
        have hcast : ((k.val : U3K p) ^ p) = (k.val : U3K p) := by
          rw [← map_natCast (ZMod.castHom (dvd_refl p) (U3K p)), ← map_pow, ZMod.pow_card]
        rw [hcast, sub_self]
      have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub
        (by have := (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hP_deg); omega)
      have hmem : z * i⁻¹ ∈ P.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← u3Sig_apply, hc_fixed, sub_self]
      rw [← hS_eq] at hmem; rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩; exact ⟨k.val, hk⟩
    obtain ⟨k, hk⟩ := hnat
    have hz_k : z = (k : U3K p) * i := by rw [hk]; field_simp [hi_ne]
    have hpow : ∀ n : ℕ, (u3U p 0 i hi_h) ^ n = u3U p 0 ((n : U3K p) * i) (by
        simp only [zero_mul, add_zero, map_mul, map_natCast, hσi]; ring) := fun n => by
      induction n with
      | zero => rw [pow_zero, ← u3U_zero p]; apply Subtype.ext; apply Subtype.ext; ext r s; rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;> simp [u3U]
      | succ n ih =>
        rw [pow_succ, ih, u3U_mul]; apply Subtype.ext; apply Subtype.ext; ext r s
        rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
          simp [u3U, Nat.cast_succ] <;> ring
    have heq_pow : u3U p 0 z hz = (u3U p 0 i hi_h) ^ k := by
      rw [hpow k]; apply Subtype.ext; apply Subtype.ext; ext r s
      rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;> simp [u3U, hz_k]
    rw [heq_pow, map_pow, hφ4_U0i]
  -- Step 6: Bruhat on U(1, -1/2) + norm-1 cube root ⇒ φ5 fixes U(1, -1/2) too!
  have h12 : -(2 : U3K p)⁻¹ + u3Sig p (-(2 : U3K p)⁻¹) + 1 * u3Sig p 1 = 0 := by
    simp only [map_neg, map_inv₀, map_ofNat, map_one, mul_one]; field_simp [h2ne]; ring
  obtain ⟨a0, b0, hab0, hφ4_U1⟩ := (hφ4_P (u3U p 1 (-(2 : U3K p)⁻¹) h12)).mp ⟨1, _, h12, rfl⟩
  have ha0_ne : a0 ≠ 0 := fun ha0 => by
    have h1' : u3U p a0 b0 hab0 = u3U p 0 b0 (by simpa [ha0] using hab0) := by
      apply Subtype.ext; apply Subtype.ext; ext r s
      rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;> simp [u3U, ha0]
    rw [h1', ← hφ4_Z_fix b0 (by simpa [ha0] using hab0)] at hφ4_U1
    exact one_ne_zero (u3U_inj p (φ4.injective hφ4_U1)).1
  have hb0_ne : b0 ≠ 0 := fun hb0 => by
    rw [hb0, map_zero, add_zero, zero_add] at hab0
    rcases mul_eq_zero.mp hab0 with h | h
    · exact ha0_ne h
    · exact ha0_ne ((u3Sig p).injective (h.trans (map_zero _).symm))
  -- Apply φ4 to Bruhat identity on U(1, -1/2): W * U(1, -1/2) * W = U(1, -1/2)^2 * D(-2) * W * U(1, -1/2)^2!
  have hb0_val : b0 = -(2 : U3K p)⁻¹ := by
    have hv_ne : (-(2 : U3K p)⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h2ne)
    have hbr1 := u3_bruhat_identity p h12 hv_ne
    have hbr0 := u3_bruhat_identity p hab0 hb0_ne
    dsimp only at hbr1 hbr0
    have hU1_sq : (u3U p 1 (-(2 : U3K p)⁻¹) h12) ^ 2 = u3U p (-1 / (-(2 : U3K p)⁻¹)) (-(2 : U3K p)⁻¹)⁻¹ (by
        simp only [map_neg, map_inv₀, map_div₀, map_one, map_ofNat]; field_simp [h2ne]; ring) := by
      rw [sq, u3U_mul]; apply Subtype.ext; apply Subtype.ext; ext r s
      rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
        simp [u3U, map_ofNat, u3Sig_sig] <;> field_simp [h2ne] <;> ring
    have hU1_sq' : (u3U p 1 (-(2 : U3K p)⁻¹) h12) ^ 2 = u3U p (-1 / u3Sig p (-(2 : U3K p)⁻¹)) (-(2 : U3K p)⁻¹)⁻¹ (by
        simp only [map_neg, map_inv₀, map_div₀, map_one, map_ofNat]; field_simp [h2ne]; ring) := by
      rw [sq, u3U_mul]; apply Subtype.ext; apply Subtype.ext; ext r s
      rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
        simp [u3U, map_ofNat, u3Sig_sig] <;> field_simp [h2ne] <;> ring
    have hσm2_ne : (u3Sig p (-(2 : U3K p)⁻¹))⁻¹ ≠ 0 :=
      inv_ne_zero (by simp only [map_neg, map_inv₀, map_ofNat]; exact neg_ne_zero.mpr (inv_ne_zero h2ne))
    obtain ⟨dm2_u, hφ4_Dm2⟩ := (hφ4_T (u3D p (Units.mk0 (u3Sig p (-(2 : U3K p)⁻¹))⁻¹ hσm2_ne))).mp ⟨_, rfl⟩
    have hmap := congr_arg φ4 hbr1
    rw [← hU1_sq', ← hU1_sq] at hmap
    simp only [map_mul, map_pow, hφ4_W, hφ4_U1, hφ4_Dm2] at hmap
    rw [sq, u3U_mul, hbr0] at hmap
    obtain ⟨_, _, _, hu_eq, _⟩ := u3BWP_inj p hmap
    have h1' : -a0 / b0 = 2 * a0 := by linear_combination hu_eq
    field_simp [hb0_ne, h2ne] at h1' ⊢
    linear_combination -h1'
  have ha0_norm : a0 * u3Sig p a0 = 1 := by
    rw [hb0_val] at hab0; simp only [map_neg, map_inv₀, map_ofNat] at hab0
    field_simp [h2ne] at hab0 ⊢
    have h2_eq : (2 : U3K p) * (a0 * u3Sig p a0 - 1) = 0 := by linear_combination hab0
    linear_combination (mul_eq_zero.mp h2_eq).resolve_left h2ne
  let a0_u : (U3K p)ˣ := Units.mk0 a0 ha0_ne
  have ha0_inv_norm : ((a0_u⁻¹ : (U3K p)ˣ) : U3K p) * u3Sig p ((a0_u⁻¹ : (U3K p)ˣ) : U3K p) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, ← mul_inv, show (a0_u : U3K p) * u3Sig p (a0_u : U3K p) = 1 from ha0_norm, inv_one]
  obtain ⟨s_u, hs_norm, hs_cube⟩ := u3_norm_one_cube_root p a hp a0_u⁻¹ ha0_inv_norm
  let φ5 : MulAut (SU3J p) := φ4.trans (MulAut.conj (u3D p s_u))
  have hφ5_P : ∀ x : SU3J p, x ∈ u3P p ↔ φ5 x ∈ u3P p := fun x => by
    dsimp only [φ5, MulEquiv.trans_apply, MulAut.conj_apply]
    rw [hφ4_P x]; constructor
    · rintro ⟨u, v, h, heq⟩; rw [heq, u3D_conj_U]; exact ⟨_, _, _, rfl⟩
    · rintro ⟨u, v, hv, heq⟩
      have h1' : φ4 x = u3D p s_u⁻¹ * u3U p u v hv * (u3D p s_u⁻¹)⁻¹ := by rw [← u3D_inv, ← heq]; group
      rw [h1', u3D_conj_U]; exact ⟨_, _, _, rfl⟩
  have hφ5_T : ∀ x : SU3J p, x ∈ u3T p ↔ φ5 x ∈ u3T p := fun x => by
    dsimp only [φ5, MulEquiv.trans_apply, MulAut.conj_apply]
    rw [hφ4_T x]
    exact ⟨fun h => (u3T p).mul_mem ((u3T p).mul_mem ⟨s_u, rfl⟩ h) ((u3T p).inv_mem ⟨s_u, rfl⟩),
      fun h => by
        have := (u3T p).mul_mem ((u3T p).mul_mem ((u3T p).inv_mem ⟨s_u, rfl⟩) h) ⟨s_u, rfl⟩
        simpa [mul_assoc] using this⟩
  have hφ5_W : φ5 (u3W p) = u3W p := by
    dsimp only [φ5, MulEquiv.trans_apply, MulAut.conj_apply]
    rw [hφ4_W, u3D_inv]
    have h1' : u3D p s_u * u3W p * u3D p s_u⁻¹ = u3D p s_u * (u3W p * u3D p s_u⁻¹ * u3W p) * u3W p := by
      calc u3D p s_u * u3W p * u3D p s_u⁻¹ = u3D p s_u * u3W p * u3D p s_u⁻¹ * (u3W p * u3W p) := by rw [u3W_sq, mul_one]
        _ = _ := by group
    rw [h1', u3W_conj_D, u3D_mul]
    have h1u : s_u * Units.mk0 (u3Sig p ((s_u⁻¹ : (U3K p)ˣ) : U3K p))⁻¹
        (inv_ne_zero fun h => (s_u⁻¹).ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))) = 1 := by
      apply Units.ext; simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, map_inv₀, inv_inv, Units.val_one]
      exact hs_norm
    rw [h1u, u3D_one, one_mul]
  have hφ5_Di : φ5 (u3D p i_u) = u3D p i_u := by
    dsimp only [φ5, MulEquiv.trans_apply, MulAut.conj_apply]
    rw [hφ4_Di, u3D_inv, u3D_mul, u3D_mul, mul_comm s_u i_u, mul_assoc, mul_inv_cancel, mul_one]
  have hφ5_Z_fix : ∀ (z : U3K p) (hz : z + u3Sig p z + 0 * u3Sig p 0 = 0),
      φ5 (u3U p 0 z hz) = u3U p 0 z hz := fun z hz => by
    dsimp only [φ5, MulEquiv.trans_apply, MulAut.conj_apply]
    rw [hφ4_Z_fix z hz, u3D_conj_U]
    apply Subtype.ext; apply Subtype.ext; ext r s
    rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
      simp [u3U, hs_norm]
  have hφ5_U1 : φ5 (u3U p 1 (-(2 : U3K p)⁻¹) h12) = u3U p 1 (-(2 : U3K p)⁻¹) h12 := by
    dsimp only [φ5, MulEquiv.trans_apply, MulAut.conj_apply]
    rw [hφ4_U1, u3D_conj_U]
    have hσs : u3Sig p (s_u : U3K p) = (s_u : U3K p)⁻¹ := eq_inv_of_mul_eq_one_right hs_norm
    have hαs : (s_u : U3K p) ^ 2 / u3Sig p (s_u : U3K p) * a0 = 1 := by
      rw [hσs, div_inv_eq_mul, ← pow_succ]
      have h3 : (s_u : U3K p) ^ 3 = a0⁻¹ := by
        simpa [a0_u, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] using congr_arg Units.val hs_cube
      rw [h3]; exact inv_mul_cancel₀ ha0_ne
    apply Subtype.ext; apply Subtype.ext; ext r s
    rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
      simp [u3U, hαs, hs_norm, hb0_val]
  -- Step 7: Induced additive map L : U3K p →+ U3K p on u3P p / Z(u3P p) fixes 1 and i ⇒ L = id!
  have hv_exists : ∀ u : U3K p, -(u * u3Sig p u) * 2⁻¹ + u3Sig p (-(u * u3Sig p u) * 2⁻¹) + u * u3Sig p u = 0 := fun u => by
    simp only [map_mul, map_neg, map_inv₀, map_ofNat, u3Sig_sig]; field_simp [h2ne]; ring
  let Lfun : U3K p → U3K p := fun u => ((hφ5_P (u3U p u (-(u * u3Sig p u) * 2⁻¹) (hv_exists u))).mp ⟨u, _, _, rfl⟩).choose
  have hL_spec : ∀ (u v : U3K p) (hv : v + u3Sig p v + u * u3Sig p u = 0),
      ∃ (v' : U3K p) (hv' : v' + u3Sig p v' + Lfun u * u3Sig p (Lfun u) = 0),
        φ5 (u3U p u v hv) = u3U p (Lfun u) v' hv' := fun u v hv => by
    have hbase := ((hφ5_P (u3U p u (-(u * u3Sig p u) * 2⁻¹) (hv_exists u))).mp ⟨u, _, _, rfl⟩).choose_spec
    rcases hbase with ⟨vb, hvb, hbase_eq⟩
    let z : U3K p := v - (-(u * u3Sig p u) * 2⁻¹)
    have hz : z + u3Sig p z + 0 * u3Sig p 0 = 0 := by
      dsimp only [z]; simp only [zero_mul, add_zero, map_sub, map_mul, map_neg, map_inv₀, map_ofNat, u3Sig_sig]
      field_simp [h2ne]; linear_combination 2 * hv
    have hsplit : u3U p u v hv = u3U p u (-(u * u3Sig p u) * 2⁻¹) (hv_exists u) * u3U p 0 z hz := by
      rw [u3U_mul]; apply Subtype.ext; apply Subtype.ext; ext r s
      rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
        simp [u3U, z]
    rw [hsplit, map_mul, hbase_eq, hφ5_Z_fix z hz, u3U_mul]
    refine ⟨vb + z - Lfun u * u3Sig p 0, ?_, ?_⟩
    · simp only [map_zero, mul_zero, sub_zero, map_add]
      have hσz : u3Sig p z = -z := by simp at hz; linear_combination hz
      rw [hσz]; linear_combination hvb
    · apply Subtype.ext; apply Subtype.ext; ext r s
      rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
        simp [u3U, Lfun]
  let L : U3K p →+ U3K p :=
    { toFun := Lfun
      map_zero' := by
        obtain ⟨v', hv', heq⟩ := hL_spec 0 0 (by simp)
        rw [u3U_zero, map_one, ← u3U_zero p] at heq
        exact (u3U_inj p heq).1.symm
      map_add' := fun u₁ u₂ => by
        obtain ⟨v₁', hv₁', heq1⟩ := hL_spec u₁ _ (hv_exists u₁)
        obtain ⟨v₂', hv₂', heq2⟩ := hL_spec u₂ _ (hv_exists u₂)
        have hmul := congr_arg φ5 (u3U_mul p (hv_exists u₁) (hv_exists u₂))
        rw [map_mul, heq1, heq2, u3U_mul] at hmul
        obtain ⟨v3', hv3', heq3⟩ := hL_spec (u₁ + u₂) _ _
        rw [heq3] at hmul
        exact (u3U_inj p hmul).1.symm }
  have hL1 : L 1 = 1 := by
    obtain ⟨v', hv', heq⟩ := hL_spec 1 (-(2 : U3K p)⁻¹) h12
    rw [hφ5_U1] at heq
    exact (u3U_inj p heq).1.symm
  have hLi : L i = i := by
    have hconj := congr_arg φ5 (u3D_conj_U p i_u h12)
    rw [map_mul, map_mul, map_inv, hφ5_Di, hφ5_U1, u3D_conj_U] at hconj
    have hαi : ((i_u : U3K p) ^ 2 / u3Sig p (i_u : U3K p)) * 1 = -i := by
      change (i ^ 2 / u3Sig p i) * 1 = -i
      rw [hi2, hσi, mul_one]; field_simp [hi_ne]; linear_combination hi2
    have hnorm_iu : (i_u : U3K p) * u3Sig p (i_u : U3K p) = 1 := by
      change i * u3Sig p i = 1; rw [hσi]; linear_combination -hi2
    have hvi : ((i_u : U3K p) * u3Sig p (i_u : U3K p)) * -(2 : U3K p)⁻¹ +
        u3Sig p (((i_u : U3K p) * u3Sig p (i_u : U3K p)) * -(2 : U3K p)⁻¹) +
        (-i) * u3Sig p (-i) = 0 := by
      rw [hnorm_iu, one_mul]
      simp only [map_neg, map_inv₀, map_ofNat, hσi, neg_neg]
      field_simp [h2ne]; linear_combination -2 * hi2
    obtain ⟨v', hv', heq⟩ := hL_spec (-i) (((i_u : U3K p) * u3Sig p (i_u : U3K p)) * -(2 : U3K p)⁻¹) hvi
    have hL_neg_i : L (-i) = -i := by
      have h1' : u3U p (((i_u : U3K p) ^ 2 / u3Sig p (i_u : U3K p)) * 1)
          (((i_u : U3K p) * u3Sig p (i_u : U3K p)) * -(2 : U3K p)⁻¹) (by rw [hαi]; exact hvi) =
          u3U p (-i) (((i_u : U3K p) * u3Sig p (i_u : U3K p)) * -(2 : U3K p)⁻¹) hvi := by
        apply Subtype.ext; apply Subtype.ext; ext r s
        rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
          simp [u3U, hαi]
      rw [h1'] at hconj
      have h2' := heq.symm.trans hconj.symm
      exact (u3U_inj p h2').1
    rw [map_neg] at hL_neg_i; linear_combination -hL_neg_i
  have hL_id : ∀ u : U3K p, L u = u := u3_fixed_span p hp2 i hi2 hσi L hL1 hLi
  -- Step 8: φ5 fixes u3T p pointwise, u3P p pointwise, u3W p ⇒ φ5 = 1!
  have hφ5_T_fix : ∀ lam : (U3K p)ˣ, φ5 (u3D p lam) = u3D p lam := fun lam => by
    obtain ⟨lam', hlam'⟩ := (hφ5_T (u3D p lam)).mp ⟨lam, rfl⟩
    have hconj := congr_arg φ5 (u3D_conj_U p lam h12)
    rw [map_mul, map_mul, map_inv, hlam', hφ5_U1, u3D_conj_U] at hconj
    obtain ⟨v', hv', heq⟩ := hL_spec (((lam : U3K p) ^ 2 / u3Sig p (lam : U3K p)) * 1) _ _
    rw [heq] at hconj
    have hα_eq : (lam' : U3K p) ^ 2 / u3Sig p (lam' : U3K p) = (lam : U3K p) ^ 2 / u3Sig p (lam : U3K p) := by
      have h1' := (u3U_inj p hconj).1
      have h2' : Lfun (((lam : U3K p) ^ 2 / u3Sig p (lam : U3K p)) * 1) = (lam : U3K p) ^ 2 / u3Sig p (lam : U3K p) := by
        rw [mul_one]; exact hL_id _
      rw [h2', mul_one] at h1'; exact h1'
    rw [hlam', u3_alpha_inj p a hp2 hp hα_eq]
  have hφ5_P_fix : ∀ x ∈ u3P p, φ5 x = x := by
    rintro _ ⟨u, v, hv, rfl⟩
    by_cases hu : u = 0
    · subst hu; exact hφ5_Z_fix v hv
    · -- α : (U3K p)ˣ → (U3K p)ˣ is injective on a finite set, hence surjective!
      let α_map : (U3K p)ˣ → (U3K p)ˣ := fun x =>
        Units.mk0 ((x : U3K p) ^ 2 / u3Sig p (x : U3K p))
          (div_ne_zero (pow_ne_zero 2 x.ne_zero) (fun h => x.ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))))
      have hα_inj : Function.Injective α_map := fun x y h =>
        u3_alpha_inj p a hp2 hp (congr_arg Units.val h)
      obtain ⟨lam, hlam⟩ := (Finite.injective_iff_surjective.mp hα_inj) (Units.mk0 u hu)
      have hlam_val : (lam : U3K p) ^ 2 / u3Sig p (lam : U3K p) = u := congr_arg Units.val hlam
      have hconj := congr_arg φ5 (u3D_conj_U p lam h12)
      rw [map_mul, map_mul, map_inv, hφ5_T_fix, hφ5_U1, u3D_conj_U] at hconj
      set v0' : U3K p := ((lam : U3K p) * u3Sig p (lam : U3K p)) * -(2 : U3K p)⁻¹
      have hv0' : v0' + u3Sig p v0' + u * u3Sig p u = 0 := by
        have hσl : u3Sig p (lam : U3K p) ≠ 0 := fun h => lam.ne_zero ((u3Sig p).injective (h.trans (map_zero _).symm))
        dsimp only [v0']; rw [← hlam_val]; simp only [map_mul, map_div₀, map_pow, map_neg, map_inv₀, map_ofNat, u3Sig_sig]
        field_simp [h2ne, lam.ne_zero, hσl]; ring
      have hfix0 : φ5 (u3U p u v0' hv0') = u3U p u v0' hv0' := by
        have hv0_eq : v0' + u3Sig p v0' + (((lam : U3K p) ^ 2 / u3Sig p (lam : U3K p)) * 1) *
            u3Sig p (((lam : U3K p) ^ 2 / u3Sig p (lam : U3K p)) * 1) = 0 := by
          rw [mul_one, hlam_val]; exact hv0'
        have h1' : u3U p (((lam : U3K p) ^ 2 / u3Sig p (lam : U3K p)) * 1) v0' hv0_eq = u3U p u v0' hv0' := by
          apply Subtype.ext; apply Subtype.ext; ext r s
          rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
            simp [u3U, hlam_val]
        rw [h1'] at hconj; exact hconj.symm
      let z : U3K p := v - v0'
      have hz : z + u3Sig p z + 0 * u3Sig p 0 = 0 := by
        dsimp only [z]; simp only [zero_mul, add_zero, map_sub]; linear_combination hv - hv0'
      have hsplit : u3U p u v hv = u3U p u v0' hv0' * u3U p 0 z hz := by
        rw [u3U_mul]; apply Subtype.ext; apply Subtype.ext; ext r s
        rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
          simp [u3U, z]
      rw [hsplit, map_mul, hfix0, hφ5_Z_fix z hz]
  have hφ5_eq1 : φ5 = 1 := by
    apply MulEquiv.ext; intro X
    rcases su3J_bruhat p hp2 X with ⟨u, v, hv, lam, rfl⟩ | ⟨b_b, u2, v2, h2, rfl⟩
    · rw [map_mul, hφ5_P_fix _ ⟨u, v, hv, rfl⟩, hφ5_T_fix lam]; rfl
    · rcases b_b.2 with ⟨u1, v1, h1, lam, hb_eq⟩
      rw [hb_eq]
      simp only [map_mul, hφ5_P_fix _ ⟨u1, v1, h1, rfl⟩, hφ5_T_fix lam, hφ5_W, hφ5_P_fix _ ⟨u2, v2, h2, rfl⟩]; rfl
  -- Unwind φ5 = 1 to express φ as conj A or (conj A).trans (u3FrobAut p)!
  let B : SU3J p := u3D p c_w * U0 * A1
  have hφ3_eq : φ3 = φ.trans (MulAut.conj B) := by
    apply MulEquiv.ext; intro X; dsimp only [φ3, φ2, φ1, B, MulEquiv.trans_apply, MulAut.conj_apply]; group
  dsimp only [φ5, φ4] at hφ5_eq1
  split_ifs at hφ5_eq1 with hμ1
  · left
    refine ⟨(u3D p s_u * B)⁻¹, ?_⟩
    apply MulEquiv.ext; intro X
    have hX := congr_arg (fun f : MulAut (SU3J p) => f X) hφ5_eq1
    rw [hφ3_eq] at hX
    change u3D p s_u * (B * φ X * B⁻¹) * (u3D p s_u)⁻¹ = X at hX
    change φ X = (u3D p s_u * B)⁻¹ * X * ((u3D p s_u * B)⁻¹)⁻¹
    conv_rhs => rw [← hX]
    group
  · right
    let A : SU3J p := (u3D p s_u * u3FrobAut p B)⁻¹
    refine ⟨A, ?_⟩
    apply MulEquiv.ext; intro X
    have hX := congr_arg (fun f : MulAut (SU3J p) => f X) hφ5_eq1
    rw [hφ3_eq] at hX
    change u3D p s_u * u3FrobAut p (B * φ X * B⁻¹) * (u3D p s_u)⁻¹ = X at hX
    have hX2 := congr_arg (u3FrobAut p) hX
    simp only [map_mul, map_inv, u3FrobAut_invol] at hX2
    change φ X = u3FrobAut p (A * X * A⁻¹)
    dsimp only [A]
    simp only [map_mul, map_inv, u3FrobAut_invol]
    rw [← hX2]; group

/-- **Proposition 4.3(3) (Mersenne `PSU_3(p)` overgroup exclusion)**:
for every odd prime `p` with `p + 1 = 2^a`, NO almost-simple group `G` with socle
`S ≃* PSU3 p 1` satisfies Property `(R)`. -/
theorem not_hasPropertyR_PSU3_mersenne_overgroup (p a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hp : p + 1 = 2 ^ a) (G : Type*) [Group G] [Finite G] (S : Subgroup G)
    (hAS : IsAlmostSimpleWithSocle G S) (eS : S ≃* PSU3 p 1) :
    ¬ HasPropertyR G := by
  intro hR
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have ha2 : 2 ≤ a := by
    by_contra hlt; push Not at hlt
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> simp at hp <;> omega
  by_cases hStop : S = ⊤
  · -- Case G = S ≃* PSU3 p 1: directly excluded by `not_hasPropertyR_PSU3_mersenne`!
    let eG : G ≃* PSU3 p 1 :=
      (MulEquiv.subgroupCongr hStop).symm.trans (MulEquiv.trans (Subgroup.topEquiv.symm |> fun e => e) (by
        exact MulEquiv.refl _)) |> fun _ =>
        ((Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hStop.symm)).trans eS)
    exact not_hasPropertyR_PSU3_mersenne p a ha2 hp (hasPropertyR_of_mulEquiv eG.symm hR)
  · -- Case S < ⊤: exhibit Q_8 = ⟨c, s⟩ ≤ C_G(x) for an order-p element x ∈ S, violating Condition (F)!
    haveI : S.Normal := hAS.1
    obtain ⟨eSU_J⟩ := su3_mulEquiv_su3J p a hp2 hp
    have hZ_SU3 : Subgroup.center (SU3 p 1) = ⊥ := by
      rw [eq_bot_iff]; intro g hg
      have hgJ : eSU_J g ∈ Subgroup.center (SU3J p) := by
        rw [Subgroup.mem_center_iff]; intro y
        obtain ⟨x, rfl⟩ := eSU_J.surjective y
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hg x]
      rw [u3_center_trivial p a hp2 hp, Subgroup.mem_bot] at hgJ
      exact eSU_J.injective (hgJ.trans (map_one eSU_J).symm)
    let ePSU_J : PSU3 p 1 ≃* SU3J p :=
      ((QuotientGroup.quotientMulEquivOfEq hZ_SU3).trans QuotientGroup.quotientBot).trans eSU_J
    let eJ : S ≃* SU3J p := eS.trans ePSU_J
    let ι : SU3J p →* G := S.subtype.comp eJ.symm.toMonoidHom
    have hι_inj : Function.Injective ι := Subtype.val_injective.comp eJ.symm.injective
    have hι_mem : ∀ X : SU3J p, ι X ∈ S := fun X => (eJ.symm X).2
    have hS_eq_range : ∀ s ∈ S, ∃ X : SU3J p, ι X = s := fun s hs =>
      ⟨eJ ⟨s, hs⟩, by simp [ι]⟩
    -- Pick g0 ∈ G \ S; conjugation by g0 induces an automorphism α0 of SU3J p!
    have hex_g0 : ∃ g0 : G, g0 ∉ S := by
      by_contra hall; push Not at hall
      exact hStop (eq_top_iff.mpr fun g _ => hall g)
    obtain ⟨g0, hg0_notS⟩ := hex_g0
    have hι_eJ : ∀ s : S, ι (eJ s) = s.1 := fun s => by
      change (eJ.symm (eJ s)).1 = s.1; rw [eJ.symm_apply_apply]
    let α0 : MulAut (SU3J p) :=
      { toFun := fun X => eJ ⟨g0 * ι X * g0⁻¹, hAS.1.conj_mem _ (hι_mem X) g0⟩
        invFun := fun X => eJ ⟨g0⁻¹ * ι X * g0, by
          have := hAS.1.conj_mem _ (hι_mem X) g0⁻¹; simpa using this⟩
        left_inv := fun X => by
          apply eJ.symm.injective; apply Subtype.ext; dsimp only; rw [eJ.symm_apply_apply]
          change g0⁻¹ * ι (eJ ⟨g0 * ι X * g0⁻¹, _⟩) * g0 = ι X
          rw [hι_eJ]; group
        right_inv := fun X => by
          apply eJ.symm.injective; apply Subtype.ext; dsimp only; rw [eJ.symm_apply_apply]
          change g0 * ι (eJ ⟨g0⁻¹ * ι X * g0, _⟩) * g0⁻¹ = ι X
          rw [hι_eJ]; group
        map_mul' := fun X Y => by
          rw [← map_mul]; congr 1; apply Subtype.ext
          change g0 * ι (X * Y) * g0⁻¹ = (g0 * ι X * g0⁻¹) * (g0 * ι Y * g0⁻¹)
          rw [map_mul]; group }
    have hα0_spec : ∀ X : SU3J p, g0 * ι X * g0⁻¹ = ι (α0 X) := fun X => by
      change g0 * ι X * g0⁻¹ = (eJ.symm (eJ ⟨g0 * ι X * g0⁻¹, _⟩)).1
      rw [eJ.symm_apply_apply]
    -- α0 cannot be inner (otherwise g0 ∈ S since C_G(S) = ⊥)!
    rcases aut_SU3J_mersenne p a hp2 hp α0 with ⟨A0, hA0⟩ | ⟨A0, hA0⟩
    · exfalso
      have hcent : (ι A0)⁻¹ * g0 ∈ Subgroup.centralizer (S : Set G) := by
        rw [Subgroup.mem_centralizer_iff]; intro s hs
        obtain ⟨X, rfl⟩ := hS_eq_range s hs
        have h1 : g0 * ι X * g0⁻¹ = ι A0 * ι X * (ι A0)⁻¹ := by
          rw [hα0_spec X, hA0]; change ι (A0 * X * A0⁻¹) = _; rw [map_mul, map_mul, map_inv]
        calc ι X * ((ι A0)⁻¹ * g0) = (ι A0)⁻¹ * (ι A0 * ι X * (ι A0)⁻¹) * g0 := by group
          _ = (ι A0)⁻¹ * (g0 * ι X * g0⁻¹) * g0 := by rw [← h1]
          _ = (ι A0)⁻¹ * g0 * ι X := by group
      rw [hAS.2.2.2, Subgroup.mem_bot] at hcent
      have hg0_eq : g0 = ι A0 := by
        calc g0 = ι A0 * ((ι A0)⁻¹ * g0) := by group
          _ = ι A0 := by rw [hcent, mul_one]
      exact hg0_notS (hg0_eq ▸ hι_mem A0)
    · -- α0 = (MulAut.conj A0).trans (u3FrobAut p), i.e., α0 X = σ(A0) * σ(X) * σ(A0)⁻¹!
      obtain ⟨⟨i, hi2, hσi⟩, ⟨b_norm, hb_norm⟩⟩ := u3_exists_i_and_norm_neg_one p a hp2 hp
      have hi_ne : i ≠ 0 := fun h => by rw [h, zero_pow two_ne_zero] at hi2; exact zero_ne_one (by linear_combination -hi2)
      have hb_ne : b_norm ≠ 0 := fun h => by rw [h, zero_mul] at hb_norm; exact zero_ne_one (by linear_combination -hb_norm)
      have h2ne : (2 : U3K p) ≠ 0 := u3_two_ne_zero p hp2
      have hi_h : i + u3Sig p i + 0 * u3Sig p 0 = 0 := by rw [hσi]; ring
      let i_u : (U3K p)ˣ := Units.mk0 i hi_ne
      let b_u : (U3K p)ˣ := Units.mk0 b_norm hb_ne
      -- Define c, s, x ∈ G:
      --   x = ι(U(0, i)) (order p, odd)
      --   s = ι(D(i)) (order 4, s^2 = ι(D(-1)) ≠ 1)
      --   c = ι(D(b) * σ(A0)⁻¹) * g0 (acts on SU3J p as X ↦ D(b) * σ(X) * D(b)⁻¹)
      let x : G := ι (u3U p 0 i hi_h)
      let s : G := ι (u3D p i_u)
      let c : G := ι (u3D p b_u * (u3FrobAut p A0)⁻¹) * g0
      have hc_act : ∀ X : SU3J p, c * ι X * c⁻¹ = ι (u3D p b_u * u3FrobAut p X * (u3D p b_u)⁻¹) := fun X => by
        set Db : SU3J p := u3D p b_u
        set FA0 : SU3J p := u3FrobAut p A0
        set FX : SU3J p := u3FrobAut p X
        have h1 : g0 * ι X * g0⁻¹ = ι (FA0 * FX * FA0⁻¹) := by
          rw [hα0_spec X, hA0]
          change ι (u3FrobAut p (A0 * X * A0⁻¹)) = _
          rw [map_mul (u3FrobAut p), map_mul (u3FrobAut p), map_inv (u3FrobAut p)]
        have h3 : (Db * FA0⁻¹) * (FA0 * FX * FA0⁻¹) * (Db * FA0⁻¹)⁻¹ = Db * FX * Db⁻¹ := by group
        dsimp only [c]
        change (ι (Db * FA0⁻¹) * g0) * ι X * (ι (Db * FA0⁻¹) * g0)⁻¹ = ι (Db * FX * Db⁻¹)
        calc (ι (Db * FA0⁻¹) * g0) * ι X * (ι (Db * FA0⁻¹) * g0)⁻¹
            = ι (Db * FA0⁻¹) * (g0 * ι X * g0⁻¹) * (ι (Db * FA0⁻¹))⁻¹ := by group
          _ = ι (Db * FA0⁻¹) * ι (FA0 * FX * FA0⁻¹) * (ι (Db * FA0⁻¹))⁻¹ := by rw [h1]
          _ = ι ((Db * FA0⁻¹) * (FA0 * FX * FA0⁻¹) * (Db * FA0⁻¹)⁻¹) := by rw [← map_inv ι, ← map_mul ι, ← map_mul ι]
          _ = ι (Db * FX * Db⁻¹) := by rw [h3]
      -- 1. x has order p (odd)!
      have hx_ord : orderOf x = p := by
        rw [orderOf_injective ι hι_inj]
        have hpow : ∀ n : ℕ, (u3U p 0 i hi_h) ^ n = u3U p 0 ((n : U3K p) * i) (by
            simp only [zero_mul, add_zero, map_mul, map_natCast, hσi]; ring) := fun n => by
          induction n with
          | zero => rw [pow_zero, ← u3U_zero p]; apply Subtype.ext; apply Subtype.ext; ext r s; rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;> simp [u3U]
          | succ n ih =>
            rw [pow_succ, ih, u3U_mul]; apply Subtype.ext; apply Subtype.ext; ext r s
            rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
              simp [u3U, Nat.cast_succ] <;> ring
        have hp_pow : (u3U p 0 i hi_h) ^ p = 1 := by
          rw [hpow p, ← u3U_zero p]; apply Subtype.ext; apply Subtype.ext; ext r s
          have hchar : (p : U3K p) = 0 := CharP.cast_eq_zero (U3K p) p
          rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
            simp [u3U, hchar]
        exact orderOf_eq_prime hp_pow fun h1 => hi_ne (by
          rw [← u3U_zero p] at h1; exact (u3U_inj p h1).2)
      have hx_ne1 : x ≠ 1 := fun h => hp_prime.ne_one (by rw [h, orderOf_one] at hx_ord; exact hx_ord.symm)
      have hx_cop : Nat.Coprime (orderOf x) 2 := by
        rw [hx_ord]; exact (Nat.coprime_primes hp_prime Nat.prime_two).mpr hp2
      -- 2. s commutes with x!
      have hs_comm_x : x * s = s * x := by
        have h1 : s * x * s⁻¹ = x := by
          dsimp only [s, x]; rw [← map_inv, ← map_mul, ← map_mul, u3D_conj_U]
          refine congr_arg ι ?_
          have hnorm_i : (i_u : U3K p) * u3Sig p (i_u : U3K p) = 1 := by
            change i * u3Sig p i = 1; rw [hσi]; linear_combination -hi2
          apply Subtype.ext; apply Subtype.ext; ext r s
          rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
            simp [u3U, hnorm_i]
        calc x * s = (s * x * s⁻¹) * s := by rw [h1]
          _ = s * x := by group
      -- 3. c commutes with x!
      have hc_comm_x : x * c = c * x := by
        have h1 : c * x * c⁻¹ = x := by
          dsimp only [x]; rw [hc_act, u3FrobAut_U, u3D_conj_U]
          refine congr_arg ι ?_
          apply Subtype.ext; apply Subtype.ext; ext r s
          rcases fin3_cases_u r with rfl | rfl | rfl <;> rcases fin3_cases_u s with rfl | rfl | rfl <;>
            simp [u3U, hσi, show (b_u : U3K p) * u3Sig p (b_u : U3K p) = -1 from hb_norm]
        calc x * c = (c * x * c⁻¹) * c := by rw [h1]
          _ = c * x := by group
      -- 4. c * s * c⁻¹ = s⁻¹!
      have hcs_inv : c * s * c⁻¹ = s⁻¹ := by
        dsimp only [s]; rw [hc_act, u3FrobAut_D, ← map_inv]
        refine congr_arg ι ?_
        rw [u3D_inv, u3D_mul, u3D_mul, mul_comm b_u, mul_assoc, mul_inv_cancel, mul_one, u3D_inv]
        congr 1; apply Units.ext
        change u3Sig p i = ((i_u⁻¹ : (U3K p)ˣ) : U3K p)
        rw [hσi, Units.val_inv_eq_inv_val]; change -i = i⁻¹
        field_simp [hi_ne]; linear_combination -hi2
      -- 5. c^2 = s^2 (both induce conjugation by D(-1) on S, and C_G(S) = ⊥)!
      have hs2_eq : s ^ 2 = ι (u3D p (-1)) := by
        dsimp only [s]; rw [sq, ← map_mul, u3D_mul]
        refine congr_arg ι (congr_arg (u3D p) (Units.ext ?_))
        change i * i = -1; rw [← sq]; exact hi2
      have hc2_eq_s2 : c ^ 2 = s ^ 2 := by
        have hc2_act : ∀ Y : SU3J p, c ^ 2 * ι Y * (c ^ 2)⁻¹ = ι (u3D p (-1) * Y * (u3D p (-1))⁻¹) := fun Y => by
          rw [sq, show c * c * ι Y * (c * c)⁻¹ = c * (c * ι Y * c⁻¹) * c⁻¹ by group, hc_act, hc_act]
          refine congr_arg ι ?_
          rw [map_mul, map_mul, map_inv, u3FrobAut_invol, u3FrobAut_D]
          have hDprod : u3D p b_u * u3D p (Units.map (u3Sig p).toMonoidHom b_u) = u3D p (-1) := by
            rw [u3D_mul]; congr 1; apply Units.ext
            change b_norm * u3Sig p b_norm = -1; exact hb_norm
          calc u3D p b_u * (u3D p (Units.map (u3Sig p).toMonoidHom b_u) * Y * (u3D p (Units.map (u3Sig p).toMonoidHom b_u))⁻¹) * (u3D p b_u)⁻¹
              = (u3D p b_u * u3D p (Units.map (u3Sig p).toMonoidHom b_u)) * Y * (u3D p b_u * u3D p (Units.map (u3Sig p).toMonoidHom b_u))⁻¹ := by group
            _ = u3D p (-1) * Y * (u3D p (-1))⁻¹ := by rw [hDprod]
        have hcent : c ^ 2 * (s ^ 2)⁻¹ ∈ Subgroup.centralizer (S : Set G) := by
          rw [Subgroup.mem_centralizer_iff]; intro y hy
          obtain ⟨X, rfl⟩ := hS_eq_range y hy
          calc ι X * (c ^ 2 * (s ^ 2)⁻¹)
              = (c ^ 2 * (s ^ 2)⁻¹) * (s ^ 2 * (c ^ 2)⁻¹ * ι X * c ^ 2 * (s ^ 2)⁻¹) := by group
            _ = (c ^ 2 * (s ^ 2)⁻¹) * ι X := by
              congr 1
              have h1 : (c ^ 2)⁻¹ * ι X * c ^ 2 = (s ^ 2)⁻¹ * ι X * s ^ 2 := by
                calc (c ^ 2)⁻¹ * ι X * c ^ 2
                    = (c ^ 2)⁻¹ * (c ^ 2 * ((s ^ 2)⁻¹ * ι X * s ^ 2) * (c ^ 2)⁻¹) * c ^ 2 := by
                      have h3 : c ^ 2 * ((s ^ 2)⁻¹ * ι X * s ^ 2) * (c ^ 2)⁻¹ = ι X := by
                        rw [hs2_eq, ← map_inv, ← map_mul, ← map_mul, hc2_act]
                        refine congr_arg ι ?_; group
                      rw [h3]
                  _ = (s ^ 2)⁻¹ * ι X * s ^ 2 := by group
              calc s ^ 2 * (c ^ 2)⁻¹ * ι X * c ^ 2 * (s ^ 2)⁻¹
                  = s ^ 2 * ((c ^ 2)⁻¹ * ι X * c ^ 2) * (s ^ 2)⁻¹ := by group
                _ = s ^ 2 * ((s ^ 2)⁻¹ * ι X * s ^ 2) * (s ^ 2)⁻¹ := by rw [h1]
                _ = ι X := by group
        rw [hAS.2.2.2, Subgroup.mem_bot] at hcent
        exact mul_inv_eq_one.mp hcent
      -- 6. s ≠ s⁻¹ (since s^2 = ι(D(-1)) ≠ 1) ⇒ c * s ≠ s * c!
      have hs_ne_inv : s ≠ s⁻¹ := fun h => by
        have hs2_1 : s ^ 2 = 1 := by rw [sq]; conv_rhs => rw [← mul_inv_cancel s, ← h]
        rw [hs2_eq] at hs2_1
        have hneg1 : (-1 : (U3K p)ˣ) = 1 :=
          u3D_inj p (hι_inj (hs2_1.trans (show (1 : G) = ι (u3D p 1) by rw [u3D_one p, map_one])))
        have hv : (-1 : U3K p) = 1 := congr_arg Units.val hneg1
        exact h2ne (by linear_combination -hv)
      have hcs_ncomm : c * s ≠ s * c := fun h => hs_ne_inv (by
        have h1 : c * s * c⁻¹ = s := by calc c * s * c⁻¹ = s * c * c⁻¹ := by rw [h]
          _ = s := by group
        exact h1.symm.trans hcs_inv)
      -- 7. Q8 = ⟨c, s⟩ ≤ C_G(x) is a nonabelian 2-subgroup, contradicting Condition (F) from Property (R)!
      have hs4 : s ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, hs2_eq, ← map_mul, u3D_mul]
        have : (-1 : (U3K p)ˣ) * (-1 : (U3K p)ˣ) = 1 := by simp
        rw [this, u3D_one, map_one]
      let C := Subgroup.centralizer ({x} : Set G)
      let cC : C := ⟨c, Subgroup.mem_centralizer_iff.mpr fun w hw => by rw [Set.mem_singleton_iff] at hw; subst hw; exact hc_comm_x⟩
      let sC : C := ⟨s, Subgroup.mem_centralizer_iff.mpr fun w hw => by rw [Set.mem_singleton_iff] at hw; subst hw; exact hs_comm_x⟩
      let Q8 : Subgroup C := Subgroup.closure {cC, sC}
      have hQ8_2p : IsPGroup 2 Q8 := by
        have hs4C : sC ^ 4 = 1 := Subtype.ext hs4
        have hc2C : cC ^ 2 = sC ^ 2 := Subtype.ext hc2_eq_s2
        have hcsC : cC * sC = sC ^ 3 * cC := Subtype.ext (by
          change c * s = s ^ 3 * c
          have hs_inv3 : s⁻¹ = s ^ 3 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, hs4])
          calc c * s = (c * s * c⁻¹) * c := by group
            _ = s⁻¹ * c := by rw [hcs_inv]
            _ = s ^ 3 * c := by rw [hs_inv3])
        -- Every element of Q8 has the form sC^j * cC^k (j < 4, k < 2), so |Q8| ∣ 8!
        let Sset : Set C := {g | ∃ (j : Fin 4) (k : Fin 2), g = sC ^ j.val * cC ^ k.val}
        have hmul_s : ∀ g ∈ Sset, g * sC ∈ Sset := by
          rintro _ ⟨j, k, rfl⟩
          fin_cases k
          · refine ⟨⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩, 0, ?_⟩
            simp only [Fin.isValue, Fin.val_zero, pow_zero, mul_one, ← pow_succ]
            have hdiv := Nat.div_add_mod (j.val + 1) 4
            calc sC ^ (j.val + 1) = sC ^ (4 * ((j.val + 1) / 4) + (j.val + 1) % 4) := by rw [hdiv]
              _ = (sC ^ 4) ^ ((j.val + 1) / 4) * sC ^ ((j.val + 1) % 4) := by rw [pow_add, pow_mul]
              _ = sC ^ ((j.val + 1) % 4) := by rw [hs4C, one_pow, one_mul]
          · refine ⟨⟨(j.val + 3) % 4, Nat.mod_lt _ (by decide)⟩, 1, ?_⟩
            simp only [Fin.isValue, Fin.val_one, pow_one]
            rw [mul_assoc, hcsC, ← mul_assoc, ← pow_add]
            congr 1; have hdiv := Nat.div_add_mod (j.val + 3) 4
            calc sC ^ (j.val + 3) = sC ^ (4 * ((j.val + 3) / 4) + (j.val + 3) % 4) := by rw [hdiv]
              _ = (sC ^ 4) ^ ((j.val + 3) / 4) * sC ^ ((j.val + 3) % 4) := by rw [pow_add, pow_mul]
              _ = sC ^ ((j.val + 3) % 4) := by rw [hs4C, one_pow, one_mul]
        have hmul_c : ∀ g ∈ Sset, g * cC ∈ Sset := by
          rintro _ ⟨j, k, rfl⟩
          fin_cases k
          · exact ⟨j, 1, by simp⟩
          · refine ⟨⟨(j.val + 2) % 4, Nat.mod_lt _ (by decide)⟩, 0, ?_⟩
            simp only [Fin.isValue, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, mul_assoc, ← sq, hc2C, ← pow_add]
            have hdiv := Nat.div_add_mod (j.val + 2) 4
            calc sC ^ (j.val + 2) = sC ^ (4 * ((j.val + 2) / 4) + (j.val + 2) % 4) := by rw [hdiv]
              _ = (sC ^ 4) ^ ((j.val + 2) / 4) * sC ^ ((j.val + 2) % 4) := by rw [pow_add, pow_mul]
              _ = sC ^ ((j.val + 2) % 4) := by rw [hs4C, one_pow, one_mul]
        have hQ8_sub : (Q8 : Set C) ⊆ Sset := by
          intro g hg
          refine Subgroup.closure_induction (p := fun y _ => y ∈ Sset)
            (fun y hy => by
              rcases hy with rfl | rfl
              · exact ⟨0, 1, by simp⟩
              · exact ⟨1, 0, by simp⟩)
            ⟨0, 0, by simp⟩
            (fun a b _ _ ha hb => by
              rcases hb with ⟨j, k, rfl⟩
              have hpow_s : ∀ n : ℕ, ∀ u ∈ Sset, u * sC ^ n ∈ Sset := fun n => by
                induction n with
                | zero => intro u hu; simpa using hu
                | succ n ih => intro u hu; rw [pow_succ, ← mul_assoc]; exact hmul_s _ (ih u hu)
              have ha' := hpow_s j.val a ha
              fin_cases k
              · simpa [mul_assoc] using ha'
              · simpa [mul_assoc] using hmul_c _ ha')
            (fun a _ ha => by
              have ha4 : ∀ u ∈ Sset, u ^ 4 = 1 := by
                rintro _ ⟨j, k, rfl⟩
                fin_cases k
                · dsimp only; rw [pow_zero, mul_one, ← pow_mul, mul_comm j.val 4, pow_mul, hs4C, one_pow]
                · dsimp only; rw [pow_one]
                  have hsq : (sC ^ j.val * cC) ^ 2 = sC ^ 2 := by
                    have hcs_pow : ∀ n : ℕ, cC * sC ^ n = sC ^ (3 * n) * cC := fun n => by
                      induction n with
                      | zero => simp
                      | succ n ih =>
                        rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcsC, ← mul_assoc, ← pow_add,
                          show 3 * n + 3 = 3 * (n + 1) by omega]
                    rw [sq, mul_assoc (sC ^ j.val), ← mul_assoc cC, hcs_pow j.val, ← mul_assoc (sC ^ j.val), ← mul_assoc (sC ^ j.val), ← pow_add, mul_assoc, ← sq, hc2C, ← pow_add]
                    have : j.val + 3 * j.val + 2 = 4 * j.val + 2 := by omega
                    rw [this, pow_add, pow_mul, hs4C, one_pow, one_mul]
                  calc (sC ^ j.val * cC) ^ 4 = ((sC ^ j.val * cC) ^ 2) ^ 2 := by rw [← pow_mul]
                    _ = (sC ^ 2) ^ 2 := by rw [hsq]
                    _ = sC ^ 4 := by rw [← pow_mul]
                    _ = 1 := hs4C
              have hinv : a⁻¹ = a ^ 3 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, ha4 a ha])
              rw [hinv]
              have hmul_mem : ∀ u ∈ Sset, ∀ v ∈ Sset, u * v ∈ Sset := by
                intro u hu v hv; rcases hv with ⟨j, k, rfl⟩
                have hpow_s : ∀ n : ℕ, ∀ w ∈ Sset, w * sC ^ n ∈ Sset := fun n => by
                  induction n with
                  | zero => intro w hw; simpa using hw
                  | succ n ih => intro w hw; rw [pow_succ, ← mul_assoc]; exact hmul_s _ (ih w hw)
                have hu' := hpow_s j.val u hu
                fin_cases k
                · simpa [mul_assoc] using hu'
                · simpa [mul_assoc] using hmul_c _ hu'
              rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, sq, pow_one]
              exact hmul_mem _ (hmul_mem _ ha _ ha) _ ha)
            hg
        -- Every element of Q8 has order dividing 4, hence a power of 2!
        haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [IsPGroup.iff_orderOf]
        intro ⟨g, hg⟩
        have hg4 : g ^ 4 = 1 := by
          rcases hQ8_sub hg with ⟨j, k, rfl⟩
          fin_cases k
          · dsimp only; rw [pow_zero, mul_one, ← pow_mul, mul_comm j.val 4, pow_mul, hs4C, one_pow]
          · dsimp only; rw [pow_one]
            have hsq : (sC ^ j.val * cC) ^ 2 = sC ^ 2 := by
              have hcs_pow : ∀ n : ℕ, cC * sC ^ n = sC ^ (3 * n) * cC := fun n => by
                induction n with
                | zero => simp
                | succ n ih =>
                  rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcsC, ← mul_assoc, ← pow_add,
                    show 3 * n + 3 = 3 * (n + 1) by omega]
              rw [sq, mul_assoc (sC ^ j.val), ← mul_assoc cC, hcs_pow j.val, ← mul_assoc (sC ^ j.val), ← mul_assoc (sC ^ j.val), ← pow_add, mul_assoc, ← sq, hc2C, ← pow_add]
              have : j.val + 3 * j.val + 2 = 4 * j.val + 2 := by omega
              rw [this, pow_add, pow_mul, hs4C, one_pow, one_mul]
            calc (sC ^ j.val * cC) ^ 4 = ((sC ^ j.val * cC) ^ 2) ^ 2 := by rw [← pow_mul]
              _ = (sC ^ 2) ^ 2 := by rw [hsq]
              _ = sC ^ 4 := by rw [← pow_mul]
              _ = 1 := hs4C
        have hdvd : orderOf (⟨g, hg⟩ : Q8) ∣ 2 ^ 2 :=
          orderOf_dvd_of_pow_eq_one (Subtype.ext hg4)
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨k, _, hk⟩
        exact ⟨k, hk⟩
      -- By Property (R) ⇒ Condition (F), every Sylow 2-subgroup of C_G(x) is cyclic!
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hF : HasConditionF G := hasConditionF_tfae_proved.1.mpr (fun q hq hdvd =>
        (lem_2_2_brauer_proved q hq hdvd (Classical.arbitrary _)).2.1 ((lem_2_1_basics_proved.2.2.mp hR) q hq hdvd))
      obtain ⟨P2, hQ8_le⟩ := hQ8_2p.exists_le_sylow
      have h2_dvd_G : 2 ∣ Nat.card G := by
        have h1 := Subgroup.card_subgroup_dvd_card Q8
        have h2 := Subgroup.card_subgroup_dvd_card C
        have hs_ord4 : orderOf (⟨sC, Subgroup.subset_closure (by simp)⟩ : Q8) = 4 := by
          have hsC_ord : orderOf sC = 4 := by
            have hdvd : orderOf sC ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one (Subtype.ext hs4)
            rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨k, hk2, hk⟩
            have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
            have hs2_ne1 : sC ^ 2 ≠ 1 := fun h => hs_ne_inv (by
              have h1' : s ^ 2 = 1 := congr_arg Subtype.val h
              exact eq_inv_of_mul_eq_one_left (by rwa [← sq]))
            rcases this with rfl | rfl | rfl
            · exfalso; exact hs2_ne1 (by rw [orderOf_eq_one_iff.mp hk, one_pow])
            · exfalso; have := pow_orderOf_eq_one sC; rw [hk, pow_one] at this; exact hs2_ne1 this
            · exact hk
          exact (Subgroup.orderOf_coe (⟨sC, Subgroup.subset_closure (by simp)⟩ : Q8)).symm.trans hsC_ord
        have h4 : 4 ∣ Nat.card Q8 := by rw [← hs_ord4]; exact orderOf_dvd_natCard _
        exact (by decide : 2 ∣ 4).trans (h4.trans (h1.trans h2))
      have hP2_cyc : IsCyclic P2 := (hasConditionF_tfae_proved.1.mp hF) 2 Nat.prime_two h2_dvd_G x hx_ne1 hx_cop P2
      have hP2_ab := hP2_cyc.isMulCommutative
      have hc_in : cC ∈ P2 := hQ8_le (Subgroup.subset_closure (by simp))
      have hs_in : sC ∈ P2 := hQ8_le (Subgroup.subset_closure (by simp))
      have hcomm_cs := hP2_ab.is_comm.comm ⟨cC, hc_in⟩ ⟨sC, hs_in⟩
      exact hcs_ncomm (congr_arg (fun z : P2 => z.1.1) hcomm_cs)

end PSU3Automorphisms

end Rukolaine.Proofs
