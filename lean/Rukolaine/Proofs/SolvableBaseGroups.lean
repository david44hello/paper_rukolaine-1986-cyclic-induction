/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Rukolaine.Defs.CharacterRing
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Defs.SolvableDefs
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.ArtinBrauer
public import Rukolaine.Proofs.ConditionF
public import Rukolaine.Proofs.TausskyMaxClass
public import Rukolaine.Proofs.HeisenbergLocal
public import Rukolaine.Proofs.CoprimeReduction
public import Rukolaine.Proofs.PGroupDichotomy
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Concrete Solvable Base Groups (`S_4`, `GL_2(3)`, `2^- · S_4`, `AGL_2(3)`)

Complete CFSG-free verifications of `HasConditionF`, `InSolvableSylowTable`, and `HasPropertyR`
for the four nonnormal solvable base groups of Propositions 3.4, 3.5, and Theorem 1.2.
-/

@[expose] public section

noncomputable section

open scoped Classical BigOperators MatrixGroups Matrix

namespace Rukolaine.Proofs

/-! ## Section 4: Concrete Verifications for `S_4`, `GL_2(3)`, `2^- · S_4`, and `AGL_2(3)` -/

section ConcreteBaseGroups

private lemma prime_two_or_three_of_dvd {p a b : ℕ} (hp : p.Prime) (hd : p ∣ 2 ^ a * 3 ^ b) :
    p = 2 ∨ p = 3 := by
  rcases hp.dvd_mul.mp hd with h2 | h3
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))

private lemma pPart_prime_pow_mul {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    pPart p (p ^ a * q ^ b) = p ^ a := by
  unfold pPart
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]

private lemma pPart_two_24 : pPart 2 24 = 8 :=
  pPart_prime_pow_mul (a := 3) (b := 1) Nat.prime_two Nat.prime_three (by decide)

private lemma pPart_two_48 : pPart 2 48 = 16 :=
  pPart_prime_pow_mul (a := 4) (b := 1) Nat.prime_two Nat.prime_three (by decide)

private lemma pPart_three_48 : pPart 3 48 = 3 := by
  rw [show (48 : ℕ) = 3 ^ 1 * 2 ^ 4 by decide]
  exact pPart_prime_pow_mul (a := 1) (b := 4) Nat.prime_three Nat.prime_two (by decide)

private lemma pPart_two_432 : pPart 2 432 = 16 :=
  pPart_prime_pow_mul (a := 4) (b := 3) Nat.prime_two Nat.prime_three (by decide)

private lemma pPart_three_432 : pPart 3 432 = 27 := by
  rw [show (432 : ℕ) = 3 ^ 3 * 2 ^ 4 by decide]
  exact pPart_prime_pow_mul (a := 3) (b := 4) Nat.prime_three Nat.prime_two (by decide)

private lemma pPart_two_le_two_of_dvd_six {n : ℕ} (hn : n ∣ 6) : pPart 2 n ≤ 2 := by
  by_cases hn0 : n = 0
  · subst hn0; simp at hn
  have hle := Nat.pow_dvd_pow 2 ((Nat.factorization_le_iff_dvd hn0 (by decide : 6 ≠ 0)).mpr hn 2)
  have h6 : pPart 2 6 = 2 :=
    pPart_prime_pow_mul (a := 1) (b := 1) Nat.prime_two Nat.prime_three (by decide)
  change pPart 2 n ∣ pPart 2 6 at hle
  rw [h6] at hle
  exact Nat.le_of_dvd (by decide) hle

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = -1 := by
  match x with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; left; rfl
  | ⟨2, _⟩ => right; right; rfl

private lemma det_map_gf32 (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    (M.map (algebraMap (ZMod 3) (GaloisField 3 2))).det =
      algebraMap (ZMod 3) (GaloisField 3 2) M.det :=
  (RingHom.map_det (algebraMap (ZMod 3) (GaloisField 3 2)) M).symm

private lemma three_eq_zero_gf32 : (3 : GaloisField 3 2) = 0 := by
  have h1 : algebraMap (ZMod 3) (GaloisField 3 2) 3 = (3 : GaloisField 3 2) := map_ofNat _ 3
  rw [← h1, show (3 : ZMod 3) = 0 by decide, map_zero]

private lemma two_ne_zero_gf32 : (2 : GaloisField 3 2) ≠ 0 := fun h => by
  have h1 : algebraMap (ZMod 3) (GaloisField 3 2) 2 = algebraMap (ZMod 3) (GaloisField 3 2) 0 := by
    rw [map_ofNat, map_zero]; exact h
  exact (by decide : (2 : ZMod 3) ≠ 0) ((algebraMap (ZMod 3) (GaloisField 3 2)).injective h1)

private lemma neg_one_ne_one_gf32 : (-1 : GaloisField 3 2) ≠ 1 := fun h =>
  two_ne_zero_gf32 (by linear_combination -h)

/-! ### 4.1: `S_4 = Equiv.Perm (Fin 4)` -/

lemma card_S4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide

lemma hasConditionF_S4 : HasConditionF (Equiv.Perm (Fin 4)) := by
  rw [hasConditionF_tfae_proved.1]
  intro p hp hdvd
  rw [card_S4] at hdvd
  rcases prime_two_or_three_of_dvd (a := 3) (b := 1) hp hdvd with rfl | rfl
  · apply hasLocalConditionF_of_pPart_centralizer_le Nat.prime_two
    intro g hg hcop
    have h3_dec : ∀ x : Equiv.Perm (Fin 4), x ≠ 1 → x ^ 3 = 1 →
        Fintype.card {y : Equiv.Perm (Fin 4) // y * x = x * y} ≤ 3 := by decide
    have hg3 : g ^ 3 = 1 := by
      have hdvd24 : orderOf g ∣ 24 := by
        have : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
        exact this ▸ orderOf_dvd_card
      have hcop8 : Nat.Coprime (orderOf g) 8 := hcop.pow_right 3
      have hdvd3 : orderOf g ∣ 3 := hcop8.dvd_of_dvd_mul_left (show orderOf g ∣ 8 * 3 from hdvd24)
      have ho3 : orderOf g = 3 := (Nat.dvd_prime Nat.prime_three).mp hdvd3 |>.resolve_left
        (fun h => hg (orderOf_eq_one_iff.mp h))
      have hpow := pow_orderOf_eq_one g; rw [ho3] at hpow; exact hpow
    have hcard_c : Nat.card (Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 4)))) ≤ 3 := by
      have heq : Nat.card (Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 4)))) =
          Fintype.card {y : Equiv.Perm (Fin 4) // y * g = g * y} := by
        rw [Nat.card_eq_fintype_card]
        refine Fintype.card_congr
          { toFun := fun x => ⟨x.1, (Subgroup.mem_centralizer_iff.mp x.2 g rfl).symm⟩
            invFun := fun x => ⟨x.1, Subgroup.mem_centralizer_iff.mpr fun y hy => by
              rw [Set.mem_singleton_iff] at hy; subst hy; exact x.2.symm⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq]; exact h3_dec g hg hg3
    have hp_le : pPart 2 (Nat.card (Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 4))))) ≤
        Nat.card (Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 4)))) :=
      Nat.le_of_dvd Nat.card_pos (Nat.ordProj_dvd _ 2)
    have hpow2 : ∃ k, pPart 2 (Nat.card (Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 4))))) = 2 ^ k := ⟨_, rfl⟩
    rcases hpow2 with ⟨k, hk⟩
    have hle3 : 2 ^ k ≤ 3 := by omega
    have hk1 : k ≤ 1 := by by_contra h2; push Not at h2; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2; omega
    rw [hk]; exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk1)
  · exact (isCyclic_sylow_and_localF_of_not_sq_dvd Nat.prime_three (by rw [card_S4]; decide)).2

lemma inSolvableSylowTable_S4 :
    ∀ p : ℕ, p.Prime → p ∣ Nat.card (Equiv.Perm (Fin 4)) →
      ∀ P : Sylow p (Equiv.Perm (Fin 4)), InSolvableSylowTable p P := by
  intro p hp hdvd P
  rw [card_S4] at hdvd
  rcases prime_two_or_three_of_dvd (a := 3) (b := 1) hp hdvd with rfl | rfl
  · let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    let b : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    have ha4 : a ^ 4 = 1 := by decide
    have ha2 : a ^ 2 ≠ 1 := by decide
    have hb2 : b ^ 2 = 1 := by decide
    have hba : b * a * b⁻¹ = a⁻¹ := by decide
    have ha_ord : orderOf a = 4 := by
      have hdvd := orderOf_dvd_of_pow_eq_one ha4
      have hne1 : orderOf a ≠ 1 := fun h => ha2 (by rw [orderOf_eq_one_iff.mp h, one_pow])
      have hne2 : orderOf a ≠ 2 := fun h => ha2 (by have hp := pow_orderOf_eq_one a; rw [h] at hp; exact hp)
      have hle := Nat.le_of_dvd (by decide) hdvd; have hpos := orderOf_pos a
      interval_cases (orderOf a) <;> simp_all
    have hb_not : b ∉ Subgroup.zpowers a := by
      rintro ⟨k, hk⟩
      have hmod : k ≡ (k.natMod 4 : ℤ) [ZMOD 4] := by
        rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
        have h4 : (4 : ℤ) ≠ 0 := by decide
        simp [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg k h4)]
      have hk_eq : a ^ k = a ^ (k.natMod 4) := by
        have h1 := zpow_eq_zpow_iff_modEq.mpr (show k ≡ (k.natMod 4 : ℤ) [ZMOD orderOf a] by rw [ha_ord]; exact hmod)
        simpa using h1
      change a ^ k = b at hk
      rw [hk_eq] at hk
      have hlt : k.natMod 4 < 4 := by
        have h4 : (4 : ℤ) > 0 := by decide
        have := Int.emod_lt_of_pos k h4; have := Int.emod_nonneg k h4.ne'; unfold Int.natMod; omega
      interval_cases (k.natMod 4) <;> exact absurd hk (by decide)
    let S : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers a ⊔ Subgroup.zpowers b
    have hS_card : Nat.card S = 8 := by
      have haS : a ∈ S := Subgroup.mem_sup_left (Subgroup.mem_zpowers a)
      have hbS : b ∈ S := Subgroup.mem_sup_right (Subgroup.mem_zpowers b)
      have hb_inv : b⁻¹ = b := (eq_inv_of_mul_eq_one_left (by simpa [sq] using hb2)).symm
      have ha_inv : a⁻¹ = a ^ 3 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact ha4)).symm
      have hpow4 : ∀ n : ℕ, a ^ n = a ^ (n % 4) := fun n => by
        have hmod := Nat.div_add_mod n 4
        conv_lhs => rw [← hmod, pow_add, pow_mul, ha4, one_pow, one_mul]
      have hpow2 : ∀ n : ℕ, b ^ n = b ^ (n % 2) := fun n => by
        have hmod := Nat.div_add_mod n 2
        conv_lhs => rw [← hmod, pow_add, pow_mul, hb2, one_pow, one_mul]
      have hconj_pow : ∀ n : ℕ, b * a ^ n = a ^ (3 * n) * b := fun n => by
        have h1 : b * a ^ n * b⁻¹ = a ^ (3 * n) := by rw [← conj_pow, hba, ha_inv, ← pow_mul]
        calc b * a ^ n = (b * a ^ n * b⁻¹) * b := by group
          _ = a ^ (3 * n) * b := by rw [h1]
      have hW_eq : ∀ g ∈ S, ∃ i : Fin 4, ∃ j : Fin 2, g = a ^ i.val * b ^ j.val := by
        let W : Subgroup (Equiv.Perm (Fin 4)) :=
          { carrier := {g | ∃ i : Fin 4, ∃ j : Fin 2, g = a ^ i.val * b ^ j.val}
            one_mem' := ⟨0, 0, by simp⟩
            mul_mem' {u v} hu hv := by
              rcases hu with ⟨i₁, j₁, rfl⟩; rcases hv with ⟨i₂, j₂, rfl⟩
              fin_cases j₁
              · refine ⟨⟨(i₁.val + i₂.val) % 4, Nat.mod_lt _ (by decide)⟩, j₂, ?_⟩
                simp only [pow_zero, mul_one, ← mul_assoc, ← pow_add]
                rw [← hpow4]
              · refine ⟨⟨(i₁.val + 3 * i₂.val) % 4, Nat.mod_lt _ (by decide)⟩,
                  ⟨(1 + j₂.val) % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
                change a ^ i₁.val * b ^ 1 * (a ^ i₂.val * b ^ j₂.val) = _
                rw [pow_one]
                calc a ^ i₁.val * b * (a ^ i₂.val * b ^ j₂.val)
                    = a ^ i₁.val * (b * a ^ i₂.val) * b ^ j₂.val := by group
                  _ = a ^ i₁.val * (a ^ (3 * i₂.val) * b) * b ^ j₂.val := by rw [hconj_pow]
                  _ = a ^ (i₁.val + 3 * i₂.val) * b ^ (1 + j₂.val) := by rw [pow_add, pow_add, pow_one]; group
                  _ = a ^ ((i₁.val + 3 * i₂.val) % 4) * b ^ ((1 + j₂.val) % 2) := by rw [← hpow4, ← hpow2]
            inv_mem' {u} hu := by
              rcases hu with ⟨i, j, rfl⟩
              have ha_inv_pow : (a ^ i.val)⁻¹ = a ^ ((4 - i.val) % 4) :=
                (eq_inv_of_mul_eq_one_left (by
                  rw [← pow_add]
                  by_cases hi0 : i.val = 0
                  · simp [hi0]
                  · rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel (le_of_lt i.2), ha4])).symm
              fin_cases j
              · refine ⟨⟨(4 - i.val) % 4, Nat.mod_lt _ (by decide)⟩, 0, ?_⟩
                simp [ha_inv_pow]
              · refine ⟨⟨(3 * ((4 - i.val) % 4)) % 4, Nat.mod_lt _ (by decide)⟩, 1, ?_⟩
                change (a ^ i.val * b ^ 1)⁻¹ = a ^ ((3 * ((4 - i.val) % 4)) % 4) * b ^ 1
                rw [pow_one, mul_inv_rev, hb_inv, ha_inv_pow, hconj_pow, ← hpow4] }
        have hle : S ≤ W := sup_le (Subgroup.zpowers_le.mpr ⟨1, 0, by simp⟩) (Subgroup.zpowers_le.mpr ⟨0, 1, by simp⟩)
        exact fun g hg => hle hg
      let f : Fin 4 × Fin 2 → S := fun p => ⟨a ^ p.1.val * b ^ p.2.val, mul_mem (pow_mem haS _) (pow_mem hbS _)⟩
      have hf_bij : Function.Bijective f := by
        refine ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h => ?_, fun ⟨g, hg⟩ => by
          obtain ⟨i, j, rfl⟩ := hW_eq g hg; exact ⟨(i, j), rfl⟩⟩
        have hval : a ^ i₁.val * b ^ j₁.val = a ^ i₂.val * b ^ j₂.val := congr_arg Subtype.val h
        have hj : j₁ = j₂ := by
          fin_cases j₁ <;> fin_cases j₂
          · rfl
          · exfalso; apply hb_not
            change a ^ i₁.val * b ^ 0 = a ^ i₂.val * b ^ 1 at hval; rw [pow_zero, pow_one, mul_one] at hval
            have : b = (a ^ i₂.val)⁻¹ * a ^ i₁.val := by rw [hval]; group
            rw [this]; exact mul_mem (inv_mem (pow_mem (Subgroup.mem_zpowers a) _)) (pow_mem (Subgroup.mem_zpowers a) _)
          · exfalso; apply hb_not
            change a ^ i₁.val * b ^ 1 = a ^ i₂.val * b ^ 0 at hval; rw [pow_zero, pow_one, mul_one] at hval
            have : b = (a ^ i₁.val)⁻¹ * a ^ i₂.val := by rw [← hval]; group
            rw [this]; exact mul_mem (inv_mem (pow_mem (Subgroup.mem_zpowers a) _)) (pow_mem (Subgroup.mem_zpowers a) _)
          · rfl
        subst hj
        have ha_eq : a ^ i₁.val = a ^ i₂.val := mul_right_cancel hval
        have hmod := pow_eq_pow_iff_modEq.mp ha_eq
        rw [ha_ord, Nat.ModEq, Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hmod
        exact Prod.ext (Fin.ext hmod) rfl
      rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      decide
    have hSp : IsPGroup 2 S := IsPGroup.of_card (n := 3) hS_card
    have hS_iso : Nonempty (S ≃* DihedralGroup 4) := by
      have haS : a ∈ S := Subgroup.mem_sup_left (Subgroup.mem_zpowers a)
      have hbS : b ∈ S := Subgroup.mem_sup_right (Subgroup.mem_zpowers b)
      exact dihedral_iso_of_gens_pub (by decide) (⟨a, haS⟩ : S) (⟨b, hbS⟩ : S)
        ((orderOf_injective S.subtype Subtype.val_injective ⟨a, haS⟩).symm.trans ha_ord)
        (fun ⟨k, hk⟩ => hb_not ⟨k, by have := congr_arg Subtype.val hk; simpa using this⟩)
        (Subtype.ext hba) (Subtype.ext hb2) hS_card
    obtain ⟨P0, hP0_eq⟩ : ∃ P0 : Sylow 2 (Equiv.Perm (Fin 4)), (P0 : Subgroup _) = S :=
      ⟨sylowOfCardEqPPart S hSp (by rw [hS_card, card_S4, pPart_two_24]), rfl⟩
    obtain ⟨eS⟩ := hS_iso
    have hP0_iso : Nonempty (P0 ≃* DihedralGroup 4) := ⟨(MulEquiv.subgroupCongr hP0_eq).trans eS⟩
    exact inSolvableSylowTable_of_sylow (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨3, le_refl 3, hP0_iso⟩⟩))) : InSolvableSylowTable 2 P0)
  · exact Or.inl ((isCyclic_sylow_and_localF_of_not_sq_dvd Nat.prime_three (by rw [card_S4]; decide)).1 P)

theorem hasPropertyR_S4 : HasPropertyR (Equiv.Perm (Fin 4)) :=
  hasPropertyR_of_sylow_table hasConditionF_S4 inSolvableSylowTable_S4

/-! ### 4.2: `GL_2(3) = Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)` -/

lemma card_GL2_3 : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48 := by
  let S := {p : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 // p.1 * p.2.2.2 - p.2.1 * p.2.2.1 ≠ 0}
  let e : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ≃ S :=
    { toFun := fun A => ⟨(A.1 0 0, A.1 0 1, A.1 1 0, A.1 1 1), by
        have hdet : IsUnit A.1.det := (Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit
        simpa [Matrix.det_fin_two] using hdet.ne_zero⟩
      invFun := fun p =>
        let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![p.1.1, p.1.2.1], ![p.1.2.2.1, p.1.2.2.2]]
        Matrix.GeneralLinearGroup.mkOfDetNeZero M (by simpa [M, Matrix.det_fin_two] using p.2)
      left_inv := fun A => Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      right_inv := fun p => Subtype.ext (by rfl) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- Centralizer of any element of order `3` in `GL_2(3)` has order dividing `6`, and its only
`3'`-elements are `±1`. -/
private lemma centralizer_order3_GL2_3 (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (hA_ne1 : A ≠ 1) (hA3 : A ^ 3 = 1) :
    Nat.card (Subgroup.centralizer ({A} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))) ∣ 6 ∧
    ∀ B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3),
      B * A = A * B → Nat.Coprime (orderOf B) 3 → B = 1 ∨ B = -1 := by
  let N : Matrix (Fin 2) (Fin 2) (ZMod 3) := A.1 - 1
  have hN3 : N ^ 3 = 0 := by
    have hA3m : A.1 ^ 3 = 1 := congr_arg Units.val hA3
    have hexp : (A.1 - 1) ^ 3 = A.1 ^ 3 - 3 • A.1 ^ 2 + 3 • A.1 - 1 := by
      rw [pow_three, pow_two]; noncomm_ring
    have h3z : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 3), (3 : ℕ) • M = 0 := fun M => by
      ext i j; simp [show (3 : ZMod 3) = 0 by decide]
    change (A.1 - 1) ^ 3 = 0
    rw [hexp, h3z, h3z, hA3m]; simp
  have hN_ne0 : N ≠ 0 := fun h0 => hA_ne1 (Units.ext (sub_eq_zero.mp h0))
  have hex_vw : ∃ v w : Fin 2 → ZMod 3, v ≠ 0 ∧ N.mulVec v = 0 ∧ N.mulVec w = v := by
    have hex_w0 : ∃ w₀ : Fin 2 → ZMod 3, N.mulVec w₀ ≠ 0 := by
      by_contra hall; push Not at hall
      apply hN_ne0; ext i j
      have := congr_fun (hall (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using this
    obtain ⟨w₀, hw₀⟩ := hex_w0
    by_cases h1 : N.mulVec (N.mulVec w₀) = 0
    · exact ⟨N.mulVec w₀, w₀, hw₀, h1, rfl⟩
    · refine ⟨N.mulVec (N.mulVec w₀), N.mulVec w₀, h1, ?_, rfl⟩
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show N * N * N = N ^ 3 by rw [pow_three, mul_assoc],
        hN3, Matrix.zero_mulVec]
  obtain ⟨v, w, hv_ne0, hNv, hNw⟩ := hex_vw
  have hlin : ∀ a b : ZMod 3, a • v + b • w = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    have h1 : N.mulVec (a • v + b • w) = 0 := by rw [hab, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hNv, hNw, smul_zero, zero_add] at h1
    have hb0 : b = 0 := (smul_eq_zero.mp h1).resolve_right hv_ne0
    rw [hb0, zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.mp hab).resolve_right hv_ne0, hb0⟩
  have hspan : ∀ u : Fin 2 → ZMod 3, ∃ a b : ZMod 3, u = a • v + b • w := by
    let f : ZMod 3 × ZMod 3 → (Fin 2 → ZMod 3) := fun p => p.1 • v + p.2 • w
    have hf_inj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
      have hsub : (a₁ - a₂) • v + (b₁ - b₂) • w = 0 := by
        ext i; have hi := congr_fun h i; simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linear_combination hi
      obtain ⟨ha, hb⟩ := hlin _ _ hsub
      exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)
    have hf_bij := bijective_of_injective_of_card_eq hf_inj (by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide)
    intro u; obtain ⟨⟨a, b⟩, hab⟩ := hf_bij.2 u; exact ⟨a, b, hab.symm⟩
  have hB_form : ∀ B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3), B * A = A * B →
      ∃ c : (ZMod 3)ˣ, ∃ d : ZMod 3, B.1.mulVec v = c.1 • v ∧ B.1.mulVec w = c.1 • w + d • v := fun B hcomm_u => by
    have hcomm : B.1 * A.1 = A.1 * B.1 := congr_arg Units.val hcomm_u
    have hcommN : B.1 * N = N * B.1 := by dsimp only [N]; rw [mul_sub, sub_mul, mul_one, one_mul, hcomm]
    have hNBv : N.mulVec (B.1.mulVec v) = 0 := by
      rw [Matrix.mulVec_mulVec, ← hcommN, ← Matrix.mulVec_mulVec, hNv, Matrix.mulVec_zero]
    obtain ⟨c, d0, hBv⟩ := hspan (B.1.mulVec v)
    have hd0 : d0 = 0 := by
      rw [hBv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hNv, hNw, smul_zero, zero_add] at hNBv
      exact (smul_eq_zero.mp hNBv).resolve_right hv_ne0
    rw [hd0, zero_smul, add_zero] at hBv
    have hc_ne0 : c ≠ 0 := fun hc0 => hv_ne0 (by
      rw [hc0, zero_smul] at hBv
      have hinv := congr_arg (B⁻¹).1.mulVec hBv
      simpa [Matrix.mulVec_mulVec] using hinv)
    obtain ⟨d, c', hBw⟩ := hspan (B.1.mulVec w)
    have hNBw : N.mulVec (B.1.mulVec w) = c • v := by
      rw [Matrix.mulVec_mulVec, ← hcommN, ← Matrix.mulVec_mulVec, hNw, hBv]
    rw [hBw, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hNv, hNw, smul_zero, zero_add] at hNBw
    have hcc' : c' = c := by
      have hsub : (c' - c) • v = 0 := by rw [sub_smul, hNBw, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne0)
    refine ⟨Units.mk0 c hc_ne0, d, hBv, by rw [hBw, hcc', add_comm]; rfl⟩
  constructor
  · let φC : Subgroup.centralizer ({A} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) → (ZMod 3)ˣ × ZMod 3 :=
      fun B =>
        let hB := hB_form B.1 (Subgroup.mem_centralizer_iff.mp B.2 A rfl).symm
        (hB.choose, hB.choose_spec.choose)
    have hφC_inj : Function.Injective φC := fun B₁ B₂ h => by
      have hB₁ := hB_form B₁.1 (Subgroup.mem_centralizer_iff.mp B₁.2 A rfl).symm
      have hB₂ := hB_form B₂.1 (Subgroup.mem_centralizer_iff.mp B₂.2 A rfl).symm
      have hc : hB₁.choose = hB₂.choose := congr_arg Prod.fst h
      have hd : hB₁.choose_spec.choose = hB₂.choose_spec.choose := congr_arg Prod.snd h
      have h1 := hB₁.choose_spec.choose_spec
      have h2 := hB₂.choose_spec.choose_spec
      have hveq : B₁.1.1.mulVec v = B₂.1.1.mulVec v := by rw [h1.1, h2.1, hc]
      have hweq : B₁.1.1.mulVec w = B₂.1.1.mulVec w := by
        rw [h1.2, h2.2]; exact congrArg₂ (fun (c : (ZMod 3)ˣ) (d : ZMod 3) => c.1 • w + d • v) hc hd
      apply Subtype.ext; apply Units.ext
      apply Matrix.ext_of_mulVec_single; intro j
      obtain ⟨a, b, hj⟩ := hspan (Pi.single j 1)
      rw [hj, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hveq, hweq]
    have hcard_le6 : Nat.card (Subgroup.centralizer ({A} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))) ≤ 6 :=
      (Nat.card_le_card_of_injective φC hφC_inj).trans (by
        rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide)
    have h3_dvd : 3 ∣ Nat.card (Subgroup.centralizer ({A} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))) := by
      let C := Subgroup.centralizer ({A} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
      let _ : Fintype C := Fintype.ofFinite C
      have hA_in : A ∈ C := Subgroup.mem_centralizer_iff.mpr fun y hy => by
        rw [Set.mem_singleton_iff] at hy; subst hy; rfl
      have ho3 : orderOf (⟨A, hA_in⟩ : C) = 3 :=
        (orderOf_injective C.subtype Subtype.val_injective ⟨A, hA_in⟩).symm.trans (orderOf_eq_prime hA3 hA_ne1)
      have hdvd := orderOf_dvd_card (x := (⟨A, hA_in⟩ : C))
      rw [ho3, ← Nat.card_eq_fintype_card] at hdvd; exact hdvd
    rcases h3_dvd with ⟨m, hm⟩
    have hm_le2 : m ≤ 2 := by omega
    have hm_pos : 0 < m := by
      have : 0 < Nat.card (Subgroup.centralizer ({A} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))) := Nat.card_pos
      omega
    rw [hm]; interval_cases m <;> decide
  · intro B hcomm hcop3
    obtain ⟨c, d, hBv, hBw⟩ := hB_form B hcomm
    have hc_cases : c.1 = 1 ∨ c.1 = -1 := by
      rcases zmod3_cases c.1 with h0 | h1 | hm1
      · exact absurd h0 c.ne_zero
      · exact Or.inl h1
      · exact Or.inr hm1
    have hB3_v : (B ^ 3).1.mulVec v = c.1 • v := by
      have hpow : ∀ n : ℕ, (B ^ n).1.mulVec v = (c.1 ^ n) • v := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul, pow_succ', mul_comm]
      rw [hpow 3]; congr 1; rcases hc_cases with hc | hc <;> rw [hc] <;> ring
    have hB3_w : (B ^ 3).1.mulVec w = c.1 • w := by
      have hB2_val : (B ^ 2).1 = B.1 * B.1 := by rw [sq, Units.val_mul]
      have hB3_val : (B ^ 3).1 = B.1 * (B ^ 2).1 := by rw [pow_succ', Units.val_mul]
      have h1 : (B ^ 2).1.mulVec w = (c.1 ^ 2) • w + (2 * c.1 * d) • v := by
        rw [hB2_val, ← Matrix.mulVec_mulVec, hBw, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          hBw, hBv, smul_add, smul_smul, smul_smul, ← sq, add_assoc]
        congr 1; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hB3_val, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hBw, hBv, smul_add, smul_smul, smul_smul, smul_smul, add_assoc]
      have h30 : (c.1 ^ 2 * d + c.1 * (2 * c.1 * d)) = 0 := by
        have : c.1 ^ 2 * d + c.1 * (2 * c.1 * d) = 3 * (c.1 ^ 2 * d) := by ring
        rw [this, show (3 : ZMod 3) = 0 by decide, zero_mul]
      have hadd0 : (c.1 ^ 2 * d) • v + (2 * c.1 * d * c.1) • v = 0 := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination h30 * v i
      rw [hadd0, add_zero]; congr 1; rcases hc_cases with hc | hc <;> rw [hc] <;> ring
    have hB3_eq : B ^ 3 = if c.1 = 1 then 1 else -1 := by
      apply Units.ext; apply Matrix.ext_of_mulVec_single; intro j
      obtain ⟨a, b, hj⟩ := hspan (Pi.single j 1)
      rw [hj, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hB3_v, hB3_w]
      rcases hc_cases with hc1 | hcm1
      · simp [hc1]
      · have hne : c.1 ≠ 1 := by rw [hcm1]; decide
        simp only [hne, ↓reduceIte]
        simp only [hcm1, Units.val_neg, Units.val_one,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.neg_mulVec, Matrix.one_mulVec,
          neg_one_smul, smul_neg]
    have hB6 : B ^ 6 = 1 := by
      rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hB3_eq]
      split_ifs <;> simp
    have hdvd2 : orderOf B ∣ 2 :=
      hcop3.dvd_of_dvd_mul_right (show orderOf B ∣ 2 * 3 from orderOf_dvd_of_pow_eq_one hB6)
    have hB2 : B ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd2
    have hBeq : B = B ^ 3 := by rw [pow_succ, hB2, one_mul]
    rw [hBeq, hB3_eq]; split_ifs <;> simp

lemma hasConditionF_GL2_3 : HasConditionF (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
  rw [hasConditionF_tfae_proved.1]
  intro p hp hdvd
  rw [card_GL2_3] at hdvd
  rcases prime_two_or_three_of_dvd (a := 4) (b := 1) hp hdvd with rfl | rfl
  · apply hasLocalConditionF_of_pPart_centralizer_le Nat.prime_two
    intro A hA_ne1 hcop
    have hA3 : A ^ 3 = 1 := by
      let _ : Fintype (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := Fintype.ofFinite _
      have hdvd48 : orderOf A ∣ 48 := by rw [← card_GL2_3, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
      have hcop16 : Nat.Coprime (orderOf A) 16 := hcop.pow_right 4
      have hdvd3 : orderOf A ∣ 3 := hcop16.dvd_of_dvd_mul_left (show orderOf A ∣ 16 * 3 from hdvd48)
      have ho3 : orderOf A = 3 := (Nat.dvd_prime Nat.prime_three).mp hdvd3 |>.resolve_left
        (fun h => hA_ne1 (orderOf_eq_one_iff.mp h))
      have hpow := pow_orderOf_eq_one A; rw [ho3] at hpow; exact hpow
    exact pPart_two_le_two_of_dvd_six (centralizer_order3_GL2_3 A hA_ne1 hA3).1
  · exact (isCyclic_sylow_and_localF_of_not_sq_dvd Nat.prime_three (by rw [card_GL2_3]; decide)).2

lemma sylow2_iso_SD16_GL2_3 (P : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) :
    Nonempty (P ≃* SemidihedralGroup 4 (le_refl 4)) := by
  let a : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    ⟨Matrix.of ![![0, 1], ![1, 1]], Matrix.of ![![2, 1], ![1, 0]], by decide, by decide⟩
  let b : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    ⟨Matrix.of ![![1, 1], ![0, 2]], Matrix.of ![![1, 1], ![0, 2]], by decide, by decide⟩
  have ha8 : a ^ 8 = 1 := Units.ext (by decide)
  have ha4 : a ^ 4 ≠ 1 := fun h => (by decide : (a ^ 4).1 ≠ (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) (congr_arg Units.val h)
  have hb2 : b ^ 2 = 1 := Units.ext (by decide)
  have hba : b * a * b⁻¹ = a ^ 3 := Units.ext (by decide)
  have ha_ord : orderOf a = 8 := by
    have hdvd := orderOf_dvd_of_pow_eq_one ha8
    have hne1 : orderOf a ≠ 1 := fun h => ha4 (by rw [orderOf_eq_one_iff.mp h, one_pow])
    have hne2 : orderOf a ≠ 2 := fun h => ha4 (by
      have hp := pow_orderOf_eq_one a; rw [h] at hp
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hp, one_pow])
    have hne4 : orderOf a ≠ 4 := fun h => ha4 (by have hp := pow_orderOf_eq_one a; rw [h] at hp; exact hp)
    have hle := Nat.le_of_dvd (by decide) hdvd; have hpos := orderOf_pos a
    interval_cases (orderOf a) <;> simp_all
  have hb_not : b ∉ Subgroup.zpowers a := by
    rintro ⟨k, hk⟩
    have hmod : k ≡ (k.natMod 8 : ℤ) [ZMOD 8] := by
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have h8 : (8 : ℤ) ≠ 0 := by decide
      simp [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg k h8)]
    have hk_eq : a ^ k = a ^ (k.natMod 8) := by
      have h1 := zpow_eq_zpow_iff_modEq.mpr (show k ≡ (k.natMod 8 : ℤ) [ZMOD orderOf a] by rw [ha_ord]; exact hmod)
      simpa using h1
    change a ^ k = b at hk
    rw [hk_eq] at hk
    have hlt : k.natMod 8 < 8 := by
      have h8 : (8 : ℤ) > 0 := by decide
      have := Int.emod_lt_of_pos k h8; have := Int.emod_nonneg k h8.ne'; unfold Int.natMod; omega
    have hval := congr_arg Units.val hk
    interval_cases (k.natMod 8) <;> exact absurd hval (by decide)
  let S : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := Subgroup.zpowers a ⊔ Subgroup.zpowers b
  have hS_card : Nat.card S = 16 := by
    have haS : a ∈ S := Subgroup.mem_sup_left (Subgroup.mem_zpowers a)
    have hbS : b ∈ S := Subgroup.mem_sup_right (Subgroup.mem_zpowers b)
    have hconj_pow : ∀ n : ℕ, b * a ^ n * b⁻¹ = a ^ (3 * n) := fun n => by
      rw [← conj_pow, hba, ← pow_mul]
    have hb_inv : b⁻¹ = b := (eq_inv_of_mul_eq_one_left (by simpa [sq] using hb2)).symm
    have hpow8 : ∀ n : ℕ, a ^ n = a ^ (n % 8) := fun n => by
      have hmod := Nat.div_add_mod n 8
      conv_lhs => rw [← hmod, pow_add, pow_mul, ha8, one_pow, one_mul]
    have hpow2 : ∀ n : ℕ, b ^ n = b ^ (n % 2) := fun n => by
      have hmod := Nat.div_add_mod n 2
      conv_lhs => rw [← hmod, pow_add, pow_mul, hb2, one_pow, one_mul]
    have hW_eq : ∀ g ∈ S, ∃ i : Fin 8, ∃ j : Fin 2, g = a ^ i.val * b ^ j.val := by
      let W : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
        { carrier := {g | ∃ i : Fin 8, ∃ j : Fin 2, g = a ^ i.val * b ^ j.val}
          one_mem' := ⟨0, 0, by simp⟩
          mul_mem' {u v} hu hv := by
            rcases hu with ⟨i₁, j₁, rfl⟩; rcases hv with ⟨i₂, j₂, rfl⟩
            fin_cases j₁
            · refine ⟨⟨(i₁.val + i₂.val) % 8, Nat.mod_lt _ (by decide)⟩, j₂, ?_⟩
              simp only [pow_zero, mul_one, ← mul_assoc, ← pow_add]
              rw [← hpow8]
            · refine ⟨⟨(i₁.val + 3 * i₂.val) % 8, Nat.mod_lt _ (by decide)⟩,
                ⟨(1 + j₂.val) % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
              have hcomm : b * a ^ i₂.val = a ^ (3 * i₂.val) * b := by
                rw [← hconj_pow i₂.val]; group
              change a ^ i₁.val * b ^ 1 * (a ^ i₂.val * b ^ j₂.val) = _
              rw [pow_one]
              calc a ^ i₁.val * b * (a ^ i₂.val * b ^ j₂.val)
                  = a ^ i₁.val * (b * a ^ i₂.val) * b ^ j₂.val := by group
                _ = a ^ i₁.val * (a ^ (3 * i₂.val) * b) * b ^ j₂.val := by rw [hcomm]
                _ = a ^ (i₁.val + 3 * i₂.val) * b ^ (1 + j₂.val) := by rw [pow_add, pow_add, pow_one]; group
                _ = a ^ ((i₁.val + 3 * i₂.val) % 8) * b ^ ((1 + j₂.val) % 2) := by rw [← hpow8, ← hpow2]
          inv_mem' {u} hu := by
            rcases hu with ⟨i, j, rfl⟩
            have ha_inv_pow : (a ^ i.val)⁻¹ = a ^ ((8 - i.val) % 8) :=
              (eq_inv_of_mul_eq_one_left (by
                rw [← pow_add]
                have hle : i.val ≤ 8 := le_of_lt i.2
                by_cases hi0 : i.val = 0
                · simp [hi0]
                · rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel hle, ha8])).symm
            fin_cases j
            · refine ⟨⟨(8 - i.val) % 8, Nat.mod_lt _ (by decide)⟩, 0, ?_⟩
              simp [ha_inv_pow]
            · refine ⟨⟨(3 * ((8 - i.val) % 8)) % 8, Nat.mod_lt _ (by decide)⟩, 1, ?_⟩
              change (a ^ i.val * b ^ 1)⁻¹ = a ^ ((3 * ((8 - i.val) % 8)) % 8) * b ^ 1
              rw [pow_one, mul_inv_rev, hb_inv, ha_inv_pow]
              have hcomm : b * a ^ ((8 - i.val) % 8) = a ^ (3 * ((8 - i.val) % 8)) * b := by
                rw [← hconj_pow]; group
              rw [hcomm, ← hpow8] }
      have hle : S ≤ W := sup_le (Subgroup.zpowers_le.mpr ⟨1, 0, by simp⟩) (Subgroup.zpowers_le.mpr ⟨0, 1, by simp⟩)
      exact fun g hg => hle hg
    let f : Fin 8 × Fin 2 → S := fun p => ⟨a ^ p.1.val * b ^ p.2.val, mul_mem (pow_mem haS _) (pow_mem hbS _)⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h => ?_, fun ⟨g, hg⟩ => by
        obtain ⟨i, j, rfl⟩ := hW_eq g hg; exact ⟨(i, j), rfl⟩⟩
      have hval : a ^ i₁.val * b ^ j₁.val = a ^ i₂.val * b ^ j₂.val := congr_arg Subtype.val h
      have hj : j₁ = j₂ := by
        fin_cases j₁ <;> fin_cases j₂
        · rfl
        · exfalso; apply hb_not
          change a ^ i₁.val * b ^ 0 = a ^ i₂.val * b ^ 1 at hval; rw [pow_zero, pow_one, mul_one] at hval
          have : b = (a ^ i₂.val)⁻¹ * a ^ i₁.val := by rw [hval]; group
          rw [this]; exact mul_mem (inv_mem (pow_mem (Subgroup.mem_zpowers a) _)) (pow_mem (Subgroup.mem_zpowers a) _)
        · exfalso; apply hb_not
          change a ^ i₁.val * b ^ 1 = a ^ i₂.val * b ^ 0 at hval; rw [pow_zero, pow_one, mul_one] at hval
          have : b = (a ^ i₁.val)⁻¹ * a ^ i₂.val := by rw [← hval]; group
          rw [this]; exact mul_mem (inv_mem (pow_mem (Subgroup.mem_zpowers a) _)) (pow_mem (Subgroup.mem_zpowers a) _)
        · rfl
      subst hj
      have ha_eq : a ^ i₁.val = a ^ i₂.val := mul_right_cancel hval
      have hmod := pow_eq_pow_iff_modEq.mp ha_eq
      rw [ha_ord, Nat.ModEq, Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hmod
      exact Prod.ext (Fin.ext hmod) rfl
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide
  have hSp : IsPGroup 2 S := IsPGroup.of_card (n := 4) hS_card
  obtain ⟨eS⟩ := semidihedral_iso_of_gens_pub (le_refl 4)
    (⟨a, Subgroup.mem_sup_left (Subgroup.mem_zpowers a)⟩ : S)
    (⟨b, Subgroup.mem_sup_right (Subgroup.mem_zpowers b)⟩ : S)
    ((orderOf_injective S.subtype Subtype.val_injective _).symm.trans ha_ord)
    (fun ⟨k, hk⟩ => hb_not ⟨k, by have := congr_arg Subtype.val hk; simpa using this⟩)
    (Subtype.ext hba) (Subtype.ext hb2) hS_card
  obtain ⟨P0, hP0_eq⟩ : ∃ P0 : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)), (P0 : Subgroup _) = S :=
    ⟨sylowOfCardEqPPart S hSp (by rw [hS_card, card_GL2_3, pPart_two_48]), rfl⟩
  let e0 : P0 ≃* SemidihedralGroup 4 (le_refl 4) := (MulEquiv.subgroupCongr hP0_eq).trans eS
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) P0 P
  have hy_iff : ∀ z, z ∈ (P : Subgroup _) ↔ g⁻¹ * z * g ∈ (P0 : Subgroup _) := fun z => by
    rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
    change z ∈ Subgroup.map (MulAut.conj g).toMonoidHom (P0 : Subgroup _) ↔ _
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa [MulAut.conj_apply, mul_assoc] using hx
    · intro hz; exact ⟨g⁻¹ * z * g, hz, by simp [MulAut.conj_apply, mul_assoc]⟩
  let eConj : P ≃* P0 :=
    { toFun := fun y => ⟨g⁻¹ * y.1 * g, (hy_iff y.1).mp y.2⟩
      invFun := fun x => ⟨g * x.1 * g⁻¹, (hy_iff _).mpr (by simp [mul_assoc, x.2])⟩
      left_inv := fun y => Subtype.ext (by group)
      right_inv := fun x => Subtype.ext (by group)
      map_mul' := fun x y => Subtype.ext (by
        change g⁻¹ * (x.1 * y.1) * g = (g⁻¹ * x.1 * g) * (g⁻¹ * y.1 * g); group) }
  exact ⟨eConj.trans e0⟩

lemma inSolvableSylowTable_GL2_3 :
    ∀ p : ℕ, p.Prime → p ∣ Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) →
      ∀ P : Sylow p (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)), InSolvableSylowTable p P := by
  intro p hp hdvd P
  rw [card_GL2_3] at hdvd
  rcases prime_two_or_three_of_dvd (a := 4) (b := 1) hp hdvd with rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨4, le_refl 4, sylow2_iso_SD16_GL2_3 P⟩)⟩)))
  · exact Or.inl ((isCyclic_sylow_and_localF_of_not_sq_dvd Nat.prime_three (by rw [card_GL2_3]; decide)).1 P)

theorem hasPropertyR_GL2_3 : HasPropertyR (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
  hasPropertyR_of_sylow_table hasConditionF_GL2_3 inSolvableSylowTable_GL2_3

/-- Concrete `Q_8`-by-`S_3` presentation (`t^2 = 1`) in `GL_2(3)`. -/
lemma exists_Q8_S3_presentation_GL2_3 :
    ∃ i j k x t : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3),
      i ^ 2 ≠ 1 ∧ i ^ 4 = 1 ∧ j ^ 2 = i ^ 2 ∧ i * j = k ∧ j * i = i ^ 2 * k ∧
      x ^ 3 = 1 ∧ x * i * x⁻¹ = j ∧ x * j * x⁻¹ = k ∧
      t * x * t⁻¹ = x⁻¹ ∧ t * i * t⁻¹ = i⁻¹ ∧ t ^ 2 = 1 := by
  let i : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    ⟨Matrix.of ![![0, 2], ![1, 0]], Matrix.of ![![0, 1], ![2, 0]], by decide, by decide⟩
  let j : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    ⟨Matrix.of ![![2, 1], ![1, 1]], Matrix.of ![![1, 2], ![2, 2]], by decide, by decide⟩
  let k : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    ⟨Matrix.of ![![2, 2], ![2, 1]], Matrix.of ![![1, 1], ![1, 2]], by decide, by decide⟩
  let x : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    ⟨Matrix.of ![![2, 2], ![1, 0]], Matrix.of ![![0, 1], ![2, 2]], by decide, by decide⟩
  let t : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]], by decide, by decide⟩
  refine ⟨i, j, k, x, t,
    fun h => (by decide : (i ^ 2).1 ≠ (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) (congr_arg Units.val h),
    Units.ext (by decide), Units.ext (by decide), Units.ext (by decide), Units.ext (by decide),
    Units.ext (by decide), Units.ext (by decide), Units.ext (by decide),
    Units.ext (by decide), Units.ext (by decide), Units.ext (by decide)⟩

/-! ### 4.3: `TwoMinusPGL2 3` (`2^- · S_4`) -/

private lemma exists_sq_neg_one_gf32 : ∃ α : GaloisField 3 2, α ^ 2 = -1 := by
  have hcard : Nat.card (GaloisField 3 2) = 9 := GaloisField.card 3 2 (by decide)
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  have hcard_u : Nat.card (GaloisField 3 2)ˣ = 8 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcard]
  obtain ⟨g, hg⟩ := (inferInstance : IsCyclic (GaloisField 3 2)ˣ)
  have hg_ord : orderOf g = 8 := by
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun y _ => hg y
    have h1 : Nat.card (Subgroup.zpowers g) = 8 := by
      rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hcard_u]
    rwa [Nat.card_zpowers] at h1
  refine ⟨(g ^ 2 : (GaloisField 3 2)ˣ).1, ?_⟩
  have h4 : ((g ^ 2 : (GaloisField 3 2)ˣ).1) ^ 2 = (g ^ 4 : (GaloisField 3 2)ˣ).1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul]
  rw [h4]
  have hsq : ((g ^ 4 : (GaloisField 3 2)ˣ).1) ^ 2 = 1 := by
    have h8 : g ^ 8 = 1 := by have h := pow_orderOf_eq_one g; rw [hg_ord] at h; exact h
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, show 4 * 2 = 8 by decide, h8, Units.val_one]
  have hne1 : (g ^ 4 : (GaloisField 3 2)ˣ).1 ≠ 1 := fun h1 => by
    have h4u : g ^ 4 = 1 := Units.ext h1
    have hdvd : 8 ∣ 4 := hg_ord ▸ orderOf_dvd_of_pow_eq_one h4u
    exact (by decide : ¬ 8 ∣ 4) hdvd
  rcases sq_eq_one_iff.mp hsq with h1 | hneg1
  · exact absurd h1 hne1
  · exact hneg1

private lemma embedSL2_mem_twoMinusPGL2_3 (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (c : GaloisField 3 2) (hc : c ^ 2 * algebraMap (ZMod 3) (GaloisField 3 2) A.1.det = 1) :
    let M : SL(2, GaloisField 3 2) :=
      ⟨c • A.1.map (algebraMap (ZMod 3) (GaloisField 3 2)), by
        rw [Matrix.det_smul, Fintype.card_fin, det_map_gf32]; exact hc⟩
    M ∈ TwoMinusPGL2 3 := by
  intro M
  change Matrix.SpecialLinearGroup.toPGL M ∈ Subgroup.map (gl2ToPGL2Sq 3) ⊤
  refine ⟨A, Subgroup.mem_top A, ?_⟩
  apply QuotientGroup.eq.mpr
  rw [Subgroup.mem_center_iff]; intro X
  apply Units.ext
  let eA : Matrix.GeneralLinearGroup (Fin 2) (GaloisField 3 2) :=
    Units.map (RingHom.mapMatrix (algebraMap (ZMod 3) (GaloisField 3 2))).toMonoidHom A
  have hM : (Matrix.SpecialLinearGroup.toGL M).1 = c • eA.1 := rfl
  have hprod : (eA⁻¹ * Matrix.SpecialLinearGroup.toGL M).1 = c • (1 : Matrix (Fin 2) (Fin 2) (GaloisField 3 2)) := by
    rw [Units.val_mul, hM, Matrix.mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  change X.1 * (eA⁻¹ * Matrix.SpecialLinearGroup.toGL M).1 = (eA⁻¹ * Matrix.SpecialLinearGroup.toGL M).1 * X.1
  rw [hprod, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

lemma card_TwoMinusPGL2_3 : Nat.card (TwoMinusPGL2 3) = 48 := by
  obtain ⟨α, hα⟩ := exists_sq_neg_one_gf32
  -- Surjective hom `toPGL : TwoMinusPGL2 3 →* (Subgroup.map (gl2ToPGL2Sq 3) ⊤)` has kernel `{±1}` of size 2,
  -- and `Subgroup.map (gl2ToPGL2Sq 3) ⊤` has size `48 / 2 = 24`!
  let imPGL := Subgroup.map (gl2ToPGL2Sq 3) ⊤
  have him_card : Nat.card imPGL = 24 := by
    -- `ker (gl2ToPGL2Sq 3) = {±1}` of size 2!
    have hker_card : Nat.card (gl2ToPGL2Sq 3).ker = 2 := by
      have hker_eq : ∀ A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3),
          A ∈ (gl2ToPGL2Sq 3).ker ↔ A = 1 ∨ A = -1 := fun A => by
        constructor
        · intro hA
          have hcent : Units.map (RingHom.mapMatrix (algebraMap (ZMod 3) (GaloisField 3 2))).toMonoidHom A ∈
              Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (GaloisField 3 2)) :=
            (QuotientGroup.eq_one_iff _).mp hA
          -- Commuting with `[[1, 1], [0, 1]]` and `[[1, 0], [1, 1]]` forces `A` to be scalar in `ZMod 3`!
          let E1 : Matrix.GeneralLinearGroup (Fin 2) (GaloisField 3 2) :=
            ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]], by ext i j; fin_cases i <;> fin_cases j <;> simp,
              by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
          let E2 : Matrix.GeneralLinearGroup (Fin 2) (GaloisField 3 2) :=
            ⟨Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![1, 0], ![-1, 1]], by ext i j; fin_cases i <;> fin_cases j <;> simp,
              by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
          have hc1 := congr_arg Units.val (Subgroup.mem_center_iff.mp hcent E1)
          have hc2 := congr_arg Units.val (Subgroup.mem_center_iff.mp hcent E2)
          have hinj := (algebraMap (ZMod 3) (GaloisField 3 2)).injective
          have h10 : A.1 1 0 = 0 := by
            have h00 := congr_fun (congr_fun hc1 0) 0
            simp [E1, Matrix.mul_apply, Fin.sum_univ_two] at h00; exact h00
          have h01 : A.1 0 1 = 0 := by
            have h00 := congr_fun (congr_fun hc2 0) 0
            simp [E2, Matrix.mul_apply, Fin.sum_univ_two] at h00; exact h00
          have hdiag : A.1 0 0 = A.1 1 1 := hinj (by
            have h01' := congr_fun (congr_fun hc1 0) 1
            simp [E1, Matrix.mul_apply, Fin.sum_univ_two] at h01'
            linear_combination -h01')
          have hne0 : A.1 0 0 ≠ 0 := fun h0 => by
            have hdet := (Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit |>.ne_zero
            simp [Matrix.det_fin_two, h0, h10] at hdet
          rcases zmod3_cases (A.1 0 0) with h0 | h1 | h2
          · exact absurd h0 hne0
          · left; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h10, h01, ← hdiag]
          · right; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h2, h10, h01, ← hdiag]
        · rintro (rfl | rfl)
          · exact (gl2ToPGL2Sq 3).ker.one_mem
          · rw [MonoidHom.mem_ker]; apply (QuotientGroup.eq_one_iff _).mpr
            rw [Subgroup.mem_center_iff]; intro X; apply Units.ext; simp [Units.val_neg]
      have hne_gl : (-1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) ≠ 1 := fun h => by
        have h00 : (-1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)).1 0 0 =
            (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)).1 0 0 :=
          congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) => u.1 0 0) h
        change (-1 : ZMod 3) = 1 at h00; exact (by decide : (-1 : ZMod 3) ≠ 1) h00
      let eK : (gl2ToPGL2Sq 3).ker ≃ Bool :=
        { toFun := fun x => decide (x.1 = 1)
          invFun := fun b => if b then 1 else ⟨-1, (hker_eq (-1)).mpr (Or.inr rfl)⟩
          left_inv := fun ⟨x, hx⟩ => by
            rcases (hker_eq x).mp hx with rfl | rfl
            · exact Subtype.ext (by simp)
            · exact Subtype.ext (by simp [hne_gl])
          right_inv := fun b => by cases b <;> simp [hne_gl] }
      rw [Nat.card_congr eK]; simp
    have hrange : imPGL = (gl2ToPGL2Sq 3).range := by
      ext x; simp [imPGL]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (gl2ToPGL2Sq 3).ker
    rw [card_GL2_3, hker_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange (gl2ToPGL2Sq 3)).toEquiv,
      ← hrange] at h1
    omega
  -- Define `f : TwoMinusPGL2 3 →* imPGL`, show `f` is surjective and `|f.ker| = 2`!
  let f : TwoMinusPGL2 3 →* imPGL :=
    { toFun := fun M => ⟨Matrix.SpecialLinearGroup.toPGL M.1, M.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ => by
    rcases hy with ⟨A, _, rfl⟩
    have hdet_ne : A.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit).ne_zero
    rcases zmod3_cases A.1.det with hd0 | hd1 | hdm1
    · exact absurd hd0 hdet_ne
    · let M : SL(2, GaloisField 3 2) := ⟨(1 : GaloisField 3 2) • A.1.map (algebraMap (ZMod 3) (GaloisField 3 2)), by
        rw [Matrix.det_smul, Fintype.card_fin, det_map_gf32, hd1]; simp⟩
      have hM_mem : M ∈ TwoMinusPGL2 3 := embedSL2_mem_twoMinusPGL2_3 A 1 (by rw [hd1]; simp)
      refine ⟨⟨M, hM_mem⟩, Subtype.ext ?_⟩
      change Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL M) =
        Matrix.ProjGenLinGroup.mk (Units.map (RingHom.mapMatrix (algebraMap (ZMod 3) (GaloisField 3 2))).toMonoidHom A)
      congr 1; apply Units.ext; change (1 : GaloisField 3 2) • A.1.map (algebraMap (ZMod 3) (GaloisField 3 2)) = _; simp
    · let M : SL(2, GaloisField 3 2) := ⟨α • A.1.map (algebraMap (ZMod 3) (GaloisField 3 2)), by
        rw [Matrix.det_smul, Fintype.card_fin, det_map_gf32, hdm1, map_neg, map_one, hα]; ring⟩
      have hM_mem : M ∈ TwoMinusPGL2 3 := embedSL2_mem_twoMinusPGL2_3 A α (by rw [hdm1, map_neg, map_one, hα]; ring)
      refine ⟨⟨M, hM_mem⟩, Subtype.ext ?_⟩
      change Matrix.SpecialLinearGroup.toPGL M = gl2ToPGL2Sq 3 A
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_center_iff]; intro X; apply Units.ext
      let eA : Matrix.GeneralLinearGroup (Fin 2) (GaloisField 3 2) :=
        Units.map (RingHom.mapMatrix (algebraMap (ZMod 3) (GaloisField 3 2))).toMonoidHom A
      have hα_ne : α ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide)] at hα; exact one_ne_zero (neg_eq_zero.mp hα.symm)
      have hM_eq : (Matrix.SpecialLinearGroup.toGL M).1 = α • eA.1 := rfl
      have hinv : (Matrix.SpecialLinearGroup.toGL M)⁻¹.1 = α⁻¹ • (eA⁻¹).1 := by
        have hmul : (Matrix.SpecialLinearGroup.toGL M).1 * (α⁻¹ • (eA⁻¹).1) = 1 := by
          rw [hM_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα_ne, one_smul,
            ← Units.val_mul, mul_inv_cancel, Units.val_one]
        calc (Matrix.SpecialLinearGroup.toGL M)⁻¹.1
            = (Matrix.SpecialLinearGroup.toGL M)⁻¹.1 * ((Matrix.SpecialLinearGroup.toGL M).1 * (α⁻¹ • (eA⁻¹).1)) := by rw [hmul, mul_one]
          _ = ((Matrix.SpecialLinearGroup.toGL M)⁻¹ * Matrix.SpecialLinearGroup.toGL M).1 * (α⁻¹ • (eA⁻¹).1) := by rw [Units.val_mul, mul_assoc]
          _ = α⁻¹ • (eA⁻¹).1 := by rw [inv_mul_cancel, Units.val_one, one_mul]
      have hprod : ((Matrix.SpecialLinearGroup.toGL M)⁻¹ * eA).1 = α⁻¹ • (1 : Matrix (Fin 2) (Fin 2) (GaloisField 3 2)) := by
        rw [Units.val_mul, hinv, Matrix.smul_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      change X.1 * ((Matrix.SpecialLinearGroup.toGL M)⁻¹ * eA).1 = ((Matrix.SpecialLinearGroup.toGL M)⁻¹ * eA).1 * X.1
      rw [hprod, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  have hf_ker_card : Nat.card f.ker = 2 := by
    have hm1_mem : (-1 : SL(2, GaloisField 3 2)) ∈ TwoMinusPGL2 3 := by
      have h1 := embedSL2_mem_twoMinusPGL2_3 1 (-1) (by simp)
      dsimp only at h1
      have hEq : (⟨(-1 : GaloisField 3 2) • (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)).1.map
            (algebraMap (ZMod 3) (GaloisField 3 2)), by
          rw [Matrix.det_smul, Fintype.card_fin, det_map_gf32]; simp⟩ : SL(2, GaloisField 3 2)) =
          (-1 : SL(2, GaloisField 3 2)) := by
        apply Subtype.ext
        change (-1 : GaloisField 3 2) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).map
            (algebraMap (ZMod 3) (GaloisField 3 2)) = -1
        rw [Matrix.map_one (algebraMap (ZMod 3) (GaloisField 3 2)) (map_zero _) (map_one _)]
        simp
      exact hEq ▸ h1
    have hker_eq : ∀ M : TwoMinusPGL2 3, M ∈ f.ker ↔ M = 1 ∨ M = ⟨-1, hm1_mem⟩ := by
      intro M
      constructor
      · intro hM
        have hcent : Matrix.SpecialLinearGroup.toGL M.1 ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (GaloisField 3 2)) :=
          (QuotientGroup.eq_one_iff _).mp (congr_arg Subtype.val hM)
        let E1 : Matrix.GeneralLinearGroup (Fin 2) (GaloisField 3 2) :=
          ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]], by ext i j; fin_cases i <;> fin_cases j <;> simp,
            by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
        let E2 : Matrix.GeneralLinearGroup (Fin 2) (GaloisField 3 2) :=
          ⟨Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![1, 0], ![-1, 1]], by ext i j; fin_cases i <;> fin_cases j <;> simp,
            by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
        have hc1 := congr_arg Units.val (Subgroup.mem_center_iff.mp hcent E1)
        have hc2 := congr_arg Units.val (Subgroup.mem_center_iff.mp hcent E2)
        have h10 : M.1.1 1 0 = 0 := by have := congr_fun (congr_fun hc1 0) 0; simp [E1, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
        have h01 : M.1.1 0 1 = 0 := by have := congr_fun (congr_fun hc2 0) 0; simp [E2, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
        have hdiag : M.1.1 0 0 = M.1.1 1 1 := by
          have := congr_fun (congr_fun hc1 0) 1; simp [E1, Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination -this
        have hdet : M.1.1 0 0 * M.1.1 0 0 = 1 := by
          have hd := M.1.2
          rw [Matrix.det_fin_two, h10, h01, ← hdiag, mul_zero, sub_zero] at hd; exact hd
        rcases sq_eq_one_iff.mp (by simpa [sq] using hdet) with h1 | hm1
        · left; apply Subtype.ext; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h10, h01, ← hdiag]
        · right; apply Subtype.ext; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [hm1, h10, h01, ← hdiag]
      · rintro (rfl | rfl)
        · exact f.ker.one_mem
        · rw [MonoidHom.mem_ker]; apply Subtype.ext; apply (QuotientGroup.eq_one_iff _).mpr
          rw [Subgroup.mem_center_iff]; intro X; apply Units.ext; simp
    have hne : (⟨-1, hm1_mem⟩ : TwoMinusPGL2 3) ≠ 1 := fun h =>
      neg_one_ne_one_gf32 (congr_fun (congr_fun (congr_arg (fun x : TwoMinusPGL2 3 => x.1.1) h) 0) 0)
    let eK : f.ker ≃ Bool :=
      { toFun := fun x => decide (x.1 = 1)
        invFun := fun b => if b then 1 else ⟨⟨-1, hm1_mem⟩, by
          rw [MonoidHom.mem_ker]; apply Subtype.ext; apply (QuotientGroup.eq_one_iff _).mpr
          rw [Subgroup.mem_center_iff]; intro X; apply Units.ext; simp⟩
        left_inv := fun ⟨x, hx⟩ => by
          rcases (hker_eq x).mp hx with rfl | h2
          · exact Subtype.ext (by simp)
          · subst h2; exact Subtype.ext (by simp [hne])
        right_inv := fun b => by cases b <;> simp [hne] }
    rw [Nat.card_congr eK]; simp
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv, him_card, hf_ker_card] at h1
  exact h1

/-- Concrete `Q_8`-by-`S_3` presentation (`t^2 = i^2 = -1`) in `TwoMinusPGL2 3`. -/
lemma exists_Q8_S3_presentation_TwoMinusPGL2_3 :
    ∃ i j k x t : TwoMinusPGL2 3,
      i ^ 2 ≠ 1 ∧ i ^ 4 = 1 ∧ j ^ 2 = i ^ 2 ∧ i * j = k ∧ j * i = i ^ 2 * k ∧
      x ^ 3 = 1 ∧ x * i * x⁻¹ = j ∧ x * j * x⁻¹ = k ∧
      t * x * t⁻¹ = x⁻¹ ∧ t * i * t⁻¹ = i⁻¹ ∧ t ^ 2 = i ^ 2 := by
  obtain ⟨α, hα⟩ := exists_sq_neg_one_gf32
  let iM : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    ⟨Matrix.of ![![0, 2], ![1, 0]], Matrix.of ![![0, 1], ![2, 0]], by decide, by decide⟩
  let jM : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    ⟨Matrix.of ![![2, 1], ![1, 1]], Matrix.of ![![1, 2], ![2, 2]], by decide, by decide⟩
  let kM : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    ⟨Matrix.of ![![2, 2], ![2, 1]], Matrix.of ![![1, 1], ![1, 2]], by decide, by decide⟩
  let xM : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    ⟨Matrix.of ![![2, 2], ![1, 0]], Matrix.of ![![0, 1], ![2, 2]], by decide, by decide⟩
  let tM : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]], by decide, by decide⟩
  let emb1 (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (hdet : A.1.det = 1) : TwoMinusPGL2 3 :=
    ⟨⟨(1 : GaloisField 3 2) • A.1.map (algebraMap (ZMod 3) (GaloisField 3 2)), by
      rw [Matrix.det_smul, Fintype.card_fin, det_map_gf32, hdet]; simp⟩,
      embedSL2_mem_twoMinusPGL2_3 A 1 (by rw [hdet]; simp)⟩
  let i : TwoMinusPGL2 3 := emb1 iM (by decide)
  let j : TwoMinusPGL2 3 := emb1 jM (by decide)
  let k : TwoMinusPGL2 3 := emb1 kM (by decide)
  let x : TwoMinusPGL2 3 := emb1 xM (by decide)
  let t : TwoMinusPGL2 3 :=
    ⟨⟨α • tM.1.map (algebraMap (ZMod 3) (GaloisField 3 2)), by
      rw [Matrix.det_smul, Fintype.card_fin, det_map_gf32, show tM.1.det = -1 by decide, map_neg, map_one, hα]; ring⟩,
      embedSL2_mem_twoMinusPGL2_3 tM α (by rw [show tM.1.det = -1 by decide, map_neg, map_one, hα]; ring)⟩
  have ht_sq : t ^ 2 = i ^ 2 := by
    apply Subtype.ext; apply Subtype.ext
    rw [sq, sq]
    change (α • tM.1.map (algebraMap (ZMod 3) (GaloisField 3 2))) * (α • tM.1.map (algebraMap (ZMod 3) (GaloisField 3 2))) =
      ((1 : GaloisField 3 2) • iM.1.map (algebraMap (ZMod 3) (GaloisField 3 2))) * ((1 : GaloisField 3 2) • iM.1.map (algebraMap (ZMod 3) (GaloisField 3 2)))
    rw [one_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hα, ← Matrix.map_mul, ← Matrix.map_mul]
    rw [show tM.1 * tM.1 = 1 by decide, show iM.1 * iM.1 = -1 by decide]
    simp [Matrix.map_neg]
  have hi2_ne : i ^ 2 ≠ 1 := fun h => by
    have hval := congr_arg (fun u : TwoMinusPGL2 3 => u.1.1 0 0) h
    rw [sq] at hval
    change (((1 : GaloisField 3 2) • iM.1.map (algebraMap (ZMod 3) (GaloisField 3 2))) *
      ((1 : GaloisField 3 2) • iM.1.map (algebraMap (ZMod 3) (GaloisField 3 2)))) 0 0 =
      (1 : Matrix (Fin 2) (Fin 2) (GaloisField 3 2)) 0 0 at hval
    rw [one_smul, ← Matrix.map_mul, show iM.1 * iM.1 = -1 by decide,
      Matrix.map_neg (algebraMap (ZMod 3) (GaloisField 3 2)) (map_neg _),
      Matrix.map_one (algebraMap (ZMod 3) (GaloisField 3 2)) (map_zero _) (map_one _)] at hval
    simp only [Matrix.neg_apply, Matrix.one_apply_eq] at hval
    exact neg_one_ne_one_gf32 hval
  have hEq_emb : ∀ (u v : Matrix (Fin 2) (Fin 2) (ZMod 3)), u = v →
      u.map (algebraMap (ZMod 3) (GaloisField 3 2)) = v.map (algebraMap (ZMod 3) (GaloisField 3 2)) := fun _ _ h => h ▸ rfl
  refine ⟨i, j, k, x, t, hi2_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ht_sq⟩
  · apply Subtype.ext; apply Subtype.ext
    change (1 • iM.1.map _) ^ 4 = 1; rw [one_smul, ← Matrix.map_pow, show iM.1 ^ 4 = 1 by decide]; simp
  · apply Subtype.ext; apply Subtype.ext
    change (1 • jM.1.map _) ^ 2 = (1 • iM.1.map _) ^ 2
    rw [one_smul, one_smul, ← Matrix.map_pow, ← Matrix.map_pow]; exact hEq_emb _ _ (by decide)
  · apply Subtype.ext; apply Subtype.ext
    change (1 • iM.1.map _) * (1 • jM.1.map _) = 1 • kM.1.map _
    rw [one_smul, one_smul, one_smul, ← Matrix.map_mul]; exact hEq_emb _ _ (by decide)
  · apply Subtype.ext; apply Subtype.ext
    change (1 • jM.1.map _) * (1 • iM.1.map _) = (1 • iM.1.map _) ^ 2 * (1 • kM.1.map _)
    rw [one_smul, one_smul, one_smul, ← Matrix.map_pow, ← Matrix.map_mul, ← Matrix.map_mul]; exact hEq_emb _ _ (by decide)
  · apply Subtype.ext; apply Subtype.ext
    change (1 • xM.1.map _) ^ 3 = 1; rw [one_smul, ← Matrix.map_pow, show xM.1 ^ 3 = 1 by decide]; simp
  · apply mul_inv_eq_of_eq_mul; apply Subtype.ext; apply Subtype.ext
    change (1 • xM.1.map _) * (1 • iM.1.map _) = (1 • jM.1.map _) * (1 • xM.1.map _)
    rw [one_smul, one_smul, one_smul, ← Matrix.map_mul, ← Matrix.map_mul]; exact hEq_emb _ _ (by decide)
  · apply mul_inv_eq_of_eq_mul; apply Subtype.ext; apply Subtype.ext
    change (1 • xM.1.map _) * (1 • jM.1.map _) = (1 • kM.1.map _) * (1 • xM.1.map _)
    rw [one_smul, one_smul, one_smul, ← Matrix.map_mul, ← Matrix.map_mul]; exact hEq_emb _ _ (by decide)
  · apply mul_inv_eq_of_eq_mul; apply mul_left_cancel (a := x); rw [mul_inv_cancel_left]
    apply Subtype.ext; apply Subtype.ext
    change (1 • xM.1.map _) * ((α • tM.1.map _) * (1 • xM.1.map _)) = α • tM.1.map _
    rw [one_smul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul]
    congr 1; exact hEq_emb _ _ (by decide)
  · apply mul_inv_eq_of_eq_mul; apply mul_left_cancel (a := i); rw [mul_inv_cancel_left]
    apply Subtype.ext; apply Subtype.ext
    change (1 • iM.1.map _) * ((α • tM.1.map _) * (1 • iM.1.map _)) = α • tM.1.map _
    rw [one_smul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul]
    congr 1; exact hEq_emb _ _ (by decide)

lemma hasConditionF_TwoMinusPGL2_3 : HasConditionF (TwoMinusPGL2 3) := by
  rw [hasConditionF_tfae_proved.1]
  intro p hp hdvd
  rw [card_TwoMinusPGL2_3] at hdvd
  rcases prime_two_or_three_of_dvd (a := 4) (b := 1) hp hdvd with rfl | rfl
  · intro A hA_ne1 hcop Q
    have hA3 : A ^ 3 = 1 := by
      let _ : Fintype (TwoMinusPGL2 3) := Fintype.ofFinite _
      have hdvd48 : orderOf A ∣ 48 := by rw [← card_TwoMinusPGL2_3, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
      have hcop16 : Nat.Coprime (orderOf A) 16 := hcop.pow_right 4
      have hdvd3 : orderOf A ∣ 3 := hcop16.dvd_of_dvd_mul_left (show orderOf A ∣ 16 * 3 from hdvd48)
      have ho3 : orderOf A = 3 := (Nat.dvd_prime Nat.prime_three).mp hdvd3 |>.resolve_left
        (fun h => hA_ne1 (orderOf_eq_one_iff.mp h))
      have hpow := pow_orderOf_eq_one A; rw [ho3] at hpow; exact hpow
    let N : Matrix (Fin 2) (Fin 2) (GaloisField 3 2) := A.1.1 - 1
    have hN3 : N ^ 3 = 0 := by
      have hA3m : A.1.1 ^ 3 = 1 := congr_arg (fun u : TwoMinusPGL2 3 => u.1.1) hA3
      have hexp : (A.1.1 - 1) ^ 3 = A.1.1 ^ 3 - 3 • A.1.1 ^ 2 + 3 • A.1.1 - 1 := by
        rw [pow_three, pow_two]; noncomm_ring
      have h3z : ∀ M : Matrix (Fin 2) (Fin 2) (GaloisField 3 2), (3 : ℕ) • M = 0 := fun M => by
        ext i j; simp [three_eq_zero_gf32]
      change (A.1.1 - 1) ^ 3 = 0
      rw [hexp, h3z, h3z, hA3m]; simp
    have hN_ne0 : N ≠ 0 := fun h0 => hA_ne1 (Subtype.ext (Subtype.ext (sub_eq_zero.mp h0)))
    have hex_vw : ∃ v w : Fin 2 → GaloisField 3 2, v ≠ 0 ∧ N.mulVec v = 0 ∧ N.mulVec w = v := by
      have hex_w0 : ∃ w₀ : Fin 2 → GaloisField 3 2, N.mulVec w₀ ≠ 0 := by
        by_contra hall; push Not at hall
        apply hN_ne0; ext i j
        have := congr_fun (hall (Pi.single j 1)) i; simpa [Matrix.mulVec_single] using this
      obtain ⟨w₀, hw₀⟩ := hex_w0
      by_cases h1 : N.mulVec (N.mulVec w₀) = 0
      · exact ⟨N.mulVec w₀, w₀, hw₀, h1, rfl⟩
      · refine ⟨N.mulVec (N.mulVec w₀), N.mulVec w₀, h1, ?_, rfl⟩
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show N * N * N = N ^ 3 by rw [pow_three, mul_assoc],
          hN3, Matrix.zero_mulVec]
    obtain ⟨v, w, hv_ne0, hNv, hNw⟩ := hex_vw
    have hlin : ∀ a b : GaloisField 3 2, a • v + b • w = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      have h1 : N.mulVec (a • v + b • w) = 0 := by rw [hab, Matrix.mulVec_zero]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hNv, hNw, smul_zero, zero_add] at h1
      have hb0 : b = 0 := (smul_eq_zero.mp h1).resolve_right hv_ne0
      rw [hb0, zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.mp hab).resolve_right hv_ne0, hb0⟩
    have hspan : ∀ u : Fin 2 → GaloisField 3 2, ∃ a b : GaloisField 3 2, u = a • v + b • w := by
      let f : GaloisField 3 2 × GaloisField 3 2 → (Fin 2 → GaloisField 3 2) := fun p => p.1 • v + p.2 • w
      have hf_inj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        have hsub : (a₁ - a₂) • v + (b₁ - b₂) • w = 0 := by
          ext i; have hi := congr_fun h i; simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          linear_combination hi
        obtain ⟨ha, hb⟩ := hlin _ _ hsub
        exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)
      have hcard_f : Nat.card (GaloisField 3 2) = 9 := GaloisField.card 3 2 (by decide)
      have hf_bij := bijective_of_injective_of_card_eq hf_inj (by
        rw [Nat.card_prod, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sq, hcard_f])
      intro u; obtain ⟨⟨a, b⟩, hab⟩ := hf_bij.2 u; exact ⟨a, b, hab.symm⟩
    have hB_pow6 : ∀ B : Subgroup.centralizer ({A} : Set (TwoMinusPGL2 3)), (B ^ 2) ^ 3 = 1 := fun B => by
      have hcomm : B.1.1.1 * A.1.1 = A.1.1 * B.1.1.1 :=
        congr_arg (fun u : TwoMinusPGL2 3 => u.1.1) (Subgroup.mem_centralizer_iff.mp B.2 A rfl).symm
      have hcommN : B.1.1.1 * N = N * B.1.1.1 := by dsimp only [N]; rw [mul_sub, sub_mul, mul_one, one_mul, hcomm]
      have hNBv : N.mulVec (B.1.1.1.mulVec v) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hcommN, ← Matrix.mulVec_mulVec, hNv, Matrix.mulVec_zero]
      obtain ⟨c, d0, hBv⟩ := hspan (B.1.1.1.mulVec v)
      have hd0 : d0 = 0 := by
        rw [hBv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hNv, hNw, smul_zero, zero_add] at hNBv
        exact (smul_eq_zero.mp hNBv).resolve_right hv_ne0
      rw [hd0, zero_smul, add_zero] at hBv
      obtain ⟨d, c', hBw⟩ := hspan (B.1.1.1.mulVec w)
      have hNBw : N.mulVec (B.1.1.1.mulVec w) = c • v := by
        rw [Matrix.mulVec_mulVec, ← hcommN, ← Matrix.mulVec_mulVec, hNw, hBv]
      rw [hBw, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hNv, hNw, smul_zero, zero_add] at hNBw
      have hcc' : c' = c := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hNBw, sub_self])).resolve_right hv_ne0)
      rw [hcc'] at hBw
      let Pmat : Matrix (Fin 2) (Fin 2) (GaloisField 3 2) := Matrix.of fun i j => if j = 0 then v i else w i
      have hBP : B.1.1.1 * Pmat = Pmat * Matrix.of ![![c, d], ![0, c]] := by
        ext i j; fin_cases j
        · have := congr_fun hBv i; simp [Pmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this ⊢; linear_combination this
        · have := congr_fun hBw i; simp [Pmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this ⊢; linear_combination this
      have hP_det : Pmat.det ≠ 0 := by
        intro h0
        obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        have hcomb : u 0 • v + u 1 • w = 0 := by
          ext i; have := congr_fun hu0 i
          simp only [Pmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ↓reduceIte,
            show ((1 : Fin 2) = 0) = False by decide] at this ⊢
          linear_combination this
        obtain ⟨h0', h1'⟩ := hlin _ _ hcomb
        exact hu_ne (funext fun j => by fin_cases j <;> assumption)
      have hc2 : c ^ 2 = 1 := by
        have h1 := congr_arg Matrix.det hBP
        rw [Matrix.det_mul, Matrix.det_mul, B.1.1.2, one_mul] at h1
        have h2 : (Matrix.of ![![c, d], ![0, c]]).det = c ^ 2 := by simp [Matrix.det_fin_two, sq]
        rw [h2] at h1
        exact mul_left_cancel₀ hP_det (by rw [mul_one]; exact h1.symm)
      have hB6 : (B.1.1.1 ^ 2) ^ 3 = 1 := by
        apply Matrix.ext_of_mulVec_single; intro j
        obtain ⟨a, b, hj⟩ := hspan (Pi.single j 1)
        have hB_pow : ∀ n : ℕ, (B.1.1.1 ^ n).mulVec v = c ^ n • v ∧
            (B.1.1.1 ^ n).mulVec w = c ^ n • w + ((n : GaloisField 3 2) * c ^ (n - 1) * d) • v := fun n => by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih.1, ih.2, Matrix.mulVec_smul, hBv,
              Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hBw, hBv]
            refine ⟨by rw [smul_smul, pow_succ', mul_comm], ?_⟩
            cases n with
            | zero => simp [add_comm]
            | succ n =>
              simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have h6 := hB_pow 6
        have hc6 : c ^ 6 = 1 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hc2, one_pow]
        have h6z : ((6 : ℕ) : GaloisField 3 2) = 0 := by
          rw [show ((6 : ℕ) : GaloisField 3 2) = 2 * 3 by norm_num, three_eq_zero_gf32, mul_zero]
        rw [← pow_mul, hj, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h6.1, h6.2,
          hc6, h6z, zero_mul, zero_mul, zero_smul, add_zero, one_smul, one_smul, Matrix.one_mulVec]
      exact Subtype.ext (Subtype.ext (Subtype.ext hB6))
    apply isCyclic_of_card_le_prime Nat.prime_two Q.isPGroup'
    have hQ_sub : ∀ q : Q, q.1.1.1 = 1 ∨ q.1.1.1 = -1 := fun q => by
      obtain ⟨k, hk⟩ := Q.isPGroup'.exists_orderOf_eq_pow q
      have hq6 : q.1 ^ 6 = 1 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul]; exact hB_pow6 q.1
      have hq6' : q ^ 6 = 1 := Subtype.ext hq6
      have hdvd1 : orderOf q ∣ 6 := orderOf_dvd_of_pow_eq_one hq6'
      rw [hk] at hdvd1
      have hcop3 : Nat.Coprime (2 ^ k) 3 := (by decide : Nat.Coprime 2 3).pow_left k
      have hdvd2 : 2 ^ k ∣ 2 := hcop3.dvd_of_dvd_mul_right (show 2 ^ k ∣ 2 * 3 from hdvd1)
      have hq2 : q ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hk.symm ▸ hdvd2)
      have hM2 : q.1.1.1.1 ^ 2 = 1 := congr_arg (fun u : Q => u.1.1.1.1) hq2
      have hM_det : q.1.1.1.1.det = 1 := q.1.1.1.2
      have hf2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      have hCH : q.1.1.1.1 ^ 2 - (q.1.1.1.1 0 0 + q.1.1.1.1 1 1) • q.1.1.1.1 + 1 = 0 := by
        ext i j; rcases hf2 i with rfl | rfl <;> rcases hf2 j with rfl | rfl
        · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq,
            Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.zero_apply]
          rw [Matrix.det_fin_two] at hM_det; linear_combination -hM_det
        · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq,
            Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.zero_apply]; ring
        · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq,
            Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
            Matrix.zero_apply]; ring
        · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq,
            Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.zero_apply]
          rw [Matrix.det_fin_two] at hM_det; linear_combination -hM_det
      rw [hM2] at hCH
      by_cases htr0 : q.1.1.1.1 0 0 + q.1.1.1.1 1 1 = 0
      · exfalso
        rw [htr0, zero_smul, sub_zero] at hCH
        have h00 := congr_fun (congr_fun hCH 0) 0
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.zero_apply] at h00
        exact two_ne_zero_gf32 (by linear_combination h00)
      · have h2M : (q.1.1.1.1 0 0 + q.1.1.1.1 1 1) • q.1.1.1.1 =
            (2 : GaloisField 3 2) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField 3 2)) := by
          ext i j; have hij := congr_fun (congr_fun hCH i) j; simp at hij ⊢; linear_combination -hij
        have hM_sc : q.1.1.1.1 = ((q.1.1.1.1 0 0 + q.1.1.1.1 1 1)⁻¹ * 2) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField 3 2)) := by
          rw [mul_smul, ← h2M, smul_smul, inv_mul_cancel₀ htr0, one_smul]
        have hc_sq : ((q.1.1.1.1 0 0 + q.1.1.1.1 1 1)⁻¹ * 2) ^ 2 = 1 := by
          rw [hM_sc, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hM_det; exact hM_det
        rcases sq_eq_one_iff.mp hc_sq with hc1 | hcm1
        · exact Or.inl (Subtype.ext (by rw [hM_sc, hc1, one_smul]; rfl))
        · exact Or.inr (Subtype.ext (by rw [hM_sc, hcm1, neg_one_smul]; rfl))
    have hne_sl : (-1 : SL(2, GaloisField 3 2)) ≠ 1 := fun heq =>
      neg_one_ne_one_gf32 (congr_fun (congr_fun (congr_arg Subtype.val heq) 0) 0)
    let fQ : Q → Bool := fun q => decide (q.1.1.1 = 1)
    have hfQ_inj : Function.Injective fQ := fun q₁ q₂ h => by
      rcases hQ_sub q₁ with h1 | h1 <;> rcases hQ_sub q₂ with h2 | h2
      · exact Subtype.ext (Subtype.ext (Subtype.ext (h1.trans h2.symm)))
      · exfalso; dsimp only [fQ] at h; rw [h1, h2] at h; simp [hne_sl] at h
      · exfalso; dsimp only [fQ] at h; rw [h1, h2] at h; simp [hne_sl] at h
      · exact Subtype.ext (Subtype.ext (Subtype.ext (h1.trans h2.symm)))
    exact (Nat.card_le_card_of_injective fQ hfQ_inj).trans (by simp)
  · exact (isCyclic_sylow_and_localF_of_not_sq_dvd Nat.prime_three (by rw [card_TwoMinusPGL2_3]; decide)).2

lemma inSolvableSylowTable_TwoMinusPGL2_3 :
    ∀ p : ℕ, p.Prime → p ∣ Nat.card (TwoMinusPGL2 3) →
      ∀ P : Sylow p (TwoMinusPGL2 3), InSolvableSylowTable p P := by
  intro p hp hdvd P
  rw [card_TwoMinusPGL2_3] at hdvd
  rcases prime_two_or_three_of_dvd (a := 4) (b := 1) hp hdvd with rfl | rfl
  · obtain ⟨α, hα⟩ := exists_sq_neg_one_gf32
    let aM : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
      ⟨Matrix.of ![![0, 1], ![1, 1]], Matrix.of ![![2, 1], ![1, 0]], by decide, by decide⟩
    let bM : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
      ⟨Matrix.of ![![1, 1], ![0, 2]], Matrix.of ![![1, 1], ![0, 2]], by decide, by decide⟩
    let a : TwoMinusPGL2 3 :=
      ⟨⟨α • aM.1.map (algebraMap (ZMod 3) (GaloisField 3 2)), by
        rw [Matrix.det_smul, Fintype.card_fin, det_map_gf32, show aM.1.det = -1 by decide, map_neg, map_one, hα]; ring⟩,
        embedSL2_mem_twoMinusPGL2_3 aM α (by rw [show aM.1.det = -1 by decide, map_neg, map_one, hα]; ring)⟩
    let b : TwoMinusPGL2 3 :=
      ⟨⟨α • bM.1.map (algebraMap (ZMod 3) (GaloisField 3 2)), by
        rw [Matrix.det_smul, Fintype.card_fin, det_map_gf32, show bM.1.det = -1 by decide, map_neg, map_one, hα]; ring⟩,
        embedSL2_mem_twoMinusPGL2_3 bM α (by rw [show bM.1.det = -1 by decide, map_neg, map_one, hα]; ring)⟩
    have ha_pow_eq : ∀ n : ℕ, (a ^ n).1.1 = (α ^ n) • (aM.1 ^ n).map (algebraMap (ZMod 3) (GaloisField 3 2)) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ, pow_succ]
        change (a ^ n).1.1 * (α • aM.1.map _) = _
        rw [ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul]
    have hm1_mem : (-1 : SL(2, GaloisField 3 2)) ∈ TwoMinusPGL2 3 := by
      have h := embedSL2_mem_twoMinusPGL2_3 1 (-1) (by simp)
      dsimp only at h
      have hEq : (⟨(-1 : GaloisField 3 2) • (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)).1.map
            (algebraMap (ZMod 3) (GaloisField 3 2)), by
          rw [Matrix.det_smul, Fintype.card_fin, det_map_gf32]; simp⟩ : SL(2, GaloisField 3 2)) =
          (-1 : SL(2, GaloisField 3 2)) := by
        apply Subtype.ext
        change (-1 : GaloisField 3 2) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).map
            (algebraMap (ZMod 3) (GaloisField 3 2)) = -1
        rw [Matrix.map_one (algebraMap (ZMod 3) (GaloisField 3 2)) (map_zero _) (map_one _)]
        simp
      exact hEq ▸ h
    have ha4_neg1 : a ^ 4 = ⟨-1, hm1_mem⟩ := by
      apply Subtype.ext; apply Subtype.ext; rw [ha_pow_eq 4]
      have hα4 : α ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hα]; ring
      rw [hα4, one_smul, show aM.1 ^ 4 = -1 by decide,
        Matrix.map_neg (algebraMap (ZMod 3) (GaloisField 3 2)) (map_neg _),
        Matrix.map_one (algebraMap (ZMod 3) (GaloisField 3 2)) (map_zero _) (map_one _)]
      rfl
    have ha8 : a ^ 8 = 1 := by
      rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, ha4_neg1]; apply Subtype.ext; apply Subtype.ext; simp [sq]
    have ha4_ne1 : a ^ 4 ≠ 1 := fun h => by
      rw [ha4_neg1] at h
      exact neg_one_ne_one_gf32 (congr_fun (congr_fun (congr_arg (fun u : TwoMinusPGL2 3 => u.1.1) h) 0) 0)
    have ha_ord : orderOf a = 8 := by
      have hdvd := orderOf_dvd_of_pow_eq_one ha8
      have hne1 : orderOf a ≠ 1 := fun h => ha4_ne1 (by rw [orderOf_eq_one_iff.mp h, one_pow])
      have hne2 : orderOf a ≠ 2 := fun h => ha4_ne1 (by
        have hp := pow_orderOf_eq_one a; rw [h] at hp
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hp, one_pow])
      have hne4 : orderOf a ≠ 4 := fun h => ha4_ne1 (by have hp := pow_orderOf_eq_one a; rw [h] at hp; exact hp)
      have hle := Nat.le_of_dvd (by decide) hdvd; have hpos := orderOf_pos a
      interval_cases (orderOf a) <;> simp_all
    have hb2 : b ^ 2 = a ^ 4 := by
      rw [ha4_neg1, sq]; apply Subtype.ext; apply Subtype.ext
      change (α • bM.1.map (algebraMap (ZMod 3) (GaloisField 3 2))) *
          (α • bM.1.map (algebraMap (ZMod 3) (GaloisField 3 2))) = -1
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hα, ← Matrix.map_mul,
        show bM.1 * bM.1 = 1 by decide,
        Matrix.map_one (algebraMap (ZMod 3) (GaloisField 3 2)) (map_zero _) (map_one _)]
      simp
    have hba : b * a * b⁻¹ = a⁻¹ := by
      apply mul_inv_eq_of_eq_mul; apply mul_left_cancel (a := a); rw [mul_inv_cancel_left]
      apply Subtype.ext; apply Subtype.ext
      change (α • aM.1.map _) * ((α • bM.1.map _) * (α • aM.1.map _)) = α • bM.1.map _
      have hα3 : α * α * α = -α := by calc α * α * α = α ^ 2 * α := by ring
        _ = -1 * α := by rw [hα]
        _ = -α := by ring
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hα3, ← Matrix.map_mul, ← Matrix.map_mul, show aM.1 * (bM.1 * aM.1) = -bM.1 by decide,
        Matrix.map_neg (algebraMap (ZMod 3) (GaloisField 3 2)) (map_neg _)]
      simp [neg_smul]
    have hb_not : b ∉ Subgroup.zpowers a := by
      rintro ⟨k, hk⟩
      have hcomm : b * a = a * b := by rw [← hk]; exact (Commute.zpow_left rfl k).eq
      have ha_eq : a = a⁻¹ := by rw [← hba, hcomm]; group
      have ha2 : a ^ 2 = 1 := by rw [sq]; calc a * a = a * a⁻¹ := by rw [← ha_eq]
        _ = 1 := mul_inv_cancel a
      exact ha4_ne1 (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ha2, one_pow])
    let S : Subgroup (TwoMinusPGL2 3) := Subgroup.zpowers a ⊔ Subgroup.zpowers b
    have hS_card : Nat.card S = 16 := by
      have haS : a ∈ S := Subgroup.mem_sup_left (Subgroup.mem_zpowers a)
      have hbS : b ∈ S := Subgroup.mem_sup_right (Subgroup.mem_zpowers b)
      have ha_inv : a⁻¹ = a ^ 7 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact ha8)).symm
      have hba_pow : ∀ n : ℕ, b * a ^ n = a ^ (7 * n) * b := fun n => by
        have h1 : b * a ^ n * b⁻¹ = (a ^ 7) ^ n := by rw [← conj_pow, hba, ha_inv]
        rw [← pow_mul] at h1; calc b * a ^ n = (b * a ^ n * b⁻¹) * b := by group
          _ = a ^ (7 * n) * b := by rw [h1]
      have hpow8 : ∀ n : ℕ, a ^ n = a ^ (n % 8) := fun n => by
        have hmod := Nat.div_add_mod n 8
        conv_lhs => rw [← hmod, pow_add, pow_mul, ha8, one_pow, one_mul]
      have hW_eq : ∀ g ∈ S, ∃ i : Fin 8, ∃ j : Fin 2, g = a ^ i.val * b ^ j.val := by
        let W : Subgroup (TwoMinusPGL2 3) :=
          { carrier := {g | ∃ i : Fin 8, ∃ j : Fin 2, g = a ^ i.val * b ^ j.val}
            one_mem' := ⟨0, 0, by simp⟩
            mul_mem' {u v} hu hv := by
              rcases hu with ⟨i₁, j₁, rfl⟩; rcases hv with ⟨i₂, j₂, rfl⟩
              fin_cases j₁
              · refine ⟨⟨(i₁.val + i₂.val) % 8, Nat.mod_lt _ (by decide)⟩, j₂, ?_⟩
                simp only [pow_zero, mul_one, ← mul_assoc, ← pow_add]
                rw [← hpow8]
              · fin_cases j₂
                · refine ⟨⟨(i₁.val + 7 * i₂.val) % 8, Nat.mod_lt _ (by decide)⟩, 1, ?_⟩
                  change a ^ i₁.val * b ^ 1 * (a ^ i₂.val * b ^ 0) = a ^ ((i₁.val + 7 * i₂.val) % 8) * b ^ 1
                  rw [pow_zero, pow_one, mul_one]
                  calc a ^ i₁.val * b * a ^ i₂.val = a ^ i₁.val * (b * a ^ i₂.val) := by group
                    _ = a ^ i₁.val * (a ^ (7 * i₂.val) * b) := by rw [hba_pow]
                    _ = a ^ (i₁.val + 7 * i₂.val) * b := by rw [pow_add]; group
                    _ = a ^ ((i₁.val + 7 * i₂.val) % 8) * b := by rw [← hpow8]
                · refine ⟨⟨(i₁.val + 7 * i₂.val + 4) % 8, Nat.mod_lt _ (by decide)⟩, 0, ?_⟩
                  change a ^ i₁.val * b ^ 1 * (a ^ i₂.val * b ^ 1) = a ^ ((i₁.val + 7 * i₂.val + 4) % 8) * b ^ 0
                  rw [pow_zero, pow_one, mul_one]
                  calc a ^ i₁.val * b * (a ^ i₂.val * b) = a ^ i₁.val * (b * a ^ i₂.val) * b := by group
                    _ = a ^ i₁.val * (a ^ (7 * i₂.val) * b) * b := by rw [hba_pow]
                    _ = a ^ i₁.val * a ^ (7 * i₂.val) * b ^ 2 := by rw [sq]; group
                    _ = a ^ (i₁.val + 7 * i₂.val + 4) := by rw [hb2, pow_add, pow_add]
                    _ = a ^ ((i₁.val + 7 * i₂.val + 4) % 8) := hpow8 _
            inv_mem' {u} hu := by
              rcases hu with ⟨i, j, rfl⟩
              have ha_inv_pow : (a ^ i.val)⁻¹ = a ^ ((8 - i.val) % 8) :=
                (eq_inv_of_mul_eq_one_left (by
                  rw [← pow_add]
                  by_cases hi0 : i.val = 0
                  · simp [hi0]
                  · rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel (le_of_lt i.2), ha8])).symm
              have hb_inv : b⁻¹ = a ^ 4 * b :=
                (eq_inv_of_mul_eq_one_left (by rw [mul_assoc, ← sq, hb2, ← pow_add, ha8])).symm
              fin_cases j
              · refine ⟨⟨(8 - i.val) % 8, Nat.mod_lt _ (by decide)⟩, 0, ?_⟩
                simp [ha_inv_pow]
              · refine ⟨⟨(4 + 7 * ((8 - i.val) % 8)) % 8, Nat.mod_lt _ (by decide)⟩, 1, ?_⟩
                change (a ^ i.val * b ^ 1)⁻¹ = a ^ ((4 + 7 * ((8 - i.val) % 8)) % 8) * b ^ 1
                rw [pow_one, mul_inv_rev, ha_inv_pow, hb_inv]
                calc a ^ 4 * b * a ^ ((8 - i.val) % 8) = a ^ 4 * (b * a ^ ((8 - i.val) % 8)) := by group
                  _ = a ^ 4 * (a ^ (7 * ((8 - i.val) % 8)) * b) := by rw [hba_pow]
                  _ = a ^ (4 + 7 * ((8 - i.val) % 8)) * b := by rw [pow_add]; group
                  _ = a ^ ((4 + 7 * ((8 - i.val) % 8)) % 8) * b := by rw [← hpow8] }
        have hle : S ≤ W := sup_le (Subgroup.zpowers_le.mpr ⟨1, 0, by simp⟩) (Subgroup.zpowers_le.mpr ⟨0, 1, by simp⟩)
        exact fun g hg => hle hg
      let f : Fin 8 × Fin 2 → S := fun p => ⟨a ^ p.1.val * b ^ p.2.val, mul_mem (pow_mem haS _) (pow_mem hbS _)⟩
      have hf_bij : Function.Bijective f := by
        refine ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h => ?_, fun ⟨g, hg⟩ => by
          obtain ⟨i, j, rfl⟩ := hW_eq g hg; exact ⟨(i, j), rfl⟩⟩
        have hval : a ^ i₁.val * b ^ j₁.val = a ^ i₂.val * b ^ j₂.val := congr_arg Subtype.val h
        have hj : j₁ = j₂ := by
          fin_cases j₁ <;> fin_cases j₂
          · rfl
          · exfalso; apply hb_not
            change a ^ i₁.val * b ^ 0 = a ^ i₂.val * b ^ 1 at hval; rw [pow_zero, pow_one, mul_one] at hval
            have : b = (a ^ i₂.val)⁻¹ * a ^ i₁.val := by rw [hval]; group
            rw [this]; exact mul_mem (inv_mem (pow_mem (Subgroup.mem_zpowers a) _)) (pow_mem (Subgroup.mem_zpowers a) _)
          · exfalso; apply hb_not
            change a ^ i₁.val * b ^ 1 = a ^ i₂.val * b ^ 0 at hval; rw [pow_zero, pow_one, mul_one] at hval
            have : b = (a ^ i₁.val)⁻¹ * a ^ i₂.val := by rw [← hval]; group
            rw [this]; exact mul_mem (inv_mem (pow_mem (Subgroup.mem_zpowers a) _)) (pow_mem (Subgroup.mem_zpowers a) _)
          · rfl
        subst hj
        have ha_eq : a ^ i₁.val = a ^ i₂.val := mul_right_cancel hval
        have hmod := pow_eq_pow_iff_modEq.mp ha_eq
        rw [ha_ord, Nat.ModEq, Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hmod
        exact Prod.ext (Fin.ext hmod) rfl
      rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      decide
    have hSp : IsPGroup 2 S := IsPGroup.of_card (n := 4) hS_card
    have hS_iso : Nonempty (S ≃* QuaternionGroup 4) := by
      have haS : a ∈ S := Subgroup.mem_sup_left (Subgroup.mem_zpowers a)
      have hbS : b ∈ S := Subgroup.mem_sup_right (Subgroup.mem_zpowers b)
      exact quaternion_iso_of_gens_pub (by decide) (⟨a, haS⟩ : S) (⟨b, hbS⟩ : S)
        ((orderOf_injective S.subtype Subtype.val_injective ⟨a, haS⟩).symm.trans ha_ord)
        (fun ⟨k, hk⟩ => hb_not ⟨k, by have := congr_arg Subtype.val hk; simpa using this⟩)
        (Subtype.ext hba) (Subtype.ext hb2) hS_card
    obtain ⟨P0, hP0_eq⟩ : ∃ P0 : Sylow 2 (TwoMinusPGL2 3), (P0 : Subgroup _) = S :=
      ⟨sylowOfCardEqPPart S hSp (by rw [hS_card, card_TwoMinusPGL2_3, pPart_two_48]), rfl⟩
    obtain ⟨eS⟩ := hS_iso
    have hP0_iso : Nonempty (P0 ≃* QuaternionGroup 4) := ⟨(MulEquiv.subgroupCongr hP0_eq).trans eS⟩
    exact inSolvableSylowTable_of_sylow
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨4, by decide, hP0_iso⟩)⟩))) : InSolvableSylowTable 2 P0)
  · exact Or.inl ((isCyclic_sylow_and_localF_of_not_sq_dvd Nat.prime_three (by rw [card_TwoMinusPGL2_3]; decide)).1 P)

theorem hasPropertyR_TwoMinusPGL2_3 : HasPropertyR (TwoMinusPGL2 3) :=
  hasPropertyR_of_sylow_table hasConditionF_TwoMinusPGL2_3 inSolvableSylowTable_TwoMinusPGL2_3

/-! ### 4.4: `AGL2_3` (`𝔽_3^2 ⋊ GL_2(3)`, order `432`) -/

lemma card_AGL2_3 : Nat.card AGL2_3 = 432 := by
  let e : AGL2_3 ≃ Multiplicative (Fin 2 → ZMod 3) × Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    { toFun := fun x => (x.left, x.right)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, card_GL2_3, Nat.card_eq_fintype_card]; decide

lemma hasConditionF_AGL2_3 : HasConditionF AGL2_3 := by
  rw [hasConditionF_tfae_proved.1]
  intro p hp hdvd
  rw [card_AGL2_3] at hdvd
  rcases prime_two_or_three_of_dvd (a := 4) (b := 3) hp hdvd with rfl | rfl
  · apply hasLocalConditionF_of_pPart_centralizer_le Nat.prime_two
    intro g hg_ne1 hcop
    let pr : Subgroup.centralizer ({g} : Set AGL2_3) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
      SemidirectProduct.rightHom.comp (Subgroup.centralizer ({g} : Set AGL2_3)).subtype
    have hker_dvd9 : Nat.card pr.ker ∣ 9 := by
      let fK : pr.ker → Multiplicative (Fin 2 → ZMod 3) := fun x => x.1.1.left
      have hfK_inj : Function.Injective fK := fun a b h => by
        apply Subtype.ext; apply Subtype.ext; apply SemidirectProduct.ext h
        exact (a.2 : a.1.1.right = 1).trans (b.2 : b.1.1.right = 1).symm
      have hcard_le : Nat.card pr.ker ∣ Nat.card (Multiplicative (Fin 2 → ZMod 3)) := by
        let subV : Subgroup (Multiplicative (Fin 2 → ZMod 3)) :=
          { carrier := Set.range fK
            one_mem' := ⟨1, rfl⟩
            mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by
              have ha1 : a.1.1.right = 1 := a.2
              have ha' : a.1.1.left = _ := ha
              have hb' : b.1.1.left = _ := hb
              change a.1.1.left * gl2VecAction 3 a.1.1.right b.1.1.left = _
              rw [ha1, map_one, MulAut.one_apply, ha', hb']⟩
            inv_mem' := fun ⟨a, ha⟩ => ⟨a⁻¹, by
              have ha1 : a.1.1.right = 1 := a.2
              have ha' : a.1.1.left = _ := ha
              change (gl2VecAction 3 a.1.1.right⁻¹) a.1.1.left⁻¹ = _
              rw [ha1, inv_one, map_one, MulAut.one_apply, ha']⟩ }
        have heq : Nat.card pr.ker = Nat.card subV :=
          Nat.card_congr (Equiv.ofBijective (fun x => (⟨fK x, ⟨x, rfl⟩⟩ : subV))
            ⟨fun a b h => hfK_inj (congr_arg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩)
        rw [heq]; exact Subgroup.card_subgroup_dvd_card subV
      simpa [Nat.card_eq_fintype_card] using hcard_le
    have h2_eq : pPart 2 (Nat.card (Subgroup.centralizer ({g} : Set AGL2_3))) = pPart 2 (Nat.card pr.range) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup pr.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange pr).toEquiv] at h1
      have hcop2 : Nat.Coprime (Nat.card pr.ker) 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => (by decide : ¬ 2 ∣ 9) (h2.trans hker_dvd9)).symm
      rw [h1]; unfold pPart
      rw [Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hcop2.symm), add_zero]
    rw [h2_eq]
    by_cases hA1 : g.right = 1
    · have hv_ne0 : Multiplicative.toAdd g.left ≠ 0 := fun hv0 => hg_ne1 (SemidirectProduct.ext (Multiplicative.toAdd.injective hv0) hA1)
      have hfix : ∀ B ∈ pr.range, B.1.mulVec (Multiplicative.toAdd g.left) = Multiplicative.toAdd g.left := by
        rintro B ⟨⟨x, hxC⟩, rfl⟩
        have hcomm := congr_arg SemidirectProduct.left (Subgroup.mem_centralizer_iff.mp hxC g rfl)
        change g.left * gl2VecAction 3 g.right x.left = x.left * gl2VecAction 3 x.right g.left at hcomm
        rw [hA1, map_one, MulAut.one_apply] at hcomm
        have hcomm' := congr_arg Multiplicative.toAdd hcomm
        simp only [toAdd_mul, gl2VecAction, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk,
          Equiv.coe_fn_mk, toAdd_ofAdd] at hcomm'
        have : Multiplicative.toAdd g.left + Multiplicative.toAdd x.left =
            Multiplicative.toAdd x.left + x.right.1.mulVec (Multiplicative.toAdd g.left) := hcomm'
        rw [add_comm (Multiplicative.toAdd g.left)] at this
        exact (add_left_cancel this).symm
      set v := Multiplicative.toAdd g.left
      have hex_w : ∃ w : Fin 2 → ZMod 3, ∀ a b : ZMod 3, a • v + b • w = 0 → a = 0 ∧ b = 0 := by
        by_cases hv0 : v 0 = 0
        · have hv1 : v 1 ≠ 0 := fun h1 => hv_ne0 (funext fun i => by fin_cases i <;> assumption)
          refine ⟨![1, 0], fun a b hab => ?_⟩
          have h0 := congr_fun hab 0; have h1 := congr_fun hab 1
          simp [hv0] at h0 h1
          exact ⟨h1.resolve_right hv1, h0⟩
        · refine ⟨![0, 1], fun a b hab => ?_⟩
          have h0 := congr_fun hab 0; have h1 := congr_fun hab 1
          simp at h0 h1
          have ha0 : a = 0 := h0.resolve_right hv0
          rw [ha0, zero_mul, zero_add] at h1; exact ⟨ha0, h1⟩
      obtain ⟨w, hlin⟩ := hex_w
      have hspan : ∀ u : Fin 2 → ZMod 3, ∃ a b : ZMod 3, u = a • v + b • w := by
        let f : ZMod 3 × ZMod 3 → (Fin 2 → ZMod 3) := fun p => p.1 • v + p.2 • w
        have hf_inj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
          have hsub : (a₁ - a₂) • v + (b₁ - b₂) • w = 0 := by
            ext i; have hi := congr_fun h i; simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
            linear_combination hi
          obtain ⟨ha, hb⟩ := hlin _ _ hsub; exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)
        have hf_bij := bijective_of_injective_of_card_eq hf_inj (by
          rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide)
        intro u; obtain ⟨⟨a, b⟩, hab⟩ := hf_bij.2 u; exact ⟨a, b, hab.symm⟩
      let Stab : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
        { carrier := {B | B.1.mulVec v = v}
          one_mem' := Matrix.one_mulVec v
          mul_mem' {a b} ha hb := by show (a.1 * b.1).mulVec v = v; rw [← Matrix.mulVec_mulVec, hb, ha]
          inv_mem' {a} ha := by
            show (a⁻¹).1.mulVec v = v
            have := congr_arg (a⁻¹).1.mulVec ha.symm
            simpa [Matrix.mulVec_mulVec] using this }
      have hStab_card : Nat.card Stab ≤ 6 := by
        have hS_form : ∀ B : Stab, ∃ c : (ZMod 3)ˣ, ∃ d : ZMod 3, B.1.1.mulVec w = c.1 • w + d • v := fun B => by
          obtain ⟨d, c, hBw⟩ := hspan (B.1.1.mulVec w)
          have hc_ne0 : c ≠ 0 := fun hc0 => by
            rw [hc0, zero_smul, add_zero] at hBw
            have h1 : B.1.1.mulVec (w - d • v) = 0 := by
              rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hBw, B.2, sub_self]
            have h2 := congr_arg (B.1⁻¹).1.mulVec h1
            simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
            have h3 : (-d) • v + (1 : ZMod 3) • w = 0 := by
              ext i; have := congr_fun h2 i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.add_apply] at this ⊢; linear_combination this
            exact one_ne_zero (hlin _ _ h3).2
          exact ⟨Units.mk0 c hc_ne0, d, by rw [hBw, add_comm]; rfl⟩
        let φS : Stab → (ZMod 3)ˣ × ZMod 3 := fun B => ((hS_form B).choose, (hS_form B).choose_spec.choose)
        have hφS_inj : Function.Injective φS := fun B₁ B₂ h => by
          have hc := congr_arg Prod.fst h; have hd := congr_arg Prod.snd h
          have h1 := (hS_form B₁).choose_spec.choose_spec; have h2 := (hS_form B₂).choose_spec.choose_spec
          have hweq : B₁.1.1.mulVec w = B₂.1.1.mulVec w := by
            rw [h1, h2]; exact congrArg₂ (fun (c : (ZMod 3)ˣ) (d : ZMod 3) => c.1 • w + d • v) hc hd
          apply Subtype.ext; apply Units.ext; apply Matrix.ext_of_mulVec_single; intro j
          obtain ⟨a, b, hj⟩ := hspan (Pi.single j 1)
          rw [hj, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_smul, Matrix.mulVec_smul, B₁.2, B₂.2, hweq]
        exact (Nat.card_le_card_of_injective φS hφS_inj).trans (by
          rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide)
      have h3_dvd_Stab : 3 ∣ Nat.card Stab := by
        let Pmat : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of fun i j => if j = 0 then v i else w i
        have hP_det : Pmat.det ≠ 0 := by
          intro h0; obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
          have hcomb : u 0 • v + u 1 • w = 0 := by
            ext i; have := congr_fun hu0 i
            simp only [Pmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ↓reduceIte,
              show ((1 : Fin 2) = 0) = False by decide] at this ⊢
            linear_combination this
          obtain ⟨h0', h1'⟩ := hlin _ _ hcomb; exact hu_ne (funext fun j => by fin_cases j <;> assumption)
        let Pu : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) := Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hP_det
        let U : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
          ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, 2], ![0, 1]], by decide, by decide⟩
        let T : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) := Pu * U * Pu⁻¹
        have hT_mem : T ∈ Stab := by
          show (Pu * U * Pu⁻¹).1.mulVec v = v
          have hPv : Pmat.mulVec ![1, 0] = v := by ext i; simp [Pmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          have hUv : U.1.mulVec ![1, 0] = ![1, 0] := by decide
          calc (Pu * U * Pu⁻¹).1.mulVec v = (Pu * U * Pu⁻¹).1.mulVec (Pu.1.mulVec ![1, 0]) := by rw [← hPv]; rfl
            _ = (Pu * U).1.mulVec ![1, 0] := by rw [Matrix.mulVec_mulVec]; simp [mul_assoc]
            _ = Pu.1.mulVec (U.1.mulVec ![1, 0]) := by rw [Units.val_mul, ← Matrix.mulVec_mulVec]
            _ = v := by rw [hUv]; exact hPv
        have hT3 : T ^ 3 = 1 := by
          have : T ^ 3 = Pu * U ^ 3 * Pu⁻¹ := conj_pow
          rw [this, show U ^ 3 = 1 by exact Units.ext (by decide)]; simp
        have hT_ne1 : T ≠ 1 := fun h1 => by
          have hU1 : U = 1 := by
            calc U = Pu⁻¹ * T * Pu := by dsimp [T]; group
              _ = 1 := by rw [h1]; simp
          exact (by decide : U.1 ≠ 1) (congr_arg Units.val hU1)
        let _ : Fintype Stab := Fintype.ofFinite Stab
        have ho3 : orderOf (⟨T, hT_mem⟩ : Stab) = 3 :=
          (orderOf_injective Stab.subtype Subtype.val_injective ⟨T, hT_mem⟩).symm.trans (orderOf_eq_prime hT3 hT_ne1)
        have hdvd := orderOf_dvd_card (x := (⟨T, hT_mem⟩ : Stab))
        rw [ho3, ← Nat.card_eq_fintype_card] at hdvd; exact hdvd
      have hpr_dvd_Stab : Nat.card pr.range ∣ Nat.card Stab := Subgroup.card_dvd_of_le (fun B hB => hfix B hB)
      rcases h3_dvd_Stab with ⟨m, hm⟩
      have hm_le2 : m ≤ 2 := by omega
      have hm_pos : 0 < m := by have : 0 < Nat.card Stab := Nat.card_pos; omega
      have hpr_dvd6 : Nat.card pr.range ∣ 6 := hpr_dvd_Stab.trans (by
        rw [hm]; interval_cases m <;> decide)
      exact pPart_two_le_two_of_dvd_six hpr_dvd6
    · have hcop_r : Nat.Coprime (orderOf g.right) 2 :=
        hcop.coprime_dvd_left (orderOf_dvd_of_pow_eq_one (by rw [← map_pow, pow_orderOf_eq_one, map_one] : SemidirectProduct.rightHom g ^ orderOf g = 1))
      have hle_C : pr.range ≤ Subgroup.centralizer ({g.right} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) := by
        rintro B ⟨⟨x, hxC⟩, rfl⟩
        rw [Subgroup.mem_centralizer_iff]; intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy
        exact congr_arg SemidirectProduct.right (Subgroup.mem_centralizer_iff.mp hxC g rfl)
      have hC_dvd6 : Nat.card (Subgroup.centralizer ({g.right} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))) ∣ 6 := by
        have hgr3 : g.right ^ 3 = 1 := by
          let _ : Fintype (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := Fintype.ofFinite _
          have hdvd48 : orderOf g.right ∣ 48 := by rw [← card_GL2_3, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
          have hcop16 : Nat.Coprime (orderOf g.right) 16 := hcop_r.pow_right 4
          have hdvd3 : orderOf g.right ∣ 3 := hcop16.dvd_of_dvd_mul_left (show orderOf g.right ∣ 16 * 3 from hdvd48)
          have ho3 : orderOf g.right = 3 := (Nat.dvd_prime Nat.prime_three).mp hdvd3 |>.resolve_left
            (fun h => hA1 (orderOf_eq_one_iff.mp h))
          have hpow := pow_orderOf_eq_one g.right; rw [ho3] at hpow; exact hpow
        exact (centralizer_order3_GL2_3 g.right hA1 hgr3).1
      exact pPart_two_le_two_of_dvd_six ((Subgroup.card_dvd_of_le hle_C).trans hC_dvd6)
  · apply hasLocalConditionF_of_pPart_centralizer_le Nat.prime_three
    intro g hg_ne1 hcop
    have hA_ne1 : g.right ≠ 1 := fun h1 => by
      have hg3 : g ^ 3 = 1 := by
        have hpow : ∀ n : ℕ, (g ^ n).left = g.left ^ n ∧ (g ^ n).right = 1 := fun n => by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ]
            refine ⟨?_, by change (g ^ n).right * g.right = 1; rw [ih.2, h1, mul_one]⟩
            change (g ^ n).left * gl2VecAction 3 (g ^ n).right g.left = g.left ^ (n + 1)
            rw [ih.1, ih.2, map_one, MulAut.one_apply, pow_succ]
        have h3 := hpow 3
        apply SemidirectProduct.ext _ h3.2
        rw [h3.1]; apply Multiplicative.toAdd.injective; ext i
        simp only [toAdd_pow, Pi.smul_apply, nsmul_eq_mul]
        rw [show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]; rfl
      have hdvd : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one hg3
      exact hg_ne1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop (dvd_refl _) hdvd))
    let pr : Subgroup.centralizer ({g} : Set AGL2_3) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
      SemidirectProduct.rightHom.comp (Subgroup.centralizer ({g} : Set AGL2_3)).subtype
    have hker_fix : ∀ x : pr.ker, g.right.1.mulVec (Multiplicative.toAdd x.1.1.left) = Multiplicative.toAdd x.1.1.left := fun x => by
      have hx1 : x.1.1.right = 1 := x.2
      have hcomm := congr_arg SemidirectProduct.left (Subgroup.mem_centralizer_iff.mp x.1.2 g rfl)
      change g.left * gl2VecAction 3 g.right x.1.1.left = x.1.1.left * gl2VecAction 3 x.1.1.right g.left at hcomm
      rw [hx1, map_one, MulAut.one_apply] at hcomm
      have hcomm' := congr_arg Multiplicative.toAdd hcomm
      simp only [toAdd_mul, gl2VecAction, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk,
        Equiv.coe_fn_mk, toAdd_ofAdd] at hcomm'
      rw [add_comm (Multiplicative.toAdd x.1.1.left)] at hcomm'
      exact add_left_cancel hcomm'
    have hker_inj : Function.Injective (fun x : pr.ker => Multiplicative.toAdd x.1.1.left) := fun a b h => by
      apply Subtype.ext; apply Subtype.ext
      exact SemidirectProduct.ext (Multiplicative.toAdd.injective h) ((a.2 : a.1.1.right = 1).trans (b.2 : b.1.1.right = 1).symm)
    have hcard_eq : Nat.card (Subgroup.centralizer ({g} : Set AGL2_3)) = Nat.card pr.range * Nat.card pr.ker := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup pr.ker
      rwa [Nat.card_congr (QuotientGroup.quotientKerEquivRange pr).toEquiv] at h1
    by_cases hAm1 : g.right = -1
    · have hker1 : Nat.card pr.ker = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        refine ⟨⟨fun a b => hker_inj ?_⟩, ⟨1⟩⟩
        have ha := hker_fix a; have hb := hker_fix b
        rw [hAm1] at ha hb
        have hzero : ∀ u : Fin 2 → ZMod 3, ((-1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)).1).mulVec u = u → u = 0 := fun u hu => by
          ext i; have hi := congr_fun hu i
          simp only [Units.val_neg, Units.val_one, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply] at hi
          have h2 : (2 : ZMod 3) * u i = 0 := by linear_combination -hi
          exact (mul_eq_zero.mp h2).resolve_left (by decide)
        exact (hzero _ ha).trans (hzero _ hb).symm
      rw [hcard_eq, hker1, mul_one]
      have hdvd48 : Nat.card pr.range ∣ 48 := card_GL2_3 ▸ Subgroup.card_subgroup_dvd_card pr.range
      have h3 : pPart 3 (Nat.card pr.range) ∣ pPart 3 48 := by
        unfold pPart
        exact Nat.pow_dvd_pow 3 ((Nat.factorization_le_iff_dvd Nat.card_pos.ne' (by decide)).mpr hdvd48 3)
      rw [pPart_three_48] at h3
      exact Nat.le_of_dvd (by decide) h3
    · have hker_le3 : Nat.card pr.ker ≤ 3 := by
        let subK : Subgroup (Multiplicative (Fin 2 → ZMod 3)) :=
          { carrier := {w | g.right.1.mulVec (Multiplicative.toAdd w) = Multiplicative.toAdd w}
            one_mem' := by simp
            mul_mem' {u v} hu hv := by
              show g.right.1.mulVec (Multiplicative.toAdd (u * v)) = Multiplicative.toAdd (u * v)
              rw [toAdd_mul, Matrix.mulVec_add, hu, hv]
            inv_mem' {u} hu := by
              show g.right.1.mulVec (Multiplicative.toAdd u⁻¹) = Multiplicative.toAdd u⁻¹
              rw [toAdd_inv, Matrix.mulVec_neg, hu] }
        have hle_sub : Nat.card pr.ker ≤ Nat.card subK :=
          Nat.card_le_card_of_injective (fun x => (⟨x.1.1.left, hker_fix x⟩ : subK))
            (fun a b h => hker_inj (congr_arg (fun y : subK => Multiplicative.toAdd y.1) h))
        have hsub_ne_top : subK ≠ ⊤ := fun htop => hA_ne1 (Units.ext (by
          apply Matrix.ext_of_mulVec_single; intro j
          have hmem : Multiplicative.ofAdd (Pi.single j 1) ∈ subK := htop ▸ Subgroup.mem_top _
          change g.right.1.mulVec (Pi.single j 1) = Pi.single j 1 at hmem
          rw [Units.val_one, Matrix.one_mulVec]; exact hmem))
        have hdvd9 : Nat.card subK ∣ 9 := by
          simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card subK
        have hlt9 : Nat.card subK < 9 := by
          have hne9 : Nat.card subK ≠ 9 := fun h9 => hsub_ne_top (Subgroup.eq_of_le_of_card_ge le_top (by
            rw [h9, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]; decide))
          have hle9 := Nat.le_of_dvd (by decide) hdvd9; omega
        have hpos : 0 < Nat.card subK := Nat.card_pos
        interval_cases (Nat.card subK) <;> simp_all
        all_goals omega
      have h3_ndvd_range : ¬ 3 ∣ Nat.card pr.range := fun hdvd3 => by
        obtain ⟨⟨B, hB_in⟩, hB_ord⟩ := exists_prime_orderOf_dvd_card' 3 hdvd3
        have hB_ordGL : orderOf B = 3 :=
          (orderOf_injective pr.range.subtype Subtype.val_injective ⟨B, hB_in⟩).trans hB_ord
        have hB_comm : g.right * B = B * g.right := by
          rcases hB_in with ⟨⟨x, hxC⟩, rfl⟩
          exact congr_arg SemidirectProduct.right (Subgroup.mem_centralizer_iff.mp hxC g rfl)
        have hA_cop3 : Nat.Coprime (orderOf g.right) 3 :=
          hcop.coprime_dvd_left (orderOf_dvd_of_pow_eq_one (by rw [← map_pow, pow_orderOf_eq_one, map_one] : SemidirectProduct.rightHom g ^ orderOf g = 1))
        have hB_ne1 : B ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hB_ordGL; omega
        have hB3 : B ^ 3 = 1 := by have hpow := pow_orderOf_eq_one B; rw [hB_ordGL] at hpow; exact hpow
        rcases (centralizer_order3_GL2_3 B hB_ne1 hB3).2 g.right hB_comm hA_cop3 with h1 | hm1
        · exact hA_ne1 h1
        · exact hAm1 hm1
      rw [hcard_eq]; unfold pPart
      rw [Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd h3_ndvd_range, zero_add]
      exact (Nat.le_of_dvd Nat.card_pos (Nat.ordProj_dvd _ 3)).trans hker_le3

lemma inSolvableSylowTable_AGL2_3 :
    ∀ p : ℕ, p.Prime → p ∣ Nat.card AGL2_3 → ∀ P : Sylow p AGL2_3, InSolvableSylowTable p P := by
  intro p hp hdvd P
  rw [card_AGL2_3] at hdvd
  rcases prime_two_or_three_of_dvd (a := 4) (b := 3) hp hdvd with rfl | rfl
  · obtain ⟨P_GL⟩ := (inferInstance : Nonempty (Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))))
    obtain ⟨eSD⟩ := sylow2_iso_SD16_GL2_3 P_GL
    have hcard_PGL : Nat.card P_GL = 16 := by
      have h1 := P_GL.card_eq_multiplicity
      change Nat.card P_GL = pPart 2 (Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) at h1
      rw [h1, card_GL2_3, pPart_two_48]
    let S : Subgroup AGL2_3 := (P_GL : Subgroup _).map SemidirectProduct.inr
    let e_in : P_GL ≃* S :=
      (P_GL : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))).equivMapOfInjective
        SemidirectProduct.inr SemidirectProduct.inr_injective
    have hS_card : Nat.card S = 16 := (Nat.card_congr e_in.toEquiv).symm.trans hcard_PGL
    have hSp : IsPGroup 2 S := IsPGroup.of_card (n := 4) hS_card
    obtain ⟨P0, hP0_eq⟩ : ∃ P0 : Sylow 2 AGL2_3, (P0 : Subgroup AGL2_3) = S :=
      ⟨sylowOfCardEqPPart S hSp (by rw [hS_card, card_AGL2_3, pPart_two_432]), rfl⟩
    let e : P_GL ≃* P0 := e_in.trans (MulEquiv.subgroupCongr hP0_eq).symm
    have hTab0 : InSolvableSylowTable 2 P0 :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨4, le_refl 4, ⟨e.symm.trans eSD⟩⟩)⟩)))
    exact inSolvableSylowTable_of_sylow hTab0
  · let U : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
      ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, 2], ![0, 1]], by decide, by decide⟩
    have hU3 : U ^ 3 = 1 := Units.ext (by decide)
    have hU_pow : ∀ a : ZMod 3, (U ^ a.val).1 = Matrix.of ![![1, a], ![0, 1]] := fun a => by
      rcases zmod3_cases a with rfl | rfl | rfl <;> decide
    let φH : Heis3 3 →* AGL2_3 :=
      { toFun := fun x =>
          ⟨Multiplicative.ofAdd ![x.z - x.v 0 * x.v 1, x.v 1], U ^ (x.v 0).val⟩
        map_one' := by
          apply SemidirectProduct.ext
          · apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
          · change U ^ (0 : ZMod 3).val = 1; simp
        map_mul' := fun x₁ x₂ => by
          have hU_add : U ^ (x₁.v 0 + x₂.v 0).val = U ^ (x₁.v 0).val * U ^ (x₂.v 0).val := by
            rw [ZMod.val_add, ← pow_add]
            have hmod := Nat.div_add_mod ((x₁.v 0).val + (x₂.v 0).val) 3
            conv_rhs => rw [← hmod, pow_add, pow_mul, hU3, one_pow, one_mul]
          apply SemidirectProduct.ext _ hU_add
          apply Multiplicative.toAdd.injective
          change ![(x₁.z + x₂.z + (2 : ZMod 3)⁻¹ * (x₁.v 0 * x₂.v 1 - x₁.v 1 * x₂.v 0)) -
              (x₁.v 0 + x₂.v 0) * (x₁.v 1 + x₂.v 1), x₁.v 1 + x₂.v 1] =
            ![x₁.z - x₁.v 0 * x₁.v 1, x₁.v 1] + (U ^ (x₁.v 0).val).1.mulVec ![x₂.z - x₂.v 0 * x₂.v 1, x₂.v 1]
          rw [hU_pow]
          ext i
          have hf2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
          rcases hf2 i with rfl | rfl
          · simp only [Matrix.cons_val_zero, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              Matrix.of_apply, Matrix.cons_val_one, one_mul]
            have h2inv : (2 : ZMod 3)⁻¹ = 2 := by apply inv_eq_of_mul_eq_one_right; decide
            have h3z : (3 : ZMod 3) = 0 := by decide
            rw [h2inv]
            calc (x₁.z + x₂.z + 2 * (x₁.v 0 * x₂.v 1 - x₁.v 1 * x₂.v 0)) - (x₁.v 0 + x₂.v 0) * (x₁.v 1 + x₂.v 1)
                = (x₁.z - x₁.v 0 * x₁.v 1) + ((x₂.z - x₂.v 0 * x₂.v 1) + x₁.v 0 * x₂.v 1) - 3 * (x₁.v 1 * x₂.v 0) := by ring
              _ = (x₁.z - x₁.v 0 * x₁.v 1) + ((x₂.z - x₂.v 0 * x₂.v 1) + x₁.v 0 * x₂.v 1) := by rw [h3z]; ring
          · simp }
    have hφH_inj : Function.Injective φH := fun x₁ x₂ h => by
      have hR := congr_arg SemidirectProduct.right h
      have hL : (![x₁.z - x₁.v 0 * x₁.v 1, x₁.v 1] : Fin 2 → ZMod 3) = ![x₂.z - x₂.v 0 * x₂.v 1, x₂.v 1] :=
        congr_arg (fun g : AGL2_3 => Multiplicative.toAdd g.left) h
      have hv0 : x₁.v 0 = x₂.v 0 := by
        have hM := congr_arg Units.val hR
        change (U ^ (x₁.v 0).val).1 = (U ^ (x₂.v 0).val).1 at hM
        rw [hU_pow, hU_pow] at hM
        simpa using congr_fun (congr_fun hM 0) 1
      have hv1 : x₁.v 1 = x₂.v 1 := congr_fun hL 1
      have hz0 : x₁.z - x₁.v 0 * x₁.v 1 = x₂.z - x₂.v 0 * x₂.v 1 := congr_fun hL 0
      have hz : x₁.z = x₂.z := by rw [hv0, hv1] at hz0; exact sub_left_inj.mp hz0
      exact Heis3.ext (funext fun i => by fin_cases i <;> assumption) hz
    let eH : Heis3 3 ≃* φH.range :=
      MulEquiv.ofBijective φH.rangeRestrict ⟨fun a b h => hφH_inj (congr_arg Subtype.val h), φH.rangeRestrict_surjective⟩
    have hS_card : Nat.card φH.range = 27 := by
      rw [← Nat.card_congr eH.toEquiv, Nat.card_eq_fintype_card]; decide
    have hSp : IsPGroup 3 φH.range := IsPGroup.of_card (n := 3) hS_card
    obtain ⟨P0, hP0_eq⟩ : ∃ P0 : Sylow 3 AGL2_3, (P0 : Subgroup AGL2_3) = φH.range :=
      ⟨sylowOfCardEqPPart φH.range hSp (by rw [hS_card, card_AGL2_3, pPart_three_432]), rfl⟩
    let eHP : Heis3 3 ≃* P0 := eH.trans (MulEquiv.subgroupCongr hP0_eq).symm
    have heHP_val : ∀ x : Heis3 3, (eHP x : AGL2_3) = φH x := fun _ => rfl
    -- Diagonal normalizer elements `D(r, s) = (1, diag(r, s))` for `r, s ∈ {1, -1}`!
    let mkDiag (r s : ZMod 3) (hr : r * r = 1) (hs : s * s = 1) : AGL2_3 :=
      ⟨1, ⟨Matrix.of ![![r, 0], ![0, s]], Matrix.of ![![r, 0], ![0, s]],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hr, hs],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hr, hs]⟩⟩
    have hD_conj : ∀ (r s : ZMod 3) (hr : r * r = 1) (hs : s * s = 1) (x : Heis3 3),
        mkDiag r s hr hs * φH x * (mkDiag r s hr hs)⁻¹ = φH ⟨![r * s * x.v 0, s * x.v 1], r * x.z⟩ := by
      intro r s hr hs x
      have hDinv : (mkDiag r s hr hs)⁻¹ = mkDiag r s hr hs :=
        (eq_inv_of_mul_eq_one_left (by
          apply SemidirectProduct.ext
          · simp [mkDiag]
          · apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
              simp [mkDiag, Matrix.mul_apply, Fin.sum_univ_two, hr, hs])).symm
      rw [hDinv]
      apply SemidirectProduct.ext
      · apply Multiplicative.toAdd.injective
        rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left]
        change Multiplicative.toAdd (1 * gl2VecAction 3 (mkDiag r s hr hs).right (φH x).left *
          gl2VecAction 3 ((mkDiag r s hr hs).right * (φH x).right) 1) =
          ![r * x.z - r * s * x.v 0 * (s * x.v 1), s * x.v 1]
        rw [map_one, one_mul, mul_one]
        change (Matrix.of ![![r, 0], ![0, s]]).mulVec ![x.z - x.v 0 * x.v 1, x.v 1] =
          ![r * x.z - r * s * x.v 0 * (s * x.v 1), s * x.v 1]
        have hf2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
        ext i; rcases hf2 i with rfl | rfl
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
          calc r * (x.z - x.v 0 * x.v 1) = r * x.z - r * (s * s) * x.v 0 * x.v 1 := by rw [hs]; ring
            _ = r * x.z - r * s * x.v 0 * (s * x.v 1) := by ring
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · apply Units.ext
        change Matrix.of ![![r, 0], ![0, s]] * (U ^ (x.v 0).val).1 * Matrix.of ![![r, 0], ![0, s]] =
          (U ^ (r * s * x.v 0).val).1
        rw [hU_pow, hU_pow]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hr, hs]
        ring
    have hD_norm : ∀ (r s : ZMod 3) (hr : r * r = 1) (hs : s * s = 1),
        mkDiag r s hr hs ∈ Subgroup.normalizer ((P0 : Subgroup AGL2_3) : Set AGL2_3) := fun r s hr hs => by
      have hDinv : (mkDiag r s hr hs)⁻¹ = mkDiag r s hr hs :=
        (eq_inv_of_mul_eq_one_left (by
          apply SemidirectProduct.ext (by simp [mkDiag])
            (Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [mkDiag, Matrix.mul_apply, Fin.sum_univ_two, hr, hs])))).symm
      rw [Subgroup.mem_normalizer_iff]; intro g
      change g ∈ (P0 : Subgroup AGL2_3) ↔ mkDiag r s hr hs * g * (mkDiag r s hr hs)⁻¹ ∈ (P0 : Subgroup AGL2_3)
      rw [hP0_eq]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨⟨![r * s * x.v 0, s * x.v 1], r * x.z⟩, (hD_conj r s hr hs x).symm⟩
      · rintro ⟨x, hx⟩
        have hg : g = mkDiag r s hr hs * φH x * (mkDiag r s hr hs)⁻¹ := by
          calc g = (mkDiag r s hr hs)⁻¹ * (mkDiag r s hr hs * g * (mkDiag r s hr hs)⁻¹) * mkDiag r s hr hs := by group
            _ = (mkDiag r s hr hs)⁻¹ * φH x * mkDiag r s hr hs := by rw [← hx]
            _ = mkDiag r s hr hs * φH x * (mkDiag r s hr hs)⁻¹ := by rw [hDinv]
        rw [hg]; exact ⟨⟨![r * s * x.v 0, s * x.v 1], r * x.z⟩, (hD_conj r s hr hs x).symm⟩
    have hLine : ActionPuncturedLineStable 3 (actionOnAbelianization (normalizerConjAction (P0 : Subgroup AGL2_3))) := by
      intro μ _ k
      rcases zmod3_cases k.1 with hk0 | hk1 | hk2
      · exact absurd hk0 k.ne_zero
      · refine ⟨1, funext fun q => ?_⟩
        rw [hk1, ZMod.val_one 3, pow_one, map_one]; rfl
      · let d1m : Subgroup.normalizer ((P0 : Subgroup AGL2_3) : Set AGL2_3) :=
          ⟨mkDiag 1 (-1) (by decide) (by decide), hD_norm 1 (-1) (by decide) (by decide)⟩
        refine ⟨d1m, funext fun q => ?_⟩
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨x, rfl⟩ := eHP.surjective y
        have hconj_x : normalizerConjAction (P0 : Subgroup AGL2_3) d1m (eHP x) =
            eHP ⟨![-x.v 0, -x.v 1], x.z⟩ := Subtype.ext (by
          change mkDiag 1 (-1) (by decide) (by decide) * (eHP x : AGL2_3) *
            (mkDiag 1 (-1) (by decide) (by decide))⁻¹ = (eHP ⟨![-x.v 0, -x.v 1], x.z⟩ : AGL2_3)
          rw [heHP_val, heHP_val, hD_conj 1 (-1) (by decide) (by decide)]; simp)
        have hdiff_comm : (eHP x) ^ 2 * (eHP ⟨![-x.v 0, -x.v 1], x.z⟩)⁻¹ ∈ commutator P0 := by
          have h1 : x ^ 2 * (⟨![-x.v 0, -x.v 1], x.z⟩ : Heis3 3)⁻¹ = ⟨0, x.z⟩ := by
            rw [sq]; apply Heis3.ext
            · change (x.v + x.v) + (-![-x.v 0, -x.v 1]) = 0
              have h3z : (3 : ZMod 3) = 0 := by decide
              ext i; fin_cases i
              · change (x.v 0 + x.v 0) + -(-x.v 0) = 0
                calc (x.v 0 + x.v 0) + -(-x.v 0) = 3 * x.v 0 := by ring
                  _ = 0 := by rw [h3z, zero_mul]
              · change (x.v 1 + x.v 1) + -(-x.v 1) = 0
                calc (x.v 1 + x.v 1) + -(-x.v 1) = 3 * x.v 1 := by ring
                  _ = 0 := by rw [h3z, zero_mul]
            · change (x.z + x.z + (2 : ZMod 3)⁻¹ * sympForm x.v x.v) + -x.z +
                (2 : ZMod 3)⁻¹ * sympForm (x.v + x.v) (-![-x.v 0, -x.v 1]) = x.z
              have hs1 : sympForm x.v x.v = 0 := by unfold sympForm; ring
              have hs2 : sympForm (x.v + x.v) (-![-x.v 0, -x.v 1]) = 0 := by unfold sympForm; simp; ring
              rw [hs1, hs2]; ring
          let a0 : Heis3 3 := ⟨![1, 0], 0⟩
          let b0 : Heis3 3 := ⟨![0, x.z], 0⟩
          have hcomm_eq : a0 * b0 * a0⁻¹ * b0⁻¹ = ⟨0, x.z⟩ := by
            apply Heis3.ext
            · change ((![(1 : ZMod 3), 0] + ![0, x.z]) + -![1, 0]) + -![0, x.z] = 0
              ext i; fin_cases i <;> simp
            · change (((0 + 0 + (2 : ZMod 3)⁻¹ * sympForm ![1, 0] ![0, x.z]) + -0 +
                (2 : ZMod 3)⁻¹ * sympForm (![1, 0] + ![0, x.z]) (-![1, 0])) + -0 +
                (2 : ZMod 3)⁻¹ * sympForm ((![1, 0] + ![0, x.z]) + -![1, 0]) (-![0, x.z])) = x.z
              have h2inv : (2 : ZMod 3)⁻¹ = 2 := by apply inv_eq_of_mul_eq_one_right; decide
              have h3z : (3 : ZMod 3) = 0 := by decide
              simp only [sympForm, Pi.add_apply, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h2inv]
              calc 0 + 0 + 2 * (1 * x.z - 0 * 0) + -0 + 2 * ((1 + 0) * -0 - (0 + x.z) * -1) + -0 +
                  2 * ((1 + 0 + -1) * -x.z - (0 + x.z + -0) * -0)
                  = 3 * x.z + x.z := by ring
                _ = x.z := by rw [h3z]; ring
          have hmem_comm : eHP ⟨0, x.z⟩ ∈ commutator P0 := by
            have h0 : eHP a0 * eHP b0 * (eHP a0)⁻¹ * (eHP b0)⁻¹ ∈ commutator P0 := by
              change eHP a0 * eHP b0 * (eHP a0)⁻¹ * (eHP b0)⁻¹ ∈ ⁅(⊤ : Subgroup P0), (⊤ : Subgroup P0)⁆
              simpa [commutatorElement_def] using
                Subgroup.commutator_mem_commutator (Subgroup.mem_top (eHP a0)) (Subgroup.mem_top (eHP b0))
            rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, hcomm_eq] at h0
            exact h0
          have : (eHP x) ^ 2 * (eHP ⟨![-x.v 0, -x.v 1], x.z⟩)⁻¹ = eHP ⟨0, x.z⟩ := by
            rw [← map_pow, ← map_inv, ← map_mul, h1]
          rw [this]; exact hmem_comm
        have hab_eq : Abelianization.of (normalizerConjAction (P0 : Subgroup AGL2_3) d1m (eHP x)) =
            (Abelianization.of (eHP x)) ^ 2 := by
          rw [hconj_x, ← map_pow]
          exact (QuotientGroup.eq.mpr (by
            have : ((eHP x) ^ 2)⁻¹ * eHP ⟨![-x.v 0, -x.v 1], x.z⟩ =
                ((eHP x) ^ 2)⁻¹ * ((eHP x) ^ 2 * (eHP ⟨![-x.v 0, -x.v 1], x.z⟩)⁻¹)⁻¹ *
                (eHP x) ^ 2 := by group
            rw [this]
            exact Subgroup.Normal.conj_mem' (inferInstance : (commutator P0).Normal) _ (inv_mem hdiff_comm) _)).symm
        change μ (Abelianization.of (normalizerConjAction (P0 : Subgroup AGL2_3) d1m (eHP x))) =
          (μ (Abelianization.of (eHP x))) ^ k.1.val
        rw [hab_eq, map_pow, hk2, show (-1 : ZMod 3).val = 2 by decide]
    have hDet : ActionDetSurjective 3 (normalizerConjAction (P0 : Subgroup AGL2_3)) := by
      intro k
      rcases zmod3_cases k.1 with hk0 | hk1 | hk2
      · exact absurd hk0 k.ne_zero
      · refine ⟨1, fun z _ => ?_⟩
        rw [hk1, ZMod.val_one 3, pow_one, map_one]; rfl
      · let dm1 : Subgroup.normalizer ((P0 : Subgroup AGL2_3) : Set AGL2_3) :=
          ⟨mkDiag (-1) 1 (by decide) (by decide), hD_norm (-1) 1 (by decide) (by decide)⟩
        refine ⟨dm1, fun z hz => ?_⟩
        obtain ⟨x, rfl⟩ := eHP.surjective z
        have hxZ : x ∈ Subgroup.center (Heis3 3) := Subgroup.mem_center_iff.mpr fun g =>
          eHP.injective (by rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.mp hz (eHP g))
        have hxv0 : x.v = 0 := by
          have hc0 := Subgroup.mem_center_iff.mp hxZ ⟨![1, 0], 0⟩
          have hc1 := Subgroup.mem_center_iff.mp hxZ ⟨![0, 1], 0⟩
          have h2inv : (2 : ZMod 3)⁻¹ = 2 := by apply inv_eq_of_mul_eq_one_right; decide
          have h4 : (2 : ZMod 3) * 2 = 1 := by decide
          have h0 : x.v 1 = 0 := by
            have h := congr_arg Heis3.z hc0
            change 0 + x.z + (2 : ZMod 3)⁻¹ * sympForm ![1, 0] x.v =
              x.z + 0 + (2 : ZMod 3)⁻¹ * sympForm x.v ![1, 0] at h
            simp only [sympForm, Matrix.cons_val_zero, Matrix.cons_val_one, h2inv] at h
            have h' : (2 : ZMod 3) * (2 * x.v 1) = 0 := by linear_combination h
            rw [← mul_assoc, h4, one_mul] at h'; exact h'
          have h1 : x.v 0 = 0 := by
            have h := congr_arg Heis3.z hc1
            change 0 + x.z + (2 : ZMod 3)⁻¹ * sympForm ![0, 1] x.v =
              x.z + 0 + (2 : ZMod 3)⁻¹ * sympForm x.v ![0, 1] at h
            simp only [sympForm, Matrix.cons_val_zero, Matrix.cons_val_one, h2inv] at h
            have h' : (2 : ZMod 3) * (2 * x.v 0) = 0 := by linear_combination -h
            rw [← mul_assoc, h4, one_mul] at h'; exact h'
          ext i; fin_cases i <;> assumption
        have hconj_z : normalizerConjAction (P0 : Subgroup AGL2_3) dm1 (eHP x) = eHP ⟨0, -x.z⟩ := Subtype.ext (by
          change mkDiag (-1) 1 (by decide) (by decide) * (eHP x : AGL2_3) *
            (mkDiag (-1) 1 (by decide) (by decide))⁻¹ = (eHP ⟨0, -x.z⟩ : AGL2_3)
          rw [heHP_val, heHP_val, hD_conj (-1) 1 (by decide) (by decide)]; congr 1; apply Heis3.ext
          · ext i; fin_cases i <;> simp [hxv0]
          · simp)
        have hx2 : x ^ 2 = ⟨0, -x.z⟩ := by
          rw [sq]; apply Heis3.ext
          · change x.v + x.v = 0; simp [hxv0]
          · change x.z + x.z + (2 : ZMod 3)⁻¹ * sympForm x.v x.v = -x.z
            have hs0 : sympForm x.v x.v = 0 := by unfold sympForm; ring
            have h3z : (3 : ZMod 3) = 0 := by decide
            rw [hs0, mul_zero, add_zero]
            calc x.z + x.z = 3 * x.z - x.z := by ring
              _ = -x.z := by rw [h3z]; ring
        rw [hconj_z, hk2, show (-1 : ZMod 3).val = 2 by decide, ← map_pow, hx2]
    have hTab0 : InSolvableSylowTable 3 P0 :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨Nat.prime_three, by decide, ⟨eHP.symm⟩, hLine, hDet⟩)))
    exact inSolvableSylowTable_of_sylow hTab0

theorem hasPropertyR_AGL2_3 : HasPropertyR AGL2_3 :=
  hasPropertyR_of_sylow_table hasConditionF_AGL2_3 inSolvableSylowTable_AGL2_3

end ConcreteBaseGroups

end Rukolaine.Proofs
