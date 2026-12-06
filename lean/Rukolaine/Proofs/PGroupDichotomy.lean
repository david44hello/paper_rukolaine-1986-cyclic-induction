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
public import Rukolaine.Proofs.Theorem11
public import Rukolaine.Proofs.TausskyMaxClass
public import Rukolaine.Proofs.SmallSupportAbelian
public import Rukolaine.Proofs.TausskyTheorem
public import Rukolaine.Proofs.HeisenbergLocal
public import Rukolaine.Proofs.NormalSylow
public import Rukolaine.Proofs.CoprimeReduction
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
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
# Solvable Base Groups, Universal `p`-Group Lemmas, and Table-2 Sufficiency

This module provides the reusable structural and concrete foundations for Propositions 3.3–3.5
and Theorem 1.2 (all 100% CFSG-free, zero external hypotheses):
- **`hasPropertyR_of_sylow_table`**: unified sufficiency criterion (`HasConditionF` + Table 2 on
  every Sylow implies `HasPropertyR`),
- **`noncyclic_pgroup_contains_elem_sq_or_quaternion`**: every finite noncyclic `q`-group either
  contains `C_q^2` or has `q = 2` and is generalized quaternion `Q_{2^{m-1}}`,
- **`quaternion_odd_aut_forces_Q8`**: any odd prime-order automorphism of `Q_{2^{m-1}}` forces
  order `3` and `Q_8`,
- **`mulEquiv_of_Q8_S3_presentation`**: presentation uniqueness for order-48 extensions of `Q_8`
  by `S_3` (`GL_2(3)` vs `2^- · S_4`),
- Concrete `HasConditionF`, `InSolvableSylowTable`, and `HasPropertyR` for `S_4`, `GL_2(3)`,
  `TwoMinusPGL2 3` (`2^- · S_4`), and `AGL2_3`.
-/

@[expose] public section

noncomputable section

open scoped Classical BigOperators MatrixGroups Matrix

namespace Rukolaine.Proofs

/-! ## Section 1: Unified Sufficiency from Condition `(F)` and Table 2 -/

section TableSufficiency

/-- **Unified Table-2 Sufficiency**: if `G` satisfies Condition `(F)` and every Sylow `p`-subgroup
satisfies `InSolvableSylowTable p P`, then `G` satisfies Property `(R)`. -/
theorem hasPropertyR_of_sylow_table {G : Type*} [Group G] [Finite G]
    (hF : HasConditionF G)
    (hSyl : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∀ P : Sylow p G, InSolvableSylowTable p P) :
    HasPropertyR G := by
  rw [lem_2_1_basics_proved.2.2]
  intro p hp hdvd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have hLocF : HasLocalConditionF G p := (hasConditionF_tfae_proved.1.mp hF) p hp hdvd
  have hTab := hSyl p hp hdvd P
  rcases hTab with hCyc | ⟨⟨e⟩, hLine⟩ | ⟨f, hf, ⟨e⟩, hTrans⟩ | ⟨rfl, hMax⟩ | ⟨_, hp2, ⟨e⟩, hLine, hDet⟩
  · have hFull := (lem_2_2_brauer_proved p hp hdvd P).1 hCyc
    intro χ hχ
    obtain ⟨α, hα, β, hβ, heq⟩ := hFull χ hχ
    exact ⟨0, α, hα, β, hβ, by simpa using heq⟩
  · have hAb : IsMulCommutative P :=
      ⟨⟨fun a b => e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    exact ((lem_2_6_abelian_proved p hp P).2.2 hAb hLocF).mpr (Or.inr (Or.inl ⟨⟨e⟩, hLine⟩))
  · have hAb : IsMulCommutative P :=
      ⟨⟨fun a b => e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    exact ((lem_2_6_abelian_proved p hp P).2.2 hAb hLocF).mpr (Or.inr (Or.inr ⟨f, hf, ⟨e⟩, hTrans⟩))
  · have hRP : HasPropertyR P := by
      rcases hMax with ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩
      · exact hasPropertyR_of_mulEquiv e (hasPropertyR_dihedral_two_pow n hn)
      · exact hasPropertyR_of_mulEquiv e (hasPropertyR_quaternion_two_pow n hn)
      · exact hasPropertyR_of_mulEquiv e (hasPropertyR_semidihedral n hn)
    rw [(lem_2_2_brauer_proved 2 Nat.prime_two hdvd P).2.2 hLocF]
    intro χ hχ
    obtain ⟨c, hc⟩ := hRP (resChar (P : Subgroup G) χ) (resChar_mem_charRing _ hχ)
    refine ⟨c, resChar (P : Subgroup G) χ - (c : ℂ) • trivChar P, hc, 0, (charRing P).zero_mem, ?_⟩
    ext x; simp [Pi.add_apply]
  · exact (lem_2_7_part2_proved G p hp hp2 P ⟨e⟩ hLocF).1 ⟨hLine, hDet⟩

/-- Transport `InSolvableSylowTable` across any two Sylow `p`-subgroups of the same group `G`. -/
lemma inSolvableSylowTable_of_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {P₁ P₂ : Sylow p G} (h : InSolvableSylowTable p P₁) : InSolvableSylowTable p P₂ := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P₁ P₂
  have hy_iff : ∀ z : G, z ∈ (P₂ : Subgroup G) ↔ g⁻¹ * z * g ∈ (P₁ : Subgroup G) := fun z => by
    rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
    change z ∈ Subgroup.map (MulAut.conj g).toMonoidHom (P₁ : Subgroup G) ↔ _
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa [MulAut.conj_apply, mul_assoc] using hx
    · intro hz; exact ⟨g⁻¹ * z * g, hz, by simp [MulAut.conj_apply, mul_assoc]⟩
  let e : P₁ ≃* P₂ :=
    { toFun := fun x => ⟨g * x.1 * g⁻¹, (hy_iff _).mpr (by simp [mul_assoc, x.2])⟩
      invFun := fun y => ⟨g⁻¹ * y.1 * g, (hy_iff y.1).mp y.2⟩
      left_inv := fun x => Subtype.ext (by group)
      right_inv := fun y => Subtype.ext (by group)
      map_mul' := fun x y => Subtype.ext (by
        change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group) }
  refine (inTableForAction_iff_of_equiv e ?_ ?_).mp h
  · intro n
    have hng : g * n.1 * g⁻¹ ∈ Subgroup.normalizer ((P₂ : Subgroup G) : Set G) := by
      rw [Subgroup.mem_normalizer_iff]; intro y
      rw [hy_iff, hy_iff]
      have h1 : g⁻¹ * ((g * n.1 * g⁻¹) * y * (g * n.1 * g⁻¹)⁻¹) * g = n.1 * (g⁻¹ * y * g) * n.1⁻¹ := by group
      rw [h1]; exact Subgroup.mem_normalizer_iff.mp n.2 (g⁻¹ * y * g)
    refine ⟨⟨g * n.1 * g⁻¹, hng⟩, fun x => Subtype.ext ?_⟩
    change g * (n.1 * x.1 * n.1⁻¹) * g⁻¹ = (g * n.1 * g⁻¹) * (g * x.1 * g⁻¹) * (g * n.1 * g⁻¹)⁻¹; group
  · intro n
    have hng : g⁻¹ * n.1 * g ∈ Subgroup.normalizer ((P₁ : Subgroup G) : Set G) := by
      rw [Subgroup.mem_normalizer_iff]; intro x
      have h1 := Subgroup.mem_normalizer_iff.mp n.2 (g * x * g⁻¹)
      rw [hy_iff, hy_iff] at h1
      have ha : g⁻¹ * (g * x * g⁻¹) * g = x := by group
      have hb : g⁻¹ * (n.1 * (g * x * g⁻¹) * n.1⁻¹) * g = (g⁻¹ * n.1 * g) * x * (g⁻¹ * n.1 * g)⁻¹ := by group
      rwa [ha, hb] at h1
    refine ⟨⟨g⁻¹ * n.1 * g, hng⟩, fun x => Subtype.ext ?_⟩
    change g * ((g⁻¹ * n.1 * g) * x.1 * (g⁻¹ * n.1 * g)⁻¹) * g⁻¹ = n.1 * (g * x.1 * g⁻¹) * n.1⁻¹; group

/-- Any finite `p`-group of order `≤ p` is cyclic. -/
lemma isCyclic_of_card_le_prime {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hGp : IsPGroup p G) (hle : Nat.card G ≤ p) : IsCyclic G := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hGp.card_eq_or_dvd with h1 | hdvd
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1; infer_instance
  · exact isCyclic_of_prime_card (le_antisymm hle (Nat.le_of_dvd Nat.card_pos hdvd))

/-- If every `p'`-element `g ≠ 1` has `pPart p |C_G(g)| ≤ p`, then `HasLocalConditionF G p`. -/
lemma hasLocalConditionF_of_pPart_centralizer_le {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime)
    (h : ∀ g : G, g ≠ 1 → Nat.Coprime (orderOf g) p →
      pPart p (Nat.card (Subgroup.centralizer ({g} : Set G))) ≤ p) :
    HasLocalConditionF G p := by
  have : Fact p.Prime := ⟨hp⟩
  intro g hg hcop Q
  apply isCyclic_of_card_le_prime hp Q.isPGroup'
  obtain ⟨k, hk⟩ := Q.isPGroup'.exists_card_eq
  rw [hk]
  have hdvd : p ^ k ∣ Nat.card (Subgroup.centralizer ({g} : Set G)) := by
    rw [← hk]; exact Subgroup.card_subgroup_dvd_card Q.toSubgroup
  have hn_pos : 0 < Nat.card (Subgroup.centralizer ({g} : Set G)) := Nat.card_pos
  have hle : p ^ k ≤ pPart p (Nat.card (Subgroup.centralizer ({g} : Set G))) := by
    unfold pPart
    exact Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization hn_pos.ne').mp hdvd)
  exact hle.trans (h g hg hcop)

/-- If `p ^ 2 ∤ Nat.card G`, then every Sylow `p`-subgroup of `G` is cyclic and `HasLocalConditionF G p` holds. -/
lemma isCyclic_sylow_and_localF_of_not_sq_dvd {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hnsq : ¬ p ^ 2 ∣ Nat.card G) :
    (∀ P : Sylow p G, IsCyclic P) ∧ HasLocalConditionF G p := by
  have : Fact p.Prime := ⟨hp⟩
  have hle_any : ∀ H : Subgroup G, ∀ Q : Sylow p H, Nat.card Q ≤ p := fun H Q => by
    obtain ⟨k, hk⟩ := Q.isPGroup'.exists_card_eq
    have hdvd : p ^ k ∣ Nat.card G :=
      (hk ▸ Subgroup.card_subgroup_dvd_card (Q : Subgroup H)).trans (Subgroup.card_subgroup_dvd_card H)
    have hk1 : k ≤ 1 := by
      by_contra h2; push Not at h2
      exact hnsq ((Nat.pow_dvd_pow p h2).trans hdvd)
    rw [hk]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
    · simp; exact hp.pos
    · simp
  refine ⟨fun P => ?_, fun g _ _ Q => isCyclic_of_card_le_prime hp Q.isPGroup' (hle_any _ Q)⟩
  obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
  have hdvd : p ^ k ∣ Nat.card G := hk ▸ Subgroup.card_subgroup_dvd_card (P : Subgroup G)
  have hk1 : k ≤ 1 := by
    by_contra h2; push Not at h2
    exact hnsq ((Nat.pow_dvd_pow p h2).trans hdvd)
  apply isCyclic_of_card_le_prime hp P.isPGroup'
  rw [hk]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
  · simp; exact hp.pos
  · simp

/-- Build a `Sylow p G` from a subgroup `S ≤ G` whose cardinality equals `pPart p (Nat.card G)`. -/
def sylowOfCardEqPPart {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : Subgroup G) (hSp : IsPGroup p S) (hcard : Nat.card S = pPart p (Nat.card G)) :
    Sylow p G where
  toSubgroup := S
  isPGroup' := hSp
  is_maximal' := fun {Q} hQp hle => by
    refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
    obtain ⟨k, hk⟩ := hQp.exists_card_eq
    have hp : p.Prime := Fact.out
    have hdvd : p ^ k ∣ Nat.card G := hk ▸ Subgroup.card_subgroup_dvd_card Q
    have hk_le : k ≤ (Nat.card G).factorization p := (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
    rw [hcard, hk]; exact Nat.pow_le_pow_right hp.pos hk_le

end TableSufficiency

/-! ## Section 2: Maximal-Class Generators & Noncyclic `p`-Groups Without `C_p^2` -/

section PGroupStructure

/-- Construct `P ≃* DihedralGroup m` from generators `a, b`. -/
lemma dihedral_iso_of_gens_pub {P : Type*} [Group P] [Finite P] {m : ℕ} (hm : 0 < m)
    (a b : P) (ha_ord : orderOf a = m) (hb_not : b ∉ Subgroup.zpowers a)
    (hba_inv : b * a * b⁻¹ = a⁻¹) (hb2 : b ^ 2 = 1) (hcard : Nat.card P = 2 * m) :
    Nonempty (P ≃* DihedralGroup m) := by
  have : NeZero m := ⟨hm.ne'⟩
  have ha_pow : a ^ m = 1 := ha_ord ▸ pow_orderOf_eq_one a
  have ha_add : ∀ i j : ZMod m, a ^ (i + j).val = a ^ i.val * a ^ j.val := fun i j => by
    rw [ZMod.val_add, ← pow_add]
    have hmod := Nat.div_add_mod (i.val + j.val) m
    conv_rhs => rw [← hmod, pow_add, pow_mul, ha_pow, one_pow, one_mul]
  have ha_neg : ∀ i : ZMod m, a ^ (-i).val = (a ^ i.val)⁻¹ := fun i => by
    apply eq_inv_of_mul_eq_one_left
    rw [← ha_add, neg_add_cancel, ZMod.val_zero, pow_zero]
  have ha_sub : ∀ i j : ZMod m, a ^ (j - i).val = (a ^ i.val)⁻¹ * a ^ j.val := fun i j => by
    rw [sub_eq_neg_add, ha_add, ha_neg]
  have ha_inj : ∀ i j : ZMod m, a ^ i.val = a ^ j.val → i = j := fun i j h => by
    have h1 : a ^ (i - j).val = 1 := by rw [sub_eq_add_neg, ha_add, ha_neg, h, mul_inv_cancel]
    have hdvd : orderOf a ∣ (i - j).val := orderOf_dvd_of_pow_eq_one h1
    rw [ha_ord] at hdvd
    exact sub_eq_zero.mp ((ZMod.val_eq_zero (i - j)).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (i - j))))
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by simpa [sq] using hb2)
  have hba_inv' : b⁻¹ * a * b = a⁻¹ := by rw [hb_inv]; calc b * a * b = b * a * b⁻¹ := by rw [hb_inv]
    _ = a⁻¹ := hba_inv
  have hpow_conj : ∀ i : ZMod m, a ^ i.val * b = b * (a ^ i.val)⁻¹ := fun i => by
    have h1 : b⁻¹ * a ^ i.val * b = (a ^ i.val)⁻¹ := by
      have hc : (b⁻¹ * a * b⁻¹⁻¹) ^ i.val = b⁻¹ * a ^ i.val * b⁻¹⁻¹ := conj_pow
      rw [inv_inv] at hc; rw [← hc, hba_inv', inv_pow]
    calc a ^ i.val * b = b * (b⁻¹ * a ^ i.val * b) := by group
      _ = b * (a ^ i.val)⁻¹ := by rw [h1]
  let φ : DihedralGroup m →* P :=
    { toFun := fun
        | DihedralGroup.r i => a ^ i.val
        | DihedralGroup.sr i => b * a ^ i.val
      map_one' := by change a ^ (0 : ZMod m).val = 1; simp
      map_mul' := fun x y => by
        cases x with
        | r i =>
          cases y with
          | r j => exact ha_add i j
          | sr j =>
            change b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
            rw [ha_sub, ← mul_assoc, ← hpow_conj, mul_assoc]
        | sr i =>
          cases y with
          | r j =>
            change b * a ^ (i + j).val = (b * a ^ i.val) * a ^ j.val
            rw [ha_add, mul_assoc]
          | sr j =>
            change a ^ (j - i).val = (b * a ^ i.val) * (b * a ^ j.val)
            rw [ha_sub]
            calc (a ^ i.val)⁻¹ * a ^ j.val = b ^ 2 * (a ^ i.val)⁻¹ * a ^ j.val := by rw [hb2, one_mul]
              _ = b * (b * (a ^ i.val)⁻¹) * a ^ j.val := by rw [sq]; group
              _ = b * (a ^ i.val * b) * a ^ j.val := by rw [← hpow_conj]
              _ = (b * a ^ i.val) * (b * a ^ j.val) := by group }
  have hφ_inj : Function.Injective φ := fun x y hxy => by
    cases x with
    | r i =>
      cases y with
      | r j => exact congr_arg DihedralGroup.r (ha_inj i j hxy)
      | sr j =>
        exfalso; apply hb_not
        have : b = a ^ i.val * (a ^ j.val)⁻¹ := by change a ^ i.val = b * a ^ j.val at hxy; rw [hxy]; group
        rw [this]; exact mul_mem (pow_mem (Subgroup.mem_zpowers a) _) (inv_mem (pow_mem (Subgroup.mem_zpowers a) _))
    | sr i =>
      cases y with
      | r j =>
        exfalso; apply hb_not
        have : b = a ^ j.val * (a ^ i.val)⁻¹ := by change b * a ^ i.val = a ^ j.val at hxy; rw [← hxy]; group
        rw [this]; exact mul_mem (pow_mem (Subgroup.mem_zpowers a) _) (inv_mem (pow_mem (Subgroup.mem_zpowers a) _))
      | sr j => exact congr_arg DihedralGroup.sr (ha_inj i j (mul_left_cancel hxy))
  exact ⟨(MulEquiv.ofBijective φ (bijective_of_injective_of_card_eq hφ_inj (by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card, hcard]))).symm⟩

/-- Construct `P ≃* QuaternionGroup q` from generators `a, b`. -/
lemma quaternion_iso_of_gens_pub {P : Type*} [Group P] [Finite P] {q : ℕ} (hq : 0 < q)
    (a b : P) (ha_ord : orderOf a = 2 * q) (hb_not : b ∉ Subgroup.zpowers a)
    (hba_inv : b * a * b⁻¹ = a⁻¹) (hb2 : b ^ 2 = a ^ q) (hcard : Nat.card P = 4 * q) :
    Nonempty (P ≃* QuaternionGroup q) := by
  have : NeZero (2 * q) := ⟨by omega⟩
  have : NeZero q := ⟨hq.ne'⟩
  have ha_pow : a ^ (2 * q) = 1 := ha_ord ▸ pow_orderOf_eq_one a
  have ha_add : ∀ i j : ZMod (2 * q), a ^ (i + j).val = a ^ i.val * a ^ j.val := fun i j => by
    rw [ZMod.val_add, ← pow_add]
    have hmod := Nat.div_add_mod (i.val + j.val) (2 * q)
    conv_rhs => rw [← hmod, pow_add, pow_mul, ha_pow, one_pow, one_mul]
  have ha_neg : ∀ i : ZMod (2 * q), a ^ (-i).val = (a ^ i.val)⁻¹ := fun i => by
    apply eq_inv_of_mul_eq_one_left
    rw [← ha_add, neg_add_cancel, ZMod.val_zero, pow_zero]
  have ha_sub : ∀ i j : ZMod (2 * q), a ^ (j - i).val = (a ^ i.val)⁻¹ * a ^ j.val := fun i j => by
    rw [sub_eq_neg_add, ha_add, ha_neg]
  have ha_q : a ^ ((q : ZMod (2 * q)).val) = a ^ q := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : q < 2 * q)]
  have ha_inj : ∀ i j : ZMod (2 * q), a ^ i.val = a ^ j.val → i = j := fun i j h => by
    have h1 : a ^ (i - j).val = 1 := by rw [sub_eq_add_neg, ha_add, ha_neg, h, mul_inv_cancel]
    have hdvd : orderOf a ∣ (i - j).val := orderOf_dvd_of_pow_eq_one h1
    rw [ha_ord] at hdvd
    exact sub_eq_zero.mp ((ZMod.val_eq_zero (i - j)).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (i - j))))
  have hba_inv' : b⁻¹ * a * b = a⁻¹ := by
    calc b⁻¹ * a * b = (b ^ 2)⁻¹ * (b * a * b⁻¹) * b ^ 2 := by rw [sq]; group
      _ = (a ^ q)⁻¹ * a⁻¹ * a ^ q := by rw [hba_inv, hb2]
      _ = a⁻¹ := by
        have : a⁻¹ * a ^ q = a ^ q * a⁻¹ := by
          have h1 : a * a ^ q = a ^ q * a := by rw [← pow_succ', ← pow_succ]
          calc a⁻¹ * a ^ q = a⁻¹ * (a ^ q * a) * a⁻¹ := by group
            _ = a⁻¹ * (a * a ^ q) * a⁻¹ := by rw [← h1]
            _ = a ^ q * a⁻¹ := by group
        rw [mul_assoc, this, ← mul_assoc, inv_mul_cancel, one_mul]
  have hpow_conj : ∀ i : ZMod (2 * q), a ^ i.val * b = b * (a ^ i.val)⁻¹ := fun i => by
    have h1 : b⁻¹ * a ^ i.val * b = (a ^ i.val)⁻¹ := by
      have hc : (b⁻¹ * a * b⁻¹⁻¹) ^ i.val = b⁻¹ * a ^ i.val * b⁻¹⁻¹ := conj_pow
      rw [inv_inv] at hc; rw [← hc, hba_inv', inv_pow]
    calc a ^ i.val * b = b * (b⁻¹ * a ^ i.val * b) := by group
      _ = b * (a ^ i.val)⁻¹ := by rw [h1]
  let φ : QuaternionGroup q →* P :=
    { toFun := fun
        | QuaternionGroup.a i => a ^ i.val
        | QuaternionGroup.xa i => b * a ^ i.val
      map_one' := by change a ^ (0 : ZMod (2 * q)).val = 1; simp
      map_mul' := fun x y => by
        cases x with
        | a i =>
          cases y with
          | a j => exact ha_add i j
          | xa j =>
            change b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
            rw [ha_sub, ← mul_assoc, ← hpow_conj, mul_assoc]
        | xa i =>
          cases y with
          | a j =>
            change b * a ^ (i + j).val = (b * a ^ i.val) * a ^ j.val
            rw [ha_add, mul_assoc]
          | xa j =>
            change a ^ ((q : ZMod (2 * q)) + j - i).val = (b * a ^ i.val) * (b * a ^ j.val)
            rw [show (q : ZMod (2 * q)) + j - i = (q : ZMod (2 * q)) + (j - i) by ring,
              ha_add, ha_q, ha_sub]
            calc a ^ q * ((a ^ i.val)⁻¹ * a ^ j.val)
                = b ^ 2 * (a ^ i.val)⁻¹ * a ^ j.val := by rw [hb2]; group
              _ = b * (b * (a ^ i.val)⁻¹) * a ^ j.val := by rw [sq]; group
              _ = b * (a ^ i.val * b) * a ^ j.val := by rw [← hpow_conj]
              _ = (b * a ^ i.val) * (b * a ^ j.val) := by group }
  have hφ_inj : Function.Injective φ := fun x y hxy => by
    cases x with
    | a i =>
      cases y with
      | a j => exact congr_arg QuaternionGroup.a (ha_inj i j hxy)
      | xa j =>
        exfalso; apply hb_not
        have : b = a ^ i.val * (a ^ j.val)⁻¹ := by change a ^ i.val = b * a ^ j.val at hxy; rw [hxy]; group
        rw [this]; exact mul_mem (pow_mem (Subgroup.mem_zpowers a) _) (inv_mem (pow_mem (Subgroup.mem_zpowers a) _))
    | xa i =>
      cases y with
      | a j =>
        exfalso; apply hb_not
        have : b = a ^ j.val * (a ^ i.val)⁻¹ := by change b * a ^ i.val = a ^ j.val at hxy; rw [← hxy]; group
        rw [this]; exact mul_mem (pow_mem (Subgroup.mem_zpowers a) _) (inv_mem (pow_mem (Subgroup.mem_zpowers a) _))
      | xa j => exact congr_arg QuaternionGroup.xa (ha_inj i j (mul_left_cancel hxy))
  exact ⟨(MulEquiv.ofBijective φ (bijective_of_injective_of_card_eq hφ_inj (by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card, hcard]))).symm⟩

/-- Construct `P ≃* SemidihedralGroup n hn` from generators `a, b`. -/
lemma semidihedral_iso_of_gens_pub {P : Type*} [Group P] [Finite P] {n : ℕ} (hn : 4 ≤ n)
    (a b : P) (ha_ord : orderOf a = 2 ^ (n - 1)) (hb_not : b ∉ Subgroup.zpowers a)
    (hb_conj : b * a * b⁻¹ = a ^ (2 ^ (n - 2) - 1)) (hb2 : b ^ 2 = 1) (hcard : Nat.card P = 2 ^ n) :
    Nonempty (P ≃* SemidihedralGroup n hn) := by
  set m : ℕ := 2 ^ (n - 1)
  have hm_pos : 0 < m := by positivity
  have : NeZero m := ⟨hm_pos.ne'⟩
  have h2m : 2 * m = 2 ^ n := by
    dsimp [m]; have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ, mul_comm]
  have ha_pow_m : a ^ m = 1 := ha_ord ▸ pow_orderOf_eq_one a
  have ha_add : ∀ i j : ZMod m, a ^ (i + j).val = a ^ i.val * a ^ j.val := fun i j => by
    rw [ZMod.val_add, ← pow_add]
    have hmod := Nat.div_add_mod (i.val + j.val) m
    conv_rhs => rw [← hmod, pow_add, pow_mul, ha_pow_m, one_pow, one_mul]
  have ha_neg : ∀ i : ZMod m, a ^ (-i).val = (a ^ i.val)⁻¹ := fun i => by
    apply eq_inv_of_mul_eq_one_left
    rw [← ha_add, neg_add_cancel, ZMod.val_zero, pow_zero]
  have ha_inj : ∀ i j : ZMod m, a ^ i.val = a ^ j.val → i = j := fun i j h => by
    have h1 : a ^ (i - j).val = 1 := by rw [sub_eq_add_neg, ha_add, ha_neg, h, mul_inv_cancel]
    have hdvd : orderOf a ∣ (i - j).val := orderOf_dvd_of_pow_eq_one h1
    rw [ha_ord] at hdvd
    exact sub_eq_zero.mp ((ZMod.val_eq_zero (i - j)).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (i - j))))
  have hsd_cast : (sdFactor n : ZMod m) = ((2 ^ (n - 2) - 1 : ℕ) : ZMod m) := by
    unfold sdFactor
    have hq1 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ _ (by decide)
    rw [Nat.cast_sub hq1, Nat.cast_one]
  have ha_pow_sd : ∀ i : ZMod m, b * a ^ i.val * b⁻¹ = a ^ (sdFactor n * i).val := fun i => by
    rw [← conj_pow, hb_conj, ← pow_mul]
    have hmod := Nat.div_add_mod ((2 ^ (n - 2) - 1) * i.val) m
    have hval : (sdFactor n * i).val = ((2 ^ (n - 2) - 1) * i.val) % m := by
      rw [hsd_cast]; conv_lhs => rw [← ZMod.natCast_zmod_val i]
      rw [← Nat.cast_mul, ZMod.val_natCast]
    rw [hval]
    conv_lhs => rw [← hmod, pow_add, pow_mul, ha_pow_m, one_pow, one_mul]
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by simpa [sq] using hb2)
  have hpow_b : ∀ k : ℕ, b ^ (k % 2) = b ^ k := fun k => by
    have hmod := Nat.div_add_mod k 2
    conv_rhs => rw [← hmod, pow_add, pow_mul, hb2, one_pow, one_mul]
  have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  let φ : SemidihedralGroup n hn →* P :=
    { toFun := fun x => a ^ (Multiplicative.toAdd x.left).val * b ^ (Multiplicative.toAdd x.right).val
      map_one' := by simp
      map_mul' := fun x y => by
        set ix := Multiplicative.toAdd x.left
        set iy := Multiplicative.toAdd y.left
        set jx := Multiplicative.toAdd x.right
        set jy := Multiplicative.toAdd y.right
        have hright : Multiplicative.toAdd (x * y).right = jx + jy := rfl
        have hleft : Multiplicative.toAdd (x * y).left =
            ix + if jx = 0 then iy else sdFactor n * iy := by
          change Multiplicative.toAdd (x.left * sdAction n hn x.right y.left) = _
          rw [toAdd_mul]; congr 1
          change Multiplicative.toAdd (((sdAuto n hn) ^ jx.val) y.left) = _
          rcases hz2 jx with hjx | hjx
          · rw [hjx]; simp [iy]
          · rw [hjx]
            have hne : (1 : ZMod 2) ≠ 0 := by decide
            simp only [hne, ↓reduceIte]
            change Multiplicative.toAdd (((sdAuto n hn) ^ (1 : ZMod 2).val) y.left) = sdFactor n * iy
            rw [ZMod.val_one 2, pow_one]; rfl
        rw [hleft, hright, ha_add]
        have hj_pow : b ^ (jx + jy).val = b ^ jx.val * b ^ jy.val := by
          rw [ZMod.val_add, hpow_b, pow_add]
        rw [hj_pow]
        rcases hz2 jx with hjx | hjx
        · rw [hjx]; simp [mul_assoc]
        · rw [hjx]
          have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
          have hne : (1 : ZMod 2) ≠ 0 := by decide
          simp only [hne, ↓reduceIte, h1, pow_one]
          have hconj : b * a ^ iy.val = a ^ (sdFactor n * iy).val * b := by
            rw [← ha_pow_sd iy, hb_inv]
            calc b * a ^ iy.val = b * a ^ iy.val * (b * b) := by rw [← sq, hb2, mul_one]
              _ = b * a ^ iy.val * b * b := by group
          calc a ^ ix.val * a ^ (sdFactor n * iy).val * (b * b ^ jy.val)
              = a ^ ix.val * (a ^ (sdFactor n * iy).val * b) * b ^ jy.val := by group
            _ = a ^ ix.val * (b * a ^ iy.val) * b ^ jy.val := by rw [← hconj]
            _ = (a ^ ix.val * b) * (a ^ iy.val * b ^ jy.val) := by group }
  have hφ_inj : Function.Injective φ := fun x y hxy => by
    set ix := Multiplicative.toAdd x.left
    set iy := Multiplicative.toAdd y.left
    set jx := Multiplicative.toAdd x.right
    set jy := Multiplicative.toAdd y.right
    have hj_eq : jx = jy := by
      rcases hz2 jx with hjx | hjx <;> rcases hz2 jy with hjy | hjy
      · rw [hjx, hjy]
      · exfalso; apply hb_not
        have hxy' : a ^ ix.val * b ^ jx.val = a ^ iy.val * b ^ jy.val := hxy
        rw [hjx, hjy, ZMod.val_zero, ZMod.val_one 2, pow_zero, pow_one, mul_one] at hxy'
        have : b = (a ^ iy.val)⁻¹ * a ^ ix.val := by rw [hxy']; group
        rw [this]; exact mul_mem (inv_mem (pow_mem (Subgroup.mem_zpowers a) _)) (pow_mem (Subgroup.mem_zpowers a) _)
      · exfalso; apply hb_not
        have hxy' : a ^ ix.val * b ^ jx.val = a ^ iy.val * b ^ jy.val := hxy
        rw [hjx, hjy, ZMod.val_zero, ZMod.val_one 2, pow_zero, pow_one, mul_one] at hxy'
        have : b = (a ^ ix.val)⁻¹ * a ^ iy.val := by rw [← hxy']; group
        rw [this]; exact mul_mem (inv_mem (pow_mem (Subgroup.mem_zpowers a) _)) (pow_mem (Subgroup.mem_zpowers a) _)
      · rw [hjx, hjy]
    have hi_eq : ix = iy := by
      change a ^ ix.val * b ^ jx.val = a ^ iy.val * b ^ jy.val at hxy
      rw [hj_eq] at hxy
      exact ha_inj ix iy (mul_right_cancel hxy)
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective hi_eq) (Multiplicative.toAdd.injective hj_eq)
  have hcard_sd : Nat.card (SemidihedralGroup n hn) = Nat.card P := by
    rw [hcard, ← h2m]
    let e : SemidihedralGroup n hn ≃ Multiplicative (ZMod m) × Multiplicative (ZMod 2) :=
      { toFun := fun x => (x.left, x.right)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simp [ZMod.card, mul_comm]
  exact ⟨(MulEquiv.ofBijective φ (bijective_of_injective_of_card_eq hφ_inj hcard_sd)).symm⟩

private lemma modEq_one_pow_sub_one_of_pow_prime_odd {q m r : ℕ} (hq : q.Prime) (hodd : q ≠ 2)
    (hm : 2 ≤ m) (hr : r ^ q ≡ 1 [MOD q ^ m]) : r ≡ 1 [MOD q ^ (m - 1)] := by
  have : Fact q.Prime := ⟨hq⟩
  have hr0 : r ≠ 0 := by
    intro h0; subst h0; rw [zero_pow hq.ne_zero] at hr
    have h1 := hr.of_dvd (dvd_pow_self q (by omega : m ≠ 0))
    have : q ∣ 1 := Nat.dvd_of_mod_eq_zero (by rw [Nat.ModEq, Nat.zero_mod] at h1; exact h1.symm)
    exact hq.not_dvd_one this
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hq_dvd : q ∣ r - 1 := by
    have hferm : (r : ZMod q) ^ q = (r : ZMod q) := ZMod.pow_card (r : ZMod q)
    have h1z : (r : ZMod q) ^ q = 1 := by
      rw [← Nat.cast_pow]
      have hmod := hr.of_dvd (dvd_pow_self q (by omega : m ≠ 0))
      simpa using (ZMod.natCast_eq_natCast_iff (r ^ q) 1 q).mpr hmod
    have hmod1 : r ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff r 1 q).mp (by simpa using hferm.symm.trans h1z)
    exact (Nat.modEq_iff_dvd' hr1).mp hmod1.symm
  set t := r - 1
  have hr_eq : r = 1 + t := by omega
  by_cases ht0 : t = 0
  · rw [hr_eq, ht0, add_zero]
  set v := t.factorization q
  have hv1 : 1 ≤ v := (hq.dvd_iff_one_le_factorization ht0).mp hq_dvd
  by_contra hnot
  have hv_lt : v < m - 1 := by
    by_contra hge; push Not at hge
    apply hnot
    have hdvd : q ^ (m - 1) ∣ t := (Nat.pow_dvd_pow q hge).trans (Nat.ordProj_dvd t q)
    rw [hr_eq]; exact ((Nat.modEq_iff_dvd' (by omega)).mpr (by simpa using hdvd)).symm
  have hqt_dvd : q ^ v ∣ t := Nat.ordProj_dvd t q
  have hrem_dvd : q ^ (v + 2) ∣ (1 + t) ^ q - 1 - q * t := by
    have hbin : (1 + t) ^ q = 1 + q * t + ∑ k ∈ Finset.Ico 2 (q + 1), t ^ k * q.choose k := by
      rw [add_comm 1 t, add_pow]
      have hq2 : 2 ≤ q := hq.two_le
      have hrange : Finset.range (q + 1) = {0, 1} ∪ Finset.Ico 2 (q + 1) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_union (by simp [Finset.disjoint_left])]
      simp [Nat.choose_zero_right, Nat.choose_one_right, mul_comm, add_assoc]
    have hsub : (1 + t) ^ q - 1 - q * t = ∑ k ∈ Finset.Ico 2 (q + 1), t ^ k * q.choose k := by
      rw [hbin]; omega
    rw [hsub]
    apply Finset.dvd_sum; intro k hk; rw [Finset.mem_Ico] at hk
    by_cases hkq : k = q
    · rw [hkq]
      have hpow : q ^ (v * q) ∣ t ^ q := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hqt_dvd q
      have hq3 : 3 ≤ q := by have := hq.two_le; omega
      exact ((Nat.pow_dvd_pow q (by nlinarith : v + 2 ≤ v * q)).trans hpow).trans (dvd_mul_right _ _)
    · have hch : q ∣ q.choose k := by
        have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ q)
        have hq_dvd_fac : q ∣ q.choose k * (k.factorial * (q - k).factorial) := by
          rw [← mul_assoc, hfac]
          exact hq.dvd_factorial.mpr (le_refl q)
        rcases hq.dvd_mul.mp hq_dvd_fac with h | h
        · exact h
        · exfalso
          rcases hq.dvd_mul.mp h with h1 | h2
          · exact absurd (hq.dvd_factorial.mp h1) (by omega)
          · exact absurd (hq.dvd_factorial.mp h2) (by omega)
      have hpow : q ^ (v * 2) ∣ t ^ k := by
        have h1 : q ^ (v * k) ∣ t ^ k := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hqt_dvd k
        exact (Nat.pow_dvd_pow q (by nlinarith : v * 2 ≤ v * k)).trans h1
      have hmul : q ^ (v * 2 + 1) ∣ t ^ k * q.choose k := by rw [pow_succ]; exact mul_dvd_mul hpow hch
      exact (Nat.pow_dvd_pow q (by omega : v + 2 ≤ v * 2 + 1)).trans hmul
  have hqm_dvd : q ^ (v + 2) ∣ (1 + t) ^ q - 1 := by
    have hmod := hr.of_dvd (Nat.pow_dvd_pow q (by omega : v + 2 ≤ m))
    rw [hr_eq] at hmod
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow q (1 + t) (by omega))).mp hmod.symm
  have hqt_le : q * t ≤ (1 + t) ^ q - 1 := by
    have hbin : 1 + q * t ≤ (1 + t) ^ q := by
      have h1 : (1 + t) ^ q = 1 + q * t + ∑ k ∈ Finset.Ico 2 (q + 1), t ^ k * q.choose k := by
        rw [add_comm 1 t, add_pow]
        have hq2 : 2 ≤ q := hq.two_le
        have hrange : Finset.range (q + 1) = {0, 1} ∪ Finset.Ico 2 (q + 1) := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_Ico]; omega
        rw [hrange, Finset.sum_union (by simp [Finset.disjoint_left])]
        simp [Nat.choose_zero_right, Nat.choose_one_right, mul_comm, add_assoc]
      omega
    omega
  have hqt_dvd2 : q ^ (v + 2) ∣ q * t := by
    have hadd : ((1 + t) ^ q - 1 - q * t) + q * t = (1 + t) ^ q - 1 := Nat.sub_add_cancel hqt_le
    exact (Nat.dvd_add_right hrem_dvd).mp (hadd.symm ▸ hqm_dvd)
  have ht_dvd2 : q ^ (v + 1) ∣ t := by
    rw [pow_succ'] at hqt_dvd2
    exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hqt_dvd2
  have hle_v := (hq.pow_dvd_iff_le_factorization ht0).mp ht_dvd2
  omega

/-- **Fundamental `p`-Group Dichotomy**: every finite noncyclic `q`-group `K` either contains an
elementary abelian subgroup `E ≃* C_q^2`, or has `q = 2` and is generalized quaternion `Q_{2^{m-1}}`
(`m ≥ 2`, order `2^{m+1} ≥ 8`). -/
theorem noncyclic_pgroup_contains_elem_sq_or_quaternion {K : Type*} [Group K] [Finite K]
    {q : ℕ} (hq : q.Prime) (hKq : IsPGroup q K) (hKnc : ¬ IsCyclic K) :
    (∃ E : Subgroup K, Nonempty (E ≃* Multiplicative (Fin 2 → ZMod q))) ∨
    (q = 2 ∧ ∃ m : ℕ, 2 ≤ m ∧ Nonempty (K ≃* QuaternionGroup (2 ^ (m - 1)))) := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hE : ∃ E : Subgroup K, Nonempty (E ≃* Multiplicative (Fin 2 → ZMod q))
  · exact Or.inl hE
  right
  -- Step 1: Unique subgroup of order `q` (`⟨z⟩` with `z ∈ Z(K)`).
  have hK_nt : Nontrivial K := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hKnc inferInstance
  have hZ_nt : Nontrivial (Subgroup.center K) := hKq.center_nontrivial
  have hZ_dvd : q ∣ Nat.card (Subgroup.center K) := by
    have hZp : IsPGroup q (Subgroup.center K) := hKq.of_injective (Subgroup.center K).subtype Subtype.val_injective
    rcases hZp.card_eq_or_dvd with h1 | hdvd
    · exfalso; exact not_subsingleton (Subgroup.center K) (Nat.card_eq_one_iff_unique.mp h1).1
    · exact hdvd
  obtain ⟨⟨z, hzZ⟩, hz_ord_sub⟩ := exists_prime_orderOf_dvd_card' q hZ_dvd
  have hz_ord : orderOf z = q :=
    (orderOf_injective (Subgroup.center K).subtype Subtype.val_injective ⟨z, hzZ⟩).trans hz_ord_sub
  have hUnique_q : ∀ y : K, orderOf y = q → y ∈ Subgroup.zpowers z := fun y hy_ord => by
    by_contra hy_not
    have hcomm : z * y = y * z := (Subgroup.mem_center_iff.mp hzZ y).symm
    have hdisj : Subgroup.zpowers z ⊓ Subgroup.zpowers y = ⊥ := by
      have hcard_z : Nat.card (Subgroup.zpowers z) = q := by rw [Nat.card_zpowers, hz_ord]
      have hdvd : Nat.card (Subgroup.zpowers z ⊓ Subgroup.zpowers y : Subgroup K) ∣ q :=
        hcard_z ▸ Subgroup.card_dvd_of_le inf_le_left
      rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq_eq
      · rw [eq_bot_iff]; intro x hx
        have : Subsingleton (Subgroup.zpowers z ⊓ Subgroup.zpowers y : Subgroup K) :=
          (Nat.card_eq_one_iff_unique.mp h1).1
        exact congr_arg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : (Subgroup.zpowers z ⊓ Subgroup.zpowers y : Subgroup K)) 1)
      · exfalso
        have hle : Subgroup.zpowers z ≤ Subgroup.zpowers y := by
          have heq : (Subgroup.zpowers z ⊓ Subgroup.zpowers y : Subgroup K) = Subgroup.zpowers z :=
            Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hq_eq, hcard_z])
          exact heq ▸ inf_le_right
        have hcard_y : Nat.card (Subgroup.zpowers y) = q := by rw [Nat.card_zpowers, hy_ord]
        have heq_zy : Subgroup.zpowers z = Subgroup.zpowers y :=
          Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_z, hcard_y])
        exact hy_not (heq_zy ▸ Subgroup.mem_zpowers y)
    have hz_pow : z ^ q = 1 := hz_ord ▸ pow_orderOf_eq_one z
    have hy_pow : y ^ q = 1 := hy_ord ▸ pow_orderOf_eq_one y
    have hpow_add_z : ∀ a b : ZMod q, z ^ (a + b).val = z ^ a.val * z ^ b.val := fun a b => by
      rw [ZMod.val_add, ← pow_add]
      have hmod := Nat.div_add_mod (a.val + b.val) q
      conv_rhs => rw [← hmod, pow_add, pow_mul, hz_pow, one_pow, one_mul]
    have hpow_add_y : ∀ a b : ZMod q, y ^ (a + b).val = y ^ a.val * y ^ b.val := fun a b => by
      rw [ZMod.val_add, ← pow_add]
      have hmod := Nat.div_add_mod (a.val + b.val) q
      conv_rhs => rw [← hmod, pow_add, pow_mul, hy_pow, one_pow, one_mul]
    let φ : Multiplicative (Fin 2 → ZMod q) →* K :=
      { toFun := fun v => z ^ (Multiplicative.toAdd v 0).val * y ^ (Multiplicative.toAdd v 1).val
        map_one' := by simp
        map_mul' := fun v w => by
          change z ^ (Multiplicative.toAdd v 0 + Multiplicative.toAdd w 0).val *
              y ^ (Multiplicative.toAdd v 1 + Multiplicative.toAdd w 1).val =
            (z ^ (Multiplicative.toAdd v 0).val * y ^ (Multiplicative.toAdd v 1).val) *
            (z ^ (Multiplicative.toAdd w 0).val * y ^ (Multiplicative.toAdd w 1).val)
          rw [hpow_add_z, hpow_add_y]
          set v0 := (Multiplicative.toAdd v 0).val
          set v1 := (Multiplicative.toAdd v 1).val
          set w0 := (Multiplicative.toAdd w 0).val
          set w1 := (Multiplicative.toAdd w 1).val
          have hcomm_p : y ^ v1 * z ^ w0 = z ^ w0 * y ^ v1 :=
            (Commute.pow_pow hcomm.symm _ _).eq
          calc (z ^ v0 * z ^ w0) * (y ^ v1 * y ^ w1)
              = z ^ v0 * (z ^ w0 * y ^ v1) * y ^ w1 := by group
            _ = z ^ v0 * (y ^ v1 * z ^ w0) * y ^ w1 := by rw [← hcomm_p]
            _ = (z ^ v0 * y ^ v1) * (z ^ w0 * y ^ w1) := by group }
    have hφ_inj : Function.Injective φ := fun v w hvw => by
      set v0 := (Multiplicative.toAdd v 0).val
      set v1 := (Multiplicative.toAdd v 1).val
      set w0 := (Multiplicative.toAdd w 0).val
      set w1 := (Multiplicative.toAdd w 1).val
      have h1 : (z ^ w0)⁻¹ * z ^ v0 = y ^ w1 * (y ^ v1)⁻¹ := by
        have hvw' : z ^ v0 * y ^ v1 = z ^ w0 * y ^ w1 := hvw
        calc (z ^ w0)⁻¹ * z ^ v0 = (z ^ w0)⁻¹ * (z ^ v0 * y ^ v1) * (y ^ v1)⁻¹ := by group
          _ = (z ^ w0)⁻¹ * (z ^ w0 * y ^ w1) * (y ^ v1)⁻¹ := by rw [hvw']
          _ = y ^ w1 * (y ^ v1)⁻¹ := by group
      have hz_mem : (z ^ w0)⁻¹ * z ^ v0 ∈ Subgroup.zpowers z :=
        mul_mem (inv_mem (pow_mem (Subgroup.mem_zpowers z) _)) (pow_mem (Subgroup.mem_zpowers z) _)
      have hy_mem : y ^ w1 * (y ^ v1)⁻¹ ∈ Subgroup.zpowers y :=
        mul_mem (pow_mem (Subgroup.mem_zpowers y) _) (inv_mem (pow_mem (Subgroup.mem_zpowers y) _))
      have hmem : (z ^ w0)⁻¹ * z ^ v0 ∈ Subgroup.zpowers z ⊓ Subgroup.zpowers y :=
        ⟨hz_mem, h1 ▸ hy_mem⟩
      rw [hdisj, Subgroup.mem_bot] at hmem
      have hz_eq : z ^ v0 = z ^ w0 := (inv_mul_eq_one.mp hmem).symm
      have hy_eq : y ^ v1 = y ^ w1 := (mul_inv_eq_one.mp (h1.symm.trans hmem)).symm
      have : NeZero q := ⟨hq.ne_zero⟩
      apply Multiplicative.toAdd.injective; ext i; fin_cases i
      · exact ZMod.val_injective q (by
          have hm := pow_eq_pow_iff_modEq.mp hz_eq
          rw [hz_ord, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm; exact hm)
      · exact ZMod.val_injective q (by
          have hm := pow_eq_pow_iff_modEq.mp hy_eq
          rw [hy_ord, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm; exact hm)
    exact hE ⟨φ.range, ⟨(MulEquiv.ofBijective φ.rangeRestrict ⟨fun a b h => hφ_inj (congr_arg Subtype.val h),
      φ.rangeRestrict_surjective⟩).symm⟩⟩
  -- Step 2: Every abelian subgroup `B ≤ K` is cyclic!
  have hAb_cyc : ∀ B : Subgroup K, IsMulCommutative B → IsCyclic B := fun B hBab => by
    have hBp : IsPGroup q B := hKq.of_injective B.subtype Subtype.val_injective
    let _ : Fintype B := Fintype.ofFinite B
    by_cases hB1 : Nat.card B = 1
    · have : Subsingleton B := (Nat.card_eq_one_iff_unique.mp hB1).1; infer_instance
    have hne : (Finset.univ : Finset B).Nonempty := ⟨1, Finset.mem_univ _⟩
    obtain ⟨g, _, hg_max⟩ := Finset.exists_max_image Finset.univ (fun x : B => orderOf x) hne
    have htop : Subgroup.zpowers g = ⊤ := by
      by_contra hne_top
      let S := Finset.univ.filter (fun x : B => x ∉ Subgroup.zpowers g)
      have hS_ne : S.Nonempty := by
        by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        apply hne_top; rw [eq_top_iff]; intro x _
        by_contra hx; have : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        rw [hEmp] at this; exact Finset.notMem_empty _ this
      obtain ⟨x, hxS, hx_min⟩ := Finset.exists_min_image S (fun y : B => orderOf y) hS_ne
      have hx_not : x ∉ Subgroup.zpowers g := (Finset.mem_filter.mp hxS).2
      have hx_ne1 : x ≠ 1 := fun h1 => hx_not (h1 ▸ Subgroup.one_mem _)
      obtain ⟨kx, hkx⟩ := hBp.exists_orderOf_eq_pow x
      have hkx_pos : 1 ≤ kx := by
        by_contra h0; push Not at h0; have : kx = 0 := by omega
        rw [this, pow_zero] at hkx; exact hx_ne1 (orderOf_eq_one_iff.mp hkx)
      have hxq_ord : orderOf (x ^ q) = q ^ (kx - 1) := by
        rw [orderOf_pow' x hq.ne_zero, hkx, Nat.gcd_eq_right (dvd_pow_self q (by omega : kx ≠ 0))]
        have : kx = (kx - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, Nat.mul_div_cancel _ hq.pos]
      have hxq_lt : orderOf (x ^ q) < orderOf x := by
        rw [hxq_ord, hkx]; exact Nat.pow_lt_pow_right hq.one_lt (by omega)
      have hxq_mem : x ^ q ∈ Subgroup.zpowers g := by
        by_contra hnot
        have := hx_min (x ^ q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩); omega
      obtain ⟨kg, hkg⟩ := hBp.exists_orderOf_eq_pow g
      have hkx_le_kg : kx ≤ kg := by
        have hle := hg_max x (Finset.mem_univ _); rw [hkx, hkg] at hle
        exact (Nat.pow_le_pow_iff_right hq.one_lt).mp hle
      obtain ⟨n, hn⟩ := hxq_mem
      have hn' : g ^ n = x ^ q := hn
      have hgn_ord : orderOf (g ^ n) = q ^ (kx - 1) := by rw [hn', hxq_ord]
      have hq_dvd_n : (q : ℤ) ∣ n := by
        by_contra hndvd
        have hcop : Nat.Coprime (q ^ kg) n.natAbs :=
          ((hq.coprime_iff_not_dvd.mpr fun hd => hndvd (Int.natCast_dvd.mpr hd)).pow_left kg)
        have hord_eq : orderOf (g ^ n) = q ^ kg := by rw [orderOf_zpow, hkg, hcop.gcd_eq_one, Nat.div_one]
        rw [hgn_ord] at hord_eq
        have : kx - 1 = kg := Nat.pow_right_injective hq.one_lt hord_eq; omega
      rcases hq_dvd_n with ⟨m, rfl⟩
      let w : B := x * (g ^ m)⁻¹
      have hw_not : w ∉ Subgroup.zpowers g := fun hw => hx_not (by
        have : x = w * g ^ m := by dsimp only [w]; group
        rw [this]; exact mul_mem hw (Subgroup.zpow_mem_zpowers g m))
      have hw_ne1 : w ≠ 1 := fun h1 => hw_not (h1 ▸ Subgroup.one_mem _)
      have hw_pow : w ^ q = 1 := by
        dsimp only [w]
        rw [Commute.mul_pow (hBab.is_comm.comm x _), inv_pow, ← zpow_natCast (g ^ m) q, ← zpow_mul,
          mul_comm m (q : ℤ), hn', mul_inv_cancel]
      have hw_ord : orderOf w = q := orderOf_eq_prime hw_pow hw_ne1
      have hw_ordK : orderOf w.1 = q := (orderOf_injective B.subtype Subtype.val_injective w).trans hw_ord
      have hw_in_z : w.1 ∈ Subgroup.zpowers z := hUnique_q w.1 hw_ordK
      let gz : B := g ^ (q ^ (kg - 1))
      have hgz_ord : orderOf gz = q := by
        dsimp only [gz]
        rw [orderOf_pow' g (pow_ne_zero _ hq.ne_zero), hkg, Nat.gcd_eq_right (Nat.pow_dvd_pow q (by omega : kg - 1 ≤ kg))]
        rw [show q ^ kg = q ^ (kg - 1) * q from by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
          Nat.mul_div_cancel_left _ (Nat.pow_pos hq.pos)]
      have hgz_ordK : orderOf gz.1 = q := (orderOf_injective B.subtype Subtype.val_injective gz).trans hgz_ord
      have hgz_in_z : gz.1 ∈ Subgroup.zpowers z := hUnique_q gz.1 hgz_ordK
      have hz_in_gz : z ∈ Subgroup.zpowers gz.1 := by
        have hle : Subgroup.zpowers gz.1 ≤ Subgroup.zpowers z := Subgroup.zpowers_le.mpr hgz_in_z
        have heq : Subgroup.zpowers gz.1 = Subgroup.zpowers z :=
          Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hz_ord, hgz_ordK])
        exact heq.symm ▸ Subgroup.mem_zpowers z
      obtain ⟨r, hr⟩ := hw_in_z; obtain ⟨s, hs⟩ := hz_in_gz
      have hw_in_g : w ∈ Subgroup.zpowers g := by
        refine ⟨(q ^ (kg - 1) : ℕ) * s * r, ?_⟩
        apply Subtype.ext
        rw [← hr, ← hs]
        change (g ^ ((q ^ (kg - 1) : ℕ) * s * r)).1 = (gz.1 ^ s) ^ r
        rw [mul_assoc, zpow_mul, zpow_natCast]; simp [gz, zpow_mul]
      exact hw_not hw_in_g
    exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, htop⟩
  -- Step 3: Pick a maximal normal abelian subgroup `A ◁ K`; `A` is cyclic and `C_K(A) = A`!
  let _ : Fintype (Subgroup K) := Fintype.ofFinite (Subgroup K)
  let AbNorm := Finset.univ.filter (fun A : Subgroup K => A.Normal ∧ IsMulCommutative A)
  have hAbNorm_ne : AbNorm.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, inferInstance⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image AbNorm (fun A => Nat.card A) hAbNorm_ne
  obtain ⟨hA_norm, hA_ab⟩ := (Finset.mem_filter.mp hA_mem).2
  have hA_cyc : IsCyclic A := hAb_cyc A hA_ab
  have hCA_eq : Subgroup.centralizer (A : Set K) = A := by
    apply le_antisymm _ (fun a ha b hb => congr_arg Subtype.val (hA_ab.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩))
    by_contra hnot
    let C := Subgroup.centralizer (A : Set K)
    have hA_lt_C : A < C := lt_of_le_of_ne (fun a ha b hb => congr_arg Subtype.val (hA_ab.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩))
      (fun h => hnot (le_of_eq h.symm))
    have hC_norm : C.Normal := Subgroup.normalizer_eq_top_iff.mp (by
      rw [eq_top_iff]; intro k _; rw [Subgroup.mem_normalizer_iff]; intro c
      have hiff : ∀ g : K, g ∈ C ↔ ∀ a ∈ A, a * g = g * a := fun g => Subgroup.mem_centralizer_iff
      rw [hiff, hiff]; constructor
      · intro hc a ha
        have h1 := hc (k⁻¹ * a * k) (hA_norm.conj_mem' a ha k)
        calc a * (k * c * k⁻¹) = k * ((k⁻¹ * a * k) * c) * k⁻¹ := by group
          _ = k * (c * (k⁻¹ * a * k)) * k⁻¹ := by rw [h1]
          _ = (k * c * k⁻¹) * a := by group
      · intro hc a ha
        have h1 := hc (k * a * k⁻¹) (hA_norm.conj_mem a ha k)
        calc a * c = k⁻¹ * ((k * a * k⁻¹) * (k * c * k⁻¹)) * k := by group
          _ = k⁻¹ * ((k * c * k⁻¹) * (k * a * k⁻¹)) * k := by rw [h1]
          _ = c * a := by group)
    let CA : Subgroup (K ⧸ A) := C.map (QuotientGroup.mk' A)
    have hCA_norm : CA.Normal := Subgroup.Normal.map hC_norm _ (QuotientGroup.mk'_surjective A)
    have hCA_ne : CA ≠ ⊥ := fun hbot => by
      apply hA_lt_C.ne; apply le_antisymm hA_lt_C.le
      intro c hc; have h1 : (QuotientGroup.mk c : K ⧸ A) ∈ CA := ⟨c, hc, rfl⟩
      rw [hbot, Subgroup.mem_bot] at h1; exact (QuotientGroup.eq_one_iff c).mp h1
    have hQA_p : IsPGroup q (K ⧸ A) := hKq.to_quotient A
    have hCAZ_ne : CA ⊓ Subgroup.center (K ⧸ A) ≠ ⊥ := by
      have hnt : Nontrivial CA := (Subgroup.nontrivial_iff_ne_bot _).mpr hCA_ne
      let act : MulAction (K ⧸ A) CA :=
        { smul := fun g y => ⟨g * y.1 * g⁻¹, hCA_norm.conj_mem y.1 y.2 g⟩
          one_smul := fun y => Subtype.ext (by change (1 : K ⧸ A) * y.1 * (1 : K ⧸ A)⁻¹ = y.1; simp)
          mul_smul := fun g₁ g₂ y => Subtype.ext (by
            change (g₁ * g₂) * y.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * y.1 * g₂⁻¹) * g₁⁻¹; group) }
      let : MulAction (K ⧸ A) CA := act
      have hmod := hQA_p.card_modEq_card_fixedPoints CA
      have hCA_dvd : q ∣ Nat.card CA := by
        rcases (hQA_p.of_injective CA.subtype Subtype.val_injective).card_eq_or_dvd with h1 | hd
        · exfalso; exact not_subsingleton CA (Nat.card_eq_one_iff_unique.mp h1).1
        · exact hd
      have hfix_dvd : q ∣ Nat.card (MulAction.fixedPoints (K ⧸ A) CA) :=
        Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hCA_dvd))
      have h1_fix : (1 : CA) ∈ MulAction.fixedPoints (K ⧸ A) CA := fun g =>
        Subtype.ext (by change g * (1 : K ⧸ A) * g⁻¹ = 1; simp)
      have hfix_pos : 0 < Nat.card (MulAction.fixedPoints (K ⧸ A) CA) :=
        Nat.card_pos_iff.mpr ⟨⟨1, h1_fix⟩, inferInstance⟩
      have hfix_ge : 2 ≤ Nat.card (MulAction.fixedPoints (K ⧸ A) CA) :=
        hq.two_le.trans (Nat.le_of_dvd hfix_pos hfix_dvd)
      have : Nontrivial (MulAction.fixedPoints (K ⧸ A) CA) :=
        Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨⟨⟨y, hyCA⟩, hyFix⟩, hy_ne⟩ := exists_ne (⟨1, h1_fix⟩ : MulAction.fixedPoints (K ⧸ A) CA)
      intro hbot
      have hyZ : y ∈ Subgroup.center (K ⧸ A) := Subgroup.mem_center_iff.mpr fun g => by
        have h1 : g * y * g⁻¹ = y := congr_arg Subtype.val (hyFix g)
        calc g * y = (g * y * g⁻¹) * g := by group
          _ = y * g := by rw [h1]
      have hy1 : y = 1 := by
        have : y ∈ CA ⊓ Subgroup.center (K ⧸ A) := ⟨hyCA, hyZ⟩
        rwa [hbot, Subgroup.mem_bot] at this
      exact hy_ne (Subtype.ext (Subtype.ext hy1))
    have hCAZ_dvd : q ∣ Nat.card (CA ⊓ Subgroup.center (K ⧸ A) : Subgroup (K ⧸ A)) := by
      rcases (hQA_p.of_injective (CA ⊓ Subgroup.center (K ⧸ A) : Subgroup (K ⧸ A)).subtype Subtype.val_injective).card_eq_or_dvd with h1 | hd
      · exfalso; apply hCAZ_ne; rw [eq_bot_iff]; intro y hy
        exact congr_arg Subtype.val ((Nat.card_eq_one_iff_unique.mp h1).1.elim (⟨y, hy⟩ : (CA ⊓ Subgroup.center (K ⧸ A) : Subgroup (K ⧸ A))) 1)
      · exact hd
    obtain ⟨⟨xbar, hxbar⟩, hxbar_ord⟩ := exists_prime_orderOf_dvd_card' q hCAZ_dvd
    rcases hxbar.1 with ⟨x, hxC, hx_mk⟩
    have hx_notA : x ∉ A := fun hxA => by
      have h1 : xbar = 1 := by rw [← hx_mk]; exact (QuotientGroup.eq_one_iff x).mpr hxA
      have hord : orderOf (⟨xbar, hxbar⟩ : (CA ⊓ Subgroup.center (K ⧸ A) : Subgroup (K ⧸ A))) = 1 := by
        rw [show (⟨xbar, hxbar⟩ : (CA ⊓ Subgroup.center (K ⧸ A) : Subgroup (K ⧸ A))) = 1 from Subtype.ext h1, orderOf_one]
      rw [hxbar_ord] at hord; exact hq.ne_one hord
    let B : Subgroup K := A ⊔ Subgroup.zpowers x
    have hB_ab : IsMulCommutative B := by
      have hcomm_Ax : ∀ a ∈ A, a * x = x * a := fun a ha => Subgroup.mem_centralizer_iff.mp hxC a ha
      have hB_le : B ≤ Subgroup.centralizer (B : Set K) := by
        rw [sup_le_iff]; constructor
        · intro a ha b hb
          have hle_c : B ≤ Subgroup.centralizer ({a} : Set K) := sup_le
            (fun a' ha' => Subgroup.mem_centralizer_iff.mpr fun y hy => by
              rw [Set.mem_singleton_iff] at hy; rw [hy]; exact congr_arg Subtype.val (hA_ab.is_comm.comm ⟨a, ha⟩ ⟨a', ha'⟩))
            (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_iff.mpr fun y hy => by
              rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hcomm_Ax a ha))
          exact (Subgroup.mem_centralizer_iff.mp (hle_c hb) a rfl).symm
        · rw [Subgroup.zpowers_le]; intro b hb
          have hle_c : B ≤ Subgroup.centralizer ({x} : Set K) := sup_le
            (fun a ha => Subgroup.mem_centralizer_iff.mpr fun y hy => by
              rw [Set.mem_singleton_iff] at hy; rw [hy]; exact (hcomm_Ax a ha).symm)
            (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_iff.mpr fun y hy => by
              rw [Set.mem_singleton_iff] at hy; rw [hy]))
          exact (Subgroup.mem_centralizer_iff.mp (hle_c hb) x rfl).symm
      exact ⟨⟨fun u v => Subtype.ext (hB_le v.2 u.1 u.2)⟩⟩
    have hB_norm : B.Normal := ⟨fun b hb g => by
      have hB_eq : B = (Subgroup.zpowers xbar).comap (QuotientGroup.mk' A) := by
        apply le_antisymm
        · refine sup_le (fun a ha => ?_) (Subgroup.zpowers_le.mpr ⟨1, by
            change xbar ^ (1 : ℤ) = (QuotientGroup.mk' A) x; rw [zpow_one, hx_mk]⟩)
          change (QuotientGroup.mk' A) a ∈ Subgroup.zpowers xbar
          rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff a).mpr ha]; exact Subgroup.one_mem _
        · intro y hy; rcases hy with ⟨k, hk⟩
          have hdiff : y * (x ^ k)⁻¹ ∈ A := (QuotientGroup.eq_one_iff _).mp (by
            change (QuotientGroup.mk' A) (y * (x ^ k)⁻¹) = 1
            rw [map_mul, map_inv, map_zpow, ← hk, ← hx_mk]; simp)
          have : y = (y * (x ^ k)⁻¹) * x ^ k := by group
          rw [this]; exact mul_mem (Subgroup.mem_sup_left hdiff) (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers x k))
      rw [hB_eq] at hb ⊢
      change (QuotientGroup.mk' A) (g * b * g⁻¹) ∈ Subgroup.zpowers xbar
      rcases hb with ⟨k, hk⟩; refine ⟨k, ?_⟩
      rw [map_mul, map_mul, map_inv, ← hk]
      have hcomm_z : (QuotientGroup.mk' A) g * xbar ^ k = xbar ^ k * (QuotientGroup.mk' A) g :=
        (Commute.zpow_right (Subgroup.mem_center_iff.mp hxbar.2 ((QuotientGroup.mk' A) g)) k).eq
      rw [hcomm_z]; group⟩
    have hle_max := hA_max B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_norm, hB_ab⟩)
    have hA_eq_B : A = B := Subgroup.eq_of_le_of_card_ge le_sup_left hle_max
    exact hx_notA (hA_eq_B ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
  -- Step 4: Analyze ANY `ybar ∈ K ⧸ A` of order `q`!
  have hA_cyc' : IsCyclic A := hA_cyc
  obtain ⟨a, ha_gen⟩ := hA_cyc
  have ha_top : Subgroup.zpowers a = ⊤ := eq_top_iff.mpr fun x _ => ha_gen x
  obtain ⟨m, hm_card⟩ := (hKq.of_injective A.subtype Subtype.val_injective).exists_card_eq
  have ha_ord : orderOf a = q ^ m := by
    rw [← Nat.card_zpowers, ha_top, Nat.card_congr Subgroup.topEquiv.toEquiv, hm_card]
  have ha_ordK : orderOf a.1 = q ^ m :=
    (orderOf_injective A.subtype Subtype.val_injective a).trans ha_ord
  have hqm_pos : 0 < q ^ m := Nat.pow_pos hq.pos
  have : NeZero (q ^ m) := ⟨hqm_pos.ne'⟩
  have hA_ne_top : A ≠ ⊤ := fun htop => hKnc (Subgroup.topEquiv.isCyclic.mp (htop ▸ hA_cyc'))
  have hQA_p : IsPGroup q (K ⧸ A) := hKq.to_quotient A
  have hQA_dvd : q ∣ Nat.card (K ⧸ A) := by
    rcases hQA_p.card_eq_or_dvd with h1 | hd
    · exfalso; exact hA_ne_top (Subgroup.index_eq_one.mp (by rw [Subgroup.index_eq_card]; exact h1))
    · exact hd
  have hAnalyze : ∀ y : K, orderOf (QuotientGroup.mk y : K ⧸ A) = q →
      q = 2 ∧ 2 ≤ m ∧ y * a.1 * y⁻¹ = a.1⁻¹ ∧ y ^ 2 = a.1 ^ (2 ^ (m - 1)) := fun y hybar_ord => by
    have hy_notA : y ∉ A := fun hyA => by
      have : (QuotientGroup.mk y : K ⧸ A) = 1 := (QuotientGroup.eq_one_iff y).mpr hyA
      rw [this, orderOf_one] at hybar_ord; exact hq.ne_one hybar_ord.symm
    have hyq_in_A : y ^ q ∈ A := (QuotientGroup.eq_one_iff _).mp (by
      change (QuotientGroup.mk y : K ⧸ A) ^ q = 1
      rw [← hybar_ord, pow_orderOf_eq_one])
    have hy_nontriv : y * a.1 * y⁻¹ ≠ a.1 := fun hfix => by
      have hyC : y ∈ Subgroup.centralizer (A : Set K) := Subgroup.mem_centralizer_iff.mpr fun x hx => by
        obtain ⟨k, hk⟩ := ha_gen ⟨x, hx⟩
        have hx_eq : x = a.1 ^ k := by have := congr_arg Subtype.val hk.symm; simpa using this
        rw [hx_eq]
        have hcomm : a.1 * y = y * a.1 := by calc a.1 * y = (y * a.1 * y⁻¹) * y := by rw [hfix]
          _ = y * a.1 := by group
        exact (Commute.zpow_left hcomm k).eq
      rw [hCA_eq] at hyC; exact hy_notA hyC
    obtain ⟨rZ, hrZ⟩ := ha_gen ⟨y * a.1 * y⁻¹, hA_norm.conj_mem a.1 a.2 y⟩
    let r : ℕ := (rZ : ZMod (q ^ m)).val
    have hr_eq : y * a.1 * y⁻¹ = a.1 ^ r := by
      have h1 : a.1 ^ rZ = y * a.1 * y⁻¹ := by have := congr_arg Subtype.val hrZ; simpa using this
      rw [← h1]
      have hmod : (r : ℤ) ≡ rZ [ZMOD (q ^ m : ℕ)] := by rw [← ZMod.intCast_eq_intCast_iff]; simp [r]
      rw [← ha_ordK] at hmod
      exact (zpow_eq_zpow_iff_modEq.mpr hmod).symm.trans (zpow_natCast a.1 r)
    have hr_pow_q : r ^ q ≡ 1 [MOD q ^ m] := by
      have hconj_pow : ∀ k : ℕ, y ^ k * a.1 * (y ^ k)⁻¹ = a.1 ^ (r ^ k) := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          calc y ^ (k + 1) * a.1 * (y ^ (k + 1))⁻¹
              = y * (y ^ k * a.1 * (y ^ k)⁻¹) * y⁻¹ := by rw [pow_succ']; group
            _ = y * a.1 ^ (r ^ k) * y⁻¹ := by rw [ih]
            _ = (y * a.1 * y⁻¹) ^ (r ^ k) := (conj_pow ..).symm
            _ = a.1 ^ (r ^ (k + 1)) := by rw [hr_eq, ← pow_mul, pow_succ']
      have hq_conj := hconj_pow q
      have hyq_comm : y ^ q * a.1 * (y ^ q)⁻¹ = a.1 := by
        have hc : (y ^ q) * a.1 = a.1 * (y ^ q) :=
          congr_arg Subtype.val (hA_ab.is_comm.comm ⟨y ^ q, hyq_in_A⟩ a)
        rw [hc]; group
      rw [hyq_comm] at hq_conj
      have hmod := pow_eq_pow_iff_modEq.mp (hq_conj.symm.trans (pow_one a.1).symm)
      rwa [ha_ordK] at hmod
    have hr_ne1 : ¬ r ≡ 1 [MOD q ^ m] := fun hmod => by
      apply hy_nontriv; rw [hr_eq]
      have h1 : a.1 ^ r = a.1 ^ 1 := pow_eq_pow_iff_modEq.mpr (ha_ordK ▸ hmod)
      simpa using h1
    have hm2 : 2 ≤ m := by
      by_contra hlt; push Not at hlt; have hm_le1 : m ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le1 with rfl | rfl
      · rw [pow_zero] at ha_ordK; exact hy_nontriv (by rw [orderOf_eq_one_iff.mp ha_ordK]; simp)
      · rw [pow_one] at hr_pow_q hr_ne1
        have hferm : (r : ZMod q) ^ q = (r : ZMod q) := ZMod.pow_card (r : ZMod q)
        have h1 : (r : ZMod q) ^ q = 1 := by
          rw [← Nat.cast_pow]; simpa using (ZMod.natCast_eq_natCast_iff (r ^ q) 1 q).mpr hr_pow_q
        exact hr_ne1 ((ZMod.natCast_eq_natCast_iff r 1 q).mp (by simpa using hferm.symm.trans h1))
    obtain ⟨tZ, htZ⟩ := ha_gen ⟨y ^ q, hyq_in_A⟩
    let t : ℕ := (tZ : ZMod (q ^ m)).val
    have ht_eq : y ^ q = a.1 ^ t := by
      have h1 : a.1 ^ tZ = y ^ q := by have := congr_arg Subtype.val htZ; simpa using this
      rw [← h1]
      have hmod : (t : ℤ) ≡ tZ [ZMOD (q ^ m : ℕ)] := by rw [← ZMod.intCast_eq_intCast_iff]; simp [t]
      rw [← ha_ordK] at hmod
      exact (zpow_eq_zpow_iff_modEq.mpr hmod).symm.trans (zpow_natCast a.1 t)
    have ht_fix : t * r ≡ t [MOD q ^ m] := by
      have h1 : y * y ^ q * y⁻¹ = y ^ q := by
        calc y * y ^ q * y⁻¹ = y ^ (q + 1) * y⁻¹ := by rw [pow_succ']
          _ = y ^ q := by rw [pow_succ]; group
      have h2 : y * a.1 ^ t * y⁻¹ = a.1 ^ (t * r) := by
        calc y * a.1 ^ t * y⁻¹ = (y * a.1 * y⁻¹) ^ t := (conj_pow ..).symm
          _ = (a.1 ^ r) ^ t := by rw [hr_eq]
          _ = a.1 ^ (t * r) := by rw [← pow_mul, mul_comm]
      rw [ht_eq, h2] at h1
      have hmod := pow_eq_pow_iff_modEq.mp h1; rwa [ha_ordK] at hmod
    have hz_in_A : z ∈ A := by
      let az : A := a ^ (q ^ (m - 1))
      have haz_ord : orderOf az.1 = q := by
        rw [Subgroup.coe_pow, orderOf_pow' a.1 (pow_ne_zero _ hq.ne_zero), ha_ordK,
          Nat.gcd_eq_right (Nat.pow_dvd_pow q (by omega : m - 1 ≤ m))]
        rw [show q ^ m = q ^ (m - 1) * q from by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
          Nat.mul_div_cancel_left _ (Nat.pow_pos hq.pos)]
      have heq : Subgroup.zpowers az.1 = Subgroup.zpowers z :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (hUnique_q az.1 haz_ord))
          (by rw [Nat.card_zpowers, Nat.card_zpowers, haz_ord, hz_ord])
      exact (Subgroup.zpowers_le.mpr az.2) (heq.symm ▸ Subgroup.mem_zpowers z)
    have hNo_q_outside : ∀ w : K, w ∉ A → w ^ q ≠ 1 := fun w hw hpow => by
      have hw_ne1 : w ≠ 1 := fun h1 => hw (h1 ▸ A.one_mem)
      exact hw ((Subgroup.zpowers_le.mpr hz_in_A) (hUnique_q w (orderOf_eq_prime hpow hw_ne1)))
    have hay_pow : ∀ (u k : ℕ), (a.1 ^ u * y) ^ k = a.1 ^ (u * ∑ j ∈ Finset.range k, r ^ j) * y ^ k := by
      intro u k
      have hcomm_ya : ∀ n : ℕ, y * a.1 ^ n = a.1 ^ (n * r) * y := fun n => by
        calc y * a.1 ^ n = (y * a.1 ^ n * y⁻¹) * y := by group
          _ = (y * a.1 * y⁻¹) ^ n * y := by rw [conj_pow]
          _ = a.1 ^ (n * r) * y := by rw [hr_eq, ← pow_mul, mul_comm]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ih, Finset.sum_range_succ', pow_zero, mul_add, mul_one, pow_add, pow_succ']
        have hsum_r : ∑ j ∈ Finset.range k, r ^ (j + 1) = (∑ j ∈ Finset.range k, r ^ j) * r := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => pow_succ r j
        rw [hsum_r, ← mul_assoc u]
        have hcomm_a : a.1 ^ u * a.1 ^ (u * (∑ j ∈ Finset.range k, r ^ j) * r) =
            a.1 ^ (u * (∑ j ∈ Finset.range k, r ^ j) * r) * a.1 ^ u := (Commute.pow_pow rfl _ _).eq
        calc (a.1 ^ u * y) * (a.1 ^ (u * ∑ j ∈ Finset.range k, r ^ j) * y ^ k)
            = a.1 ^ u * (y * a.1 ^ (u * ∑ j ∈ Finset.range k, r ^ j)) * y ^ k := by group
          _ = a.1 ^ u * (a.1 ^ (u * (∑ j ∈ Finset.range k, r ^ j) * r) * y) * y ^ k := by rw [hcomm_ya]
          _ = (a.1 ^ u * a.1 ^ (u * (∑ j ∈ Finset.range k, r ^ j) * r)) * (y * y ^ k) := by group
          _ = a.1 ^ (u * (∑ j ∈ Finset.range k, r ^ j) * r) * a.1 ^ u * (y * y ^ k) := by rw [hcomm_a]
    -- Rule out odd `q`!
    have hq2 : q = 2 := by
      by_contra hodd
      have hmod1 : r ≡ 1 [MOD q ^ (m - 1)] := modEq_one_pow_sub_one_of_pow_prime_odd hq hodd hm2 hr_pow_q
      have hqm1_pos : 0 < q ^ (m - 1) := Nat.pow_pos hq.pos
      have hr_ge1 : 1 ≤ r := by
        by_contra h0; push Not at h0; have : r = 0 := by omega
        rw [this, zero_pow hq.ne_zero] at hr_pow_q
        have h1 := hr_pow_q.of_dvd (dvd_pow_self q (by omega : m ≠ 0))
        exact hq.not_dvd_one (Nat.dvd_of_mod_eq_zero (by rw [Nat.ModEq, Nat.zero_mod] at h1; exact h1.symm))
      obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hr_ge1).mp hmod1.symm
      have hr_c : r = 1 + c * q ^ (m - 1) := by rw [mul_comm] at hc; omega
      have hq_ndvd_c : ¬ q ∣ c := fun ⟨c', hc'⟩ => hr_ne1 (by
        rw [hr_c, hc']
        have h1 : q * c' * q ^ (m - 1) = c' * q ^ m := by
          have hm_eq : m = (m - 1) + 1 := by omega
          conv_rhs => rw [hm_eq, pow_succ]
          ring
        rw [h1]
        exact ((Nat.modEq_iff_dvd' (by omega)).mpr ⟨c', by rw [Nat.add_sub_cancel_left, mul_comm]⟩).symm)
      have hq_dvd_t : q ∣ t := by
        have h1 : q ^ m ∣ t * r - t := (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_right t (by omega))).mp ht_fix.symm
        have h2 : t * r - t = t * c * q ^ (m - 1) := by rw [hr_c, mul_add, mul_one, Nat.add_sub_cancel_left]; ring
        rw [h2] at h1
        have hm_eq : m = (m - 1) + 1 := by omega
        have h3 : q * q ^ (m - 1) ∣ (t * c) * q ^ (m - 1) := by
          rw [mul_comm q, ← pow_succ, ← hm_eq]; exact h1
        have h4 : q ∣ t * c := (Nat.mul_dvd_mul_iff_right hqm1_pos).mp h3
        exact (hq.dvd_mul.mp h4).resolve_right hq_ndvd_c
      rcases hq_dvd_t with ⟨s, hs⟩
      have hsum_mod : ∑ j ∈ Finset.range q, r ^ j ≡ q [MOD q ^ m] := by
        have hpow_j : ∀ j : ℕ, r ^ j ≡ 1 + j * c * q ^ (m - 1) [MOD q ^ m] := fun j => by
          induction j with
          | zero => simp [Nat.ModEq]
          | succ j ih =>
            rw [pow_succ]
            have h1 := ih.mul_right r
            refine h1.trans ?_
            rw [hr_c]
            have hqm_dvd_sq : q ^ m ∣ (q ^ (m - 1)) * (q ^ (m - 1)) := by
              rw [← pow_add]; exact Nat.pow_dvd_pow q (by omega)
            have hexp : (1 + j * c * q ^ (m - 1)) * (1 + c * q ^ (m - 1)) =
                (1 + (j + 1) * c * q ^ (m - 1)) + j * c * c * (q ^ (m - 1) * q ^ (m - 1)) := by ring
            rw [hexp]
            have hzero : j * c * c * (q ^ (m - 1) * q ^ (m - 1)) ≡ 0 [MOD q ^ m] :=
              Nat.modEq_zero_iff_dvd.mpr (hqm_dvd_sq.trans (dvd_mul_left _ _))
            simpa using Nat.ModEq.add_left (1 + (j + 1) * c * q ^ (m - 1)) hzero
        have hsum_eq : (∑ j ∈ Finset.range q, r ^ j : ℕ) ≡ ∑ j ∈ Finset.range q, (1 + j * c * q ^ (m - 1)) [MOD q ^ m] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          push_cast
          exact Finset.sum_congr rfl fun j _ => by
            have := (ZMod.natCast_eq_natCast_iff (r ^ j) (1 + j * c * q ^ (m - 1)) (q ^ m)).mpr (hpow_j j)
            push_cast at this ⊢; exact this
        refine hsum_eq.trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        have hfact : ∑ j ∈ Finset.range q, j * c * q ^ (m - 1) = (∑ j ∈ Finset.range q, j) * (c * q ^ (m - 1)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [hfact, Finset.sum_range_id]
        have hq_dvd_tri : q ∣ q * (q - 1) / 2 := by
          have h2_dvd : 2 ∣ q - 1 := by
            rcases hq.eq_two_or_odd with rfl | hodd'
            · exact absurd rfl hodd
            · omega
          rcases h2_dvd with ⟨d, hd⟩
          rw [hd, show q * (2 * d) = 2 * (q * d) by ring, Nat.mul_div_cancel_left _ (by decide)]
          exact dvd_mul_right q d
        have hzero : (q * (q - 1) / 2) * (c * q ^ (m - 1)) ≡ 0 [MOD q ^ m] := by
          rw [Nat.modEq_zero_iff_dvd]
          rcases hq_dvd_tri with ⟨k, hk⟩
          rw [hk]
          have h1 : (q * k) * (c * q ^ (m - 1)) = (k * c) * q ^ m := by
            rw [show q ^ m = q ^ (m - 1) * q from by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]; ring
          rw [h1]; exact dvd_mul_left _ _
        simpa using Nat.ModEq.add_left q hzero
      -- Set `u := q^m - (s % q^m)` so `u * q + t ≡ 0 [MOD q^m]`!
      let u : ℕ := q ^ m - (s % q ^ m)
      have hpow1 : (a.1 ^ u * y) ^ q = 1 := by
        rw [hay_pow u q, ht_eq, ← pow_add]
        have hmod0 : u * (∑ j ∈ Finset.range q, r ^ j) + t ≡ 0 [MOD q ^ m] := by
          have h1 : u * (∑ j ∈ Finset.range q, r ^ j) + t ≡ u * q + q * s [MOD q ^ m] := by
            rw [hs]; exact (hsum_mod.mul_left u).add_right (q * s)
          refine h1.trans ?_
          rw [← ZMod.natCast_eq_natCast_iff]
          have hu_cast : (u : ZMod (q ^ m)) = -(s : ZMod (q ^ m)) := by
            dsimp only [u]
            have hle : s % q ^ m ≤ q ^ m := le_of_lt (Nat.mod_lt s hqm_pos)
            rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
          push_cast; rw [hu_cast]; ring
        have h1 : a.1 ^ (u * (∑ j ∈ Finset.range q, r ^ j) + t) = a.1 ^ 0 :=
          pow_eq_pow_iff_modEq.mpr (ha_ordK ▸ hmod0)
        simpa using h1
      have hnotA : a.1 ^ u * y ∉ A := fun hmem => hy_notA (by
        have : y = (a.1 ^ u)⁻¹ * (a.1 ^ u * y) := by group
        rw [this]; exact mul_mem (inv_mem (pow_mem a.2 u)) hmem)
      exact hNo_q_outside _ hnotA hpow1
    -- Now `q = 2`!
    subst hq2
    -- `r^2 ≡ 1 [MOD 2^m]` forces `r ≡ 2^m - 1 [MOD 2^m]` (rule out `1 + 2^{m-1}` and `2^{m-1} - 1` for `m ≥ 3`)!
    have hr_cases : r ≡ 2 ^ m - 1 [MOD 2 ^ m] ∨
        (3 ≤ m ∧ (r ≡ 1 + 2 ^ (m - 1) [MOD 2 ^ m] ∨ r ≡ 2 ^ (m - 1) - 1 [MOD 2 ^ m])) := by
      have hmodZ : ((r : ZMod (2 ^ m)) - 1) * ((r : ZMod (2 ^ m)) + 1) = 0 := by
        have h1 : (r : ZMod (2 ^ m)) ^ 2 = 1 := by
          rw [← Nat.cast_pow]; simpa using (ZMod.natCast_eq_natCast_iff (r ^ 2) 1 (2 ^ m)).mpr hr_pow_q
        linear_combination h1
      -- Work in `ℕ`: `r % 2^m` is odd and `2^m ∣ (r' - 1)(r' + 1)`!
      set r' := r % 2 ^ m
      have hr'_mod : r ≡ r' [MOD 2 ^ m] := (Nat.mod_modEq r (2 ^ m)).symm
      have hr'_lt : r' < 2 ^ m := Nat.mod_lt r hqm_pos
      have hr'_odd : r' % 2 = 1 := by
        have h1 : r' ^ 2 ≡ 1 [MOD 2] := (hr'_mod.symm.pow 2 |>.trans hr_pow_q).of_dvd (dvd_pow_self 2 (by omega))
        have h2 : (r' % 2) ^ 2 % 2 = 1 := by simpa [Nat.ModEq, Nat.pow_mod] using h1
        have hlt := Nat.mod_lt r' (by decide : 0 < 2)
        interval_cases h : r' % 2 <;> simp_all
      have hr'_ge1 : 1 ≤ r' := by omega
      have hdvd_prod : 2 ^ m ∣ (r' - 1) * (r' + 1) := by
        have h1 : r' ^ 2 ≡ 1 [MOD 2 ^ m] := (hr'_mod.symm.pow 2).trans hr_pow_q
        have h2 : 2 ^ m ∣ r' ^ 2 - 1 := (Nat.modEq_iff_dvd' (by nlinarith)).mp h1.symm
        have h3 : (r' - 1) * (r' + 1) = r' ^ 2 - 1 := by
          have hr1sq : 1 ≤ r' ^ 2 := by nlinarith
          zify [hr'_ge1, hr1sq]; ring
        rwa [h3]
      -- Since `r'` is odd, one of `r' - 1`, `r' + 1` is `≡ 2 [MOD 4]`, so the other is divisible by `2^{m-1}`!
      have hdiv_either : 2 ^ (m - 1) ∣ r' - 1 ∨ 2 ^ (m - 1) ∣ r' + 1 := by
        by_cases h4 : 4 ∣ r' - 1
        · left
          have hcop : Nat.Coprime (2 ^ (m - 1)) ((r' + 1) / 2) := by
            have hodd' : ((r' + 1) / 2) % 2 = 1 := by omega
            exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left (m - 1)
          have h2 : 2 ^ (m - 1) ∣ (r' - 1) * ((r' + 1) / 2) := by
            have hm_eq : m = (m - 1) + 1 := by omega
            have hdiv2 : 2 * ((r' + 1) / 2) = r' + 1 := by omega
            have hmul : 2 * ((r' - 1) * ((r' + 1) / 2)) = (r' - 1) * (r' + 1) := by
              calc 2 * ((r' - 1) * ((r' + 1) / 2)) = (r' - 1) * (2 * ((r' + 1) / 2)) := by ring
                _ = (r' - 1) * (r' + 1) := by rw [hdiv2]
            rw [hm_eq, pow_succ'] at hdvd_prod
            rw [← hmul] at hdvd_prod
            exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd_prod
          exact hcop.dvd_of_dvd_mul_right h2
        · right
          have hcop : Nat.Coprime (2 ^ (m - 1)) ((r' - 1) / 2) := by
            have hodd' : ((r' - 1) / 2) % 2 = 1 := by omega
            exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left (m - 1)
          have h2 : 2 ^ (m - 1) ∣ ((r' - 1) / 2) * (r' + 1) := by
            have hm_eq : m = (m - 1) + 1 := by omega
            have hdiv2 : 2 * ((r' - 1) / 2) = r' - 1 := by omega
            have hmul : 2 * (((r' - 1) / 2) * (r' + 1)) = (r' - 1) * (r' + 1) := by
              calc 2 * (((r' - 1) / 2) * (r' + 1)) = (2 * ((r' - 1) / 2)) * (r' + 1) := by ring
                _ = (r' - 1) * (r' + 1) := by rw [hdiv2]
            rw [hm_eq, pow_succ'] at hdvd_prod
            rw [← hmul] at hdvd_prod
            exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd_prod
          exact hcop.dvd_of_dvd_mul_left h2
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      have h2m1_pos : 0 < 2 ^ (m - 1) := by positivity
      rcases hdiv_either with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk_lt : k < 2 := by
          by_contra h2; push Not at h2
          have : 2 ^ m ≤ r' - 1 := by rw [hk, h2m, mul_comm 2]; exact Nat.mul_le_mul_left _ h2
          omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : k ≤ 1) with rfl | rfl
        · exfalso; have hr'1 : r' = 1 := by omega
          exact hr_ne1 (hr'1 ▸ hr'_mod)
        · have hr'_val : r' = 1 + 2 ^ (m - 1) := by omega
          by_cases hm2' : m = 2
          · left; subst hm2'; rw [hr'_val] at hr'_mod; exact hr'_mod
          · right; refine ⟨by omega, Or.inl (hr'_val ▸ hr'_mod)⟩
      · have hk_le : k ≤ 2 := by nlinarith
        have hk_pos : 1 ≤ k := by
          by_contra h0; push Not at h0; have : k = 0 := by omega
          rw [this, mul_zero] at hk; omega
        rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
        · have hr'_val : r' = 2 ^ (m - 1) - 1 := by omega
          by_cases hm2' : m = 2
          · exfalso; subst hm2'; exact hr_ne1 (by simpa [hr'_val] using hr'_mod)
          · right; refine ⟨by omega, Or.inr (hr'_val ▸ hr'_mod)⟩
        · left; have hr'_val : r' = 2 ^ m - 1 := by omega
          exact hr'_val ▸ hr'_mod
    have hr_neg1 : r ≡ 2 ^ m - 1 [MOD 2 ^ m] := by
      rcases hr_cases with h | ⟨hm3, h1 | h2⟩
      · exact h
      · exfalso
        -- `r ≡ 1 + 2^{m-1} [MOD 2^m]`, `m ≥ 3`: `t` is even (`t = 2 s`) and `(a^u * y)^2 = 1`!
        have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
          have : m = (m - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ, mul_comm]
        have h2_dvd_t : 2 ∣ t := by
          have h1z : (t : ZMod (2 ^ m)) * (1 + (2 : ZMod (2 ^ m)) ^ (m - 1)) = (t : ZMod (2 ^ m)) := by
            have ha := (ZMod.natCast_eq_natCast_iff (t * r) t (2 ^ m)).mpr ht_fix
            have hb := (ZMod.natCast_eq_natCast_iff r (1 + 2 ^ (m - 1)) (2 ^ m)).mpr h1
            push_cast at ha hb ⊢; rw [hb] at ha; exact ha
          have h2z : ((t * 2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
            push_cast; linear_combination h1z
          have hdvd : 2 ^ m ∣ t * 2 ^ (m - 1) := (ZMod.natCast_eq_zero_iff _ _).mp h2z
          rw [h2m] at hdvd
          exact (Nat.mul_dvd_mul_iff_right (by positivity : 0 < 2 ^ (m - 1))).mp hdvd
        rcases h2_dvd_t with ⟨s, hs⟩
        let u : ℕ := if s % 2 = 0 then 2 ^ m - (s % 2 ^ m) else 2 ^ m - (s % 2 ^ m) + 2 ^ (m - 2)
        have hpow1 : (a.1 ^ u * y) ^ 2 = 1 := by
          rw [hay_pow u 2, ht_eq, ← pow_add]
          have hsum2 : ∑ j ∈ Finset.range 2, r ^ j = 1 + r := by simp [Finset.sum_range_succ]
          rw [hsum2]
          have hmod0 : u * (1 + r) + t ≡ 0 [MOD 2 ^ m] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            have hrZ : (r : ZMod (2 ^ m)) = 1 + (2 : ZMod (2 ^ m)) ^ (m - 1) := by
              have := (ZMod.natCast_eq_natCast_iff r (1 + 2 ^ (m - 1)) (2 ^ m)).mpr h1
              push_cast at this ⊢; exact this
            have hle_s : s % 2 ^ m ≤ 2 ^ m := le_of_lt (Nat.mod_lt s hqm_pos)
            have h2m_m1 : (2 : ZMod (2 ^ m)) ^ (m - 1) * 2 = 0 := by
              have : ((2 ^ (m - 1) * 2 : ℕ) : ZMod (2 ^ m)) = 0 := by
                rw [mul_comm, ← h2m, ZMod.natCast_self]
              push_cast at this; exact this
            have h2m_m2 : (2 : ZMod (2 ^ m)) ^ (m - 2) * 2 = (2 : ZMod (2 ^ m)) ^ (m - 1) := by
              have : 2 ^ (m - 2) * 2 = 2 ^ (m - 1) := by
                have hm' : m - 1 = (m - 2) + 1 := by omega
                rw [hm', pow_succ]
              have hcast : ((2 ^ (m - 2) * 2 : ℕ) : ZMod (2 ^ m)) = ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) :=
                congr_arg Nat.cast this
              push_cast at hcast; exact hcast
            have h2m_sq : (2 : ZMod (2 ^ m)) ^ (m - 2) * (2 : ZMod (2 ^ m)) ^ (m - 1) = 0 := by
              have : ((2 ^ (m - 2) * 2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
                rw [← pow_add, ZMod.natCast_eq_zero_iff]; exact Nat.pow_dvd_pow 2 (by omega)
              push_cast at this; exact this
            push_cast; rw [hrZ, hs]; push_cast
            by_cases hs_ev : s % 2 = 0
            · have huZ : (u : ZMod (2 ^ m)) = -(s : ZMod (2 ^ m)) := by
                simp only [u, hs_ev, ↓reduceIte, Nat.cast_sub hle_s, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
              rw [huZ]
              have hs2 : 2 ∣ s := Nat.dvd_of_mod_eq_zero hs_ev
              rcases hs2 with ⟨k, rfl⟩; push_cast
              linear_combination -(k : ZMod (2 ^ m)) * h2m_m1
            · have huZ : (u : ZMod (2 ^ m)) = -(s : ZMod (2 ^ m)) + (2 : ZMod (2 ^ m)) ^ (m - 2) := by
                simp only [u, hs_ev, ↓reduceIte, Nat.cast_add, Nat.cast_sub hle_s, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
                push_cast; rfl
              rw [huZ]
              have hs_odd : s = 2 * (s / 2) + 1 := by omega
              have h1s : (s : ZMod (2 ^ m)) = 2 * ((s / 2 : ℕ) : ZMod (2 ^ m)) + 1 := by
                have hcast := congr_arg (Nat.cast : ℕ → ZMod (2 ^ m)) hs_odd
                push_cast at hcast; exact hcast
              rw [h1s]
              linear_combination -((s / 2 : ℕ) : ZMod (2 ^ m)) * h2m_m1 + h2m_m2 + h2m_sq
          have h1' : a.1 ^ (u * (1 + r) + t) = a.1 ^ 0 := pow_eq_pow_iff_modEq.mpr (ha_ordK ▸ hmod0)
          simpa using h1'
        exact hNo_q_outside _ (fun hmem => hy_notA (by
          have : y = (a.1 ^ u)⁻¹ * (a.1 ^ u * y) := by group
          rw [this]; exact mul_mem (inv_mem (pow_mem a.2 u)) hmem)) hpow1
      · exfalso
        -- `r ≡ 2^{m-1} - 1 [MOD 2^m]`, `m ≥ 3`: `2^{m-1} ∣ t`, and either `y^2 = 1` or `(a * y)^2 = 1`!
        have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
          have : m = (m - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ, mul_comm]
        have h2m1_dvd_t : 2 ^ (m - 1) ∣ t := by
          have h1z : (t : ZMod (2 ^ m)) * ((2 : ZMod (2 ^ m)) ^ (m - 1) - 1) = (t : ZMod (2 ^ m)) := by
            have ha := (ZMod.natCast_eq_natCast_iff (t * r) t (2 ^ m)).mpr ht_fix
            have hb := (ZMod.natCast_eq_natCast_iff r (2 ^ (m - 1) - 1) (2 ^ m)).mpr h2
            have hle1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
            push_cast [Nat.cast_sub hle1] at ha hb ⊢; rw [hb] at ha; exact ha
          have h2z : ((t * (2 ^ (m - 1) - 2) : ℕ) : ZMod (2 ^ m)) = 0 := by
            have hle2 : 2 ≤ 2 ^ (m - 1) := by
              have : 2 ^ 1 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
            rw [Nat.cast_mul, Nat.cast_sub hle2]; push_cast; linear_combination h1z
          have hdvd : 2 ^ m ∣ t * (2 ^ (m - 1) - 2) := (ZMod.natCast_eq_zero_iff _ _).mp h2z
          have hodd' : ((2 ^ (m - 1) - 2) / 2) % 2 = 1 := by
            have h4 : 4 ∣ 2 ^ (m - 1) := Nat.pow_dvd_pow 2 (by omega : 2 ≤ m - 1)
            rcases h4 with ⟨c, hc⟩
            have hc1 : 1 ≤ c := by
              by_contra h0; push Not at h0; have : c = 0 := by omega
              rw [this, mul_zero] at hc; exact (by positivity : 0 < 2 ^ (m - 1)).ne' hc
            omega
          have hcop : Nat.Coprime (2 ^ (m - 1)) ((2 ^ (m - 1) - 2) / 2) :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left (m - 1)
          have h3 : 2 ^ (m - 1) ∣ t * ((2 ^ (m - 1) - 2) / 2) := by
            have h2e : 2 ∣ 2 ^ (m - 1) := dvd_pow_self 2 (by omega)
            have hdiv2 : 2 * ((2 ^ (m - 1) - 2) / 2) = 2 ^ (m - 1) - 2 := by omega
            have hmul : 2 * (t * ((2 ^ (m - 1) - 2) / 2)) = t * (2 ^ (m - 1) - 2) := by
              calc 2 * (t * ((2 ^ (m - 1) - 2) / 2)) = t * (2 * ((2 ^ (m - 1) - 2) / 2)) := by ring
                _ = t * (2 ^ (m - 1) - 2) := by rw [hdiv2]
            rw [h2m, ← hmul] at hdvd
            exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
          exact hcop.dvd_of_dvd_mul_right h3
        rcases h2m1_dvd_t with ⟨k, hk⟩
        by_cases hk_ev : k % 2 = 0
        · apply hNo_q_outside y hy_notA
          rw [ht_eq, hk]
          have hdvd : 2 ^ m ∣ 2 ^ (m - 1) * k := by
            rw [h2m]; rcases Nat.dvd_of_mod_eq_zero hk_ev with ⟨j, rfl⟩
            exact ⟨j, by ring⟩
          rcases hdvd with ⟨j, hj⟩
          rw [hj, pow_mul, ← ha_ordK, pow_orderOf_eq_one, one_pow]
        · have hpow1 : (a.1 ^ 1 * y) ^ 2 = 1 := by
            rw [hay_pow 1 2, ht_eq, ← pow_add]
            have hsum2 : ∑ j ∈ Finset.range 2, r ^ j = 1 + r := by simp [Finset.sum_range_succ]
            rw [hsum2, one_mul]
            have hmod0 : 1 + r + t ≡ 0 [MOD 2 ^ m] := by
              rw [← ZMod.natCast_eq_natCast_iff]
              have hrZ : (r : ZMod (2 ^ m)) = (2 : ZMod (2 ^ m)) ^ (m - 1) - 1 := by
                have := (ZMod.natCast_eq_natCast_iff r (2 ^ (m - 1) - 1) (2 ^ m)).mpr h2
                have hle1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
                push_cast [Nat.cast_sub hle1] at this ⊢; exact this
              have h2m_m1 : (2 : ZMod (2 ^ m)) ^ (m - 1) * 2 = 0 := by
                have : ((2 ^ (m - 1) * 2 : ℕ) : ZMod (2 ^ m)) = 0 := by
                  rw [mul_comm, ← h2m, ZMod.natCast_self]
                push_cast at this; exact this
              have hk_odd : k = 2 * (k / 2) + 1 := by omega
              have htZ' : (t : ZMod (2 ^ m)) = (2 : ZMod (2 ^ m)) ^ (m - 1) := by
                rw [hk, hk_odd]; push_cast
                linear_combination ((k / 2 : ℕ) : ZMod (2 ^ m)) * h2m_m1
              push_cast; rw [hrZ, htZ']
              linear_combination h2m_m1
            have h1' : a.1 ^ (1 + r + t) = a.1 ^ 0 := pow_eq_pow_iff_modEq.mpr (ha_ordK ▸ hmod0)
            simpa using h1'
          exact hNo_q_outside _ (fun hmem => hy_notA (by
            have : y = (a.1 ^ 1)⁻¹ * (a.1 ^ 1 * y) := by group
            rw [this]; exact mul_mem (inv_mem (pow_mem a.2 1)) hmem)) hpow1
    -- From `r ≡ 2^m - 1 [MOD 2^m]`, get `y * a.1 * y⁻¹ = a.1⁻¹` and `y^2 = a.1 ^ (2^{m-1})`!
    have hy_inv : y * a.1 * y⁻¹ = a.1⁻¹ := by
      rw [hr_eq]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ]
      have hmod0 : r + 1 ≡ 0 [MOD 2 ^ m] := by
        have h1 := hr_neg1.add_right 1
        have h2 : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel hqm_pos
        rw [h2] at h1; exact h1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
      have h1 : a.1 ^ (r + 1) = a.1 ^ 0 := pow_eq_pow_iff_modEq.mpr (ha_ordK ▸ hmod0)
      simpa using h1
    have hy2 : y ^ 2 = a.1 ^ (2 ^ (m - 1)) := by
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      have h2m1_dvd_t : 2 ^ (m - 1) ∣ t := by
        have h1 : a.1 ^ t = (a.1 ^ t)⁻¹ := by
          have hc : y * y ^ 2 * y⁻¹ = y ^ 2 := by rw [sq]; group
          rw [ht_eq, ← conj_pow, hy_inv, inv_pow] at hc; exact hc.symm
        have h2 : a.1 ^ (2 * t) = 1 := by rw [two_mul, pow_add]; exact mul_eq_one_iff_eq_inv.mpr h1
        have hdvd : 2 ^ m ∣ 2 * t := ha_ordK ▸ orderOf_dvd_of_pow_eq_one h2
        rw [h2m] at hdvd; exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
      rcases h2m1_dvd_t with ⟨k, hk⟩
      have hk_odd : k % 2 = 1 := by
        by_contra hnot; have hk_ev : k % 2 = 0 := by omega
        apply hNo_q_outside y hy_notA
        rw [ht_eq, hk]
        rcases Nat.dvd_of_mod_eq_zero hk_ev with ⟨j, rfl⟩
        rw [show 2 ^ (m - 1) * (2 * j) = 2 ^ m * j by rw [h2m]; ring, pow_mul, ← ha_ordK, pow_orderOf_eq_one, one_pow]
      rw [ht_eq, hk]
      have hmod : 2 ^ (m - 1) * k ≡ 2 ^ (m - 1) [MOD 2 ^ m] := by
        have hk_eq : k = 2 * (k / 2) + 1 := by omega
        rw [hk_eq, show 2 ^ (m - 1) * (2 * (k / 2) + 1) = 2 ^ (m - 1) + 2 ^ m * (k / 2) by rw [h2m]; ring]
        simp [Nat.ModEq]
      exact pow_eq_pow_iff_modEq.mpr (ha_ordK ▸ hmod)
    exact ⟨rfl, hm2, hy_inv, hy2⟩
  -- Pick one `y0` with `mk y0` of order `q`: immediately get `q = 2` and `2 ≤ m`!
  obtain ⟨y0bar, hy0bar_ord⟩ := exists_prime_orderOf_dvd_card' q hQA_dvd
  obtain ⟨y0, hy0_mk⟩ := QuotientGroup.mk_surjective y0bar
  obtain ⟨hq2, hm2, hy0_inv, hy0_sq⟩ := hAnalyze y0 (hy0_mk.symm ▸ hy0bar_ord)
  subst hq2
  refine ⟨rfl, m, hm2, ?_⟩
  -- Show `Nat.card (K ⧸ A) = 2` (since every order-2 element acts as inversion, and `-1` is not a square mod `4`)!
  have hQA_card2 : Nat.card (K ⧸ A) = 2 := by
    by_contra hne2
    obtain ⟨kQ, hkQ⟩ := hQA_p.exists_card_eq
    have hkQ2 : 2 ≤ kQ := by
      have hne0 : kQ ≠ 0 := fun h0 => by
        rw [h0, pow_zero] at hkQ
        exact hA_ne_top (Subgroup.index_eq_one.mp (by rw [Subgroup.index_eq_card]; exact hkQ))
      have hne1 : kQ ≠ 1 := fun h1 => hne2 (by rw [hkQ, h1, pow_one])
      omega
    -- Any two elements of order 2 in `K ⧸ A` induce the same automorphism (`a ↦ a⁻¹`) on `A`, hence are equal!
    have huniq_inv : ∀ wbar : K ⧸ A, orderOf wbar = 2 → wbar = y0bar := fun wbar hw_ord => by
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective wbar
      obtain ⟨_, _, hw_inv, _⟩ := hAnalyze w hw_ord
      rw [← hy0_mk]
      apply QuotientGroup.eq.mpr
      rw [← hCA_eq, Subgroup.mem_centralizer_iff]; intro x hx
      obtain ⟨j, hj⟩ := ha_gen ⟨x, hx⟩
      have hx_eq : x = a.1 ^ j := by have := congr_arg Subtype.val hj.symm; simpa using this
      rw [hx_eq]
      have hcomm : a.1 * (w⁻¹ * y0) = (w⁻¹ * y0) * a.1 := by
        have h1 : w * a.1 * w⁻¹ = y0 * a.1 * y0⁻¹ := hw_inv.trans hy0_inv.symm
        calc a.1 * (w⁻¹ * y0) = w⁻¹ * (w * a.1 * w⁻¹) * y0 := by group
          _ = w⁻¹ * (y0 * a.1 * y0⁻¹) * y0 := by rw [h1]
          _ = (w⁻¹ * y0) * a.1 := by group
      exact (Commute.zpow_left hcomm j).eq
    -- Since `|K / A| ≥ 4` and `{1, y0bar}` has size 2, pick `wbar ∉ {1, y0bar}`: its order is `2^l ≥ 4`, so a power has order 4!
    let _ : Fintype (K ⧸ A) := Fintype.ofFinite (K ⧸ A)
    have h4 : 4 ≤ Fintype.card (K ⧸ A) := by
      rw [← Nat.card_eq_fintype_card, hkQ]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hkQ2
    have hex_w : ∃ wbar : K ⧸ A, wbar ≠ 1 ∧ wbar ≠ y0bar := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset (K ⧸ A)) ⊆ {1, y0bar} := by
        intro u _; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : u = 1; · exact Or.inl h1
        · exact Or.inr (hall u h1)
      have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [Finset.card_univ] at hle; omega
    obtain ⟨w0, hw0_1, hw0_y⟩ := hex_w
    obtain ⟨l, hl⟩ := hQA_p.exists_orderOf_eq_pow w0
    have hl2 : 2 ≤ l := by
      by_contra hlt; push Not at hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : l ≤ 1) with rfl | rfl
      · exact hw0_1 (orderOf_eq_one_iff.mp (by simpa using hl))
      · exact hw0_y (huniq_inv w0 (by simpa using hl))
    let wbar : K ⧸ A := w0 ^ (2 ^ (l - 2))
    have hwbar_ord : orderOf wbar = 4 := by
      dsimp only [wbar]
      rw [orderOf_pow' w0 (pow_ne_zero _ (by decide)), hl, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega : l - 2 ≤ l))]
      rw [show 2 ^ l = 2 ^ (l - 2) * 4 from by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, Nat.sub_add_cancel hl2],
        Nat.mul_div_cancel_left _ (by positivity)]
    have hwbar2_ord : orderOf (wbar ^ 2) = 2 := by
      rw [orderOf_pow' wbar (by decide), hwbar_ord]; decide
    have hwbar2_eq : wbar ^ 2 = y0bar := huniq_inv (wbar ^ 2) hwbar2_ord
    obtain ⟨w, hw_mk⟩ := QuotientGroup.mk_surjective wbar
    obtain ⟨uZ, huZ⟩ := ha_gen ⟨w * a.1 * w⁻¹, hA_norm.conj_mem a.1 a.2 w⟩
    let u : ℕ := (uZ : ZMod (2 ^ m)).val
    have hu_eq : w * a.1 * w⁻¹ = a.1 ^ u := by
      have h1 : a.1 ^ uZ = w * a.1 * w⁻¹ := by have := congr_arg Subtype.val huZ; simpa using this
      rw [← h1]
      have hmod : (u : ℤ) ≡ uZ [ZMOD (2 ^ m : ℕ)] := by rw [← ZMod.intCast_eq_intCast_iff]; simp [u]
      rw [← ha_ordK] at hmod
      exact (zpow_eq_zpow_iff_modEq.mpr hmod).symm.trans (zpow_natCast a.1 u)
    have hw2_inv : w ^ 2 * a.1 * (w ^ 2)⁻¹ = a.1⁻¹ := by
      have hdiff : y0⁻¹ * w ^ 2 ∈ A := (QuotientGroup.eq_one_iff _).mp (by
        change (QuotientGroup.mk y0 : K ⧸ A)⁻¹ * (QuotientGroup.mk w : K ⧸ A) ^ 2 = 1
        rw [hy0_mk, hw_mk, hwbar2_eq, inv_mul_cancel])
      have hcomm : (y0⁻¹ * w ^ 2) * a.1 = a.1 * (y0⁻¹ * w ^ 2) :=
        congr_arg Subtype.val (hA_ab.is_comm.comm ⟨y0⁻¹ * w ^ 2, hdiff⟩ a)
      have hw2_eq : w ^ 2 = y0 * (y0⁻¹ * w ^ 2) := by group
      rw [hw2_eq]
      calc (y0 * (y0⁻¹ * w ^ 2)) * a.1 * (y0 * (y0⁻¹ * w ^ 2))⁻¹
          = y0 * ((y0⁻¹ * w ^ 2) * a.1) * (y0⁻¹ * w ^ 2)⁻¹ * y0⁻¹ := by group
        _ = y0 * (a.1 * (y0⁻¹ * w ^ 2)) * (y0⁻¹ * w ^ 2)⁻¹ * y0⁻¹ := by rw [hcomm]
        _ = y0 * a.1 * y0⁻¹ := by group
        _ = a.1⁻¹ := hy0_inv
    have hu2_neg1 : u ^ 2 + 1 ≡ 0 [MOD 2 ^ m] := by
      have h1 : w ^ 2 * a.1 * (w ^ 2)⁻¹ = a.1 ^ (u ^ 2) := by
        calc w ^ 2 * a.1 * (w ^ 2)⁻¹ = w * (w * a.1 * w⁻¹) * w⁻¹ := by rw [sq]; group
          _ = w * a.1 ^ u * w⁻¹ := by rw [hu_eq]
          _ = (w * a.1 * w⁻¹) ^ u := (conj_pow ..).symm
          _ = a.1 ^ (u ^ 2) := by rw [hu_eq, ← pow_mul, sq]
      have h2 : a.1 ^ (u ^ 2 + 1) = 1 := by
        rw [pow_succ, ← h1, hw2_inv, inv_mul_cancel]
      have hmod := pow_eq_pow_iff_modEq.mp (h2.trans (pow_zero a.1).symm)
      rwa [ha_ordK] at hmod
    have h4_dvd : 4 ∣ u ^ 2 + 1 :=
      (Nat.pow_dvd_pow 2 hm2).trans (Nat.modEq_zero_iff_dvd.mp hu2_neg1)
    have hmod4 : ((u : ZMod 4) ^ 2 + 1) = 0 := by
      rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]; exact h4_dvd
    revert hmod4; generalize (u : ZMod 4) = x; revert x; decide
  -- Apply `quaternion_iso_of_gens_pub`!
  have hcard_K : Nat.card K = 4 * 2 ^ (m - 1) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup A
    rw [hQA_card2, hm_card] at h1
    have : m = (m - 1) + 1 := by omega
    rw [h1]; conv_lhs => rw [this, pow_succ]
    ring
  have ha_ord2 : orderOf a.1 = 2 * 2 ^ (m - 1) := by
    rw [ha_ordK]; have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have hy0_not_a : y0 ∉ Subgroup.zpowers a.1 := fun hy => by
    have hyA : y0 ∈ A := (Subgroup.zpowers_le.mpr a.2) hy
    have h1 : y0bar = 1 := hy0_mk.symm.trans ((QuotientGroup.eq_one_iff y0).mpr hyA)
    rw [h1, orderOf_one] at hy0bar_ord; omega
  exact quaternion_iso_of_gens_pub (by positivity) a.1 y0 ha_ord2 hy0_not_a hy0_inv hy0_sq hcard_K

/-- Any nonidentity automorphism `α` of odd prime order `r` of a generalized quaternion group
`Q_{2^{m-1}}` (`m ≥ 2`) forces `r = 3` and `m = 2` (`Q_8`). -/
theorem quaternion_odd_aut_forces_Q8 {K : Type*} [Group K] [Finite K]
    {m r : ℕ} (hm : 2 ≤ m) (hr : r.Prime) (hrodd : r ≠ 2)
    (e : K ≃* QuaternionGroup (2 ^ (m - 1)))
    (α : MulAut K) (hα_ne : α ≠ 1) (hα_pow : α ^ r = 1) :
    r = 3 ∧ m = 2 := by
  let q := 2 ^ (m - 1)
  have hq_pos : 0 < q := by positivity
  have : NeZero (2 * q) := ⟨by omega⟩
  let β : MulAut (QuaternionGroup q) := e.symm.trans (α.trans e)
  have hβ_ne : β ≠ 1 := fun h1 => hα_ne (MulEquiv.ext fun x => e.injective (by
    have := MulEquiv.congr_fun h1 (e x); simpa [β] using this))
  have hβ_pow : β ^ r = 1 := by
    have hpow : ∀ k : ℕ, β ^ k = e.symm.trans ((α ^ k).trans e) := fun k => by
      induction k with
      | zero => ext x; simp
      | succ k ih => rw [pow_succ', ih, pow_succ']; ext x; simp [β]
    rw [hpow r, hα_pow]; ext x; simp
  have hm2 : m = 2 := by
    by_contra hne2
    have hm3 : 3 ≤ m := by omega
    have h2q : 2 * q = 2 ^ m := by
      dsimp only [q]; have : m = (m - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ, mul_comm]
    -- Every `xa i` has order 4 (`(xa i)^4 = 1`), whereas `a 1` has order `2^m ≥ 8`!
    have ha_pow : ∀ n : ℕ, (QuaternionGroup.a (1 : ZMod (2 * q)) : QuaternionGroup q) ^ n =
        QuaternionGroup.a (n : ZMod (2 * q)) := fun n => by
      induction n with
      | zero => change QuaternionGroup.a 0 = QuaternionGroup.a (0 : ℕ); simp
      | succ n ih => rw [pow_succ, ih]; change QuaternionGroup.a ((n : ZMod (2 * q)) + 1) = _; push_cast; rfl
    have hxa_pow4 : ∀ i : ZMod (2 * q), (QuaternionGroup.xa i : QuaternionGroup q) ^ 4 = 1 := fun i => by
      have h2 : (QuaternionGroup.xa i : QuaternionGroup q) ^ 2 = QuaternionGroup.a (q : ZMod (2 * q)) := by
        rw [sq]; change QuaternionGroup.a ((q : ZMod (2 * q)) + i - i) = _; simp
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, sq]
      change QuaternionGroup.a ((q : ZMod (2 * q)) + (q : ZMod (2 * q))) = QuaternionGroup.a 0
      congr 1; rw [← two_mul]
      show ((2 : ℕ) : ZMod (2 * q)) * (q : ZMod (2 * q)) = 0
      rw [← Nat.cast_mul, ZMod.natCast_self]
    have ha1_ord : orderOf (QuaternionGroup.a (1 : ZMod (2 * q)) : QuaternionGroup q) = 2 * q := by
      have : Fact (1 < 2 * q) := ⟨by omega⟩
      apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
      · rw [ha_pow, ZMod.natCast_self]; rfl
      · intro l hl hdvd h1
        have hval : ((2 * q / l : ℕ) : ZMod (2 * q)) = 0 := by
          rw [ha_pow] at h1; exact QuaternionGroup.a.inj h1
        have hd : 2 * q ∣ 2 * q / l := (ZMod.natCast_eq_zero_iff _ _).mp hval
        have hlt : 2 * q / l < 2 * q := Nat.div_lt_self (by omega) hl.one_lt
        have hpos : 0 < 2 * q / l := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hl.pos
        exact absurd (Nat.le_of_dvd hpos hd) (not_le.mpr hlt)
    -- Therefore `β (a 1)` cannot be `xa i` (order 4 < 8 ≤ 2^m)!
    have hβ_a1 : ∃ k : ZMod (2 * q), β (QuaternionGroup.a 1) = QuaternionGroup.a k := by
      cases h : β (QuaternionGroup.a 1) with
      | a k => exact ⟨k, rfl⟩
      | xa i =>
        exfalso
        have h4 : (QuaternionGroup.a (1 : ZMod (2 * q)) : QuaternionGroup q) ^ 4 = 1 :=
          β.injective (by rw [map_pow, h, hxa_pow4, map_one])
        have hdvd : 2 * q ∣ 4 := ha1_ord ▸ orderOf_dvd_of_pow_eq_one h4
        have h8 : 8 ≤ 2 * q := by rw [h2q]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hm3
        exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
    rcases hβ_a1 with ⟨k, hk⟩
    have hβ_a : ∀ i : ZMod (2 * q), β (QuaternionGroup.a i) = QuaternionGroup.a (k * i) := fun i => by
      have ha_eq : (QuaternionGroup.a i : QuaternionGroup q) = (QuaternionGroup.a 1) ^ i.val := by
        rw [ha_pow, ZMod.natCast_zmod_val]
      rw [ha_eq, map_pow, hk]
      have hpow : ∀ n : ℕ, (QuaternionGroup.a k : QuaternionGroup q) ^ n = QuaternionGroup.a (k * (n : ZMod (2 * q))) := fun n => by
        induction n with
        | zero => change QuaternionGroup.a 0 = QuaternionGroup.a (k * ((0 : ℕ) : ZMod (2 * q))); simp
        | succ n ih => rw [pow_succ, ih]; change QuaternionGroup.a (k * (n : ZMod (2 * q)) + k) = _; congr 1; push_cast; ring
      rw [hpow, ZMod.natCast_zmod_val]
    have hβ_a_pow : ∀ n : ℕ, (β ^ n) (QuaternionGroup.a 1) = QuaternionGroup.a (k ^ n) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, hβ_a, pow_succ']
    have hkr : k ^ r = 1 := QuaternionGroup.a.inj (by have := hβ_a_pow r; rw [hβ_pow] at this; exact this.symm)
    -- `k` is a unit in `ZMod (2^m)`, whose unit group has order `φ(2^m) = 2^{m-1}`, coprime to odd prime `r`, so `k = 1`!
    have hk_unit : IsUnit k := by
      have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr.one_le
      have hmul : k * k ^ (r - 1) = 1 :=
        calc k * k ^ (r - 1) = k ^ (r - 1 + 1) := (pow_succ' k (r - 1)).symm
          _ = k ^ r := by rw [hr1]
          _ = 1 := hkr
      exact isUnit_iff_exists_inv.mpr ⟨k ^ (r - 1), hmul⟩
    rcases hk_unit with ⟨ku, rfl⟩
    have hku_pow : ku ^ r = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hkr)
    have hcard_units : Fintype.card (ZMod (2 * q))ˣ = 2 ^ (m - 1) := by
      rw [ZMod.card_units_eq_totient, h2q, Nat.totient_prime_pow Nat.prime_two (by omega : 0 < m)]; simp
    have hku_2 : ku ^ (2 ^ (m - 1)) = 1 := by rw [← hcard_units]; exact pow_card_eq_one
    have hku1 : ku = 1 := by
      have hd1 : orderOf ku ∣ r := orderOf_dvd_of_pow_eq_one hku_pow
      have hd2 : orderOf ku ∣ 2 ^ (m - 1) := orderOf_dvd_of_pow_eq_one hku_2
      have hcop : Nat.Coprime r (2 ^ (m - 1)) := (hr.coprime_iff_not_dvd.mpr fun h =>
        hrodd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)).pow_right (m - 1)
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hd1 hd2)
    have hβ_a_id : ∀ i : ZMod (2 * q), β (QuaternionGroup.a i) = QuaternionGroup.a i := fun i => by
      rw [hβ_a, hku1, Units.val_one, one_mul]
    -- Now `β (xa 0) = xa j` (cannot be `a j` since `β` fixes all `a j` and is injective)!
    have hβ_xa0 : ∃ j : ZMod (2 * q), β (QuaternionGroup.xa 0) = QuaternionGroup.xa j := by
      cases h : β (QuaternionGroup.xa 0) with
      | xa j => exact ⟨j, rfl⟩
      | a j =>
        exfalso
        have : (QuaternionGroup.xa 0 : QuaternionGroup q) = QuaternionGroup.a j :=
          β.injective (h.trans (hβ_a_id j).symm)
        cases this
    rcases hβ_xa0 with ⟨j, hj⟩
    have hβ_xa_pow : ∀ n : ℕ, (β ^ n) (QuaternionGroup.xa 0) = QuaternionGroup.xa ((n : ZMod (2 * q)) * j) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', MulAut.mul_apply, ih]
        have hdecomp : (QuaternionGroup.xa ((n : ZMod (2 * q)) * j) : QuaternionGroup q) =
            QuaternionGroup.xa 0 * QuaternionGroup.a ((n : ZMod (2 * q)) * j) := by
          change QuaternionGroup.xa ((n : ZMod (2 * q)) * j) = QuaternionGroup.xa (0 + (n : ZMod (2 * q)) * j); simp
        rw [hdecomp, map_mul, hj, hβ_a_id]
        change QuaternionGroup.xa (j + (n : ZMod (2 * q)) * j) = QuaternionGroup.xa (((n + 1 : ℕ) : ZMod (2 * q)) * j)
        congr 1; push_cast; ring
    have hrj : (r : ZMod (2 * q)) * j = 0 :=
      QuaternionGroup.xa.inj (by have := hβ_xa_pow r; rw [hβ_pow] at this; exact this.symm)
    have hj0 : j = 0 := by
      have hcop : Nat.Coprime r (2 * q) := by
        rw [h2q]
        exact (hr.coprime_iff_not_dvd.mpr fun h =>
          hrodd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)).pow_right m
      let ru := ZMod.unitOfCoprime r hcop
      have hru : (ru : ZMod (2 * q)) * j = 0 := hrj
      have := congr_arg (fun x => (ru⁻¹ : (ZMod (2 * q))ˣ).val * x) hru
      simpa [← mul_assoc] using this
    apply hβ_ne; apply MulEquiv.ext; intro x; simp only [MulAut.one_apply]
    cases x with
    | a i => exact hβ_a_id i
    | xa i =>
      have hdecomp : (QuaternionGroup.xa i : QuaternionGroup q) = QuaternionGroup.xa 0 * QuaternionGroup.a i := by
        change QuaternionGroup.xa i = QuaternionGroup.xa (0 + i); simp
      rw [hdecomp, map_mul, hj, hj0, hβ_a_id]
  -- Now `m = 2`, so `q = 2` (`QuaternionGroup 2` has 8 elements; `β` permutes its 6 order-4 elements)!
  subst hm2
  refine ⟨?_, rfl⟩
  have hq4 : ∀ u : QuaternionGroup 2, u ^ 4 = 1 := by decide
  have hq2 : ∀ u : QuaternionGroup 2, u ^ 2 = 1 → u = 1 ∨ u = QuaternionGroup.a 2 := by decide
  have hq2_eq : ∀ u : QuaternionGroup 2, u ≠ 1 → u ≠ QuaternionGroup.a 2 → u ^ 2 = QuaternionGroup.a 2 := by decide
  have hβ_fix_a2 : β (QuaternionGroup.a 2) = QuaternionGroup.a 2 := by
    have hsq : (β (QuaternionGroup.a 2)) ^ 2 = 1 := by
      rw [← map_pow]; change β (QuaternionGroup.a 0) = 1; exact map_one β
    rcases hq2 _ hsq with h1 | h2
    · exfalso
      have : (QuaternionGroup.a 2 : QuaternionGroup 2) = 1 := β.injective (h1.trans (map_one β).symm)
      exact (by decide : (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1) this
    · exact h2
  -- Define `C_r` action on `T := {x : QuaternionGroup 2 // x ≠ 1 ∧ x ≠ QuaternionGroup.a 2}` (size 6)!
  let T := {x : QuaternionGroup 2 // x ≠ 1 ∧ x ≠ QuaternionGroup.a 2}
  have hT_card : Nat.card T = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have : Fact r.Prime := ⟨hr⟩
  let R := Multiplicative (ZMod r)
  have hRp : IsPGroup r R := IsPGroup.of_card (n := 1) (by rw [Nat.card_eq_fintype_card]; simp [R, ZMod.card])
  have hβ_T : ∀ x : QuaternionGroup 2, x ≠ 1 ∧ x ≠ QuaternionGroup.a 2 → β x ≠ 1 ∧ β x ≠ QuaternionGroup.a 2 :=
    fun x ⟨h1, h2⟩ => ⟨fun h => h1 (β.injective (h.trans (map_one β).symm)),
      fun h => h2 (β.injective (h.trans hβ_fix_a2.symm))⟩
  let actT : MulAction R T :=
    { smul := fun g y => ⟨(β ^ (Multiplicative.toAdd g).val) y.1, by
        have hpow : ∀ n : ℕ, ∀ z : QuaternionGroup 2, z ≠ 1 ∧ z ≠ QuaternionGroup.a 2 →
            (β ^ n) z ≠ 1 ∧ (β ^ n) z ≠ QuaternionGroup.a 2 := fun n => by
          induction n with
          | zero => intro z hz; rw [pow_zero, MulAut.one_apply]; exact hz
          | succ n ih => intro z hz; rw [pow_succ', MulAut.mul_apply]; exact hβ_T _ (ih z hz)
        exact hpow _ y.1 y.2⟩
      one_smul := fun y => Subtype.ext (by
        change (β ^ (Multiplicative.toAdd (1 : R)).val) y.1 = y.1; simp [toAdd_one])
      mul_smul := fun g₁ g₂ y => Subtype.ext (by
        change (β ^ (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val) y.1 =
          (β ^ (Multiplicative.toAdd g₁).val) ((β ^ (Multiplicative.toAdd g₂).val) y.1)
        rw [← MulAut.mul_apply, ← pow_add, ZMod.val_add]
        have hmod := Nat.div_add_mod ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) r
        conv_rhs => rw [← hmod, pow_add, pow_mul, hβ_pow, one_pow, one_mul]) }
  let : MulAction R T := actT
  have hmod := hRp.card_modEq_card_fixedPoints T
  rw [hT_card] at hmod
  -- Every fixed point `y ∈ T` has `y⁻¹` also fixed (`y ≠ y⁻¹`), and if `β` fixes two non-inverse elements `y₁, y₂ ∈ T`,
  -- then `β` fixes all of `Q_8`, forcing `β = 1`!
  have hfix_not_gt2 : Nat.card (MulAction.fixedPoints R T) ≤ 2 := by
    by_contra hgt; push Not at hgt
    let _ : Fintype T := inferInstance
    have hfix_eq : ∀ y : T, y ∈ MulAction.fixedPoints R T ↔ β y.1 = y.1 := fun y => by
      constructor
      · intro hy
        have h1 := congr_arg Subtype.val (hy (Multiplicative.ofAdd (1 : ZMod r)))
        have : Fact (1 < r) := ⟨hr.one_lt⟩
        have hval : (1 : ZMod r).val = 1 := ZMod.val_one r
        change (β ^ (1 : ZMod r).val) y.1 = y.1 at h1
        rwa [hval, pow_one] at h1
      · intro hfix g
        apply Subtype.ext
        have hpow : ∀ n : ℕ, (β ^ n) y.1 = y.1 := fun n => by
          induction n with
          | zero => simp
          | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, hfix]
        exact hpow _
    let Fset := Finset.univ.filter (fun y : T => y ∈ MulAction.fixedPoints R T)
    have hF_card : 3 ≤ Fset.card := by
      have : Fset.card = Nat.card (MulAction.fixedPoints R T) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      omega
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < Fset.card)
    have hy₁_fix : β y₁.1 = y₁.1 := (hfix_eq y₁).mp (Finset.mem_filter.mp hy₁).2
    have hex_y₂ : ∃ y₂ ∈ Fset, y₂.1 ≠ y₁.1 ∧ y₂.1 ≠ y₁.1⁻¹ := by
      by_contra hall; push Not at hall
      have hsub : Fset.image Subtype.val ⊆ {y₁.1, y₁.1⁻¹} := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : y.1 = y₁.1; · exact Or.inl h1
        · exact Or.inr (hall y hy h1)
      have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle; omega
    obtain ⟨y₂, hy₂, hy₂_ne1, hy₂_ne_inv⟩ := hex_y₂
    have hy₂_fix : β y₂.1 = y₂.1 := (hfix_eq y₂).mp (Finset.mem_filter.mp hy₂).2
    have hord4 : ∀ u : QuaternionGroup 2, u ≠ 1 → u ≠ QuaternionGroup.a 2 → orderOf u = 4 := by
      intro u h1 h2
      have hu4 : u ^ 4 = 1 := hq4 u
      have hu2 : u ^ 2 ≠ 1 := fun hs => by rcases hq2 u hs with rfl | rfl <;> contradiction
      have hdvd := orderOf_dvd_of_pow_eq_one hu4
      have hne1 : orderOf u ≠ 1 := fun h => h1 (orderOf_eq_one_iff.mp h)
      have hne2 : orderOf u ≠ 2 := fun h => by
        have hp := pow_orderOf_eq_one u; rw [h] at hp; exact hu2 hp
      have hle4 : orderOf u ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      have hpos : 0 < orderOf u := orderOf_pos u
      interval_cases (orderOf u) <;> simp_all
    have hgen : ∀ x : QuaternionGroup 2, x ∈ Subgroup.closure ({y₁.1, y₂.1} : Set (QuaternionGroup 2)) := by
      have hcl_card : 4 < Nat.card (Subgroup.closure ({y₁.1, y₂.1} : Set (QuaternionGroup 2))) := by
        have hy₁_ord4 : orderOf y₁.1 = 4 := hord4 y₁.1 y₁.2.1 y₁.2.2
        have hpow_le : Subgroup.zpowers y₁.1 ≤ Subgroup.closure ({y₁.1, y₂.1} : Set (QuaternionGroup 2)) :=
          Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
        have hy₂_not : y₂.1 ∉ Subgroup.zpowers y₁.1 := by
          intro hmem
          have hmem4 : ∀ u : QuaternionGroup 2, u ≠ 1 → u ≠ QuaternionGroup.a 2 →
              ∀ v : QuaternionGroup 2, v ≠ 1 → v ≠ QuaternionGroup.a 2 →
              v ∈ Subgroup.zpowers u → v = u ∨ v = u⁻¹ := by
            intro u hu1 hu2 v hv1 hv2 ⟨k, hk⟩
            have hu4 : u ^ 4 = 1 := hq4 u
            have hmod : k ≡ (k.natMod 4 : ℤ) [ZMOD 4] := by
              rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
              have h4 : (4 : ℤ) ≠ 0 := by decide
              simp [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg k h4)]
            have hk_eq : u ^ k = u ^ (k.natMod 4) := by
              have h1 := zpow_eq_zpow_iff_modEq.mpr (show k ≡ (k.natMod 4 : ℤ) [ZMOD orderOf u] by
                rw [hord4 u hu1 hu2]; exact hmod)
              simpa using h1
            change u ^ k = v at hk
            rw [hk_eq] at hk
            have hlt : k.natMod 4 < 4 := by
              have h4 : (4 : ℤ) > 0 := by decide
              have := Int.emod_lt_of_pos k h4
              have := Int.emod_nonneg k h4.ne'
              unfold Int.natMod; omega
            have hu2_eq : u ^ 2 = QuaternionGroup.a 2 := hq2_eq u hu1 hu2
            have hu3_eq : u ^ 3 = u⁻¹ := by
              apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact hu4
            interval_cases (k.natMod 4)
            · exfalso; exact hv1 (by simpa using hk.symm)
            · exact Or.inl (by simpa using hk.symm)
            · exfalso; exact hv2 (by rw [← hk, hu2_eq])
            · exact Or.inr (by rw [← hk, hu3_eq])
          rcases hmem4 y₁.1 y₁.2.1 y₁.2.2 y₂.1 y₂.2.1 y₂.2.2 hmem with h1 | h2
          · exact hy₂_ne1 h1
          · exact hy₂_ne_inv h2
        have hlt : Subgroup.zpowers y₁.1 < Subgroup.closure ({y₁.1, y₂.1} : Set (QuaternionGroup 2)) :=
          lt_of_le_of_ne hpow_le fun heq => hy₂_not (heq ▸ Subgroup.subset_closure (by simp))
        have hcard_z : Nat.card (Subgroup.zpowers y₁.1) = 4 := by rw [Nat.card_zpowers, hy₁_ord4]
        have hdvd := Subgroup.card_dvd_of_le hpow_le
        have hne : Nat.card (Subgroup.zpowers y₁.1) ≠ Nat.card (Subgroup.closure ({y₁.1, y₂.1} : Set (QuaternionGroup 2))) :=
          fun heq => hlt.ne (Subgroup.eq_of_le_of_card_ge hpow_le (le_of_eq heq.symm))
        have hle := Nat.le_of_dvd Nat.card_pos hdvd
        omega
      have hdvd8 : Nat.card (Subgroup.closure ({y₁.1, y₂.1} : Set (QuaternionGroup 2))) ∣ 8 := by
        have h8 : Nat.card (QuaternionGroup 2) = 8 := by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
        exact h8 ▸ Subgroup.card_subgroup_dvd_card _
      have hcard8 : Nat.card (Subgroup.closure ({y₁.1, y₂.1} : Set (QuaternionGroup 2))) = 8 := by
        have hle8 := Nat.le_of_dvd (by decide) hdvd8
        have h5 : 5 ≤ Nat.card (Subgroup.closure ({y₁.1, y₂.1} : Set (QuaternionGroup 2))) := hcl_card
        interval_cases (Nat.card (Subgroup.closure ({y₁.1, y₂.1} : Set (QuaternionGroup 2)))) <;> simp_all
      have htop : Subgroup.closure ({y₁.1, y₂.1} : Set (QuaternionGroup 2)) = ⊤ :=
        Subgroup.eq_of_le_of_card_ge le_top (by
          rw [hcard8, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card])
      intro x; rw [htop]; trivial
    apply hβ_ne; apply MulEquiv.ext; intro x; simp only [MulAut.one_apply]
    have hmem := hgen x
    induction hmem using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact hy₁_fix
      · exact hy₂_fix
    | one => exact map_one β
    | mul a b _ _ iha ihb => rw [map_mul, iha, ihb]
    | inv a _ iha => rw [map_inv, iha]
  have hfix_ne1 : Nat.card (MulAction.fixedPoints R T) ≠ 1 := fun h1 => by
    have hne : (MulAction.fixedPoints R T).Nonempty := by
      by_contra hEmp; rw [Set.not_nonempty_iff_eq_empty] at hEmp; rw [hEmp] at h1; simp at h1
    obtain ⟨y, hy⟩ := hne
    have hy_inv_T : y.1⁻¹ ≠ 1 ∧ y.1⁻¹ ≠ QuaternionGroup.a 2 :=
      ⟨inv_ne_one.mpr y.2.1, fun h => y.2.2 (by
        have hsq : (QuaternionGroup.a 2 : QuaternionGroup 2)⁻¹ = QuaternionGroup.a 2 := by decide
        rw [← inv_inv y.1, h, hsq])⟩
    let y' : T := ⟨y.1⁻¹, hy_inv_T⟩
    have hy'_ne : y' ≠ y := fun h => by
      have heq : y.1⁻¹ = y.1 := congr_arg Subtype.val h
      have hsq : y.1 ^ 2 = 1 := by rw [sq]; calc y.1 * y.1 = y.1 * y.1⁻¹ := by rw [heq]
        _ = 1 := mul_inv_cancel _
      rcases hq2 y.1 hsq with h0 | h2
      · exact y.2.1 h0
      · exact y.2.2 h2
    have hy'_fix : y' ∈ MulAction.fixedPoints R T := fun g => Subtype.ext (by
      have h1 : (β ^ (Multiplicative.toAdd g).val) y.1 = y.1 := congr_arg Subtype.val (hy g)
      change (β ^ (Multiplicative.toAdd g).val) y.1⁻¹ = y.1⁻¹
      rw [map_inv, h1])
    have : Subsingleton (MulAction.fixedPoints R T) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact hy'_ne (congr_arg Subtype.val (Subsingleton.elim (⟨y', hy'_fix⟩ : MulAction.fixedPoints R T) ⟨y, hy⟩))
  have h02 : Nat.card (MulAction.fixedPoints R T) = 0 ∨ Nat.card (MulAction.fixedPoints R T) = 2 := by omega
  rcases h02 with h0 | h2
  · rw [h0] at hmod
    have hdvd6 : r ∣ 2 * 3 := Nat.modEq_zero_iff_dvd.mp hmod
    rcases hr.dvd_mul.mp hdvd6 with h2' | h3'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2') hrodd
    · exact (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).mp h3'
  · rw [h2] at hmod
    have hdvd4 : r ∣ 4 := (Nat.modEq_iff_dvd' (by decide : 2 ≤ 6)).mp hmod.symm
    have : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from hdvd4)
    exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp this) hrodd

end PGroupStructure

/-! ## Section 3: Presentation Uniqueness for Order-48 `Q_8`-by-`S_3` Extensions -/

section Q8S3Presentation

private def q8AutX : QuaternionGroup 2 → QuaternionGroup 2
  | QuaternionGroup.a 0 => QuaternionGroup.a 0
  | QuaternionGroup.a 1 => QuaternionGroup.xa 0
  | QuaternionGroup.a 2 => QuaternionGroup.a 2
  | QuaternionGroup.a 3 => QuaternionGroup.xa 2
  | QuaternionGroup.xa 0 => QuaternionGroup.xa 3
  | QuaternionGroup.xa 1 => QuaternionGroup.a 3
  | QuaternionGroup.xa 2 => QuaternionGroup.xa 1
  | QuaternionGroup.xa 3 => QuaternionGroup.a 1

private def q8AutT : QuaternionGroup 2 → QuaternionGroup 2
  | QuaternionGroup.a 0 => QuaternionGroup.a 0
  | QuaternionGroup.a 1 => QuaternionGroup.a 3
  | QuaternionGroup.a 2 => QuaternionGroup.a 2
  | QuaternionGroup.a 3 => QuaternionGroup.a 1
  | QuaternionGroup.xa 0 => QuaternionGroup.xa 1
  | QuaternionGroup.xa 1 => QuaternionGroup.xa 0
  | QuaternionGroup.xa 2 => QuaternionGroup.xa 3
  | QuaternionGroup.xa 3 => QuaternionGroup.xa 2

private lemma q8AutX_mul (q₁ q₂ : QuaternionGroup 2) : q8AutX (q₁ * q₂) = q8AutX q₁ * q8AutX q₂ := by
  revert q₁ q₂; decide

private lemma q8AutT_mul (q₁ q₂ : QuaternionGroup 2) : q8AutT (q₁ * q₂) = q8AutT q₁ * q8AutT q₂ := by
  revert q₁ q₂; decide

private def q8Mul48 (tw : Bool) (p₁ p₂ : QuaternionGroup 2 × ZMod 3 × ZMod 2) :
    QuaternionGroup 2 × ZMod 3 × ZMod 2 :=
  let q₂' := if p₁.2.2 = 0 then p₂.1 else q8AutT p₂.1
  let q₂'' := match p₁.2.1.val with
    | 0 => q₂'
    | 1 => q8AutX q₂'
    | _ => q8AutX (q8AutX q₂')
  let q_tw := if p₁.2.2 = 1 ∧ p₂.2.2 = 1 ∧ tw then QuaternionGroup.a 2 else 1
  (p₁.1 * q₂'' * q_tw, p₁.2.1 + (if p₁.2.2 = 0 then p₂.2.1 else -p₂.2.1), p₁.2.2 + p₂.2.2)

private lemma q8s3_rel {G : Type*} [Group G] (i j k x t : G)
    (hi_4 : i ^ 4 = 1) (hj_sq : j ^ 2 = i ^ 2) (_hk_eq : i * j = k) (_hji : j * i = i ^ 2 * k)
    (hx_3 : x ^ 3 = 1) (hx_i : x * i * x⁻¹ = j) (hx_j : x * j * x⁻¹ = k)
    (ht_x : t * x * t⁻¹ = x⁻¹) (ht_i : t * i * t⁻¹ = i⁻¹) :
    x * k * x⁻¹ = i ∧ t * j * t⁻¹ = k⁻¹ ∧ t * k * t⁻¹ = j⁻¹ ∧
    i ^ 2 * j = j * i ^ 2 ∧ i ^ 2 * x = x * i ^ 2 ∧ i ^ 2 * t = t * i ^ 2 := by
  have hz_inv : (i ^ 2)⁻¹ = i ^ 2 := (eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact hi_4)).symm
  have hx_k : x * k * x⁻¹ = i := by
    have h1 : x * (x * (x * i * x⁻¹) * x⁻¹) * x⁻¹ = x ^ 3 * i * (x ^ 3)⁻¹ := by
      rw [pow_three]; group
    rw [hx_i, hx_j, hx_3] at h1; simpa using h1
  have ht_j : t * j * t⁻¹ = k⁻¹ := by
    have hx_inv_i : x⁻¹ * i * x = k := by
      calc x⁻¹ * i * x = x⁻¹ * (x * k * x⁻¹) * x := by rw [hx_k]
        _ = k := by group
    calc t * j * t⁻¹ = t * (x * i * x⁻¹) * t⁻¹ := by rw [hx_i]
      _ = (t * x * t⁻¹) * (t * i * t⁻¹) * (t * x * t⁻¹)⁻¹ := by group
      _ = x⁻¹ * i⁻¹ * x := by rw [ht_x, ht_i]; group
      _ = (x⁻¹ * i * x)⁻¹ := by group
      _ = k⁻¹ := by rw [hx_inv_i]
  have ht_k : t * k * t⁻¹ = j⁻¹ := by
    have hx_inv_j : x⁻¹ * k * x = j := by
      calc x⁻¹ * k * x = x⁻¹ * (x * j * x⁻¹) * x := by rw [hx_j]
        _ = j := by group
    calc t * k * t⁻¹ = t * (x * j * x⁻¹) * t⁻¹ := by rw [hx_j]
      _ = (t * x * t⁻¹) * (t * j * t⁻¹) * (t * x * t⁻¹)⁻¹ := by group
      _ = x⁻¹ * k⁻¹ * x := by rw [ht_x, ht_j]; group
      _ = (x⁻¹ * k * x)⁻¹ := by group
      _ = j⁻¹ := by rw [hx_inv_j]
  have hiz_j : i ^ 2 * j = j * i ^ 2 := by rw [← hj_sq, sq]; group
  have hiz_x : i ^ 2 * x = x * i ^ 2 := by
    have h1 : x * i ^ 2 * x⁻¹ = i ^ 2 := by rw [← conj_pow, hx_i, hj_sq]
    calc i ^ 2 * x = (x * i ^ 2 * x⁻¹) * x := by rw [h1]
      _ = x * i ^ 2 := by group
  have hiz_t : i ^ 2 * t = t * i ^ 2 := by
    have h1 : t * i ^ 2 * t⁻¹ = i ^ 2 := by rw [← conj_pow, ht_i, inv_pow, hz_inv]
    calc i ^ 2 * t = (t * i ^ 2 * t⁻¹) * t := by rw [h1]
      _ = t * i ^ 2 := by group
  exact ⟨hx_k, ht_j, ht_k, hiz_j, hiz_x, hiz_t⟩

private lemma q8s3_build {G : Type*} [Group G] [Finite G] (hcard : Nat.card G = 48)
    (i j k x t : G) (hi_sq_ne : i ^ 2 ≠ 1) (hi_4 : i ^ 4 = 1)
    (hj_sq : j ^ 2 = i ^ 2) (hk_eq : i * j = k) (hji : j * i = i ^ 2 * k)
    (hx_3 : x ^ 3 = 1) (hx_i : x * i * x⁻¹ = j) (hx_j : x * j * x⁻¹ = k)
    (ht_x : t * x * t⁻¹ = x⁻¹) (_ht_i : t * i * t⁻¹ = i⁻¹) :
    ∃ eval : QuaternionGroup 2 × ZMod 3 × ZMod 2 → G,
      Function.Bijective eval ∧
      (∀ q : QuaternionGroup 2, ∀ a : ZMod 3, ∀ b : ZMod 2,
        eval (q, a, b) = (match q with
          | QuaternionGroup.a m => i ^ m.val
          | QuaternionGroup.xa m => j * i ^ m.val) * x ^ a.val * t ^ b.val) := by
  have hi_ord : orderOf i = 4 := by
    have hdvd := orderOf_dvd_of_pow_eq_one hi_4
    have hne1 : orderOf i ≠ 1 := fun h => hi_sq_ne (by rw [orderOf_eq_one_iff.mp h, one_pow])
    have hne2 : orderOf i ≠ 2 := fun h => hi_sq_ne (h ▸ pow_orderOf_eq_one i)
    have hle := Nat.le_of_dvd (by decide) hdvd; have hpos := orderOf_pos i
    interval_cases (orderOf i) <;> simp_all
  have hi_inv : i⁻¹ = i ^ 3 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hi_4)).symm
  have hj_conj : j * i * j⁻¹ = i⁻¹ := by
    rw [hji, ← hk_eq, ← mul_assoc, ← pow_succ, ← hi_inv]; group
  have hj_not_i : j ∉ Subgroup.zpowers i := by
    rintro ⟨n, hn⟩
    have hcomm : j * i = i * j := by rw [← hn]; exact (Commute.zpow_left rfl n).eq
    have h1 : i ^ 2 * k = k := hji.symm.trans (hcomm.trans hk_eq)
    exact hi_sq_ne (mul_right_cancel (h1.trans (one_mul k).symm))
  let evQ : QuaternionGroup 2 →* G :=
    { toFun := fun
        | QuaternionGroup.a m => i ^ m.val
        | QuaternionGroup.xa m => j * i ^ m.val
      map_one' := by change i ^ (0 : ZMod 4).val = 1; simp
      map_mul' := fun q₁ q₂ => by
        have hi_add : ∀ a b : ZMod 4, i ^ (a + b).val = i ^ a.val * i ^ b.val := fun a b => by
          rw [ZMod.val_add, ← pow_add]
          have hmod := Nat.div_add_mod (a.val + b.val) 4
          conv_rhs => rw [← hmod, pow_add, pow_mul, hi_4, one_pow, one_mul]
        have hi_neg : ∀ a : ZMod 4, i ^ (-a).val = (i ^ a.val)⁻¹ := fun a => by
          apply eq_inv_of_mul_eq_one_left; rw [← hi_add, neg_add_cancel, ZMod.val_zero, pow_zero]
        have hi_sub : ∀ a b : ZMod 4, i ^ (b - a).val = (i ^ a.val)⁻¹ * i ^ b.val := fun a b => by
          rw [sub_eq_neg_add, hi_add, hi_neg]
        have hpow_conj : ∀ a : ZMod 4, i ^ a.val * j = j * (i ^ a.val)⁻¹ := fun a => by
          have hj_inv : j⁻¹ * i * j = i⁻¹ := by
            calc j⁻¹ * i * j = (j ^ 2)⁻¹ * (j * i * j⁻¹) * j ^ 2 := by rw [sq]; group
              _ = (i ^ 2)⁻¹ * i⁻¹ * i ^ 2 := by rw [hj_conj, hj_sq]
              _ = i⁻¹ := by rw [hi_inv]; group
          have hc : (j⁻¹ * i * j⁻¹⁻¹) ^ a.val = j⁻¹ * i ^ a.val * j⁻¹⁻¹ := conj_pow
          rw [inv_inv] at hc; rw [hj_inv, inv_pow] at hc
          calc i ^ a.val * j = j * (j⁻¹ * i ^ a.val * j) := by group
            _ = j * (i ^ a.val)⁻¹ := by rw [← hc]
        cases q₁ with
        | a a₁ =>
          cases q₂ with
          | a a₂ => exact hi_add a₁ a₂
          | xa a₂ =>
            change j * i ^ (a₂ - a₁).val = i ^ a₁.val * (j * i ^ a₂.val)
            rw [hi_sub, ← mul_assoc, ← hpow_conj, mul_assoc]
        | xa a₁ =>
          cases q₂ with
          | a a₂ => change j * i ^ (a₁ + a₂).val = (j * i ^ a₁.val) * i ^ a₂.val; rw [hi_add, mul_assoc]
          | xa a₂ =>
            change i ^ ((2 : ZMod 4) + a₂ - a₁).val = (j * i ^ a₁.val) * (j * i ^ a₂.val)
            rw [show (2 : ZMod 4) + a₂ - a₁ = (2 : ZMod 4) + (a₂ - a₁) by ring, hi_add, hi_sub]
            change i ^ 2 * ((i ^ a₁.val)⁻¹ * i ^ a₂.val) = _
            calc i ^ 2 * ((i ^ a₁.val)⁻¹ * i ^ a₂.val) = j ^ 2 * (i ^ a₁.val)⁻¹ * i ^ a₂.val := by rw [hj_sq]; group
              _ = j * (j * (i ^ a₁.val)⁻¹) * i ^ a₂.val := by rw [sq]; group
              _ = j * (i ^ a₁.val * j) * i ^ a₂.val := by rw [← hpow_conj]
              _ = (j * i ^ a₁.val) * (j * i ^ a₂.val) := by group }
  have hevQ_inj : Function.Injective evQ := fun q₁ q₂ hq => by
    have hi_inj : ∀ a b : ZMod 4, i ^ a.val = i ^ b.val → a = b := fun a b h => by
      have hmod := pow_eq_pow_iff_modEq.mp h
      rw [hi_ord, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
      exact ZMod.val_injective 4 hmod
    cases q₁ with
    | a a₁ =>
      cases q₂ with
      | a a₂ => exact congr_arg QuaternionGroup.a (hi_inj a₁ a₂ hq)
      | xa a₂ =>
        exfalso; apply hj_not_i
        have : j = i ^ a₁.val * (i ^ a₂.val)⁻¹ := by change i ^ a₁.val = j * i ^ a₂.val at hq; rw [hq]; group
        rw [this]; exact mul_mem (pow_mem (Subgroup.mem_zpowers i) _) (inv_mem (pow_mem (Subgroup.mem_zpowers i) _))
    | xa a₁ =>
      cases q₂ with
      | a a₂ =>
        exfalso; apply hj_not_i
        have : j = i ^ a₂.val * (i ^ a₁.val)⁻¹ := by change j * i ^ a₁.val = i ^ a₂.val at hq; rw [← hq]; group
        rw [this]; exact mul_mem (pow_mem (Subgroup.mem_zpowers i) _) (inv_mem (pow_mem (Subgroup.mem_zpowers i) _))
      | xa a₂ => exact congr_arg QuaternionGroup.xa (hi_inj a₁ a₂ (mul_left_cancel hq))
  let Q := evQ.range
  have hQ_card : Nat.card Q = 8 := by
    rw [← Nat.card_congr (MulEquiv.ofBijective evQ.rangeRestrict ⟨fun a b h => hevQ_inj (congr_arg Subtype.val h),
      evQ.rangeRestrict_surjective⟩).toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hx_ne1 : x ≠ 1 := fun h1 => hj_not_i (by
    have : j = i := by rw [← hx_i, h1]; simp
    rw [this]; exact Subgroup.mem_zpowers i)
  have hx_ord : orderOf x = 3 := orderOf_eq_prime hx_3 hx_ne1
  have hQ_disj_x : Q ⊓ Subgroup.zpowers x = ⊥ := by
    have hd1 : Nat.card (Q ⊓ Subgroup.zpowers x : Subgroup G) ∣ 8 := hQ_card ▸ Subgroup.card_dvd_of_le inf_le_left
    have hd2 : Nat.card (Q ⊓ Subgroup.zpowers x : Subgroup G) ∣ 3 := by
      have : Nat.card (Subgroup.zpowers x) = 3 := by rw [Nat.card_zpowers, hx_ord]
      exact this ▸ Subgroup.card_dvd_of_le inf_le_right
    have h1 := Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 8 3) hd1 hd2
    rw [eq_bot_iff]; intro g hg
    exact congr_arg Subtype.val ((Nat.card_eq_one_iff_unique.mp h1).1.elim (⟨g, hg⟩ : (Q ⊓ Subgroup.zpowers x : Subgroup G)) 1)
  have hQ_x_norm : ∀ g ∈ Q, x * g * x⁻¹ ∈ Q := by
    rintro _ ⟨q, rfl⟩
    have hiQ : i ∈ Q := ⟨QuaternionGroup.a 1, by
      change i ^ (1 : ZMod 4).val = i; rw [show (1 : ZMod 4).val = 1 by decide, pow_one]⟩
    have hjQ : j ∈ Q := ⟨QuaternionGroup.xa 0, by change j * i ^ (0 : ZMod 4).val = j; simp⟩
    have hkQ : k ∈ Q := hk_eq ▸ mul_mem hiQ hjQ
    have hpow : ∀ n : ℕ, x * i ^ n * x⁻¹ ∈ Q := fun n => by
      rw [← conj_pow, hx_i]; exact pow_mem hjQ n
    cases q with
    | a m => exact hpow m.val
    | xa m =>
      change x * (j * i ^ m.val) * x⁻¹ ∈ Q
      have : x * (j * i ^ m.val) * x⁻¹ = (x * j * x⁻¹) * (x * i ^ m.val * x⁻¹) := by group
      rw [this, hx_j]; exact mul_mem hkQ (hpow m.val)
  have hQ_xinv_norm : ∀ g ∈ Q, x⁻¹ * g * x ∈ Q := fun g hg => by
    have h1 := hQ_x_norm _ (hQ_x_norm g hg)
    have heq : x⁻¹ * g * x = x * (x * g * x⁻¹) * x⁻¹ := by
      have hx2 : x * x * x = 1 := by simpa [pow_three, mul_assoc] using hx_3
      calc x⁻¹ * g * x = (x * x * x) * x⁻¹ * g * x * (x * x * x)⁻¹ := by rw [hx2, one_mul, inv_one, mul_one]
        _ = x * (x * g * x⁻¹) * x⁻¹ := by group
    exact heq ▸ h1
  have hQX_set : ∀ g ∈ Q ⊔ Subgroup.zpowers x, ∃ q ∈ Q, ∃ a : ZMod 3, g = q * x ^ a.val := by
    let W : Subgroup G :=
      { carrier := {g | ∃ q ∈ Q, ∃ a : ZMod 3, g = q * x ^ a.val}
        one_mem' := ⟨1, Q.one_mem, 0, by simp⟩
        mul_mem' {u v} hu hv := by
          rcases hu with ⟨q₁, hq₁, a₁, rfl⟩; rcases hv with ⟨q₂, hq₂, a₂, rfl⟩
          have hconj : ∀ n : ℕ, x ^ n * q₂ * (x ^ n)⁻¹ ∈ Q := fun n => by
            induction n with
            | zero => simpa using hq₂
            | succ n ih =>
              have heq : x ^ (n + 1) * q₂ * (x ^ (n + 1))⁻¹ = x * (x ^ n * q₂ * (x ^ n)⁻¹) * x⁻¹ := by
                rw [pow_succ']; group
              rw [heq]; exact hQ_x_norm _ ih
          have hx_add : x ^ a₁.val * x ^ a₂.val = x ^ (a₁ + a₂).val := by
            rw [← pow_add, ZMod.val_add]
            have hmod := Nat.div_add_mod (a₁.val + a₂.val) 3
            conv_lhs => rw [← hmod, pow_add, pow_mul, hx_3, one_pow, one_mul]
          refine ⟨q₁ * (x ^ a₁.val * q₂ * (x ^ a₁.val)⁻¹), mul_mem hq₁ (hconj a₁.val), a₁ + a₂, ?_⟩
          rw [← hx_add]; group
        inv_mem' {u} hu := by
          rcases hu with ⟨q, hq, a, rfl⟩
          have hconj : ∀ n : ℕ, ∀ r ∈ Q, (x ^ n)⁻¹ * r * x ^ n ∈ Q := fun n => by
            induction n with
            | zero => intro r hr; simpa using hr
            | succ n ih =>
              intro r hr
              have heq : (x ^ (n + 1))⁻¹ * r * x ^ (n + 1) = (x ^ n)⁻¹ * (x⁻¹ * r * x) * x ^ n := by
                rw [pow_succ']; group
              rw [heq]; exact ih _ (hQ_xinv_norm _ hr)
          have hx_neg : (x ^ a.val)⁻¹ = x ^ (-a).val :=
            (eq_inv_of_mul_eq_one_left (by
              rw [← pow_add]
              have h1 : ((-a).val + a.val) % 3 = 0 := by
                rw [← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
              have hmod := Nat.div_add_mod ((-a).val + a.val) 3
              rw [h1, add_zero] at hmod
              rw [← hmod, pow_mul, hx_3, one_pow])).symm
          refine ⟨(x ^ a.val)⁻¹ * q⁻¹ * x ^ a.val, hconj a.val q⁻¹ (inv_mem hq), -a, ?_⟩
          rw [← hx_neg]; group }
    have hle : Q ⊔ Subgroup.zpowers x ≤ W := sup_le
      (fun q hq => ⟨q, hq, 0, by simp⟩)
      (Subgroup.zpowers_le.mpr ⟨1, Q.one_mem, 1, by
        rw [ZMod.val_one 3, pow_one, one_mul]⟩)
    exact fun g hg => hle hg
  have ht_not_QX : t ∉ Q ⊔ Subgroup.zpowers x := fun htQX => by
    rcases hQX_set t htQX with ⟨q, hq, a, ht_eq⟩
    have hcomm_Q : t * x * t⁻¹ * x⁻¹ ∈ Q := by
      rw [ht_eq]
      have h1 : (q * x ^ a.val) * x * (q * x ^ a.val)⁻¹ * x⁻¹ = q * (x * q⁻¹ * x⁻¹) := by
        have hx_comm : x ^ a.val * x * (x ^ a.val)⁻¹ = x := by
          rw [← pow_succ, pow_succ']; group
        calc (q * x ^ a.val) * x * (q * x ^ a.val)⁻¹ * x⁻¹
            = q * (x ^ a.val * x * (x ^ a.val)⁻¹) * q⁻¹ * x⁻¹ := by group
          _ = q * x * q⁻¹ * x⁻¹ := by rw [hx_comm]
          _ = q * (x * q⁻¹ * x⁻¹) := by group
      rw [h1]; exact mul_mem hq (hQ_x_norm _ (inv_mem hq))
    rw [ht_x] at hcomm_Q
    have hx2 : x⁻¹ * x⁻¹ = x := by
      have h1 : x⁻¹ * x⁻¹ * x⁻¹ = (x ^ 3)⁻¹ := by rw [pow_three]; group
      rw [hx_3, inv_one] at h1
      calc x⁻¹ * x⁻¹ = (x⁻¹ * x⁻¹ * x⁻¹) * x := by group
        _ = x := by rw [h1, one_mul]
    rw [hx2] at hcomm_Q
    have hx1 : x = 1 := by
      have : x ∈ Q ⊓ Subgroup.zpowers x := ⟨hcomm_Q, Subgroup.mem_zpowers x⟩
      rwa [hQ_disj_x, Subgroup.mem_bot] at this
    exact hx_ne1 hx1
  let eval : QuaternionGroup 2 × ZMod 3 × ZMod 2 → G := fun p => evQ p.1 * x ^ p.2.1.val * t ^ p.2.2.val
  have heval_inj : Function.Injective eval := fun ⟨q₁, a₁, b₁⟩ ⟨q₂, a₂, b₂⟩ h => by
    have hb_eq : b₁ = b₂ := by
      fin_cases b₁ <;> fin_cases b₂
      · rfl
      · exfalso; apply ht_not_QX
        change evQ q₁ * x ^ a₁.val * t ^ (0 : ZMod 2).val = evQ q₂ * x ^ a₂.val * t ^ (1 : ZMod 2).val at h
        rw [ZMod.val_zero, ZMod.val_one 2, pow_zero, pow_one, mul_one] at h
        have : t = (evQ q₂ * x ^ a₂.val)⁻¹ * (evQ q₁ * x ^ a₁.val) := by rw [h]; group
        rw [this]
        exact mul_mem (inv_mem (mul_mem (Subgroup.mem_sup_left ⟨q₂, rfl⟩) (Subgroup.mem_sup_right (pow_mem (Subgroup.mem_zpowers x) _))))
          (mul_mem (Subgroup.mem_sup_left ⟨q₁, rfl⟩) (Subgroup.mem_sup_right (pow_mem (Subgroup.mem_zpowers x) _)))
      · exfalso; apply ht_not_QX
        change evQ q₁ * x ^ a₁.val * t ^ (1 : ZMod 2).val = evQ q₂ * x ^ a₂.val * t ^ (0 : ZMod 2).val at h
        rw [ZMod.val_zero, ZMod.val_one 2, pow_zero, pow_one, mul_one] at h
        have : t = (evQ q₁ * x ^ a₁.val)⁻¹ * (evQ q₂ * x ^ a₂.val) := by rw [← h]; group
        rw [this]
        exact mul_mem (inv_mem (mul_mem (Subgroup.mem_sup_left ⟨q₁, rfl⟩) (Subgroup.mem_sup_right (pow_mem (Subgroup.mem_zpowers x) _))))
          (mul_mem (Subgroup.mem_sup_left ⟨q₂, rfl⟩) (Subgroup.mem_sup_right (pow_mem (Subgroup.mem_zpowers x) _)))
      · rfl
    subst hb_eq
    have h1 : evQ q₁ * x ^ a₁.val = evQ q₂ * x ^ a₂.val := mul_right_cancel h
    have h2 : (evQ q₂)⁻¹ * evQ q₁ = x ^ a₂.val * (x ^ a₁.val)⁻¹ := by
      calc (evQ q₂)⁻¹ * evQ q₁ = (evQ q₂)⁻¹ * (evQ q₁ * x ^ a₁.val) * (x ^ a₁.val)⁻¹ := by group
        _ = (evQ q₂)⁻¹ * (evQ q₂ * x ^ a₂.val) * (x ^ a₁.val)⁻¹ := by rw [h1]
        _ = x ^ a₂.val * (x ^ a₁.val)⁻¹ := by group
    have hq_mem : (evQ q₂)⁻¹ * evQ q₁ ∈ Q := mul_mem (inv_mem ⟨q₂, rfl⟩) ⟨q₁, rfl⟩
    have hx_mem : x ^ a₂.val * (x ^ a₁.val)⁻¹ ∈ Subgroup.zpowers x :=
      mul_mem (pow_mem (Subgroup.mem_zpowers x) _) (inv_mem (pow_mem (Subgroup.mem_zpowers x) _))
    have hmem : (evQ q₂)⁻¹ * evQ q₁ ∈ Q ⊓ Subgroup.zpowers x := ⟨hq_mem, h2 ▸ hx_mem⟩
    rw [hQ_disj_x, Subgroup.mem_bot] at hmem
    have hq_eq : q₁ = q₂ := hevQ_inj (inv_mul_eq_one.mp hmem).symm
    have ha_eq : a₁ = a₂ := by
      have hx_eq : x ^ a₁.val = x ^ a₂.val := (mul_inv_eq_one.mp (h2.symm.trans hmem)).symm
      have hmod := pow_eq_pow_iff_modEq.mp hx_eq
      rw [hx_ord, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
      exact ZMod.val_injective 3 hmod
    exact Prod.ext hq_eq (Prod.ext ha_eq rfl)
  have hcard_dom : Nat.card (QuaternionGroup 2 × ZMod 3 × ZMod 2) = Nat.card G := by
    rw [hcard, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, QuaternionGroup.card, ZMod.card, ZMod.card]
  exact ⟨eval, bijective_of_injective_of_card_eq heval_inj hcard_dom, fun _ _ _ => rfl⟩

private lemma q8s3_mul_law {G : Type*} [Group G]
    (i j k x t : G) (hi_4 : i ^ 4 = 1)
    (hj_sq : j ^ 2 = i ^ 2) (hk_eq : i * j = k) (hji : j * i = i ^ 2 * k)
    (hx_3 : x ^ 3 = 1) (hx_i : x * i * x⁻¹ = j) (hx_j : x * j * x⁻¹ = k)
    (ht_x : t * x * t⁻¹ = x⁻¹) (ht_i : t * i * t⁻¹ = i⁻¹)
    (tw : Bool) (ht2 : t ^ 2 = if tw then i ^ 2 else 1)
    (eval : QuaternionGroup 2 × ZMod 3 × ZMod 2 → G)
    (heval : ∀ q a b, eval (q, a, b) = (match q with
      | QuaternionGroup.a m => i ^ m.val
      | QuaternionGroup.xa m => j * i ^ m.val) * x ^ a.val * t ^ b.val) :
    ∀ p₁ p₂, eval (q8Mul48 tw p₁ p₂) = eval p₁ * eval p₂ := by
  obtain ⟨_, ht_j, _, _, hiz_x, _⟩ :=
    q8s3_rel i j k x t hi_4 hj_sq hk_eq hji hx_3 hx_i hx_j ht_x ht_i
  have hi_inv : i⁻¹ = i ^ 3 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hi_4)).symm
  let evQ : QuaternionGroup 2 → G := fun
    | QuaternionGroup.a m => i ^ m.val
    | QuaternionGroup.xa m => j * i ^ m.val
  have hevQ_mul : ∀ q₁ q₂, evQ (q₁ * q₂) = evQ q₁ * evQ q₂ := by
    have hi_add : ∀ a b : ZMod 4, i ^ (a + b).val = i ^ a.val * i ^ b.val := fun a b => by
      rw [ZMod.val_add, ← pow_add]
      have hmod := Nat.div_add_mod (a.val + b.val) 4
      conv_rhs => rw [← hmod, pow_add, pow_mul, hi_4, one_pow, one_mul]
    have hi_neg : ∀ a : ZMod 4, i ^ (-a).val = (i ^ a.val)⁻¹ := fun a => by
      apply eq_inv_of_mul_eq_one_left; rw [← hi_add, neg_add_cancel, ZMod.val_zero, pow_zero]
    have hi_sub : ∀ a b : ZMod 4, i ^ (b - a).val = (i ^ a.val)⁻¹ * i ^ b.val := fun a b => by
      rw [sub_eq_neg_add, hi_add, hi_neg]
    have hj_conj : j * i * j⁻¹ = i⁻¹ := by
      rw [hji, ← hk_eq, ← mul_assoc, ← pow_succ, ← hi_inv]; group
    have hpow_conj : ∀ a : ZMod 4, i ^ a.val * j = j * (i ^ a.val)⁻¹ := fun a => by
      have hj_inv : j⁻¹ * i * j = i⁻¹ := by
        calc j⁻¹ * i * j = (j ^ 2)⁻¹ * (j * i * j⁻¹) * j ^ 2 := by rw [sq]; group
          _ = (i ^ 2)⁻¹ * i⁻¹ * i ^ 2 := by rw [hj_conj, hj_sq]
          _ = i⁻¹ := by rw [hi_inv]; group
      have hc : (j⁻¹ * i * j⁻¹⁻¹) ^ a.val = j⁻¹ * i ^ a.val * j⁻¹⁻¹ := conj_pow
      rw [inv_inv] at hc; rw [hj_inv, inv_pow] at hc
      calc i ^ a.val * j = j * (j⁻¹ * i ^ a.val * j) := by group
        _ = j * (i ^ a.val)⁻¹ := by rw [← hc]
    intro q₁ q₂
    cases q₁ with
    | a a₁ =>
      cases q₂ with
      | a a₂ => exact hi_add a₁ a₂
      | xa a₂ =>
        change j * i ^ (a₂ - a₁).val = i ^ a₁.val * (j * i ^ a₂.val)
        rw [hi_sub, ← mul_assoc, ← hpow_conj, mul_assoc]
    | xa a₁ =>
      cases q₂ with
      | a a₂ => change j * i ^ (a₁ + a₂).val = (j * i ^ a₁.val) * i ^ a₂.val; rw [hi_add, mul_assoc]
      | xa a₂ =>
        change i ^ ((2 : ZMod 4) + a₂ - a₁).val = (j * i ^ a₁.val) * (j * i ^ a₂.val)
        rw [show (2 : ZMod 4) + a₂ - a₁ = (2 : ZMod 4) + (a₂ - a₁) by ring, hi_add, hi_sub]
        change i ^ 2 * ((i ^ a₁.val)⁻¹ * i ^ a₂.val) = _
        calc i ^ 2 * ((i ^ a₁.val)⁻¹ * i ^ a₂.val) = j ^ 2 * (i ^ a₁.val)⁻¹ * i ^ a₂.val := by rw [hj_sq]; group
          _ = j * (j * (i ^ a₁.val)⁻¹) * i ^ a₂.val := by rw [sq]; group
          _ = j * (i ^ a₁.val * j) * i ^ a₂.val := by rw [← hpow_conj]
          _ = (j * i ^ a₁.val) * (j * i ^ a₂.val) := by group
  have hz4 : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
  have hz3 : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have hz2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have hev_a1 : evQ (QuaternionGroup.a 1) = i := by change i ^ 1 = i; simp
  have hev_a2 : evQ (QuaternionGroup.a 2) = i ^ 2 := rfl
  have hev_a3 : evQ (QuaternionGroup.a 3) = i⁻¹ := hi_inv.symm
  have hev_xa0 : evQ (QuaternionGroup.xa 0) = j := by change j * i ^ 0 = j; simp
  have hev_xa3 : evQ (QuaternionGroup.xa 3) = k := by
    have : (QuaternionGroup.xa 3 : QuaternionGroup 2) = QuaternionGroup.a 1 * QuaternionGroup.xa 0 := by decide
    rw [this, hevQ_mul, hev_a1, hev_xa0, hk_eq]
  have hev_xa1 : evQ (QuaternionGroup.xa 1) = k⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hev_xa3, ← hevQ_mul (QuaternionGroup.xa 1) (QuaternionGroup.xa 3)]
    have h1 : (QuaternionGroup.xa 1 : QuaternionGroup 2) * QuaternionGroup.xa 3 = QuaternionGroup.a 0 := by decide
    rw [h1]; change i ^ 0 = 1; simp
  have hx_conj : ∀ q : QuaternionGroup 2, x * evQ q * x⁻¹ = evQ (q8AutX q) := fun q => by
    have hgen : ∀ q₁ q₂, (x * evQ q₁ * x⁻¹ = evQ (q8AutX q₁)) →
        (x * evQ q₂ * x⁻¹ = evQ (q8AutX q₂)) →
        x * evQ (q₁ * q₂) * x⁻¹ = evQ (q8AutX (q₁ * q₂)) := fun q₁ q₂ h₁ h₂ => by
      rw [hevQ_mul, q8AutX_mul, hevQ_mul, ← h₁, ← h₂]; group
    have h1 : x * evQ (QuaternionGroup.a 1) * x⁻¹ = evQ (q8AutX (QuaternionGroup.a 1)) := by
      rw [hev_a1]; exact hx_i.trans hev_xa0.symm
    have h2 : x * evQ (QuaternionGroup.xa 0) * x⁻¹ = evQ (q8AutX (QuaternionGroup.xa 0)) := by
      rw [hev_xa0]; exact hx_j.trans hev_xa3.symm
    cases q with
    | a m =>
      rcases hz4 m with rfl | rfl | rfl | rfl
      · change x * i ^ 0 * x⁻¹ = i ^ 0; simp
      · exact h1
      · have hq : (QuaternionGroup.a 2 : QuaternionGroup 2) = QuaternionGroup.a 1 * QuaternionGroup.a 1 := by decide
        rw [hq]; exact hgen (QuaternionGroup.a 1) (QuaternionGroup.a 1) h1 h1
      · have hq : (QuaternionGroup.a 3 : QuaternionGroup 2) = (QuaternionGroup.a 1 * QuaternionGroup.a 1) * QuaternionGroup.a 1 := by decide
        rw [hq]
        exact hgen (QuaternionGroup.a 1 * QuaternionGroup.a 1) (QuaternionGroup.a 1)
          (hgen (QuaternionGroup.a 1) (QuaternionGroup.a 1) h1 h1) h1
    | xa m =>
      rcases hz4 m with rfl | rfl | rfl | rfl
      · exact h2
      · have hq : (QuaternionGroup.xa 1 : QuaternionGroup 2) = QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by decide
        rw [hq]; exact hgen (QuaternionGroup.xa 0) (QuaternionGroup.a 1) h2 h1
      · have hq : (QuaternionGroup.xa 2 : QuaternionGroup 2) = QuaternionGroup.xa 0 * (QuaternionGroup.a 1 * QuaternionGroup.a 1) := by decide
        rw [hq]
        exact hgen (QuaternionGroup.xa 0) (QuaternionGroup.a 1 * QuaternionGroup.a 1)
          h2 (hgen (QuaternionGroup.a 1) (QuaternionGroup.a 1) h1 h1)
      · have hq : (QuaternionGroup.xa 3 : QuaternionGroup 2) = QuaternionGroup.xa 0 * ((QuaternionGroup.a 1 * QuaternionGroup.a 1) * QuaternionGroup.a 1) := by decide
        rw [hq]
        exact hgen (QuaternionGroup.xa 0) ((QuaternionGroup.a 1 * QuaternionGroup.a 1) * QuaternionGroup.a 1)
          h2 (hgen (QuaternionGroup.a 1 * QuaternionGroup.a 1) (QuaternionGroup.a 1)
            (hgen (QuaternionGroup.a 1) (QuaternionGroup.a 1) h1 h1) h1)
  have ht_conj : ∀ q : QuaternionGroup 2, t * evQ q * t⁻¹ = evQ (q8AutT q) := fun q => by
    have hgen : ∀ q₁ q₂, (t * evQ q₁ * t⁻¹ = evQ (q8AutT q₁)) →
        (t * evQ q₂ * t⁻¹ = evQ (q8AutT q₂)) →
        t * evQ (q₁ * q₂) * t⁻¹ = evQ (q8AutT (q₁ * q₂)) := fun q₁ q₂ h₁ h₂ => by
      rw [hevQ_mul, q8AutT_mul, hevQ_mul, ← h₁, ← h₂]; group
    have h1 : t * evQ (QuaternionGroup.a 1) * t⁻¹ = evQ (q8AutT (QuaternionGroup.a 1)) := by
      rw [hev_a1]; exact ht_i.trans hev_a3.symm
    have h2 : t * evQ (QuaternionGroup.xa 0) * t⁻¹ = evQ (q8AutT (QuaternionGroup.xa 0)) := by
      rw [hev_xa0]; exact ht_j.trans hev_xa1.symm
    cases q with
    | a m =>
      rcases hz4 m with rfl | rfl | rfl | rfl
      · change t * i ^ 0 * t⁻¹ = i ^ 0; simp
      · exact h1
      · have hq : (QuaternionGroup.a 2 : QuaternionGroup 2) = QuaternionGroup.a 1 * QuaternionGroup.a 1 := by decide
        rw [hq]; exact hgen (QuaternionGroup.a 1) (QuaternionGroup.a 1) h1 h1
      · have hq : (QuaternionGroup.a 3 : QuaternionGroup 2) = (QuaternionGroup.a 1 * QuaternionGroup.a 1) * QuaternionGroup.a 1 := by decide
        rw [hq]
        exact hgen (QuaternionGroup.a 1 * QuaternionGroup.a 1) (QuaternionGroup.a 1)
          (hgen (QuaternionGroup.a 1) (QuaternionGroup.a 1) h1 h1) h1
    | xa m =>
      rcases hz4 m with rfl | rfl | rfl | rfl
      · exact h2
      · have hq : (QuaternionGroup.xa 1 : QuaternionGroup 2) = QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by decide
        rw [hq]; exact hgen (QuaternionGroup.xa 0) (QuaternionGroup.a 1) h2 h1
      · have hq : (QuaternionGroup.xa 2 : QuaternionGroup 2) = QuaternionGroup.xa 0 * (QuaternionGroup.a 1 * QuaternionGroup.a 1) := by decide
        rw [hq]
        exact hgen (QuaternionGroup.xa 0) (QuaternionGroup.a 1 * QuaternionGroup.a 1)
          h2 (hgen (QuaternionGroup.a 1) (QuaternionGroup.a 1) h1 h1)
      · have hq : (QuaternionGroup.xa 3 : QuaternionGroup 2) = QuaternionGroup.xa 0 * ((QuaternionGroup.a 1 * QuaternionGroup.a 1) * QuaternionGroup.a 1) := by decide
        rw [hq]
        exact hgen (QuaternionGroup.xa 0) ((QuaternionGroup.a 1 * QuaternionGroup.a 1) * QuaternionGroup.a 1)
          h2 (hgen (QuaternionGroup.a 1 * QuaternionGroup.a 1) (QuaternionGroup.a 1)
            (hgen (QuaternionGroup.a 1) (QuaternionGroup.a 1) h1 h1) h1)
  have hx_add : ∀ a₁ a₂ : ZMod 3, x ^ (a₁ + a₂).val = x ^ a₁.val * x ^ a₂.val := fun a₁ a₂ => by
    rw [ZMod.val_add, ← pow_add]
    have hmod := Nat.div_add_mod (a₁.val + a₂.val) 3
    conv_rhs => rw [← hmod, pow_add, pow_mul, hx_3, one_pow, one_mul]
  have hx_neg : ∀ a : ZMod 3, x ^ (-a).val = (x ^ a.val)⁻¹ := fun a => by
    apply eq_inv_of_mul_eq_one_left; rw [← hx_add, neg_add_cancel, ZMod.val_zero, pow_zero]
  rintro ⟨q₁, a₁, b₁⟩ ⟨q₂, a₂, b₂⟩
  rw [heval, heval, heval]
  dsimp only [q8Mul48]
  set q₂' : QuaternionGroup 2 := if b₁ = 0 then q₂ else q8AutT q₂
  set q₂'' : QuaternionGroup 2 := match a₁.val with
    | 0 => q₂'
    | 1 => q8AutX q₂'
    | _ => q8AutX (q8AutX q₂')
  set q_tw : QuaternionGroup 2 := if b₁ = 1 ∧ b₂ = 1 ∧ tw then QuaternionGroup.a 2 else 1
  set a₂' : ZMod 3 := if b₁ = 0 then a₂ else -a₂
  change evQ (q₁ * q₂'' * q_tw) * x ^ (a₁ + a₂').val * t ^ (b₁ + b₂).val =
    (evQ q₁ * x ^ a₁.val * t ^ b₁.val) * (evQ q₂ * x ^ a₂.val * t ^ b₂.val)
  rw [hevQ_mul, hevQ_mul, hx_add]
  have hmove_t : t ^ b₁.val * evQ q₂ = evQ q₂' * t ^ b₁.val := by
    dsimp only [q₂']
    rcases hz2 b₁ with rfl | rfl
    · simp
    · have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
      have hne : (1 : ZMod 2) ≠ 0 := by decide
      simp only [hne, ↓reduceIte, h1, pow_one]
      rw [← ht_conj q₂]; group
  have hmove_x : x ^ a₁.val * evQ q₂' = evQ q₂'' * x ^ a₁.val := by
    dsimp only [q₂'']
    rcases hz3 a₁ with rfl | rfl | rfl
    · simp
    · change x ^ 1 * evQ q₂' = evQ (q8AutX q₂') * x ^ 1
      rw [pow_one, ← hx_conj q₂']; group
    · change x ^ 2 * evQ q₂' = evQ (q8AutX (q8AutX q₂')) * x ^ 2
      rw [sq, ← hx_conj (q8AutX q₂'), ← hx_conj q₂']; group
  have hmove_tx : t ^ b₁.val * x ^ a₂.val = x ^ a₂'.val * t ^ b₁.val := by
    dsimp only [a₂']
    rcases hz2 b₁ with rfl | rfl
    · simp
    · have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
      have hne : (1 : ZMod 2) ≠ 0 := by decide
      simp only [hne, ↓reduceIte, h1, pow_one, hx_neg]
      have hconj : t * x ^ a₂.val * t⁻¹ = (x ^ a₂.val)⁻¹ := by rw [← conj_pow, ht_x, inv_pow]
      calc t * x ^ a₂.val = (t * x ^ a₂.val * t⁻¹) * t := by group
        _ = (x ^ a₂.val)⁻¹ * t := by rw [hconj]
  have hmove_tw : evQ q_tw * (x ^ a₁.val * x ^ a₂'.val) * t ^ (b₁ + b₂).val =
      (x ^ a₁.val * x ^ a₂'.val) * (t ^ b₁.val * t ^ b₂.val) := by
    dsimp only [q_tw]
    have hev_one : evQ 1 = 1 := by change i ^ (0 : ZMod 4).val = 1; simp
    have hz_comm_x : ∀ n : ℕ, i ^ 2 * x ^ n = x ^ n * i ^ 2 := fun n => (Commute.pow_right hiz_x n).eq
    rcases hz2 b₁ with rfl | rfl <;> rcases hz2 b₂ with rfl | rfl
    · simp [hev_one]
    · simp [hev_one]
    · simp [hev_one]
    · have h1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
      have hsum : ((1 : ZMod 2) + 1).val = 0 := by decide
      simp only [true_and, h1, pow_one, hsum, pow_zero, mul_one, ← sq, ht2]
      cases tw
      · simp [hev_one]
      · simp only [↓reduceIte, hev_a2]
        calc i ^ 2 * (x ^ a₁.val * x ^ a₂'.val) = (i ^ 2 * x ^ a₁.val) * x ^ a₂'.val := by group
          _ = (x ^ a₁.val * i ^ 2) * x ^ a₂'.val := by rw [hz_comm_x]
          _ = x ^ a₁.val * (i ^ 2 * x ^ a₂'.val) := by group
          _ = x ^ a₁.val * (x ^ a₂'.val * i ^ 2) := by rw [hz_comm_x]
          _ = x ^ a₁.val * x ^ a₂'.val * i ^ 2 := by group
  calc evQ q₁ * evQ q₂'' * evQ q_tw * (x ^ a₁.val * x ^ a₂'.val) * t ^ (b₁ + b₂).val
      = evQ q₁ * evQ q₂'' * (evQ q_tw * (x ^ a₁.val * x ^ a₂'.val) * t ^ (b₁ + b₂).val) := by group
    _ = evQ q₁ * evQ q₂'' * ((x ^ a₁.val * x ^ a₂'.val) * (t ^ b₁.val * t ^ b₂.val)) := by rw [hmove_tw]
    _ = evQ q₁ * (evQ q₂'' * x ^ a₁.val) * (x ^ a₂'.val * t ^ b₁.val) * t ^ b₂.val := by group
    _ = evQ q₁ * (x ^ a₁.val * evQ q₂') * (t ^ b₁.val * x ^ a₂.val) * t ^ b₂.val := by rw [← hmove_x, ← hmove_tx]
    _ = evQ q₁ * x ^ a₁.val * (evQ q₂' * t ^ b₁.val) * x ^ a₂.val * t ^ b₂.val := by group
    _ = evQ q₁ * x ^ a₁.val * (t ^ b₁.val * evQ q₂) * x ^ a₂.val * t ^ b₂.val := by rw [← hmove_t]
    _ = (evQ q₁ * x ^ a₁.val * t ^ b₁.val) * (evQ q₂ * x ^ a₂.val * t ^ b₂.val) := by group

/-- **Q8-by-S3 Presentation Uniqueness**: any two groups of order `48` with elements `(i, j, k, x, t)`
satisfying the exact `Q_8`-by-`S_3` conjugation relations and the same sign `t^2 ∈ {1, i^2}` are
isomorphic. -/
theorem mulEquiv_of_Q8_S3_presentation {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (hcard₁ : Nat.card G₁ = 48) (hcard₂ : Nat.card G₂ = 48)
    (i₁ j₁ k₁ x₁ t₁ : G₁) (i₂ j₂ k₂ x₂ t₂ : G₂)
    (hi₁_sq_ne : i₁ ^ 2 ≠ 1) (hi₁_4 : i₁ ^ 4 = 1)
    (hj₁_sq : j₁ ^ 2 = i₁ ^ 2) (hk₁_eq : i₁ * j₁ = k₁) (hji₁ : j₁ * i₁ = i₁ ^ 2 * k₁)
    (hx₁_3 : x₁ ^ 3 = 1) (hx₁_i : x₁ * i₁ * x₁⁻¹ = j₁) (hx₁_j : x₁ * j₁ * x₁⁻¹ = k₁)
    (ht₁_x : t₁ * x₁ * t₁⁻¹ = x₁⁻¹) (ht₁_i : t₁ * i₁ * t₁⁻¹ = i₁⁻¹)
    (hi₂_sq_ne : i₂ ^ 2 ≠ 1) (hi₂_4 : i₂ ^ 4 = 1)
    (hj₂_sq : j₂ ^ 2 = i₂ ^ 2) (hk₂_eq : i₂ * j₂ = k₂) (hji₂ : j₂ * i₂ = i₂ ^ 2 * k₂)
    (hx₂_3 : x₂ ^ 3 = 1) (hx₂_i : x₂ * i₂ * x₂⁻¹ = j₂) (hx₂_j : x₂ * j₂ * x₂⁻¹ = k₂)
    (ht₂_x : t₂ * x₂ * t₂⁻¹ = x₂⁻¹) (ht₂_i : t₂ * i₂ * t₂⁻¹ = i₂⁻¹)
    (ht_match : (t₁ ^ 2 = 1 ∧ t₂ ^ 2 = 1) ∨ (t₁ ^ 2 = i₁ ^ 2 ∧ t₂ ^ 2 = i₂ ^ 2)) :
    Nonempty (G₁ ≃* G₂) := by
  obtain ⟨eval₁, hbij₁, hev₁⟩ :=
    q8s3_build hcard₁ i₁ j₁ k₁ x₁ t₁ hi₁_sq_ne hi₁_4 hj₁_sq hk₁_eq hji₁ hx₁_3 hx₁_i hx₁_j ht₁_x ht₁_i
  obtain ⟨eval₂, hbij₂, hev₂⟩ :=
    q8s3_build hcard₂ i₂ j₂ k₂ x₂ t₂ hi₂_sq_ne hi₂_4 hj₂_sq hk₂_eq hji₂ hx₂_3 hx₂_i hx₂_j ht₂_x ht₂_i
  let e₁ := Equiv.ofBijective eval₁ hbij₁
  let e₂ := Equiv.ofBijective eval₂ hbij₂
  rcases ht_match with ⟨ht₁, ht₂⟩ | ⟨ht₁, ht₂⟩
  · have hm₁ := q8s3_mul_law i₁ j₁ k₁ x₁ t₁ hi₁_4 hj₁_sq hk₁_eq hji₁ hx₁_3 hx₁_i hx₁_j ht₁_x ht₁_i false (by simp [ht₁]) eval₁ hev₁
    have hm₂ := q8s3_mul_law i₂ j₂ k₂ x₂ t₂ hi₂_4 hj₂_sq hk₂_eq hji₂ hx₂_3 hx₂_i hx₂_j ht₂_x ht₂_i false (by simp [ht₂]) eval₂ hev₂
    refine ⟨{ (e₁.symm.trans e₂) with map_mul' := fun u v => ?_ }⟩
    obtain ⟨p₁, rfl⟩ := e₁.surjective u; obtain ⟨p₂, rfl⟩ := e₁.surjective v
    change e₂ (e₁.symm (eval₁ p₁ * eval₁ p₂)) = e₂ (e₁.symm (eval₁ p₁)) * e₂ (e₁.symm (eval₁ p₂))
    rw [← hm₁ p₁ p₂]; change eval₂ (e₁.symm (e₁ (q8Mul48 false p₁ p₂))) = eval₂ (e₁.symm (e₁ p₁)) * eval₂ (e₁.symm (e₁ p₂))
    rw [e₁.symm_apply_apply, e₁.symm_apply_apply, e₁.symm_apply_apply, hm₂]
  · have hm₁ := q8s3_mul_law i₁ j₁ k₁ x₁ t₁ hi₁_4 hj₁_sq hk₁_eq hji₁ hx₁_3 hx₁_i hx₁_j ht₁_x ht₁_i true (by simp [ht₁]) eval₁ hev₁
    have hm₂ := q8s3_mul_law i₂ j₂ k₂ x₂ t₂ hi₂_4 hj₂_sq hk₂_eq hji₂ hx₂_3 hx₂_i hx₂_j ht₂_x ht₂_i true (by simp [ht₂]) eval₂ hev₂
    refine ⟨{ (e₁.symm.trans e₂) with map_mul' := fun u v => ?_ }⟩
    obtain ⟨p₁, rfl⟩ := e₁.surjective u; obtain ⟨p₂, rfl⟩ := e₁.surjective v
    change e₂ (e₁.symm (eval₁ p₁ * eval₁ p₂)) = e₂ (e₁.symm (eval₁ p₁)) * e₂ (e₁.symm (eval₁ p₂))
    rw [← hm₁ p₁ p₂]; change eval₂ (e₁.symm (e₁ (q8Mul48 true p₁ p₂))) = eval₂ (e₁.symm (e₁ p₁)) * eval₂ (e₁.symm (e₁ p₂))
    rw [e₁.symm_apply_apply, e₁.symm_apply_apply, e₁.symm_apply_apply, hm₂]

end Q8S3Presentation


end Rukolaine.Proofs
