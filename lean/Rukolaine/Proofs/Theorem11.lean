/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module
public import Rukolaine.Proofs.ArtinBrauer
public import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.Complex
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.DoubleCosetRank
import Mathlib.GroupTheory.GroupAction.FixedPoints

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Subgroup Finset
namespace Rukolaine.Proofs

def fixedCosetCount {G : Type*} [Group G] [Finite G] (H : Subgroup G) (g : G) : ℕ :=
  Nat.card {x : G ⧸ H // g • x = x}

private theorem fixed_coset {G : Type*} [Group G] (H : Subgroup G) (g t : G) :
    t⁻¹*g*t ∈ H ↔ g • (QuotientGroup.mk t : G ⧸ H) = QuotientGroup.mk t := by
  change _ ↔ (QuotientGroup.mk (g*t) : G ⧸ H) = QuotientGroup.mk t
  rw [eq_comm (a := (QuotientGroup.mk (g*t) : G ⧸ H)), QuotientGroup.eq, mul_assoc]

/-- The value of the induced trivial character is the number of fixed left cosets. -/
theorem ind_triv_fixedCosetCount {G : Type*} [Group G] [Finite G] (H : Subgroup G) (g : G) :
    indChar H (trivChar H) g = fixedCosetCount H g := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  let := Fintype.ofFinite (G ⧸ H)
  let E : G ≃ (G ⧸ H) × H := Subgroup.groupEquivQuotientProdSubgroup
  have hE (t : G) : (E t).1 = QuotientGroup.mk t := rfl
  unfold indChar
  change _ * (∑ t : G, if _ : t⁻¹*g*t ∈ H then (1:ℂ) else 0) = _
  have hs : (∑ t : G, if _ : t⁻¹*g*t ∈ H then (1:ℂ) else 0) =
      ∑ v : (G ⧸ H) × H, if g • v.1 = v.1 then (1:ℂ) else 0 := by
    apply Fintype.sum_equiv E
    intro t
    simp only [hE, fixed_coset, dite_eq_ite]
  rw [hs, Fintype.sum_prod_type]
  change (Nat.card H : ℂ)⁻¹ * (∑ x : G ⧸ H, ∑ _ : H, if g • x = x then (1:ℂ) else 0) = _
  simp only [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum, Finset.sum_boole]
  rw [← Nat.card_eq_fintype_card, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  simp [fixedCosetCount,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem fixedCosetCount_not_dvd {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (x : P) : ¬ p ∣ fixedCosetCount (P : Subgroup G) x.val := by
  classical
  let S := zpowers (x:G)
  have hS : IsPGroup p S := P.isPGroup'.of_injective
    (Subgroup.inclusion (zpowers_le.mpr x.prop)) (Subgroup.inclusion_injective _)
  let H := (P : Subgroup G)
  have hfix : MulAction.fixedPoints S (G ⧸ H) = {v : G ⧸ H | (x:G) • v = v} := by
    ext q
    constructor
    · intro h; exact h ⟨x,mem_zpowers _⟩
    · intro h t
      obtain ⟨k,hk⟩ := t.prop
      change (t.val:G) • q = q
      rw [← hk]; exact MulAction.mem_fixedBy_zpow h k
  have h := hS.card_modEq_card_fixedPoints (G ⧸ H)
  rw [hfix] at h
  intro hd
  exact P.not_dvd_index (Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr hd)))

private theorem ind_of_stable {G : Type*} [Group G] [Finite G] {p : ℕ} (P : Sylow p G)
    {θ : P → ℂ} (hθ : θ ∈ fusionLattice P) (x : P) :
    indChar (P : Subgroup G) θ x = indChar (P : Subgroup G) (trivChar P) x * θ x := by
  classical
  unfold indChar
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with h
  · have he := hθ.2 x ⟨_,h⟩ a⁻¹ (by simp)
    simpa [trivChar] using he.symm
  · simp

private def virtualSubring (G : Type*) [Group G] : Subring (G → ℂ) where
  __ := charRing G
  one_mem' := trivChar_mem_charRing G
  mul_mem' := charRing_mul_mem

private theorem integer_geometric_interpolation {G : Type*} [Group G] (w : virtualSubring G)
  (s : Finset ℕ) : ∃ b : virtualSubring G, ∀ x : G,
    w.val x * b.val x = (∏ v ∈ s, (v:ℂ)) - ∏ v ∈ s, ((v:ℂ) - w.val x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert v s hv ih =>
    obtain ⟨b,hb⟩ := ih
    let c : virtualSubring G := (∏ i ∈ s, (i : virtualSubring G)) - w*b
    refine ⟨(v : virtualSubring G)*b+c,fun x => ?_⟩
    simp only [Finset.prod_insert hv]
    have hval : c.val x = (∏ i ∈ s, (i : ℂ)) - w.val x * b.val x := by simp [c]
    change w.val x * ((v : ℂ)*b.val x + c.val x) = _
    rw [hval]
    linear_combination ((v : ℂ) - w.val x) * hb x


/-- A prime-power element acts on Sylow cosets with a number of fixed cosets
congruent to the Sylow index, even when the element is outside the chosen Sylow. -/
theorem fixedCount_unit_of_pElement {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) {g : G} (hg : IsPElement p g) : ¬ p ∣ fixedCosetCount (P : Subgroup G) g := by
  obtain ⟨k,hk⟩ := hg
  let S := zpowers g
  have hS : IsPGroup p S := IsPGroup.of_card ((Nat.card_zpowers _).trans hk)
  let H := (P : Subgroup G)
  have he : MulAction.fixedPoints S (G ⧸ H) = {v : G ⧸ H | g • v = v} := by
    ext q
    constructor
    · intro h; exact h ⟨g,mem_zpowers _⟩
    · rintro h ⟨_,k,hk⟩
      subst hk
      exact MulAction.mem_fixedBy_zpow h k
  have hc := hS.card_modEq_card_fixedPoints (G ⧸ H)
  rw [he] at hc
  intro hd
  exact P.not_dvd_index (Nat.modEq_zero_iff_dvd.mp (hc.trans (Nat.modEq_zero_iff_dvd.mpr hd)))

theorem ind_pgroup_vanishes {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (C : Subgroup G) (hC : IsPGroup p C) (μ : C → ℂ) {g : G} (hg : ¬ IsPElement p g) :
    indChar C μ g = 0 := by
  classical
  have hn (x : G) : x⁻¹*g*x ∉ C := by
    intro he
    obtain ⟨n,hn⟩ := hC.exists_orderOf_eq_pow ⟨_,he⟩
    apply hg
    refine ⟨n,?_⟩
    have hr : orderOf (x⁻¹*g*x) = p^n := (orderOf_injective C.subtype C.subtype_injective ⟨_,he⟩).trans hn
    have hconj := (MulAut.conj x⁻¹).orderOf_eq g
    simpa [MulAut.conj_apply] using hconj.symm.trans (by simpa [MulAut.conj_apply] using hr)
  simp [indChar,hn]

/-- Multiplication by the Sylow permutation character times a virtual character
is a prime-to-p multiple of the indicator of the p-elements. -/
theorem exists_sylow_projector {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) :
    ∃ (m : ℕ) (b : G → ℂ), ¬ p ∣ m ∧ b ∈ charRing G ∧
      ∀ g, indChar (P : Subgroup G) (trivChar P) g * b g = if IsPElement p g then (m:ℂ) else 0 := by
  classical
  let := Fintype.ofFinite G
  let n := fixedCosetCount (P : Subgroup G)
  let S := (Finset.univ.filter (IsPElement p)).image n
  let w : virtualSubring G := ⟨indChar (P : Subgroup G) (trivChar P),
    indChar_mem_charRing _ (trivChar_mem_charRing P)⟩
  obtain ⟨b,hb⟩ := integer_geometric_interpolation w S
  refine ⟨∏ v ∈ S, v, b.val, ?_, b.prop, fun g => ?_⟩
  · intro hd
    obtain ⟨u,hu,hd⟩ := (Prime.dvd_finsetProd_iff (Fact.out : p.Prime).prime id).mp hd
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    exact fixedCount_unit_of_pElement P (Finset.mem_filter.mp hx).2 hd
  · split_ifs with hg
    · have hi : n g ∈ S := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩)
      have h := hb g
      rw [Finset.prod_eq_zero (f := fun v : ℕ => (v:ℂ) - w.val g) hi (by
        change (n g:ℂ) - indChar _ _ g = 0; rw [ind_triv_fixedCosetCount]; exact sub_self _), sub_zero] at h
      simpa using h
    · rw [ind_pgroup_vanishes _ P.isPGroup' _ hg,zero_mul]

/-- Integer-coefficient interpolation cleared of all denominators. -/
private theorem lift_from_counts {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) {θ : P → ℂ} (hθ : θ ∈ fusionLattice P) :
    ∃ (m : ℤ) (χ : G → ℂ), ¬ (p : ℤ) ∣ m ∧ χ ∈ charRing G ∧
      resChar (P : Subgroup G) χ = (m : ℂ) • θ := by
  classical
  let := Fintype.ofFinite P
  let n (x : P) := fixedCosetCount (P : Subgroup G) x.val
  let S : Finset ℕ := Finset.univ.image n
  let w : virtualSubring G := ⟨indChar (P : Subgroup G) (trivChar P),
    indChar_mem_charRing _ (trivChar_mem_charRing P)⟩
  let α := indChar (P : Subgroup G) θ
  have ha : α ∈ charRing G := indChar_mem_charRing _ hθ.1
  have hw (x : P) : w.val x = (n x : ℂ) := ind_triv_fixedCosetCount _ _
  obtain ⟨b,hb⟩ := integer_geometric_interpolation w S
  let m : ℕ := ∏ v ∈ S, v
  refine ⟨m,b.val * α,?_,charRing_mul_mem b.prop ha,?_⟩
  · exact_mod_cast (show ¬ p ∣ m by
      intro h
      obtain ⟨k,hk,hd⟩ := (Prime.dvd_finsetProd_iff ((Fact.out : p.Prime).prime) id).mp h
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hk
      exact fixedCosetCount_not_dvd P x hd)
  · ext x
    have he := hb x
    rw [Finset.prod_eq_zero (f := fun v : ℕ => (v:ℂ) - w.val x) (Finset.mem_image_of_mem n (Finset.mem_univ x))
      (show (n x : ℂ) - w.val x = 0 by rw [hw,sub_self]), sub_zero] at he
    change b.val x * indChar (P : Subgroup G) θ x = (↑(↑m : ℤ) : ℂ) * θ x
    rw [ind_of_stable P hθ]
    change b.val x * (w.val x * θ x) = _
    rw [← mul_assoc,mul_comm (b.val x),he]
    simp [m]

theorem thm_1_1_step1_proved {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (P : Sylow p G) :
    (∀ χ ∈ charRing G, resChar (P : Subgroup G) χ ∈ fusionLattice P) ∧
    (∀ θ ∈ fusionLattice P, ∃ (m : ℤ) (χ : G → ℂ),
      ¬ (p : ℤ) ∣ m ∧ χ ∈ charRing G ∧ resChar (P : Subgroup G) χ = (m : ℂ) • θ) := by
  refine ⟨fun χ h => ⟨resChar_mem_charRing _ h, ?_⟩, fun θ h => lift_from_counts P h⟩
  intro x y g he
  exact (charRing_conj h x.val g).symm.trans (congrArg χ he)


private def generatedWithOne (G : Type*) [Group G] [Finite G] : AddSubgroup (G → ℂ) :=
  AddSubgroup.zmultiples (trivChar G) ⊔ cyclicIndSubgroup G

private theorem generatedWithOne_iff {G : Type*} [Group G] [Finite G] (χ : G → ℂ) :
    χ ∈ generatedWithOne G ↔ ∃ c : ℤ, χ - (c:ℂ) • trivChar G ∈ cyclicIndSubgroup G := by
  constructor
  · rintro h
    obtain ⟨_,⟨c,rfl⟩,a,ha,he⟩ := AddSubgroup.mem_sup.mp h
    refine ⟨c, ?_⟩
    have h' : c • trivChar G = (c:ℂ) • trivChar G := by ext x; simp [trivChar]
    rwa [← he, ← h', add_sub_cancel_left]
  · rintro ⟨c,h⟩
    apply AddSubgroup.mem_sup.mpr
    refine ⟨c • trivChar G, ⟨c,rfl⟩,_,h,?_⟩
    have h' : c • trivChar G = (c:ℂ) • trivChar G := by ext x; simp [trivChar]
    rw [h']; abel

private abbrev FourGroup := Multiplicative (Fin 2 → ZMod 2)

private lemma four_card : Nat.card FourGroup = 4 := by
  change Nat.card (Fin 2 → ZMod 2) = _
  norm_num

private lemma four_square (x : FourGroup) : x^2 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  ext i; simp [show (2:ZMod 2) = 0 by decide]

/-- At the identity an induced linear character has degree equal to the index. -/
theorem ind_linear_degree {G : Type*} [Group G] [Finite G] (H : Subgroup G) (μ : LinearChar H) :
    indChar H μ.toFunC 1 = (H.index : ℂ) := by
  classical
  let := Fintype.ofFinite G
  unfold indChar
  simp only [mul_one, inv_mul_cancel, H.one_mem, dite_true]
  change (Nat.card H : ℂ)⁻¹ * (∑ _ : G, (μ (1:H) : ℂ)) = _
  simp only [map_one,Units.val_one,sum_const,card_univ,nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card]
  have hc := H.card_mul_index
  rw [← hc, Nat.cast_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

private theorem ind_four_triv (H : Subgroup FourGroup) (g : FourGroup) :
    indChar H (trivChar H) g = if g ∈ H then (H.index : ℂ) else 0 := by
  classical
  unfold indChar
  have simpconj (x : FourGroup) : x⁻¹*g*x = g := by rw [mul_comm x⁻¹ g,mul_assoc,inv_mul_cancel,mul_one]
  simp only [simpconj,trivChar,Pi.one_apply]
  split_ifs
  · simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card]
    rw [← H.card_mul_index,Nat.cast_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  · simp

private theorem four_linear_generated (μ : LinearChar FourGroup) :
    μ.toFunC ∈ generatedWithOne FourGroup := by
  classical
  by_cases he : μ = 1
  · apply AddSubgroup.mem_sup_left
    exact ⟨1,by subst μ; change (1 : ℤ) • trivChar FourGroup = _; rw [one_zsmul]; rfl⟩
  have hr : Nat.card μ.range = 2 := by
    have := Finite.of_surjective _ μ.rangeRestrict_surjective
    have hd : Monoid.exponent μ.range ∣ 2 :=
      Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (by
        rintro ⟨_,x,rfl⟩
        exact Subtype.ext ((map_pow μ x 2).symm.trans ((congrArg μ (four_square x)).trans μ.map_one)))
    rw [IsCyclic.exponent_eq_card] at hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · have := (Nat.card_eq_one_iff_unique.mp h).1
      exact (he (MonoidHom.ext fun x => congrArg Subtype.val (Subsingleton.elim (μ.rangeRestrict x) 1))).elim
    · exact h
  have hi : μ.ker.index = 2 := (Subgroup.index_ker μ).trans hr
  have hker : Nat.card μ.ker = 2 := by have h := μ.ker.index_mul_card; rw [hi,four_card] at h; omega
  have hInd := indChar_mem_cyclicIndSubgroup_of_cyclic μ.ker (isCyclic_of_prime_card hker)
    (trivChar_mem_charRing _)
  apply (generatedWithOne_iff _).mpr
  refine ⟨-1,?_⟩
  convert hInd using 1
  ext g
  rw [ind_four_triv,Pi.sub_apply]
  change (μ g : ℂ) - ((-1 : ℤ) : ℂ) * 1 = _
  have hsq : (μ g : ℂ)^2 = 1 := by rw [← Units.val_pow_eq_pow_val,← map_pow,four_square,map_one,Units.val_one]
  by_cases h : g ∈ μ.ker
  · change μ g = 1 at h
    norm_num [h,MonoidHom.mem_ker,hi]
  · have hne : (μ g : ℂ) ≠ 1 := fun he => h (Units.ext he)
    have hv := (sq_eq_one_iff.mp hsq).resolve_left hne
    simp [h,hv]

theorem example_C2sq_hasPropertyR_proved :
    HasPropertyR (Multiplicative (Fin 2 → ZMod 2)) ∧
    trivChar (Multiplicative (Fin 2 → ZMod 2)) ∉ cyclicIndSubgroup (Multiplicative (Fin 2 → ZMod 2)) := by
  constructor
  · intro χ hχ
    apply (generatedWithOne_iff _).mp
    apply (show charRing FourGroup ≤ generatedWithOne FourGroup from ?_) hχ
    rw [charRing_eq_closure_linearChar_of_comm,AddSubgroup.closure_le]
    rintro _ ⟨μ,rfl⟩; exact four_linear_generated μ
  · intro htr
    have degEven {χ : FourGroup → ℂ} (h : χ ∈ cyclicIndSubgroup FourGroup) :
        ∃ k : ℤ, χ 1 = (2:ℂ) * k := by
      induction h using AddSubgroup.closure_induction with
      | mem χ h =>
        obtain ⟨C,hC,μ,rfl⟩ := h
        have hn : Nat.card C ∣ 2 := by
          rw [← IsCyclic.exponent_eq_card]
          exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (fun c => Subtype.ext (four_square c))
        have hi := C.card_mul_index
        rw [four_card] at hi
        rcases (Nat.dvd_prime Nat.prime_two).mp hn with hc | hc <;> rw [hc] at hi
        · refine ⟨2,?_⟩; rw [ind_linear_degree,show C.index = 4 by omega]; norm_num
        · refine ⟨1,?_⟩; rw [ind_linear_degree,show C.index = 2 by omega]; norm_num
      | zero => exact ⟨0,by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨k,hk⟩ := ha; obtain ⟨l,hl⟩ := hb
        exact ⟨k+l,by simp only [Pi.add_apply,hk,hl,Int.cast_add,mul_add]⟩
      | neg a _ ha =>
        obtain ⟨k,hk⟩ := ha; exact ⟨-k,by simp [hk]⟩
    obtain ⟨k,hk⟩ := degEven htr
    have : (1:ℤ) = 2*k := by exact_mod_cast (show (1:ℂ) = 2*k from hk)
    omega



private abbrev SymThree := Equiv.Perm (Fin 3)

private theorem symThree_from_local (h₂ : HasLocalFullCyclicInd SymThree 2)
    (h₃ : HasLocalFullCyclicInd SymThree 3)
    (hArt : (Nat.card SymThree : ℂ) • trivChar SymThree ∈ cyclicIndSubgroup SymThree) :
    HasPropertyR SymThree ∧ charRing SymThree = cyclicIndSubgroup SymThree := by
  have hc : Nat.card SymThree = 6 := by norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  have hle : charRing SymThree ≤ cyclicIndSubgroup SymThree := by
    intro χ hχ
    obtain ⟨α,hα,β,hβ,he⟩ := h₂ χ hχ
    obtain ⟨γ,hγ,δ,hδ,he'⟩ := h₃ β hβ
    have h6 := cyclicIndSubgroup_ideal_proved hδ hArt
    have hs : χ = α + (2:ℕ) • γ + δ * ((Nat.card SymThree : ℂ) • trivChar SymThree) := by
      rw [he,he',hc]
      ext g
      simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,nsmul_eq_mul,
        trivChar,Pi.one_apply,mul_one,Nat.cast_ofNat]
      change α g + (2:ℂ) * (γ g + 3*δ g) = α g + 2*γ g + δ g * 6
      ring
    rw [hs]
    exact add_mem (add_mem hα ((cyclicIndSubgroup _).nsmul_mem hγ 2)) h6
  exact ⟨fun χ hχ => ⟨0,by simpa using hle hχ⟩, le_antisymm hle (cyclicIndSubgroup_le_charRing _)⟩

private theorem symThree_sylows : (∀ P : Sylow 2 SymThree, IsCyclic P) ∧
    (∀ P : Sylow 3 SymThree, IsCyclic P) := by
  have hc : Nat.card SymThree = 6 := by norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  constructor <;> intro P
  · apply isCyclic_of_prime_card (p := 2)
    rw [P.card_eq_multiplicity,hc,show (6:ℕ) = 2*3 by decide,Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two,Nat.Prime.factorization Nat.prime_three]; norm_num
  · apply isCyclic_of_prime_card (p := 3)
    rw [P.card_eq_multiplicity,hc,show (6:ℕ) = 2*3 by decide,Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two,Nat.Prime.factorization Nat.prime_three]; norm_num

theorem example_S3_hasPropertyR_proved :
    HasPropertyR (Equiv.Perm (Fin 3)) ∧ charRing (Equiv.Perm (Fin 3)) = cyclicIndSubgroup (Equiv.Perm (Fin 3)) :=
  symThree_from_local (hasLocalFullCyclicInd_of_isCyclic_sylow Nat.prime_two _ (symThree_sylows.1 default))
    (hasLocalFullCyclicInd_of_isCyclic_sylow Nat.prime_three _ (symThree_sylows.2 default)) (artin_induction _)

section RankTools

open Matrix

private theorem choose_independent_columns {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (A : Matrix m n K) :
    ∃ j : Fin A.rank → n, LinearIndependent K (A.col ∘ j) := by
  classical
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' K A.col
  let := Fintype.ofInjective a ha
  have hc := (linearIndependent_iff_card_eq_finrank_span.mp hi)
  change Fintype.card κ = Module.finrank K (Submodule.span K (Set.range (A.col ∘ a))) at hc
  rw [hs,← A.rank_eq_finrank_span_cols] at hc
  let e : Fin A.rank ≃ κ := Fintype.equivOfCardEq (by simp [hc])
  exact ⟨a ∘ e,hi.comp _ e.injective⟩

private theorem rank_minor {K m n : Type*} [Field K] [Fintype m] [Fintype n] (A : Matrix m n K) :
    ∃ (i : Fin A.rank → m) (j : Fin A.rank → n), (A.submatrix i j).det ≠ 0 := by
  classical
  obtain ⟨j,hj⟩ := choose_independent_columns A
  let B := A.submatrix id j
  have hj' : LinearIndependent K B.transpose.row := hj
  have h := hj'.rank_matrix
  simp only [Fintype.card_fin] at h
  obtain ⟨i,hi⟩ := choose_independent_columns B.transpose
  let e : Fin A.rank ≃ Fin B.transpose.rank := finCongr h.symm
  let C := A.submatrix (i ∘ e) j
  have hc : LinearIndependent K C.row := hi.comp _ e.injective
  exact ⟨_,_, (C.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_row_iff_isUnit.mp hc)).ne_zero⟩

/-- Specializing matrix entries cannot increase rank relative to an injective
map from the same coefficient ring to a field. -/
theorem rank_specialization_le {R K L m n : Type*} [CommRing R] [Field K] [Field L]
    [Fintype m] [Fintype n] (f : R →+* K) (g : R →+* L) (hg : Function.Injective g)
    (A : Matrix m n R) : (A.map f).rank ≤ (A.map g).rank := by
  classical
  obtain ⟨i,j,h⟩ := rank_minor (A.map f)
  have hn : (A.submatrix i j).det ≠ 0 := by
    intro hc; apply h
    change (f.mapMatrix (A.submatrix i j)).det = 0
    rw [← f.map_det,hc,map_zero]
  have hn' : ((A.map g).submatrix i j).det ≠ 0 := by
    change (g.mapMatrix (A.submatrix i j)).det ≠ 0
    rw [← g.map_det]; exact fun he => hn (hg (he.trans g.map_zero.symm))
  simpa [Matrix.rank_of_det_ne_zero hn'] using (A.map g).rank_submatrix_le i j

private theorem rank_sum_le {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (A B : Matrix m n K) : (A+B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank,Matrix.rank,Matrix.rank,Matrix.mulVecLin_add]
  refine (Submodule.finrank_mono (show LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
    LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin from ?_)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨x,rfl⟩
  exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩


/-- If a matrix spans the range of a symmetric operator and every column lies
in the eigenspace for a nonzero scalar, its Gram matrix has the same rank as the
operator. This formulation also handles fields of characteristic two. -/
private theorem gram_rank_iff_column_range {K n m : Type*} [Field K] [Fintype n] [Fintype m]
    (E : Matrix n n K) (T : Matrix n m K) (s : K) (hs : s ≠ 0)
    (hE : E.transpose = E) (hEE : E*E = s • E) (hET : E*T = s • T) :
    (T.transpose*T).rank = E.rank ↔ LinearMap.range E.mulVecLin ≤ LinearMap.range T.mulVecLin := by
  classical
  have hsub : LinearMap.range T.mulVecLin ≤ LinearMap.range E.mulVecLin := by
    rintro _ ⟨x,rfl⟩
    refine ⟨s⁻¹ • T.mulVec x,?_⟩
    simp only [map_smul, Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hET,Matrix.smul_mulVec,
      inv_smul_smul₀ hs]
  have ht : T.rank ≤ E.rank := Submodule.finrank_mono hsub
  have hGe := (Matrix.rank_mul_le_right T.transpose T).trans ht
  constructor
  · intro h
    apply (Submodule.eq_of_le_of_finrank_le hsub ?_).ge
    change E.rank ≤ T.rank; rw [← h]; exact Matrix.rank_mul_le_right _ _
  · intro hr
    have hc (i : n) : E.col i ∈ LinearMap.range E.mulVecLin := by
      rw [Matrix.range_mulVecLin]; exact Submodule.subset_span ⟨_,rfl⟩
    choose f hf using fun i => hr (hc i)
    let S : Matrix m n K := fun j i => f i j
    have he : T*S = E := by
      ext j i
      exact congrFun (hf i) j
    have ht' : S.transpose*T.transpose = E := by rw [← Matrix.transpose_mul,he,hE]
    have hprod : S.transpose*(T.transpose*T)*S = E*E := by
      rw [← Matrix.mul_assoc S.transpose,ht',Matrix.mul_assoc,he]
    have heq : (E*E).rank = E.rank := by rw [hEE, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hs)]
    apply hGe.antisymm
    rw [← heq,← hprod]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- A matrix and its complementary scalar projection keep their ranks after
reduction at a prime at which the scalar is a unit. -/
private theorem rank_projector_specialize {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (E : Matrix n n ℤ) (s : ℤ) (hs : ¬ (p:ℤ) ∣ s)
    (h : (E.map (Int.castRingHom ℂ)).rank +
      (((s • (1 : Matrix n n ℤ)) - E).map (Int.castRingHom ℂ)).rank = Fintype.card n) :
    (E.map (Int.castRingHom (ZMod p))).rank = (E.map (Int.castRingHom ℂ)).rank := by
  let f := Int.castRingHom (ZMod p)
  let g := Int.castRingHom ℂ
  let B := s • (1 : Matrix n n ℤ) - E
  have hg : Function.Injective g := Int.cast_injective
  have h₁ := rank_specialization_le (K := ZMod p) (L := ℂ) f g hg E
  have h₂ := rank_specialization_le (K := ZMod p) (L := ℂ) f g hg B
  have he : E.map f + B.map f = (s : ZMod p) • (1 : Matrix n n (ZMod p)) := by
    ext i j
    change f (E i j) + f ((s • (1 : Matrix n n ℤ)) i j - E i j) = _
    by_cases h : i = j <;> simp [f,Matrix.smul_apply,smul_eq_mul,h]
  have hp : (s : ZMod p) ≠ 0 := fun hz => hs ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp hz)
  have h₃ := rank_sum_le (E.map f) (B.map f)
  rw [he,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hp),Matrix.rank_one] at h₃
  change (E.map g).rank + (B.map g).rank = _ at h
  exact h₁.antisymm (by omega)

end RankTools



section SylowGenerators

open Matrix
variable {G : Type*} [Group G] [Finite G] {p : ℕ} (P : Sylow p G)
variable {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Monoid.exponent P))

def indexedChar (i : DoubleCosetIdx P) : G → ℂ :=
  indChar i.subgroup (LinearChar.toFunC ((rootEncoding Monoid.exponent_ne_zero_of_finite hζ).comp i.hom))

private theorem indexedChar_sylow : indexedChar P hζ .sylow = indChar (P : Subgroup G) (trivChar P) := by
  unfold indexedChar
  congr 1
  funext x
  change ((rootEncoding Monoid.exponent_ne_zero_of_finite hζ) 1 : ℂˣ).val = 1
  rw [map_one,Units.val_one]

theorem indexedChar_mem (i : DoubleCosetIdx P) : indexedChar P hζ i ∈ charRing G :=
  indChar_mem_charRing _ (linearChar_mem_charRing _)

theorem indexedChar_zero_off (i : DoubleCosetIdx P) {x : G} (hx : ¬ IsPElement p x) [Fact p.Prime] :
    indexedChar P hζ i x = 0 := by
  apply ind_pgroup_vanishes _ _ _ hx
  cases i with
  | sylow => exact P.isPGroup'
  | cyclic c u => exact P.isPGroup'.of_injective (Subgroup.inclusion c.out.prop.1) (Subgroup.inclusion_injective _)

private theorem encode_linear_char {H : Type*} [Group H] (μ : LinearChar H)
    (he : ∀ x : H, x ^ Monoid.exponent P = 1) :
    ∃ u : H →* Multiplicative (ZMod (Monoid.exponent P)),
      (rootEncoding Monoid.exponent_ne_zero_of_finite hζ).comp u = μ := by
  let n := Monoid.exponent P
  have hn : NeZero n := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let z := (hζ.isUnit hn.out).unit
  let e := (hζ.isUnit_unit hn.out).zmodEquivZPowers.toMultiplicativeLeft
  have hmem (x : H) : μ x ∈ Subgroup.zpowers z := by
    have hh : (μ x : ℂ) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val,← map_pow,he,map_one,Units.val_one]
    obtain ⟨k,_,hk⟩ := hζ.eq_pow_of_pow_eq_one hh
    exact ⟨(k:ℤ),Units.ext (by simpa [z] using hk)⟩
  let ψ := μ.codRestrict (Subgroup.zpowers z) hmem
  refine ⟨e.symm.toMonoidHom.comp ψ,?_⟩
  apply MonoidHom.ext; intro x
  change ((e (e.symm (ψ x)) : Subgroup.zpowers z) : ℂˣ) = μ x
  rw [e.apply_symm_apply]; rfl

private def cyclicRows : AddSubgroup (G → ℂ) :=
  AddSubgroup.closure {χ | ∃ (c : MaxCyclicConjClass P)
    (u : c.rep →* Multiplicative (ZMod (Monoid.exponent P))), χ = indexedChar P hζ (.cyclic c u)}

private theorem cyclicRows_le : cyclicRows P hζ ≤ cyclicIndSubgroup G := by
  unfold cyclicRows; rw [AddSubgroup.closure_le]
  rintro _ ⟨c,u,rfl⟩
  exact AddSubgroup.subset_closure ⟨c.rep,c.out.prop.2.1,_,rfl⟩

private theorem zero_degree_cyclicRow [Fact p.Prime] (hnc : ¬ IsCyclic P)
    (c : MaxCyclicConjClass P) :
    p ∣ c.rep.index := by
  have hle : c.rep ≤ (P : Subgroup G) := c.out.prop.1
  let B := c.rep.subgroupOf (P : Subgroup G)
  obtain ⟨k,hk⟩ := P.isPGroup'.index B
  have hd : p ∣ B.index := by
    cases k with
    | zero =>
      have ht : B = ⊤ := Subgroup.index_eq_one.mp (by simpa using hk)
      have hcy : IsCyclic B := (Subgroup.subgroupOfEquivOfLe hle).isCyclic.mpr c.out.prop.2.1
      exact (hnc (Subgroup.topEquiv.isCyclic.mp (ht ▸ hcy))).elim
    | succ k => rw [hk,pow_succ]; exact dvd_mul_left _ _
  exact hd.trans (Subgroup.relIndex_dvd_index_of_le hle)

private theorem induce_linear_below_sylow
    (transport : ∀ (C : Subgroup G) (g : G) (μ : LinearChar C),
      ∃ ν : LinearChar (C.map (MulAut.conj g).toMonoidHom),
        indChar C μ.toFunC = indChar _ ν.toFunC)
    (C : Subgroup G) (hC : IsCyclic C) (hCP : C ≤ P) (μ : LinearChar C) :
    indChar C μ.toFunC ∈ cyclicRows P hζ := by
  classical
  obtain ⟨M,hCM,hM⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun H : Subgroup G => H ≤ P ∧ IsCyclic H) C ⟨hCP,hC⟩
  let m : MaxCyclicSubgroup P := ⟨M,hM.prop.1,hM.prop.2,
    fun D hMD hDP hD => hMD.antisymm (hM.2 ⟨hDP,hD⟩ hMD)⟩
  let c : MaxCyclicConjClass P := Quotient.mk _ m
  obtain ⟨g,hg⟩ : ∃ g : G, M.map (MulAut.conj g).toMonoidHom = c.rep :=
    Quotient.exact (show Quotient.mk _ m = Quotient.mk _ c.out from (Quotient.out_eq c).symm)
  have indM {ψ : M → ℂ} (hψ : ψ ∈ charRing M) : indChar M ψ ∈ cyclicRows P hζ := by
    have := hM.prop.2.isMulCommutative
    rw [charRing_eq_closure_linearChar_of_comm] at hψ
    induction hψ using AddSubgroup.closure_induction with
    | mem _ h =>
      obtain ⟨ξ,rfl⟩ := h
      obtain ⟨ν,he⟩ := transport M g ξ
      have htransfer : ∃ ν : LinearChar c.rep, indChar M ξ.toFunC = indChar c.rep ν.toFunC := by
        rw [← hg]; exact ⟨ν,he⟩
      obtain ⟨ν,he⟩ := htransfer
      obtain ⟨u,hu⟩ := encode_linear_char P hζ ν (fun x => by
        apply (Subgroup.inclusion_injective c.out.prop.1)
        change (Subgroup.inclusion c.out.prop.1) (x ^ Monoid.exponent P) = _
        exact (map_pow _ _ _).trans (Monoid.pow_exponent_eq_one _))
      exact AddSubgroup.subset_closure ⟨c,u,by rw [he,← hu]; rfl⟩
    | zero => rw [indChar_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [indChar_add]; exact add_mem ha hb
    | neg a _ ha => rw [indChar_neg]; exact neg_mem ha
  let L := C.subgroupOf M
  let φ := μ.comp (Subgroup.subgroupOfEquivOfLe hCM).toMonoidHom
  rw [← indChar_trans hCM]
  apply indM
  exact indChar_mem_charRing L (linearChar_mem_charRing φ)

private theorem induce_cyclic_sylow
    (transport : ∀ (C : Subgroup G) (g : G) (μ : LinearChar C),
      ∃ ν : LinearChar (C.map (MulAut.conj g).toMonoidHom),
        indChar C μ.toFunC = indChar _ ν.toFunC)
    {a : P → ℂ} (ha : a ∈ cyclicIndSubgroup P) : indChar (P : Subgroup G) a ∈ cyclicRows P hζ := by
  induction ha using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨C,hC,μ,rfl⟩ := h
    let D := C.map (P : Subgroup G).subtype
    let e := C.equivMapOfInjective (P : Subgroup G).subtype Subtype.val_injective
    let ν : LinearChar D := μ.comp e.symm.toMonoidHom
    have hle : D ≤ P := Subgroup.map_subtype_le C
    have hD : IsCyclic D := e.isCyclic.mp hC
    have he : D.subgroupOf (P : Subgroup G) = C := by
      change (C.map _).comap _ = C
      rw [Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]
    have hh := indChar_trans hle (LinearChar.toFunC ν)
    have hterm : indChar (D.subgroupOf (P : Subgroup G))
        (fun k => ν.toFunC ⟨k.val.val,k.prop⟩) = indChar C μ.toFunC := by
      ext x
      unfold indChar
      rw [Nat.card_congr (MulEquiv.subgroupCongr he).toEquiv]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : g⁻¹*x*g ∈ C
      · have h' : g⁻¹*x*g ∈ D.subgroupOf (P : Subgroup G) := he ▸ h
        simp only [h,h',dite_true]
        change (μ (e.symm (e ⟨g⁻¹*x*g,h⟩)) : ℂ) = _
        rw [e.symm_apply_apply]; rfl
      · have h' : g⁻¹*x*g ∉ D.subgroupOf (P : Subgroup G) := he ▸ h
        simp [h,h']
    change indChar (P : Subgroup G) (indChar _ _) = _ at hh
    rw [hterm] at hh
    rw [hh]
    exact induce_linear_below_sylow P hζ transport D hD hle ν
  | zero => rw [indChar_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [indChar_add]; exact add_mem hx hy
  | neg x _ hx => rw [indChar_neg]; exact neg_mem hx

end SylowGenerators

section IntegralCoordinates
open Matrix
abbrev IrChar (G : Type*) [Group G] := {χ : G → ℂ // IsIrredChar G χ}

private theorem ir_mem {G : Type*} [Group G] [Finite G] (i : IrChar G) : i.val ∈ charRing G := by
  rw [charRing_eq_closure_isIrredChar]; exact AddSubgroup.subset_closure i.prop

/-- The bilinear form on class functions, with inversion on its second input. -/
def innerBilin (G : Type*) [Group G] [Finite G] : (G → ℂ) →ₗ[ℂ] (G → ℂ) →ₗ[ℂ] ℂ where
  toFun χ := {
    toFun := charInner χ
    map_add' f g := by simp [charInner,mul_add,Finset.sum_add_distrib]
    map_smul' c f := by
      simp only [charInner,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      simp_rw [mul_left_comm _ c,← Finset.mul_sum,mul_left_comm _ c] }
  map_add' χ ψ := by
    apply LinearMap.ext; intro f
    change charInner (χ+ψ) f = charInner χ f + charInner ψ f
    simp [charInner,add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' c χ := by
    apply LinearMap.ext; intro f
    change charInner (c • χ) f = c * charInner χ f
    simp only [charInner,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,mul_left_comm _ c]

theorem charInner_swap {G : Type*} [Group G] [Finite G] (χ ψ : G → ℂ) :
    charInner χ ψ = charInner ψ χ := by
  unfold charInner
  let := Fintype.ofFinite G
  congr 1
  apply Fintype.sum_equiv (Equiv.inv G)
  intro g; simp [mul_comm]

def coeffZ {G : Type*} [Group G] [Finite G] (χ : G → ℂ) (i : IrChar G) : ℤ :=
  if h : ∃ c : ℤ, charInner χ i.val = c then h.choose else 0

def decodeZ {G : Type*} [Group G] [Fintype (IrChar G)] (v : IrChar G → ℤ) : G → ℂ :=
  ∑ i, (v i : ℂ) • i.val

theorem decodeZ_mem {G : Type*} [Group G] [Finite G] [Fintype (IrChar G)] (v : IrChar G → ℤ) :
    decodeZ v ∈ charRing G := by
  apply sum_mem
  intro i _
  convert (charRing G).zsmul_mem (ir_mem i) (v i) using 1
  ext; simp

/-- The three character-table identities used in the integral lattice calculation. -/
structure CharacterTableLaws (G : Type*) [Group G] [Finite G] [Fintype (IrChar G)] : Prop where
  orth : ∀ i j : IrChar G, charInner i.val j.val = if i = j then 1 else 0
  expansion : ∀ f : G → ℂ, (∀ g x, f (x*g*x⁻¹) = f g) →
    f = ∑ i : IrChar G, charInner f i.val • i.val
  integral : ∀ f ∈ charRing G, ∀ i : IrChar G, ∃ c : ℤ, charInner f i.val = (c:ℂ)

variable {G : Type*} [Group G] [Finite G] [Fintype (IrChar G)]

theorem characterTableLaws : CharacterTableLaws G where
  orth i j := by simpa [Subtype.ext_iff] using charInner_isIrredChar i.prop j.prop
  expansion f hf := by
    have h := classFunction_fourier_expansion hf
    convert! h using 2
    congr 1
    apply Subsingleton.elim
  integral f hf i := exists_int_charInner_of_mem_charRing hf i.prop

theorem coeffZ_spec (L : CharacterTableLaws G) {f : G → ℂ} (hf : f ∈ charRing G) (i : IrChar G) :
    (coeffZ f i : ℂ) = charInner f i.val := by
  rw [coeffZ,dite_eq_left (L.integral f hf i)]
  exact (L.integral f hf i).choose_spec.symm

theorem decodeZ_coeffZ (L : CharacterTableLaws G) {f : G → ℂ} (hf : f ∈ charRing G) :
    decodeZ (coeffZ f) = f := by
  unfold decodeZ; simp_rw [coeffZ_spec L hf]
  exact (L.expansion _ (charRing_conj hf)).symm

theorem pair_decodeZ (L : CharacterTableLaws G) (v : IrChar G → ℤ) (i : IrChar G) :
    charInner (decodeZ v) i.val = (v i : ℂ) := by
  change innerBilin G (∑ j, (v j : ℂ) • j.val) i.val = _
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  change (∑ j : IrChar G, (v j : ℂ) * charInner j.val i.val) = _
  simp [L.orth,mul_ite]

theorem coeffZ_decodeZ (L : CharacterTableLaws G) (v : IrChar G → ℤ) : coeffZ (decodeZ v) = v := by
  funext i
  exact_mod_cast (coeffZ_spec L (decodeZ_mem v) i).trans (pair_decodeZ L v i)

theorem pair_dot_coords (L : CharacterTableLaws G) {f h : G → ℂ}
    (hf : f ∈ charRing G) (hh : h ∈ charRing G) :
    charInner f h = ↑(∑ i : IrChar G, coeffZ f i * coeffZ h i : ℤ) := by
  conv_lhs => rhs; rw [← decodeZ_coeffZ L hh]
  change innerBilin G f (∑ j : IrChar G, (coeffZ h j : ℂ) • j.val) = _
  simp only [map_sum,map_smul,smul_eq_mul,Int.cast_sum,Int.cast_mul]
  apply sum_congr rfl; intro i _
  rw [coeffZ_spec L hf]
  change _ * charInner f i.val = _; ring

private def classEval (G : Type*) [Group G] : Matrix (ConjClasses G) (IrChar G) ℂ :=
  fun c i => i.val c.out

private lemma classEval_surj_inj (L : CharacterTableLaws G) :
    Function.Bijective (classEval G).mulVec := by
  classical
  have rep (i : IrChar G) (x : G) : i.val (ConjClasses.mk x).out = i.val x := by
    obtain ⟨a,ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
      (show ConjClasses.mk (ConjClasses.mk x).out = ConjClasses.mk x from Quotient.out_eq _))
    exact (charRing_conj (ir_mem i) _ a).symm.trans (congrArg i.val ha)
  constructor
  · change Function.Injective (classEval G).mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    change (classEval G).mulVec v = 0 at hv
    have hz : (∑ j : IrChar G, v j • j.val) = 0 := by
      ext x
      have hx := congrFun hv (ConjClasses.mk x)
      simpa [Matrix.mulVec,dotProduct,classEval,rep,mul_comm] using hx
    funext i
    have he := congrArg (fun f => innerBilin G f i.val) hz
    simp only [map_sum,map_smul,map_zero,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] at he
    change (∑ j : IrChar G, v j * charInner j.val i.val) = 0 at he
    simpa [L.orth,mul_ite] using he
  · intro u
    let f := fun x : G => u (ConjClasses.mk x)
    have hc (g x : G) : f (x*g*x⁻¹) = f g := by
      apply congrArg u
      exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨x,rfl⟩)).symm
    refine ⟨fun j => charInner f j.val, funext (fun c => ?_)⟩
    have he := congrFun (L.expansion f hc) c.out
    have hout : ConjClasses.mk c.out = c := Quotient.out_eq _
    simpa [classEval, Matrix.mulVec,dotProduct,f,hout,mul_comm] using he.symm


omit [Finite G] in
theorem decodeZ_add (a b : IrChar G → ℤ) :
    decodeZ (a+b) = decodeZ a + decodeZ b := by
  simp [decodeZ,Pi.add_apply,add_smul,Finset.sum_add_distrib]

omit [Finite G] in
theorem decodeZ_smul_int (s : ℤ) (a : IrChar G → ℤ) :
    decodeZ (s • a) = (s:ℂ) • decodeZ a := by
  simp [decodeZ,Pi.smul_apply, mul_smul, Finset.smul_sum]

def integerCharEquiv (L : CharacterTableLaws G) :
    (IrChar G → ℤ) ≃+ charRing G where
  toFun a := ⟨decodeZ a,decodeZ_mem a⟩
  invFun x := coeffZ x.val
  left_inv a := coeffZ_decodeZ L a
  right_inv x := Subtype.ext (decodeZ_coeffZ L x.prop)
  map_add' a b := Subtype.ext (decodeZ_add a b)

def modCoeff (p : ℕ) (f : G → ℂ) (i : IrChar G) : ZMod p := coeffZ f i

def redChar (p : ℕ) (L : CharacterTableLaws G) : charRing G →+ (IrChar G → ZMod p) :=
  (AddMonoidHom.pi fun i : IrChar G =>
    (Int.castAddHom (ZMod p)).comp (Pi.evalAddMonoidHom (fun _ : IrChar G => ℤ) i)).comp
    (integerCharEquiv L).symm.toAddMonoidHom

theorem eq_p_smul_of_red_zero {p : ℕ} [Fact p.Prime] (L : CharacterTableLaws G)
    {f : G → ℂ} (hf : f ∈ charRing G) (he : modCoeff p f = 0) :
    ∃ β ∈ charRing G, f = (p:ℂ) • β := by
  have hi (i : IrChar G) : (p:ℤ) ∣ coeffZ f i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun he i)
  choose v hv using hi
  refine ⟨decodeZ v, decodeZ_mem v,?_⟩
  have hh : coeffZ f = (p:ℤ) • v := funext hv
  rw [← decodeZ_coeffZ L hf, hh,decodeZ_smul_int,Int.cast_natCast]

private def charOp {G : Type*} [Group G] [Finite G] (e : G → ℂ) : Matrix (IrChar G) (IrChar G) ℤ :=
  fun i j => coeffZ (e*j.val) i

private theorem coeffZ_mul_decode (L : CharacterTableLaws G) {e : G → ℂ} (he : e ∈ charRing G)
    (v : IrChar G → ℤ) : coeffZ (e * decodeZ v) = (charOp e).mulVec v := by
  funext i
  have hsum : e * decodeZ v = ∑ j : IrChar G, (v j : ℂ) • (e*j.val) := by
    ext x; simp [decodeZ,Finset.mul_sum,mul_left_comm]
  apply Int.cast_injective (α := ℂ)
  rw [coeffZ_spec L (charRing_mul_mem he (decodeZ_mem v)), hsum]
  change innerBilin G (∑ j : IrChar G, (v j:ℂ) • (e*j.val)) i.val = _
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,charOp]
  apply sum_congr rfl; intro j _
  rw [coeffZ_spec L (charRing_mul_mem he (ir_mem j))]
  exact mul_comm _ _

private theorem table_charOp [Fintype (ConjClasses G)] (L : CharacterTableLaws G) {e : G → ℂ} (he : e ∈ charRing G) :
    classEval G * (charOp e).map (Int.castRingHom ℂ) =
    Matrix.diagonal (fun c : ConjClasses G => e c.out) * classEval G := by
  classical
  ext c j
  rw [Matrix.diagonal_mul]
  have h := congrFun (decodeZ_coeffZ L (charRing_mul_mem he (ir_mem j))) c.out
  simpa [decodeZ,Matrix.mul_apply, classEval,charOp,mul_comm] using h

private theorem rank_charOp (L : CharacterTableLaws G) {e : G → ℂ} (he : e ∈ charRing G) :
    ((charOp e).map (Int.castRingHom ℂ)).rank = Nat.card {c : ConjClasses G // e c.out ≠ 0} := by
  classical
  let := Fintype.ofFinite (ConjClasses G)
  have h := table_charOp L he
  have hb := classEval_surj_inj L
  have hv := Matrix.mulVec_surjective_iff_rank_eq_card.mp hb.surjective
  have hv' := (Matrix.mulVec_injective_iff.mp hb.injective).rank_matrix (M := (classEval G).transpose)
  rw [Matrix.rank_transpose] at hv'
  let M := (charOp e).map (Int.castRingHom ℂ)
  let D := Matrix.diagonal (fun c : ConjClasses G => e c.out)
  have a := Matrix.rank_mul_ge (classEval G) M
  have b := Matrix.rank_mul_ge D (classEval G)
  have c := Matrix.rank_mul_le_left D (classEval G)
  have d := Matrix.rank_mul_le_right (classEval G) M
  change classEval G * M = D * classEval G at h
  rw [h] at a d
  change M.rank = _
  have hD : D.rank = Nat.card {c : ConjClasses G // e c.out ≠ 0} := by
    rw [Nat.card_eq_fintype_card]; exact Matrix.rank_diagonal _
  omega

private theorem charOp_transpose (L : CharacterTableLaws G) {e : G → ℂ} (he : e ∈ charRing G)
    (hs : ∀ g : G, e g⁻¹ = e g) : (charOp e).transpose = charOp e := by
  ext i j
  change coeffZ (e*i.val) j = coeffZ (e*j.val) i
  apply Int.cast_injective (α := ℂ)
  rw [coeffZ_spec L (charRing_mul_mem he (ir_mem i)),coeffZ_spec L (charRing_mul_mem he (ir_mem j)),charInner_swap (e*j.val)]
  unfold charInner
  simp [hs,mul_left_comm,mul_assoc]

private theorem charOp_mul (L : CharacterTableLaws G) {a b : G → ℂ}
    (ha : a ∈ charRing G) (hb : b ∈ charRing G) : charOp (a*b) = charOp a * charOp b := by
  ext i j
  change coeffZ ((a*b)*j.val) i = (charOp a).mulVec (fun k => coeffZ (b*j.val) k) i
  rw [← coeffZ_mul_decode L ha, decodeZ_coeffZ L (charRing_mul_mem hb (ir_mem j)),mul_assoc]


private theorem charOp_one (L : CharacterTableLaws G) : charOp (trivChar G) = 1 := by
  classical
  ext i j
  apply Int.cast_injective (α := ℂ)
  change (coeffZ (trivChar G * j.val) i : ℂ) = _
  rw [coeffZ_spec L (charRing_mul_mem (trivChar_mem_charRing _) (ir_mem _))]
  change charInner (1*j.val) i.val = _
  rw [one_mul,L.orth]
  by_cases h : i = j <;> simp [Matrix.one_apply,h,Ne.symm]

private theorem charOp_sub (L : CharacterTableLaws G) {f g : G → ℂ} (hf : f ∈ charRing G)
    (hg : g ∈ charRing G) : charOp (f-g) = charOp f - charOp g := by
  ext i j
  let a : charRing G := ⟨f*j.val,charRing_mul_mem hf (ir_mem _)⟩
  let b : charRing G := ⟨g*j.val,charRing_mul_mem hg (ir_mem _)⟩
  have he := congrFun ((integerCharEquiv L).symm.map_sub a b) i
  change coeffZ ((f-g)*j.val) i = _
  rw [sub_mul]; exact he

private theorem charOp_smul (L : CharacterTableLaws G) (s : ℤ) {f : G → ℂ} (hf : f ∈ charRing G) :
    charOp (s • f) = s • charOp f := by
  ext i j
  let a : charRing G := ⟨f*j.val,charRing_mul_mem hf (ir_mem _)⟩
  have he := congrFun ((integerCharEquiv L).symm.toAddMonoidHom.map_zsmul s a) i
  change coeffZ ((s • f)*j.val) i = _
  rw [smul_mul_assoc]; exact he

omit [Finite G] [Fintype (IrChar G)] in
private theorem pClass_at_rep {p : ℕ} (c : ConjClasses G) :
    (∀ x ∈ c.carrier, IsPElement p x) ↔ IsPElement p c.out := by
  have hout : ConjClasses.mk c.out = c := Quotient.out_eq _
  constructor
  · intro h; exact h _ (ConjClasses.mem_carrier_iff_mk_eq.mpr hout)
  · intro h x hx
    obtain ⟨t,ht⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
      ((ConjClasses.mem_carrier_iff_mk_eq.mp hx).trans hout.symm))
    have ho : orderOf c.out = orderOf x := by
      rw [← ht]; exact (MulAut.conj t).orderOf_eq x
    simpa [IsPElement,ho] using h

private theorem rank_p_support {p : ℕ} [Fact p.Prime] (L : CharacterTableLaws G) {m : ℕ}
    (hm : ¬ p ∣ m) {e : G → ℂ} (he : e ∈ charRing G)
    (hes : ∀ x : G, e x = if IsPElement p x then (m:ℂ) else 0) :
    ((charOp e).map (Int.castRingHom (ZMod p))).rank = numPClasses G p := by
  classical
  let := Fintype.ofFinite (ConjClasses G)
  have hm' : m ≠ 0 := fun h => hm (h ▸ dvd_zero _)
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm'
  let a : G → ℂ := (m:ℤ) • trivChar G - e
  have ha : a ∈ charRing G := (charRing G).sub_mem ((charRing G).zsmul_mem (trivChar_mem_charRing G) _) he
  have hAc : charOp a = (m:ℤ) • (1 : Matrix (IrChar G) (IrChar G) ℤ) - charOp e := by
    dsimp only [a]
    rw [charOp_sub L ((charRing G).zsmul_mem (trivChar_mem_charRing G) _) he,
      charOp_smul L _ (trivChar_mem_charRing G),charOp_one L]
  have ecard : ((charOp e).map (Int.castRingHom ℂ)).rank = numPClasses G p := by
    rw [rank_charOp L he]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun c => by rw [pClass_at_rep,hes]; split_ifs <;> simp_all)
  have hr : ((charOp e).map (Int.castRingHom ℂ)).rank + ((charOp a).map (Int.castRingHom ℂ)).rank =
      Fintype.card (IrChar G) := by
    have hb := classEval_surj_inj L
    have h₁ := Matrix.mulVec_surjective_iff_rank_eq_card.mp hb.surjective
    have h₂ := (Matrix.mulVec_injective_iff.mp hb.injective).rank_matrix (M := (classEval G).transpose)
    rw [Matrix.rank_transpose] at h₂
    have ha' (c : ConjClasses G) : a c.out ≠ 0 ↔ ¬ (e c.out ≠ 0) := by
      simp only [a,Pi.sub_apply,trivChar,zsmul_eq_mul,Int.cast_natCast,mul_one,hes]
      split_ifs <;> simp [hmc]
    rw [rank_charOp L he,rank_charOp L ha,← h₂,h₁]
    have hc := Fintype.card_subtype_compl (fun c : ConjClasses G => e c.out ≠ 0)
    rw [Nat.card_congr (Equiv.subtypeEquivRight ha'),Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    have hle := Fintype.card_subtype_le (fun c : ConjClasses G => e c.out ≠ 0)
    omega
  rw [hAc] at hr
  exact (rank_projector_specialize _ (m:ℤ) (by exact_mod_cast hm) hr).trans ecard


end IntegralCoordinates


section ModuloP
variable {G : Type*} [Group G] [Finite G]

private def pTimes (p : ℕ) : AddSubgroup (G → ℂ) :=
  (charRing G).map (DistribSMul.toAddMonoidHom (G → ℂ) (p:ℤ))

private def pSpan (p : ℕ) (S : AddSubgroup (G → ℂ)) : AddSubgroup (G → ℂ) := S ⊔ pTimes p

omit [Finite G] in
private theorem pSpan_mem {p : ℕ} (S : AddSubgroup (G → ℂ)) (f : G → ℂ) :
    f ∈ pSpan p S ↔ ∃ a ∈ S, ∃ b ∈ charRing G, f = a + (p:ℤ) • b := by
  constructor
  · intro h
    obtain ⟨a,ha,_,⟨b,hb,rfl⟩,he⟩ := AddSubgroup.mem_sup.mp h
    exact ⟨a,ha,b,hb,he.symm⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact AddSubgroup.add_mem_sup ha ⟨b,hb,rfl⟩

private theorem complex_zsmul {X : Type*} (n : ℤ) (v : X → ℂ) : (n:ℂ) • v = n • v := by
  ext x; simp

private theorem local_mem {p : ℕ} {f : G → ℂ} :
    f ∈ pSpan p (generatedWithOne G) ↔
    ∃ (c : ℤ) (α : G → ℂ), α ∈ cyclicIndSubgroup G ∧
      ∃ β ∈ charRing G, f = (c:ℂ) • trivChar G + α + (p:ℂ) • β := by
  rw [pSpan_mem]
  constructor
  · rintro ⟨a,ha,b,hb,he⟩
    obtain ⟨c,hc⟩ := (generatedWithOne_iff _).mp ha
    exact ⟨c,_,hc,b,hb,by rw [he,add_sub_cancel,← complex_zsmul]; push_cast; rfl⟩
  · rintro ⟨c,a,ha,b,hb,he⟩
    refine ⟨(c:ℂ) • trivChar G + a,(generatedWithOne_iff _).mpr ⟨c,by simpa using ha⟩,b,hb,?_⟩
    simpa only [← complex_zsmul,Int.cast_natCast] using he

omit [Finite G] in
private theorem pSpan_cancel {p : ℕ} [Fact p.Prime] (S : AddSubgroup (G → ℂ))
    {f : G → ℂ} (hf : f ∈ charRing G) {c : ℤ} (hc : ¬ (p:ℤ) ∣ c)
    (h : c • f ∈ pSpan p S) : f ∈ pSpan p S := by
  have hp : Int.gcd (p:ℤ) c = 1 := by
    have hdiv : (Int.gcd (p:ℤ) c : ℤ) ∣ p := Int.gcd_dvd_left _ _
    have hNat : Int.gcd (p:ℤ) c ∣ p := by exact_mod_cast hdiv
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hNat with h | h
    · exact h
    · exact (hc (h ▸ Int.gcd_dvd_right (p:ℤ) c)).elim
  have hpf : (p:ℤ) • f ∈ pSpan p S := AddSubgroup.mem_sup_right ⟨f,hf,rfl⟩
  have hz := (pSpan p S).add_mem ((pSpan p S).zsmul_mem hpf (Int.gcdA (p:ℤ) c))
    ((pSpan p S).zsmul_mem h (Int.gcdB (p:ℤ) c))
  rwa [smul_smul,smul_smul,← add_smul,mul_comm (Int.gcdA _ _),mul_comm (Int.gcdB _ _),
    ← Int.gcd_eq_gcd_ab,hp,Int.ofNat_one,one_smul] at hz

private def rows (Y : Type*) [Finite Y] (F : Y → G → ℂ) : AddSubgroup (G → ℂ) :=
  AddSubgroup.closure (Set.range F)

private theorem red_in_span_iff [Fintype (IrChar G)] (L : CharacterTableLaws G)
    {p : ℕ} [Fact p.Prime] {Y : Type*} [Fintype Y] (F : Y → G → ℂ) (hF : ∀ i, F i ∈ charRing G)
    (f : G → ℂ) (hf : f ∈ charRing G) :
    modCoeff p f ∈ LinearMap.range
      (Matrix.mulVecLin (Matrix.of (fun i j => modCoeff p (F j) i))) ↔ f ∈ pSpan p (rows Y F) := by
  classical
  let T : Matrix (IrChar G) Y (ZMod p) := fun i j => modCoeff p (F j) i
  let red := redChar p L
  let I := rows Y F
  have sub : I ≤ charRing G := (AddSubgroup.closure_le _).mpr (by rintro _ ⟨j,rfl⟩; exact hF j)
  have col (j : Y) : red ⟨F j,hF j⟩ = T.col j := rfl
  let U := T.mulVecLin.range.toAddSubgroup.comap red
  have hsub : I ≤ U.map (charRing G).subtype := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨⟨F j,hF j⟩,?_,rfl⟩
    change red ⟨F j,hF j⟩ ∈ T.mulVecLin.range
    rw [col,Matrix.range_mulVecLin]; exact Submodule.subset_span ⟨j,rfl⟩
  have hI (x : G → ℂ) (hx : x ∈ I) : red ⟨x,sub hx⟩ ∈ T.mulVecLin.range := by
    obtain ⟨v,hv,he⟩ := hsub hx
    have heq : v = ⟨x,sub hx⟩ := Subtype.ext he
    exact heq ▸ (show red v ∈ T.mulVecLin.range from hv)
  change red ⟨f,hf⟩ ∈ T.mulVecLin.range ↔ _
  constructor
  · rintro ⟨v,hv⟩
    let z (j : Y) : ℤ := (v j).val
    let u : charRing G := ∑ j, z j • (⟨F j,hF j⟩ : charRing G)
    have hu : u.val ∈ I := by
      change (charRing G).subtype (∑ j, z j • (⟨F j,hF j⟩ : charRing G)) ∈ I
      rw [map_sum]
      apply sum_mem; intro j _
      exact I.zsmul_mem (AddSubgroup.subset_closure ⟨j,rfl⟩) _
    have hr : red u = T.mulVec v := by
      ext i
      simp only [u,map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply,col,Matrix.mulVec,dotProduct]
      apply sum_congr rfl
      intro j _
      change z j • (T i j) = T i j * v j
      simp [z,zsmul_eq_mul,mul_comm]
    have hdiff : modCoeff p (f-u.val) = 0 := by
      change red ((⟨f,hf⟩ : charRing G) - u) = 0
      rw [map_sub,hr,← hv]; exact sub_self _
    obtain ⟨b,hb,he⟩ := eq_p_smul_of_red_zero L ((charRing G).sub_mem hf u.prop) hdiff
    refine (pSpan_mem I f).mpr ⟨u.val,hu,b,hb,?_⟩
    rw [← complex_zsmul,Int.cast_natCast,← he]; abel
  · intro h
    obtain ⟨a,ha,b,hb,he⟩ := (pSpan_mem I f).mp h
    have hh : (⟨f,hf⟩ : charRing G) = ⟨a,sub ha⟩ + (p:ℤ) • ⟨b,hb⟩ := Subtype.ext he
    rw [hh,map_add,map_zsmul]
    have hzero : (p:ℤ) • red ⟨b,hb⟩ = 0 := by ext i; simp
    rw [hzero,add_zero]; exact hI _ ha
end ModuloP


section Recognition
open Matrix
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

omit [Finite G] [Fact p.Prime] in
private theorem isPElement_inv (g : G) : IsPElement p g⁻¹ ↔ IsPElement p g := by simp [IsPElement]

omit [Fact p.Prime] in
private theorem sylow_rows_split (P : Sylow p G) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Monoid.exponent P)) :
    rows (DoubleCosetIdx P) (indexedChar P hζ) =
      AddSubgroup.zmultiples (indChar (P : Subgroup G) (trivChar P)) ⊔ cyclicRows P hζ := by
  let w := indChar (P : Subgroup G) (trivChar P)
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | sylow => rw [indexedChar_sylow]; exact AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _)
    | cyclic c u => exact AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨c,u,rfl⟩)
  · apply sup_le
    · apply AddSubgroup.zmultiples_le.mpr
      exact indexedChar_sylow P hζ ▸ AddSubgroup.subset_closure ⟨DoubleCosetIdx.sylow,rfl⟩
    · apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨c,u,rfl⟩
      exact AddSubgroup.subset_closure ⟨.cyclic c u,rfl⟩

private theorem reduce_mulVec {R K I J : Type*} [CommRing R] [Field K] [Fintype J]
    (φ : R →+* K) (A : Matrix I J R) (v : J → R) :
    (A.map φ).mulVec (φ ∘ v) = φ ∘ (A.mulVec v) := by
  ext i; simp [Matrix.mulVec,dotProduct]

private theorem map_integer_smul {I J : Type*} (p m : ℕ) (M : Matrix I J ℤ) :
    ((m:ℤ) • M).map (Int.castRingHom (ZMod p)) = (m:ZMod p) • M.map (Int.castRingHom (ZMod p)) := by
  ext; simp

private theorem gram_of_projector (P : Sylow p G) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Monoid.exponent P))
    {m : ℕ} (hm : ¬ p ∣ m) {e : G → ℂ} (he : e ∈ charRing G)
    (hes : ∀ g : G, e g = if IsPElement p g then (m:ℂ) else 0) :
    HasDoubleCosetRankCondition P ↔ ∀ f ∈ charRing G,
      e*f ∈ pSpan p (rows (DoubleCosetIdx P) (indexedChar P hζ)) := by
  classical
  let := Fintype.ofFinite (IrChar G)
  let L : CharacterTableLaws G := characterTableLaws
  let ι := DoubleCosetIdx P
  let F := indexedChar P hζ
  let X : Matrix (IrChar G) ι ℤ := fun i j => coeffZ (F j) i
  let ϕ := Int.castRingHom (ZMod p)
  let T := X.map ϕ
  let A := charOp e
  let E := A.map ϕ
  have hET₀ : A*X = (m:ℤ) • X := by
    ext i j
    change (A.mulVec (coeffZ (F j))) i = _
    rw [← coeffZ_mul_decode L he,decodeZ_coeffZ L (indexedChar_mem P hζ j)]
    have hfun : e * F j = (m:ℤ) • F j := by
      ext x
      by_cases h : IsPElement p x
      · simp [hes,h]
      · simp [hes,h,F,indexedChar_zero_off P hζ j h]
    rw [hfun]
    let v : charRing G := ⟨F j,indexedChar_mem P hζ j⟩
    exact congrFun ((integerCharEquiv L).symm.toAddMonoidHom.map_zsmul (m:ℤ) v) i
  have hEE₀ : A*A = (m:ℤ) • A := by
    have hfun : e*e = (m:ℤ) • e := by ext x; by_cases h : IsPElement p x <;> simp [hes,h]
    rw [← charOp_mul L he he,hfun,charOp_smul L (m:ℤ) he]
  have hAT : A.transpose = A := charOp_transpose L he (fun g => by simp only [hes,isPElement_inv])
  have hXT : X.transpose * X = doubleCosetMatrix P := by
    ext i j
    apply Int.cast_injective (α := ℂ)
    rw [← doubleCosetMatrix_eq_charInner P hζ i j]
    exact (pair_dot_coords L (indexedChar_mem P hζ i) (indexedChar_mem P hζ j)).symm
  have hEE : E*E = (m:ZMod p) • E := by
    have h := congrArg (Matrix.map · ϕ) hEE₀
    exact (show (A*A).map ϕ = E*E from Matrix.map_mul).symm.trans (h.trans (map_integer_smul p m A))
  have hET : E*T = (m:ZMod p) • T := by
    have h := congrArg (Matrix.map · ϕ) hET₀
    exact (show (A*X).map ϕ = E*T from Matrix.map_mul).symm.trans (h.trans (map_integer_smul p m X))
  have hGram : T.transpose*T = (doubleCosetMatrix P).map ϕ :=
    (show (X.transpose*X).map ϕ = T.transpose*T from Matrix.map_mul).symm.trans (congrArg (Matrix.map · ϕ) hXT)
  have hsym : E.transpose = E := congrArg (Matrix.map · ϕ) hAT
  have hdim := rank_p_support L hm he hes
  have hm' : (m : ZMod p) ≠ 0 := fun hz => hm ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  change ((doubleCosetMatrix P).map ϕ).rank = numPClasses G p ↔ _
  rw [← hGram,← hdim,gram_rank_iff_column_range E T _ hm' hsym hEE hET]
  have mul_coord (f : G → ℂ) (hf : f ∈ charRing G) :
      E.mulVec (modCoeff p f) = modCoeff p (e*f) := by
    have h := coeffZ_mul_decode L he (coeffZ f)
    rw [decodeZ_coeffZ L hf] at h
    exact (reduce_mulVec ϕ A (coeffZ f)).trans (congrArg (ϕ ∘ ·) h.symm)
  constructor
  · intro hr f hf
    apply (red_in_span_iff L F (indexedChar_mem P hζ) _ (charRing_mul_mem he hf)).mp
    apply hr
    exact ⟨_,mul_coord f hf⟩
  · intro h v hv
    obtain ⟨u,rfl⟩ := hv
    let z (i : IrChar G) : ℤ := (u i).val
    have hz : modCoeff p (decodeZ z) = u := by funext i; simp [modCoeff,coeffZ_decodeZ L,z]
    change E.mulVec u ∈ _
    rw [← hz, mul_coord _ (decodeZ_mem _)]
    exact (red_in_span_iff L F (indexedChar_mem P hζ) _ (charRing_mul_mem he (decodeZ_mem z))).mpr
      (h _ (decodeZ_mem z))

omit [Finite G] [Fact p.Prime] in
private theorem degree_integer {f : G → ℂ} (hf : f ∈ charRing G) : ∃ z : ℤ, f 1 = z := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨n,ρ,rfl⟩ := hf
    exact ⟨n,by simp [Representation.character]⟩
  | zero => exact ⟨0,by simp⟩
  | add f g _ _ hf hg => obtain ⟨a,ha⟩ := hf; obtain ⟨b,hb⟩ := hg; exact ⟨a+b,by simp [ha,hb]⟩
  | neg f _ hf => obtain ⟨a,ha⟩ := hf; exact ⟨-a,by simp [ha]⟩

private theorem cyclic_row_degree (P : Sylow p G) (hnc : ¬ IsCyclic P) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (Monoid.exponent P)) {f : G → ℂ} (hf : f ∈ cyclicRows P hζ) :
    ∃ z : ℤ, f 1 = (p:ℂ)*z := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨c,u,rfl⟩ := hf
    obtain ⟨k,hk⟩ := zero_degree_cyclicRow P hnc c
    exact ⟨k,by unfold indexedChar; rw [ind_linear_degree]; change (c.rep.index : ℂ) = _; rw [hk]; push_cast; rfl⟩
  | zero => exact ⟨0,by simp⟩
  | add f g _ _ hf hg => obtain ⟨a,ha⟩ := hf; obtain ⟨b,hb⟩ := hg; exact ⟨a+b,by simp [ha,hb,mul_add]⟩
  | neg f _ hf => obtain ⟨a,ha⟩ := hf; exact ⟨-a,by simp [ha]⟩


private def restrictAdd {G : Type*} [Group G] (H : Subgroup G) : (G → ℂ) →+ (H → ℂ) where
  toFun := resChar H
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem local_iff_restriction (P : Sylow p G) (hF : HasLocalConditionF G p) :
    HasLocalPropertyR G p ↔ ∀ f ∈ charRing G,
      resChar (P : Subgroup G) f ∈ pSpan p (generatedWithOne P) := by
  rw [hasLocalPropertyR_iff_resChar_sylow_of_hasLocalConditionF (Fact.out : p.Prime) P hF]
  simp only [local_mem]
  rfl

theorem local_iff_fusion (P : Sylow p G) (hF : HasLocalConditionF G p) :
    HasLocalPropertyR G p ↔ HasFusionCondition P := by
  rw [local_iff_restriction P hF]
  constructor
  · intro h θ hθ
    apply (local_mem).mp
    obtain ⟨m,f,hm,hf,he⟩ := (thm_1_1_step1_proved p P).2 θ hθ
    apply pSpan_cancel _ hθ.1 hm
    rw [← complex_zsmul,← he]; exact h f hf
  · intro h f hf
    exact local_mem.mpr (h _ ((thm_1_1_step1_proved p P).1 f hf))

omit [Fact p.Prime] in
private theorem project_rows_of_local (P : Sylow p G) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Monoid.exponent P))
    {e b : G → ℂ} (hb : b ∈ charRing G)
    (he : e = indChar (P : Subgroup G) (trivChar P) * b)
    (hloc : HasLocalPropertyR G p) :
    ∀ f ∈ charRing G, e*f ∈ pSpan p (rows (DoubleCosetIdx P) (indexedChar P hζ)) := by
  intro f hf
  let H := (P : Subgroup G)
  let w := indChar H (trivChar P)
  have ht (C : Subgroup G) (g : G) (μ : LinearChar C) :
      ∃ ν : LinearChar (C.map (MulAut.conj g).toMonoidHom), indChar C μ.toFunC = indChar _ ν.toFunC := by
    let E := (MulAut.conj g).subgroupMap C
    refine ⟨μ.comp E.symm.toMonoidHom, ?_⟩
    exact indChar_conj_subgroup C g μ.toFunC
  have hbf := charRing_mul_mem hb hf
  obtain ⟨c,a,ha,d,hd,hdec⟩ := hloc (b*f) hbf
  let R := restrictAdd H
  have hres : resChar H (b*f) = (c:ℂ) • trivChar P + resChar H a + (p:ℂ) • resChar H d := by
    rw [hdec]; rfl
  have harm := resChar_mem_cyclicIndSubgroup H ha
  have hrow := induce_cyclic_sylow P hζ ht harm
  have hind : e*f = indChar H (resChar H (b*f)) := by
    rw [he,mul_assoc,mul_comm (indChar _ _),mul_indChar H (charRing_conj hbf)]
    simp [trivChar]
  rw [pSpan_mem,sylow_rows_split,hind,hres,indChar_add,indChar_add,indChar_smul,indChar_smul]
  refine ⟨(c:ℂ) • w + indChar H (resChar H a),AddSubgroup.add_mem_sup ?_ hrow,
    indChar H (resChar H d),indChar_mem_charRing H (resChar_mem_charRing H hd),?_⟩
  · exact ⟨c,(complex_zsmul c w).symm⟩
  · rw [← complex_zsmul,Int.cast_natCast]

private theorem local_of_project_rows (P : Sylow p G) (hnc : ¬ IsCyclic P) (hF : HasLocalConditionF G p)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Monoid.exponent P)) {m : ℕ} (hm : ¬ p ∣ m)
    {e : G → ℂ} (hes : ∀ x : G, e x = if IsPElement p x then (m:ℂ) else 0)
    (hgen : ∀ f ∈ charRing G, e*f ∈ pSpan p (rows (DoubleCosetIdx P) (indexedChar P hζ))) :
    HasLocalPropertyR G p := by
  classical
  let H := (P : Subgroup G)
  let w := indChar H (trivChar P)
  let R := restrictAdd H
  let S := pSpan p (generatedWithOne P)
  have hsplit (f : G → ℂ) (hf : f ∈ charRing G) : ∃ (c : ℤ) (a b : G → ℂ),
      a ∈ cyclicRows P hζ ∧ b ∈ charRing G ∧ e*f = c • w + a + (p:ℤ) • b := by
    obtain ⟨v,hv,b,hb,he⟩ := (pSpan_mem _ _).mp (hgen f hf)
    rw [sylow_rows_split] at hv
    obtain ⟨_,⟨c,rfl⟩,a,ha,ha'⟩ := AddSubgroup.mem_sup.mp hv
    exact ⟨c,a,b,ha,hb,he.trans (congrArg (· + (p:ℤ) • b) ha'.symm)⟩
  have hre : R e = (m:ℤ) • trivChar P := by
    ext x
    have hx : IsPElement p (x:G) := by
      obtain ⟨k,hk⟩ := P.isPGroup'.exists_orderOf_eq_pow x
      exact ⟨k,(orderOf_injective H.subtype H.subtype_injective x).trans hk⟩
    change e x = (m:ℤ) • (1:ℂ)
    simp [hes,hx]
  have hmild {a b : G → ℂ} (ha : a ∈ cyclicRows P hζ) (hb : b ∈ charRing G) :
      R a + (p:ℤ) • R b ∈ S := by
    exact AddSubgroup.add_mem_sup (AddSubgroup.mem_sup_right (resChar_mem_cyclicIndSubgroup H (cyclicRows_le P hζ ha)))
      ⟨R b,resChar_mem_charRing H hb,rfl⟩
  obtain ⟨c,a,b,ha,hb,hh⟩ := hsplit (trivChar G) (trivChar_mem_charRing G)
  change e*1 = _ at hh
  rw [mul_one] at hh
  obtain ⟨k,hk⟩ := cyclic_row_degree P hnc hζ ha
  obtain ⟨t,ht⟩ := degree_integer hb
  have hc : ¬ (p:ℤ) ∣ c := by
    rintro ⟨d,hd⟩
    have h1 : IsPElement p (1:G) := ⟨0,by simp⟩
    have h := congrFun hh (1:G)
    have hw : w 1 = (H.index : ℂ) := by
      have he := ind_triv_fixedCosetCount H (1:G)
      simpa [fixedCosetCount, H.index_eq_card] using he
    change e 1 = c • w 1 + a 1 + (p:ℤ) • b 1 at h
    simp only [hes,h1,ite_true,zsmul_eq_mul,hk,ht,hw,Int.cast_natCast,hd,Int.cast_mul] at h
    have h' : (m:ℤ) = (p:ℤ) * (d*H.index+k+t) := by exact_mod_cast (by linear_combination h :
      (m:ℂ) = (p:ℂ) * (↑d*↑H.index+↑k+↑t))
    exact hm (by exact_mod_cast (show (p:ℤ) ∣ m from ⟨_,h'⟩))
  have hRw : R w ∈ S := by
    apply pSpan_cancel _ (resChar_mem_charRing H (indChar_mem_charRing H (trivChar_mem_charRing P))) hc
    have h := congrArg R hh
    simp only [map_add,map_zsmul] at h
    have hmem : R e ∈ S := by
      rw [hre]; apply S.zsmul_mem
      exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _))
    have := S.sub_mem hmem (hmild ha hb)
    convert this using 1
    rw [h]; abel
  apply (local_iff_restriction P hF).mpr
  intro f hf
  obtain ⟨d,a',b',ha',hb',hdec⟩ := hsplit f hf
  apply pSpan_cancel _ (resChar_mem_charRing H hf) (by exact_mod_cast hm : ¬ (p:ℤ) ∣ (m:ℤ))
  have h := congrArg R hdec
  simp only [map_add,map_zsmul] at h
  have href : R (e*f) = (m:ℤ) • R f := by
    change R e * R f = _
    rw [hre,smul_mul_assoc]; change _ • (1 * R f) = _; rw [one_mul]
  change (m:ℤ) • R f ∈ S
  rw [← href,h,add_assoc]; exact S.add_mem (S.zsmul_mem hRw _) (hmild ha' hb')

theorem local_iff_rank (P : Sylow p G) (hnc : ¬ IsCyclic P) (hF : HasLocalConditionF G p) :
    HasLocalPropertyR G p ↔ HasDoubleCosetRankCondition P := by
  obtain ⟨m,b,hm,hb,he⟩ := exists_sylow_projector P
  let e := indChar (P : Subgroup G) (trivChar P) * b
  have hmem : e ∈ charRing G := charRing_mul_mem (indChar_mem_charRing _ (trivChar_mem_charRing P)) hb
  have hζ := Complex.isPrimitiveRoot_exp (Monoid.exponent P) Monoid.exponent_ne_zero_of_finite
  rw [gram_of_projector P hζ hm hmem (show ∀ g, e g = _ from he)]
  exact ⟨project_rows_of_local P hζ hb rfl,local_of_project_rows P hnc hF hζ hm he⟩

theorem thm_1_1_local_proved {G : Type*} [Group G] [Finite G] :
    (HasPropertyR G ↔
      ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G → ∀ P : Sylow p G, ¬ IsCyclic P →
        HasLocalConditionF G p ∧ HasDoubleCosetRankCondition P) ∧
    (HasPropertyR G ↔
      ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G → ∀ P : Sylow p G, ¬ IsCyclic P →
        HasLocalConditionF G p ∧ HasFusionCondition P) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G → ∀ P : Sylow p G, ¬ IsCyclic P →
      HasLocalConditionF G p → (HasDoubleCosetRankCondition P ↔ HasFusionCondition P)) := by
  have general (C : (p : ℕ) → [Fact p.Prime] → Sylow p G → Prop)
      (hC : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), ¬ IsCyclic P → HasLocalConditionF G p →
        (HasLocalPropertyR G p ↔ C p P)) :
      HasPropertyR G ↔ ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G → ∀ P : Sylow p G,
        ¬ IsCyclic P → HasLocalConditionF G p ∧ C p P := by
    rw [hasPropertyR_iff_forall_prime_dvd_proved]
    constructor
    · intro h p _ hd P hn
      have hp := Fact.out (p := p.Prime)
      have hl := h p hp hd
      have hf := (lem_2_2_brauer_proved p hp hd P).2.1 hl
      exact ⟨hf,(hC p P hn hf).mp hl⟩
    · intro h p hp hd
      let : Fact p.Prime := ⟨hp⟩
      let P : Sylow p G := default
      by_cases hn : IsCyclic P
      · intro χ hχ
        obtain ⟨α,ha,β,hβ,he⟩ := hasLocalFullCyclicInd_of_isCyclic_sylow hp P hn χ hχ
        exact ⟨0,α,ha,β,hβ,by simpa using he⟩
      · obtain ⟨hf,hc⟩ := h p hd P hn; exact (hC p P hn hf).mpr hc
  exact ⟨general (fun _ _ P => HasDoubleCosetRankCondition P) (fun _ _ P hn hf => local_iff_rank P hn hf),
    general (fun _ _ P => HasFusionCondition P) (fun _ _ P _ hf => local_iff_fusion P hf),
    fun _ _ _ P hn hf => (local_iff_rank P hn hf).symm.trans (local_iff_fusion P hf)⟩

end Recognition

end Rukolaine.Proofs
