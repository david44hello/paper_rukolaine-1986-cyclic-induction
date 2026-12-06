/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Rukolaine.Defs.NonsolvableDefs
public import Rukolaine.Defs.SpecificGroups
public import Rukolaine.Proofs.CharRingBasic
public import Rukolaine.Proofs.PSL2Classification
public import Rukolaine.Proofs.PSL2Analysis

/-!
# Automorphism Group of `PSL_2(p^f)` and Almost-Simple Bridge to `PΓL_2(p^f)`

This module establishes the classical automorphism classification
`MulAut (PSL(2, GaloisField p f)) ≃* PGammaL2 p f hf` for every prime power `p^f ≥ 4`,
completely CFSG-free, and derives the bridge embedding every abstract almost-simple group
`G` with socle `S ≃* PSL(2, GaloisField p f)` as a subgroup of `PGammaL2 p f hf` containing
`PSL(2, GaloisField p f)` (feeding directly into `prop_4_4_psl2_proved`).
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical

namespace Rukolaine.Proofs

section PSL2AutHelpers

abbrev K2 (p f : ℕ) [Fact p.Prime] := GaloisField p f

private lemma fin2_cases_b (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma sl2_val_mul {K : Type*} [CommRing K] (A B : SL(2, K)) : (A * B).1 = A.1 * B.1 := rfl
private lemma gl2_val_mul {K : Type*} [CommRing K] (A B : Matrix.GeneralLinearGroup (Fin 2) K) :
    (A * B).1 = A.1 * B.1 := rfl

private lemma k2_card (p f : ℕ) [Fact p.Prime] [NeZero f] :
    Nat.card (K2 p f) = p ^ f :=
  GaloisField.card p f (NeZero.ne f)

/-- Elementary upper/lower unipotent and Weyl matrices in `SL(2, K)`. -/
private def sl2Ep {K : Type*} [Field K] (c : K) : SL(2, K) :=
  ⟨Matrix.of ![![1, c], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩

private def sl2Em {K : Type*} [Field K] (c : K) : SL(2, K) :=
  ⟨Matrix.of ![![1, 0], ![c, 1]], by rw [Matrix.det_fin_two]; simp⟩

private def sl2W {K : Type*} [Field K] (u : Kˣ) : SL(2, K) :=
  ⟨Matrix.of ![![0, (u : K)], ![-(u : K)⁻¹, 0]], by
    rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ u.ne_zero]⟩

private def sl2D {K : Type*} [Field K] (u : Kˣ) : SL(2, K) :=
  ⟨Matrix.diagonal ![(u : K), (u : K)⁻¹], by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact mul_inv_cancel₀ u.ne_zero⟩

private lemma sl2Ep_mul {K : Type*} [Field K] (a b : K) : sl2Ep a * sl2Ep b = sl2Ep (a + b) := by
  apply Subtype.ext; simp only [sl2_val_mul]; ext i j
  rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
    simp [sl2Ep, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma sl2Ep_zero {K : Type*} [Field K] : sl2Ep (0 : K) = 1 := by
  apply Subtype.ext; ext i j
  rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;> simp [sl2Ep]

private lemma sl2Em_mul {K : Type*} [Field K] (a b : K) : sl2Em a * sl2Em b = sl2Em (a + b) := by
  apply Subtype.ext; simp only [sl2_val_mul]; ext i j
  rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
    simp [sl2Em, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma sl2Em_zero {K : Type*} [Field K] : sl2Em (0 : K) = 1 := by
  apply Subtype.ext; ext i j
  rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;> simp [sl2Em]

private lemma sl2W_eq_prod {K : Type*} [Field K] (u : Kˣ) :
    sl2W u = sl2Ep (u : K) * sl2Em (-(u : K)⁻¹) * sl2Ep (u : K) := by
  apply Subtype.ext; simp only [sl2_val_mul]; ext i j
  rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
    simp [sl2W, sl2Ep, sl2Em, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [u.ne_zero] <;> ring

private lemma sl2W_conj_Ep {K : Type*} [Field K] (u : Kˣ) (c : K) :
    sl2W u * sl2Ep c * (sl2W u)⁻¹ = sl2Em (-((u : K)⁻¹) ^ 2 * c) := by
  have hinv : (sl2W u)⁻¹ = sl2W (-u) := inv_eq_of_mul_eq_one_left (by
    apply Subtype.ext; simp only [sl2_val_mul]; ext i j
    rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
      simp [sl2W, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ u.ne_zero, inv_mul_cancel₀ u.ne_zero])
  rw [hinv]; apply Subtype.ext; simp only [sl2_val_mul]; ext i j
  rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
    simp [sl2W, sl2Ep, sl2Em, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [u.ne_zero] <;> ring

private lemma sl2W_conj_Em {K : Type*} [Field K] (u : Kˣ) (c : K) :
    sl2W u * sl2Em c * (sl2W u)⁻¹ = sl2Ep (-((u : K) ^ 2) * c) := by
  have hinv : (sl2W u)⁻¹ = sl2W (-u) := inv_eq_of_mul_eq_one_left (by
    apply Subtype.ext; simp only [sl2_val_mul]; ext i j
    rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
      simp [sl2W, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ u.ne_zero, inv_mul_cancel₀ u.ne_zero])
  rw [hinv]; apply Subtype.ext; simp only [sl2_val_mul]; ext i j
  rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
    simp [sl2W, sl2Ep, sl2Em, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [u.ne_zero] <;> ring

private lemma sl2D_eq_W_mul {K : Type*} [Field K] (u : Kˣ) :
    sl2D u = sl2W u * sl2W (-1) := by
  apply Subtype.ext; simp only [sl2_val_mul]; ext i j
  rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
    simp [sl2D, sl2W, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl2D_conj_Ep {K : Type*} [Field K] (u : Kˣ) (c : K) :
    sl2D u * sl2Ep c * (sl2D u)⁻¹ = sl2Ep ((u : K) ^ 2 * c) := by
  have hinv : (sl2D u)⁻¹ = sl2D u⁻¹ := inv_eq_of_mul_eq_one_left (by
    apply Subtype.ext; simp only [sl2_val_mul]; ext i j
    rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
      simp [sl2D, Matrix.mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val,
        mul_inv_cancel₀ u.ne_zero, inv_mul_cancel₀ u.ne_zero])
  rw [hinv]; apply Subtype.ext; simp only [sl2_val_mul]; ext i j
  rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
    simp [sl2D, sl2Ep, Matrix.mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val] <;>
    field_simp [u.ne_zero] <;> ring

/-- Every `A ∈ SL(2, K)` is a product of `sl2Ep` and `sl2Em` elements. -/
private lemma sl2_mem_closure_Ep_Em {K : Type*} [Field K] (A : SL(2, K)) :
    A ∈ Subgroup.closure ({g | ∃ c : K, g = sl2Ep c ∨ g = sl2Em c} : Set (SL(2, K))) := by
  let S := Subgroup.closure ({g | ∃ c : K, g = sl2Ep c ∨ g = sl2Em c} : Set (SL(2, K)))
  have hEp : ∀ c : K, sl2Ep c ∈ S := fun c => Subgroup.subset_closure ⟨c, Or.inl rfl⟩
  have hEm : ∀ c : K, sl2Em c ∈ S := fun c => Subgroup.subset_closure ⟨c, Or.inr rfl⟩
  have hW : ∀ u : Kˣ, sl2W u ∈ S := fun u => by
    rw [sl2W_eq_prod]; exact S.mul_mem (S.mul_mem (hEp _) (hEm _)) (hEp _)
  have hD : ∀ u : Kˣ, sl2D u ∈ S := fun u => by
    rw [sl2D_eq_W_mul]; exact S.mul_mem (hW u) (hW (-1))
  by_cases h10 : A.1 1 0 = 0
  · have h00_ne : A.1 0 0 ≠ 0 := fun h0 => by
      have hd := A.2; rw [Matrix.det_fin_two, h0, h10] at hd; simp at hd
    let u : Kˣ := Units.mk0 (A.1 0 0) h00_ne
    have h11 : A.1 1 1 = (u : K)⁻¹ := by
      have hd := A.2; rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
      apply mul_left_cancel₀ h00_ne; rw [hd, show (u : K) = A.1 0 0 from rfl, mul_inv_cancel₀ h00_ne]
    have hEq : A = sl2Ep (A.1 0 1 * (u : K)) * sl2D u := by
      apply Subtype.ext; simp only [sl2_val_mul]; ext i j
      rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
        simp [sl2Ep, sl2D, u, Matrix.mul_apply, Fin.sum_univ_two, h10, h11]
      field_simp [h00_ne]
    rw [hEq]; exact S.mul_mem (hEp _) (hD u)
  · let u : Kˣ := Units.mk0 (-A.1 1 0) (neg_ne_zero.mpr h10)
    let a : K := A.1 0 0 * (A.1 1 0)⁻¹
    let b : K := A.1 1 1 * (A.1 1 0)⁻¹
    have hEq : A = sl2Ep a * sl2D u⁻¹ * sl2W 1 * sl2Ep b := by
      have hd : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact A.2
      apply Subtype.ext; simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
      rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
        simp [sl2Ep, sl2D, sl2W, u, a, b, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, Units.val_inv_eq_inv_val] <;>
        (try field_simp [h10]) <;> (first | linear_combination -hd | linear_combination hd | ring)
    rw [hEq]; exact S.mul_mem (S.mul_mem (S.mul_mem (hEp a) (hD u⁻¹)) (hW 1)) (hEp b)

/-- Every ring automorphism of `GaloisField p f` is a power of `galoisFrobEquiv p f`. -/
private lemma galoisField_ringAut_eq_frob_pow (p f : ℕ) [Fact p.Prime] [NeZero f]
    (φ : K2 p f ≃+* K2 p f) :
    ∃ k : ℕ, k < f ∧ ∀ x : K2 p f, φ x = ((galoisFrobEquiv p f) ^ k) x := by
  haveI : Fintype (K2 p f) := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (K2 p f)ˣ)
  -- Consider P(X) = ∏_{k < f} (X - g^(p^k)) ∈ (K2 p f)[X]: its coefficients are Frobenius-fixed (hence in ZMod p!),
  -- so φ fixes every coefficient of P, hence φ(g) is a root of P, i.e., φ(g) = g^(p^k) for some k < f!
  let P : Polynomial (K2 p f) := ∏ k : Fin f, (Polynomial.X - Polynomial.C ((g : K2 p f) ^ (p ^ k.val)))
  have hP_frob : Polynomial.map (galoisFrobEquiv p f).toRingHom P = P := by
    dsimp only [P]
    rw [Polynomial.map_prod]
    let σ : Fin f ≃ Fin f :=
      have hinj : Function.Injective (fun k : Fin f => (⟨(k.val + 1) % f, Nat.mod_lt _ (NeZero.pos f)⟩ : Fin f)) := by
        intro a b hab
        have hv : (a.val + 1) % f = (b.val + 1) % f := congr_arg Fin.val hab
        apply Fin.ext
        by_cases ha : a.val + 1 < f <;> by_cases hb : b.val + 1 < f
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
        · have hb0 : (b.val + 1) % f = 0 := by rw [show b.val + 1 = f by omega, Nat.mod_self]
          rw [Nat.mod_eq_of_lt ha, hb0] at hv; omega
        · have ha0 : (a.val + 1) % f = 0 := by rw [show a.val + 1 = f by omega, Nat.mod_self]
          rw [ha0, Nat.mod_eq_of_lt hb] at hv; omega
        · omega
      Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    refine (Fintype.prod_equiv σ _ _ fun k => ?_)
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    change galoisFrobEquiv p f ((g : K2 p f) ^ (p ^ k.val)) = (g : K2 p f) ^ (p ^ ((k.val + 1) % f))
    have hfrob_eq : galoisFrobEquiv p f ((g : K2 p f) ^ (p ^ k.val)) = ((g : K2 p f) ^ (p ^ k.val)) ^ p := rfl
    rw [hfrob_eq, ← pow_mul, ← pow_succ]
    by_cases hk : k.val + 1 < f
    · rw [Nat.mod_eq_of_lt hk]
    · have hk_eq : k.val + 1 = f := by omega
      rw [hk_eq, Nat.mod_self, pow_zero, pow_one]
      have hcard := GaloisField.card p f (NeZero.ne f)
      have := FiniteField.pow_card (g : K2 p f)
      rwa [← Nat.card_eq_fintype_card, hcard] at this
  -- Every Frobenius-fixed element of K2 p f is a Nat cast (fixed by φ)!
  have hfixed_by_φ : ∀ c : K2 p f, galoisFrobEquiv p f c = c → φ c = c := by
    have hp_prime : p.Prime := Fact.out
    let Q : Polynomial (K2 p f) := Polynomial.X ^ p - Polynomial.X
    have hQ_ne0 : Q ≠ 0 := fun h0 => by
      have hc := congr_arg (fun q : Polynomial (K2 p f) => q.coeff p) h0
      simp [Q, Polynomial.coeff_X_pow, Polynomial.coeff_X, hp_prime.ne_one, hp_prime.ne_one.symm] at hc
    have hQ_deg : Q.natDegree ≤ p := le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (by rw [Polynomial.natDegree_X_pow]) (by rw [Polynomial.natDegree_X]; exact hp_prime.one_le))
    let S : Finset (K2 p f) := Finset.univ.image (fun k : Fin p => (k.val : K2 p f))
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have hd : (a.val : ZMod p) = (b.val : ZMod p) :=
          (ZMod.castHom (dvd_refl p) (K2 p f)).injective (by simpa using hab)
        have hv := congr_arg ZMod.val hd
        rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv
        exact Fin.ext hv
    have hS_sub : S ⊆ Q.roots.toFinset := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne0, Polynomial.IsRoot.def]
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      have h1 := congr_arg (ZMod.castHom (dvd_refl p) (K2 p f)) (ZMod.pow_card (k.val : ZMod p))
      rw [map_pow, map_natCast] at h1; rw [h1, sub_self]
    have hS_eq : S = Q.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hQ_deg) |>.trans (le_of_eq hS_card.symm))
    intro c hc
    have hc_root : c ∈ Q.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne0, Polynomial.IsRoot.def]
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      have hc' : c ^ p = c := hc
      rw [hc', sub_self]
    rw [← hS_eq] at hc_root
    rcases Finset.mem_image.mp hc_root with ⟨k, _, rfl⟩
    exact map_natCast φ k.val
  have hP_φ : Polynomial.map φ.toRingHom P = P := by
    ext n; rw [Polynomial.coeff_map]
    apply hfixed_by_φ
    have := congr_arg (fun q : Polynomial (K2 p f) => q.coeff n) hP_frob
    rwa [Polynomial.coeff_map] at this
  have hg_root : Polynomial.eval (g : K2 p f) P = 0 := by
    dsimp only [P]; rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, NeZero.pos f⟩ : Fin f)) (by simp)
  have hφg_root : Polynomial.eval (φ (g : K2 p f)) P = 0 := by
    have h1 := Polynomial.hom_eval₂ P (RingHom.id _) φ.toRingHom (g : K2 p f)
    simp only [RingHom.comp_id, Polynomial.eval₂_id] at h1
    rw [← hP_φ, Polynomial.eval_map]
    change Polynomial.eval₂ φ.toRingHom (φ.toRingHom (g : K2 p f)) P = 0
    rw [← h1, hg_root, map_zero]
  dsimp only [P] at hφg_root
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hφg_root
  obtain ⟨k, _, hk⟩ := hφg_root
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
  refine ⟨k.val, k.isLt, fun x => ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero]
  · obtain ⟨n, hn⟩ := hg (Units.mk0 x hx0)
    have hx_eq : x = (g : K2 p f) ^ n := by
      have := congr_arg Units.val hn; simpa using this.symm
    rw [hx_eq, map_zpow₀, hk, galoisFrobEquiv_pow_apply]
    rw [← zpow_natCast, ← zpow_mul, mul_comm (↑(p ^ k.val) : ℤ), zpow_mul, zpow_natCast]

end PSL2AutHelpers

section PGammaL2ConjHom

lemma pglConjPSL_exists (K : Type*) [Field K] [Finite K] (g : PGL(2, K)) (x : PSL(2, K)) :
    ∃ y : PSL(2, K), Matrix.ProjectiveSpecialLinearGroup.toPGL y =
      g * Matrix.ProjectiveSpecialLinearGroup.toPGL x * g⁻¹ := by
  induction g using QuotientGroup.induction_on with
  | H G =>
    induction x using QuotientGroup.induction_on with
    | H A =>
      let B : SL(2, K) := ⟨G.1 * A.1 * (G⁻¹).1, by
        rw [Matrix.det_mul, Matrix.det_mul, A.2, mul_one, ← Matrix.det_mul]
        have : G.1 * (G⁻¹).1 = 1 := congr_arg Units.val (mul_inv_cancel G)
        rw [this, Matrix.det_one]⟩
      refine ⟨QuotientGroup.mk B, ?_⟩
      rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk]
      change Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL B) =
        Matrix.ProjGenLinGroup.mk G * Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL A) *
          (Matrix.ProjGenLinGroup.mk G)⁻¹
      rw [← map_inv Matrix.ProjGenLinGroup.mk, ← map_mul Matrix.ProjGenLinGroup.mk, ← map_mul Matrix.ProjGenLinGroup.mk]
      congr 1; apply Units.ext; rfl

/-- Every `g ∈ PGL(2, K)` normalizes `PSL(2, K)` inside `PGL(2, K)`, inducing an automorphism
of `PSL(2, K)`. -/
def pglConjPSL (K : Type*) [Field K] [Finite K] (g : PGL(2, K)) :
    MulAut (PSL(2, K)) :=
  have hinj := Matrix.ProjectiveSpecialLinearGroup.toPGL_injective (n := Fin 2) (R := K)
  { toFun := fun x => (pglConjPSL_exists K g x).choose
    invFun := fun x => (pglConjPSL_exists K g⁻¹ x).choose
    left_inv := fun x => hinj (by
      have h1 := (pglConjPSL_exists K g x).choose_spec
      have h2 := (pglConjPSL_exists K g⁻¹ (pglConjPSL_exists K g x).choose).choose_spec
      rw [h2, h1]; group)
    right_inv := fun x => hinj (by
      have h1 := (pglConjPSL_exists K g⁻¹ x).choose_spec
      have h2 := (pglConjPSL_exists K g (pglConjPSL_exists K g⁻¹ x).choose).choose_spec
      rw [h2, h1]; group)
    map_mul' := fun x y => hinj (by
      have ha := (pglConjPSL_exists K g x).choose_spec
      have hb := (pglConjPSL_exists K g y).choose_spec
      have hab := (pglConjPSL_exists K g (x * y)).choose_spec
      rw [hab, map_mul, map_mul, ha, hb]; group) }

lemma pglConjPSL_spec {K : Type*} [Field K] [Finite K] (g : PGL(2, K)) (x : PSL(2, K)) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (pglConjPSL K g x) =
      g * Matrix.ProjectiveSpecialLinearGroup.toPGL x * g⁻¹ :=
  (pglConjPSL_exists K g x).choose_spec

private lemma toPGL_frobAutoPSL2 (p f : ℕ) [Fact p.Prime] (x : PSL(2, K2 p f)) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (frobAutoPSL2 p f x) =
      frobAutoPGL2 p f (Matrix.ProjectiveSpecialLinearGroup.toPGL x) := by
  induction x using QuotientGroup.induction_on with
  | H A =>
    change Matrix.ProjectiveSpecialLinearGroup.toPGL (QuotientGroup.mk (frobAutoSL2 p f A)) = _
    rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk]
    change Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL (frobAutoSL2 p f A)) =
      Matrix.ProjGenLinGroup.mk (frobAutoGL2 p f (Matrix.SpecialLinearGroup.toGL A))
    congr 1; apply Units.ext; rfl

private lemma toPGL_frobAutoPSL2_pow (p f : ℕ) [Fact p.Prime] (k : ℕ) (x : PSL(2, K2 p f)) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (((frobAutoPSL2 p f) ^ k) x) =
      ((frobAutoPGL2 p f) ^ k) (Matrix.ProjectiveSpecialLinearGroup.toPGL x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, toPGL_frobAutoPSL2, ih]

/-- Conjugation action of `PGammaL2 p f hf` on `PSL(2, GaloisField p f)`. -/
def pgammaL2ConjHom (p f : ℕ) [Fact p.Prime] (hf : f ≠ 0) :
    PGammaL2 p f hf →* MulAut (PSL(2, K2 p f)) where
  toFun g := (pglConjPSL (K2 p f) g.left) * ((frobAutoPSL2 p f) ^ (Multiplicative.toAdd g.right).val)
  map_one' := by
    apply MulEquiv.ext; intro x
    apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
    simp only [SemidirectProduct.one_left, SemidirectProduct.one_right, toAdd_one, ZMod.val_zero,
      pow_zero, mul_one, MulAut.one_apply, pglConjPSL_spec, one_mul, inv_one, mul_one]
  map_mul' g₁ g₂ := by
    haveI : NeZero f := ⟨hf⟩
    apply MulEquiv.ext; intro x
    apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
    simp only [MulAut.mul_apply, pglConjPSL_spec, toPGL_frobAutoPSL2_pow]
    change (g₁.left * (frobAutoPGL2 p f ^ (Multiplicative.toAdd g₁.right).val) g₂.left) *
        ((frobAutoPGL2 p f) ^ ((Multiplicative.toAdd g₁.right + Multiplicative.toAdd g₂.right).val))
          (Matrix.ProjectiveSpecialLinearGroup.toPGL x) *
        (g₁.left * (frobAutoPGL2 p f ^ (Multiplicative.toAdd g₁.right).val) g₂.left)⁻¹ =
      g₁.left * ((frobAutoPGL2 p f) ^ (Multiplicative.toAdd g₁.right).val)
        (g₂.left * ((frobAutoPGL2 p f) ^ (Multiplicative.toAdd g₂.right).val)
          (Matrix.ProjectiveSpecialLinearGroup.toPGL x) * g₂.left⁻¹) * g₁.left⁻¹
    rw [map_mul, map_mul, map_inv]
    have hpow : ((frobAutoPGL2 p f) ^ ((Multiplicative.toAdd g₁.right + Multiplicative.toAdd g₂.right).val)) =
        (frobAutoPGL2 p f) ^ (Multiplicative.toAdd g₁.right).val *
        (frobAutoPGL2 p f) ^ (Multiplicative.toAdd g₂.right).val := by
      rw [ZMod.val_add, ← pow_add]
      have hmod := Nat.div_add_mod ((Multiplicative.toAdd g₁.right).val + (Multiplicative.toAdd g₂.right).val) f
      conv_rhs => rw [← hmod, pow_add, pow_mul, frobAutoPGL2_pow_eq_one p f hf, one_pow, one_mul]
    rw [hpow, MulAut.mul_apply, mul_inv_rev]; group

set_option maxHeartbeats 1200000 in
/-- **Automorphism Classification of `PSL_2(p^f)`** (CFSG-free): for every prime power `p^f ≥ 4`,
`pgammaL2ConjHom p f` is an isomorphism `PGammaL2 p f hf ≃* MulAut (PSL(2, GaloisField p f))`. -/
theorem pgammaL2ConjHom_bijective (p f : ℕ) [Fact p.Prime] [NeZero f] (hq : 4 ≤ p ^ f) :
    Function.Bijective (pgammaL2ConjHom p f (NeZero.ne f)) := by
  haveI : Fintype (K2 p f) := Fintype.ofFinite (K2 p f)
  have hf : f ≠ 0 := NeZero.ne f
  have hp_prime : p.Prime := Fact.out
  have hKcard : Nat.card (K2 p f) = p ^ f := k2_card p f
  let π : SL(2, K2 p f) →* PSL(2, K2 p f) := QuotientGroup.mk' (Subgroup.center (SL(2, K2 p f)))
  let ι : PSL(2, K2 p f) →* PGL(2, K2 p f) := Matrix.ProjectiveSpecialLinearGroup.toPGL
  have hι_inj : Function.Injective ι := Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  let ep : K2 p f → PSL(2, K2 p f) := fun c => π (sl2Ep c)
  let em : K2 p f → PSL(2, K2 p f) := fun c => π (sl2Em c)
  have hcent_mul_inv : ∀ A B : SL(2, K2 p f), π A = π B → A * B⁻¹ ∈ Subgroup.center (SL(2, K2 p f)) :=
    fun A B h => (Subgroup.Normal.mem_comm_iff (inferInstance : (Subgroup.center (SL(2, K2 p f))).Normal)).mp
      (QuotientGroup.eq.mp h.symm)
  have hep_inj : Function.Injective ep := fun a b hab => by
    have h1 : sl2Ep a * (sl2Ep b)⁻¹ ∈ Subgroup.center (SL(2, K2 p f)) := hcent_mul_inv _ _ hab
    have hinv : (sl2Ep b)⁻¹ = sl2Ep (-b) := inv_eq_of_mul_eq_one_left (by rw [sl2Ep_mul, neg_add_cancel, sl2Ep_zero])
    rw [hinv, sl2Ep_mul] at h1
    have hcomm := congr_arg Subtype.val (Subgroup.mem_center_iff.mp h1 (sl2Em 1))
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hcomm
    have h00 := congr_fun (congr_fun hcomm 0) 0
    simp only [sl2Em, sl2Ep, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h00
    linear_combination -h00
  have hem_inj : Function.Injective em := fun a b hab => by
    have h1 : sl2Em a * (sl2Em b)⁻¹ ∈ Subgroup.center (SL(2, K2 p f)) := hcent_mul_inv _ _ hab
    have hinv : (sl2Em b)⁻¹ = sl2Em (-b) := inv_eq_of_mul_eq_one_left (by rw [sl2Em_mul, neg_add_cancel, sl2Em_zero])
    rw [hinv, sl2Em_mul] at h1
    have hcomm := congr_arg Subtype.val (Subgroup.mem_center_iff.mp h1 (sl2Ep 1))
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hcomm
    have h00 := congr_fun (congr_fun hcomm 0) 0
    simp only [sl2Em, sl2Ep, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h00
    linear_combination h00
  have hep_frob : ∀ (k : ℕ) (c : K2 p f), ((frobAutoPSL2 p f) ^ k) (ep c) = ep (((galoisFrobEquiv p f) ^ k) c) := by
    intro k c
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', MulAut.mul_apply, RingAut.mul_apply, ih]
      change QuotientGroup.mk (frobAutoSL2 p f (sl2Ep _)) = QuotientGroup.mk (sl2Ep _)
      congr 1; apply Subtype.ext
      change (Matrix.SpecialLinearGroup.map (galoisFrobEquiv p f).toRingHom (sl2Ep _)).1 = (sl2Ep _).1
      rw [Matrix.SpecialLinearGroup.map_apply_coe]; ext i j
      rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;> simp [sl2Ep]
  have hem_frob : ∀ (k : ℕ) (c : K2 p f), ((frobAutoPSL2 p f) ^ k) (em c) = em (((galoisFrobEquiv p f) ^ k) c) := by
    intro k c
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', MulAut.mul_apply, RingAut.mul_apply, ih]
      change QuotientGroup.mk (frobAutoSL2 p f (sl2Em _)) = QuotientGroup.mk (sl2Em _)
      congr 1; apply Subtype.ext
      change (Matrix.SpecialLinearGroup.map (galoisFrobEquiv p f).toRingHom (sl2Em _)).1 = (sl2Em _).1
      rw [Matrix.SpecialLinearGroup.map_apply_coe]; ext i j
      rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;> simp [sl2Em]
  -- Helper: when does `G ∈ GL_2(K2 p f)` conjugate `E_+(c)` into `{E_+(x)}` (or `{E_-(x)}`)?
  have hgl_conj_ep_mem : ∀ (G : Matrix.GeneralLinearGroup (Fin 2) (K2 p f)) (c d : K2 p f),
      pglConjPSL (K2 p f) (Matrix.ProjGenLinGroup.mk G) (ep c) = ep d ↔
      G.1 * (sl2Ep c).1 * (G⁻¹).1 = (sl2Ep d).1 ∨ G.1 * (sl2Ep c).1 * (G⁻¹).1 = -((sl2Ep d).1) := by
    intro G c d
    have hdet : (G.1 * (sl2Ep c).1 * (G⁻¹).1).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, (sl2Ep c).2, mul_one, ← Matrix.det_mul]
      have : G.1 * (G⁻¹).1 = 1 := congr_arg Units.val (mul_inv_cancel G)
      rw [this, Matrix.det_one]
    let B : SL(2, K2 p f) := ⟨G.1 * (sl2Ep c).1 * (G⁻¹).1, hdet⟩
    have hconj : pglConjPSL (K2 p f) (Matrix.ProjGenLinGroup.mk G) (ep c) = π B := hι_inj (by
      dsimp only [ι]
      rw [pglConjPSL_spec]
      change Matrix.ProjGenLinGroup.mk G * Matrix.ProjectiveSpecialLinearGroup.toPGL (QuotientGroup.mk (sl2Ep c)) * (Matrix.ProjGenLinGroup.mk G)⁻¹ =
        Matrix.ProjectiveSpecialLinearGroup.toPGL (QuotientGroup.mk B)
      rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
        ← map_inv Matrix.ProjGenLinGroup.mk, ← map_mul Matrix.ProjGenLinGroup.mk, ← map_mul Matrix.ProjGenLinGroup.mk]
      congr 1; apply Units.ext; rfl)
    rw [hconj]
    constructor
    · intro h
      have hcent : B * (sl2Ep d)⁻¹ ∈ Subgroup.center (SL(2, K2 p f)) := hcent_mul_inv _ _ h
      set M := B * (sl2Ep d)⁻¹
      have hM := Subgroup.mem_center_iff.mp hcent
      have h1 : (sl2Ep 1).1 * M.1 = M.1 * (sl2Ep 1).1 := congr_arg Subtype.val (hM (sl2Ep 1))
      have h2 : (sl2Em 1).1 * M.1 = M.1 * (sl2Em 1).1 := congr_arg Subtype.val (hM (sl2Em 1))
      have h10 : M.1 1 0 = 0 := by
        have := congr_fun (congr_fun h1 1) 1
        simp only [sl2Ep, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
        linear_combination -this
      have h01 : M.1 0 1 = 0 := by
        have := congr_fun (congr_fun h2 0) 0
        simp only [sl2Em, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
        linear_combination -this
      have h00_11 : M.1 0 0 = M.1 1 1 := by
        have := congr_fun (congr_fun h1 0) 1
        simp only [sl2Ep, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, h01] at this
        linear_combination -this
      have hsq : M.1 0 0 ^ 2 = 1 := by
        have hd := M.2; rw [Matrix.det_fin_two, h01, h10, ← h00_11, mul_zero, sub_zero, ← sq] at hd; exact hd
      have hBM : B.1 = M.1 * (sl2Ep d).1 := by
        have : B = M * sl2Ep d := by dsimp only [M]; group
        exact congr_arg Subtype.val this
      rcases sq_eq_one_iff.mp hsq with h1' | hm1'
      · left; change B.1 = _; rw [hBM]; ext i j
        rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, ← h00_11, h1']
      · right; change B.1 = _; rw [hBM]; ext i j
        rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, ← h00_11, hm1']
    · rintro (h | h)
      · have hEq : B = sl2Ep d := Subtype.ext h; rw [hEq]
      · have hEq : B = (-1 : SL(2, K2 p f)) * sl2Ep d := Subtype.ext (by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, neg_one_mul]
          exact h)
        rw [hEq, map_mul]
        have hm1 : π (-1 : SL(2, K2 p f)) = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_center_iff.mpr fun X => by
          apply Subtype.ext
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
          ext i j
          rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two])
        rw [hm1, one_mul]
  -- Now prove INJECTIVITY and SURJECTIVITY of `pgammaL2ConjHom p f hf`!
  constructor
  · -- Injectivity: ker(pgammaL2ConjHom) = ⊥!
    rw [injective_iff_map_eq_one]; intro g hg
    induction hgl : g.left using QuotientGroup.induction_on with
    | H G =>
      -- g acts trivially on PSL(2, K), so `pglConjPSL G` acts as `frob^(-k)`!
      let k' : ℕ := (f - (Multiplicative.toAdd g.right).val) % f
      have hk'_add : ((Multiplicative.toAdd g.right).val + k') % f = 0 := by
        have hlt := ZMod.val_lt (Multiplicative.toAdd g.right)
        by_cases h0 : (Multiplicative.toAdd g.right).val = 0
        · simp [k', h0]
        · dsimp only [k']; rw [Nat.mod_eq_of_lt (by omega : f - (Multiplicative.toAdd g.right).val < f),
            Nat.add_sub_of_le (le_of_lt hlt), Nat.mod_self]
      have hact : ∀ x : PSL(2, K2 p f), pglConjPSL (K2 p f) (Matrix.ProjGenLinGroup.mk G) x = ((frobAutoPSL2 p f) ^ k') x := fun x => by
        have h1 := MulEquiv.congr_fun hg (((frobAutoPSL2 p f) ^ k') x)
        change pglConjPSL (K2 p f) g.left (((frobAutoPSL2 p f) ^ (Multiplicative.toAdd g.right).val) (((frobAutoPSL2 p f) ^ k') x)) =
          ((frobAutoPSL2 p f) ^ k') x at h1
        have hcomb : ((frobAutoPSL2 p f) ^ (Multiplicative.toAdd g.right).val) (((frobAutoPSL2 p f) ^ k') x) =
            ((frobAutoPSL2 p f) ^ ((Multiplicative.toAdd g.right).val + k')) x := by
          rw [pow_add]; rfl
        rw [show g.left = Matrix.ProjGenLinGroup.mk G from hgl, hcomb] at h1
        have hpow1 : (frobAutoPSL2 p f) ^ ((Multiplicative.toAdd g.right).val + k') = 1 := by
          have hdiv := Nat.div_add_mod ((Multiplicative.toAdd g.right).val + k') f
          rw [← hdiv, hk'_add, add_zero, pow_mul, frobAutoPSL2_pow_eq_one p f hf, one_pow]
        rwa [hpow1, MulAut.one_apply] at h1
      -- Since `frob^k'` fixes `ep 1` and `em 1`, `G` fixes `ep 1` and `em 1`, hence `G` is scalar (`QuotientGroup.mk G = 1`)!
      have hG_ep1 : pglConjPSL (K2 p f) (Matrix.ProjGenLinGroup.mk G) (ep 1) = ep 1 := by
        rw [hact, hep_frob, map_one]
      have hG_em1 : pglConjPSL (K2 p f) (Matrix.ProjGenLinGroup.mk G) (em 1) = em 1 := by
        rw [hact, hem_frob, map_one]
      have hG_ep : G.1 * (sl2Ep 1).1 = (sl2Ep 1).1 * G.1 ∨ G.1 * (sl2Ep 1).1 = -((sl2Ep 1).1 * G.1) := by
        rcases (hgl_conj_ep_mem G 1 1).mp hG_ep1 with h | h
        · left; have := congr_arg (· * G.1) h; simp only [Matrix.mul_assoc] at this
          have hGinv : (G⁻¹).1 * G.1 = 1 := congr_arg Units.val (inv_mul_cancel G)
          rwa [hGinv, Matrix.mul_one] at this
        · right; have := congr_arg (· * G.1) h; simp only [Matrix.mul_assoc, Matrix.neg_mul] at this
          have hGinv : (G⁻¹).1 * G.1 = 1 := congr_arg Units.val (inv_mul_cancel G)
          rwa [hGinv, Matrix.mul_one] at this
      -- Trace of G * E_+(1) * G⁻¹ equals trace of E_+(1) = 2, so in char ≠ 2 the `-` sign is impossible (2 ≠ -2),
      -- and in char 2, `-1 = 1`! Wait: check `(G * E_+(1) * G⁻¹)` directly: its trace is 2!
      have hG_comm_ep : G.1 * (sl2Ep 1).1 = (sl2Ep 1).1 * G.1 := by
        rcases hG_ep with h | h
        · exact h
        · have htr : (G.1 * (sl2Ep 1).1 * (G⁻¹).1).trace = (sl2Ep 1).1.trace := by
            rw [Matrix.trace_mul_cycle, show (G⁻¹).1 * G.1 = 1 from congr_arg Units.val (inv_mul_cancel G), Matrix.one_mul]
          have hneg : G.1 * (sl2Ep 1).1 * (G⁻¹).1 = -((sl2Ep 1).1) := by
            rw [h, Matrix.neg_mul, Matrix.mul_assoc, show G.1 * (G⁻¹).1 = 1 from congr_arg Units.val (mul_inv_cancel G), Matrix.mul_one]
          rw [hneg, Matrix.trace_neg] at htr
          have htr2 : (sl2Ep (1 : K2 p f)).1.trace = 2 := by
            simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, sl2Ep]; ring
          rw [htr2] at htr
          have h2eq0 : (2 : K2 p f) = 0 := by
            have h4 : (4 : K2 p f) = 0 := by linear_combination -htr
            have h2sq : (2 : K2 p f) * 2 = 0 := by linear_combination h4
            exact (mul_eq_zero.mp h2sq).elim id id
          rw [h]; ext i j; simp only [Matrix.neg_apply]; linear_combination -(((sl2Ep (1 : K2 p f)).1 * G.1) i j) * h2eq0
      -- Similarly `G` commutes with `sl2Em 1`!
      have hG_comm_em : G.1 * (sl2Em 1).1 = (sl2Em 1).1 * G.1 := by
        have hdet : (G.1 * (sl2Em 1).1 * (G⁻¹).1).det = 1 := by
          rw [Matrix.det_mul, Matrix.det_mul, (sl2Em 1).2, mul_one, ← Matrix.det_mul]
          have : G.1 * (G⁻¹).1 = 1 := congr_arg Units.val (mul_inv_cancel G)
          rw [this, Matrix.det_one]
        let B : SL(2, K2 p f) := ⟨G.1 * (sl2Em 1).1 * (G⁻¹).1, hdet⟩
        have hconj : pglConjPSL (K2 p f) (Matrix.ProjGenLinGroup.mk G) (em 1) = π B := hι_inj (by
          dsimp only [ι]
          rw [pglConjPSL_spec]
          change Matrix.ProjGenLinGroup.mk G * Matrix.ProjectiveSpecialLinearGroup.toPGL (QuotientGroup.mk (sl2Em 1)) * (Matrix.ProjGenLinGroup.mk G)⁻¹ =
            Matrix.ProjectiveSpecialLinearGroup.toPGL (QuotientGroup.mk B)
          rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
            ← map_inv Matrix.ProjGenLinGroup.mk, ← map_mul Matrix.ProjGenLinGroup.mk, ← map_mul Matrix.ProjGenLinGroup.mk]
          congr 1; apply Units.ext; rfl)
        rw [hconj] at hG_em1
        have hcent : B * (sl2Em 1)⁻¹ ∈ Subgroup.center (SL(2, K2 p f)) := hcent_mul_inv _ _ hG_em1
        set M := B * (sl2Em 1)⁻¹
        have hM := Subgroup.mem_center_iff.mp hcent
        have h1 : (sl2Ep 1).1 * M.1 = M.1 * (sl2Ep 1).1 := congr_arg Subtype.val (hM (sl2Ep 1))
        have h2 : (sl2Em 1).1 * M.1 = M.1 * (sl2Em 1).1 := congr_arg Subtype.val (hM (sl2Em 1))
        have h10 : M.1 1 0 = 0 := by
          have := congr_fun (congr_fun h1 1) 1
          simp only [sl2Ep, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
          linear_combination -this
        have h01 : M.1 0 1 = 0 := by
          have := congr_fun (congr_fun h2 0) 0
          simp only [sl2Em, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
          linear_combination -this
        have h00_11 : M.1 0 0 = M.1 1 1 := by
          have := congr_fun (congr_fun h1 0) 1
          simp only [sl2Ep, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, h01] at this
          linear_combination -this
        have hsq : M.1 0 0 ^ 2 = 1 := by
          have hd := M.2; rw [Matrix.det_fin_two, h01, h10, ← h00_11, mul_zero, sub_zero, ← sq] at hd; exact hd
        have hBM : B.1 = M.1 * (sl2Em 1).1 := by
          have : B = M * sl2Em 1 := by dsimp only [M]; group
          exact congr_arg Subtype.val this
        have hG_em : G.1 * (sl2Em 1).1 = (sl2Em 1).1 * G.1 ∨ G.1 * (sl2Em 1).1 = -((sl2Em 1).1 * G.1) := by
          rcases sq_eq_one_iff.mp hsq with h1' | hm1'
          · left
            have hBeq : G.1 * (sl2Em 1).1 * (G⁻¹).1 = (sl2Em 1).1 := by
              change B.1 = _; rw [hBM]; ext i j
              rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, ← h00_11, h1']
            have := congr_arg (· * G.1) hBeq; simp only [Matrix.mul_assoc] at this
            rwa [show (G⁻¹).1 * G.1 = 1 from congr_arg Units.val (inv_mul_cancel G), Matrix.mul_one] at this
          · right
            have hBeq : G.1 * (sl2Em 1).1 * (G⁻¹).1 = -((sl2Em 1).1) := by
              change B.1 = _; rw [hBM]; ext i j
              rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, ← h00_11, hm1']
            have := congr_arg (· * G.1) hBeq; simp only [Matrix.mul_assoc, Matrix.neg_mul] at this
            rwa [show (G⁻¹).1 * G.1 = 1 from congr_arg Units.val (inv_mul_cancel G), Matrix.mul_one] at this
        rcases hG_em with h | h
        · exact h
        · have htr : (G.1 * (sl2Em 1).1 * (G⁻¹).1).trace = (sl2Em 1).1.trace := by
            rw [Matrix.trace_mul_cycle, show (G⁻¹).1 * G.1 = 1 from congr_arg Units.val (inv_mul_cancel G), Matrix.one_mul]
          have hneg : G.1 * (sl2Em 1).1 * (G⁻¹).1 = -((sl2Em 1).1) := by
            rw [h, Matrix.neg_mul, Matrix.mul_assoc, show G.1 * (G⁻¹).1 = 1 from congr_arg Units.val (mul_inv_cancel G), Matrix.mul_one]
          rw [hneg, Matrix.trace_neg] at htr
          have htr2 : (sl2Em (1 : K2 p f)).1.trace = 2 := by
            simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, sl2Em]; ring
          rw [htr2] at htr
          have h2eq0 : (2 : K2 p f) = 0 := by
            have h4 : (4 : K2 p f) = 0 := by linear_combination -htr
            exact (mul_eq_zero.mp (by linear_combination h4 : (2 : K2 p f) * 2 = 0)).elim id id
          rw [h]; ext i j; simp only [Matrix.neg_apply]; linear_combination -(((sl2Em (1 : K2 p f)).1 * G.1) i j) * h2eq0
      -- Commuting with `sl2Ep 1` and `sl2Em 1` forces `G` scalar, so `g.left = 1`!
      have hG_scalar : G ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (K2 p f)) := by
        have h10 : G.1 1 0 = 0 := by
          have := congr_fun (congr_fun hG_comm_ep 1) 1
          simp only [sl2Ep, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
          linear_combination this
        have h01 : G.1 0 1 = 0 := by
          have := congr_fun (congr_fun hG_comm_em 0) 0
          simp only [sl2Em, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
          linear_combination this
        have h00_11 : G.1 0 0 = G.1 1 1 := by
          have := congr_fun (congr_fun hG_comm_ep 0) 1
          simp only [sl2Ep, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, h01] at this
          linear_combination this
        rw [Subgroup.mem_center_iff]; intro H; apply Units.ext; simp only [gl2_val_mul]; ext i j
        rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, ← h00_11, mul_comm]
      have hg_left : g.left = 1 := by rw [hgl]; exact (QuotientGroup.eq_one_iff G).mpr hG_scalar
      -- Now `frob^k'` fixes `ep c` for ALL `c : K2 p f`, so `c^(p^k') = c` for all `c : K2 p f` ⇒ `k' = 0` ⇒ `g.right = 1`!
      have hall_fix : ∀ c : K2 p f, c ^ (p ^ k') = c := fun c => by
        have h1 := hact (ep c)
        rw [show (Matrix.ProjGenLinGroup.mk G : PGL(2, K2 p f)) = g.left from hgl.symm, hg_left] at h1
        have h1_id : pglConjPSL (K2 p f) 1 (ep c) = ep c := hι_inj (by dsimp only [ι]; rw [pglConjPSL_spec]; group)
        rw [h1_id, hep_frob] at h1
        have h2 := hep_inj h1.symm
        rwa [galoisFrobEquiv_pow_apply] at h2
      have hk'0 : k' = 0 := by
        by_contra hk_ne
        have hk_lt : k' < f := Nat.mod_lt _ (NeZero.pos f)
        have hQ_ne0 : (Polynomial.X ^ (p ^ k') - Polynomial.X : Polynomial (K2 p f)) ≠ 0 := fun h0 => by
          have hc := congr_arg (fun q : Polynomial (K2 p f) => q.coeff (p ^ k')) h0
          have hgt1 : 1 < p ^ k' := one_lt_pow₀ hp_prime.one_lt hk_ne
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, hgt1.ne, hgt1.ne'] at hc
        have hsub : (Finset.univ : Finset (K2 p f)) ⊆ (Polynomial.X ^ (p ^ k') - Polynomial.X : Polynomial (K2 p f)).roots.toFinset := by
          intro c _; rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne0, Polynomial.IsRoot.def]
          simp [hall_fix c]
        have hle : p ^ f ≤ p ^ k' := by
          rw [← hKcard, Nat.card_eq_fintype_card, ← Finset.card_univ]
          refine (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_))
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by rw [Polynomial.natDegree_X_pow]) ?_)
          rw [Polynomial.natDegree_X]; exact Nat.one_le_pow _ _ hp_prime.pos
        have hlt_pow : p ^ k' < p ^ f := Nat.pow_lt_pow_right hp_prime.one_lt hk_lt
        omega
      have hg_right : g.right = 1 := by
        apply Multiplicative.toAdd.injective; rw [toAdd_one]
        apply ZMod.val_injective f; rw [ZMod.val_zero]
        have hlt := ZMod.val_lt (Multiplicative.toAdd g.right)
        by_contra hne
        have : k' = f - (Multiplicative.toAdd g.right).val := Nat.mod_eq_of_lt (by omega)
        omega
      ext
      · exact hg_left
      · exact hg_right
  · -- Surjectivity: every α : MulAut (PSL(2, K2 p f)) lies in the range of `pgammaL2ConjHom p f hf`!
    intro α
    -- Step 1: Up := {ep c} and Um := {em c} are Sylow p-subgroups of PSL(2, K)!
    let Up : Subgroup (PSL(2, K2 p f)) :=
      { carrier := {x | ∃ c : K2 p f, x = ep c}
        one_mem' := ⟨0, by dsimp only [ep]; rw [sl2Ep_zero, map_one]⟩
        mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by dsimp only [ep]; rw [← map_mul, sl2Ep_mul]⟩
        inv_mem' := by
          rintro _ ⟨a, rfl⟩
          exact ⟨-a, by dsimp only [ep]; rw [← map_inv, inv_eq_of_mul_eq_one_left (by rw [sl2Ep_mul, neg_add_cancel, sl2Ep_zero])]⟩ }
    let Um : Subgroup (PSL(2, K2 p f)) :=
      { carrier := {x | ∃ c : K2 p f, x = em c}
        one_mem' := ⟨0, by dsimp only [em]; rw [sl2Em_zero, map_one]⟩
        mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by dsimp only [em]; rw [← map_mul, sl2Em_mul]⟩
        inv_mem' := by
          rintro _ ⟨a, rfl⟩
          exact ⟨-a, by dsimp only [em]; rw [← map_inv, inv_eq_of_mul_eq_one_left (by rw [sl2Em_mul, neg_add_cancel, sl2Em_zero])]⟩ }
    have hUp_card : Nat.card Up = p ^ f := by
      let e : K2 p f ≃ Up := Equiv.ofBijective (fun c => ⟨ep c, ⟨c, rfl⟩⟩)
        ⟨fun a b h => hep_inj (congr_arg Subtype.val h), fun ⟨_, c, rfl⟩ => ⟨c, rfl⟩⟩
      rw [← Nat.card_congr e, hKcard]
    have hUm_card : Nat.card Um = p ^ f := by
      let e : K2 p f ≃ Um := Equiv.ofBijective (fun c => ⟨em c, ⟨c, rfl⟩⟩)
        ⟨fun a b h => hem_inj (congr_arg Subtype.val h), fun ⟨_, c, rfl⟩ => ⟨c, rfl⟩⟩
      rw [← Nat.card_congr e, hKcard]
    have hPSL_card_ppart : pPart p (Nat.card (PSL(2, K2 p f))) = p ^ f := by
      have hSL : Nat.card (SL(2, K2 p f)) = p ^ f * ((p ^ f) ^ 2 - 1) := by
        rw [card_SL2_field (K2 p f), hKcard]
      have hZ_dvd : Nat.card (Subgroup.center (SL(2, K2 p f))) ∣ 2 := by
        -- Center of SL(2, K2 p f) has size 1 (char 2) or 2 (odd char), always coprime to p or dividing 2!
        have hle : Nat.card (Subgroup.center (SL(2, K2 p f))) ≤ 2 := by
          -- Every central element is ±1
          let S2 : Finset (SL(2, K2 p f)) := {1, -1}
          have hsub : ∀ z : Subgroup.center (SL(2, K2 p f)), z.1 ∈ S2 := fun z => by
            have hM := Subgroup.mem_center_iff.mp z.2
            have h1 := congr_arg Subtype.val (hM (sl2Ep 1)); have h2 := congr_arg Subtype.val (hM (sl2Em 1))
            rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h1 h2
            have h10 : z.1.1 1 0 = 0 := by
              have := congr_fun (congr_fun h1 1) 1
              simp only [sl2Ep, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
                mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
              linear_combination -this
            have h01 : z.1.1 0 1 = 0 := by
              have := congr_fun (congr_fun h2 0) 0
              simp only [sl2Em, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
                mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
              linear_combination -this
            have h00_11 : z.1.1 0 0 = z.1.1 1 1 := by
              have := congr_fun (congr_fun h1 0) 1
              simp only [sl2Ep, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
                mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, h01] at this
              linear_combination -this
            have hsq : z.1.1 0 0 ^ 2 = 1 := by
              have hd := z.1.2; rw [Matrix.det_fin_two, h01, h10, ← h00_11, mul_zero, sub_zero, ← sq] at hd; exact hd
            rcases sq_eq_one_iff.mp hsq with h1' | hm1'
            · simp only [S2, Finset.mem_insert, Finset.mem_singleton]; left
              apply Subtype.ext; ext i j
              rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
                simp [Matrix.SpecialLinearGroup.coe_one, h01, h10, ← h00_11, h1']
            · simp only [S2, Finset.mem_insert, Finset.mem_singleton]; right
              apply Subtype.ext; ext i j
              rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
                simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, h01, h10, ← h00_11, hm1']
          have hinj : Function.Injective (fun z : Subgroup.center (SL(2, K2 p f)) => (⟨z.1, hsub z⟩ : S2)) :=
            fun a b h => Subtype.ext (congr_arg (Subtype.val : S2 → SL(2, K2 p f)) h)
          calc Nat.card (Subgroup.center (SL(2, K2 p f))) ≤ Nat.card S2 := Nat.card_le_card_of_injective _ hinj
            _ = S2.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe S2)
            _ ≤ 2 := Finset.card_le_two
        have hpos : 0 < Nat.card (Subgroup.center (SL(2, K2 p f))) := Nat.card_pos
        have : Nat.card (Subgroup.center (SL(2, K2 p f))) = 1 ∨ Nat.card (Subgroup.center (SL(2, K2 p f))) = 2 := by omega
        rcases this with h | h <;> rw [h] <;> decide
      have hUp_dvd : p ^ f ∣ Nat.card (PSL(2, K2 p f)) := hUp_card ▸ Subgroup.card_subgroup_dvd_card Up
      have hquot := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL(2, K2 p f)))
      -- |PSL(2, K2 p f)| * |Z(SL_2)| = p^f * ((p^f)^2 - 1), and p^f ∣ |PSL(2, K2 p f)| while gcd(p, (p^f)^2 - 1) = 1!
      have hndvd : ¬ p ∣ (p ^ f) ^ 2 - 1 := fun hd => by
        have hp_pow : p ∣ (p ^ f) ^ 2 := dvd_pow (dvd_pow_self p hf) (by decide)
        have h1 : p ∣ 1 := (Nat.dvd_sub_iff_right (by nlinarith : 1 ≤ (p ^ f) ^ 2) hp_pow).mp hd
        exact hp_prime.not_dvd_one h1
      have hPSL_dvd : Nat.card (PSL(2, K2 p f)) ∣ p ^ f * ((p ^ f) ^ 2 - 1) := ⟨_, by rw [← hSL]; exact hquot⟩
      have hq2m1_ne : (p ^ f) ^ 2 - 1 ≠ 0 := by
        have h16 : 16 ≤ (p ^ f) ^ 2 := by nlinarith
        omega
      have hle_fac : (Nat.card (PSL(2, K2 p f))).factorization p ≤ f := by
        have h1 := (Nat.factorization_le_iff_dvd Nat.card_pos.ne'
          (mul_ne_zero (pow_ne_zero f hp_prime.ne_zero) hq2m1_ne)).mpr hPSL_dvd p
        rw [Nat.factorization_mul (pow_ne_zero f hp_prime.ne_zero) hq2m1_ne, Finsupp.add_apply,
          Nat.Prime.factorization_pow hp_prime, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero] at h1
        exact h1
      have hge_fac : f ≤ (Nat.card (PSL(2, K2 p f))).factorization p := by
        have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero f hp_prime.ne_zero) Nat.card_pos.ne').mpr hUp_dvd p
        rwa [Nat.Prime.factorization_pow hp_prime, Finsupp.single_eq_same] at h1
      unfold pPart; rw [le_antisymm hle_fac hge_fac]
    have hUp_p : IsPGroup p Up := IsPGroup.of_card hUp_card
    have hUm_p : IsPGroup p Um := IsPGroup.of_card hUm_card
    let sylOfCard : ∀ (H : Subgroup (PSL(2, K2 p f))), IsPGroup p H → Nat.card H = p ^ f → Sylow p (PSL(2, K2 p f)) :=
      fun H hHp hHc =>
        let P := hHp.exists_le_sylow.choose
        have hle : H ≤ (P : Subgroup (PSL(2, K2 p f))) := hHp.exists_le_sylow.choose_spec
        have heq : (P : Subgroup (PSL(2, K2 p f))) = H := (Subgroup.eq_of_le_of_card_ge hle (by
          have h1 := P.card_eq_multiplicity; change Nat.card P = pPart p (Nat.card (PSL(2, K2 p f))) at h1
          rw [h1, hPSL_card_ppart, hHc])).symm
        { toSubgroup := H, isPGroup' := hHp,
          is_maximal' := fun {Q} hQp hHQ => by rw [← heq] at hHQ ⊢; exact P.is_maximal' hQp hHQ }
    let P_up : Sylow p (PSL(2, K2 p f)) := sylOfCard Up hUp_p hUp_card
    let P_um : Sylow p (PSL(2, K2 p f)) := sylOfCard Um hUm_p hUm_card
    -- Step 2: By Sylow conjugacy, ∃ g₁ ∈ PSL(2, K) with g₁ * α(Up) * g₁⁻¹ = Up!
    let Q1 : Sylow p (PSL(2, K2 p f)) := sylOfCard (Up.map α.toMonoidHom)
      (hUp_p.of_surjective (Up.equivMapOfInjective α.toMonoidHom α.injective).toMonoidHom
        (Up.equivMapOfInjective α.toMonoidHom α.injective).surjective)
      (by rw [← Nat.card_congr (Up.equivMapOfInjective α.toMonoidHom α.injective).toEquiv, hUp_card])
    obtain ⟨g₁, hg₁⟩ := MulAction.exists_smul_eq (PSL(2, K2 p f)) Q1 P_up
    let α1 : MulAut (PSL(2, K2 p f)) := α.trans (MulAut.conj g₁)
    have hα1_Up : Up.map α1.toMonoidHom = Up := by
      have h1 : (g₁ • Q1 : Sylow p (PSL(2, K2 p f))) = P_up := hg₁
      have h2 := congr_arg (fun P : Sylow p (PSL(2, K2 p f)) => (P : Subgroup (PSL(2, K2 p f)))) h1
      change (Up.map α.toMonoidHom).map (MulAut.conj g₁).toMonoidHom = Up at h2
      rwa [Subgroup.map_map] at h2
    -- Step 3: α1(Um) ≠ Up is a Sylow p-subgroup of PSL(2, K), so ∃ u ∈ K with ep u * α1(Um) * (ep u)⁻¹ = Um!
    let Q2 : Sylow p (PSL(2, K2 p f)) := sylOfCard (Um.map α1.toMonoidHom)
      (hUm_p.of_surjective (Um.equivMapOfInjective α1.toMonoidHom α1.injective).toMonoidHom
        (Um.equivMapOfInjective α1.toMonoidHom α1.injective).surjective)
      (by rw [← Nat.card_congr (Um.equivMapOfInjective α1.toMonoidHom α1.injective).toEquiv, hUm_card])
    obtain ⟨g₂, hg₂⟩ := MulAction.exists_smul_eq (PSL(2, K2 p f)) P_up Q2
    have hQ2_ne : (Q2 : Subgroup (PSL(2, K2 p f))) ≠ Up := by
      intro heq
      have : em 1 ∈ Up := by
        have hmem : α1 (em 1) ∈ Up := heq ▸ ⟨em 1, ⟨1, rfl⟩, rfl⟩
        rw [← hα1_Up] at hmem; rcases hmem with ⟨x, hx, hxe⟩
        exact (α1.injective hxe) ▸ hx
      rcases this with ⟨c, hc⟩
      have hcent : sl2Em 1 * (sl2Ep c)⁻¹ ∈ Subgroup.center (SL(2, K2 p f)) := hcent_mul_inv _ _ hc
      have hM := congr_arg Subtype.val (Subgroup.mem_center_iff.mp hcent (sl2Ep 1))
      have hinv : (sl2Ep c)⁻¹ = sl2Ep (-c) := inv_eq_of_mul_eq_one_left (by rw [sl2Ep_mul, neg_add_cancel, sl2Ep_zero])
      rw [hinv] at hM
      simp only [Matrix.SpecialLinearGroup.coe_mul] at hM
      have h10 := congr_fun (congr_fun hM 1) 1
      simp only [sl2Em, sl2Ep, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h10
      exact one_ne_zero (by linear_combination -h10)
    -- Lift g₂ to A₂ ∈ SL(2, K2 p f); since g₂ • Up = Q2 ≠ Up, A₂ 1 0 ≠ 0, so A₂ = E_+(u) * D * W * E_+(b)!
    obtain ⟨A₂, hA₂⟩ := QuotientGroup.mk_surjective g₂
    have hA₂_10 : A₂.1 1 0 ≠ 0 := by
      intro h10
      apply hQ2_ne
      have hnorm_A₂ : g₂ • P_up = P_up := by
        apply Sylow.ext; change Up.map (MulAut.conj g₂).toMonoidHom = Up
        apply Subgroup.eq_of_le_of_card_ge _ (by
          rw [Nat.card_congr (Up.equivMapOfInjective (MulAut.conj g₂).toMonoidHom (MulAut.conj g₂).injective).symm.toEquiv])
        rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
        have h00_ne : A₂.1 0 0 ≠ 0 := fun h0 => by
          have hd := A₂.2; rw [Matrix.det_fin_two, h0, h10] at hd; simp at hd
        let u : (K2 p f)ˣ := Units.mk0 (A₂.1 0 0) h00_ne
        have h11 : A₂.1 1 1 = (u : K2 p f)⁻¹ := by
          have hd := A₂.2; rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
          apply mul_left_cancel₀ h00_ne; rw [hd, show (u : K2 p f) = A₂.1 0 0 from rfl, mul_inv_cancel₀ h00_ne]
        have hEq : A₂ = sl2Ep (A₂.1 0 1 * (u : K2 p f)) * sl2D u := by
          apply Subtype.ext; simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
          rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
            simp [sl2Ep, sl2D, u, Matrix.mul_apply, Fin.sum_univ_two, h10, h11]
          field_simp [h00_ne]
        refine ⟨(u : K2 p f) ^ 2 * c, ?_⟩
        change g₂ * ep c * g₂⁻¹ = ep ((u : K2 p f) ^ 2 * c)
        rw [← hA₂]; dsimp only [ep]
        change π A₂ * π (sl2Ep c) * (π A₂)⁻¹ = π (sl2Ep ((u : K2 p f) ^ 2 * c))
        rw [← map_inv, ← map_mul, ← map_mul, hEq]
        have h1 : sl2Ep (A₂.1 0 1 * (u : K2 p f)) * sl2D u * sl2Ep c * (sl2Ep (A₂.1 0 1 * (u : K2 p f)) * sl2D u)⁻¹ =
            sl2Ep (A₂.1 0 1 * (u : K2 p f)) * (sl2D u * sl2Ep c * (sl2D u)⁻¹) * (sl2Ep (A₂.1 0 1 * (u : K2 p f)))⁻¹ := by group
        rw [h1, sl2D_conj_Ep, sl2Ep_mul]
        have hinv : (sl2Ep (A₂.1 0 1 * (u : K2 p f)))⁻¹ = sl2Ep (-(A₂.1 0 1 * (u : K2 p f))) :=
          inv_eq_of_mul_eq_one_left (by rw [sl2Ep_mul, neg_add_cancel, sl2Ep_zero])
        rw [hinv, sl2Ep_mul]; congr 2; ring
      rw [← hg₂, hnorm_A₂]
    let u0 : K2 p f := A₂.1 0 0 * (A₂.1 1 0)⁻¹
    let α2 : MulAut (PSL(2, K2 p f)) := α1.trans (MulAut.conj (ep (-u0)))
    have hα2_Up : Up.map α2.toMonoidHom = Up := by
      have h1 : Up.map α2.toMonoidHom = (Up.map α1.toMonoidHom).map (MulAut.conj (ep (-u0))).toMonoidHom := by
        rw [Subgroup.map_map]; rfl
      rw [h1, hα1_Up]
      apply Subgroup.eq_of_le_of_card_ge _ (by
        rw [Nat.card_congr (Up.equivMapOfInjective _ (MulAut.conj (ep (-u0))).injective).symm.toEquiv])
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      exact Up.mul_mem (Up.mul_mem ⟨-u0, rfl⟩ ⟨c, rfl⟩) (Up.inv_mem ⟨-u0, rfl⟩)
    have hα2_Um : Um.map α2.toMonoidHom = Um := by
      have h1 : Um.map α2.toMonoidHom = (Q2 : Subgroup (PSL(2, K2 p f))).map (MulAut.conj (ep (-u0))).toMonoidHom := by
        rw [Subgroup.map_map]; rfl
      rw [h1, ← hg₂]
      change (Up.map (MulAut.conj g₂).toMonoidHom).map (MulAut.conj (ep (-u0))).toMonoidHom = Um
      apply Subgroup.eq_of_le_of_card_ge _ (by
        rw [Nat.card_congr ((Up.map _).equivMapOfInjective _ (MulAut.conj _).injective).symm.toEquiv,
          Nat.card_congr (Up.equivMapOfInjective _ (MulAut.conj g₂).injective).symm.toEquiv, hUp_card, hUm_card])
      rintro _ ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩
      -- (ep (-u0) * g₂) * ep c * (ep (-u0) * g₂)⁻¹ ∈ Um since sl2Ep (-u0) * A₂ = D * W * E_+(b)!
      let u : (K2 p f)ˣ := Units.mk0 (-A₂.1 1 0) (neg_ne_zero.mpr hA₂_10)
      let b : K2 p f := A₂.1 1 1 * (A₂.1 1 0)⁻¹
      have hA₂_eq : sl2Ep (-u0) * A₂ = sl2D u⁻¹ * sl2W 1 * sl2Ep b := by
        have hd : A₂.1 0 0 * A₂.1 1 1 - A₂.1 0 1 * A₂.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact A₂.2
        apply Subtype.ext; simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
        rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
          simp [sl2Ep, sl2D, sl2W, u, u0, b, Matrix.mul_apply, Fin.sum_univ_two] <;>
          (try field_simp [hA₂_10]) <;> (first | linear_combination -hd | linear_combination hd | ring)
      refine ⟨-((u : K2 p f) ^ 2) * c, ?_⟩
      change ep (-u0) * (g₂ * ep c * g₂⁻¹) * (ep (-u0))⁻¹ = em (-((u : K2 p f) ^ 2) * c)
      rw [← hA₂]; dsimp only [ep, em]
      change π (sl2Ep (-u0)) * (π A₂ * π (sl2Ep c) * (π A₂)⁻¹) * (π (sl2Ep (-u0)))⁻¹ = _
      have hgrp : π (sl2Ep (-u0)) * (π A₂ * π (sl2Ep c) * (π A₂)⁻¹) * (π (sl2Ep (-u0)))⁻¹ =
          π ((sl2Ep (-u0) * A₂) * sl2Ep c * (sl2Ep (-u0) * A₂)⁻¹) := by simp only [map_mul, map_inv]; group
      rw [hgrp, hA₂_eq]; congr 1
      have hstep : (sl2D u⁻¹ * sl2W 1 * sl2Ep b) * sl2Ep c * (sl2D u⁻¹ * sl2W 1 * sl2Ep b)⁻¹ =
          sl2D u⁻¹ * (sl2W 1 * (sl2Ep b * sl2Ep c * (sl2Ep b)⁻¹) * (sl2W 1)⁻¹) * (sl2D u⁻¹)⁻¹ := by group
      rw [hstep, sl2Ep_mul]
      have hbinv : (sl2Ep b)⁻¹ = sl2Ep (-b) := inv_eq_of_mul_eq_one_left (by rw [sl2Ep_mul, neg_add_cancel, sl2Ep_zero])
      rw [hbinv, sl2Ep_mul, show b + c + -b = c by ring, sl2W_conj_Ep]
      have hdi : (sl2D u⁻¹)⁻¹ = sl2D u := inv_eq_of_mul_eq_one_left (by
        apply Subtype.ext; simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
        rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
          simp [sl2D, Matrix.mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val])
      rw [hdi]; apply Subtype.ext; simp only [Matrix.SpecialLinearGroup.coe_mul]; ext i j
      rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
        simp [sl2D, sl2Em, Matrix.mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val] <;>
        (try field_simp [u.ne_zero]) <;> ring
    -- Step 4: Scale by `D0 = diag(a0⁻¹, 1) ∈ PGL(2, K2 p f)` so `α3` fixes `Up`, `Um`, AND `ep 1`!
    have hα2_ep1 : α2 (ep 1) ∈ Up := hα2_Up ▸ ⟨ep 1, ⟨1, rfl⟩, rfl⟩
    rcases hα2_ep1 with ⟨a0, ha0⟩
    have ha0_ne : a0 ≠ 0 := fun h0 => by
      rw [h0] at ha0
      have : α2 (ep 1) = 1 := ha0.trans (by dsimp only [ep]; rw [sl2Ep_zero, map_one])
      have h1 : ep 1 = 1 := α2.injective (this.trans (map_one α2).symm)
      exact one_ne_zero (hep_inj (h1.trans (show (1 : PSL(2, K2 p f)) = ep 0 by dsimp only [ep]; rw [sl2Ep_zero, map_one])))
    let D0_mat : Matrix.GeneralLinearGroup (Fin 2) (K2 p f) :=
      ⟨Matrix.diagonal ![a0⁻¹, 1], Matrix.diagonal ![a0, 1],
        by ext i j; rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ ha0_ne],
        by ext i j; rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ ha0_ne]⟩
    let D0 : PGL(2, K2 p f) := Matrix.ProjGenLinGroup.mk D0_mat
    have hD0_ep : ∀ c : K2 p f, pglConjPSL (K2 p f) D0 (ep c) = ep (a0⁻¹ * c) := fun c =>
      (hgl_conj_ep_mem D0_mat c (a0⁻¹ * c)).mpr (Or.inl (by
        ext i j; rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
          simp [D0_mat, sl2Ep, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ ha0_ne]))
    have hD0_em : ∀ c : K2 p f, pglConjPSL (K2 p f) D0 (em c) = em (a0 * c) := fun c => hι_inj (by
      dsimp only [ι]
      rw [pglConjPSL_spec]
      change Matrix.ProjGenLinGroup.mk D0_mat * Matrix.ProjectiveSpecialLinearGroup.toPGL (QuotientGroup.mk (sl2Em c)) * (Matrix.ProjGenLinGroup.mk D0_mat)⁻¹ =
        Matrix.ProjectiveSpecialLinearGroup.toPGL (QuotientGroup.mk (sl2Em (a0 * c)))
      rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
        ← map_inv Matrix.ProjGenLinGroup.mk, ← map_mul Matrix.ProjGenLinGroup.mk, ← map_mul Matrix.ProjGenLinGroup.mk]
      congr 1; apply Units.ext
      change D0_mat.1 * (sl2Em c).1 * (D0_mat⁻¹).1 = (sl2Em (a0 * c)).1
      ext i j
      rcases fin2_cases_b i with rfl | rfl <;> rcases fin2_cases_b j with rfl | rfl <;>
        simp [D0_mat, sl2Em, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ ha0_ne, mul_comm])
    let α3 : MulAut (PSL(2, K2 p f)) := α2.trans (pglConjPSL (K2 p f) D0)
    have hα3_Up : ∀ c : K2 p f, ∃ d : K2 p f, α3 (ep c) = ep d := fun c => by
      have h1 : α2 (ep c) ∈ Up := hα2_Up ▸ ⟨ep c, ⟨c, rfl⟩, rfl⟩
      rcases h1 with ⟨d, hd⟩
      refine ⟨a0⁻¹ * d, ?_⟩
      change pglConjPSL (K2 p f) D0 (α2 (ep c)) = _; rw [hd, hD0_ep]
    have hα3_Um : ∀ c : K2 p f, ∃ d : K2 p f, α3 (em c) = em d := fun c => by
      have h1 : α2 (em c) ∈ Um := hα2_Um ▸ ⟨em c, ⟨c, rfl⟩, rfl⟩
      rcases h1 with ⟨d, hd⟩
      refine ⟨a0 * d, ?_⟩
      change pglConjPSL (K2 p f) D0 (α2 (em c)) = _; rw [hd, hD0_em]
    let φfun : K2 p f → K2 p f := fun c => (hα3_Up c).choose
    have hφ_spec : ∀ c : K2 p f, α3 (ep c) = ep (φfun c) := fun c => (hα3_Up c).choose_spec
    let ψfun : K2 p f → K2 p f := fun c => (hα3_Um c).choose
    have hψ_spec : ∀ c : K2 p f, α3 (em c) = em (ψfun c) := fun c => (hα3_Um c).choose_spec
    have hφ_add : ∀ a b : K2 p f, φfun (a + b) = φfun a + φfun b := fun a b => hep_inj (by
      rw [← hφ_spec (a + b), show ep (a + b) = ep a * ep b by dsimp only [ep]; rw [← map_mul, sl2Ep_mul],
        map_mul, hφ_spec a, hφ_spec b]; dsimp only [ep]; rw [← map_mul, sl2Ep_mul])
    have hψ_add : ∀ a b : K2 p f, ψfun (a + b) = ψfun a + ψfun b := fun a b => hem_inj (by
      rw [← hψ_spec (a + b), show em (a + b) = em a * em b by dsimp only [em]; rw [← map_mul, sl2Em_mul],
        map_mul, hψ_spec a, hψ_spec b]; dsimp only [em]; rw [← map_mul, sl2Em_mul])
    have hφ_zero : φfun 0 = 0 := by have := hφ_add 0 0; rw [add_zero] at this; linear_combination -this
    have hψ_zero : ψfun 0 = 0 := by have := hψ_add 0 0; rw [add_zero] at this; linear_combination -this
    have hφ_neg : ∀ a : K2 p f, φfun (-a) = -φfun a := fun a => by
      have := hφ_add a (-a); rw [add_neg_cancel, hφ_zero] at this; linear_combination -this
    have hψ_neg : ∀ a : K2 p f, ψfun (-a) = -ψfun a := fun a => by
      have := hψ_add a (-a); rw [add_neg_cancel, hψ_zero] at this; linear_combination -this
    have hφ_inj : Function.Injective φfun := fun a b hab => hep_inj (α3.injective (by rw [hφ_spec, hφ_spec, hab]))
    have hφ_one : φfun 1 = 1 := hep_inj (by
      rw [← hφ_spec 1]; change pglConjPSL (K2 p f) D0 (α2 (ep 1)) = ep 1
      rw [ha0, hD0_ep, inv_mul_cancel₀ ha0_ne])
    -- Key matrix check: for any `c ≠ 0`, `sl2W c` conjugates `ep 1` into `Um`, so `α3 (π (sl2W c))`
    -- conjugates `ep 1` into `Um`, forcing `(1 - φfun c * ψfun c⁻¹)^2 = 0 ⇒ φfun c * ψfun c⁻¹ = 1`!
    have hφψ_prod : ∀ c : K2 p f, c ≠ 0 → φfun c * ψfun c⁻¹ = 1 := fun c hc => by
      let u : (K2 p f)ˣ := Units.mk0 c hc
      have hconj_eq : α3 (π (sl2W u)) * ep 1 * (α3 (π (sl2W u)))⁻¹ = em (ψfun (-((u : K2 p f)⁻¹) ^ 2 * 1)) := by
        have h1 : π (sl2W u) * ep 1 * (π (sl2W u))⁻¹ = em (-((u : K2 p f)⁻¹) ^ 2 * 1) := by
          dsimp only [ep, em]; rw [← map_inv, ← map_mul, ← map_mul, sl2W_conj_Ep]
        have h2 := congr_arg α3 h1
        rw [map_mul, map_mul, map_inv, hφ_spec 1, hφ_one, hψ_spec] at h2
        exact h2
      set x : K2 p f := φfun c
      set y : K2 p f := ψfun c⁻¹
      let M : SL(2, K2 p f) := sl2Ep x * sl2Em (-y) * sl2Ep x
      have hαW : α3 (π (sl2W u)) = π M := by
        rw [sl2W_eq_prod u, map_mul, map_mul, map_mul, map_mul]
        change α3 (ep c) * α3 (em (-c⁻¹)) * α3 (ep c) = π (sl2Ep x * sl2Em (-y) * sl2Ep x)
        rw [hφ_spec c, hψ_spec (-c⁻¹), hψ_neg, map_mul, map_mul]
      rw [hαW] at hconj_eq
      dsimp only [ep, em] at hconj_eq
      set t : K2 p f := ψfun (-((u : K2 p f)⁻¹) ^ 2 * 1)
      have hcent : M * sl2Ep 1 * M⁻¹ * (sl2Em t)⁻¹ ∈ Subgroup.center (SL(2, K2 p f)) := by
        have h1 : π (M * sl2Ep 1 * M⁻¹) = π (sl2Em t) := by
          simpa only [map_mul, map_inv] using hconj_eq
        exact hcent_mul_inv _ _ h1
      have hZ_off : ∀ Z ∈ Subgroup.center (SL(2, K2 p f)), Z.1 0 1 = 0 ∧ Z.1 1 0 = 0 := fun Z hZ => by
        have hM := Subgroup.mem_center_iff.mp hZ
        have h1 := congr_arg Subtype.val (hM (sl2Ep 1)); have h2 := congr_arg Subtype.val (hM (sl2Em 1))
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h1 h2
        constructor
        · have := congr_fun (congr_fun h2 0) 0
          simp only [sl2Em, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
          linear_combination -this
        · have := congr_fun (congr_fun h1 1) 1
          simp only [sl2Ep, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
          linear_combination -this
      have h01_zero : (M * sl2Ep 1 * M⁻¹).1 0 1 = 0 := by
        set Z := M * sl2Ep 1 * M⁻¹ * (sl2Em t)⁻¹
        have hZ01 := (hZ_off Z hcent).1
        have hEq : (M * sl2Ep 1 * M⁻¹).1 = Z.1 * (sl2Em t).1 := by
          have : M * sl2Ep 1 * M⁻¹ = Z * sl2Em t := by dsimp only [Z]; group
          simpa only [Matrix.SpecialLinearGroup.coe_mul] using congr_arg Subtype.val this
        rw [hEq]; simp only [Matrix.mul_apply, Fin.sum_univ_two, sl2Em, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          hZ01, mul_zero, zero_mul, add_zero, mul_one]
      have hMinv : M⁻¹ = sl2Ep (-x) * sl2Em y * sl2Ep (-x) := inv_eq_of_mul_eq_one_left (by
        dsimp only [M]
        have h1 : sl2Ep (-x) * sl2Ep x = 1 := by rw [sl2Ep_mul, neg_add_cancel, sl2Ep_zero]
        have h2 : sl2Em y * sl2Em (-y) = 1 := by rw [sl2Em_mul, add_neg_cancel, sl2Em_zero]
        calc (sl2Ep (-x) * sl2Em y * sl2Ep (-x)) * (sl2Ep x * sl2Em (-y) * sl2Ep x)
            = sl2Ep (-x) * sl2Em y * (sl2Ep (-x) * sl2Ep x) * sl2Em (-y) * sl2Ep x := by group
          _ = sl2Ep (-x) * (sl2Em y * sl2Em (-y)) * sl2Ep x := by rw [h1, mul_one]; group
          _ = 1 := by rw [h2, mul_one, h1])
      have h01_val : (M * sl2Ep 1 * M⁻¹).1 =
          ((sl2Ep x).1 * (sl2Em (-y)).1 * (sl2Ep x).1) * (sl2Ep 1).1 * ((sl2Ep (-x)).1 * (sl2Em y).1 * (sl2Ep (-x)).1) := by
        rw [hMinv]; dsimp only [M]; simp only [Matrix.SpecialLinearGroup.coe_mul]
      rw [h01_val] at h01_zero
      simp only [sl2Ep, sl2Em, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h01_zero
      have hsq : (1 - x * y) ^ 2 = 0 := by linear_combination h01_zero
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq) |>.symm
    have hψ_one : ψfun 1 = 1 := by
      have h1 := hφψ_prod 1 one_ne_zero; rw [hφ_one, one_mul, inv_one] at h1; exact h1
    have hαW1 : α3 (π (sl2W 1)) = π (sl2W 1) := by
      rw [sl2W_eq_prod 1, map_mul, map_mul, map_mul, map_mul]
      change α3 (ep 1) * α3 (em (-1⁻¹)) * α3 (ep 1) = π (sl2Ep 1) * π (sl2Em (-1⁻¹)) * π (sl2Ep 1)
      rw [hφ_spec 1, hφ_one, hψ_spec (-1⁻¹), hψ_neg, inv_one, hψ_one]
    have hψ_eq_φ : ∀ c : K2 p f, ψfun c = φfun c := fun c => by
      have h1 : π (sl2W 1) * ep (-c) * (π (sl2W 1))⁻¹ = em c := by
        dsimp only [ep, em]; rw [← map_inv, ← map_mul, ← map_mul, sl2W_conj_Ep]; simp
      have h2 := congr_arg α3 h1
      rw [map_mul, map_mul, map_inv, hαW1, hφ_spec (-c), hφ_neg, hψ_spec c] at h2
      have h3 : π (sl2W 1) * ep (-φfun c) * (π (sl2W 1))⁻¹ = em (φfun c) := by
        dsimp only [ep, em]; rw [← map_inv, ← map_mul, ← map_mul, sl2W_conj_Ep]; simp
      exact hem_inj (h2.symm.trans h3)
    have hφ_inv : ∀ c : K2 p f, c ≠ 0 → φfun c⁻¹ = (φfun c)⁻¹ := fun c hc => by
      have h1 := hφψ_prod c hc; rw [hψ_eq_φ] at h1
      have hφc_ne : φfun c ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
      exact mul_left_cancel₀ hφc_ne (h1.trans (mul_inv_cancel₀ hφc_ne).symm)
    -- Step 5: Hua's identity gives φfun (a^2) = (φfun a)^2, and then φfun (a * b) = φfun a * φfun b!
    have hφ_sq : ∀ a : K2 p f, φfun (a ^ 2) = (φfun a) ^ 2 := fun a => by
      by_cases ha0 : a = 0
      · subst ha0; simp [hφ_zero]
      · by_cases ha1 : a + 1 = 0
        · have ham1 : a = -1 := eq_neg_of_add_eq_zero_left ha1
          subst ham1; simp [hφ_neg, hφ_one]
        · have hφa_ne : φfun a ≠ 0 := fun h => ha0 (hφ_inj (h.trans hφ_zero.symm))
          have hφa1_ne : φfun a + 1 ≠ 0 := fun h => ha1 (hφ_inj (by rw [hφ_add, hφ_one, hφ_zero]; exact h))
          have hden_ne : a ^ 2 + a ≠ 0 := by
            have : a ^ 2 + a = a * (a + 1) := by ring
            rw [this]; exact mul_ne_zero ha0 ha1
          have hφden_ne : (φfun a) ^ 2 + φfun a ≠ 0 := by
            have : (φfun a) ^ 2 + φfun a = φfun a * (φfun a + 1) := by ring
            rw [this]; exact mul_ne_zero hφa_ne hφa1_ne
          have hid : a⁻¹ - (a + 1)⁻¹ = (a ^ 2 + a)⁻¹ := by field_simp [ha0, ha1, hden_ne]; ring
          have hid2 : (φfun a)⁻¹ - (φfun a + 1)⁻¹ = ((φfun a) ^ 2 + φfun a)⁻¹ := by
            field_simp [hφa_ne, hφa1_ne, hφden_ne]; ring
          have hφ_sub : ∀ x y : K2 p f, φfun (x - y) = φfun x - φfun y := fun x y => by
            rw [sub_eq_add_neg, hφ_add, hφ_neg, sub_eq_add_neg]
          have h1 := congr_arg φfun hid
          rw [hφ_sub, hφ_inv a ha0, hφ_inv (a + 1) ha1, hφ_add, hφ_one, hφ_inv (a ^ 2 + a) hden_ne,
            hφ_add, hid2] at h1
          have h2 := inv_injective h1
          linear_combination -h2
    have hφ_mul : ∀ a b : K2 p f, φfun (a * b) = φfun a * φfun b := fun a b => by
      by_cases h2 : (2 : K2 p f) ≠ 0
      · have h1 := hφ_sq (a + b)
        rw [show (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 by ring, hφ_add, hφ_add, hφ_sq a, hφ_sq b,
          show 2 * (a * b) = a * b + a * b by ring, hφ_add, hφ_add] at h1
        have h2' : (2 : K2 p f) * φfun (a * b) = (2 : K2 p f) * (φfun a * φfun b) := by linear_combination h1
        exact mul_left_cancel₀ h2 h2'
      · push Not at h2
        -- Characteristic 2: `s ↦ s^2` is surjective on finite K, and `sl2D s` conjugates `ep b ↦ ep (s^2 * b)`!
        have hsq_inj : Function.Injective (fun s : K2 p f => s ^ 2) := fun x y hxy => by
          dsimp only at hxy
          have : (x - y) ^ 2 = 0 := by linear_combination hxy + (y ^ 2 - x * y) * h2
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero this)
        obtain ⟨s, rfl⟩ := Finite.injective_iff_surjective.mp hsq_inj a
        by_cases hs0 : s = 0
        · subst hs0; simp [hφ_zero]
        · let su : (K2 p f)ˣ := Units.mk0 s hs0
          have hφs_ne : φfun s ≠ 0 := fun h => hs0 (hφ_inj (h.trans hφ_zero.symm))
          let φsu : (K2 p f)ˣ := Units.mk0 (φfun s) hφs_ne
          have hαW_s : α3 (π (sl2W su)) = π (sl2W φsu) := by
            rw [sl2W_eq_prod su, sl2W_eq_prod φsu, map_mul, map_mul, map_mul, map_mul]
            change α3 (ep s) * α3 (em (-s⁻¹)) * α3 (ep s) = _
            rw [hφ_spec s, hψ_spec (-s⁻¹), hψ_neg, hψ_eq_φ, hφ_inv s hs0]; try rfl
          have hαW_m1 : α3 (π (sl2W (-1))) = π (sl2W (-1)) := by
            rw [sl2W_eq_prod (-1), map_mul, map_mul, map_mul, map_mul]
            change α3 (ep (-1)) * α3 (em (-(-1 : K2 p f)⁻¹)) * α3 (ep (-1)) = _
            rw [hφ_spec (-1), hφ_neg, hφ_one, hψ_spec (-(-1 : K2 p f)⁻¹), hψ_neg, hψ_eq_φ, hφ_inv (-1) (neg_ne_zero.mpr one_ne_zero),
              hφ_neg, hφ_one]; try rfl
          have hαD : α3 (π (sl2D su)) = π (sl2D φsu) := by
            rw [sl2D_eq_W_mul su, sl2D_eq_W_mul φsu, map_mul, map_mul, hαW_s, hαW_m1, map_mul]
          have hconj1 : π (sl2D su) * ep b * (π (sl2D su))⁻¹ = ep (s ^ 2 * b) := by
            dsimp only [ep]; rw [← map_inv, ← map_mul, ← map_mul, sl2D_conj_Ep]; rfl
          have hconj2 := congr_arg α3 hconj1
          rw [map_mul, map_mul, map_inv, hαD, hφ_spec b, hφ_spec (s ^ 2 * b)] at hconj2
          have hconj3 : π (sl2D φsu) * ep (φfun b) * (π (sl2D φsu))⁻¹ = ep ((φfun s) ^ 2 * φfun b) := by
            dsimp only [ep]; rw [← map_inv, ← map_mul, ← map_mul, sl2D_conj_Ep]; rfl
          rw [hφ_sq s]
          exact hep_inj (hconj2.symm.trans hconj3)
    let φEquiv : K2 p f ≃+* K2 p f :=
      RingEquiv.ofBijective
        ({ toFun := φfun, map_one' := hφ_one, map_mul' := hφ_mul, map_zero' := hφ_zero, map_add' := hφ_add } : K2 p f →+* K2 p f)
        ⟨hφ_inj, Finite.injective_iff_surjective.mp hφ_inj⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := galoisField_ringAut_eq_frob_pow p f φEquiv
    -- Step 6: α3 = (frobAutoPSL2 p f) ^ k on all of PSL(2, K) (since they agree on generators ep c, em c)!
    have hα3_eq_frob : α3 = (frobAutoPSL2 p f) ^ k := by
      apply MulEquiv.ext; intro x
      obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
      change α3 (π A) = ((frobAutoPSL2 p f) ^ k) (π A)
      induction sl2_mem_closure_Ep_Em A using Subgroup.closure_induction with
      | mem B hB =>
        rcases hB with ⟨c, rfl | rfl⟩
        · change α3 (ep c) = ((frobAutoPSL2 p f) ^ k) (ep c)
          rw [hφ_spec c, hep_frob, ← hk_eq c]; rfl
        · change α3 (em c) = ((frobAutoPSL2 p f) ^ k) (em c)
          rw [hψ_spec c, hψ_eq_φ c, hem_frob, ← hk_eq c]; rfl
      | one => rw [map_one, map_one, map_one]
      | mul B₁ B₂ _ _ ih1 ih2 => rw [map_mul, map_mul, map_mul, ih1, ih2]
      | inv B _ ih => rw [map_inv, map_inv, map_inv, ih]
    -- Step 7: Unwind α3 = pglConjPSL D0 ∘ conj (ep (-u0)) ∘ conj g₁ ∘ α!
    let g_pgl : PGL(2, K2 p f) := (ι g₁)⁻¹ * (ι (ep (-u0)))⁻¹ * D0⁻¹
    refine ⟨⟨g_pgl, Multiplicative.ofAdd (k : ZMod f)⟩, ?_⟩
    apply MulEquiv.ext; intro x
    apply hι_inj
    have hvalk : (Multiplicative.toAdd (Multiplicative.ofAdd (k : ZMod f))).val = k := by
      rw [toAdd_ofAdd, ZMod.val_natCast_of_lt hk_lt]
    change ι (pglConjPSL (K2 p f) g_pgl (((frobAutoPSL2 p f) ^ (Multiplicative.toAdd (Multiplicative.ofAdd (k : ZMod f))).val) x)) = ι (α x)
    rw [hvalk, pglConjPSL_spec, ← hα3_eq_frob]
    change g_pgl * ι (pglConjPSL (K2 p f) D0 (ep (-u0) * (g₁ * α x * g₁⁻¹) * (ep (-u0))⁻¹)) * g_pgl⁻¹ = ι (α x)
    rw [pglConjPSL_spec, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
    dsimp only [g_pgl, ι]; group

/-- Exact isomorphism `PGammaL2 p f hf ≃* MulAut (PSL(2, GaloisField p f))` for `p^f ≥ 4`. -/
def pgammaL2EquivAutPSL2 (p f : ℕ) [Fact p.Prime] [NeZero f] (hq : 4 ≤ p ^ f) :
    PGammaL2 p f (NeZero.ne f) ≃* MulAut (PSL(2, K2 p f)) :=
  MulEquiv.ofBijective (pgammaL2ConjHom p f (NeZero.ne f)) (pgammaL2ConjHom_bijective p f hq)

/-- **Almost-Simple Bridge to `PGammaL2`**: every abstract almost-simple group `G` with socle
`S ≃* PSL(2, GaloisField p f)` (`p^f ≥ 4`) is isomorphic to a subgroup `H ≤ PGammaL2 p f hf`
containing `PSL(2, GaloisField p f)`. -/
theorem almostSimple_psl2_embed_PGammaL2 (p f : ℕ) [Fact p.Prime] [NeZero f] (hq : 4 ≤ p ^ f)
    (G : Type*) [Group G] [Finite G] (S : Subgroup G)
    (hAS : IsAlmostSimpleWithSocle G S) (eS : S ≃* PSL(2, GaloisField p f)) :
    ∃ (H : Subgroup (PGammaL2 p f (NeZero.ne f))),
      (∀ x : PSL(2, GaloisField p f),
        SemidirectProduct.inl (Matrix.ProjectiveSpecialLinearGroup.toPGL x) ∈ H) ∧
      Nonempty (G ≃* H) := by
  haveI : S.Normal := hAS.1
  let eAut := pgammaL2EquivAutPSL2 p f hq
  let conjAut : G →* MulAut (PSL(2, GaloisField p f)) :=
    { toFun := fun g =>
        { toFun := fun x => eS ⟨g * (eS.symm x).1 * g⁻¹, hAS.1.conj_mem _ (eS.symm x).2 g⟩
          invFun := fun x => eS ⟨g⁻¹ * (eS.symm x).1 * g, by
            have := hAS.1.conj_mem _ (eS.symm x).2 g⁻¹; simpa using this⟩
          left_inv := fun x => by
            apply eS.symm.injective; apply Subtype.ext; dsimp only; rw [eS.symm_apply_apply, eS.symm_apply_apply]
            change g⁻¹ * (g * (eS.symm x).1 * g⁻¹) * g = (eS.symm x).1; group
          right_inv := fun x => by
            apply eS.symm.injective; apply Subtype.ext; dsimp only; rw [eS.symm_apply_apply, eS.symm_apply_apply]
            change g * (g⁻¹ * (eS.symm x).1 * g) * g⁻¹ = (eS.symm x).1; group
          map_mul' := fun x y => by
            rw [← map_mul]; congr 1; apply Subtype.ext
            change g * (eS.symm (x * y)).1 * g⁻¹ = (g * (eS.symm x).1 * g⁻¹) * (g * (eS.symm y).1 * g⁻¹)
            rw [map_mul]; change g * ((eS.symm x).1 * (eS.symm y).1) * g⁻¹ = _; group }
      map_one' := by
        apply MulEquiv.ext; intro x; apply eS.symm.injective; apply Subtype.ext
        change (eS.symm (eS ⟨1 * (eS.symm x).1 * 1⁻¹, _⟩)).1 = (eS.symm x).1
        rw [eS.symm_apply_apply]; simp
      map_mul' := fun g₁ g₂ => by
        apply MulEquiv.ext; intro x; apply eS.symm.injective; apply Subtype.ext
        change (eS.symm (eS ⟨(g₁ * g₂) * (eS.symm x).1 * (g₁ * g₂)⁻¹, _⟩)).1 =
          (eS.symm (eS ⟨g₁ * (eS.symm (eS ⟨g₂ * (eS.symm x).1 * g₂⁻¹, _⟩)).1 * g₁⁻¹, _⟩)).1
        simp only [eS.symm_apply_apply]
        group }
  have hconj_inj : Function.Injective conjAut := by
    rw [injective_iff_map_eq_one]; intro g hg
    have hcent : g ∈ Subgroup.centralizer (S : Set G) := by
      rw [Subgroup.mem_centralizer_iff]; intro s hs
      have h1 := MulEquiv.congr_fun hg (eS ⟨s, hs⟩)
      have h2 := congr_arg (fun z : PSL(2, GaloisField p f) => (eS.symm z).1) h1
      dsimp only [conjAut, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        MulAut.one_apply] at h2
      rw [eS.symm_apply_apply, eS.symm_apply_apply] at h2
      change g * s * g⁻¹ = s at h2
      calc s * g = (g * s * g⁻¹) * g := by rw [h2]
        _ = g * s := by group
    exact Subgroup.mem_bot.mp (hAS.2.2.2 ▸ hcent)
  let emb : G →* PGammaL2 p f (NeZero.ne f) := eAut.symm.toMonoidHom.comp conjAut
  have hemb_inj : Function.Injective emb := eAut.symm.injective.comp hconj_inj
  refine ⟨emb.range, fun x => ?_, ⟨MulEquiv.ofBijective emb.rangeRestrict
    ⟨fun a b h => hemb_inj (congr_arg (Subtype.val : emb.range → _) h), emb.rangeRestrict_surjective⟩⟩⟩
  refine ⟨(eS.symm x).1, ?_⟩
  apply eAut.injective
  change pgammaL2ConjHom p f (NeZero.ne f) (eAut.symm (conjAut (eS.symm x).1)) =
    pgammaL2ConjHom p f (NeZero.ne f) (SemidirectProduct.inl (Matrix.ProjectiveSpecialLinearGroup.toPGL x))
  rw [show pgammaL2ConjHom p f (NeZero.ne f) (eAut.symm (conjAut (eS.symm x).1)) = conjAut (eS.symm x).1 from
    eAut.apply_symm_apply _]
  apply MulEquiv.ext; intro y
  apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  have hL : conjAut (eS.symm x).1 y = x * y * x⁻¹ := by
    apply eS.symm.injective; apply Subtype.ext
    dsimp only [conjAut, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [eS.symm_apply_apply, map_mul, map_mul, map_inv]; rfl
  rw [hL, map_mul, map_mul, map_inv]
  have hR : (pgammaL2ConjHom p f (NeZero.ne f) (SemidirectProduct.inl (Matrix.ProjectiveSpecialLinearGroup.toPGL x))) y =
      pglConjPSL (K2 p f) (Matrix.ProjectiveSpecialLinearGroup.toPGL x) y := by
    simp [pgammaL2ConjHom]
  rw [hR, pglConjPSL_spec]

/-- **Abstract Almost-Simple `PSL_2(p^f)` Classification**: combines `almostSimple_psl2_embed_PGammaL2`
with `prop_4_4_psl2_proved` for ANY abstract almost-simple group `G` with socle `S ≃* PSL(2, p^f)`. -/
theorem almostSimple_psl2_classification (p f : ℕ) [Fact p.Prime] [NeZero f] (hq : 4 ≤ p ^ f)
    (G : Type) [Group G] [Finite G] (S : Subgroup G)
    (hAS : IsAlmostSimpleWithSocle G S) (eS : S ≃* PSL(2, GaloisField p f)) :
    HasPropertyR G ↔
      ((Nonempty (G ≃* PSL(2, GaloisField p f)) ∧ (p = 2 ∨ (p ≠ 2 ∧ f ≤ 2))) ∨
       (p ≠ 2 ∧ Nonempty (G ≃* PGL(2, GaloisField p f))) ∨
       (p = 2 ∧ f = 2 ∧ Nonempty (G ≃* Equiv.Perm (Fin 5))) ∨
       (p = 2 ∧ f.Prime ∧ 5 ≤ f ∧
         ∃ _ : Fact f.Prime, Nonempty (G ≃* PSL2FieldExt f)) ∨
       (p = 3 ∧ f = 2 ∧ Nonempty (G ≃* M10Group))) := by
  obtain ⟨H, hH_psl, ⟨eGH⟩⟩ := almostSimple_psl2_embed_PGammaL2 p f hq G S hAS eS
  have hiff := prop_4_4_psl2_proved p f hq H hH_psl
  constructor
  · intro hRG
    have hRH : HasPropertyR H := hasPropertyR_of_mulEquiv eGH.symm hRG
    rcases hiff.mp hRH with ⟨⟨e⟩, hpf⟩ | ⟨hp2, ⟨e⟩⟩ | ⟨hp2, hf2, ⟨e⟩⟩ | ⟨hp2, hf_pr, hf5, hF, ⟨e⟩⟩ | ⟨hp3, hf2, ⟨e⟩⟩
    · exact Or.inl ⟨⟨eGH.trans e⟩, hpf⟩
    · exact Or.inr (Or.inl ⟨hp2, ⟨eGH.trans e⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hp2, hf2, ⟨eGH.trans e⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2, hf_pr, hf5, hF, ⟨eGH.trans e⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp3, hf2, ⟨eGH.trans e⟩⟩)))
  · intro hList
    apply hasPropertyR_of_mulEquiv eGH
    apply hiff.mpr
    rcases hList with ⟨⟨e⟩, hpf⟩ | ⟨hp2, ⟨e⟩⟩ | ⟨hp2, hf2, ⟨e⟩⟩ | ⟨hp2, hf_pr, hf5, hF, ⟨e⟩⟩ | ⟨hp3, hf2, ⟨e⟩⟩
    · exact Or.inl ⟨⟨eGH.symm.trans e⟩, hpf⟩
    · exact Or.inr (Or.inl ⟨hp2, ⟨eGH.symm.trans e⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hp2, hf2, ⟨eGH.symm.trans e⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp2, hf_pr, hf5, hF, ⟨eGH.symm.trans e⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp3, hf2, ⟨eGH.symm.trans e⟩⟩)))

end PGammaL2ConjHom

end Rukolaine.Proofs
