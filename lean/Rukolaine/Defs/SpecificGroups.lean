/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Concrete Models of Named Finite Groups

This file defines concrete, faithful group models for all finite groups appearing in
Theorems 1.2, 1.3, 3.6, and Sections 2–5:
- `SemidihedralGroup n` (`SD_{2^n}`, `n ≥ 4`),
- `Heis3 p` (`Heis_3(𝔽_p)`, odd prime `p`) and its canonical `GL_2(p)` action `gl2ActionHeis3`,
- `AGL2_3` (`AGL_2(3)`),
- `TwoMinusPGL2 p` (`2^- · PGL_2(p)`, including `2^- · S_4` at `p = 3`),
- `PGammaL2 p f`, `PSL2FieldExt r` (`PSL_2(2^r) ⋊ C_r`), and `M10Group` (`M_10`),
- `F11SqSL2_5` (`𝔽_{11}^2 ⋊ SL_2(5)` of order 14,520),
- `M11Group` (concrete subgroup of `S_{11}` of order 7,920),
- `J1Group` (concrete Janko 1966 subgroup of `GL_7(𝔽_{11})` of order 175,560),
- `PSU3 p f` (`PSU_3(p^f)`) and `SuzukiGroup m` (`Sz(2^{2m+1})`).
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Classical Matrix

namespace Rukolaine

section FiniteInstances

instance instFiniteSemidirectProduct {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    [Finite N] [Finite G] : Finite (N ⋊[φ] G) :=
  Finite.of_equiv (N × G)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.left, x.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance instFiniteProjGenLinGroup {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [Finite R] : Finite (PGL(n, R)) := by
  unfold Matrix.ProjGenLinGroup
  infer_instance

end FiniteInstances

section Semidihedral

/-- The semidihedral scaling factor `2^(n-2) - 1` modulo `2^(n-1)`. -/
def sdFactor (n : ℕ) : ZMod (2 ^ (n - 1)) :=
  ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) - 1

private lemma sdFactor_sq (n : ℕ) (hn : 4 ≤ n) : sdFactor n * sdFactor n = 1 := by
  unfold sdFactor
  have h1 : (2 ^ (n - 2) : ℕ) * (2 ^ (n - 2) : ℕ) = 2 ^ (n - 1) * 2 ^ (n - 3) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have h2 : 2 * (2 ^ (n - 2) : ℕ) = 2 ^ (n - 1) := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  have hz1 : (((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) *
      ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1)))) = 0 := by
    rw [← Nat.cast_mul, h1, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hz2 : (2 : ZMod (2 ^ (n - 1))) * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) = 0 := by
    change ((2 : ℕ) : ZMod (2 ^ (n - 1))) * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) = 0
    rw [← Nat.cast_mul, h2, ZMod.natCast_self]
  calc
    (((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) - 1) *
        (((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) - 1)
      = ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) -
        2 * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) + 1 := by ring
    _ = 0 - 0 + 1 := by rw [hz1, hz2]
    _ = 1 := by ring

/-- The involution `k ↦ (2^(n-2) - 1) * k` on `Multiplicative (ZMod (2^(n-1)))` for `n ≥ 4`. -/
def sdAuto (n : ℕ) (hn : 4 ≤ n) : MulAut (Multiplicative (ZMod (2 ^ (n - 1)))) where
  toFun x := Multiplicative.ofAdd (sdFactor n * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (sdFactor n * Multiplicative.toAdd x)
  left_inv x := by
    simp only [toAdd_ofAdd, ← mul_assoc, sdFactor_sq n hn, one_mul, ofAdd_toAdd]
  right_inv x := by
    simp only [toAdd_ofAdd, ← mul_assoc, sdFactor_sq n hn, one_mul, ofAdd_toAdd]
  map_mul' x y := by
    simp only [toAdd_mul, mul_add, ofAdd_add]

/-- Action of `Multiplicative (ZMod 2)` on `Multiplicative (ZMod (2^(n-1)))` defining `SD_{2^n}`. -/
def sdAction (n : ℕ) (hn : 4 ≤ n) :
    Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod (2 ^ (n - 1)))) where
  toFun g := (sdAuto n hn) ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' x y := by
    have hsq : sdAuto n hn ^ 2 = 1 := by
      rw [sq]
      ext a
      simp [sdAuto, ← mul_assoc, sdFactor_sq n hn]
    simp only [toAdd_mul, ZMod.val_add]
    rw [← pow_add]
    have hmod := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 2
    conv_rhs => rw [← hmod, pow_add, pow_mul, hsq, one_pow, one_mul]

/-- The semidihedral `2`-group `SD_{2^n}` of order `2^n` (for `n ≥ 4`), realized as
`C_{2^{n-1}} ⋊ C_2` with `x a x⁻¹ = a^{2^{n-2}-1}`. -/
abbrev SemidihedralGroup (n : ℕ) (hn : 4 ≤ n) : Type :=
  Multiplicative (ZMod (2 ^ (n - 1))) ⋊[sdAction n hn] Multiplicative (ZMod 2)

end Semidihedral

section Heisenberg

/-- The extraspecial `p`-group `Heis_3(𝔽_p)` of order `p^3` and exponent `p` (for odd prime `p`),
realized via the canonical `SL_2`-invariant symplectic cocycle on `𝔽_p^2 × 𝔽_p`:
`(v₁, z₁) * (v₂, z₂) = (v₁ + v₂, z₁ + z₂ + 2⁻¹ * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0))`. -/
@[ext]
structure Heis3 (p : ℕ) where
  v : Fin 2 → ZMod p
  z : ZMod p
  deriving DecidableEq

/-- The standard symplectic form `ω(u, v) = u₀ v₁ - u₁ v₀` on `𝔽_p^2`. -/
def sympForm {p : ℕ} (u v : Fin 2 → ZMod p) : ZMod p :=
  u 0 * v 1 - u 1 * v 0

instance (p : ℕ) : Group (Heis3 p) where
  mul a b := ⟨a.v + b.v, a.z + b.z + (2 : ZMod p)⁻¹ * sympForm a.v b.v⟩
  one := ⟨0, 0⟩
  inv a := ⟨-a.v, -a.z⟩
  mul_assoc a b c := by
    ext i
    · change (a.v + b.v + c.v) i = (a.v + (b.v + c.v)) i
      simp [add_assoc]
    · change a.z + b.z + (2 : ZMod p)⁻¹ * sympForm a.v b.v + c.z +
          (2 : ZMod p)⁻¹ * sympForm (a.v + b.v) c.v =
        a.z + (b.z + c.z + (2 : ZMod p)⁻¹ * sympForm b.v c.v) +
          (2 : ZMod p)⁻¹ * sympForm a.v (b.v + c.v)
      simp only [Pi.add_apply, sympForm]
      ring
  one_mul a := by
    ext i
    · change (0 + a.v) i = a.v i; simp
    · change 0 + a.z + (2 : ZMod p)⁻¹ * sympForm 0 a.v = a.z; simp [sympForm]
  mul_one a := by
    ext i
    · change (a.v + 0) i = a.v i; simp
    · change a.z + 0 + (2 : ZMod p)⁻¹ * sympForm a.v 0 = a.z; simp [sympForm]
  inv_mul_cancel a := by
    ext i
    · change (-a.v + a.v) i = 0; simp
    · change -a.z + a.z + (2 : ZMod p)⁻¹ * sympForm (-a.v) a.v = 0
      simp only [Pi.neg_apply, sympForm]
      ring

instance (p : ℕ) [NeZero p] : Fintype (Heis3 p) :=
  Fintype.ofEquiv ((Fin 2 → ZMod p) × ZMod p)
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => (x.v, x.z)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Canonical action of `GL_2(𝔽_p)` on `Heis_3(𝔽_p)`: `A • (v, z) = (A *ᵥ v, det(A) * z)`. -/
def gl2ActionHeis3 (p : ℕ) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod p) →* MulAut (Heis3 p) where
  toFun A :=
    { toFun := fun x => ⟨A.1.mulVec x.v, A.1.det * x.z⟩
      invFun := fun x => ⟨(A⁻¹).1.mulVec x.v, (A⁻¹).1.det * x.z⟩
      left_inv := fun x => by
        have hdet : (A⁻¹).1.det * A.1.det = 1 := by
          rw [← Matrix.det_mul]; change (A⁻¹ * A).1.det = 1; simp
        ext i
        · simp [Matrix.mulVec_mulVec]
        · change (A⁻¹).1.det * (A.1.det * x.z) = x.z
          rw [← mul_assoc, hdet, one_mul]
      right_inv := fun x => by
        have hdet : A.1.det * (A⁻¹).1.det = 1 := by
          rw [← Matrix.det_mul]; change (A * A⁻¹).1.det = 1; simp
        ext i
        · simp [Matrix.mulVec_mulVec]
        · change A.1.det * ((A⁻¹).1.det * x.z) = x.z
          rw [← mul_assoc, hdet, one_mul]
      map_mul' := fun x y => by
        ext i
        · change (A.1.mulVec (x.v + y.v)) i = (A.1.mulVec x.v + A.1.mulVec y.v) i
          rw [Matrix.mulVec_add]
        · change A.1.det * (x.z + y.z + (2 : ZMod p)⁻¹ * sympForm x.v y.v) =
            A.1.det * x.z + A.1.det * y.z +
            (2 : ZMod p)⁻¹ * sympForm (A.1.mulVec x.v) (A.1.mulVec y.v)
          have hsymp : sympForm (A.1.mulVec x.v) (A.1.mulVec y.v) = A.1.det * sympForm x.v y.v := by
            simp only [sympForm, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            ring
          rw [hsymp]
          ring }
  map_one' := by
    ext x i <;> simp
  map_mul' A B := by
    ext x i
    · simp [Matrix.mulVec_mulVec]
    · simp [Matrix.det_mul, mul_assoc]

end Heisenberg

section LinearAndAffineGroups

/-- Standard linear action of `GL_2(𝔽_p)` on the additive vector space `Multiplicative (𝔽_p^2)`. -/
def gl2VecAction (p : ℕ) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod p) →* MulAut (Multiplicative (Fin 2 → ZMod p)) where
  toFun A :=
    { toFun := fun x => Multiplicative.ofAdd (A.1.mulVec (Multiplicative.toAdd x))
      invFun := fun x => Multiplicative.ofAdd ((A⁻¹).1.mulVec (Multiplicative.toAdd x))
      left_inv := fun x => by simp [Matrix.mulVec_mulVec]
      right_inv := fun x => by simp [Matrix.mulVec_mulVec]
      map_mul' := fun x y => by simp [Matrix.mulVec_add, ofAdd_add] }
  map_one' := by ext x i; simp
  map_mul' A B := by ext x i; simp [Matrix.mulVec_mulVec]

/-- The affine general linear group `AGL_2(3) = 𝔽_3^2 ⋊ GL_2(3)` of order `432`. -/
abbrev AGL2_3 : Type :=
  Multiplicative (Fin 2 → ZMod 3) ⋊[gl2VecAction 3] Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)

/-- Natural homomorphism `GL_2(𝔽_p) →* PGL_2(𝔽_{p^2})` via `ZMod p ↪ GaloisField p 2`. -/
def gl2ToPGL2Sq (p : ℕ) [Fact p.Prime] :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod p) →* PGL(2, GaloisField p 2) :=
  Matrix.ProjGenLinGroup.mk.comp
    (Units.map (RingHom.mapMatrix (algebraMap (ZMod p) (GaloisField p 2))).toMonoidHom)

/-- The unique-involution double cover `2^- · PGL_2(p)` (including the binary octahedral group
`2^- · S_4` at `p = 3`), realized canonically as the preimage of `PGL_2(p)` under
`SL_2(p^2) → PGL_2(p^2)`. -/
def TwoMinusPGL2 (p : ℕ) [Fact p.Prime] : Subgroup (SL(2, GaloisField p 2)) :=
  Subgroup.comap (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := GaloisField p 2))
    (Subgroup.map (gl2ToPGL2Sq p) ⊤)

/-- The Frobenius ring automorphism `x ↦ x^p` of `GaloisField p f`. -/
def galoisFrobEquiv (p f : ℕ) [Fact p.Prime] : GaloisField p f ≃+* GaloisField p f :=
  RingEquiv.ofBijective (frobenius (GaloisField p f) p)
    ⟨(frobenius (GaloisField p f) p).injective,
     Finite.injective_iff_surjective.mp (frobenius (GaloisField p f) p).injective⟩

lemma galoisFrobEquiv_pow_apply (p f : ℕ) [Fact p.Prime] (k : ℕ) (x : GaloisField p f) :
    ((galoisFrobEquiv p f) ^ k) x = x ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change (galoisFrobEquiv p f) (((galoisFrobEquiv p f) ^ k) x) = x ^ (p ^ (k + 1))
    rw [ih]
    change (x ^ (p ^ k)) ^ p = x ^ (p ^ (k + 1))
    rw [← pow_mul, ← pow_succ]

lemma galoisFrobEquiv_pow_eq_one (p f : ℕ) [Fact p.Prime] (hf : f ≠ 0) :
    (galoisFrobEquiv p f) ^ f = 1 := by
  let _ : Fintype (GaloisField p f) := Fintype.ofFinite _
  ext x
  rw [galoisFrobEquiv_pow_apply]
  have hcard : Fintype.card (GaloisField p f) = p ^ f := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p f hf
  rw [← hcard]
  exact FiniteField.pow_card x

/-- Induced Frobenius automorphism of `GL_2(𝔽_{p^f})`. -/
def frobAutoGL2 (p f : ℕ) [Fact p.Prime] :
    MulAut (Matrix.GeneralLinearGroup (Fin 2) (GaloisField p f)) :=
  Units.mapEquiv (galoisFrobEquiv p f).mapMatrix.toMulEquiv

/-- Induced Frobenius automorphism of `SL_2(𝔽_{p^f})`. -/
def frobAutoSL2 (p f : ℕ) [Fact p.Prime] :
    MulAut (SL(2, GaloisField p f)) where
  toFun A := Matrix.SpecialLinearGroup.map (galoisFrobEquiv p f).toRingHom A
  invFun A := Matrix.SpecialLinearGroup.map (galoisFrobEquiv p f).symm.toRingHom A
  left_inv A := by
    ext i j
    change (galoisFrobEquiv p f).symm ((galoisFrobEquiv p f) (A.1 i j)) = A.1 i j
    simp
  right_inv A := by
    ext i j
    change (galoisFrobEquiv p f) ((galoisFrobEquiv p f).symm (A.1 i j)) = A.1 i j
    simp
  map_mul' A B := map_mul _ A B

/-- Induced Frobenius automorphism of `PGL_2(𝔽_{p^f})`. -/
def frobAutoPGL2 (p f : ℕ) [Fact p.Prime] : MulAut (PGL(2, GaloisField p f)) :=
  QuotientGroup.congr (Subgroup.center _) (Subgroup.center _) (frobAutoGL2 p f)
    (by
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩ g
        have := hy ((frobAutoGL2 p f).symm g)
        have := congr_arg (frobAutoGL2 p f) this
        simpa [map_mul] using this
      · intro hx
        refine ⟨(frobAutoGL2 p f).symm x, fun g => ?_, by simp⟩
        have := hx (frobAutoGL2 p f g)
        have := congr_arg (frobAutoGL2 p f).symm this
        simpa [map_mul] using this)

/-- Induced Frobenius automorphism of `PSL_2(𝔽_{p^f})`. -/
def frobAutoPSL2 (p f : ℕ) [Fact p.Prime] : MulAut (PSL(2, GaloisField p f)) :=
  QuotientGroup.congr (Subgroup.center _) (Subgroup.center _) (frobAutoSL2 p f)
    (by
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩ g
        have := hy ((frobAutoSL2 p f).symm g)
        have := congr_arg (frobAutoSL2 p f) this
        simpa [map_mul] using this
      · intro hx
        refine ⟨(frobAutoSL2 p f).symm x, fun g => ?_, by simp⟩
        have := hx (frobAutoSL2 p f g)
        have := congr_arg (frobAutoSL2 p f).symm this
        simpa [map_mul] using this)

lemma frobAutoGL2_pow_eq_one (p f : ℕ) [Fact p.Prime] (hf : f ≠ 0) :
    (frobAutoGL2 p f) ^ f = 1 := by
  ext A i j
  have hpow : ∀ k : ℕ, (((frobAutoGL2 p f) ^ k) A).1 i j = ((galoisFrobEquiv p f) ^ k) (A.1 i j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, pow_succ']
      change (galoisFrobEquiv p f) ((((frobAutoGL2 p f) ^ k) A).1 i j) =
        (galoisFrobEquiv p f) (((galoisFrobEquiv p f) ^ k) (A.1 i j))
      rw [ih]
  rw [hpow f, galoisFrobEquiv_pow_eq_one p f hf]
  rfl

lemma frobAutoSL2_pow_eq_one (p f : ℕ) [Fact p.Prime] (hf : f ≠ 0) :
    (frobAutoSL2 p f) ^ f = 1 := by
  ext A i j
  have hpow : ∀ k : ℕ, (((frobAutoSL2 p f) ^ k) A).1 i j = ((galoisFrobEquiv p f) ^ k) (A.1 i j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, pow_succ']
      change (galoisFrobEquiv p f) ((((frobAutoSL2 p f) ^ k) A).1 i j) =
        (galoisFrobEquiv p f) (((galoisFrobEquiv p f) ^ k) (A.1 i j))
      rw [ih]
  rw [hpow f, galoisFrobEquiv_pow_eq_one p f hf]
  rfl

lemma frobAutoPGL2_pow_eq_one (p f : ℕ) [Fact p.Prime] (hf : f ≠ 0) :
    (frobAutoPGL2 p f) ^ f = 1 := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H A =>
    have hpow : ∀ k : ℕ, ((frobAutoPGL2 p f) ^ k) (Matrix.ProjGenLinGroup.mk A) =
        Matrix.ProjGenLinGroup.mk (((frobAutoGL2 p f) ^ k) A) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ih]
        rfl
    change ((frobAutoPGL2 p f) ^ f) (Matrix.ProjGenLinGroup.mk A) =
      Matrix.ProjGenLinGroup.mk A
    rw [hpow f, frobAutoGL2_pow_eq_one p f hf]
    rfl

lemma frobAutoPSL2_pow_eq_one (p f : ℕ) [Fact p.Prime] (hf : f ≠ 0) :
    (frobAutoPSL2 p f) ^ f = 1 := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H A =>
    have hpow : ∀ k : ℕ, ((frobAutoPSL2 p f) ^ k) (QuotientGroup.mk A) =
        QuotientGroup.mk (((frobAutoSL2 p f) ^ k) A) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ih]
        rfl
    rw [hpow f, frobAutoSL2_pow_eq_one p f hf]
    rfl

/-- Homomorphism `Multiplicative (ZMod f) →* MulAut G` generated by an automorphism of order dividing `f`. -/
def zmodAutAction {G : Type*} [Group G] (f : ℕ) (hf : f ≠ 0) (φ : MulAut G) (hφ : φ ^ f = 1) :
    Multiplicative (ZMod f) →* MulAut G where
  toFun k := φ ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' x y := by
    have : NeZero f := ⟨hf⟩
    simp only [toAdd_mul, ZMod.val_add]
    rw [← pow_add]
    have hmod := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) f
    conv_rhs => rw [← hmod, pow_add, pow_mul, hφ, one_pow, one_mul]

/-- The projective semilinear group `PΓL_2(p^f) = PGL_2(p^f) ⋊ C_f`. -/
abbrev PGammaL2 (p f : ℕ) [Fact p.Prime] (hf : f ≠ 0) : Type :=
  PGL(2, GaloisField p f) ⋊[zmodAutAction f hf (frobAutoPGL2 p f) (frobAutoPGL2_pow_eq_one p f hf)]
    Multiplicative (ZMod f)

/-- The field-automorphism extension `PSL_2(2^r) ⋊ C_r` (for prime `r ≥ 5`). -/
abbrev PSL2FieldExt (r : ℕ) [Fact r.Prime] : Type :=
  PSL(2, GaloisField 2 r) ⋊[zmodAutAction r (Fact.out : r.Prime).ne_zero
      (frobAutoPSL2 2 r) (frobAutoPSL2_pow_eq_one 2 r (Fact.out : r.Prime).ne_zero)]
    Multiplicative (ZMod r)

/-- Determinant-square character `GL_2(𝔽_9) →* 𝔽_9ˣ`, sending `A` to `det(A)^4 ∈ {±1}`. -/
def detQuarticGL2_9 :
    Matrix.GeneralLinearGroup (Fin 2) (GaloisField 3 2) →* (GaloisField 3 2)ˣ :=
  (powMonoidHom 4).comp Matrix.GeneralLinearGroup.det

lemma detQuarticGL2_9_on_center (A : Matrix.GeneralLinearGroup (Fin 2) (GaloisField 3 2))
    (hA : A ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (GaloisField 3 2))) :
    detQuarticGL2_9 A = 1 := by
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 3 2)ˣ = 8 := by
    have hc : Fintype.card (GaloisField 3 2) = 9 := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card 3 2 (by decide)
    rw [Fintype.card_units, hc]
  have hmem := Subgroup.mem_center_iff.mp hA
  let E01 : Matrix.GeneralLinearGroup (Fin 2) (GaloisField 3 2) :=
    ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let E10 : Matrix.GeneralLinearGroup (Fin 2) (GaloisField 3 2) :=
    ⟨Matrix.of ![![1, 0], ![1, 1]], Matrix.of ![![1, 0], ![-1, 1]],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have h1 := congr_arg (fun M : Matrix.GeneralLinearGroup (Fin 2) (GaloisField 3 2) => M.1) (hmem E01)
  have h2 := congr_arg (fun M : Matrix.GeneralLinearGroup (Fin 2) (GaloisField 3 2) => M.1) (hmem E10)
  have h10 : A.1 1 0 = 0 := by
    have := congr_fun (congr_fun h1 1) 1
    simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this
    exact this
  have h01 : A.1 0 1 = 0 := by
    have := congr_fun (congr_fun h2 0) 0
    simp [E10, Matrix.mul_apply, Fin.sum_univ_two] at this
    exact this
  have hdiag : A.1 0 0 = A.1 1 1 := by
    have := congr_fun (congr_fun h1 0) 1
    simp [E01, Matrix.mul_apply, Fin.sum_univ_two] at this
    rw [h01, zero_add, add_zero] at this
    exact this.symm
  have hdet_eq : A.1.det = (A.1 0 0) ^ 2 := by
    rw [Matrix.det_fin_two, h01, h10, hdiag]; ring
  have hne : A.1 0 0 ≠ 0 := by
    intro hz
    have : A.1.det = 0 := by rw [hdet_eq, hz]; simp
    exact A.det.ne_zero this
  let c : (GaloisField 3 2)ˣ := Units.mk0 (A.1 0 0) hne
  have hdet_u : Matrix.GeneralLinearGroup.det A = c ^ 2 := by
    ext; simp [c, hdet_eq]
  change (Matrix.GeneralLinearGroup.det A) ^ 4 = 1
  rw [hdet_u, ← pow_mul, show 2 * 4 = Fintype.card (GaloisField 3 2)ˣ by rw [hcard]]
  exact pow_card_eq_one

/-- Induced determinant-square character `PGL_2(𝔽_9) →* 𝔽_9ˣ`. -/
def detQuarticPGL2_9 : PGL(2, GaloisField 3 2) →* (GaloisField 3 2)ˣ :=
  QuotientGroup.lift (Subgroup.center _) detQuarticGL2_9 detQuarticGL2_9_on_center

lemma detQuarticPGL2_9_frob (g : PGL(2, GaloisField 3 2)) :
    detQuarticPGL2_9 (frobAutoPGL2 3 2 g) = detQuarticPGL2_9 g := by
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 3 2)ˣ = 8 := by
    have hc : Fintype.card (GaloisField 3 2) = 9 := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card 3 2 (by decide)
    rw [Fintype.card_units, hc]
  induction g using QuotientGroup.induction_on with
  | H A =>
    change (Matrix.GeneralLinearGroup.det (frobAutoGL2 3 2 A)) ^ 4 =
      (Matrix.GeneralLinearGroup.det A) ^ 4
    have hdet : ((Matrix.GeneralLinearGroup.det (frobAutoGL2 3 2 A) : (GaloisField 3 2)ˣ) :
        GaloisField 3 2) = ((Matrix.GeneralLinearGroup.det A : (GaloisField 3 2)ˣ) :
        GaloisField 3 2) ^ 3 := by
      change ((galoisFrobEquiv 3 2).toRingHom.mapMatrix A.1).det = A.1.det ^ 3
      rw [← RingHom.map_det (galoisFrobEquiv 3 2).toRingHom A.1]
      rfl
    have hdetu : Matrix.GeneralLinearGroup.det (frobAutoGL2 3 2 A) =
        (Matrix.GeneralLinearGroup.det A) ^ 3 := by
      ext; simpa using hdet
    rw [hdetu, ← pow_mul, show 3 * 4 = 8 + 4 by decide, pow_add, ← hcard, pow_card_eq_one,
      one_mul]

/-- The mixed diagonal-field sign homomorphism `PΓL_2(9) →* 𝔽_9ˣ` whose kernel is `M_{10}`. -/
def m10SignHom : PGammaL2 3 2 (by decide) →* (GaloisField 3 2)ˣ where
  toFun x := detQuarticPGL2_9 x.left * (-1 : (GaloisField 3 2)ˣ) ^ (Multiplicative.toAdd x.right).val
  map_one' := by simp [SemidirectProduct.one_left, SemidirectProduct.one_right]
  map_mul' x y := by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, toAdd_mul]
    have hfrob : detQuarticPGL2_9 ((zmodAutAction 2 (by decide) (frobAutoPGL2 3 2)
        (frobAutoPGL2_pow_eq_one 3 2 (by decide)) x.right) y.left) = detQuarticPGL2_9 y.left := by
      change detQuarticPGL2_9 (((frobAutoPGL2 3 2) ^ (Multiplicative.toAdd x.right).val) y.left) = _
      induction (Multiplicative.toAdd x.right).val with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', MulAut.mul_apply, detQuarticPGL2_9_frob, ih]
    rw [hfrob]
    have hpow : (-1 : (GaloisField 3 2)ˣ) ^ (Multiplicative.toAdd x.right + Multiplicative.toAdd y.right).val =
        (-1 : (GaloisField 3 2)ˣ) ^ (Multiplicative.toAdd x.right).val *
        (-1 : (GaloisField 3 2)ˣ) ^ (Multiplicative.toAdd y.right).val := by
      rw [ZMod.val_add, ← pow_add]
      have hmod := Nat.div_add_mod ((Multiplicative.toAdd x.right).val + (Multiplicative.toAdd y.right).val) 2
      conv_rhs => rw [← hmod, pow_add, pow_mul]
      simp
    rw [hpow]
    ac_rfl

/-- The Mathieu group `M_{10}` of order `720`, realized as the unique index-`2` mixed
diagonal-field subgroup of `PΓL_2(9)`. -/
def M10Group : Subgroup (PGammaL2 3 2 (by decide)) :=
  m10SignHom.ker

end LinearAndAffineGroups

section ExceptionalAndFrobeniusGroups

/-- Generator `A = [[0, -1], [1, 0]]` of `SL_2(5) ↪ SL_2(11)`. -/
def sl2_5_genA : SL(2, ZMod 11) :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by decide⟩

/-- Generator `B = [[3, 1], [4, -2]]` of `SL_2(5) ↪ SL_2(11)`. -/
def sl2_5_genB : SL(2, ZMod 11) :=
  ⟨Matrix.of ![![3, 1], ![4, -2]], by decide⟩

/-- The concrete subgroup `SL_2(5) ≤ SL_2(11)` of order `120` acting freely and transitively
on `𝔽_{11}^2 \ {0}`. -/
def SL2_5_in_SL2_11 : Subgroup (SL(2, ZMod 11)) :=
  Subgroup.closure {sl2_5_genA, sl2_5_genB}

/-- Action of `SL_2(5) ≤ SL_2(11)` on `Multiplicative (𝔽_{11}^2)`. -/
def sl2_5_vecAction : SL2_5_in_SL2_11 →* MulAut (Multiplicative (Fin 2 → ZMod 11)) :=
  (gl2VecAction 11).comp
    ((Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod 11)).comp SL2_5_in_SL2_11.subtype)

/-- The unique nonsolvable Frobenius Rukolaine group `𝔽_{11}^2 ⋊ SL_2(5)` of order `14,520`. -/
abbrev F11SqSL2_5 : Type :=
  Multiplicative (Fin 2 → ZMod 11) ⋊[sl2_5_vecAction] SL2_5_in_SL2_11

/-- Standard 11-cycle generator of `M_{11} ≤ S_{11}`. -/
def m11GenA : Equiv.Perm (Fin 11) :=
  Equiv.ofBijective (fun i : Fin 11 => ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩)
    (by decide)

/-- Standard order-4 generator `(2 6 10 7)(3 9 4 5)` of `M_{11} ≤ S_{11}`. -/
def m11GenB : Equiv.Perm (Fin 11) :=
  Equiv.ofBijective
    (fun i : Fin 11 =>
      match i.val with
      | 0 => ⟨0, by decide⟩
      | 1 => ⟨1, by decide⟩
      | 2 => ⟨6, by decide⟩
      | 3 => ⟨9, by decide⟩
      | 4 => ⟨5, by decide⟩
      | 5 => ⟨3, by decide⟩
      | 6 => ⟨10, by decide⟩
      | 7 => ⟨2, by decide⟩
      | 8 => ⟨8, by decide⟩
      | 9 => ⟨4, by decide⟩
      | _ => ⟨7, by decide⟩)
    (by decide)

/-- The sporadic Mathieu simple group `M_{11}` of order `7,920`, realized concretely in `S_{11}`. -/
def M11Group : Subgroup (Equiv.Perm (Fin 11)) :=
  Subgroup.closure {m11GenA, m11GenB}

/-- Janko's (1966) order-7 permutation matrix generator `Y` of `J_1` in `GL_7(𝔽_{11})`. -/
def j1MatY : Matrix (Fin 7) (Fin 7) (ZMod 11) :=
  Matrix.of fun i j => if j.val = (i.val + 1) % 7 then 1 else 0

/-- Janko's (1966) order-5 orthogonal matrix generator `Z` of `J_1` in `GL_7(𝔽_{11})`. -/
def j1MatZ : Matrix (Fin 7) (Fin 7) (ZMod 11) :=
  Matrix.of
    ![ ![ 8,  2, 10, 10,  8, 10,  8],
       ![ 9,  1,  1,  3,  1,  3,  3],
       ![10, 10,  8, 10,  8,  8,  2],
       ![10,  8, 10,  8,  8,  2, 10],
       ![ 8, 10,  8,  8,  2, 10, 10],
       ![ 1,  3,  3,  9,  1,  1,  3],
       ![ 3,  3,  9,  1,  1,  3,  1] ]

/-- Invertible generator `Y` of `J_1` in `GL_7(𝔽_{11})`. -/
def j1GenY : Matrix.GeneralLinearGroup (Fin 7) (ZMod 11) :=
  ⟨j1MatY, j1MatYᵀ, by decide, by decide⟩

/-- Invertible generator `Z` of `J_1` in `GL_7(𝔽_{11})`. -/
def j1GenZ : Matrix.GeneralLinearGroup (Fin 7) (ZMod 11) :=
  ⟨j1MatZ, j1MatZᵀ, by decide, by decide⟩

/-- The sporadic Janko simple group `J_1` of order `175,560`, realized concretely via
Janko's (1966) orthogonal generators in `GL_7(𝔽_{11})`. -/
def J1Group : Subgroup (Matrix.GeneralLinearGroup (Fin 7) (ZMod 11)) :=
  Subgroup.closure {j1GenY, j1GenZ}

/-- The special unitary group `SU_3(p^f) ≤ SL_3(𝔽_{p^{2f}})`: matrices `A` satisfying
`Aᵀ * σ(A) = I_3`, where `σ(x) = x^{p^f}` is the involutory field automorphism of `𝔽_{p^{2f}}`. -/
def SU3 (p f : ℕ) [Fact p.Prime] : Subgroup (SL(3, GaloisField p (2 * f))) where
  carrier := {A | (A.1)ᵀ * Matrix.map A.1 ((galoisFrobEquiv p (2 * f)) ^ f).toRingHom = 1}
  one_mem' := by
    show (1 : Matrix (Fin 3) (Fin 3) (GaloisField p (2 * f)))ᵀ *
      Matrix.map 1 ((galoisFrobEquiv p (2 * f)) ^ f).toRingHom = 1
    simp
  mul_mem' {A B} hA hB := by
    show (A.1 * B.1)ᵀ * Matrix.map (A.1 * B.1) ((galoisFrobEquiv p (2 * f)) ^ f).toRingHom = 1
    rw [Matrix.transpose_mul, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A.1)ᵀ, hA,
      Matrix.one_mul, hB]
  inv_mem' {A} hA := by
    let φ := ((galoisFrobEquiv p (2 * f)) ^ f).toRingHom
    change (A.1)ᵀ * Matrix.map A.1 φ = 1 at hA
    show (A⁻¹.1)ᵀ * Matrix.map A⁻¹.1 φ = 1
    have hmul : A.1 * A⁻¹.1 = 1 := by
      have := congr_arg Subtype.val (mul_inv_cancel A)
      exact this
    have hT : (A⁻¹.1)ᵀ * (A.1)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    have hM : Matrix.map A.1 φ * Matrix.map A⁻¹.1 φ = 1 := by
      rw [← Matrix.map_mul, hmul, Matrix.map_one φ (map_zero φ) (map_one φ)]
    calc (A⁻¹.1)ᵀ * Matrix.map A⁻¹.1 φ
        = (A⁻¹.1)ᵀ * ((A.1)ᵀ * Matrix.map A.1 φ) * Matrix.map A⁻¹.1 φ := by
          rw [hA, Matrix.mul_one]
      _ = ((A⁻¹.1)ᵀ * (A.1)ᵀ) * (Matrix.map A.1 φ * Matrix.map A⁻¹.1 φ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [hT, hM]
      _ = 1 := Matrix.one_mul 1

/-- The projective special unitary group `PSU_3(p^f) = SU_3(p^f) / Z(SU_3(p^f))`. -/
abbrev PSU3 (p f : ℕ) [Fact p.Prime] : Type :=
  SU3 p f ⧸ Subgroup.center (SU3 p f)

/-- Suzuki's field endomorphism `θ(x) = x^{2^{m+1}}` on `𝔽_{2^{2m+1}}`. -/
def suzukiTheta (m : ℕ) (x : GaloisField 2 (2 * m + 1)) : GaloisField 2 (2 * m + 1) :=
  x ^ (2 ^ (m + 1))

/-- Suzuki lower-unitriangular matrix `S(a, b) ∈ SL_4(𝔽_{2^{2m+1}})`. -/
def suzukiMatS (m : ℕ) (a b : GaloisField 2 (2 * m + 1)) :
    Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1)) :=
  let θ := suzukiTheta m
  Matrix.of
    ![ ![ 1,                      0,       0, 0],
       ![ a,                      1,       0, 0],
       ![ b,                    θ a,       1, 0],
       ![ a^2 * θ a + a * b + θ b, a * θ a + b, a, 1] ]

/-- Suzuki diagonal matrix `M(λ) ∈ SL_4(𝔽_{2^{2m+1}})` for `λ ∈ 𝔽_qˣ`. -/
def suzukiMatM (m : ℕ) (lam : (GaloisField 2 (2 * m + 1))ˣ) :
    Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1)) :=
  let θ := suzukiTheta m
  let x : GaloisField 2 (2 * m + 1) := lam
  let xi : GaloisField 2 (2 * m + 1) := ↑lam⁻¹
  Matrix.diagonal ![x * θ x, x, xi, xi * θ xi]

/-- Suzuki anti-diagonal involution `T ∈ SL_4(𝔽_{2^{2m+1}})`. -/
def suzukiMatT (m : ℕ) : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1)) :=
  Matrix.of
    ![ ![0, 0, 0, 1],
       ![0, 0, 1, 0],
       ![0, 1, 0, 0],
       ![1, 0, 0, 0] ]

/-- The Suzuki simple group `Sz(2^{2m+1})` (`m ≥ 1`), realized concretely as the subgroup
of `GL_4(𝔽_{2^{2m+1}})` generated by Suzuki's matrices `S(a, b)`, `M(λ)`, and `T`. -/
def SuzukiGroup (m : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 4) (GaloisField 2 (2 * m + 1))) :=
  Subgroup.closure
    ({A | ∃ a b, A.1 = suzukiMatS m a b} ∪
     {A | ∃ lam, A.1 = suzukiMatM m lam} ∪
     {A | A.1 = suzukiMatT m})

/-- Characterization of the Tits simple group `²F_4(2)'` (unique finite simple group of
order `17,971,200 = 2^{11} · 3^3 · 5^2 · 13`). -/
def IsTitsGroup (S : Type*) [Group S] [Finite S] : Prop :=
  IsSimpleGroup S ∧ Nat.card S = 17971200

/-- Characterization of the triality Steinberg group `³D_4(2)` (unique finite simple group of
order `211,341,312 = 2^{12} · 3^4 · 7^2 · 13`). -/
def IsTrialityD4_2 (S : Type*) [Group S] [Finite S] : Prop :=
  IsSimpleGroup S ∧ Nat.card S = 211341312

end ExceptionalAndFrobeniusGroups

end Rukolaine
