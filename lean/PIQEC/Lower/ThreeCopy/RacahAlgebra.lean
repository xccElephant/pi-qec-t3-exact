import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Universal `su(2)` Double-Commutator & Racah Algebra Identities

Pure associative `ℂ`-algebra identities for commuting `su(2)` triples `(A, B, C)` in any
`[Ring R] [Algebra ℂ R]` (and in particular `Matrix ι ι ℂ`), proving:
1. Two-triple vector selection & diagonal projection identity:
   `[S², [S², B_α]] = 2 (S² B_α + B_α S²) - 4 (S · B) S_α`,
   `∑_α B_α [S², B_α] = -2 (A · B)`.
2. Three-triple Racah algebra double-commutator identity (for equal Casimir `A² = B² = C² = c₀ • 1`):
   `[S₂₃², [S₁₂², S₂₃²]] = 6 c₀ S₂₃² - 2 (S₂₃²)² - 2 (S₁₂² S₂₃² + S₂₃² S₁₂²) + 2 S₁₂₃² S₂₃²`.
3. Copy-3 adjoint Casimir action on `S₂₃²`:
   `∑_α C_α S₂₃² C_α = (c₀ - 1) S₂₃² + 2 c₀ • 1` (when `B² = C² = c₀ • 1`).
-/

namespace PIQEC.Lower.ThreeCopy

/-- A triple of elements `(x, y, z)` in a `ℂ`-algebra `R` satisfying the `su(2)` Lie bracket relations
`[x, y] = i z`, `[y, z] = i x`, `[z, x] = i y`. -/
structure Su2Triple (R : Type*) [Ring R] [Algebra ℂ R] where
  x : R
  y : R
  z : R
  comm_xy : x * y - y * x = Complex.I • z
  comm_yz : y * z - z * y = Complex.I • x
  comm_zx : z * x - x * z = Complex.I • y

namespace Su2Triple

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Casimir element `J² = x² + y² + z²`. -/
def casimir (A : Su2Triple R) : R :=
  A.x * A.x + A.y * A.y + A.z * A.z

/-- Dot product `A · B = Ax Bx + Ay By + Az Bz`. -/
def dot (A B : Su2Triple R) : R :=
  A.x * B.x + A.y * B.y + A.z * B.z

/-- Two `su(2)` triples commute componentwise. -/
structure Commutes (A B : Su2Triple R) : Prop where
  xx : A.x * B.x = B.x * A.x
  xy : A.x * B.y = B.y * A.x
  xz : A.x * B.z = B.z * A.x
  yx : A.y * B.x = B.x * A.y
  yy : A.y * B.y = B.y * A.y
  yz : A.y * B.z = B.z * A.y
  zx : A.z * B.x = B.x * A.z
  zy : A.z * B.y = B.y * A.z
  zz : A.z * B.z = B.z * A.z

lemma Commutes.symm {A B : Su2Triple R} (h : Commutes A B) : Commutes B A where
  xx := h.xx.symm; xy := h.yx.symm; xz := h.zx.symm
  yx := h.xy.symm; yy := h.yy.symm; yz := h.zy.symm
  zx := h.xz.symm; zy := h.yz.symm; zz := h.zz.symm

/-- Sum of two commuting `su(2)` triples is an `su(2)` triple. -/
def add (A B : Su2Triple R) (h : Commutes A B) : Su2Triple R where
  x := A.x + B.x
  y := A.y + B.y
  z := A.z + B.z
  comm_xy := by
    calc (A.x + B.x) * (A.y + B.y) - (A.y + B.y) * (A.x + B.x)
        = (A.x * A.y - A.y * A.x) + (B.x * B.y - B.y * B.x) +
          (A.x * B.y - B.y * A.x) + (B.x * A.y - A.y * B.x) := by noncomm_ring
      _ = Complex.I • (A.z + B.z) := by rw [A.comm_xy, B.comm_xy, h.xy, h.yx, smul_add]; abel
  comm_yz := by
    calc (A.y + B.y) * (A.z + B.z) - (A.z + B.z) * (A.y + B.y)
        = (A.y * A.z - A.z * A.y) + (B.y * B.z - B.z * B.y) +
          (A.y * B.z - B.z * A.y) + (B.y * A.z - A.z * B.y) := by noncomm_ring
      _ = Complex.I • (A.x + B.x) := by rw [A.comm_yz, B.comm_yz, h.yz, h.zy, smul_add]; abel
  comm_zx := by
    calc (A.z + B.z) * (A.x + B.x) - (A.x + B.x) * (A.z + B.z)
        = (A.z * A.x - A.x * A.z) + (B.z * B.x - B.x * B.z) +
          (A.z * B.x - B.x * A.z) + (B.z * A.x - A.x * B.z) := by noncomm_ring
      _ = Complex.I • (A.y + B.y) := by rw [A.comm_zx, B.comm_zx, h.zx, h.xz, smul_add]; abel

/-- Cyclic permutation of an `su(2)` triple: `(x, y, z) ↦ (y, z, x)`. -/
def cyc (A : Su2Triple R) : Su2Triple R where
  x := A.y
  y := A.z
  z := A.x
  comm_xy := A.comm_yz
  comm_yz := A.comm_zx
  comm_zx := A.comm_xy

lemma Commutes.cyc {A B : Su2Triple R} (h : Commutes A B) : Commutes A.cyc B.cyc where
  xx := h.yy; xy := h.yz; xz := h.yx
  yx := h.zy; yy := h.zz; yz := h.zx
  zx := h.xy; zy := h.xz; zz := h.xx

lemma casimir_cyc (A : Su2Triple R) : A.cyc.casimir = A.casimir := by
  unfold casimir cyc; abel

lemma dot_cyc (A B : Su2Triple R) : A.cyc.dot B.cyc = A.dot B := by
  unfold dot cyc; abel

lemma Commutes.dot_comm {A B : Su2Triple R} (h : Commutes A B) : A.dot B = B.dot A := by
  unfold dot; rw [h.xx, h.yy, h.zz]

lemma Commutes.casimir_add {A B : Su2Triple R} (h : Commutes A B) :
    (A.add B h).casimir = A.casimir + B.casimir + (2 : ℂ) • A.dot B := by
  unfold casimir add dot
  rw [two_smul]
  have h1 : (A.x + B.x) * (A.x + B.x) = A.x * A.x + B.x * B.x + A.x * B.x + A.x * B.x := by
    rw [add_mul, mul_add, mul_add, h.xx]; abel
  have h2 : (A.y + B.y) * (A.y + B.y) = A.y * A.y + B.y * B.y + A.y * B.y + A.y * B.y := by
    rw [add_mul, mul_add, mul_add, h.yy]; abel
  have h3 : (A.z + B.z) * (A.z + B.z) = A.z * A.z + B.z * B.z + A.z * B.z + A.z * B.z := by
    rw [add_mul, mul_add, mul_add, h.zz]; abel
  rw [h1, h2, h3]; abel

lemma Commutes.add_left {A B C : Su2Triple R} (hAB : Commutes A B)
    (hAC : Commutes A C) (hBC : Commutes B C) : Commutes (A.add B hAB) C where
  xx := by simp only [add, add_mul, mul_add, hAC.xx, hBC.xx]
  xy := by simp only [add, add_mul, mul_add, hAC.xy, hBC.xy]
  xz := by simp only [add, add_mul, mul_add, hAC.xz, hBC.xz]
  yx := by simp only [add, add_mul, mul_add, hAC.yx, hBC.yx]
  yy := by simp only [add, add_mul, mul_add, hAC.yy, hBC.yy]
  yz := by simp only [add, add_mul, mul_add, hAC.yz, hBC.yz]
  zx := by simp only [add, add_mul, mul_add, hAC.zx, hBC.zx]
  zy := by simp only [add, add_mul, mul_add, hAC.zy, hBC.zy]
  zz := by simp only [add, add_mul, mul_add, hAC.zz, hBC.zz]

lemma comm_casimir_x (A : Su2Triple R) : A.casimir * A.x = A.x * A.casimir := by
  unfold casimir
  have hy : A.y * A.y * A.x - A.x * (A.y * A.y) = -(Complex.I • (A.y * A.z + A.z * A.y)) := by
    have h1 : A.y * A.x - A.x * A.y = -(Complex.I • A.z) := by rw [← A.comm_xy]; abel
    calc A.y * A.y * A.x - A.x * (A.y * A.y)
        = A.y * (A.y * A.x - A.x * A.y) + (A.y * A.x - A.x * A.y) * A.y := by noncomm_ring
      _ = A.y * (-(Complex.I • A.z)) + (-(Complex.I • A.z)) * A.y := by rw [h1]
      _ = -(Complex.I • (A.y * A.z + A.z * A.y)) := by
            simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, smul_add]; abel
  have hz : A.z * A.z * A.x - A.x * (A.z * A.z) = Complex.I • (A.z * A.y + A.y * A.z) := by
    calc A.z * A.z * A.x - A.x * (A.z * A.z)
        = A.z * (A.z * A.x - A.x * A.z) + (A.z * A.x - A.x * A.z) * A.z := by noncomm_ring
      _ = A.z * (Complex.I • A.y) + (Complex.I • A.y) * A.z := by rw [A.comm_zx]
      _ = Complex.I • (A.z * A.y + A.y * A.z) := by
            simp only [mul_smul_comm, smul_mul_assoc, smul_add]
  apply sub_eq_zero.mp
  calc (A.x * A.x + A.y * A.y + A.z * A.z) * A.x - A.x * (A.x * A.x + A.y * A.y + A.z * A.z)
      = (A.y * A.y * A.x - A.x * (A.y * A.y)) + (A.z * A.z * A.x - A.x * (A.z * A.z)) := by
          noncomm_ring
    _ = -(Complex.I • (A.y * A.z + A.z * A.y)) + Complex.I • (A.z * A.y + A.y * A.z) := by rw [hy, hz]
    _ = 0 := by rw [add_comm (A.z * A.y)]; abel

lemma comm_casimir_y (A : Su2Triple R) : A.casimir * A.y = A.y * A.casimir := by
  have h := comm_casimir_x A.cyc; rw [casimir_cyc] at h; exact h

lemma comm_casimir_z (A : Su2Triple R) : A.casimir * A.z = A.z * A.casimir := by
  have h := comm_casimir_x A.cyc.cyc; rw [casimir_cyc, casimir_cyc] at h; exact h

/-- Key single-triple contraction: `∑_α A_α A_x A_α = (A² - 1) A_x`. -/
lemma sum_sandwich_x (A : Su2Triple R) :
    A.x * A.x * A.x + A.y * A.x * A.y + A.z * A.x * A.z = (A.casimir - 1) * A.x := by
  have hy : A.y * A.x * A.y - A.y * A.y * A.x = Complex.I • (A.y * A.z) := by
    calc A.y * A.x * A.y - A.y * A.y * A.x = A.y * (A.x * A.y - A.y * A.x) := by noncomm_ring
      _ = Complex.I • (A.y * A.z) := by rw [A.comm_xy, mul_smul_comm]
  have hz : A.z * A.x * A.z - A.z * A.z * A.x = -(Complex.I • (A.z * A.y)) := by
    calc A.z * A.x * A.z - A.z * A.z * A.x = -(A.z * (A.z * A.x - A.x * A.z)) := by noncomm_ring
      _ = -(Complex.I • (A.z * A.y)) := by rw [A.comm_zx, mul_smul_comm]
  have hyz : Complex.I • (A.y * A.z) + -(Complex.I • (A.z * A.y)) = -A.x := by
    rw [← sub_eq_add_neg, ← smul_sub, A.comm_yz, smul_smul, Complex.I_mul_I, neg_one_smul]
  apply sub_eq_zero.mp
  calc (A.x * A.x * A.x + A.y * A.x * A.y + A.z * A.x * A.z) - (A.casimir - 1) * A.x
      = (A.y * A.x * A.y - A.y * A.y * A.x) + (A.z * A.x * A.z - A.z * A.z * A.x) + A.x := by
          unfold casimir; noncomm_ring
    _ = Complex.I • (A.y * A.z) + -(Complex.I • (A.z * A.y)) + A.x := by rw [hy, hz]
    _ = 0 := by rw [hyz]; abel

lemma sum_sandwich_y (A : Su2Triple R) :
    A.x * A.y * A.x + A.y * A.y * A.y + A.z * A.y * A.z = (A.casimir - 1) * A.y := by
  have h := sum_sandwich_x A.cyc; rw [casimir_cyc] at h; dsimp [cyc] at h
  rw [← h]; abel

lemma sum_sandwich_z (A : Su2Triple R) :
    A.x * A.z * A.x + A.y * A.z * A.y + A.z * A.z * A.z = (A.casimir - 1) * A.z := by
  have h := sum_sandwich_x A.cyc.cyc; rw [casimir_cyc, casimir_cyc] at h; dsimp [cyc] at h
  rw [← h]; abel

/-- **Theorem A3**: Copy-3 adjoint Casimir action on `S₂₃² = (B + C)²` when `B, C` commute and
`B² = C² = c₀ • 1`: `∑_α C_α S₂₃² C_α = (c₀ - 1) S₂₃² + 2 c₀ • 1`. -/
theorem sum_sandwich_casimir_add {B C : Su2Triple R} (hBC : Commutes B C)
    {c0 : ℂ} (hB2 : B.casimir = c0 • (1 : R)) (hC2 : C.casimir = c0 • (1 : R)) :
    C.x * (B.add C hBC).casimir * C.x +
    C.y * (B.add C hBC).casimir * C.y +
    C.z * (B.add C hBC).casimir * C.z =
    (c0 - 1) • (B.add C hBC).casimir + (2 * c0) • (1 : R) := by
  rw [hBC.casimir_add, hB2, hC2]
  have h1 : C.x * (c0 • (1 : R)) * C.x + C.y * (c0 • (1 : R)) * C.y +
      C.z * (c0 • (1 : R)) * C.z = (c0 * c0) • (1 : R) := by
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, ← smul_add]
    change c0 • C.casimir = _; rw [hC2, smul_smul]
  have hdot : C.x * (B.dot C) * C.x + C.y * (B.dot C) * C.y + C.z * (B.dot C) * C.z =
      (c0 - 1) • (B.dot C) := by
    unfold dot
    have hx : C.x * (B.x * C.x) * C.x + C.y * (B.x * C.x) * C.y + C.z * (B.x * C.x) * C.z =
        B.x * ((C.casimir - 1) * C.x) := by
      rw [← sum_sandwich_x C]
      simp only [mul_add, mul_assoc]
      rw [← mul_assoc C.x B.x, hBC.xx.symm, mul_assoc,
          ← mul_assoc C.y B.x, hBC.xy.symm, mul_assoc,
          ← mul_assoc C.z B.x, hBC.xz.symm, mul_assoc]
    have hy : C.x * (B.y * C.y) * C.x + C.y * (B.y * C.y) * C.y + C.z * (B.y * C.y) * C.z =
        B.y * ((C.casimir - 1) * C.y) := by
      rw [← sum_sandwich_y C]
      simp only [mul_add, mul_assoc]
      rw [← mul_assoc C.x B.y, hBC.yx.symm, mul_assoc,
          ← mul_assoc C.y B.y, hBC.yy.symm, mul_assoc,
          ← mul_assoc C.z B.y, hBC.yz.symm, mul_assoc]
    have hz : C.x * (B.z * C.z) * C.x + C.y * (B.z * C.z) * C.y + C.z * (B.z * C.z) * C.z =
        B.z * ((C.casimir - 1) * C.z) := by
      rw [← sum_sandwich_z C]
      simp only [mul_add, mul_assoc]
      rw [← mul_assoc C.x B.z, hBC.zx.symm, mul_assoc,
          ← mul_assoc C.y B.z, hBC.zy.symm, mul_assoc,
          ← mul_assoc C.z B.z, hBC.zz.symm, mul_assoc]
    calc C.x * (B.x * C.x + B.y * C.y + B.z * C.z) * C.x +
          C.y * (B.x * C.x + B.y * C.y + B.z * C.z) * C.y +
          C.z * (B.x * C.x + B.y * C.y + B.z * C.z) * C.z
        = (C.x * (B.x * C.x) * C.x + C.y * (B.x * C.x) * C.y + C.z * (B.x * C.x) * C.z) +
          (C.x * (B.y * C.y) * C.x + C.y * (B.y * C.y) * C.y + C.z * (B.y * C.y) * C.z) +
          (C.x * (B.z * C.z) * C.x + C.y * (B.z * C.z) * C.y + C.z * (B.z * C.z) * C.z) := by
            noncomm_ring
      _ = B.x * ((C.casimir - 1) * C.x) + B.y * ((C.casimir - 1) * C.y) +
          B.z * ((C.casimir - 1) * C.z) := by rw [hx, hy, hz]
      _ = (c0 - 1) • (B.x * C.x + B.y * C.y + B.z * C.z) := by
            rw [hC2]
            simp only [sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, sub_smul, one_smul,
              smul_add]
  calc C.x * (c0 • 1 + c0 • 1 + (2 : ℂ) • B.dot C) * C.x +
        C.y * (c0 • 1 + c0 • 1 + (2 : ℂ) • B.dot C) * C.y +
        C.z * (c0 • 1 + c0 • 1 + (2 : ℂ) • B.dot C) * C.z
      = (C.x * (c0 • 1) * C.x + C.y * (c0 • 1) * C.y + C.z * (c0 • 1) * C.z) +
        (C.x * (c0 • 1) * C.x + C.y * (c0 • 1) * C.y + C.z * (c0 • 1) * C.z) +
        (2 : ℂ) • (C.x * B.dot C * C.x + C.y * B.dot C * C.y + C.z * B.dot C * C.z) := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]; abel
    _ = (c0 * c0) • 1 + (c0 * c0) • 1 + (2 : ℂ) • ((c0 - 1) • B.dot C) := by rw [h1, hdot]
    _ = (c0 - 1) • (c0 • 1 + c0 • 1 + (2 : ℂ) • B.dot C) + (2 * c0) • 1 := by
          simp only [smul_add, smul_smul]
          have hsc : (c0 * c0) • (1 : R) + (c0 * c0) • (1 : R) =
              ((c0 - 1) * c0) • (1 : R) + ((c0 - 1) * c0) • (1 : R) + (2 * c0) • (1 : R) := by
            simp only [← add_smul]; congr 1; ring
          rw [hsc, mul_comm (2 : ℂ) (c0 - 1)]; abel

/-! ### Part 1: Two-Triple Vector Operator Double-Commutator Identity -/

lemma comm_dot_Bx {A B : Su2Triple R} (h : Commutes A B) :
    A.dot B * B.x - B.x * A.dot B = Complex.I • (A.z * B.y - A.y * B.z) := by
  unfold dot
  have h1 : A.x * B.x * B.x - B.x * (A.x * B.x) = 0 := by
    rw [← mul_assoc B.x A.x, h.xx.symm, mul_assoc, sub_self]
  have h2 : A.y * B.y * B.x - B.x * (A.y * B.y) = -(Complex.I • (A.y * B.z)) := by
    rw [← mul_assoc B.x A.y, h.yx.symm, mul_assoc, mul_assoc, ← mul_sub]
    have : B.y * B.x - B.x * B.y = -(Complex.I • B.z) := by rw [← B.comm_xy]; abel
    rw [this, mul_neg, mul_smul_comm]
  have h3 : A.z * B.z * B.x - B.x * (A.z * B.z) = Complex.I • (A.z * B.y) := by
    rw [← mul_assoc B.x A.z, h.zx.symm, mul_assoc, mul_assoc, ← mul_sub, B.comm_zx, mul_smul_comm]
  calc (A.x * B.x + A.y * B.y + A.z * B.z) * B.x - B.x * (A.x * B.x + A.y * B.y + A.z * B.z)
      = (A.x * B.x * B.x - B.x * (A.x * B.x)) + (A.y * B.y * B.x - B.x * (A.y * B.y)) +
        (A.z * B.z * B.x - B.x * (A.z * B.z)) := by noncomm_ring
    _ = Complex.I • (A.z * B.y - A.y * B.z) := by rw [h1, h2, h3, smul_sub]; abel

lemma comm_casimir_add_Bx {A B : Su2Triple R} (h : Commutes A B) :
    (A.add B h).casimir * B.x - B.x * (A.add B h).casimir =
    (2 * Complex.I) • (A.z * B.y - A.y * B.z) := by
  rw [h.casimir_add]
  have hA : A.casimir * B.x = B.x * A.casimir := by
    unfold casimir
    simp only [add_mul, mul_add, mul_assoc]
    rw [h.xx, h.yx, h.zx, ← mul_assoc A.x B.x, h.xx, mul_assoc,
        ← mul_assoc A.y B.x, h.yx, mul_assoc,
        ← mul_assoc A.z B.x, h.zx, mul_assoc]
  have hB : B.casimir * B.x = B.x * B.casimir := comm_casimir_x B
  calc (A.casimir + B.casimir + (2 : ℂ) • A.dot B) * B.x -
        B.x * (A.casimir + B.casimir + (2 : ℂ) • A.dot B)
      = (A.casimir * B.x - B.x * A.casimir) + (B.casimir * B.x - B.x * B.casimir) +
        (2 : ℂ) • (A.dot B * B.x - B.x * A.dot B) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    _ = (2 * Complex.I) • (A.z * B.y - A.y * B.z) := by
          rw [hA, hB, sub_self, sub_self, zero_add, zero_add, comm_dot_Bx h, smul_smul]

lemma sum_B_comm_casimir_add {A B : Su2Triple R} (h : Commutes A B) :
    let S := A.add B h
    B.x * (S.casimir * B.x - B.x * S.casimir) +
    B.y * (S.casimir * B.y - B.y * S.casimir) +
    B.z * (S.casimir * B.z - B.z * S.casimir) = (-2 : ℂ) • A.dot B := by
  intro S
  have hx := comm_casimir_add_Bx h
  have hy : S.casimir * B.y - B.y * S.casimir = (2 * Complex.I) • (A.x * B.z - A.z * B.x) := by
    have h1 := comm_casimir_add_Bx h.cyc
    have hS : (A.cyc.add B.cyc h.cyc).casimir = S.casimir := by
      rw [h.cyc.casimir_add, h.casimir_add, casimir_cyc, casimir_cyc, dot_cyc]
    rw [hS] at h1; exact h1
  have hz : S.casimir * B.z - B.z * S.casimir = (2 * Complex.I) • (A.y * B.x - A.x * B.y) := by
    have h1 := comm_casimir_add_Bx h.cyc.cyc
    have hS : (A.cyc.cyc.add B.cyc.cyc h.cyc.cyc).casimir = S.casimir := by
      rw [h.cyc.cyc.casimir_add, h.casimir_add, casimir_cyc, casimir_cyc, casimir_cyc, casimir_cyc,
        dot_cyc, dot_cyc]
    rw [hS] at h1; exact h1
  rw [hx, hy, hz]
  simp only [mul_smul_comm, ← smul_add]
  have hre : B.x * (A.z * B.y - A.y * B.z) + B.y * (A.x * B.z - A.z * B.x) +
      B.z * (A.y * B.x - A.x * B.y) = Complex.I • A.dot B := by
    simp only [mul_sub, ← mul_assoc]
    rw [h.zx.symm, h.yx.symm, h.xy.symm, h.zy.symm, h.yz.symm, h.xz.symm]
    simp only [mul_assoc]
    calc A.z * (B.x * B.y) - A.y * (B.x * B.z) +
          (A.x * (B.y * B.z) - A.z * (B.y * B.x)) +
          (A.y * (B.z * B.x) - A.x * (B.z * B.y))
        = A.x * (B.y * B.z - B.z * B.y) + A.y * (B.z * B.x - B.x * B.z) +
          A.z * (B.x * B.y - B.y * B.x) := by noncomm_ring
      _ = Complex.I • A.dot B := by
            rw [B.comm_yz, B.comm_zx, B.comm_xy]; unfold dot; simp only [mul_smul_comm, smul_add]
  rw [hre, smul_smul]
  have hI : (2 : ℂ) * Complex.I * Complex.I = -2 := by rw [mul_assoc, Complex.I_mul_I]; ring
  rw [hI]

lemma comm_dot_cross_x {A B : Su2Triple R} (h : Commutes A B) :
    let S := A.add B h
    (2 * Complex.I) • (A.dot B * (A.z * B.y - A.y * B.z) - (A.z * B.y - A.y * B.z) * A.dot B) =
    (S.casimir * B.x + B.x * S.casimir) - (2 : ℂ) • ((A.dot B + B.casimir) * (A.x + B.x)) := by
  intro S
  have hB2_comm_Ax : B.casimir * A.x = A.x * B.casimir := by
    unfold casimir; simp only [add_mul, mul_add, mul_assoc]
    rw [h.xx.symm, h.xy.symm, h.xz.symm,
        ← mul_assoc B.x A.x, h.xx.symm, mul_assoc,
        ← mul_assoc B.y A.x, h.xy.symm, mul_assoc,
        ← mul_assoc B.z A.x, h.xz.symm, mul_assoc]
  have hA2_comm_Bx : A.casimir * B.x = B.x * A.casimir := by
    unfold casimir; simp only [add_mul, mul_add, mul_assoc]
    rw [h.xx, h.yx, h.zx,
        ← mul_assoc A.x B.x, h.xx, mul_assoc,
        ← mul_assoc A.y B.x, h.yx, mul_assoc,
        ← mul_assoc A.z B.x, h.zx, mul_assoc]
  have hcomm_prod : ∀ (U V W Z : R),
      V * W = W * V → U * Z = Z * U →
      (U * V) * (W * Z) - (W * Z) * (U * V) =
      (U * W - W * U) * (V * Z) + (W * U) * (V * Z - Z * V) := by
    intro U V W Z hVW hUZ
    have h1 : (U * V) * (W * Z) = (U * W) * (V * Z) := by
      rw [mul_assoc, ← mul_assoc V W, hVW, mul_assoc, mul_assoc]
    have h2 : (W * Z) * (U * V) = (W * U) * (Z * V) := by
      rw [mul_assoc, ← mul_assoc Z U, hUZ.symm, mul_assoc, mul_assoc]
    rw [h1, h2]; noncomm_ring
  have ht1 : (A.x * B.x) * (A.z * B.y) - (A.z * B.y) * (A.x * B.x) =
      Complex.I • (-(A.y * (B.x * B.y)) + (A.z * A.x) * B.z) := by
    rw [hcomm_prod A.x B.x A.z B.y h.zx.symm h.xy]
    have hxz : A.x * A.z - A.z * A.x = -(Complex.I • A.y) := by rw [← A.comm_zx]; abel
    rw [hxz, B.comm_xy, neg_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg]
  have ht2 : (A.y * B.y) * (A.z * B.y) - (A.z * B.y) * (A.y * B.y) =
      Complex.I • (A.x * (B.y * B.y)) := by
    rw [hcomm_prod A.y B.y A.z B.y h.zy.symm h.yy, A.comm_yz, sub_self, mul_zero, add_zero,
      smul_mul_assoc]
  have ht3 : (A.z * B.z) * (A.z * B.y) - (A.z * B.y) * (A.z * B.z) =
      Complex.I • (-((A.z * A.z) * B.x)) := by
    rw [hcomm_prod A.z B.z A.z B.y h.zz.symm h.zy, sub_self, zero_mul, zero_add]
    have hzy : B.z * B.y - B.y * B.z = -(Complex.I • B.x) := by rw [← B.comm_yz]; abel
    rw [hzy, mul_neg, mul_smul_comm, smul_neg]
  have ht4 : (A.x * B.x) * (A.y * B.z) - (A.y * B.z) * (A.x * B.x) =
      Complex.I • (A.z * (B.x * B.z) - (A.y * A.x) * B.y) := by
    rw [hcomm_prod A.x B.x A.y B.z h.yx.symm h.xz, A.comm_xy]
    have hxz : B.x * B.z - B.z * B.x = -(Complex.I • B.y) := by rw [← B.comm_zx]; abel
    rw [hxz, mul_neg, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  have ht5 : (A.y * B.y) * (A.y * B.z) - (A.y * B.z) * (A.y * B.y) =
      Complex.I • ((A.y * A.y) * B.x) := by
    rw [hcomm_prod A.y B.y A.y B.z h.yy.symm h.yz, sub_self, zero_mul, zero_add, B.comm_yz,
      mul_smul_comm]
  have ht6 : (A.z * B.z) * (A.y * B.z) - (A.y * B.z) * (A.z * B.z) =
      Complex.I • (-(A.x * (B.z * B.z))) := by
    rw [hcomm_prod A.z B.z A.y B.z h.yz.symm h.zz, sub_self, mul_zero, add_zero]
    have hzy : A.z * A.y - A.y * A.z = -(Complex.I • A.x) := by rw [← A.comm_yz]; abel
    rw [hzy, neg_mul, smul_mul_assoc, smul_neg]
  have hcomm_inner : A.dot B * (A.z * B.y - A.y * B.z) - (A.z * B.y - A.y * B.z) * A.dot B =
      Complex.I • (-A.casimir * B.x + A.x * B.casimir - B.x * A.dot B + A.dot B * A.x) := by
    have hexp : A.dot B * (A.z * B.y - A.y * B.z) - (A.z * B.y - A.y * B.z) * A.dot B =
        ((A.x * B.x) * (A.z * B.y) - (A.z * B.y) * (A.x * B.x)) +
        ((A.y * B.y) * (A.z * B.y) - (A.z * B.y) * (A.y * B.y)) +
        ((A.z * B.z) * (A.z * B.y) - (A.z * B.y) * (A.z * B.z)) -
        ((A.x * B.x) * (A.y * B.z) - (A.y * B.z) * (A.x * B.x)) -
        ((A.y * B.y) * (A.y * B.z) - (A.y * B.z) * (A.y * B.y)) -
        ((A.z * B.z) * (A.y * B.z) - (A.y * B.z) * (A.z * B.z)) := by unfold dot; noncomm_ring
    rw [hexp, ht1, ht2, ht3, ht4, ht5, ht6]
    simp only [← smul_add, ← smul_sub]
    congr 1
    have hm1 : A.y * (B.x * B.y) = B.x * (A.y * B.y) := by rw [← mul_assoc, h.yx, mul_assoc]
    have hm2 : A.z * (B.x * B.z) = B.x * (A.z * B.z) := by rw [← mul_assoc, h.zx, mul_assoc]
    have hm3 : (A.z * A.x) * B.z = (A.z * B.z) * A.x := by rw [mul_assoc, h.xz, ← mul_assoc]
    have hm4 : (A.y * A.x) * B.y = (A.y * B.y) * A.x := by rw [mul_assoc, h.xy, ← mul_assoc]
    have hm5 : B.x * (A.x * B.x) = A.x * (B.x * B.x) := by rw [← mul_assoc, h.xx.symm, mul_assoc]
    have hm6 : (A.x * B.x) * A.x = (A.x * A.x) * B.x := by rw [mul_assoc, h.xx.symm, ← mul_assoc]
    rw [hm1, hm2, hm3, hm4]
    unfold casimir dot
    simp only [neg_mul, add_mul, mul_add, hm5, hm6]
    abel
  rw [hcomm_inner, smul_smul]
  have hI : (2 : ℂ) * Complex.I * Complex.I = -2 := by rw [mul_assoc, Complex.I_mul_I]; ring
  rw [hI]
  change _ = S.casimir * B.x + B.x * S.casimir - (2 : ℂ) • ((A.dot B + B.casimir) * (A.x + B.x))
  have hSc : S.casimir = A.casimir + B.casimir + (2 : ℂ) • A.dot B := h.casimir_add
  rw [hSc]
  have hB2_Bx : B.casimir * B.x = B.x * B.casimir := comm_casimir_x B
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
    neg_mul, smul_neg, hA2_comm_Bx, hB2_comm_Ax, hB2_Bx]
  module

/-- **Theorem A1 (`su2_two_vector_double_comm_x`)**:
`[S², [S², B_x]] = 2 (S² B_x + B_x S²) - 4 (S · B) S_x` (where `S · B = A · B + B²`). -/
theorem su2_two_vector_double_comm_x {A B : Su2Triple R} (h : Commutes A B) :
    let S := A.add B h
    let T := S.casimir * B.x - B.x * S.casimir
    S.casimir * T - T * S.casimir =
    (2 : ℂ) • (S.casimir * B.x + B.x * S.casimir) -
    (4 : ℂ) • ((A.dot B + B.casimir) * S.x) := by
  intro S T
  have hT : T = (2 * Complex.I) • (A.z * B.y - A.y * B.z) := comm_casimir_add_Bx h
  have hA2_comm : A.casimir * (A.z * B.y - A.y * B.z) = (A.z * B.y - A.y * B.z) * A.casimir := by
    have hA2_By : A.casimir * B.y = B.y * A.casimir := by
      unfold casimir; simp only [add_mul, mul_add, mul_assoc]
      rw [h.xy, h.yy, h.zy, ← mul_assoc A.x B.y, h.xy, mul_assoc,
          ← mul_assoc A.y B.y, h.yy, mul_assoc, ← mul_assoc A.z B.y, h.zy, mul_assoc]
    have hA2_Bz : A.casimir * B.z = B.z * A.casimir := by
      unfold casimir; simp only [add_mul, mul_add, mul_assoc]
      rw [h.xz, h.yz, h.zz, ← mul_assoc A.x B.z, h.xz, mul_assoc,
          ← mul_assoc A.y B.z, h.yz, mul_assoc, ← mul_assoc A.z B.z, h.zz, mul_assoc]
    simp only [mul_sub, sub_mul, ← mul_assoc, comm_casimir_z A, comm_casimir_y A]
    simp only [mul_assoc, hA2_By, hA2_Bz]
  have hB2_comm : B.casimir * (A.z * B.y - A.y * B.z) = (A.z * B.y - A.y * B.z) * B.casimir := by
    have hB2_Ay : B.casimir * A.y = A.y * B.casimir := by
      unfold casimir; simp only [add_mul, mul_add, mul_assoc]
      rw [h.yx.symm, h.yy.symm, h.yz.symm, ← mul_assoc B.x A.y, h.yx.symm, mul_assoc,
          ← mul_assoc B.y A.y, h.yy.symm, mul_assoc, ← mul_assoc B.z A.y, h.yz.symm, mul_assoc]
    have hB2_Az : B.casimir * A.z = A.z * B.casimir := by
      unfold casimir; simp only [add_mul, mul_add, mul_assoc]
      rw [h.zx.symm, h.zy.symm, h.zz.symm, ← mul_assoc B.x A.z, h.zx.symm, mul_assoc,
          ← mul_assoc B.y A.z, h.zy.symm, mul_assoc, ← mul_assoc B.z A.z, h.zz.symm, mul_assoc]
    simp only [mul_sub, sub_mul, ← mul_assoc, hB2_Az, hB2_Ay]
    simp only [mul_assoc, comm_casimir_y B, comm_casimir_z B]
  have hSc : S.casimir = A.casimir + B.casimir + (2 : ℂ) • A.dot B := h.casimir_add
  calc S.casimir * T - T * S.casimir
      = (2 : ℂ) • ((2 * Complex.I) • (A.dot B * (A.z * B.y - A.y * B.z) -
          (A.z * B.y - A.y * B.z) * A.dot B)) := by
            rw [hT, hSc]
            simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, hA2_comm, hB2_comm]
            module
    _ = (2 : ℂ) • ((S.casimir * B.x + B.x * S.casimir) -
          (2 : ℂ) • ((A.dot B + B.casimir) * (A.x + B.x))) := by rw [comm_dot_cross_x h]
    _ = (2 : ℂ) • (S.casimir * B.x + B.x * S.casimir) -
        (4 : ℂ) • ((A.dot B + B.casimir) * S.x) := by
          rw [smul_sub, smul_smul]; norm_num; rfl

theorem su2_two_vector_double_comm_y {A B : Su2Triple R} (h : Commutes A B) :
    let S := A.add B h
    let T := S.casimir * B.y - B.y * S.casimir
    S.casimir * T - T * S.casimir =
    (2 : ℂ) • (S.casimir * B.y + B.y * S.casimir) -
    (4 : ℂ) • ((A.dot B + B.casimir) * S.y) := by
  have h1 := su2_two_vector_double_comm_x h.cyc
  dsimp only [cyc, add] at h1 ⊢
  have hS : (A.cyc.add B.cyc h.cyc).casimir = (A.add B h).casimir := by
    rw [h.cyc.casimir_add, h.casimir_add, casimir_cyc, casimir_cyc, dot_cyc]
  change (A.cyc.add B.cyc h.cyc).casimir * ((A.cyc.add B.cyc h.cyc).casimir * B.y - B.y * (A.cyc.add B.cyc h.cyc).casimir) -
    ((A.cyc.add B.cyc h.cyc).casimir * B.y - B.y * (A.cyc.add B.cyc h.cyc).casimir) * (A.cyc.add B.cyc h.cyc).casimir =
    (2 : ℂ) • ((A.cyc.add B.cyc h.cyc).casimir * B.y + B.y * (A.cyc.add B.cyc h.cyc).casimir) -
    (4 : ℂ) • ((A.cyc.dot B.cyc + B.cyc.casimir) * (A.y + B.y)) at h1
  rw [hS, dot_cyc, casimir_cyc] at h1
  exact h1

theorem su2_two_vector_double_comm_z {A B : Su2Triple R} (h : Commutes A B) :
    let S := A.add B h
    let T := S.casimir * B.z - B.z * S.casimir
    S.casimir * T - T * S.casimir =
    (2 : ℂ) • (S.casimir * B.z + B.z * S.casimir) -
    (4 : ℂ) • ((A.dot B + B.casimir) * S.z) := by
  have h1 := su2_two_vector_double_comm_x h.cyc.cyc
  dsimp only [cyc, add] at h1 ⊢
  have hS : (A.cyc.cyc.add B.cyc.cyc h.cyc.cyc).casimir = (A.add B h).casimir := by
    rw [h.cyc.cyc.casimir_add, h.casimir_add, casimir_cyc, casimir_cyc, casimir_cyc, casimir_cyc,
      dot_cyc, dot_cyc]
  change (A.cyc.cyc.add B.cyc.cyc h.cyc.cyc).casimir * ((A.cyc.cyc.add B.cyc.cyc h.cyc.cyc).casimir * B.z - B.z * (A.cyc.cyc.add B.cyc.cyc h.cyc.cyc).casimir) -
    ((A.cyc.cyc.add B.cyc.cyc h.cyc.cyc).casimir * B.z - B.z * (A.cyc.cyc.add B.cyc.cyc h.cyc.cyc).casimir) * (A.cyc.cyc.add B.cyc.cyc h.cyc.cyc).casimir =
    (2 : ℂ) • ((A.cyc.cyc.add B.cyc.cyc h.cyc.cyc).casimir * B.z + B.z * (A.cyc.cyc.add B.cyc.cyc h.cyc.cyc).casimir) -
    (4 : ℂ) • ((A.cyc.cyc.dot B.cyc.cyc + B.cyc.cyc.casimir) * (A.z + B.z)) at h1
  rw [hS, dot_cyc, dot_cyc, casimir_cyc, casimir_cyc] at h1
  exact h1

/-! ### Part 2: Three-Triple Racah Algebra Double-Commutator Identity -/

lemma comm_dot_dot {A B C : Su2Triple R} (hAB : Commutes A B) (hAC : Commutes A C)
    (hBC : Commutes B C) :
    A.dot B * B.dot C - B.dot C * A.dot B =
    Complex.I • (A.x * (B.z * C.y - B.y * C.z) + A.y * (B.x * C.z - B.z * C.x) +
      A.z * (B.y * C.x - B.x * C.y)) := by
  have hterm : ∀ (Au Bu Cv Cu : R),
      Au * Cv = Cv * Au → Au * Cu = Cu * Au → Bu * Cv = Cv * Bu →
      (Au * Bu) * (Cu * Cv) - (Cu * Cv) * (Au * Bu) = Au * ((Bu * Cu - Cu * Bu) * Cv) := by
    intro Au Bu Cv Cu hACv hACu hBCv
    have h1 : (Au * Bu) * (Cu * Cv) = Au * ((Bu * Cu) * Cv) := by simp only [mul_assoc]
    have h2 : (Cu * Cv) * (Au * Bu) = Au * ((Cu * Bu) * Cv) := by
      calc (Cu * Cv) * (Au * Bu)
          = Cu * (Cv * Au) * Bu := by simp only [mul_assoc]
        _ = Cu * (Au * Cv) * Bu := by rw [hACv.symm]
        _ = (Cu * Au) * (Cv * Bu) := by simp only [mul_assoc]
        _ = (Au * Cu) * (Bu * Cv) := by rw [hACu.symm, hBCv.symm]
        _ = Au * ((Cu * Bu) * Cv) := by simp only [mul_assoc]
    rw [h1, h2, sub_mul, mul_sub]
  unfold dot
  have hexp : (A.x * B.x + A.y * B.y + A.z * B.z) * (B.x * C.x + B.y * C.y + B.z * C.z) -
      (B.x * C.x + B.y * C.y + B.z * C.z) * (A.x * B.x + A.y * B.y + A.z * B.z) =
      ((A.x * B.x) * (B.x * C.x) - (B.x * C.x) * (A.x * B.x)) +
      ((A.x * B.x) * (B.y * C.y) - (B.y * C.y) * (A.x * B.x)) +
      ((A.x * B.x) * (B.z * C.z) - (B.z * C.z) * (A.x * B.x)) +
      ((A.y * B.y) * (B.x * C.x) - (B.x * C.x) * (A.y * B.y)) +
      ((A.y * B.y) * (B.y * C.y) - (B.y * C.y) * (A.y * B.y)) +
      ((A.y * B.y) * (B.z * C.z) - (B.z * C.z) * (A.y * B.y)) +
      ((A.z * B.z) * (B.x * C.x) - (B.x * C.x) * (A.z * B.z)) +
      ((A.z * B.z) * (B.y * C.y) - (B.y * C.y) * (A.z * B.z)) +
      ((A.z * B.z) * (B.z * C.z) - (B.z * C.z) * (A.z * B.z)) := by noncomm_ring
  rw [hexp,
      hterm A.x B.x C.x B.x hAC.xx hAB.xx hBC.xx,
      hterm A.x B.x C.y B.y hAC.xy hAB.xy hBC.xy,
      hterm A.x B.x C.z B.z hAC.xz hAB.xz hBC.xz,
      hterm A.y B.y C.x B.x hAC.yx hAB.yx hBC.yx,
      hterm A.y B.y C.y B.y hAC.yy hAB.yy hBC.yy,
      hterm A.y B.y C.z B.z hAC.yz hAB.yz hBC.yz,
      hterm A.z B.z C.x B.x hAC.zx hAB.zx hBC.zx,
      hterm A.z B.z C.y B.y hAC.zy hAB.zy hBC.zy,
      hterm A.z B.z C.z B.z hAC.zz hAB.zz hBC.zz]
  have hxz : B.x * B.z - B.z * B.x = -(Complex.I • B.y) := by rw [← B.comm_zx]; abel
  have hyx : B.y * B.x - B.x * B.y = -(Complex.I • B.z) := by rw [← B.comm_xy]; abel
  have hzy : B.z * B.y - B.y * B.z = -(Complex.I • B.x) := by rw [← B.comm_yz]; abel
  rw [sub_self, sub_self, sub_self, B.comm_xy, hxz, hyx, B.comm_yz, B.comm_zx, hzy]
  simp only [zero_mul, mul_zero, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, mul_sub]
  abel

/-- **Theorem A2 (`racah_double_comm`)**: For three mutually commuting `su(2)` triples `(A, B, C)`
with equal Casimir `A² = B² = C² = c₀ • 1`:
`[S₂₃², [S₁₂², S₂₃²]] = 6 c₀ S₂₃² - 2 (S₂₃²)² - 2 (S₁₂² S₂₃² + S₂₃² S₁₂²) + 2 S₁₂₃² S₂₃²`. -/
theorem racah_double_comm {A B C : Su2Triple R} (hAB : Commutes A B) (hAC : Commutes A C)
    (hBC : Commutes B C) {c0 : ℂ} (hA2 : A.casimir = c0 • (1 : R))
    (hB2 : B.casimir = c0 • (1 : R)) (hC2 : C.casimir = c0 • (1 : R)) :
    let S12 := A.add B hAB
    let S23 := B.add C hBC
    let S123 := S12.add C (hAB.add_left hAC hBC)
    let K := S12.casimir * S23.casimir - S23.casimir * S12.casimir
    S23.casimir * K - K * S23.casimir =
    (6 * c0) • S23.casimir - (2 : ℂ) • (S23.casimir * S23.casimir) -
    (2 : ℂ) • (S12.casimir * S23.casimir + S23.casimir * S12.casimir) +
    (2 : ℂ) • (S123.casimir * S23.casimir) := by
  intro S12 S23 S123 K
  have hS12_c : S12.casimir = (2 * c0) • (1 : R) + (2 : ℂ) • A.dot B := by
    rw [hAB.casimir_add, hA2, hB2, ← add_smul]; congr 2; ring
  have hS23_c : S23.casimir = (2 * c0) • (1 : R) + (2 : ℂ) • B.dot C := by
    rw [hBC.casimir_add, hB2, hC2, ← add_smul]; congr 2; ring
  have hS123_c : S123.casimir = (3 * c0) • (1 : R) + (2 : ℂ) • A.dot B +
      (2 : ℂ) • B.dot C + (2 : ℂ) • A.dot C := by
    rw [(hAB.add_left hAC hBC).casimir_add, hS12_c, hC2]
    have hdot : S12.dot C = A.dot C + B.dot C := by unfold dot S12 add; noncomm_ring
    rw [hdot, smul_add]
    have h3 : (2 * c0) • (1 : R) + c0 • (1 : R) = (3 * c0) • 1 := by
      rw [← add_smul]; congr 1; ring
    calc (2 * c0) • 1 + (2 : ℂ) • A.dot B + c0 • 1 + ((2 : ℂ) • A.dot C + (2 : ℂ) • B.dot C)
        = ((2 * c0) • 1 + c0 • 1) + (2 : ℂ) • A.dot B + (2 : ℂ) • B.dot C + (2 : ℂ) • A.dot C := by abel
      _ = _ := by rw [h3]
  have hK : K = (2 : ℂ) • (A.x * (S23.casimir * C.x - C.x * S23.casimir) +
      A.y * (S23.casimir * C.y - C.y * S23.casimir) +
      A.z * (S23.casimir * C.z - C.z * S23.casimir)) := by
    have hcx := comm_casimir_add_Bx hBC
    have hcy : S23.casimir * C.y - C.y * S23.casimir = (2 * Complex.I) • (B.x * C.z - B.z * C.x) := by
      have h1 := comm_casimir_add_Bx hBC.cyc
      have hS : (B.cyc.add C.cyc hBC.cyc).casimir = S23.casimir := by
        rw [hBC.cyc.casimir_add, hBC.casimir_add, casimir_cyc, casimir_cyc, dot_cyc]
      rw [hS] at h1; exact h1
    have hcz : S23.casimir * C.z - C.z * S23.casimir = (2 * Complex.I) • (B.y * C.x - B.x * C.y) := by
      have h1 := comm_casimir_add_Bx hBC.cyc.cyc
      have hS : (B.cyc.cyc.add C.cyc.cyc hBC.cyc.cyc).casimir = S23.casimir := by
        rw [hBC.cyc.cyc.casimir_add, hBC.casimir_add, casimir_cyc, casimir_cyc, casimir_cyc,
          casimir_cyc, dot_cyc, dot_cyc]
      rw [hS] at h1; exact h1
    rw [hcx, hcy, hcz]
    simp only [mul_smul_comm, ← smul_add, smul_smul]
    have hK4 : K = (4 : ℂ) • (A.dot B * B.dot C - B.dot C * A.dot B) := by
      change S12.casimir * S23.casimir - S23.casimir * S12.casimir = _
      rw [hS12_c, hS23_c]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [hK4, comm_dot_dot hAB hAC hBC, smul_smul]
    congr 1; ring
  have hA_S23 : ∀ (M : R),
      (M * B.x = B.x * M ∧ M * B.y = B.y * M ∧ M * B.z = B.z * M ∧
       M * C.x = C.x * M ∧ M * C.y = C.y * M ∧ M * C.z = C.z * M) →
      M * S23.casimir = S23.casimir * M ∧ M * B.dot C = B.dot C * M := by
    rintro M ⟨hBx, hBy, hBz, hCx, hCy, hCz⟩
    have hd : M * B.dot C = B.dot C * M := by
      unfold dot; simp only [mul_add, add_mul]
      rw [← mul_assoc M B.x, hBx, mul_assoc B.x M, hCx, ← mul_assoc B.x C.x,
          ← mul_assoc M B.y, hBy, mul_assoc B.y M, hCy, ← mul_assoc B.y C.y,
          ← mul_assoc M B.z, hBz, mul_assoc B.z M, hCz, ← mul_assoc B.z C.z]
    refine ⟨?_, hd⟩
    rw [hS23_c]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hd]
  obtain ⟨hAx_S23, hAx_BC⟩ := hA_S23 A.x ⟨hAB.xx, hAB.xy, hAB.xz, hAC.xx, hAC.xy, hAC.xz⟩
  obtain ⟨hAy_S23, hAy_BC⟩ := hA_S23 A.y ⟨hAB.yx, hAB.yy, hAB.yz, hAC.yx, hAC.yy, hAC.yz⟩
  obtain ⟨hAz_S23, hAz_BC⟩ := hA_S23 A.z ⟨hAB.zx, hAB.zy, hAB.zz, hAC.zx, hAC.zy, hAC.zz⟩
  have hstep : S23.casimir * K - K * S23.casimir =
      (4 : ℂ) • (S23.casimir * A.dot C + A.dot C * S23.casimir) -
      (8 : ℂ) • ((B.dot C + c0 • 1) * (A.dot B + A.dot C)) := by
    have hmul_comm : ∀ (M X : R), M * S23.casimir = S23.casimir * M →
        S23.casimir * (M * X) - (M * X) * S23.casimir = M * (S23.casimir * X - X * S23.casimir) := by
      intro M X hM; rw [← mul_assoc, hM.symm, mul_assoc, mul_assoc, ← mul_sub]
    rw [hK]
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← smul_sub]
    have hsplit : (S23.casimir * (A.x * (S23.casimir * C.x - C.x * S23.casimir)) +
          S23.casimir * (A.y * (S23.casimir * C.y - C.y * S23.casimir)) +
          S23.casimir * (A.z * (S23.casimir * C.z - C.z * S23.casimir))) -
        (A.x * (S23.casimir * C.x - C.x * S23.casimir) * S23.casimir +
          A.y * (S23.casimir * C.y - C.y * S23.casimir) * S23.casimir +
          A.z * (S23.casimir * C.z - C.z * S23.casimir) * S23.casimir) =
        A.x * (S23.casimir * (S23.casimir * C.x - C.x * S23.casimir) -
            (S23.casimir * C.x - C.x * S23.casimir) * S23.casimir) +
        A.y * (S23.casimir * (S23.casimir * C.y - C.y * S23.casimir) -
            (S23.casimir * C.y - C.y * S23.casimir) * S23.casimir) +
        A.z * (S23.casimir * (S23.casimir * C.z - C.z * S23.casimir) -
            (S23.casimir * C.z - C.z * S23.casimir) * S23.casimir) := by
      rw [← hmul_comm A.x (S23.casimir * C.x - C.x * S23.casimir) hAx_S23,
          ← hmul_comm A.y (S23.casimir * C.y - C.y * S23.casimir) hAy_S23,
          ← hmul_comm A.z (S23.casimir * C.z - C.z * S23.casimir) hAz_S23]
      abel
    rw [hsplit, su2_two_vector_double_comm_x hBC, su2_two_vector_double_comm_y hBC,
      su2_two_vector_double_comm_z hBC, hC2]
    have h1 : A.x * (S23.casimir * C.x + C.x * S23.casimir) +
        A.y * (S23.casimir * C.y + C.y * S23.casimir) +
        A.z * (S23.casimir * C.z + C.z * S23.casimir) =
        S23.casimir * A.dot C + A.dot C * S23.casimir := by
      unfold dot
      simp only [mul_add, add_mul, ← mul_assoc, hAx_S23, hAy_S23, hAz_S23]
      simp only [mul_assoc]; abel
    have h2 : A.x * ((B.dot C + c0 • 1) * S23.x) +
        A.y * ((B.dot C + c0 • 1) * S23.y) +
        A.z * ((B.dot C + c0 • 1) * S23.z) =
        (B.dot C + c0 • 1) * (A.dot B + A.dot C) := by
      have hcomm1 : ∀ (M : R), M * B.dot C = B.dot C * M →
          M * (B.dot C + c0 • 1) = (B.dot C + c0 • 1) * M := by
        intro M hM; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hM]
      rw [← mul_assoc A.x, hcomm1 A.x hAx_BC, mul_assoc,
          ← mul_assoc A.y, hcomm1 A.y hAy_BC, mul_assoc,
          ← mul_assoc A.z, hcomm1 A.z hAz_BC, mul_assoc]
      unfold S23 add dot; noncomm_ring
    simp only [mul_sub, mul_smul_comm]
    dsimp only [S23] at h1 h2 ⊢
    conv at h2 => rhs; simp only [mul_add, add_mul, smul_mul_assoc]
    rw [← h1, ← h2]
    module
  rw [hstep]
  have hS123_S23 : S123.casimir * S23.casimir = S23.casimir * S123.casimir := by
    have hS123_eq : S123.casimir = A.casimir + S23.casimir + (2 : ℂ) • A.dot S23 := by
      rw [hS123_c, hA2, hS23_c]
      have hd : A.dot S23 = A.dot B + A.dot C := by unfold dot S23 add; noncomm_ring
      rw [hd, smul_add]
      have h3 : c0 • (1 : R) + (2 * c0) • (1 : R) = (3 * c0) • 1 := by
        rw [← add_smul]; congr 1; ring
      calc (3 * c0) • 1 + (2 : ℂ) • A.dot B + (2 : ℂ) • B.dot C + (2 : ℂ) • A.dot C
          = (c0 • 1 + (2 * c0) • 1) + (2 : ℂ) • A.dot B + (2 : ℂ) • B.dot C + (2 : ℂ) • A.dot C := by rw [h3]
        _ = _ := by abel
    rw [hS123_eq]
    have hdot_S23 : A.dot S23 * S23.casimir = S23.casimir * A.dot S23 := by
      unfold dot; simp only [add_mul, mul_add, mul_assoc]
      rw [(comm_casimir_x S23).symm, (comm_casimir_y S23).symm, (comm_casimir_z S23).symm,
          ← mul_assoc A.x S23.casimir, hAx_S23, mul_assoc,
          ← mul_assoc A.y S23.casimir, hAy_S23, mul_assoc,
          ← mul_assoc A.z S23.casimir, hAz_S23, mul_assoc]
    rw [hA2]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hdot_S23]
  have h2AC : (2 : ℂ) • A.dot C = S123.casimir - S12.casimir - S23.casimir + c0 • 1 := by
    rw [hS123_c, hS12_c, hS23_c]
    have hc : (3 * c0) • (1 : R) - (2 * c0) • 1 - (2 * c0) • 1 + c0 • 1 = 0 := by
      simp only [← sub_smul, ← add_smul]; have : 3 * c0 - 2 * c0 - 2 * c0 + c0 = 0 := by ring
      rw [this, zero_smul]
    calc (2 : ℂ) • A.dot C
        = ((3 * c0) • 1 - (2 * c0) • 1 - (2 * c0) • 1 + c0 • 1) + (2 : ℂ) • A.dot C := by
            rw [hc, zero_add]
      _ = _ := by abel
  have h2AB_AC : (2 : ℂ) • (A.dot B + A.dot C) = S123.casimir - S23.casimir - c0 • 1 := by
    rw [hS123_c, hS23_c, smul_add]
    have hc : (3 * c0) • (1 : R) - (2 * c0) • 1 - c0 • 1 = 0 := by
      simp only [← sub_smul]; have : 3 * c0 - 2 * c0 - c0 = 0 := by ring
      rw [this, zero_smul]
    calc (2 : ℂ) • A.dot B + (2 : ℂ) • A.dot C
        = ((3 * c0) • 1 - (2 * c0) • 1 - c0 • 1) + (2 : ℂ) • A.dot B + (2 : ℂ) • A.dot C := by
            rw [hc, zero_add]
      _ = _ := by abel
  have h2BC : (2 : ℂ) • (B.dot C + c0 • 1) = S23.casimir := by
    rw [hS23_c, smul_add, smul_smul]; abel
  have hLHS1 : (4 : ℂ) • (S23.casimir * A.dot C + A.dot C * S23.casimir) =
      (2 : ℂ) • (S23.casimir * ((2 : ℂ) • A.dot C) + ((2 : ℂ) • A.dot C) * S23.casimir) := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]; norm_num
  have hLHS2 : (8 : ℂ) • ((B.dot C + c0 • 1) * (A.dot B + A.dot C)) =
      (2 : ℂ) • (((2 : ℂ) • (B.dot C + c0 • 1)) * ((2 : ℂ) • (A.dot B + A.dot C))) := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]; norm_num
  rw [hLHS1, hLHS2, h2AC, h2AB_AC, h2BC]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    hS123_S23.symm]
  module

/-- Twin Racah identity obtained by swapping `A ↔ C` (`S12 ↔ S23`). -/
theorem racah_double_comm_symm {A B C : Su2Triple R} (hAB : Commutes A B) (hAC : Commutes A C)
    (hBC : Commutes B C) {c0 : ℂ} (hA2 : A.casimir = c0 • (1 : R))
    (hB2 : B.casimir = c0 • (1 : R)) (hC2 : C.casimir = c0 • (1 : R)) :
    let S12 := A.add B hAB
    let S23 := B.add C hBC
    let S123 := S12.add C (hAB.add_left hAC hBC)
    let K := S23.casimir * S12.casimir - S12.casimir * S23.casimir
    S12.casimir * K - K * S12.casimir =
    (6 * c0) • S12.casimir - (2 : ℂ) • (S12.casimir * S12.casimir) -
    (2 : ℂ) • (S23.casimir * S12.casimir + S12.casimir * S23.casimir) +
    (2 : ℂ) • (S123.casimir * S12.casimir) := by
  intro S12 S23 S123 K
  have h := racah_double_comm hBC.symm hAC.symm hAB.symm hC2 hB2 hA2
  have h1 : (C.add B hBC.symm).casimir = S23.casimir := by
    rw [hBC.symm.casimir_add, hBC.casimir_add, hBC.dot_comm]; abel
  have h2 : (B.add A hAB.symm).casimir = S12.casimir := by
    rw [hAB.symm.casimir_add, hAB.casimir_add, hAB.dot_comm]; abel
  have h3 : ((C.add B hBC.symm).add A (hBC.symm.add_left hAC.symm hAB.symm)).casimir = S123.casimir := by
    have hEq : (C.add B hBC.symm).add A (hBC.symm.add_left hAC.symm hAB.symm) = S123 := by
      cases A; cases B; cases C
      dsimp [S123, S12, add]; congr 1 <;> abel
    rw [hEq]
  simpa only [h1, h2, h3] using h

end Su2Triple

end PIQEC.Lower.ThreeCopy
