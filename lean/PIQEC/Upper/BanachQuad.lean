import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exact Rational Quadratic Banach Contraction Theorem

For a square quadratic system `F : (Fin m → ℝ) → (Fin m → ℝ)` with exact rational
symmetric bilinear coefficients `A : Fin m → Fin m → Fin m → ℚ` and right-hand side
`rhs : Fin m → ℚ`:
  `F(z)_i = (∑ a, ∑ b, A i a b * z a * z b) - rhs i`,
given an approximate root `z0 : Fin m → ℚ`, approximate inverse Jacobian `C : Fin m → Fin m → ℚ`,
and ball radius `r : ℚ` (`0 < r`), if the exact rational bounds `eta, delta, K2 : ℚ` satisfy:
  1. `∀ i, |∑ j, C i j * F_rat(z0)_j| ≤ eta`
  2. `∀ i, ∑ k, |(if i = k then 1 else 0) - ∑ j, C i j * J0 j k| ≤ delta`
  3. `∀ i, ∑ a, ∑ b, |∑ j, C i j * A j a b| ≤ K2`
  4. `eta + delta * r + K2 * r^2 ≤ r`
  5. `delta + 2 * K2 * r < 1`
then there exists a real root `z* : Fin m → ℝ` in `Metric.closedBall (fun i => (z0 i : ℝ)) (r : ℝ)`
such that `∀ i, F(z*)_i = 0`.

Uses Mathlib's `ContractingWith.exists_fixedPoint` on the complete metric space
`↑(Metric.closedBall z0 r)` with the standard `ℓ_∞` (`Pi`) norm.
-/

namespace PIQEC.Upper

section QuadraticBanach

variable {m : ℕ}

/-- Real quadratic map `F(z)_i = (∑ a, ∑ b, A i a b * z a * z b) - rhs i`. -/
def quadF (A : Fin m → Fin m → Fin m → ℚ) (rhs : Fin m → ℚ)
    (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  (∑ a : Fin m, ∑ b : Fin m, (A i a b : ℝ) * z a * z b) - (rhs i : ℝ)

/-- Exact rational evaluation of `F(z0)_i`. -/
def quadFRat (A : Fin m → Fin m → Fin m → ℚ) (rhs : Fin m → ℚ)
    (z0 : Fin m → ℚ) (i : Fin m) : ℚ :=
  (∑ a : Fin m, ∑ b : Fin m, A i a b * z0 a * z0 b) - rhs i

/-- Exact rational Jacobian `J0 j k = 2 * ∑ b, A j k b * z0 b` (for symmetric `A`). -/
def quadJ0Rat (A : Fin m → Fin m → Fin m → ℚ) (z0 : Fin m → ℚ) (j k : Fin m) : ℚ :=
  2 * ∑ b : Fin m, A j k b * z0 b

/-- Exact rational residual vector `CF0 i = ∑ j, C i j * F_rat(z0)_j`. -/
def quadCF0Rat (A : Fin m → Fin m → Fin m → ℚ) (rhs z0 : Fin m → ℚ)
    (C : Fin m → Fin m → ℚ) (i : Fin m) : ℚ :=
  ∑ j : Fin m, C i j * quadFRat A rhs z0 j

/-- Exact rational defect matrix `E i k = δ_{ik} - ∑ j, C i j * J0 j k`. -/
def quadERat (A : Fin m → Fin m → Fin m → ℚ) (z0 : Fin m → ℚ)
    (C : Fin m → Fin m → ℚ) (i k : Fin m) : ℚ :=
  (if i = k then 1 else 0) - ∑ j : Fin m, C i j * quadJ0Rat A z0 j k

/-- Exact rational bilinear tensor `M i a b = ∑ j, C i j * A j a b`. -/
def quadMRat (A : Fin m → Fin m → Fin m → ℚ)
    (C : Fin m → Fin m → ℚ) (i a b : Fin m) : ℚ :=
  ∑ j : Fin m, C i j * A j a b

/-- Exact degree-2 Taylor expansion of `quadF` around `z0`. -/
lemma quadF_taylor (A : Fin m → Fin m → Fin m → ℚ) (rhs z0 : Fin m → ℚ)
    (hAsym : ∀ j a b, A j a b = A j b a)
    (h : Fin m → ℝ) (j : Fin m) :
    quadF A rhs (fun a => (z0 a : ℝ) + h a) j =
      (quadFRat A rhs z0 j : ℝ) +
      (∑ k : Fin m, (quadJ0Rat A z0 j k : ℝ) * h k) +
      (∑ a : Fin m, ∑ b : Fin m, (A j a b : ℝ) * h a * h b) := by
  unfold quadF quadFRat quadJ0Rat
  push_cast
  have hexp :
      ∑ a : Fin m, ∑ b : Fin m, (A j a b : ℝ) * ((z0 a : ℝ) + h a) * ((z0 b : ℝ) + h b) =
        (∑ a : Fin m, ∑ b : Fin m, (A j a b : ℝ) * (z0 a : ℝ) * (z0 b : ℝ)) +
        (∑ a : Fin m, ∑ b : Fin m, (A j a b : ℝ) * (z0 a : ℝ) * h b) +
        (∑ a : Fin m, ∑ b : Fin m, (A j a b : ℝ) * h a * (z0 b : ℝ)) +
        (∑ a : Fin m, ∑ b : Fin m, (A j a b : ℝ) * h a * h b) := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  rw [hexp]
  have hsym_sum :
      (∑ a : Fin m, ∑ b : Fin m, (A j a b : ℝ) * (z0 a : ℝ) * h b) =
        ∑ a : Fin m, ∑ b : Fin m, (A j a b : ℝ) * h a * (z0 b : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
    rw [hAsym j a b]
    ring
  rw [hsym_sum]
  have hlin :
      (∑ k : Fin m, 2 * (∑ b : Fin m, (A j k b : ℝ) * (z0 b : ℝ)) * h k) =
        2 * ∑ a : Fin m, ∑ b : Fin m, (A j a b : ℝ) * h a * (z0 b : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  rw [hlin]
  ring

/-- The modified Newton operator `G(z) = z - C · F(z)`. -/
def newtonG (A : Fin m → Fin m → Fin m → ℚ) (rhs : Fin m → ℚ)
    (C : Fin m → Fin m → ℚ) (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  z i - ∑ j : Fin m, (C i j : ℝ) * quadF A rhs z j

/-- Exact displacement formula `G(z0 + h) - z0` in terms of `CF0, E, M`. -/
lemma newtonG_sub_z0 (A : Fin m → Fin m → Fin m → ℚ) (rhs z0 : Fin m → ℚ)
    (C : Fin m → Fin m → ℚ) (hAsym : ∀ j a b, A j a b = A j b a)
    (h : Fin m → ℝ) (i : Fin m) :
    newtonG A rhs C (fun a => (z0 a : ℝ) + h a) i - (z0 i : ℝ) =
      -(quadCF0Rat A rhs z0 C i : ℝ) +
      (∑ k : Fin m, (quadERat A z0 C i k : ℝ) * h k) -
      (∑ a : Fin m, ∑ b : Fin m, (quadMRat A C i a b : ℝ) * h a * h b) := by
  unfold newtonG quadCF0Rat quadERat quadMRat
  have ht : ∀ j, quadF A rhs (fun a => (z0 a : ℝ) + h a) j =
      (quadFRat A rhs z0 j : ℝ) +
      (∑ k : Fin m, (quadJ0Rat A z0 j k : ℝ) * h k) +
      (∑ a : Fin m, ∑ b : Fin m, (A j a b : ℝ) * h a * h b) :=
    quadF_taylor A rhs z0 hAsym h
  simp_rw [ht]
  push_cast
  have h1 :
      ∑ j : Fin m, (C i j : ℝ) *
          ((quadFRat A rhs z0 j : ℝ) +
           (∑ k : Fin m, (quadJ0Rat A z0 j k : ℝ) * h k) +
           (∑ a : Fin m, ∑ b : Fin m, (A j a b : ℝ) * h a * h b)) =
        (∑ j : Fin m, (C i j : ℝ) * (quadFRat A rhs z0 j : ℝ)) +
        (∑ k : Fin m, (∑ j : Fin m, (C i j : ℝ) * (quadJ0Rat A z0 j k : ℝ)) * h k) +
        (∑ a : Fin m, ∑ b : Fin m, (∑ j : Fin m, (C i j : ℝ) * (A j a b : ℝ)) * h a * h b) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      calc ∑ j : Fin m, (C i j : ℝ) * ∑ k : Fin m, (quadJ0Rat A z0 j k : ℝ) * h k
          = ∑ j : Fin m, ∑ k : Fin m, (C i j : ℝ) * ((quadJ0Rat A z0 j k : ℝ) * h k) := by
              refine Finset.sum_congr rfl (fun j _ => Finset.mul_sum _ _ _)
        _ = ∑ k : Fin m, ∑ j : Fin m, (C i j : ℝ) * (quadJ0Rat A z0 j k : ℝ) * h k := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by ring))
        _ = ∑ k : Fin m, (∑ j : Fin m, (C i j : ℝ) * (quadJ0Rat A z0 j k : ℝ)) * h k := by
              refine Finset.sum_congr rfl (fun k _ => (Finset.sum_mul _ _ _).symm)
    · calc ∑ j : Fin m, (C i j : ℝ) * ∑ a : Fin m, ∑ b : Fin m, (A j a b : ℝ) * h a * h b
          = ∑ j : Fin m, ∑ a : Fin m, ∑ b : Fin m, (C i j : ℝ) * (A j a b : ℝ) * h a * h b := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun b _ => by ring)
        _ = ∑ a : Fin m, ∑ j : Fin m, ∑ b : Fin m, (C i j : ℝ) * (A j a b : ℝ) * h a * h b :=
              Finset.sum_comm
        _ = ∑ a : Fin m, ∑ b : Fin m, ∑ j : Fin m, (C i j : ℝ) * (A j a b : ℝ) * h a * h b :=
              Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
        _ = ∑ a : Fin m, ∑ b : Fin m, (∑ j : Fin m, (C i j : ℝ) * (A j a b : ℝ)) * h a * h b := by
              refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
              simp only [Finset.sum_mul]
  rw [h1]
  have hE :
      ∑ k : Fin m, (((if i = k then (1 : ℚ) else 0) : ℚ) -
          ∑ j : Fin m, (C i j : ℝ) * (quadJ0Rat A z0 j k : ℝ)) * h k =
        h i - ∑ k : Fin m, (∑ j : Fin m, (C i j : ℝ) * (quadJ0Rat A z0 j k : ℝ)) * h k := by
    simp only [apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  rw [hE]
  ring

/-- Difference formula for `G(z0 + h₁) - G(z0 + h₂)`. -/
lemma newtonG_sub_newtonG (A : Fin m → Fin m → Fin m → ℚ) (rhs z0 : Fin m → ℚ)
    (C : Fin m → Fin m → ℚ) (hAsym : ∀ j a b, A j a b = A j b a)
    (h₁ h₂ : Fin m → ℝ) (i : Fin m) :
    newtonG A rhs C (fun a => (z0 a : ℝ) + h₁ a) i -
      newtonG A rhs C (fun a => (z0 a : ℝ) + h₂ a) i =
      (∑ k : Fin m, (quadERat A z0 C i k : ℝ) * (h₁ k - h₂ k)) -
      (∑ a : Fin m, ∑ b : Fin m,
        (quadMRat A C i a b : ℝ) * ((h₁ a - h₂ a) * h₁ b + h₂ a * (h₁ b - h₂ b))) := by
  have hd1 := newtonG_sub_z0 A rhs z0 C hAsym h₁ i
  have hd2 := newtonG_sub_z0 A rhs z0 C hAsym h₂ i
  have hdiff :
      newtonG A rhs C (fun a => (z0 a : ℝ) + h₁ a) i -
        newtonG A rhs C (fun a => (z0 a : ℝ) + h₂ a) i =
      (newtonG A rhs C (fun a => (z0 a : ℝ) + h₁ a) i - (z0 i : ℝ)) -
      (newtonG A rhs C (fun a => (z0 a : ℝ) + h₂ a) i - (z0 i : ℝ)) := by ring
  rw [hdiff, hd1, hd2]
  have hE :
      (∑ k : Fin m, (quadERat A z0 C i k : ℝ) * h₁ k) -
      (∑ k : Fin m, (quadERat A z0 C i k : ℝ) * h₂ k) =
        ∑ k : Fin m, (quadERat A z0 C i k : ℝ) * (h₁ k - h₂ k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hM :
      (∑ a : Fin m, ∑ b : Fin m, (quadMRat A C i a b : ℝ) * h₁ a * h₁ b) -
      (∑ a : Fin m, ∑ b : Fin m, (quadMRat A C i a b : ℝ) * h₂ a * h₂ b) =
        ∑ a : Fin m, ∑ b : Fin m,
          (quadMRat A C i a b : ℝ) * ((h₁ a - h₂ a) * h₁ b + h₂ a * (h₁ b - h₂ b)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  linarith

/-- If `‖I - C * J0‖_∞ < 1`, then `C` is injective as a linear map on `Fin m → ℝ`. -/
lemma matrix_injective_of_defect_lt_one (C J0 : Fin m → Fin m → ℚ) (delta : ℚ)
    (hE : ∀ i, (∑ k : Fin m, |(if i = k then (1 : ℚ) else 0) - ∑ j, C i j * J0 j k|) ≤ delta)
    (hdelta : delta < 1) :
    ∀ v : Fin m → ℝ, (∀ i, ∑ j : Fin m, (C i j : ℝ) * v j = 0) → ∀ i, v i = 0 := by
  let C_mat : Matrix (Fin m) (Fin m) ℝ := fun i j => (C i j : ℝ)
  let J_mat : Matrix (Fin m) (Fin m) ℝ := fun j k => (J0 j k : ℝ)
  have hCJ_inj : Function.Injective (Matrix.mulVec (C_mat * J_mat)) := by
    intro x y hxy
    by_cases hm : Nonempty (Fin m)
    · obtain ⟨i₀⟩ := hm
      have hdelta_nn : (0 : ℚ) ≤ delta :=
        le_trans (Finset.sum_nonneg (fun k _ => abs_nonneg _)) (hE i₀)
      have hzero : Matrix.mulVec (C_mat * J_mat) (x - y) = 0 := by
        rw [Matrix.mulVec_sub, hxy, sub_self]
      have hnorm : ‖x - y‖ ≤ (delta : ℝ) * ‖x - y‖ := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by exact_mod_cast hdelta_nn) (norm_nonneg _))]
        intro i
        have hzi : ∑ k : Fin m, (∑ j : Fin m, (C i j : ℝ) * (J0 j k : ℝ)) * (x k - y k) = 0 := by
          have h0 := congrFun hzero i
          simp only [Matrix.mulVec, dotProduct, C_mat, J_mat, Pi.sub_apply,
            Pi.zero_apply] at h0
          exact h0
        have hxi : x i - y i =
            ∑ k : Fin m, (((if i = k then (1 : ℚ) else 0) - ∑ j, C i j * J0 j k : ℚ) : ℝ) * (x k - y k) := by
          push_cast
          simp only [apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero, sub_mul,
            Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
          rw [hzi, sub_zero]
        rw [Pi.sub_apply, hxi, Real.norm_eq_abs]
        calc |∑ k : Fin m, (((if i = k then (1 : ℚ) else 0) - ∑ j, C i j * J0 j k : ℚ) : ℝ) * (x k - y k)|
            ≤ ∑ k : Fin m, |(((if i = k then (1 : ℚ) else 0) - ∑ j, C i j * J0 j k : ℚ) : ℝ) * (x k - y k)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : Fin m, |(((if i = k then (1 : ℚ) else 0) - ∑ j, C i j * J0 j k : ℚ) : ℝ)| * |x k - y k| := by
              refine Finset.sum_congr rfl (fun k _ => abs_mul _ _)
          _ ≤ ∑ k : Fin m, |(((if i = k then (1 : ℚ) else 0) - ∑ j, C i j * J0 j k : ℚ) : ℝ)| * ‖x - y‖ := by
              refine Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
              simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) k
          _ = (∑ k : Fin m, |(((if i = k then (1 : ℚ) else 0) - ∑ j, C i j * J0 j k : ℚ) : ℝ)|) * ‖x - y‖ := by
              rw [← Finset.sum_mul]
          _ ≤ (delta : ℝ) * ‖x - y‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              have hEi : ((∑ k : Fin m, |(if i = k then (1 : ℚ) else 0) - ∑ j, C i j * J0 j k| : ℚ) : ℝ) ≤ (delta : ℝ) := by
                exact_mod_cast hE i
              simpa [Rat.cast_sum, Rat.cast_abs] using hEi
      have hdeltaR : (delta : ℝ) < 1 := by exact_mod_cast hdelta
      have hnorm0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    · funext i
      exact (hm ⟨i⟩).elim
  have hCJ_surj : Function.Surjective (Matrix.mulVec (C_mat * J_mat)) :=
    (LinearMap.injective_iff_surjective (f := Matrix.mulVecLin (C_mat * J_mat))).mp hCJ_inj
  have hC_surj : Function.Surjective (Matrix.mulVec C_mat) := by
    intro b
    obtain ⟨x, hx⟩ := hCJ_surj b
    refine ⟨Matrix.mulVec J_mat x, ?_⟩
    simpa [Matrix.mulVec_mulVec] using hx
  have hC_inj : Function.Injective (Matrix.mulVec C_mat) :=
    (LinearMap.injective_iff_surjective (f := Matrix.mulVecLin C_mat)).mpr hC_surj
  intro v hv
  have hCv : Matrix.mulVec C_mat v = Matrix.mulVec C_mat 0 := by
    funext i
    simpa [Matrix.mulVec, dotProduct, C_mat] using hv i
  have hv0 : v = 0 := hC_inj hCv
  intro i
  rw [hv0]; rfl

/-- **Main Exact-Rational Quadratic Banach Contraction Theorem**.
Certifies the existence of an exact real root `z* ∈ closedBall z0 r` of `quadF A rhs z = 0`. -/
theorem exists_root_of_banach_cert
    (A : Fin m → Fin m → Fin m → ℚ) (rhs z0 : Fin m → ℚ) (C : Fin m → Fin m → ℚ)
    (r eta delta K2 : ℚ)
    (hAsym : ∀ j a b, A j a b = A j b a)
    (hr : 0 < r)
    (hCF0 : ∀ i, |quadCF0Rat A rhs z0 C i| ≤ eta)
    (hE : ∀ i, (∑ k : Fin m, |quadERat A z0 C i k|) ≤ delta)
    (hM : ∀ i, (∑ a : Fin m, ∑ b : Fin m, |quadMRat A C i a b|) ≤ K2)
    (hself : eta + delta * r + K2 * r ^ 2 ≤ r)
    (hcontr : delta + 2 * K2 * r < 1) :
    ∃ z : Fin m → ℝ,
      (∀ i, |z i - (z0 i : ℝ)| ≤ (r : ℝ)) ∧
      (∀ i, quadF A rhs z i = 0) := by
  by_cases hm : IsEmpty (Fin m)
  · refine ⟨fun i => (hm.false i).elim, fun i => (hm.false i).elim, fun i => (hm.false i).elim⟩
  have : Nonempty (Fin m) := not_isEmpty_iff.mp hm
  obtain ⟨i₀⟩ := ‹Nonempty (Fin m)›
  have hdelta_nn : (0 : ℚ) ≤ delta :=
    le_trans (Finset.sum_nonneg (fun k _ => abs_nonneg _)) (hE i₀)
  have hK2_nn : (0 : ℚ) ≤ K2 :=
    le_trans (Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => abs_nonneg _))) (hM i₀)
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hdelta_lt : delta < 1 := by nlinarith
  let z0R : Fin m → ℝ := fun i => (z0 i : ℝ)
  let s : Set (Fin m → ℝ) := Metric.closedBall z0R (r : ℝ)
  have : CompleteSpace s := Metric.isClosed_closedBall.completeSpace_coe
  have hself_map : ∀ z ∈ s, newtonG A rhs C z ∈ s := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    let h : Fin m → ℝ := fun a => z a - z0R a
    have hz_eq : z = fun a => (z0 a : ℝ) + h a := by
      funext a; simp [h, z0R]
    have hh_le : ∀ a, |h a| ≤ (r : ℝ) := by
      intro a
      calc |h a| = ‖(z - z0R) a‖ := by simp [h, Real.norm_eq_abs]
        _ ≤ ‖z - z0R‖ := norm_le_pi_norm (z - z0R) a
        _ ≤ (r : ℝ) := hz
    rw [pi_norm_le_iff_of_nonneg (le_of_lt hrR)]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, hz_eq, newtonG_sub_z0 A rhs z0 C hAsym h i]
    have h1 : |-(quadCF0Rat A rhs z0 C i : ℝ)| ≤ (eta : ℝ) := by
      rw [abs_neg]
      have := hCF0 i
      exact_mod_cast this
    have h2 : |∑ k : Fin m, (quadERat A z0 C i k : ℝ) * h k| ≤ (delta : ℝ) * (r : ℝ) := by
      calc |∑ k : Fin m, (quadERat A z0 C i k : ℝ) * h k|
          ≤ ∑ k : Fin m, |(quadERat A z0 C i k : ℝ) * h k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin m, |(quadERat A z0 C i k : ℝ)| * |h k| :=
            Finset.sum_congr rfl (fun k _ => abs_mul _ _)
        _ ≤ ∑ k : Fin m, |(quadERat A z0 C i k : ℝ)| * (r : ℝ) :=
            Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hh_le k) (abs_nonneg _))
        _ = (∑ k : Fin m, |(quadERat A z0 C i k : ℝ)|) * (r : ℝ) := (Finset.sum_mul _ _ _).symm
        _ ≤ (delta : ℝ) * (r : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hrR)
            have hEi : ((∑ k : Fin m, |quadERat A z0 C i k| : ℚ) : ℝ) ≤ (delta : ℝ) := by
              exact_mod_cast hE i
            simpa [Rat.cast_sum, Rat.cast_abs] using hEi
    have h3 : |∑ a : Fin m, ∑ b : Fin m, (quadMRat A C i a b : ℝ) * h a * h b| ≤
        (K2 : ℝ) * (r : ℝ) ^ 2 := by
      calc |∑ a : Fin m, ∑ b : Fin m, (quadMRat A C i a b : ℝ) * h a * h b|
          ≤ ∑ a : Fin m, |∑ b : Fin m, (quadMRat A C i a b : ℝ) * h a * h b| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin m, ∑ b : Fin m, |(quadMRat A C i a b : ℝ) * h a * h b| :=
            Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ a : Fin m, ∑ b : Fin m, |(quadMRat A C i a b : ℝ)| * (|h a| * |h b|) := by
            refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
            rw [abs_mul, abs_mul, mul_assoc]
        _ ≤ ∑ a : Fin m, ∑ b : Fin m, |(quadMRat A C i a b : ℝ)| * ((r : ℝ) ^ 2) := by
            refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [sq]
            exact mul_le_mul (hh_le a) (hh_le b) (abs_nonneg _) (le_of_lt hrR)
        _ = (∑ a : Fin m, ∑ b : Fin m, |(quadMRat A C i a b : ℝ)|) * (r : ℝ) ^ 2 := by
            simp only [← Finset.sum_mul]
        _ ≤ (K2 : ℝ) * (r : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hMi : ((∑ a : Fin m, ∑ b : Fin m, |quadMRat A C i a b| : ℚ) : ℝ) ≤ (K2 : ℝ) := by
              exact_mod_cast hM i
            simpa [Rat.cast_sum, Rat.cast_abs] using hMi
    have hselfR : (eta : ℝ) + (delta : ℝ) * (r : ℝ) + (K2 : ℝ) * (r : ℝ) ^ 2 ≤ (r : ℝ) := by
      exact_mod_cast hself
    calc |-(quadCF0Rat A rhs z0 C i : ℝ) +
          (∑ k : Fin m, (quadERat A z0 C i k : ℝ) * h k) -
          (∑ a : Fin m, ∑ b : Fin m, (quadMRat A C i a b : ℝ) * h a * h b)|
        ≤ |-(quadCF0Rat A rhs z0 C i : ℝ) +
           (∑ k : Fin m, (quadERat A z0 C i k : ℝ) * h k)| +
          |∑ a : Fin m, ∑ b : Fin m, (quadMRat A C i a b : ℝ) * h a * h b| := abs_sub _ _
      _ ≤ |-(quadCF0Rat A rhs z0 C i : ℝ)| +
          |∑ k : Fin m, (quadERat A z0 C i k : ℝ) * h k| +
          |∑ a : Fin m, ∑ b : Fin m, (quadMRat A C i a b : ℝ) * h a * h b| := by
            linarith [abs_add_le (-(quadCF0Rat A rhs z0 C i : ℝ))
              (∑ k : Fin m, (quadERat A z0 C i k : ℝ) * h k)]
      _ ≤ (r : ℝ) := by linarith
  let κ_val : ℝ := (delta : ℝ) + 2 * (K2 : ℝ) * (r : ℝ)
  have hκ_nn : 0 ≤ κ_val := by
    have hq : (0 : ℚ) ≤ delta + 2 * K2 * r := by nlinarith
    have hqR : (0 : ℝ) ≤ ((delta + 2 * K2 * r : ℚ) : ℝ) := by exact_mod_cast hq
    simpa [κ_val] using hqR
  have hκ_lt : κ_val < 1 := by
    have hqR : ((delta + 2 * K2 * r : ℚ) : ℝ) < 1 := by exact_mod_cast hcontr
    simpa [κ_val] using hqR
  let κ : NNReal := ⟨κ_val, hκ_nn⟩
  let Gsub : s → s := fun x => ⟨newtonG A rhs C x.1, hself_map x.1 x.2⟩
  have hcontract : ContractingWith κ Gsub := by
    refine ⟨by exact_mod_cast hκ_lt, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    show dist (newtonG A rhs C x.1) (newtonG A rhs C y.1) ≤ κ_val * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    let h₁ : Fin m → ℝ := fun a => x.1 a - z0R a
    let h₂ : Fin m → ℝ := fun a => y.1 a - z0R a
    have hx_eq : x.1 = fun a => (z0 a : ℝ) + h₁ a := by funext a; simp [h₁, z0R]
    have hy_eq : y.1 = fun a => (z0 a : ℝ) + h₂ a := by funext a; simp [h₂, z0R]
    have hh₁ : ∀ a, |h₁ a| ≤ (r : ℝ) := by
      intro a
      have hx : ‖x.1 - z0R‖ ≤ (r : ℝ) := by
        have h := Metric.mem_closedBall.mp x.2
        rwa [dist_eq_norm] at h
      exact le_trans (by simpa [h₁, Real.norm_eq_abs] using norm_le_pi_norm (x.1 - z0R) a) hx
    have hh₂ : ∀ a, |h₂ a| ≤ (r : ℝ) := by
      intro a
      have hy : ‖y.1 - z0R‖ ≤ (r : ℝ) := by
        have h := Metric.mem_closedBall.mp y.2
        rwa [dist_eq_norm] at h
      exact le_trans (by simpa [h₂, Real.norm_eq_abs] using norm_le_pi_norm (y.1 - z0R) a) hy
    have hdiff_le : ∀ a, |h₁ a - h₂ a| ≤ ‖x.1 - y.1‖ := by
      intro a
      have heq : h₁ a - h₂ a = (x.1 - y.1) a := by simp [h₁, h₂]
      rw [heq]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x.1 - y.1) a
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hκ_nn (norm_nonneg _))]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hstep :
        newtonG A rhs C x.1 i - newtonG A rhs C y.1 i =
          (∑ k : Fin m, (quadERat A z0 C i k : ℝ) * (h₁ k - h₂ k)) -
          (∑ a : Fin m, ∑ b : Fin m,
            (quadMRat A C i a b : ℝ) * ((h₁ a - h₂ a) * h₁ b + h₂ a * (h₁ b - h₂ b))) := by
      conv_lhs => rw [hx_eq, hy_eq]
      exact newtonG_sub_newtonG A rhs z0 C hAsym h₁ h₂ i
    rw [hstep]
    have hE_bound : |∑ k : Fin m, (quadERat A z0 C i k : ℝ) * (h₁ k - h₂ k)| ≤
        (delta : ℝ) * ‖x.1 - y.1‖ := by
      calc |∑ k : Fin m, (quadERat A z0 C i k : ℝ) * (h₁ k - h₂ k)|
          ≤ ∑ k : Fin m, |(quadERat A z0 C i k : ℝ) * (h₁ k - h₂ k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin m, |(quadERat A z0 C i k : ℝ)| * |h₁ k - h₂ k| :=
            Finset.sum_congr rfl (fun k _ => abs_mul _ _)
        _ ≤ ∑ k : Fin m, |(quadERat A z0 C i k : ℝ)| * ‖x.1 - y.1‖ :=
            Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hdiff_le k) (abs_nonneg _))
        _ = (∑ k : Fin m, |(quadERat A z0 C i k : ℝ)|) * ‖x.1 - y.1‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ (delta : ℝ) * ‖x.1 - y.1‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hEi : ((∑ k : Fin m, |quadERat A z0 C i k| : ℚ) : ℝ) ≤ (delta : ℝ) := by
              exact_mod_cast hE i
            simpa [Rat.cast_sum, Rat.cast_abs] using hEi
    have hM_bound :
        |∑ a : Fin m, ∑ b : Fin m,
          (quadMRat A C i a b : ℝ) * ((h₁ a - h₂ a) * h₁ b + h₂ a * (h₁ b - h₂ b))| ≤
          (2 * (K2 : ℝ) * (r : ℝ)) * ‖x.1 - y.1‖ := by
      calc |∑ a : Fin m, ∑ b : Fin m,
              (quadMRat A C i a b : ℝ) * ((h₁ a - h₂ a) * h₁ b + h₂ a * (h₁ b - h₂ b))|
          ≤ ∑ a : Fin m, |∑ b : Fin m,
              (quadMRat A C i a b : ℝ) * ((h₁ a - h₂ a) * h₁ b + h₂ a * (h₁ b - h₂ b))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin m, ∑ b : Fin m,
              |(quadMRat A C i a b : ℝ) * ((h₁ a - h₂ a) * h₁ b + h₂ a * (h₁ b - h₂ b))| :=
            Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ a : Fin m, ∑ b : Fin m,
              |(quadMRat A C i a b : ℝ)| * (2 * (r : ℝ) * ‖x.1 - y.1‖) := by
            refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have ha1 : |(h₁ a - h₂ a) * h₁ b| ≤ ‖x.1 - y.1‖ * (r : ℝ) := by
              rw [abs_mul]
              exact mul_le_mul (hdiff_le a) (hh₁ b) (abs_nonneg _) (norm_nonneg _)
            have ha2 : |h₂ a * (h₁ b - h₂ b)| ≤ (r : ℝ) * ‖x.1 - y.1‖ := by
              rw [abs_mul]
              exact mul_le_mul (hh₂ a) (hdiff_le b) (abs_nonneg _) (le_of_lt hrR)
            linarith [abs_add_le ((h₁ a - h₂ a) * h₁ b) (h₂ a * (h₁ b - h₂ b))]
        _ = (∑ a : Fin m, ∑ b : Fin m, |(quadMRat A C i a b : ℝ)|) * (2 * (r : ℝ) * ‖x.1 - y.1‖) := by
            simp only [← Finset.sum_mul]
        _ ≤ (K2 : ℝ) * (2 * (r : ℝ) * ‖x.1 - y.1‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (norm_nonneg _))
            have hMi : ((∑ a : Fin m, ∑ b : Fin m, |quadMRat A C i a b| : ℚ) : ℝ) ≤ (K2 : ℝ) := by
              exact_mod_cast hM i
            simpa [Rat.cast_sum, Rat.cast_abs] using hMi
        _ = (2 * (K2 : ℝ) * (r : ℝ)) * ‖x.1 - y.1‖ := by ring
    calc |(∑ k : Fin m, (quadERat A z0 C i k : ℝ) * (h₁ k - h₂ k)) -
          (∑ a : Fin m, ∑ b : Fin m,
            (quadMRat A C i a b : ℝ) * ((h₁ a - h₂ a) * h₁ b + h₂ a * (h₁ b - h₂ b)))|
        ≤ |∑ k : Fin m, (quadERat A z0 C i k : ℝ) * (h₁ k - h₂ k)| +
          |∑ a : Fin m, ∑ b : Fin m,
            (quadMRat A C i a b : ℝ) * ((h₁ a - h₂ a) * h₁ b + h₂ a * (h₁ b - h₂ b))| :=
          abs_sub _ _
      _ ≤ κ_val * ‖x.1 - y.1‖ := by dsimp [κ_val]; linarith
  have hz0_mem : z0R ∈ s := Metric.mem_closedBall_self (le_of_lt hrR)
  obtain ⟨zstar, hfix, _, _⟩ := hcontract.exists_fixedPoint ⟨z0R, hz0_mem⟩ (edist_ne_top _ _)
  have hGfix : newtonG A rhs C zstar.1 = zstar.1 := congrArg Subtype.val hfix
  have hCFzero : ∀ i, ∑ j : Fin m, (C i j : ℝ) * quadF A rhs zstar.1 j = 0 := by
    intro i
    have hi := congrFun hGfix i
    unfold newtonG at hi
    linarith
  have hFzero : ∀ i, quadF A rhs zstar.1 i = 0 :=
    matrix_injective_of_defect_lt_one C (quadJ0Rat A z0) delta hE hdelta_lt
      (quadF A rhs zstar.1) hCFzero
  refine ⟨zstar.1, ?_, hFzero⟩
  intro i
  have hball : ‖zstar.1 - z0R‖ ≤ (r : ℝ) := by
    have h := Metric.mem_closedBall.mp zstar.2
    rwa [dist_eq_norm] at h
  simpa [z0R, Real.norm_eq_abs] using le_trans (norm_le_pi_norm (zstar.1 - z0R) i) hball

end QuadraticBanach

end PIQEC.Upper
