import PIQEC.Lower.ScalarLPCheck

/-!
# Exact Rational `LDL^T` Positive-Semidefiniteness Certificate Soundness (Milestone 3 Foundation)

Proves that any rational matrix `M : Matrix (Fin m) (Fin m) ℚ` admitting an exact rational
factorization `M = L * diag(D) * L^T` with `D k ≥ 0` (checked in pure `ℤ` with zero `Rat.gcd`
and zero `native_decide`) is positive semidefinite over `ℂ`, and satisfies
`Re(Tr(M * (Bᴴ * B))) ≥ 0` for every complex matrix `B`.

This forms the verified conic-duality core for Milestone 3 (`n = 33, 34` 3-copy `SU(2)` + PPT
rational `LDL^T` certificates, and plug-in ready for `n = 35, 36`).
-/

namespace PIQEC.Lower.ThreeCopy

open Matrix

/-- If `M i j = ∑ k, L i k * D k * L j k` with `D k ≥ 0` in `ℚ`, then `M` is positive
semidefinite over `ℂ`: `0 ≤ Re(xᴴ M x)` and `Im(xᴴ M x) = 0` for every `x : Fin m → ℂ`. -/
theorem quadForm_nonneg_of_ldlt {m : ℕ}
    (M L : Matrix (Fin m) (Fin m) ℚ) (D : Fin m → ℚ)
    (hD : ∀ k : Fin m, 0 ≤ D k)
    (hfac : ∀ i j : Fin m, M i j = ∑ k : Fin m, L i k * D k * L j k)
    (x : Fin m → ℂ) :
    0 ≤ (∑ i : Fin m, ∑ j : Fin m, star (x i) * ((M i j : ℚ) : ℂ) * x j).re ∧
    (∑ i : Fin m, ∑ j : Fin m, star (x i) * ((M i j : ℚ) : ℂ) * x j).im = 0 := by
  let y (k : Fin m) : ℂ := ∑ j : Fin m, ((L j k : ℚ) : ℂ) * x j
  have hexp :
      (∑ i : Fin m, ∑ j : Fin m, star (x i) * ((M i j : ℚ) : ℂ) * x j) =
      ∑ k : Fin m, ((D k : ℚ) : ℂ) * ((Complex.normSq (y k) : ℝ) : ℂ) := by
    have hM : ∀ i j : Fin m, ((M i j : ℚ) : ℂ) =
        ∑ k : Fin m, ((L i k : ℚ) : ℂ) * ((D k : ℚ) : ℂ) * ((L j k : ℚ) : ℂ) := by
      intro i j
      rw [hfac i j]
      simp [map_sum]
    simp_rw [hM, Finset.mul_sum, Finset.sum_mul]
    calc ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
            star (x i) * (((L i k : ℚ) : ℂ) * ((D k : ℚ) : ℂ) * ((L j k : ℚ) : ℂ)) * x j
        = ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m,
            star (x i) * (((L i k : ℚ) : ℂ) * ((D k : ℚ) : ℂ) * ((L j k : ℚ) : ℂ)) * x j :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m,
            star (x i) * (((L i k : ℚ) : ℂ) * ((D k : ℚ) : ℂ) * ((L j k : ℚ) : ℂ)) * x j :=
            Finset.sum_comm
      _ = ∑ k : Fin m, ((D k : ℚ) : ℂ) * ((Complex.normSq (y k) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            have hstar_y : star (y k) = ∑ i : Fin m, ((L i k : ℚ) : ℂ) * star (x i) := by
              dsimp only [y]
              simp only [star_sum, star_mul', Complex.star_def]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              have hq : starRingEnd ℂ ((L i k : ℚ) : ℂ) = ((L i k : ℚ) : ℂ) := by
                have : ((L i k : ℚ) : ℂ) = (((L i k : ℝ) : ℂ)) := by simp
                rw [this, Complex.conj_ofReal]
              rw [hq, mul_comm]
            have hnsq : ((Complex.normSq (y k) : ℝ) : ℂ) = star (y k) * y k := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj]
            rw [hnsq, hstar_y]
            dsimp only [y]
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hexp]
  have hre_sum : ∀ f : Fin m → ℂ, (∑ k : Fin m, f k).re = ∑ k : Fin m, (f k).re :=
    fun f => map_sum Complex.reAddGroupHom f Finset.univ
  have him_sum : ∀ f : Fin m → ℂ, (∑ k : Fin m, f k).im = ∑ k : Fin m, (f k).im :=
    fun f => map_sum Complex.imAddGroupHom f Finset.univ
  have hcastD : ∀ k : Fin m, ((D k : ℚ) : ℂ) = (((D k : ℝ) : ℂ)) := fun k => by simp
  constructor
  · rw [hre_sum]
    refine Finset.sum_nonneg (fun k _ => ?_)
    rw [hcastD k, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (by exact_mod_cast hD k) (Complex.normSq_nonneg _)
  · rw [him_sum]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hcastD k, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- Trace inner product of an `LDL^T`-certified rational PSD matrix with any Gram matrix `Bᴴ * B`
has nonnegative real part and zero imaginary part. -/
theorem trace_mul_gram_nonneg_of_ldlt {m r : ℕ}
    (M L : Matrix (Fin m) (Fin m) ℚ) (D : Fin m → ℚ)
    (hD : ∀ k : Fin m, 0 ≤ D k)
    (hfac : ∀ i j : Fin m, M i j = ∑ k : Fin m, L i k * D k * L j k)
    (B : Matrix (Fin r) (Fin m) ℂ) :
    let MC : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => ((M i j : ℚ) : ℂ)
    0 ≤ (Matrix.trace (MC * (Bᴴ * B))).re ∧ (Matrix.trace (MC * (Bᴴ * B))).im = 0 := by
  intro MC
  have htr : Matrix.trace (MC * (Bᴴ * B)) =
      ∑ a : Fin r, ∑ i : Fin m, ∑ j : Fin m, star (B a i) * ((M i j : ℚ) : ℂ) * B a j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, MC,
      Matrix.of_apply]
    have hstep1 :
        (∑ j : Fin m, ∑ i : Fin m, ((M j i : ℚ) : ℂ) * ∑ a : Fin r, star (B a i) * B a j) =
        ∑ j : Fin m, ∑ i : Fin m, ∑ a : Fin r, ((M j i : ℚ) : ℂ) * (star (B a i) * B a j) :=
      Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _))
    rw [hstep1]
    calc ∑ j : Fin m, ∑ i : Fin m, ∑ a : Fin r, ((M j i : ℚ) : ℂ) * (star (B a i) * B a j)
        = ∑ j : Fin m, ∑ a : Fin r, ∑ i : Fin m, ((M j i : ℚ) : ℂ) * (star (B a i) * B a j) :=
            Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
      _ = ∑ a : Fin r, ∑ j : Fin m, ∑ i : Fin m, ((M j i : ℚ) : ℂ) * (star (B a i) * B a j) :=
            Finset.sum_comm
      _ = ∑ a : Fin r, ∑ i : Fin m, ∑ j : Fin m, star (B a i) * ((M i j : ℚ) : ℂ) * B a j := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            have hsym : M j i = M i j := by
              rw [hfac j i, hfac i j]
              exact Finset.sum_congr rfl (fun k _ => by ring)
            rw [hsym]; ring
  rw [htr]
  have hre_sum : ∀ f : Fin r → ℂ, (∑ a : Fin r, f a).re = ∑ a : Fin r, (f a).re :=
    fun f => map_sum Complex.reAddGroupHom f Finset.univ
  have him_sum : ∀ f : Fin r → ℂ, (∑ a : Fin r, f a).im = ∑ a : Fin r, (f a).im :=
    fun f => map_sum Complex.imAddGroupHom f Finset.univ
  have hterm : ∀ a : Fin r,
      0 ≤ (∑ i : Fin m, ∑ j : Fin m, star (B a i) * ((M i j : ℚ) : ℂ) * B a j).re ∧
      (∑ i : Fin m, ∑ j : Fin m, star (B a i) * ((M i j : ℚ) : ℂ) * B a j).im = 0 :=
    fun a => quadForm_nonneg_of_ldlt M L D hD hfac (fun i => B a i)
  constructor
  · rw [hre_sum]
    exact Finset.sum_nonneg (fun a _ => (hterm a).1)
  · rw [him_sum]
    exact Finset.sum_eq_zero (fun a _ => (hterm a).2)

/-- Pure-`ℤ` denominator-cleared `LDL^T` certificate wrapper (for fast kernel `decide` with zero `Rat.gcd`). -/
theorem ldlt_rat_of_int_cert {m : ℕ}
    (DM DL DD : ℤ) (MZ LZ : Matrix (Fin m) (Fin m) ℤ) (DZ : Fin m → ℤ)
    (hDM : 0 < DM) (hDL : 0 < DL) (hDD : 0 < DD)
    (hDZ : ∀ k : Fin m, 0 ≤ DZ k)
    (hfacZ : ∀ i j : Fin m,
      MZ i j * (DL * DL * DD) = DM * sumFinZ m (fun k => LZ i k * DZ k * LZ j k)) :
    let M : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => (MZ i j : ℚ) / (DM : ℚ)
    let L : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => (LZ i j : ℚ) / (DL : ℚ)
    let D : Fin m → ℚ := fun k => (DZ k : ℚ) / (DD : ℚ)
    (∀ k : Fin m, 0 ≤ D k) ∧ (∀ i j : Fin m, M i j = ∑ k : Fin m, L i k * D k * L j k) := by
  intro M L D
  have hDMq : (0 : ℚ) < (DM : ℚ) := by exact_mod_cast hDM
  have hDLq : (0 : ℚ) < (DL : ℚ) := by exact_mod_cast hDL
  have hDDq : (0 : ℚ) < (DD : ℚ) := by exact_mod_cast hDD
  have hDMne : (DM : ℚ) ≠ 0 := hDMq.ne'
  have hDLne : (DL : ℚ) ≠ 0 := hDLq.ne'
  have hDDne : (DD : ℚ) ≠ 0 := hDDq.ne'
  refine ⟨fun k => div_nonneg (by exact_mod_cast hDZ k) (le_of_lt hDDq), fun i j => ?_⟩
  dsimp only [M, L, D, Matrix.of_apply]
  have hsum : (∑ k : Fin m, ((LZ i k : ℚ) / (DL : ℚ)) * ((DZ k : ℚ) / (DD : ℚ)) * ((LZ j k : ℚ) / (DL : ℚ))) =
      ((∑ k : Fin m, LZ i k * DZ k * LZ j k : ℤ) : ℚ) / ((DL : ℚ) * (DL : ℚ) * (DD : ℚ)) := by
    have hterm : ∀ k : Fin m,
        ((LZ i k : ℚ) / (DL : ℚ)) * ((DZ k : ℚ) / (DD : ℚ)) * ((LZ j k : ℚ) / (DL : ℚ)) =
        ((LZ i k * DZ k * LZ j k : ℤ) : ℚ) * ((DL : ℚ) * (DL : ℚ) * (DD : ℚ))⁻¹ := by
      intro k; push_cast; field_simp [hDLne, hDDne]
    simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv, Int.cast_sum]
  rw [hsum, div_eq_div_iff hDMne (mul_ne_zero (mul_ne_zero hDLne hDLne) hDDne)]
  have hz := hfacZ i j
  rw [sumFinZ_eq] at hz
  have hq : ((MZ i j * (DL * DL * DD) : ℤ) : ℚ) =
      ((DM * ∑ k : Fin m, LZ i k * DZ k * LZ j k : ℤ) : ℚ) := by exact_mod_cast hz
  push_cast at hq ⊢
  linarith

/-- Symmetric diagonally dominant rational matrix `R` (`R i i ≥ ∑_{j ≠ i} |R i j|`) is PSD over `ℂ`.
Together with `quadForm_nonneg_of_ldlt`, this enables verifying any `17×17` or `18×18` strict-PD
certificate block via compact 40-bit dyadic `L, D` plus diagonally dominant remainder `R = M - L D L^T`
in `< 2s` per block in the Lean 4 kernel (`decide`, zero `native_decide`). -/
theorem quadForm_nonneg_of_diagDom {m : ℕ}
    (R : Matrix (Fin m) (Fin m) ℚ)
    (hsym : ∀ i j : Fin m, R i j = R j i)
    (hdom : ∀ i : Fin m, (∑ j : Fin m, if j = i then (0 : ℚ) else |R i j|) ≤ R i i)
    (x : Fin m → ℂ) :
    0 ≤ (∑ i : Fin m, ∑ j : Fin m, star (x i) * ((R i j : ℚ) : ℂ) * x j).re ∧
    (∑ i : Fin m, ∑ j : Fin m, star (x i) * ((R i j : ℚ) : ℂ) * x j).im = 0 := by
  have hre_sum : ∀ f : Fin m → ℂ, (∑ i : Fin m, f i).re = ∑ i : Fin m, (f i).re :=
    fun f => map_sum Complex.reAddGroupHom f Finset.univ
  have him_sum : ∀ f : Fin m → ℂ, (∑ i : Fin m, f i).im = ∑ i : Fin m, (f i).im :=
    fun f => map_sum Complex.imAddGroupHom f Finset.univ
  have hcast : ∀ q : ℚ, ((q : ℚ) : ℂ) = (((q : ℝ) : ℂ)) := fun _ => by simp
  have hterm_re : ∀ i j : Fin m,
      (star (x i) * ((R i j : ℚ) : ℂ) * x j).re =
        (R i j : ℝ) * ((x i).re * (x j).re + (x i).im * (x j).im) := by
    intro i j
    rw [hcast]
    simp [Complex.mul_re, Complex.mul_im, Complex.star_def]; ring
  have hterm_im : ∀ i j : Fin m,
      (star (x i) * ((R i j : ℚ) : ℂ) * x j).im =
        (R i j : ℝ) * ((x i).re * (x j).im - (x i).im * (x j).re) := by
    intro i j
    rw [hcast]
    simp [Complex.mul_re, Complex.mul_im, Complex.star_def]; ring
  constructor
  · rw [hre_sum]
    simp_rw [hre_sum, hterm_re]
    -- Use 2 * (R i j * (a_i a_j + b_i b_j)) ≥ -|R i j| * (a_i^2 + b_i^2 + a_j^2 + b_j^2)
    have hpair : ∀ i j : Fin m, i ≠ j →
        -((|R i j| : ℝ) * (Complex.normSq (x i) + Complex.normSq (x j))) / 2 ≤
          (R i j : ℝ) * ((x i).re * (x j).re + (x i).im * (x j).im) := by
      intro i j _
      have h1 : -(|(R i j : ℝ)| * ((x i).re ^ 2 + (x j).re ^ 2)) / 2 ≤
          (R i j : ℝ) * ((x i).re * (x j).re) := by
        have hsq : 0 ≤ ((x i).re - (x j).re) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ ((x i).re + (x j).re) ^ 2 := sq_nonneg _
        rcases le_or_gt 0 (R i j : ℝ) with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_neg h]; nlinarith
      have h2 : -(|(R i j : ℝ)| * ((x i).im ^ 2 + (x j).im ^ 2)) / 2 ≤
          (R i j : ℝ) * ((x i).im * (x j).im) := by
        have hsq : 0 ≤ ((x i).im - (x j).im) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ ((x i).im + (x j).im) ^ 2 := sq_nonneg _
        rcases le_or_gt 0 (R i j : ℝ) with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_neg h]; nlinarith
      simp only [Complex.normSq_apply]
      nlinarith
    have hlb :
        (∑ i : Fin m, ((R i i : ℝ) - ∑ j : Fin m, if j = i then (0 : ℝ) else |(R i j : ℝ)|) *
          Complex.normSq (x i)) ≤
        ∑ i : Fin m, ∑ j : Fin m, (R i j : ℝ) * ((x i).re * (x j).re + (x i).im * (x j).im) := by
      have hsplit :
          (∑ i : Fin m, ∑ j : Fin m, (R i j : ℝ) * ((x i).re * (x j).re + (x i).im * (x j).im)) =
          (∑ i : Fin m, (R i i : ℝ) * Complex.normSq (x i)) +
          ∑ i : Fin m, ∑ j : Fin m,
            if j = i then (0 : ℝ) else (R i j : ℝ) * ((x i).re * (x j).re + (x i).im * (x j).im) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hi : (R i i : ℝ) * Complex.normSq (x i) =
            ∑ j : Fin m, if j = i then (R i j : ℝ) * ((x i).re * (x j).re + (x i).im * (x j).im) else 0 := by
          rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
          simp only [Complex.normSq_apply]
        rw [hi, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => by by_cases hj : j = i <;> simp [hj])
      have hoff_lb :
          -(∑ i : Fin m, (∑ j : Fin m, if j = i then (0 : ℝ) else |(R i j : ℝ)|) * Complex.normSq (x i)) ≤
          ∑ i : Fin m, ∑ j : Fin m,
            if j = i then (0 : ℝ) else (R i j : ℝ) * ((x i).re * (x j).re + (x i).im * (x j).im) := by
        have hstep1 :
            (∑ i : Fin m, ∑ j : Fin m,
              if j = i then (0 : ℝ) else -(|(R i j : ℝ)| * (Complex.normSq (x i) + Complex.normSq (x j))) / 2) ≤
            ∑ i : Fin m, ∑ j : Fin m,
              if j = i then (0 : ℝ) else (R i j : ℝ) * ((x i).re * (x j).re + (x i).im * (x j).im) := by
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
          by_cases hj : j = i
          · simp [hj]
          · simp only [hj, ↓reduceIte]; exact hpair i j (Ne.symm hj)
        have hstep2 :
            (∑ i : Fin m, ∑ j : Fin m,
              if j = i then (0 : ℝ) else -(|(R i j : ℝ)| * (Complex.normSq (x i) + Complex.normSq (x j))) / 2) =
            -(∑ i : Fin m, (∑ j : Fin m, if j = i then (0 : ℝ) else |(R i j : ℝ)|) * Complex.normSq (x i)) := by
          have h1 :
              (∑ i : Fin m, ∑ j : Fin m,
                if j = i then (0 : ℝ) else -(|(R i j : ℝ)| * (Complex.normSq (x i) + Complex.normSq (x j))) / 2) =
              (∑ i : Fin m, ∑ j : Fin m, if j = i then (0 : ℝ) else -|(R i j : ℝ)| * Complex.normSq (x i) / 2) +
              (∑ i : Fin m, ∑ j : Fin m, if j = i then (0 : ℝ) else -|(R i j : ℝ)| * Complex.normSq (x j) / 2) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j _ => by
            by_cases hj : j = i
            · simp [hj]
            · simp only [hj, ↓reduceIte]; ring)
          have h2 :
              (∑ i : Fin m, ∑ j : Fin m, if j = i then (0 : ℝ) else -|(R i j : ℝ)| * Complex.normSq (x j) / 2) =
              ∑ i : Fin m, ∑ j : Fin m, if j = i then (0 : ℝ) else -|(R i j : ℝ)| * Complex.normSq (x i) / 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            by_cases hj : i = j
            · subst hj; simp
            · have hj' : j ≠ i := Ne.symm hj
              simp only [hj, hj', ↓reduceIte, hsym j i]
          rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun j _ => by
            by_cases hj : j = i
            · simp [hj]
            · simp only [hj, ↓reduceIte]; ring)
        linarith
      rw [hsplit]
      have hrearr :
          (∑ i : Fin m, ((R i i : ℝ) - ∑ j : Fin m, if j = i then (0 : ℝ) else |(R i j : ℝ)|) * Complex.normSq (x i)) =
          (∑ i : Fin m, (R i i : ℝ) * Complex.normSq (x i)) -
          ∑ i : Fin m, (∑ j : Fin m, if j = i then (0 : ℝ) else |(R i j : ℝ)|) * Complex.normSq (x i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      linarith
    have hnn : 0 ≤ ∑ i : Fin m, ((R i i : ℝ) - ∑ j : Fin m, if j = i then (0 : ℝ) else |(R i j : ℝ)|) *
        Complex.normSq (x i) := by
      refine Finset.sum_nonneg (fun i _ => mul_nonneg ?_ (Complex.normSq_nonneg _))
      have hdomR : ((∑ j : Fin m, if j = i then (0 : ℚ) else |R i j| : ℚ) : ℝ) ≤ (R i i : ℝ) := by
        exact_mod_cast hdom i
      have hcast_sum : ((∑ j : Fin m, if j = i then (0 : ℚ) else |R i j| : ℚ) : ℝ) =
          ∑ j : Fin m, if j = i then (0 : ℝ) else |(R i j : ℝ)| := by
        have hsum_cast : ∀ (s : Finset (Fin m)) (f : Fin m → ℚ),
            ((∑ j ∈ s, f j : ℚ) : ℝ) = ∑ j ∈ s, (f j : ℝ) := by
          intro s f
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s _ ih => simp [Finset.sum_cons, ih]
        rw [hsum_cast]
        refine Finset.sum_congr rfl (fun j _ => by by_cases hj : j = i <;> simp [hj])
      linarith
    linarith
  · rw [him_sum]
    simp_rw [him_sum, hterm_im]
    have hanti :
        (∑ i : Fin m, ∑ j : Fin m, (R i j : ℝ) * ((x i).re * (x j).im - (x i).im * (x j).re)) =
        -(∑ i : Fin m, ∑ j : Fin m, (R i j : ℝ) * ((x i).re * (x j).im - (x i).im * (x j).re)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => by rw [hsym j i]; ring)
    linarith

end PIQEC.Lower.ThreeCopy
