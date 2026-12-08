import PIQEC.Lower.ThreeCopy.DualPieces

/-!
# Complete 3-Copy `SU(2)` + PPT Soundness Bridge

Connects `IsAdmissiblePICode n t` (from `PIQEC/Defs.lean`) directly to a finite rational
3-copy `SU(2)` + PPT dual infeasibility certificate (`no_pi_code_of_three_copy_cert`).
-/

namespace PIQEC.Lower.ThreeCopy

open Matrix PIQEC.Lower

/-- Exact Eq. (21) dual accumulator `C_Z` matching `verify_exact_ldlt_independent.py` (with `K = 2`). -/
def dualCZ (n : ℕ) (y0 : ℚ) (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ)
    (Rp : Fin (3 * n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ)
    (W_eq13 : Fin (n + 1) → Fin (n + 1) → Fin (3 * n + 1) → ℚ)
    (F_mat M_mat : Fin (n + 1) → Fin (n + 1) → ℚ)
    (lam : Fin (3 * (n + 1)) → ℚ)
    (U_ppt : Fin (n + 1) → Fin (n + 1) → Fin (3 * n + 1) → ℚ)
    (J2 : Fin (3 * n + 1)) (a b : Fin (n + 1)) : ℚ :=
  let mu_A : Fin (n + 1) → ℚ := fun k =>
    -lam ⟨k.1, by omega⟩ +
    lam ⟨(n + 1) + k.1, by omega⟩ / 2 -
    ∑ l : Fin (n + 1), lam ⟨(n + 1) + l.1, by omega⟩ * M_mat l k -
    ∑ l : Fin (n + 1), lam ⟨2 * (n + 1) + l.1, by omega⟩ * M_mat l k *
      (if k.1 % 2 = 0 then 1 else -1)
  let mza (c : Fin (n + 1)) : ℚ := (∑ l : Fin (n + 1), mu_A l * F_mat l c) / 2
  -- Trace + scalar terms (diagonal in `a = b`):
  (if a = b ∧ IsValidPair3 n J2.1 a.1 then
    (y0 + mza a) * ((J2.1 + 1 : ℕ) : ℚ) * d J2 a else 0) +
  -- Eq. (13) term (`C_Z[J2][b][k] += W_eq13[a][b][J2] * Rp[J2][a][k]`, `C_Z[J2][b][a] -= W_eq13[a][b][J2] / 2`):
  -- Here our row is `a`, col is `b`, so `b` in Eq. (21) is `a` and `k` is `b`:
  (∑ c : Fin (n + 1), W_eq13 c a J2 * Rp J2 c b) - W_eq13 b a J2 / 2 -
  -- PPT pullback (`-U_full J2 a b` where `U_full J2 a b = U_ppt a b J2` for `a ≤ b` else `U_ppt b a J2`):
  (if a.1 ≤ b.1 then U_ppt a b J2 else U_ppt b a J2)

/-- Piece 5A: Trace sum `∑_{J2, a} (J2 + 1) * d J2 a * Z_J J2 a a = 8`. -/
private lemma trace_piece_eq_eight {n : ℕ}
    (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ)
    (hd_pos : ∀ J2 a, IsValidPair3 n J2.1 a.1 → 0 < d J2 a)
    (P3 : Matrix (Idx3 n) (Idx3 n) ℂ) (hP3_tr : P3.trace = 8) :
    (∑ J2 : Fin (3 * n + 1), ∑ a : Fin (n + 1),
      if IsValidPair3 n J2.1 a.1 then ((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) * momentZ n d P3 J2 a a else 0) = 8 := by
  have hterm : ∀ J2 a, (if IsValidPair3 n J2.1 a.1 then ((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) * momentZ n d P3 J2 a a else 0) =
      (P3 * proj3Opt n J2.1 a.1).trace.re := by
    intro J2 a
    by_cases hv : IsValidPair3 n J2.1 a.1
    · rw [if_pos hv]; dsimp only [momentZ]; rw [if_pos ⟨hv, hv⟩, E3_diag]
      have hda : (0 : ℝ) < (d J2 a : ℝ) := by exact_mod_cast hd_pos J2 a hv
      have hden : ((((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 a : ℝ)) : ℝ) : ℂ))) =
          ((((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) : ℝ) : ℂ) := by
        rw [Real.sqrt_mul_self hda.le]; push_cast; rfl
      rw [hden, Complex.div_ofReal_re]
      have hne : ((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) ≠ 0 := mul_ne_zero (by positivity) hda.ne'
      field_simp [hne]
    · rw [if_neg hv, proj3Opt_eq_zero_of_not_valid hv, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  simp_rw [hterm, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, sum_proj3Opt, Matrix.mul_one, hP3_tr]
  norm_num

/-- Piece 5B + 5C: Scalar marginal and enumerator inequalities `≤ 0`. -/
private lemma scalar_piece_nonpos {n t : ℕ} (code : IsAdmissiblePICode n t)
    (v : Fin 2 → Fin (n + 1) → ℂ) (hv : ∀ a : Fin 2, dickeEmbed (v a) = code.c a)
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hP_def : P = Matrix.of (fun i j => v 0 i * star (v 0 j) + v 1 i * star (v 1 j)))
    (hP_tr : P.trace = 2)
    (P3 : Matrix (Idx3 n) (Idx3 n) ℂ) (hP3_def : P3 = kron2 (kron P P) P)
    (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ)
    (hd_pos : ∀ J2 a, IsValidPair3 n J2.1 a.1 → 0 < d J2 a)
    (F_mat M_mat : Fin (n + 1) → Fin (n + 1) → ℚ)
    (hFsum : ∀ a : Fin (n + 1), (∑ l : Fin (n + 1), F_mat l a) = if (n - a.1) % 2 = 0 then 1 else -1)
    (hFeig : ∀ l b : Fin (n + 1),
      (∑ a : Fin (n + 1), F_mat l a * tridiagL n b a) = ((l.1 * (l.1 + 1) : ℕ) : ℚ) * F_mat l b)
    (hMdef : ∀ l a : Fin (n + 1), M_mat l a = (if l.1 % 2 = 0 then 1 else -1) * F_mat l a)
    (hMsq : ∀ l a : Fin (n + 1), (∑ k : Fin (n + 1), M_mat l k * M_mat k a) = if l = a then 1 else 0)
    (hMF : ∀ l a : Fin (n + 1),
      (∑ k : Fin (n + 1), M_mat l k * F_mat k a) = F_mat l a * (if (n - a.1) % 2 = 0 then 1 else -1))
    (lam : Fin (3 * (n + 1)) → ℚ) (hlam_nn : ∀ i, 0 ≤ lam i) :
    let mu_A : Fin (n + 1) → ℚ := fun k =>
      -lam ⟨k.1, by omega⟩ +
      lam ⟨(n + 1) + k.1, by omega⟩ / 2 -
      ∑ l : Fin (n + 1), lam ⟨(n + 1) + l.1, by omega⟩ * M_mat l k -
      ∑ l : Fin (n + 1), lam ⟨2 * (n + 1) + l.1, by omega⟩ * M_mat l k *
        (if k.1 % 2 = 0 then 1 else -1)
    (∑ J2 : Fin (3 * n + 1), ∑ a : Fin (n + 1),
      if IsValidPair3 n J2.1 a.1 then
        (((∑ l : Fin (n + 1), mu_A l * F_mat l a) / 2 : ℚ) : ℝ) *
          ((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) * momentZ n d P3 J2 a a
      else 0) ≤ 0 := by
  intro mu_A
  have hMarginal : ∀ a : Fin (n + 1),
      (∑ J2 : Fin (3 * n + 1), if IsValidPair3 n J2.1 a.1 then
        ((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) * momentZ n d P3 J2 a a else 0) =
      2 * (Matrix.trace (kron P P * spinProj n a)).re := by
    intro a
    have hterm : ∀ J2 : Fin (3 * n + 1),
        (if IsValidPair3 n J2.1 a.1 then ((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) * momentZ n d P3 J2 a a else 0) =
        (P3 * proj3Opt n J2.1 a.1).trace.re := by
      intro J2; by_cases hv : IsValidPair3 n J2.1 a.1
      · rw [if_pos hv]; dsimp only [momentZ]; rw [if_pos ⟨hv, hv⟩, E3_diag]
        have hda : (0 : ℝ) < (d J2 a : ℝ) := by exact_mod_cast hd_pos J2 a hv
        have hden : ((((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 a : ℝ)) : ℝ) : ℂ))) =
            ((((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) : ℝ) : ℂ) := by
          rw [Real.sqrt_mul_self hda.le]; push_cast; rfl
        rw [hden, Complex.div_ofReal_re]
        have hne : ((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) ≠ 0 := mul_ne_zero (by positivity) hda.ne'
        field_simp [hne]
      · rw [if_neg hv, proj3Opt_eq_zero_of_not_valid hv, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    simp_rw [hterm, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, sum_proj3Opt_J2]
    rw [hP3_def]
    rw [kron2_mul, Matrix.mul_one, kron2_trace, hP_tr, mul_comm _ (2 : ℂ)]
    have h2c : (2 : ℂ) * (kron P P * spinProj n a).trace =
        ((2 : ℝ) : ℂ) * (kron P P * spinProj n a).trace := by norm_num
    rw [h2c, Complex.re_ofReal_mul]
  obtain ⟨hA_nn, hMA_ge, hMSA_nn⟩ := su2_scalar_ineqs_of_P code v hv F_mat M_mat hFsum hFeig hMdef hMsq hMF
  have hP_rw : P = Matrix.of (fun i j => v 0 i * star (v 0 j) + v 1 i * star (v 1 j)) := hP_def
  rw [← hP_rw] at hA_nn hMA_ge hMSA_nn
  let A_vec : Fin (n + 1) → ℝ := fun l =>
    ∑ a : Fin (n + 1), (F_mat l a : ℝ) * (Matrix.trace (kron P P * spinProj n a)).re
  have h1 : (∑ J2 : Fin (3 * n + 1), ∑ a : Fin (n + 1),
      if IsValidPair3 n J2.1 a.1 then
        (((∑ l : Fin (n + 1), mu_A l * F_mat l a) / 2 : ℚ) : ℝ) *
          ((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) * momentZ n d P3 J2 a a
      else 0) =
      ∑ l : Fin (n + 1), (mu_A l : ℝ) * A_vec l := by
    rw [Finset.sum_comm]
    calc (∑ a : Fin (n + 1), ∑ J2 : Fin (3 * n + 1),
            if IsValidPair3 n J2.1 a.1 then
              (((∑ l : Fin (n + 1), mu_A l * F_mat l a) / 2 : ℚ) : ℝ) *
                ((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) * momentZ n d P3 J2 a a
            else 0)
        = ∑ a : Fin (n + 1),
            (((∑ l : Fin (n + 1), mu_A l * F_mat l a) / 2 : ℚ) : ℝ) *
            (∑ J2 : Fin (3 * n + 1), if IsValidPair3 n J2.1 a.1 then
              ((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) * momentZ n d P3 J2 a a else 0) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun J2 _ => ?_)
            split_ifs <;> ring
      _ = ∑ a : Fin (n + 1), (∑ l : Fin (n + 1), (mu_A l : ℝ) * (F_mat l a : ℝ)) *
            (Matrix.trace (kron P P * spinProj n a)).re := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [hMarginal a]; push_cast; ring
      _ = ∑ l : Fin (n + 1), (mu_A l : ℝ) * A_vec l := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            dsimp only [A_vec]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [h1]
  have h2 : (∑ l : Fin (n + 1), (mu_A l : ℝ) * A_vec l) =
      -(∑ l : Fin (n + 1), (lam ⟨l.1, by omega⟩ : ℝ) * A_vec l) -
      (∑ l : Fin (n + 1), (lam ⟨(n + 1) + l.1, by omega⟩ : ℝ) *
        ((∑ k : Fin (n + 1), (M_mat l k : ℝ) * A_vec k) - A_vec l / 2)) -
      (∑ l : Fin (n + 1), (lam ⟨2 * (n + 1) + l.1, by omega⟩ : ℝ) *
        (∑ k : Fin (n + 1), (M_mat l k : ℝ) * (if k.1 % 2 = 0 then (1 : ℝ) else -1) * A_vec k)) := by
    have hterm : ∀ k : Fin (n + 1), (mu_A k : ℝ) * A_vec k =
        -(lam ⟨k.1, by omega⟩ : ℝ) * A_vec k +
        (lam ⟨(n + 1) + k.1, by omega⟩ : ℝ) * (A_vec k / 2) -
        (∑ l : Fin (n + 1), (lam ⟨(n + 1) + l.1, by omega⟩ : ℝ) * ((M_mat l k : ℝ) * A_vec k)) -
        (∑ l : Fin (n + 1), (lam ⟨2 * (n + 1) + l.1, by omega⟩ : ℝ) *
          ((M_mat l k : ℝ) * (if k.1 % 2 = 0 then (1 : ℝ) else -1) * A_vec k)) := by
      intro k; dsimp only [mu_A]
      simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_neg, Rat.cast_div, Rat.cast_sum,
        Rat.cast_mul, Rat.cast_ofNat, sub_mul, add_mul, Finset.sum_mul]
      have hif : ((if k.1 % 2 = 0 then (1 : ℚ) else -1 : ℚ) : ℝ) = if k.1 % 2 = 0 then (1 : ℝ) else -1 := by
        split_ifs <;> simp
      simp_rw [hif]
      refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (by ring) ?_) ?_
      · refine Finset.sum_congr rfl (fun l _ => by ring)
      · refine Finset.sum_congr rfl (fun l _ => by ring)
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
          (lam ⟨(n + 1) + l.1, by omega⟩ : ℝ) * ((M_mat l k : ℝ) * A_vec k)) =
        ∑ l : Fin (n + 1), (lam ⟨(n + 1) + l.1, by omega⟩ : ℝ) *
          (∑ k : Fin (n + 1), (M_mat l k : ℝ) * A_vec k) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun l _ => (Finset.mul_sum _ _ _).symm)
    have hs2 : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
          (lam ⟨2 * (n + 1) + l.1, by omega⟩ : ℝ) *
            ((M_mat l k : ℝ) * (if k.1 % 2 = 0 then (1 : ℝ) else -1) * A_vec k)) =
        ∑ l : Fin (n + 1), (lam ⟨2 * (n + 1) + l.1, by omega⟩ : ℝ) *
          (∑ k : Fin (n + 1), (M_mat l k : ℝ) * (if k.1 % 2 = 0 then (1 : ℝ) else -1) * A_vec k) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun l _ => (Finset.mul_sum _ _ _).symm)
    rw [hs1, hs2]
    have hneg : (∑ k : Fin (n + 1), -(lam ⟨k.1, by omega⟩ : ℝ) * A_vec k) =
        -(∑ k : Fin (n + 1), (lam ⟨k.1, by omega⟩ : ℝ) * A_vec k) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by ring)
    have hmid : (∑ l : Fin (n + 1), (lam ⟨(n + 1) + l.1, by omega⟩ : ℝ) * (A_vec l / 2)) -
        (∑ l : Fin (n + 1), (lam ⟨(n + 1) + l.1, by omega⟩ : ℝ) * (∑ k : Fin (n + 1), (M_mat l k : ℝ) * A_vec k)) =
        -(∑ l : Fin (n + 1), (lam ⟨(n + 1) + l.1, by omega⟩ : ℝ) *
          ((∑ k : Fin (n + 1), (M_mat l k : ℝ) * A_vec k) - A_vec l / 2)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    linarith [hneg, hmid]
  rw [h2]
  have hnn1 : 0 ≤ ∑ l : Fin (n + 1), (lam ⟨l.1, by omega⟩ : ℝ) * A_vec l :=
    Finset.sum_nonneg (fun l _ => mul_nonneg (by exact_mod_cast hlam_nn _) (hA_nn l))
  have hnn2 : 0 ≤ ∑ l : Fin (n + 1), (lam ⟨(n + 1) + l.1, by omega⟩ : ℝ) *
      ((∑ k : Fin (n + 1), (M_mat l k : ℝ) * A_vec k) - A_vec l / 2) :=
    Finset.sum_nonneg (fun l _ => mul_nonneg (by exact_mod_cast hlam_nn _) (by linarith [hMA_ge l]))
  have hnn3 : 0 ≤ ∑ l : Fin (n + 1), (lam ⟨2 * (n + 1) + l.1, by omega⟩ : ℝ) *
      (∑ k : Fin (n + 1), (M_mat l k : ℝ) * (if k.1 % 2 = 0 then (1 : ℝ) else -1) * A_vec k) :=
    Finset.sum_nonneg (fun l _ => mul_nonneg (by exact_mod_cast hlam_nn _) (hMSA_nn l))
  linarith

/-- Piece 5D: Eq. (13) sum vanishes via `eq13_of_poly_le` + `L3Op_poly_eval_scaledE3Op`. -/
private lemma eq13_piece_zero {n t : ℕ} (code : IsAdmissiblePICode n t)
    (v : Fin 2 → Fin (n + 1) → ℂ) (hv : ∀ a : Fin 2, dickeEmbed (v a) = code.c a)
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hP_def : P = Matrix.of (fun i j => v 0 i * star (v 0 j) + v 1 i * star (v 1 j)))
    (P3 : Matrix (Idx3 n) (Idx3 n) ℂ) (hP3_def : P3 = kron2 (kron P P) P) (hP3_herm : P3ᴴ = P3)
    (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ)
    (hd_pos : ∀ J2 a, IsValidPair3 n J2.1 a.1 → 0 < d J2 a)
    (Rp : Fin (3 * n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ)
    (hRp_supp : ∀ J2 a b, ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → Rp J2 a b = 0)
    (hRp_eq : ∀ J2 : Fin (3 * n + 1), J2.1 % 2 = n % 2 →
      ∀ a b : Fin (n + 1), IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      ((Rp J2 a b : ℚ) : ℂ) =
      ((Real.sqrt ((d J2 b : ℝ) / (d J2 a : ℝ)) : ℝ) : ℂ) *
        ((E3 n J2.1 b.1 a.1 * swap23 n).trace / ((J2.1 + 1 : ℕ) : ℂ)))
    (L3_up L3_dn : Fin (n + 1) → Fin (n + 1) → Fin (3 * n + 1) → ℚ)
    (hL3_up : ∀ a b (J2 : Fin (3 * n + 1)) (h2 : J2.1 + 2 < 3 * n + 1),
      IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      IsValidPair3 n (J2.1 + 2) a.1 → IsValidPair3 n (J2.1 + 2) b.1 →
      L3_up a b J2 < 0 ∧
      L3_up a b J2 * L3_up a b J2 * (d ⟨J2.1 + 2, h2⟩ a * d ⟨J2.1 + 2, h2⟩ b) =
        4 * gammaUpQ n J2.1 a.1 * gammaUpQ n J2.1 b.1 * (d J2 a * d J2 b))
    (hL3_dn : ∀ a b (J2 : Fin (3 * n + 1)) (h2 : J2.1 + 2 < 3 * n + 1),
      IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      IsValidPair3 n (J2.1 + 2) a.1 → IsValidPair3 n (J2.1 + 2) b.1 →
      L3_dn a b J2 * (((J2.1 + 1 : ℕ) : ℚ) * d J2 a * d J2 b) =
        L3_up a b J2 * (((J2.1 + 3 : ℕ) : ℚ) * d ⟨J2.1 + 2, h2⟩ a * d ⟨J2.1 + 2, h2⟩ b))
    (W_eq13 : Fin (n + 1) → Fin (n + 1) → Fin (3 * n + 1) → ℚ)
    (ls_eq13 : Fin (n + 1) → Fin (n + 1) → List (Fin (n + 1)))
    (hls_eq13_le : ∀ a b l, l ∈ ls_eq13 a b → l.1 ≤ 2 * t)
    (hW_supp : ∀ a b J2, ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → W_eq13 a b J2 = 0)
    (hW_poly : ∀ a b J2, polyL3Rat n b.1 a.1 (L3_up b a) (L3_dn b a) (ls_eq13 a b) (W_eq13 a b) J2 = 0) :
    (∑ J2 : Fin (3 * n + 1), ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      (((∑ c : Fin (n + 1), W_eq13 c a J2 * Rp J2 c b) - W_eq13 b a J2 / 2 : ℚ) : ℝ) *
        momentZ n d P3 J2 a b) = 0 := by
  have hZJ_symm := momentZ_symm d P3 hP3_herm
  have hpair : ∀ c a : Fin (n + 1),
      (∑ J2 : Fin (3 * n + 1), (W_eq13 c a J2 : ℝ) *
        ((∑ b : Fin (n + 1), (Rp J2 c b : ℝ) * momentZ n d P3 J2 a b) - momentZ n d P3 J2 a c / 2)) = 0 := by
    intro c a
    let Ω := scaledE3Op n d a c (W_eq13 c a)
    have hpoly0 : L3Op_poly_eval (ls_eq13 c a) Ω = 0 := by
      dsimp only [Ω]
      rw [L3Op_poly_eval_scaledE3Op d hd_pos a c (L3_up a c) (L3_dn a c) (hL3_up a c) (hL3_dn a c)]
      unfold scaledE3Op
      refine Finset.sum_eq_zero (fun J2 _ => ?_)
      rw [hW_poly c a J2]; simp
    have htr0 := eq13_of_poly_le code v hv (hls_eq13_le c a) hpoly0
    have hre0 : ((P3 * (Ω * swap23 n - ((1 : ℂ) / 2) • Ω)).trace).re = 0 := by
      rw [hP3_def, hP_def]
      rw [htr0, Complex.zero_re]
    -- Compute `((P3 * (Ω * swap23 n - (1/2) Ω)).trace).re` in terms of `momentZ n d P3` and `Rp`:
    have hval : ((P3 * (Ω * swap23 n - ((1 : ℂ) / 2) • Ω)).trace).re =
        ∑ J2 : Fin (3 * n + 1), (W_eq13 c a J2 : ℝ) *
          ((∑ b : Fin (n + 1), (Rp J2 c b : ℝ) * momentZ n d P3 J2 a b) - momentZ n d P3 J2 a c / 2) := by
      dsimp only [Ω, scaledE3Op]
      rw [Matrix.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib, Matrix.mul_sum,
        Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl (fun J2 _ => ?_)
      by_cases hv : IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 c.1
      · rw [if_pos hv]
        have hpar : J2.1 % 2 = n % 2 := hv.1.2.1
        have hsw_exp : E3 n J2.1 a.1 c.1 * swap23 n =
            ∑ b : Fin (n + 1), if IsValidPair3 n J2.1 b.1 then
              ((E3 n J2.1 b.1 c.1 * swap23 n).trace / ((J2.1 + 1 : ℕ) : ℂ)) • E3 n J2.1 a.1 b.1 else 0 := by
          have h1 : E3 n J2.1 a.1 c.1 * swap23 n =
              ∑ J' : Fin (3 * n + 1), ∑ b : Fin (n + 1),
                E3 n J2.1 a.1 c.1 * (proj3Opt n J2.1 c.1 * swap23 n * proj3Opt n J'.1 b.1) := by
            calc E3 n J2.1 a.1 c.1 * swap23 n
                = E3 n J2.1 a.1 c.1 * proj3Opt n J2.1 c.1 * swap23 n * 1 := by
                    rw [E3_right_proj, Matrix.mul_one]
              _ = E3 n J2.1 a.1 c.1 * proj3Opt n J2.1 c.1 * swap23 n *
                    ∑ J' : Fin (3 * n + 1), ∑ b : Fin (n + 1), proj3Opt n J'.1 b.1 := by rw [sum_proj3Opt]
              _ = _ := by simp only [Matrix.mul_sum, Matrix.mul_assoc]
          rw [h1, Finset.sum_eq_single J2]
          · refine Finset.sum_congr rfl (fun b _ => ?_)
            by_cases hb : IsValidPair3 n J2.1 b.1
            · rw [if_pos hb, schur_E3 hv.2 hb (comm_swap23_S123_x n) (comm_swap23_S123_y n) (comm_swap23_S123_z n),
                mul_smul_comm, E3_mul_E3 hv.1 hv.2 hv.2 hb, if_pos rfl]
            · rw [if_neg hb, proj3Opt_eq_zero_of_not_valid hb, Matrix.mul_zero, Matrix.mul_zero]
          · intro J' _ hne
            refine Finset.sum_eq_zero (fun b _ => ?_)
            rw [proj3Opt_mul_comm_S123_mul_proj3Opt_eq_zero (comm_swap23_S123_x n) (comm_swap23_S123_y n)
              (comm_swap23_S123_z n) (fun h => hne (Fin.ext h.symm)), Matrix.mul_zero]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hpart1 : ((P3 * ((((W_eq13 c a J2 : ℚ) : ℂ) /
            ((((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 c : ℝ)) : ℝ) : ℂ)))) •
            (E3 n J2.1 a.1 c.1 * swap23 n))).trace).re =
            (W_eq13 c a J2 : ℝ) * ∑ b : Fin (n + 1), (Rp J2 c b : ℝ) * momentZ n d P3 J2 a b := by
          rw [hsw_exp, Finset.smul_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          by_cases hb : IsValidPair3 n J2.1 b.1
          · rw [if_pos hb, smul_smul, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
            have hda : (0 : ℝ) < (d J2 a : ℝ) := by exact_mod_cast hd_pos J2 a hv.1
            have hdc : (0 : ℝ) < (d J2 c : ℝ) := by exact_mod_cast hd_pos J2 c hv.2
            have hdb : (0 : ℝ) < (d J2 b : ℝ) := by exact_mod_cast hd_pos J2 b hb
            have hR : ((E3 n J2.1 b.1 c.1 * swap23 n).trace / ((J2.1 + 1 : ℕ) : ℂ)) =
                ((Rp J2 c b : ℚ) : ℂ) * ((Real.sqrt ((d J2 c : ℝ) / (d J2 b : ℝ)) : ℝ) : ℂ) := by
              rw [hRp_eq J2 hpar c b hv.2 hb]
              have h1 : Real.sqrt ((d J2 b : ℝ) / (d J2 c : ℝ)) * Real.sqrt ((d J2 c : ℝ) / (d J2 b : ℝ)) = 1 := by
                rw [← Real.sqrt_mul (div_pos hdb hdc).le]; field_simp [hdc.ne', hdb.ne']; exact Real.sqrt_one
              have h1C : ((Real.sqrt ((d J2 b : ℝ) / (d J2 c : ℝ)) : ℝ) : ℂ) *
                  ((Real.sqrt ((d J2 c : ℝ) / (d J2 b : ℝ)) : ℝ) : ℂ) = 1 := by exact_mod_cast h1
              calc ((E3 n J2.1 b.1 c.1 * swap23 n).trace / ((J2.1 + 1 : ℕ) : ℂ))
                  = 1 * ((E3 n J2.1 b.1 c.1 * swap23 n).trace / ((J2.1 + 1 : ℕ) : ℂ)) := (one_mul _).symm
                _ = (((Real.sqrt ((d J2 b : ℝ) / (d J2 c : ℝ)) : ℝ) : ℂ) *
                      ((Real.sqrt ((d J2 c : ℝ) / (d J2 b : ℝ)) : ℝ) : ℂ)) *
                      ((E3 n J2.1 b.1 c.1 * swap23 n).trace / ((J2.1 + 1 : ℕ) : ℂ)) := by rw [h1C]
                _ = _ := by ring
            have hsr : Real.sqrt ((d J2 c : ℝ) / (d J2 b : ℝ)) / Real.sqrt ((d J2 a : ℝ) * (d J2 c : ℝ)) =
                (Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)))⁻¹ := by
              rw [Real.sqrt_div hdc.le, Real.sqrt_mul hda.le, Real.sqrt_mul hda.le]
              have h1 : Real.sqrt (d J2 a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hda).ne'
              have h2 : Real.sqrt (d J2 b : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdb).ne'
              have h3 : Real.sqrt (d J2 c : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdc).ne'
              field_simp [h1, h2, h3]
            rw [hR]
            have hrew : ((W_eq13 c a J2 : ℚ) : ℂ) /
                ((((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 c : ℝ)) : ℝ) : ℂ))) *
                (((Rp J2 c b : ℚ) : ℂ) * ((Real.sqrt ((d J2 c : ℝ) / (d J2 b : ℝ)) : ℝ) : ℂ)) *
                (P3 * E3 n J2.1 a.1 b.1).trace =
                (((W_eq13 c a J2 : ℝ) * (Rp J2 c b : ℝ) : ℝ) : ℂ) *
                ((P3 * E3 n J2.1 a.1 b.1).trace /
                  (((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ))) := by
              have hsrC : ((Real.sqrt ((d J2 c : ℝ) / (d J2 b : ℝ)) : ℝ) : ℂ) /
                  ((Real.sqrt ((d J2 a : ℝ) * (d J2 c : ℝ)) : ℝ) : ℂ) =
                  (((Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ))⁻¹ := by exact_mod_cast hsr
              have houter : ∀ x y z : ℂ, x / (y * z) = x * (z⁻¹ * y⁻¹) := fun x y z => by
                rw [div_eq_mul_inv, mul_inv]; ring
              rw [div_eq_mul_inv] at hsrC
              rw [houter, houter, Complex.ofReal_mul, Complex.ofReal_ratCast, Complex.ofReal_ratCast]
              have hLHS : ((W_eq13 c a J2 : ℚ) : ℂ) *
                    (((Real.sqrt ((d J2 a : ℝ) * (d J2 c : ℝ)) : ℝ) : ℂ)⁻¹ * ((J2.1 + 1 : ℕ) : ℂ)⁻¹) *
                    (((Rp J2 c b : ℚ) : ℂ) * ((Real.sqrt ((d J2 c : ℝ) / (d J2 b : ℝ)) : ℝ) : ℂ)) *
                    (P3 * E3 n J2.1 a.1 b.1).trace =
                  ((W_eq13 c a J2 : ℚ) : ℂ) * ((Rp J2 c b : ℚ) : ℂ) *
                    (((Real.sqrt ((d J2 c : ℝ) / (d J2 b : ℝ)) : ℝ) : ℂ) *
                      ((Real.sqrt ((d J2 a : ℝ) * (d J2 c : ℝ)) : ℝ) : ℂ)⁻¹) *
                    ((P3 * E3 n J2.1 a.1 b.1).trace * ((J2.1 + 1 : ℕ) : ℂ)⁻¹) := by ring
              rw [hLHS, hsrC]; ring
            rw [hrew, Complex.re_ofReal_mul]
            have hZsym := hZJ_symm J2 b a
            rw [← hZsym]; dsimp only [momentZ]; rw [if_pos ⟨hb, hv.1⟩]
            rw [mul_comm (d J2 b : ℝ)]; ring
          · rw [if_neg hb, smul_zero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re,
              hRp_supp J2 c b (fun h => hb h.2)]; simp
        have hpart2 : ((P3 * (((1 : ℂ) / 2) • ((((W_eq13 c a J2 : ℚ) : ℂ) /
            ((((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 c : ℝ)) : ℝ) : ℂ)))) •
            E3 n J2.1 a.1 c.1))).trace).re =
            (W_eq13 c a J2 : ℝ) * (momentZ n d P3 J2 a c / 2) := by
          rw [smul_smul, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
          have hrew : ((1 : ℂ) / 2) * (((W_eq13 c a J2 : ℚ) : ℂ) /
              ((((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 c : ℝ)) : ℝ) : ℂ)))) *
              (P3 * E3 n J2.1 a.1 c.1).trace =
              (((W_eq13 c a J2 : ℝ) / 2 : ℝ) : ℂ) *
              ((P3 * E3 n J2.1 a.1 c.1).trace /
                (((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 c : ℝ) * (d J2 a : ℝ)) : ℝ) : ℂ))) := by
            rw [mul_comm (d J2 c : ℝ)]; push_cast; ring
          rw [hrew, Complex.re_ofReal_mul]
          have hZsym := hZJ_symm J2 c a
          rw [← hZsym]; dsimp only [momentZ]; rw [if_pos ⟨hv.2, hv.1⟩]; ring
        rw [smul_mul_assoc, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hpart1, hpart2]; ring
      · rw [if_neg hv, Matrix.zero_mul, smul_zero, sub_self, Matrix.mul_zero, Matrix.trace_zero,
          Complex.zero_re, hW_supp c a J2 (fun h => hv ⟨h.2, h.1⟩)]; simp
    linarith
  calc ∑ J2 : Fin (3 * n + 1), ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          (((∑ c : Fin (n + 1), W_eq13 c a J2 * Rp J2 c b) - W_eq13 b a J2 / 2 : ℚ) : ℝ) * momentZ n d P3 J2 a b
      = ∑ c : Fin (n + 1), ∑ a : Fin (n + 1), ∑ J2 : Fin (3 * n + 1),
          (W_eq13 c a J2 : ℝ) * ((∑ b : Fin (n + 1), (Rp J2 c b : ℝ) * momentZ n d P3 J2 a b) - momentZ n d P3 J2 a c / 2) := by
          have hinner : ∀ J2 a,
              (∑ b : Fin (n + 1),
                (((∑ c : Fin (n + 1), W_eq13 c a J2 * Rp J2 c b) - W_eq13 b a J2 / 2 : ℚ) : ℝ) * momentZ n d P3 J2 a b) =
              ∑ c : Fin (n + 1), (W_eq13 c a J2 : ℝ) *
                ((∑ b : Fin (n + 1), (Rp J2 c b : ℝ) * momentZ n d P3 J2 a b) - momentZ n d P3 J2 a c / 2) := by
            intro J2 a
            simp only [Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
              sub_mul, mul_sub, Finset.sum_mul, Finset.sum_sub_distrib]
            rw [Finset.sum_comm]
            refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl (fun c _ => by ring))
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun b _ => by ring)
          simp_rw [hinner]
          conv_lhs => arg 2; ext J2; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
    _ = 0 := Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun a _ => hpair c a))

/-- Piece 5E: PPT pullback `∑ U_full * Z_J = ∑ Q * Y_J ≥ 0`. -/
private lemma ppt_piece_nonneg {n : ℕ}
    (P3 P3_tr : Matrix (Idx3 n) (Idx3 n) ℂ)
    (hP3_herm : P3ᴴ = P3)
    (hP3tr_def : P3_tr = partialTimeRev3 n P3)
    (hP3tr_herm : P3_trᴴ = P3_tr) (hP3tr_sq : P3_tr * P3_tr = P3_tr)
    (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ)
    (hd_pos : ∀ J2 a, IsValidPair3 n J2.1 a.1 → 0 < d J2 a)
    (L3_up L3_dn : Fin (n + 1) → Fin (n + 1) → Fin (3 * n + 1) → ℚ)
    (hL3_up : ∀ a b (J2 : Fin (3 * n + 1)) (h2 : J2.1 + 2 < 3 * n + 1),
      IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      IsValidPair3 n (J2.1 + 2) a.1 → IsValidPair3 n (J2.1 + 2) b.1 →
      L3_up a b J2 < 0 ∧
      L3_up a b J2 * L3_up a b J2 * (d ⟨J2.1 + 2, h2⟩ a * d ⟨J2.1 + 2, h2⟩ b) =
        4 * gammaUpQ n J2.1 a.1 * gammaUpQ n J2.1 b.1 * (d J2 a * d J2 b))
    (hL3_dn : ∀ a b (J2 : Fin (3 * n + 1)) (h2 : J2.1 + 2 < 3 * n + 1),
      IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      IsValidPair3 n (J2.1 + 2) a.1 → IsValidPair3 n (J2.1 + 2) b.1 →
      L3_dn a b J2 * (((J2.1 + 1 : ℕ) : ℚ) * d J2 a * d J2 b) =
        L3_up a b J2 * (((J2.1 + 3 : ℕ) : ℚ) * d ⟨J2.1 + 2, h2⟩ a * d ⟨J2.1 + 2, h2⟩ b))
    (Q : Fin (3 * n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ)
    (U_ppt : Fin (n + 1) → Fin (n + 1) → Fin (3 * n + 1) → ℚ)
    (ls_even ls_odd : Fin (n + 1) → Fin (n + 1) → List (Fin (n + 1)))
    (hls_even : ∀ a b l, l ∈ ls_even a b → l.1 % 2 = 0)
    (hls_odd : ∀ a b l, l ∈ ls_odd a b → l.1 % 2 = 1)
    (hQ_symm : ∀ J2 a b, Q J2 a b = Q J2 b a)
    (hQ_supp : ∀ J2 a b, ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → Q J2 a b = 0)
    (hQ_psd : ∀ J2 : Fin (3 * n + 1), J2.1 % 2 = n % 2 →
      ∀ x : Fin (n + 1) → ℝ, 0 ≤ ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), x a * (Q J2 a b : ℝ) * x b)
    (hU_supp : ∀ a b J2, ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → U_ppt a b J2 = 0)
    (hU_even : ∀ a b : Fin (n + 1), a.1 ≤ b.1 → ∀ J2,
      polyL3Rat n a.1 b.1 (L3_up a b) (L3_dn a b) (ls_even a b) (fun J => Q J a b + U_ppt a b J) J2 = 0)
    (hU_odd : ∀ a b : Fin (n + 1), a.1 ≤ b.1 → ∀ J2,
      polyL3Rat n a.1 b.1 (L3_up a b) (L3_dn a b) (ls_odd a b) (fun J => Q J a b - U_ppt a b J) J2 = 0) :
    0 ≤ ∑ J2 : Fin (3 * n + 1), ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      ((if a.1 ≤ b.1 then U_ppt a b J2 else U_ppt b a J2 : ℚ) : ℝ) * momentZ n d P3 J2 a b := by
  have hZJ_symm := momentZ_symm d P3 hP3_herm
  have hpair_ppt : ∀ a b : Fin (n + 1), a.1 ≤ b.1 →
      (∑ J2 : Fin (3 * n + 1), (U_ppt a b J2 : ℝ) * momentZ n d P3 J2 a b) =
      ∑ J2 : Fin (3 * n + 1), (Q J2 a b : ℝ) * momentZ n d P3_tr J2 a b := by
    intro a b hab
    let Ωp := scaledE3Op n d a b (fun J => Q J a b + U_ppt a b J)
    let Ωm := scaledE3Op n d a b (fun J => Q J a b - U_ppt a b J)
    let Ωq := scaledE3Op n d a b (fun J => Q J a b)
    let Ωu := scaledE3Op n d a b (fun J => U_ppt a b J)
    have hpe : partialTimeRev3 n Ωp = Ωp := by
      apply partialTimeRev3_of_poly_even (hls_even a b)
      dsimp only [Ωp]
      rw [L3Op_poly_eval_scaledE3Op d hd_pos a b (L3_up a b) (L3_dn a b) (hL3_up a b) (hL3_dn a b)]
      unfold scaledE3Op; refine Finset.sum_eq_zero (fun J2 _ => ?_); rw [hU_even a b hab J2]; simp
    have hpo : partialTimeRev3 n Ωm = -Ωm := by
      apply partialTimeRev3_of_poly_odd (hls_odd a b)
      dsimp only [Ωm]
      rw [L3Op_poly_eval_scaledE3Op d hd_pos a b (L3_up a b) (L3_dn a b) (hL3_up a b) (hL3_dn a b)]
      unfold scaledE3Op; refine Finset.sum_eq_zero (fun J2 _ => ?_); rw [hU_odd a b hab J2]; simp
    have hsum_p : Ωp = Ωq + Ωu := by
      dsimp only [Ωp, Ωq, Ωu, scaledE3Op]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun J2 _ => ?_)
      split_ifs <;> simp [add_div, add_smul]
    have hsub_m : Ωm = Ωq - Ωu := by
      dsimp only [Ωm, Ωq, Ωu, scaledE3Op]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun J2 _ => ?_)
      split_ifs <;> simp [sub_div, sub_smul]
    have hΘq : partialTimeRev3 n Ωq = Ωu := by
      have h1 : partialTimeRev3 n Ωq + partialTimeRev3 n Ωu = Ωq + Ωu := by
        rw [← partialTimeRev3_add, ← hsum_p, hpe, hsum_p]
      have h2 : partialTimeRev3 n Ωq - partialTimeRev3 n Ωu = -(Ωq - Ωu) := by
        have hsub : partialTimeRev3 n (Ωq - Ωu) = partialTimeRev3 n Ωq - partialTimeRev3 n Ωu := by
          rw [sub_eq_add_neg, ← neg_one_smul ℂ Ωu, partialTimeRev3_add, partialTimeRev3_smul,
            neg_one_smul, ← sub_eq_add_neg]
        rw [← hsub, ← hsub_m, hpo, hsub_m]
      have h2q : (2 : ℂ) • partialTimeRev3 n Ωq = (2 : ℂ) • Ωu := by
        have hab1 : ∀ A B : Matrix (Idx3 n) (Idx3 n) ℂ, A + A = (A + B) + (A - B) := fun A B => by
          rw [sub_eq_add_neg, add_assoc A B, ← add_assoc B A, add_comm B A, add_assoc A B, add_neg_cancel, add_zero]
        have hab2 : ∀ A B : Matrix (Idx3 n) (Idx3 n) ℂ, (A + B) + -(A - B) = B + B := fun A B => by
          rw [neg_sub, sub_eq_add_neg, add_comm A B, add_assoc B A, ← add_assoc A B, add_comm A B, add_assoc B A,
            add_neg_cancel, add_zero]
        calc (2 : ℂ) • partialTimeRev3 n Ωq
            = partialTimeRev3 n Ωq + partialTimeRev3 n Ωq := two_smul _ _
          _ = (partialTimeRev3 n Ωq + partialTimeRev3 n Ωu) +
              (partialTimeRev3 n Ωq - partialTimeRev3 n Ωu) := hab1 _ _
          _ = (Ωq + Ωu) + -(Ωq - Ωu) := by rw [h1, h2]
          _ = Ωu + Ωu := hab2 _ _
          _ = (2 : ℂ) • Ωu := (two_smul _ _).symm
      exact (smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)) h2q
    have htr_eq : (P3 * Ωu).trace = (P3_tr * Ωq).trace := by
      rw [← hΘq]; rw [hP3tr_def]; exact (trace_partialTimeRev3_symm n P3 Ωq).symm
    have hre_eq := congrArg Complex.re htr_eq
    have hL_eval : ((P3 * Ωu).trace).re = ∑ J2 : Fin (3 * n + 1), (U_ppt a b J2 : ℝ) * momentZ n d P3 J2 a b := by
      dsimp only [Ωu, scaledE3Op]
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl (fun J2 _ => ?_)
      by_cases hv : IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1
      · rw [if_pos hv, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
        have hrew : ((U_ppt a b J2 : ℚ) : ℂ) /
            ((((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ))) *
            (P3 * E3 n J2.1 a.1 b.1).trace =
            ((U_ppt a b J2 : ℝ) : ℂ) * ((P3 * E3 n J2.1 a.1 b.1).trace /
              (((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 b : ℝ) * (d J2 a : ℝ)) : ℝ) : ℂ))) := by
          rw [mul_comm (d J2 b : ℝ)]; push_cast; ring
        rw [hrew, Complex.re_ofReal_mul]
        have hZsym := hZJ_symm J2 b a
        rw [← hZsym]; dsimp only [momentZ]; rw [if_pos ⟨hv.2, hv.1⟩]
      · rw [if_neg hv, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re,
          hU_supp a b J2 hv]; simp
    have hR_eval : ((P3_tr * Ωq).trace).re = ∑ J2 : Fin (3 * n + 1), (Q J2 a b : ℝ) * momentZ n d P3_tr J2 a b := by
      dsimp only [Ωq, scaledE3Op]
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl (fun J2 _ => ?_)
      by_cases hv : IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1
      · rw [if_pos hv, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
        have hYsym : momentZ n d P3_tr J2 b a = momentZ n d P3_tr J2 a b := by
          dsimp only [momentZ]; rw [if_pos ⟨hv.2, hv.1⟩, if_pos hv]
          have hconj : star ((P3_tr * E3 n J2.1 a.1 b.1).trace) = (P3_tr * E3 n J2.1 b.1 a.1).trace := by
            have htr : ∀ M : Matrix (Idx3 n) (Idx3 n) ℂ, Mᴴ.trace = star M.trace := fun M => by
              simp [Matrix.trace, Matrix.diag, star_sum]
            rw [← htr, Matrix.conjTranspose_mul, hP3tr_herm, E3_conjTranspose, Matrix.trace_mul_comm]
          have hden1 : ((((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 b : ℝ) * (d J2 a : ℝ)) : ℝ) : ℂ))) =
              ((((J2.1 + 1 : ℕ) : ℝ) * Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ) := by
            rw [mul_comm (d J2 b : ℝ)]; push_cast; rfl
          have hden2 : ((((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ))) =
              ((((J2.1 + 1 : ℕ) : ℝ) * Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hden1, hden2, Complex.div_ofReal_re, Complex.div_ofReal_re, ← hconj, Complex.star_def, Complex.conj_re]
        have hrew : ((Q J2 a b : ℚ) : ℂ) /
            ((((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ))) *
            (P3_tr * E3 n J2.1 a.1 b.1).trace =
            ((Q J2 a b : ℝ) : ℂ) * ((P3_tr * E3 n J2.1 a.1 b.1).trace /
              (((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 b : ℝ) * (d J2 a : ℝ)) : ℝ) : ℂ))) := by
          rw [mul_comm (d J2 b : ℝ)]; push_cast; ring
        rw [hrew, Complex.re_ofReal_mul, ← hYsym]; dsimp only [momentZ]; rw [if_pos ⟨hv.2, hv.1⟩]
      · rw [if_neg hv, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re,
          hQ_supp J2 a b hv]; simp
    linarith [hre_eq, hL_eval, hR_eval]
  have hEq_QY : (∑ J2 : Fin (3 * n + 1), ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      ((if a.1 ≤ b.1 then U_ppt a b J2 else U_ppt b a J2 : ℚ) : ℝ) * momentZ n d P3 J2 a b) =
      ∑ J2 : Fin (3 * n + 1), ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (Q J2 a b : ℝ) * momentZ n d P3_tr J2 a b := by
    have hswap : ∀ f : Fin (3 * n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ,
        (∑ J2, ∑ a, ∑ b, f J2 a b) = ∑ a, ∑ b, ∑ J2, f J2 a b := by
      intro f; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    rw [hswap, hswap]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    by_cases hab : a.1 ≤ b.1
    · simp only [hab, ↓reduceIte]; exact hpair_ppt a b hab
    · simp only [hab, ↓reduceIte]
      have hba : b.1 ≤ a.1 := by omega
      have h1 : (∑ J2 : Fin (3 * n + 1), (U_ppt b a J2 : ℝ) * momentZ n d P3 J2 a b) =
          ∑ J2 : Fin (3 * n + 1), (U_ppt b a J2 : ℝ) * momentZ n d P3 J2 b a :=
        Finset.sum_congr rfl (fun J2 _ => by rw [hZJ_symm])
      have h2 : (∑ J2 : Fin (3 * n + 1), (Q J2 b a : ℝ) * momentZ n d P3_tr J2 b a) =
          ∑ J2 : Fin (3 * n + 1), (Q J2 a b : ℝ) * momentZ n d P3_tr J2 a b := by
        refine Finset.sum_congr rfl (fun J2 _ => ?_)
        rw [hQ_symm J2 b a]
        by_cases hv : IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1
        · congr 1
          dsimp only [momentZ]; rw [if_pos ⟨hv.2, hv.1⟩, if_pos hv]
          have hconj : star ((P3_tr * E3 n J2.1 a.1 b.1).trace) = (P3_tr * E3 n J2.1 b.1 a.1).trace := by
            have htr : ∀ M : Matrix (Idx3 n) (Idx3 n) ℂ, Mᴴ.trace = star M.trace := fun M => by
              simp [Matrix.trace, Matrix.diag, star_sum]
            rw [← htr, Matrix.conjTranspose_mul, hP3tr_herm, E3_conjTranspose, Matrix.trace_mul_comm]
          have hden1 : ((((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 b : ℝ) * (d J2 a : ℝ)) : ℝ) : ℂ))) =
              ((((J2.1 + 1 : ℕ) : ℝ) * Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ) := by
            rw [mul_comm (d J2 b : ℝ)]; push_cast; rfl
          have hden2 : ((((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ))) =
              ((((J2.1 + 1 : ℕ) : ℝ) * Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hden1, hden2, Complex.div_ofReal_re, Complex.div_ofReal_re, ← hconj, Complex.star_def, Complex.conj_re]
        · rw [hQ_supp J2 a b hv]; simp
      rw [h1, hpair_ppt b a hba, h2]
  rw [hEq_QY]
  refine Finset.sum_nonneg (fun J2 _ => ?_)
  by_cases hpar : J2.1 % 2 = n % 2
  · have hP3tr_fac : P3_tr = P3_trᴴ * P3_tr := by rw [hP3tr_herm, hP3tr_sq]
    have hpsd := trace_psd_mul_moment_nonneg J2 hpar (fun a => (d J2 a : ℝ))
      (fun a ha => by exact_mod_cast hd_pos J2 a ha) P3_tr (fun a b => (Q J2 a b : ℝ)) (hQ_psd J2 hpar)
    rw [← hP3tr_fac] at hpsd; exact hpsd
  · refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => ?_))
    rw [hQ_supp J2 a b (fun h => hpar h.1.2.1)]; simp

/-- **Master Soundness Theorem (`no_pi_code_of_three_copy_cert`)**:
Any finite rational 3-copy `SU(2)` + PPT dual certificate satisfying the finite rational checks
and PSD quadratic-form witnesses proves `¬ piCodeExists n t`. -/
theorem no_pi_code_of_three_copy_cert {n t : ℕ}
    (y0 : ℚ) (hy0_neg : y0 < 0)
    (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ)
    (hd_pos : ∀ (J2 : Fin (3 * n + 1)) (a : Fin (n + 1)), IsValidPair3 n J2.1 a.1 → 0 < d J2 a)
    (S23p Rp : Fin (3 * n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ)
    (hS23p_diag : ∀ (J2 : Fin (3 * n + 1)) (a : Fin (n + 1)), J2.1 % 2 = n % 2 → IsValidPair3 n J2.1 a.1 → S23p J2 a a = diagS23Q n J2.1 a.1)
    (hS23p_up : ∀ (J2 : Fin (3 * n + 1)) (a b : Fin (n + 1)), J2.1 % 2 = n % 2 → IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      b.1 = a.1 + 1 → S23p J2 a b < 0 ∧ S23p J2 a b * S23p J2 a b * d J2 a = betaSqQ n J2.1 a.1 * d J2 b)
    (hS23p_dn : ∀ (J2 : Fin (3 * n + 1)) (a b : Fin (n + 1)), J2.1 % 2 = n % 2 → IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      a.1 = b.1 + 1 → d J2 a * S23p J2 a b = d J2 b * S23p J2 b a)
    (hS23p_far : ∀ (J2 : Fin (3 * n + 1)) (a b : Fin (n + 1)), J2.1 % 2 = n % 2 → (a.1 + 2 ≤ b.1 ∨ b.1 + 2 ≤ a.1) → S23p J2 a b = 0)
    (hS23p_supp : ∀ (J2 : Fin (3 * n + 1)) (a b : Fin (n + 1)), J2.1 % 2 = n % 2 → ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → S23p J2 a b = 0)
    (hRp_supp : ∀ (J2 : Fin (3 * n + 1)) (a b : Fin (n + 1)), ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → Rp J2 a b = 0)
    (hRp_S23 : ∀ (J2 : Fin (3 * n + 1)) (a b : Fin (n + 1)), J2.1 % 2 = n % 2 → IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      (∑ c : Fin (n + 1), Rp J2 a c * S23p J2 c b) = ∑ c : Fin (n + 1), S23p J2 a c * Rp J2 c b)
    (hRp_D12 : ∀ (J2 : Fin (3 * n + 1)) (a b : Fin (n + 1)), J2.1 % 2 = n % 2 → IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      Rp J2 a b * ((b.1 * (b.1 + 1) : ℕ) : ℚ) =
      ((((J2.1 * (J2.1 + 2) + 3 * n * (n + 2) : ℕ) : ℚ) / 4) - ((a.1 * (a.1 + 1) : ℕ) : ℚ)) * Rp J2 a b -
      ∑ c : Fin (n + 1), S23p J2 a c * Rp J2 c b)
    (hRp_tr : ∀ (J2 : Fin (3 * n + 1)), J2.1 % 2 = n % 2 →
      (∑ a : Fin (n + 1), if IsValidPair3 n J2.1 a.1 then
        ∑ c : Fin (n + 1), (S23p J2 a c + if a = c then (1 : ℚ) else 0) * Rp J2 c a else 0) =
      ∑ a : Fin (n + 1), if IsValidPair3 n J2.1 a.1 then
        (if (n - a.1) % 2 = 0 then (1 : ℚ) else -1) * (((a.1 * (a.1 + 1) + 1 : ℕ) : ℚ)) else 0)
    (L3_up L3_dn : Fin (n + 1) → Fin (n + 1) → Fin (3 * n + 1) → ℚ)
    (hL3_up : ∀ (a b : Fin (n + 1)) (J2 : Fin (3 * n + 1)) (h2 : J2.1 + 2 < 3 * n + 1),
      IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      IsValidPair3 n (J2.1 + 2) a.1 → IsValidPair3 n (J2.1 + 2) b.1 →
      L3_up a b J2 < 0 ∧
      L3_up a b J2 * L3_up a b J2 * (d ⟨J2.1 + 2, h2⟩ a * d ⟨J2.1 + 2, h2⟩ b) =
        4 * gammaUpQ n J2.1 a.1 * gammaUpQ n J2.1 b.1 * (d J2 a * d J2 b))
    (hL3_dn : ∀ (a b : Fin (n + 1)) (J2 : Fin (3 * n + 1)) (h2 : J2.1 + 2 < 3 * n + 1),
      IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      IsValidPair3 n (J2.1 + 2) a.1 → IsValidPair3 n (J2.1 + 2) b.1 →
      L3_dn a b J2 * (((J2.1 + 1 : ℕ) : ℚ) * d J2 a * d J2 b) =
        L3_up a b J2 * (((J2.1 + 3 : ℕ) : ℚ) * d ⟨J2.1 + 2, h2⟩ a * d ⟨J2.1 + 2, h2⟩ b))
    -- Combined Eq. (13) vectors:
    (W_eq13 : Fin (n + 1) → Fin (n + 1) → Fin (3 * n + 1) → ℚ)
    (ls_eq13 : Fin (n + 1) → Fin (n + 1) → List (Fin (n + 1)))
    (hls_eq13_le : ∀ (a b l : Fin (n + 1)), l ∈ ls_eq13 a b → l.1 ≤ 2 * t)
    (hW_supp : ∀ (a b : Fin (n + 1)) (J2 : Fin (3 * n + 1)), ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → W_eq13 a b J2 = 0)
    (hW_poly : ∀ (a b : Fin (n + 1)) (J2 : Fin (3 * n + 1)), polyL3Rat n b.1 a.1 (L3_up b a) (L3_dn b a) (ls_eq13 a b) (W_eq13 a b) J2 = 0)
    -- Scalar enumerators:
    (F_mat M_mat : Fin (n + 1) → Fin (n + 1) → ℚ)
    (hFsum : ∀ a : Fin (n + 1), (∑ l : Fin (n + 1), F_mat l a) = if (n - a.1) % 2 = 0 then 1 else -1)
    (hFeig : ∀ l b : Fin (n + 1),
      (∑ a : Fin (n + 1), F_mat l a * tridiagL n b a) = ((l.1 * (l.1 + 1) : ℕ) : ℚ) * F_mat l b)
    (hMdef : ∀ l a : Fin (n + 1), M_mat l a = (if l.1 % 2 = 0 then 1 else -1) * F_mat l a)
    (hMsq : ∀ l a : Fin (n + 1), (∑ k : Fin (n + 1), M_mat l k * M_mat k a) = if l = a then 1 else 0)
    (hMF : ∀ l a : Fin (n + 1),
      (∑ k : Fin (n + 1), M_mat l k * F_mat k a) = F_mat l a * (if (n - a.1) % 2 = 0 then 1 else -1))
    (lam : Fin (3 * (n + 1)) → ℚ)
    (hlam_nn : ∀ i : Fin (3 * (n + 1)), 0 ≤ lam i)
    -- PPT dual blocks `Q` and pullback `U_ppt`:
    (Q : Fin (3 * n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ)
    (U_ppt : Fin (n + 1) → Fin (n + 1) → Fin (3 * n + 1) → ℚ)
    (ls_even ls_odd : Fin (n + 1) → Fin (n + 1) → List (Fin (n + 1)))
    (hls_even : ∀ (a b l : Fin (n + 1)), l ∈ ls_even a b → l.1 % 2 = 0)
    (hls_odd : ∀ (a b l : Fin (n + 1)), l ∈ ls_odd a b → l.1 % 2 = 1)
    (hQ_symm : ∀ (J2 : Fin (3 * n + 1)) (a b : Fin (n + 1)), Q J2 a b = Q J2 b a)
    (hQ_supp : ∀ (J2 : Fin (3 * n + 1)) (a b : Fin (n + 1)), ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → Q J2 a b = 0)
    (hQ_psd : ∀ (J2 : Fin (3 * n + 1)), J2.1 % 2 = n % 2 →
      ∀ x : Fin (n + 1) → ℝ, 0 ≤ ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), x a * (Q J2 a b : ℝ) * x b)
    (hU_supp : ∀ (a b : Fin (n + 1)) (J2 : Fin (3 * n + 1)), ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → U_ppt a b J2 = 0)
    (hU_even : ∀ (a b : Fin (n + 1)), a.1 ≤ b.1 → ∀ (J2 : Fin (3 * n + 1)),
      polyL3Rat n a.1 b.1 (L3_up a b) (L3_dn a b) (ls_even a b) (fun J => Q J a b + U_ppt a b J) J2 = 0)
    (hU_odd : ∀ (a b : Fin (n + 1)), a.1 ≤ b.1 → ∀ (J2 : Fin (3 * n + 1)),
      polyL3Rat n a.1 b.1 (L3_up a b) (L3_dn a b) (ls_odd a b) (fun J => Q J a b - U_ppt a b J) J2 = 0)
    -- Seed slack blocks `S_J` and stationarity:
    (S_J : Fin (3 * n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ)
    (hSJ_psd : ∀ (J2 : Fin (3 * n + 1)), J2.1 % 2 = n % 2 →
      ∀ x : Fin (n + 1) → ℝ, 0 ≤ ∑ r : Fin (n + 1), ∑ c : Fin (n + 1), x r * (S_J J2 r c : ℝ) * x c)
    (hStat : ∀ (J2 : Fin (3 * n + 1)), J2.1 % 2 = n % 2 →
      ∀ (r c : Fin (n + 1)), IsValidPair3 n J2.1 r.1 → IsValidPair3 n J2.1 c.1 →
        (n - r.1) % 2 = 0 → (n - c.1) % 2 = 0 →
        S_J J2 r c = dualStatRHS n Rp (dualCZ n y0 d Rp W_eq13 F_mat M_mat lam U_ppt) J2 r c) :
    ¬ piCodeExists n t := by
  intro ⟨code⟩
  obtain ⟨S⟩ := exists_codeSeed3 code
  let Z_J := momentZ n d S.P3
  let H_J := momentZ n d S.H_op
  have hLHS_nonneg := seed_lhs_nonneg d hd_pos S.A1 S.A2 S.H_op S.hHop_def S_J hSJ_psd
  have hRp_eq : ∀ J2 : Fin (3 * n + 1), J2.1 % 2 = n % 2 →
      ∀ a b : Fin (n + 1), IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      ((Rp J2 a b : ℚ) : ℂ) =
      ((Real.sqrt ((d J2 b : ℝ) / (d J2 a : ℝ)) : ℝ) : ℂ) *
        ((E3 n J2.1 b.1 a.1 * swap23 n).trace / ((J2.1 + 1 : ℕ) : ℂ)) :=
    fun J2 hpar => swap23_mat_eq_of_cert J2 hpar (d J2) (hd_pos J2) (S23p J2) (Rp J2)
      (hS23p_diag J2 · hpar) (hS23p_up J2 · · hpar) (hS23p_dn J2 · · hpar) (hS23p_far J2 · · hpar)
      (hS23p_supp J2 · · hpar) (hRp_supp J2) (hRp_S23 J2 · · hpar) (hRp_D12 J2 · · hpar) (hRp_tr J2 hpar)
  have hZ_rec := seed_momentZ_reconstruct d hd_pos Rp hRp_supp hRp_eq S.P3 S.H_op S.hS3_P3
  let CZ := dualCZ n y0 d Rp W_eq13 F_mat M_mat lam U_ppt
  have hStat_sum := stat_pullback_sum Rp S_J CZ Z_J H_J
    (momentZ_symm d S.P3 S.hP3_herm) (S.hHop_pos_supp d) hZ_rec hStat
  have hZJ_par := momentZ_par_ne d S.P3
  have hTrace_piece := trace_piece_eq_eight d hd_pos S.P3 S.hP3_tr
  let mu_A : Fin (n + 1) → ℚ := fun k =>
    -lam ⟨k.1, by omega⟩ +
    lam ⟨(n + 1) + k.1, by omega⟩ / 2 -
    ∑ l : Fin (n + 1), lam ⟨(n + 1) + l.1, by omega⟩ * M_mat l k -
    ∑ l : Fin (n + 1), lam ⟨2 * (n + 1) + l.1, by omega⟩ * M_mat l k *
      (if k.1 % 2 = 0 then 1 else -1)
  have hScalar_le := scalar_piece_nonpos code S.v S.hv S.P S.hP_def S.hP_tr S.P3 S.hP3_def
    d hd_pos F_mat M_mat hFsum hFeig hMdef hMsq hMF lam hlam_nn
  have hEq13_zero := eq13_piece_zero code S.v S.hv S.P S.hP_def S.P3 S.hP3_def S.hP3_herm
    d hd_pos Rp hRp_supp hRp_eq L3_up L3_dn hL3_up hL3_dn W_eq13 ls_eq13 hls_eq13_le hW_supp hW_poly
  have hPPT_nonneg := ppt_piece_nonneg S.P3 S.P3_tr S.hP3_herm S.hP3tr_def S.hP3tr_herm S.hP3tr_sq
    d hd_pos L3_up L3_dn hL3_up hL3_dn Q U_ppt ls_even ls_odd hls_even hls_odd
    hQ_symm hQ_supp hQ_psd hU_supp hU_even hU_odd
  have hTotal : (∑ J2 : Fin (3 * n + 1), if J2.1 % 2 = n % 2 then
        ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (CZ J2 a b : ℝ) * Z_J J2 a b else 0) =
      (y0 : ℝ) * 8 +
      (∑ J2 : Fin (3 * n + 1), ∑ a : Fin (n + 1),
        if IsValidPair3 n J2.1 a.1 then
          (((∑ l : Fin (n + 1), mu_A l * F_mat l a) / 2 : ℚ) : ℝ) *
            ((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) * Z_J J2 a a else 0) +
      (∑ J2 : Fin (3 * n + 1), ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (((∑ c : Fin (n + 1), W_eq13 c a J2 * Rp J2 c b) - W_eq13 b a J2 / 2 : ℚ) : ℝ) * Z_J J2 a b) -
      (∑ J2 : Fin (3 * n + 1), ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        ((if a.1 ≤ b.1 then U_ppt a b J2 else U_ppt b a J2 : ℚ) : ℝ) * Z_J J2 a b) := by
    have hdrop_par : (∑ J2 : Fin (3 * n + 1), if J2.1 % 2 = n % 2 then
          ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (CZ J2 a b : ℝ) * Z_J J2 a b else 0) =
        ∑ J2 : Fin (3 * n + 1), ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (CZ J2 a b : ℝ) * Z_J J2 a b := by
      refine Finset.sum_congr rfl (fun J2 _ => ?_)
      split_ifs with hpar
      · rfl
      · symm; exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by
          dsimp only [Z_J]; rw [hZJ_par J2 a b hpar, mul_zero]))
    rw [hdrop_par, ← hTrace_piece, Finset.mul_sum]
    have hdiag_split : (∑ J2 : Fin (3 * n + 1), ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        ((if a = b ∧ IsValidPair3 n J2.1 a.1 then
          (y0 + (∑ l : Fin (n + 1), mu_A l * F_mat l a) / 2) * ((J2.1 + 1 : ℕ) : ℚ) * d J2 a else 0 : ℚ) : ℝ) *
          Z_J J2 a b) =
        (∑ J2 : Fin (3 * n + 1), (y0 : ℝ) * ∑ a : Fin (n + 1),
          if IsValidPair3 n J2.1 a.1 then ((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) * Z_J J2 a a else 0) +
        (∑ J2 : Fin (3 * n + 1), ∑ a : Fin (n + 1),
          if IsValidPair3 n J2.1 a.1 then
            (((∑ l : Fin (n + 1), mu_A l * F_mat l a) / 2 : ℚ) : ℝ) *
              ((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) * Z_J J2 a a else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun J2 _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_eq_single a]
      · by_cases hv : IsValidPair3 n J2.1 a.1
        · simp [hv]; ring
        · simp [hv]
      · intro b _ hne; simp [Ne.symm hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [← hdiag_split]
    have hterm_CZ : ∀ J2 a b, (CZ J2 a b : ℝ) * Z_J J2 a b =
        ((if a = b ∧ IsValidPair3 n J2.1 a.1 then
          (y0 + (∑ l : Fin (n + 1), mu_A l * F_mat l a) / 2) * ((J2.1 + 1 : ℕ) : ℚ) * d J2 a else 0 : ℚ) : ℝ) *
          Z_J J2 a b +
        (((∑ c : Fin (n + 1), W_eq13 c a J2 * Rp J2 c b) - W_eq13 b a J2 / 2 : ℚ) : ℝ) * Z_J J2 a b -
        ((if a.1 ≤ b.1 then U_ppt a b J2 else U_ppt b a J2 : ℚ) : ℝ) * Z_J J2 a b := by
      intro J2 a b; dsimp only [CZ, dualCZ, mu_A]
      simp only [Rat.cast_sub, Rat.cast_add]; ring
    simp_rw [hterm_CZ, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hy0R : (y0 : ℝ) < 0 := by exact_mod_cast hy0_neg
  have hcontra : ∀ (a b c d e f : ℝ), 0 ≤ a → a = b → b = c * 8 + d + e - f →
      d ≤ 0 → e = 0 → 0 ≤ f → c < 0 → False := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by linarith
  exact hcontra _ _ _ _ _ _ hLHS_nonneg hStat_sum hTotal hScalar_le hEq13_zero hPPT_nonneg hy0R

end PIQEC.Lower.ThreeCopy
