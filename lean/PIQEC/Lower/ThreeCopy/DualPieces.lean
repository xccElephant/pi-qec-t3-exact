import PIQEC.Lower.SU2Enumerators
import PIQEC.Lower.ThreeCopy.PolyL3
import PIQEC.Lower.ThreeCopy.Swap23Unique

/-!
# Modular Helpers for the 3-Copy `SU(2)` + PPT Soundness Bridge

Splits the heavy steps of `no_pi_code_of_three_copy_cert` into small independent lemmas so
every file compiles fast with low memory footprint:
1. `momentZ` + `momentZ_symm` + `momentZ_par_ne`
2. `codeSeed3`: builds `v, P, P3, P3_tr, A1, A2, H_op` and proves `hS3_P3` & `hHJ_pos_supp`
3. `seed_momentZ_reconstruct`: proves `Z_J = (1/6) ∑_g push G_g H_J`
4. `stat_pullback_sum`: proves `∑ S_J * H_J = ∑ CZ * Z_J`
-/

namespace PIQEC.Lower.ThreeCopy

open Matrix PIQEC.Lower

/-- Normalized real 3-copy moment matrix `M_J[a, b] = Re(Tr(M E3 J2 b a) / ((J2+1) √(d_a d_b)))`. -/
noncomputable def momentZ (n : ℕ) (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ)
    (M : Matrix (Idx3 n) (Idx3 n) ℂ) (J2 : Fin (3 * n + 1)) (a b : Fin (n + 1)) : ℝ :=
  if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 then
    ((M * E3 n J2.1 b.1 a.1).trace /
      (((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ))).re
  else 0

lemma momentZ_symm {n : ℕ} (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ)
    (M : Matrix (Idx3 n) (Idx3 n) ℂ) (hM : Mᴴ = M)
    (J2 : Fin (3 * n + 1)) (a b : Fin (n + 1)) :
    momentZ n d M J2 a b = momentZ n d M J2 b a := by
  dsimp only [momentZ]
  by_cases hv : IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1
  · rw [if_pos hv, if_pos ⟨hv.2, hv.1⟩]
    have hconj : star ((M * E3 n J2.1 b.1 a.1).trace) = (M * E3 n J2.1 a.1 b.1).trace := by
      have htr : ∀ X : Matrix (Idx3 n) (Idx3 n) ℂ, Xᴴ.trace = star X.trace := fun X => by
        simp [Matrix.trace, Matrix.diag, star_sum]
      rw [← htr, Matrix.conjTranspose_mul, hM, E3_conjTranspose, Matrix.trace_mul_comm]
    have hden : ((((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ))) =
        ((((J2.1 + 1 : ℕ) : ℝ) * Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    have hden2 : ((((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 b : ℝ) * (d J2 a : ℝ)) : ℝ) : ℂ))) =
        ((((J2.1 + 1 : ℕ) : ℝ) * Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ) := by
      rw [mul_comm (d J2 b : ℝ)]; push_cast; rfl
    rw [hden, hden2, Complex.div_ofReal_re, Complex.div_ofReal_re, ← hconj, Complex.star_def, Complex.conj_re]
  · rw [if_neg hv, if_neg (fun h => hv ⟨h.2, h.1⟩)]

lemma momentZ_par_ne {n : ℕ} (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ)
    (M : Matrix (Idx3 n) (Idx3 n) ℂ) (J2 : Fin (3 * n + 1)) (a b : Fin (n + 1))
    (hne : J2.1 % 2 ≠ n % 2) : momentZ n d M J2 a b = 0 := by
  dsimp only [momentZ]; rw [if_neg (fun h => hne h.1.2.1)]

/-- Bundled 3-copy projector & `S₃` seed data constructed from an `IsAdmissiblePICode n t`. -/
structure CodeSeed3 (n t : ℕ) (code : IsAdmissiblePICode n t) where
  v : Fin 2 → Fin (n + 1) → ℂ
  hv : ∀ a : Fin 2, dickeEmbed (v a) = code.c a
  P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  hP_def : P = Matrix.of (fun i j => v 0 i * star (v 0 j) + v 1 i * star (v 1 j))
  hP_herm : Pᴴ = P
  hP_tr : P.trace = 2
  hP_sq : P * P = P
  P3 : Matrix (Idx3 n) (Idx3 n) ℂ
  hP3_def : P3 = kron2 (kron P P) P
  hP3_herm : P3ᴴ = P3
  hP3_sq : P3 * P3 = P3
  hP3_tr : P3.trace = 8
  P3_tr : Matrix (Idx3 n) (Idx3 n) ℂ
  hP3tr_def : P3_tr = partialTimeRev3 n P3
  hP3tr_herm : P3_trᴴ = P3_tr
  hP3tr_sq : P3_tr * P3_tr = P3_tr
  A1 : Matrix (Idx3 n) (Idx3 n) ℂ
  A2 : Matrix (Idx3 n) (Idx3 n) ℂ
  H_op : Matrix (Idx3 n) (Idx3 n) ℂ
  hHop_def : H_op = A1ᴴ * A1 + (2 : ℂ) • (A2ᴴ * A2)
  hS3_P3 :
    let g0 : Matrix (Idx3 n) (Idx3 n) ℂ := 1
    let g1 : Matrix (Idx3 n) (Idx3 n) ℂ := swap12 n
    let g2 : Matrix (Idx3 n) (Idx3 n) ℂ := swap23 n
    let g3 : Matrix (Idx3 n) (Idx3 n) ℂ := swap12 n * swap23 n
    let g4 : Matrix (Idx3 n) (Idx3 n) ℂ := swap23 n * swap12 n
    let g5 : Matrix (Idx3 n) (Idx3 n) ℂ := swap12 n * swap23 n * swap12 n
    ((1 : ℂ) / 6) •
      (g0 * H_op * g0ᴴ + g1 * H_op * g1ᴴ + g2 * H_op * g2ᴴ +
       g3 * H_op * g3ᴴ + g4 * H_op * g4ᴴ + g5 * H_op * g5ᴴ) = P3
  hHop_pos_supp : ∀ (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ) (J2 : Fin (3 * n + 1)) (r c : Fin (n + 1)),
    (¬ (IsValidPair3 n J2.1 r.1 ∧ IsValidPair3 n J2.1 c.1) ∨
      (n - r.1) % 2 ≠ 0 ∨ (n - c.1) % 2 ≠ 0) → momentZ n d H_op J2 r c = 0

lemma exists_codeSeed3 {n t : ℕ} (code : IsAdmissiblePICode n t) : Nonempty (CodeSeed3 n t code) := by
  obtain ⟨v₀, hv₀⟩ := exists_dickeEmbed_of_isSymmetric (code.sym 0)
  obtain ⟨v₁, hv₁⟩ := exists_dickeEmbed_of_isSymmetric (code.sym 1)
  let v : Fin 2 → Fin (n + 1) → ℂ := fun a => if a = 0 then v₀ else v₁
  have hv : ∀ a : Fin 2, dickeEmbed (v a) = code.c a := by
    intro a; fin_cases a <;> simpa [v] using ‹_›
  have hv_orth : ∀ a b : Fin 2, vecInner (v a) (v b) = if a = b then 1 else 0 := by
    intro a b; unfold vecInner; rw [← dickeEmbed_innerProd, hv a, hv b, code.orthonormal a b]
  let R (a b : Fin 2) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j => v a i * star (v b j)
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j => v 0 i * star (v 0 j) + v 1 i * star (v 1 j)
  have hP_eq : P = R 0 0 + R 1 1 := by ext i j; rfl
  have hP_herm : Pᴴ = P := by
    ext i j; simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply, star_add, star_mul', star_star]; ring
  have hP_tr : P.trace = 2 := by
    have htrR : ∀ a : Fin 2, (R a a).trace = 1 := by
      intro a; have h := hv_orth a a; simp only [↓reduceIte, vecInner] at h
      simp only [Matrix.trace, Matrix.diag, R, Matrix.of_apply]
      rw [← h]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hP_eq, Matrix.trace_add, htrR 0, htrR 1]; norm_num
  have hP_sq : P * P = P := by
    have hRR : ∀ a b : Fin 2, R a a * R b b = if a = b then R a a else 0 := by
      intro a b; ext i j; simp only [Matrix.mul_apply, R, Matrix.of_apply]
      have hpull : (∑ k : Fin (n + 1), v a i * star (v a k) * (v b k * star (v b j))) =
          v a i * star (v b j) * vecInner (v a) (v b) := by
        unfold vecInner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [hpull, hv_orth a b]; by_cases hab : a = b <;> simp [hab]
    rw [hP_eq]; simp only [Matrix.add_mul, Matrix.mul_add, hRR, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
  let P3 : Matrix (Idx3 n) (Idx3 n) ℂ := kron2 (kron P P) P
  have hP3_herm : P3ᴴ = P3 := by
    dsimp only [P3]; rw [kron2_conjTranspose, kron_conjTranspose, hP_herm]
  have hP3_sq : P3 * P3 = P3 := by
    dsimp only [P3]; rw [kron2_mul, kron_mul, hP_sq]
  have hP3_tr : P3.trace = 8 := by
    dsimp only [P3]; rw [kron2_trace, kron_trace, hP_tr]; norm_num
  have hP3_sw12 : swap12 n * P3 = P3 * swap12 n := by
    have hswPP : swapMat (Fin (n + 1)) * kron P P = kron P P * swapMat (Fin (n + 1)) := by
      rw [← Matrix.mul_one (swapMat (Fin (n + 1)) * kron P P), ← swapMat_mul_self,
        ← Matrix.mul_assoc, swapMat_mul_kron]
    dsimp only [P3, swap12]; rw [kron2_mul, kron2_mul, hswPP, Matrix.one_mul, Matrix.mul_one]
  have hP3_sw23 : swap23 n * P3 = P3 * swap23 n := swap23_mul_kron3 P P P
  have hP3_sw13 : swap13 n * P3 = P3 * swap13 n := swap13_mul_kron3 P P P
  -- Time-reversed `P3_tr := Θ₃(P3)` is also a Hermitian projector!
  let Qtr : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := timeRevOp n P
  have hQtr_herm : Qtrᴴ = Qtr := by
    dsimp only [Qtr, timeRevOp]
    have hPT_H : (Pᵀ)ᴴ = Pᵀ := by
      ext i j; have h := congrFun (congrFun hP_herm j) i
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hPT_H, Matrix.mul_assoc]
  have hQtr_sq : Qtr * Qtr = Qtr := by
    dsimp only [Qtr, timeRevOp]
    have hPT_sq : Pᵀ * Pᵀ = Pᵀ := by rw [← Matrix.transpose_mul, hP_sq]
    calc timeRevMat n * Pᵀ * (timeRevMat n)ᴴ * (timeRevMat n * Pᵀ * (timeRevMat n)ᴴ)
        = timeRevMat n * Pᵀ * ((timeRevMat n)ᴴ * timeRevMat n) * Pᵀ * (timeRevMat n)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = timeRevMat n * (Pᵀ * Pᵀ) * (timeRevMat n)ᴴ := by
            rw [timeRevMat_conjTranspose_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = timeRevMat n * Pᵀ * (timeRevMat n)ᴴ := by rw [hPT_sq]
  let P3_tr : Matrix (Idx3 n) (Idx3 n) ℂ := partialTimeRev3 n P3
  have hP3tr_eq : P3_tr = kron2 (kron P P) Qtr := partialTimeRev3_kron2 n (kron P P) P
  have hP3tr_herm : P3_trᴴ = P3_tr := by
    rw [hP3tr_eq, kron2_conjTranspose, kron_conjTranspose, hP_herm, hQtr_herm]
  have hP3tr_sq : P3_tr * P3_tr = P3_tr := by
    rw [hP3tr_eq, kron2_mul, kron_mul, hP_sq, hQtr_sq]
  -- S₃ operators & pigeonhole `P_sign3 * P3 = 0`:
  have hbraid : swap12 n * swap23 n * swap12 n = swap23 n * swap12 n * swap23 n := by
    rw [swap12_mul_swap23_mul_swap12, swap23_mul_swap12_mul_swap23]
  obtain ⟨hPtriv_sq, hPstd_sq, hPsign_d, hPsign_r, hPsign_drd, hPtriv_12, hPstd_12, hS3_rec⟩ :=
    s3_seed_identity (swap12 n) (swap23 n) (swap12_mul_self n) (swap23_mul_self n) hbraid
  let P_triv : Matrix (Idx3 n) (Idx3 n) ℂ :=
    ((1 : ℂ) / 6) • (1 + swap12 n + swap23 n + swap12 n * swap23 n * swap12 n +
      swap12 n * swap23 n + swap23 n * swap12 n)
  let P_sign : Matrix (Idx3 n) (Idx3 n) ℂ :=
    ((1 : ℂ) / 6) • (1 - swap12 n - swap23 n - swap12 n * swap23 n * swap12 n +
      swap12 n * swap23 n + swap23 n * swap12 n)
  let P_std : Matrix (Idx3 n) (Idx3 n) ℂ := 1 - P_triv - P_sign
  let P12p : Matrix (Idx3 n) (Idx3 n) ℂ := ((1 : ℂ) / 2) • (1 + swap12 n)
  have hPsign_P3 : P_sign * P3 = 0 := by
    have hP3_exp : P3 = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, kron2 (kron (R a a) (R b b)) (R c c) := by
      dsimp only [P3]; rw [hP_eq]
      simp only [kron_add_left, kron_add_right, kron2_add_left, kron2_add_right, Fin.sum_univ_two]; abel
    rw [hP3_exp, Matrix.mul_sum]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [Matrix.mul_sum]; refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [Matrix.mul_sum]; refine Finset.sum_eq_zero (fun c _ => ?_)
    have h12_eq : ∀ u w, swap12 n * kron2 (kron (R u u) (R u u)) (R w w) = kron2 (kron (R u u) (R u u)) (R w w) := by
      intro u w; ext ⟨⟨i1, i2⟩, i3⟩ ⟨⟨j1, j2⟩, j3⟩
      rw [Matrix.mul_apply]
      let k₀ : Idx3 n := ((i2, i1), i3)
      rw [Finset.sum_eq_single k₀]
      · simp only [swap12, kron2, kron, swapMat, R, Matrix.of_apply, Matrix.one_apply, k₀, and_self,
          ↓reduceIte, mul_one, one_mul]; ring
      · intro ⟨⟨x, y⟩, z⟩ _ hne
        have : ¬ ((i1 = y ∧ i2 = x) ∧ i3 = z) := fun ⟨⟨h1, h2⟩, h3⟩ => hne (by simp [k₀, h1, h2, h3])
        simp only [swap12, kron2, swapMat, Matrix.of_apply, Matrix.one_apply]
        split_ifs with h1 h2
        · exact (this ⟨h1, h2⟩).elim
        · simp
        · simp
        · simp
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have h23_eq : ∀ u w, swap23 n * kron2 (kron (R u u) (R w w)) (R w w) = kron2 (kron (R u u) (R w w)) (R w w) := by
      intro u w; ext ⟨⟨i1, i2⟩, i3⟩ ⟨⟨j1, j2⟩, j3⟩
      rw [Matrix.mul_apply]
      let k₀ : Idx3 n := ((i1, i3), i2)
      rw [Finset.sum_eq_single k₀]
      · simp only [swap23, kron2, kron, R, Matrix.of_apply, k₀, and_self, ↓reduceIte, one_mul]; ring
      · intro ⟨⟨x, y⟩, z⟩ _ hne
        have : ¬ (i1 = x ∧ i2 = z ∧ i3 = y) := fun ⟨h1, h2, h3⟩ => hne (by simp [k₀, h1, h2, h3])
        simp [swap23, this]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have h13_eq : ∀ u w, (swap12 n * swap23 n * swap12 n) * kron2 (kron (R u u) (R w w)) (R u u) =
        kron2 (kron (R u u) (R w w)) (R u u) := by
      intro u w; rw [swap12_mul_swap23_mul_swap12]
      ext ⟨⟨i1, i2⟩, i3⟩ ⟨⟨j1, j2⟩, j3⟩
      rw [Matrix.mul_apply]
      let k₀ : Idx3 n := ((i3, i2), i1)
      rw [Finset.sum_eq_single k₀]
      · simp only [swap13, kron2, kron, R, Matrix.of_apply, k₀, and_self, ↓reduceIte, one_mul]; ring
      · intro ⟨⟨x, y⟩, z⟩ _ hne
        have : ¬ (i1 = z ∧ i2 = y ∧ i3 = x) := fun ⟨h1, h2, h3⟩ => hne (by simp [k₀, h1, h2, h3])
        simp [swap13, this]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hkill : ∀ (g M : Matrix (Idx3 n) (Idx3 n) ℂ), P_sign * (1 + g) = 0 → g * M = M → P_sign * M = 0 := by
      intro g M hg hM
      have h2 : (2 : ℂ) • (P_sign * M) = 0 := by
        calc (2 : ℂ) • (P_sign * M) = P_sign * M + P_sign * (g * M) := by rw [hM, two_smul]
          _ = P_sign * (1 + g) * M := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
          _ = 0 := by rw [hg, Matrix.zero_mul]
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    fin_cases a <;> fin_cases b <;> fin_cases c
    · exact hkill _ _ hPsign_d (h12_eq 0 0)
    · exact hkill _ _ hPsign_d (h12_eq 0 1)
    · exact hkill _ _ hPsign_drd (h13_eq 0 1)
    · exact hkill _ _ hPsign_r (h23_eq 0 1)
    · exact hkill _ _ hPsign_r (h23_eq 1 0)
    · exact hkill _ _ hPsign_drd (h13_eq 1 0)
    · exact hkill _ _ hPsign_d (h12_eq 1 0)
    · exact hkill _ _ hPsign_d (h12_eq 1 1)
  -- Construct `H_op := P12p * (P_triv + 2 • P_std) * P3 * P12p = A₁ᴴ A₁ + 2 • (A₂ᴴ A₂)`!
  let A1 : Matrix (Idx3 n) (Idx3 n) ℂ := P3 * P_triv * P12p
  let A2 : Matrix (Idx3 n) (Idx3 n) ℂ := P3 * P_std * P12p
  let H_op : Matrix (Idx3 n) (Idx3 n) ℂ := A1ᴴ * A1 + (2 : ℂ) • (A2ᴴ * A2)
  have hP12p_H : P12pᴴ = P12p := by
    dsimp only [P12p]; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      swap12_conjTranspose]; simp
  have hadd_sw : ∀ (A B C : Matrix (Idx3 n) (Idx3 n) ℂ), A + B + C = A + C + B :=
    fun A B C => by rw [add_assoc, add_comm B C, ← add_assoc]
  have hPtriv_H : P_trivᴴ = P_triv := by
    dsimp only [P_triv]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_one, swap12_conjTranspose, swap23_conjTranspose]
    apply congrArg₂ (· • ·)
    · simp
    · simp only [Matrix.mul_assoc]; exact hadd_sw _ _ _
  have hPsign_H : P_signᴴ = P_sign := by
    dsimp only [P_sign]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_one, swap12_conjTranspose, swap23_conjTranspose]
    apply congrArg₂ (· • ·)
    · simp
    · simp only [Matrix.mul_assoc]; exact hadd_sw _ _ _
  have hPstd_H : P_stdᴴ = P_std := by
    dsimp only [P_std]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPtriv_H, hPsign_H]
  have hP3_Ptriv : P_triv * P3 = P3 * P_triv := by
    dsimp only [P_triv]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    apply congrArg (((1 : ℂ) / 6) • ·)
    have h123 : (swap12 n * swap23 n) * P3 = P3 * (swap12 n * swap23 n) := by
      rw [Matrix.mul_assoc, hP3_sw23, ← Matrix.mul_assoc, hP3_sw12, Matrix.mul_assoc]
    have h231 : (swap23 n * swap12 n) * P3 = P3 * (swap23 n * swap12 n) := by
      rw [Matrix.mul_assoc, hP3_sw12, ← Matrix.mul_assoc, hP3_sw23, Matrix.mul_assoc]
    have h13' : (swap12 n * swap23 n * swap12 n) * P3 = P3 * (swap12 n * swap23 n * swap12 n) := by
      rw [swap12_mul_swap23_mul_swap12, hP3_sw13]
    rw [hP3_sw12, hP3_sw23, h123, h231, h13']
  have hP3_Psign : P_sign * P3 = P3 * P_sign := by
    dsimp only [P_sign]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    apply congrArg (((1 : ℂ) / 6) • ·)
    have h123 : (swap12 n * swap23 n) * P3 = P3 * (swap12 n * swap23 n) := by
      rw [Matrix.mul_assoc, hP3_sw23, ← Matrix.mul_assoc, hP3_sw12, Matrix.mul_assoc]
    have h231 : (swap23 n * swap12 n) * P3 = P3 * (swap23 n * swap12 n) := by
      rw [Matrix.mul_assoc, hP3_sw12, ← Matrix.mul_assoc, hP3_sw23, Matrix.mul_assoc]
    have h13' : (swap12 n * swap23 n * swap12 n) * P3 = P3 * (swap12 n * swap23 n * swap12 n) := by
      rw [swap12_mul_swap23_mul_swap12, hP3_sw13]
    rw [hP3_sw12, hP3_sw23, h123, h231, h13']
  have hP3_Pstd : P_std * P3 = P3 * P_std := by
    dsimp only [P_std]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP3_Ptriv, hP3_Psign]
  have hP3_P12p : P12p * P3 = P3 * P12p := by
    dsimp only [P12p]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hP3_sw12]
  have hHop_eq : H_op = (P12p * (P_triv + (2 : ℂ) • P_std) * P12p) * P3 := by
    have h1 : A1ᴴ * A1 = P12p * P_triv * P12p * P3 := by
      dsimp only [A1]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP12p_H, hPtriv_H, hP3_herm]
      calc P12p * (P_triv * P3) * (P3 * P_triv * P12p)
          = P12p * P_triv * (P3 * P3) * P_triv * P12p := by simp only [Matrix.mul_assoc]
        _ = P12p * (P_triv * P_triv) * P3 * P12p := by rw [hP3_sq, Matrix.mul_assoc (P12p * P_triv), ← hP3_Ptriv]; simp only [Matrix.mul_assoc]
        _ = P12p * P_triv * P12p * P3 := by rw [hPtriv_sq, Matrix.mul_assoc (P12p * P_triv), ← hP3_P12p, ← Matrix.mul_assoc]
    have h2 : A2ᴴ * A2 = P12p * P_std * P12p * P3 := by
      dsimp only [A2]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP12p_H, hPstd_H, hP3_herm]
      calc P12p * (P_std * P3) * (P3 * P_std * P12p)
          = P12p * P_std * (P3 * P3) * P_std * P12p := by simp only [Matrix.mul_assoc]
        _ = P12p * (P_std * P_std) * P3 * P12p := by rw [hP3_sq, Matrix.mul_assoc (P12p * P_std), ← hP3_Pstd]; simp only [Matrix.mul_assoc]
        _ = P12p * P_std * P12p * P3 := by rw [hPstd_sq, Matrix.mul_assoc (P12p * P_std), ← hP3_P12p, ← Matrix.mul_assoc]
    dsimp only [H_op]; rw [h1, h2]
    simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc]
  -- Seed reconstruction in operator space: `(1/6) ∑_{g ∈ S₃} g * H_op * gᴴ = P3`!
  let g0 : Matrix (Idx3 n) (Idx3 n) ℂ := 1
  let g1 : Matrix (Idx3 n) (Idx3 n) ℂ := swap12 n
  let g2 : Matrix (Idx3 n) (Idx3 n) ℂ := swap23 n
  let g3 : Matrix (Idx3 n) (Idx3 n) ℂ := swap12 n * swap23 n
  let g4 : Matrix (Idx3 n) (Idx3 n) ℂ := swap23 n * swap12 n
  let g5 : Matrix (Idx3 n) (Idx3 n) ℂ := swap12 n * swap23 n * swap12 n
  have hS3_P3 : ((1 : ℂ) / 6) •
      (g0 * H_op * g0ᴴ + g1 * H_op * g1ᴴ + g2 * H_op * g2ᴴ +
       g3 * H_op * g3ᴴ + g4 * H_op * g4ᴴ + g5 * H_op * g5ᴴ) = P3 := by
    have hg0H : g0ᴴ = 1 := Matrix.conjTranspose_one
    have hg1H : g1ᴴ = swap12 n := swap12_conjTranspose n
    have hg2H : g2ᴴ = swap23 n := swap23_conjTranspose n
    have hg3H : g3ᴴ = swap23 n * swap12 n := by
      dsimp only [g3]; rw [Matrix.conjTranspose_mul, swap12_conjTranspose, swap23_conjTranspose]
    have hg4H : g4ᴴ = swap12 n * swap23 n := by
      dsimp only [g4]; rw [Matrix.conjTranspose_mul, swap12_conjTranspose, swap23_conjTranspose]
    have hg5H : g5ᴴ = swap12 n * swap23 n * swap12 n := by
      dsimp only [g5]; rw [swap12_mul_swap23_mul_swap12, swap13_conjTranspose]
    have hgP3 : ∀ g : Matrix (Idx3 n) (Idx3 n) ℂ, P3 * g = g * P3 →
        g * H_op * gᴴ = (g * (P12p * (P_triv + (2 : ℂ) • P_std) * P12p) * gᴴ) * P3 := by
      intro g hg
      have hgH : P3 * gᴴ = gᴴ * P3 := by
        have h := congrArg Matrix.conjTranspose hg
        simpa [Matrix.conjTranspose_mul, hP3_herm] using h.symm
      rw [hHop_eq]
      calc g * ((P12p * (P_triv + (2 : ℂ) • P_std) * P12p) * P3) * gᴴ
          = g * (P12p * (P_triv + (2 : ℂ) • P_std) * P12p) * (P3 * gᴴ) := by simp only [Matrix.mul_assoc]
        _ = (g * (P12p * (P_triv + (2 : ℂ) • P_std) * P12p) * gᴴ) * P3 := by rw [hgH]; simp only [Matrix.mul_assoc]
    have hc0 : P3 * g0 = g0 * P3 := by simp [g0]
    have hc1 : P3 * g1 = g1 * P3 := hP3_sw12.symm
    have hc2 : P3 * g2 = g2 * P3 := hP3_sw23.symm
    have hc3 : P3 * g3 = g3 * P3 := by
      dsimp only [g3]; rw [← Matrix.mul_assoc, ← hP3_sw12, Matrix.mul_assoc, ← hP3_sw23, ← Matrix.mul_assoc]
    have hc4 : P3 * g4 = g4 * P3 := by
      dsimp only [g4]; rw [← Matrix.mul_assoc, ← hP3_sw23, Matrix.mul_assoc, ← hP3_sw12, ← Matrix.mul_assoc]
    have hc5 : P3 * g5 = g5 * P3 := by
      dsimp only [g5]; rw [swap12_mul_swap23_mul_swap12, hP3_sw13.symm]
    rw [hgP3 g0 hc0, hgP3 g1 hc1, hgP3 g2 hc2, hgP3 g3 hc3, hgP3 g4 hc4, hgP3 g5 hc5,
      hg0H, hg1H, hg2H, hg3H, hg4H, hg5H]
    simp only [← Matrix.add_mul, ← smul_mul_assoc]
    change (((1 : ℂ) / 6) • _) * P3 = P3
    rw [hS3_rec, Matrix.sub_mul, Matrix.one_mul, hPsign_P3, sub_zero]
  have hHop_pos_supp : ∀ (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ) (J2 : Fin (3 * n + 1)) (r c : Fin (n + 1)),
      (¬ (IsValidPair3 n J2.1 r.1 ∧ IsValidPair3 n J2.1 c.1) ∨
        (n - r.1) % 2 ≠ 0 ∨ (n - c.1) % 2 ≠ 0) → momentZ n d H_op J2 r c = 0 := by
    intro d J2 r c hbad
    dsimp only [momentZ]
    rcases hbad with hnv | hr | hc
    · rw [if_neg hnv]
    · split_ifs with hv
      · have hP12_0 : proj3Opt n J2.1 r.1 * P12p = 0 := by
          dsimp only [P12p]; rw [mul_smul_comm, Matrix.mul_add, Matrix.mul_one, proj3Opt_mul_swap12]
          have hp : (-1 : ℂ) ^ (n - r.1) = -1 := by
            rcases Nat.even_or_odd' (n - r.1) with ⟨k, hk | hk⟩
            · omega
            · rw [hk, pow_add, pow_mul]; norm_num
          rw [hp, neg_one_smul, add_neg_cancel, smul_zero]
        have htr0 : (H_op * E3 n J2.1 c.1 r.1).trace = 0 := by
          rw [hHop_eq, ← E3_right_proj n J2.1 c.1 r.1]
          calc ((P12p * (P_triv + (2 : ℂ) • P_std) * P12p) * P3 * (E3 n J2.1 c.1 r.1 * proj3Opt n J2.1 r.1)).trace
              = (proj3Opt n J2.1 r.1 * P12p * ((P_triv + (2 : ℂ) • P_std) * P12p * P3 * E3 n J2.1 c.1 r.1)).trace := by
                  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (proj3Opt n J2.1 r.1)]; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hP12_0]; simp
        rw [htr0, zero_div, Complex.zero_re]
      · rfl
    · split_ifs with hv
      · have hP12_0 : P12p * proj3Opt n J2.1 c.1 = 0 := by
          dsimp only [P12p]; rw [smul_mul_assoc, Matrix.add_mul, Matrix.one_mul, swap12_mul_proj3Opt]
          have hp : (-1 : ℂ) ^ (n - c.1) = -1 := by
            rcases Nat.even_or_odd' (n - c.1) with ⟨k, hk | hk⟩
            · omega
            · rw [hk, pow_add, pow_mul]; norm_num
          rw [hp, neg_one_smul, add_neg_cancel, smul_zero]
        have htr0 : (H_op * E3 n J2.1 c.1 r.1).trace = 0 := by
          rw [hHop_eq, ← E3_left_proj n J2.1 c.1 r.1]
          have hP3_comm : (P12p * (P_triv + (2 : ℂ) • P_std) * P12p) * P3 =
              P3 * (P12p * (P_triv + (2 : ℂ) • P_std)) * P12p := by
            have hcomm2 : (P_triv + (2 : ℂ) • P_std) * P3 = P3 * (P_triv + (2 : ℂ) • P_std) := by
              simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, hP3_Ptriv, hP3_Pstd]
            calc (P12p * (P_triv + (2 : ℂ) • P_std) * P12p) * P3
                = P12p * (P_triv + (2 : ℂ) • P_std) * (P12p * P3) := by simp only [Matrix.mul_assoc]
              _ = P12p * (P_triv + (2 : ℂ) • P_std) * (P3 * P12p) := by rw [hP3_P12p]
              _ = P12p * ((P_triv + (2 : ℂ) • P_std) * P3) * P12p := by simp only [Matrix.mul_assoc]
              _ = P12p * (P3 * (P_triv + (2 : ℂ) • P_std)) * P12p := by rw [hcomm2]
              _ = (P12p * P3) * (P_triv + (2 : ℂ) • P_std) * P12p := by simp only [Matrix.mul_assoc]
              _ = (P3 * P12p) * (P_triv + (2 : ℂ) • P_std) * P12p := by rw [hP3_P12p]
              _ = P3 * (P12p * (P_triv + (2 : ℂ) • P_std)) * P12p := by simp only [Matrix.mul_assoc]
          rw [hP3_comm]
          calc (P3 * (P12p * (P_triv + (2 : ℂ) • P_std)) * P12p * (proj3Opt n J2.1 c.1 * E3 n J2.1 c.1 r.1)).trace
              = (P3 * (P12p * (P_triv + (2 : ℂ) • P_std)) * (P12p * proj3Opt n J2.1 c.1) * E3 n J2.1 c.1 r.1).trace := by
                  simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hP12_0]; simp
        rw [htr0, zero_div, Complex.zero_re]
      · rfl
  exact ⟨{
    v := v, hv := hv, P := P, hP_def := rfl, hP_herm := hP_herm, hP_tr := hP_tr, hP_sq := hP_sq,
    P3 := P3, hP3_def := rfl, hP3_herm := hP3_herm, hP3_sq := hP3_sq, hP3_tr := hP3_tr,
    P3_tr := P3_tr, hP3tr_def := rfl, hP3tr_herm := hP3tr_herm, hP3tr_sq := hP3tr_sq,
    A1 := A1, A2 := A2, H_op := H_op, hHop_def := rfl,
    hS3_P3 := hS3_P3, hHop_pos_supp := hHop_pos_supp
  }⟩

/-- Step 1: Positivity of `∑ S_J * H_J` from `H_op = A1ᴴ A1 + 2 • A2ᴴ A2` and `S_J ≽ 0`. -/
lemma seed_lhs_nonneg {n : ℕ}
    (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ)
    (hd_pos : ∀ J2 a, IsValidPair3 n J2.1 a.1 → 0 < d J2 a)
    (A1 A2 H_op : Matrix (Idx3 n) (Idx3 n) ℂ)
    (hHop_def : H_op = A1ᴴ * A1 + (2 : ℂ) • (A2ᴴ * A2))
    (S_J : Fin (3 * n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ)
    (hSJ_psd : ∀ J2 : Fin (3 * n + 1), J2.1 % 2 = n % 2 →
      ∀ x : Fin (n + 1) → ℝ, 0 ≤ ∑ r : Fin (n + 1), ∑ c : Fin (n + 1), x r * (S_J J2 r c : ℝ) * x c) :
    0 ≤ ∑ J2 : Fin (3 * n + 1), if J2.1 % 2 = n % 2 then
      ∑ r : Fin (n + 1), ∑ c : Fin (n + 1), (S_J J2 r c : ℝ) * momentZ n d H_op J2 r c else 0 := by
  refine Finset.sum_nonneg (fun J2 _ => ?_)
  split_ifs with hpar
  · have h1 := trace_psd_mul_moment_nonneg J2 hpar (fun a => (d J2 a : ℝ))
      (fun a ha => by exact_mod_cast hd_pos J2 a ha) A1 (fun r c => (S_J J2 r c : ℝ)) (hSJ_psd J2 hpar)
    have h2 := trace_psd_mul_moment_nonneg J2 hpar (fun a => (d J2 a : ℝ))
      (fun a ha => by exact_mod_cast hd_pos J2 a ha) A2 (fun r c => (S_J J2 r c : ℝ)) (hSJ_psd J2 hpar)
    have hsplit : (∑ r : Fin (n + 1), ∑ c : Fin (n + 1), (S_J J2 r c : ℝ) * momentZ n d H_op J2 r c) =
        (∑ r : Fin (n + 1), ∑ c : Fin (n + 1), (S_J J2 r c : ℝ) *
          if IsValidPair3 n J2.1 r.1 ∧ IsValidPair3 n J2.1 c.1 then
            ((A1ᴴ * A1 * E3 n J2.1 c.1 r.1).trace /
              (((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 r : ℝ) * (d J2 c : ℝ)) : ℝ) : ℂ))).re else 0) +
        2 * (∑ r : Fin (n + 1), ∑ c : Fin (n + 1), (S_J J2 r c : ℝ) *
          if IsValidPair3 n J2.1 r.1 ∧ IsValidPair3 n J2.1 c.1 then
            ((A2ᴴ * A2 * E3 n J2.1 c.1 r.1).trace /
              (((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 r : ℝ) * (d J2 c : ℝ)) : ℝ) : ℂ))).re else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      dsimp only [momentZ]; rw [hHop_def]
      split_ifs with hv
      · rw [Matrix.add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, add_div]
        have h2c : (2 : ℂ) * (A2ᴴ * A2 * E3 n J2.1 c.1 r.1).trace /
            (((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 r : ℝ) * (d J2 c : ℝ)) : ℝ) : ℂ)) =
            ((2 : ℝ) : ℂ) * ((A2ᴴ * A2 * E3 n J2.1 c.1 r.1).trace /
              (((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 r : ℝ) * (d J2 c : ℝ)) : ℝ) : ℂ))) := by
          push_cast; ring
        rw [h2c, Complex.add_re, Complex.re_ofReal_mul]; ring
      · ring
    rw [hsplit]; linarith
  · exact le_refl 0

/-- Step 3: Exact `S₃` seed moment reconstruction `Z_J = (1/6) ∑_{g ∈ S₃} push G_g H_J`. -/
lemma seed_momentZ_reconstruct {n : ℕ}
    (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ)
    (hd_pos : ∀ J2 a, IsValidPair3 n J2.1 a.1 → 0 < d J2 a)
    (Rp : Fin (3 * n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ)
    (hRp_supp : ∀ J2 a b, ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → Rp J2 a b = 0)
    (hRp_eq : ∀ J2 : Fin (3 * n + 1), J2.1 % 2 = n % 2 →
      ∀ a b : Fin (n + 1), IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      ((Rp J2 a b : ℚ) : ℂ) =
      ((Real.sqrt ((d J2 b : ℝ) / (d J2 a : ℝ)) : ℝ) : ℂ) *
        ((E3 n J2.1 b.1 a.1 * swap23 n).trace / ((J2.1 + 1 : ℕ) : ℂ)))
    (P3 H_op : Matrix (Idx3 n) (Idx3 n) ℂ)
    (hS3_P3 :
      let g0 : Matrix (Idx3 n) (Idx3 n) ℂ := 1
      let g1 : Matrix (Idx3 n) (Idx3 n) ℂ := swap12 n
      let g2 : Matrix (Idx3 n) (Idx3 n) ℂ := swap23 n
      let g3 : Matrix (Idx3 n) (Idx3 n) ℂ := swap12 n * swap23 n
      let g4 : Matrix (Idx3 n) (Idx3 n) ℂ := swap23 n * swap12 n
      let g5 : Matrix (Idx3 n) (Idx3 n) ℂ := swap12 n * swap23 n * swap12 n
      ((1 : ℂ) / 6) •
        (g0 * H_op * g0ᴴ + g1 * H_op * g1ᴴ + g2 * H_op * g2ᴴ +
         g3 * H_op * g3ᴴ + g4 * H_op * g4ᴴ + g5 * H_op * g5ᴴ) = P3)
    (J2 : Fin (3 * n + 1)) (hpar : J2.1 % 2 = n % 2) (a b : Fin (n + 1)) :
    let D_sign : Fin (n + 1) → ℝ := fun c => if (n - c.1) % 2 = 0 then 1 else -1
    let G0 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => if u = v ∧ IsValidPair3 n J2.1 u.1 then 1 else 0
    let G1 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => if u = v ∧ IsValidPair3 n J2.1 u.1 then D_sign u else 0
    let G2 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => (Rp J2 u v : ℝ)
    let G3 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => D_sign u * (Rp J2 u v : ℝ)
    let G4 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => (Rp J2 u v : ℝ) * D_sign v
    let G5 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => D_sign u * (Rp J2 u v : ℝ) * D_sign v
    let push (G : Fin (n + 1) → Fin (n + 1) → ℝ) : ℝ :=
      ∑ r : Fin (n + 1), ∑ c : Fin (n + 1), G a r * momentZ n d H_op J2 r c * G b c
    momentZ n d P3 J2 a b = (push G0 + push G1 + push G2 + push G3 + push G4 + push G5) / 6 := by
  let g0 : Matrix (Idx3 n) (Idx3 n) ℂ := 1
  let g1 : Matrix (Idx3 n) (Idx3 n) ℂ := swap12 n
  let g2 : Matrix (Idx3 n) (Idx3 n) ℂ := swap23 n
  let g3 : Matrix (Idx3 n) (Idx3 n) ℂ := swap12 n * swap23 n
  let g4 : Matrix (Idx3 n) (Idx3 n) ℂ := swap23 n * swap12 n
  let g5 : Matrix (Idx3 n) (Idx3 n) ℂ := swap12 n * swap23 n * swap12 n
  intro D_sign G0 G1 G2 G3 G4 G5 push
  by_cases hv : IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1
  · -- Helper: for each `g ∈ {g0..g5}` with matrix `G ∈ {G0..G5}`,
    -- `gᴴ * E3 b a * g` projected against `H_op` gives `push G`!
    have hpush_gen : ∀ (g : Matrix (Idx3 n) (Idx3 n) ℂ) (G : Fin (n + 1) → Fin (n + 1) → ℝ),
        g * (S123 n).x = (S123 n).x * g → g * (S123 n).y = (S123 n).y * g → g * (S123 n).z = (S123 n).z * g →
        (∀ u v, ¬ (IsValidPair3 n J2.1 u.1 ∧ IsValidPair3 n J2.1 v.1) → G u v = 0) →
        (∀ u v, IsValidPair3 n J2.1 u.1 → IsValidPair3 n J2.1 v.1 →
          (G u v : ℂ) = ((Real.sqrt ((d J2 v : ℝ) / (d J2 u : ℝ)) : ℝ) : ℂ) *
            ((E3 n J2.1 v.1 u.1 * g).trace / ((J2.1 + 1 : ℕ) : ℂ))) →
        (((g * H_op * gᴴ) * E3 n J2.1 b.1 a.1).trace /
          (((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ))).re = push G := by
      intro g G hgx hgy hgz hG0 hGeq
      have hgHx : gᴴ * (S123 n).x = (S123 n).x * gᴴ := by
        have := congrArg Matrix.conjTranspose hgx
        simpa [Matrix.conjTranspose_mul, S123_x_conjTranspose] using this.symm
      have hgHy : gᴴ * (S123 n).y = (S123 n).y * gᴴ := by
        have := congrArg Matrix.conjTranspose hgy
        simpa [Matrix.conjTranspose_mul, S123_y_conjTranspose] using this.symm
      have hgHz : gᴴ * (S123 n).z = (S123 n).z * gᴴ := by
        have := congrArg Matrix.conjTranspose hgz
        simpa [Matrix.conjTranspose_mul, S123_z_conjTranspose] using this.symm
      have htr_conj : ∀ u v : Fin (n + 1),
          ((E3 n J2.1 u.1 v.1 * gᴴ).trace / ((J2.1 + 1 : ℕ) : ℂ)) =
          star ((E3 n J2.1 v.1 u.1 * g).trace / ((J2.1 + 1 : ℕ) : ℂ)) := by
        intro u v
        have h1 : (E3 n J2.1 u.1 v.1 * gᴴ).trace = star (E3 n J2.1 v.1 u.1 * g).trace := by
          have htrH : ∀ M : Matrix (Idx3 n) (Idx3 n) ℂ, Mᴴ.trace = star M.trace := fun M => by
            simp [Matrix.trace, Matrix.diag, star_sum]
          rw [← htrH, Matrix.conjTranspose_mul, E3_conjTranspose, Matrix.trace_mul_comm]
        rw [h1, star_div₀]; simp
      have hexp : gᴴ * E3 n J2.1 b.1 a.1 * g =
          ∑ r : Fin (n + 1), ∑ c : Fin (n + 1),
            if IsValidPair3 n J2.1 r.1 ∧ IsValidPair3 n J2.1 c.1 then
              (((E3 n J2.1 r.1 a.1 * g).trace / ((J2.1 + 1 : ℕ) : ℂ)) *
                star ((E3 n J2.1 c.1 b.1 * g).trace / ((J2.1 + 1 : ℕ) : ℂ))) • E3 n J2.1 c.1 r.1
            else 0 := by
        have h1 : gᴴ * E3 n J2.1 b.1 a.1 * g =
            ∑ J1 : Fin (3 * n + 1), ∑ c : Fin (n + 1), ∑ J2' : Fin (3 * n + 1), ∑ r : Fin (n + 1),
              (proj3Opt n J1.1 c.1 * gᴴ * proj3Opt n J2.1 b.1) * E3 n J2.1 b.1 a.1 *
              (proj3Opt n J2.1 a.1 * g * proj3Opt n J2'.1 r.1) := by
          have hmid : gᴴ * E3 n J2.1 b.1 a.1 * g =
              ∑ J1 : Fin (3 * n + 1), ∑ c : Fin (n + 1), ∑ J2' : Fin (3 * n + 1), ∑ r : Fin (n + 1),
                proj3Opt n J1.1 c.1 * (gᴴ * E3 n J2.1 b.1 a.1 * g) * proj3Opt n J2'.1 r.1 := by
            calc gᴴ * E3 n J2.1 b.1 a.1 * g
                = 1 * (gᴴ * E3 n J2.1 b.1 a.1 * g) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
              _ = (∑ J1 : Fin (3 * n + 1), ∑ c : Fin (n + 1), proj3Opt n J1.1 c.1) *
                    (gᴴ * E3 n J2.1 b.1 a.1 * g) *
                    (∑ J2' : Fin (3 * n + 1), ∑ r : Fin (n + 1), proj3Opt n J2'.1 r.1) := by rw [sum_proj3Opt]
              _ = (∑ J1 : Fin (3 * n + 1), ∑ c : Fin (n + 1), proj3Opt n J1.1 c.1 * (gᴴ * E3 n J2.1 b.1 a.1 * g)) *
                    (∑ J2' : Fin (3 * n + 1), ∑ r : Fin (n + 1), proj3Opt n J2'.1 r.1) := by
                      simp only [Finset.sum_mul]
              _ = ∑ J1 : Fin (3 * n + 1), ∑ c : Fin (n + 1),
                    (proj3Opt n J1.1 c.1 * (gᴴ * E3 n J2.1 b.1 a.1 * g)) *
                    (∑ J2' : Fin (3 * n + 1), ∑ r : Fin (n + 1), proj3Opt n J2'.1 r.1) := by
                      simp only [Finset.sum_mul]
              _ = _ := by simp only [Finset.mul_sum]
          rw [hmid]
          refine Finset.sum_congr rfl (fun J1 _ => Finset.sum_congr rfl (fun c _ =>
            Finset.sum_congr rfl (fun J2' _ => Finset.sum_congr rfl (fun r _ => ?_))))
          conv_lhs => rw [← E3_left_proj n J2.1 b.1 a.1, ← E3_right_proj n J2.1 b.1 a.1]
          simp only [Matrix.mul_assoc]
        rw [h1, Finset.sum_eq_single J2]
        · have hdrop2 : ∀ c : Fin (n + 1),
              (∑ J2' : Fin (3 * n + 1), ∑ r : Fin (n + 1),
                (proj3Opt n J2.1 c.1 * gᴴ * proj3Opt n J2.1 b.1) * E3 n J2.1 b.1 a.1 *
                (proj3Opt n J2.1 a.1 * g * proj3Opt n J2'.1 r.1)) =
              ∑ r : Fin (n + 1),
                (proj3Opt n J2.1 c.1 * gᴴ * proj3Opt n J2.1 b.1) * E3 n J2.1 b.1 a.1 *
                (proj3Opt n J2.1 a.1 * g * proj3Opt n J2.1 r.1) := by
            intro c
            rw [Finset.sum_eq_single J2]
            · intro J2' _ hne
              refine Finset.sum_eq_zero (fun r _ => ?_)
              rw [proj3Opt_mul_comm_S123_mul_proj3Opt_eq_zero hgx hgy hgz (fun h => hne (Fin.ext h.symm)),
                Matrix.mul_zero]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          simp_rw [hdrop2]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
          by_cases hrc : IsValidPair3 n J2.1 r.1 ∧ IsValidPair3 n J2.1 c.1
          · rw [if_pos hrc,
              schur_E3 hrc.2 hv.2 hgHx hgHy hgHz,
              schur_E3 hv.1 hrc.1 hgx hgy hgz,
              htr_conj b c]
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
              E3_mul_E3 hrc.2 hv.2 hv.2 hv.1, ↓reduceIte,
              E3_mul_E3 hrc.2 hv.1 hv.1 hrc.1]
          · rw [if_neg hrc]
            have hnot : ¬ IsValidPair3 n J2.1 r.1 ∨ ¬ IsValidPair3 n J2.1 c.1 := by tauto
            rcases hnot with hnr | hnc
            · rw [proj3Opt_eq_zero_of_not_valid hnr]; simp
            · rw [proj3Opt_eq_zero_of_not_valid hnc]; simp
        · intro J1 _ hne
          refine Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun J2' _ => Finset.sum_eq_zero (fun r _ => ?_)))
          rw [proj3Opt_mul_comm_S123_mul_proj3Opt_eq_zero hgHx hgHy hgHz (fun h => hne (Fin.ext h))]; simp
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hrot : ((g * H_op * gᴴ) * E3 n J2.1 b.1 a.1).trace = (H_op * (gᴴ * E3 n J2.1 b.1 a.1 * g)).trace := by
        calc ((g * H_op * gᴴ) * E3 n J2.1 b.1 a.1).trace
            = (g * (H_op * (gᴴ * E3 n J2.1 b.1 a.1))).trace := by simp only [Matrix.mul_assoc]
          _ = (H_op * (gᴴ * E3 n J2.1 b.1 a.1) * g).trace := Matrix.trace_mul_comm _ _
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hrot, hexp, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_div, Complex.re_sum]
      dsimp only [push]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_div, Complex.re_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases hrc : IsValidPair3 n J2.1 r.1 ∧ IsValidPair3 n J2.1 c.1
      · rw [if_pos hrc, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
        have hda : (0 : ℝ) < (d J2 a : ℝ) := by exact_mod_cast hd_pos J2 a hv.1
        have hdb : (0 : ℝ) < (d J2 b : ℝ) := by exact_mod_cast hd_pos J2 b hv.2
        have hdr : (0 : ℝ) < (d J2 r : ℝ) := by exact_mod_cast hd_pos J2 r hrc.1
        have hdc : (0 : ℝ) < (d J2 c : ℝ) := by exact_mod_cast hd_pos J2 c hrc.2
        have hGa : ((E3 n J2.1 r.1 a.1 * g).trace / ((J2.1 + 1 : ℕ) : ℂ)) =
            (G a r : ℂ) * ((Real.sqrt ((d J2 a : ℝ) / (d J2 r : ℝ)) : ℝ) : ℂ) := by
          rw [hGeq a r hv.1 hrc.1]
          have h1 : Real.sqrt ((d J2 r : ℝ) / (d J2 a : ℝ)) * Real.sqrt ((d J2 a : ℝ) / (d J2 r : ℝ)) = 1 := by
            rw [← Real.sqrt_mul (div_pos hdr hda).le]; field_simp [hda.ne', hdr.ne']; exact Real.sqrt_one
          have h1C : ((Real.sqrt ((d J2 r : ℝ) / (d J2 a : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt ((d J2 a : ℝ) / (d J2 r : ℝ)) : ℝ) : ℂ) = 1 := by exact_mod_cast h1
          calc ((E3 n J2.1 r.1 a.1 * g).trace / ((J2.1 + 1 : ℕ) : ℂ))
              = 1 * ((E3 n J2.1 r.1 a.1 * g).trace / ((J2.1 + 1 : ℕ) : ℂ)) := (one_mul _).symm
            _ = (((Real.sqrt ((d J2 r : ℝ) / (d J2 a : ℝ)) : ℝ) : ℂ) *
                  ((Real.sqrt ((d J2 a : ℝ) / (d J2 r : ℝ)) : ℝ) : ℂ)) *
                  ((E3 n J2.1 r.1 a.1 * g).trace / ((J2.1 + 1 : ℕ) : ℂ)) := by rw [h1C]
            _ = _ := by ring
        have hGb : star ((E3 n J2.1 c.1 b.1 * g).trace / ((J2.1 + 1 : ℕ) : ℂ)) =
            (G b c : ℂ) * ((Real.sqrt ((d J2 b : ℝ) / (d J2 c : ℝ)) : ℝ) : ℂ) := by
          have h1 : ((E3 n J2.1 c.1 b.1 * g).trace / ((J2.1 + 1 : ℕ) : ℂ)) =
              (G b c : ℂ) * ((Real.sqrt ((d J2 b : ℝ) / (d J2 c : ℝ)) : ℝ) : ℂ) := by
            rw [hGeq b c hv.2 hrc.2]
            have h2 : Real.sqrt ((d J2 c : ℝ) / (d J2 b : ℝ)) * Real.sqrt ((d J2 b : ℝ) / (d J2 c : ℝ)) = 1 := by
              rw [← Real.sqrt_mul (div_pos hdc hdb).le]; field_simp [hdb.ne', hdc.ne']; exact Real.sqrt_one
            have h2C : ((Real.sqrt ((d J2 c : ℝ) / (d J2 b : ℝ)) : ℝ) : ℂ) *
                ((Real.sqrt ((d J2 b : ℝ) / (d J2 c : ℝ)) : ℝ) : ℂ) = 1 := by exact_mod_cast h2
            calc ((E3 n J2.1 c.1 b.1 * g).trace / ((J2.1 + 1 : ℕ) : ℂ))
                = 1 * ((E3 n J2.1 c.1 b.1 * g).trace / ((J2.1 + 1 : ℕ) : ℂ)) := (one_mul _).symm
              _ = (((Real.sqrt ((d J2 c : ℝ) / (d J2 b : ℝ)) : ℝ) : ℂ) *
                    ((Real.sqrt ((d J2 b : ℝ) / (d J2 c : ℝ)) : ℝ) : ℂ)) *
                    ((E3 n J2.1 c.1 b.1 * g).trace / ((J2.1 + 1 : ℕ) : ℂ)) := by rw [h2C]
              _ = _ := by ring
          rw [h1]; simp [Complex.conj_ofReal]
        have hsqrt_rat :
            Real.sqrt ((d J2 a : ℝ) / (d J2 r : ℝ)) * Real.sqrt ((d J2 b : ℝ) / (d J2 c : ℝ)) /
              Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) =
            (Real.sqrt ((d J2 r : ℝ) * (d J2 c : ℝ)))⁻¹ := by
          rw [Real.sqrt_div hda.le, Real.sqrt_div hdb.le, Real.sqrt_mul hda.le, Real.sqrt_mul hdr.le]
          have h1 : Real.sqrt (d J2 a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hda).ne'
          have h2 : Real.sqrt (d J2 b : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdb).ne'
          have h3 : Real.sqrt (d J2 r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdr).ne'
          have h4 : Real.sqrt (d J2 c : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdc).ne'
          field_simp [h1, h2, h3, h4]
        rw [hGa, hGb]
        have hrew : ((G a r : ℂ) * ((Real.sqrt ((d J2 a : ℝ) / (d J2 r : ℝ)) : ℝ) : ℂ) *
              ((G b c : ℂ) * ((Real.sqrt ((d J2 b : ℝ) / (d J2 c : ℝ)) : ℝ) : ℂ)) *
              (H_op * E3 n J2.1 c.1 r.1).trace) /
            (((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ)) =
            ((G a r * G b c : ℝ) : ℂ) *
            ((H_op * E3 n J2.1 c.1 r.1).trace /
              (((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt ((d J2 r : ℝ) * (d J2 c : ℝ)) : ℝ) : ℂ))) := by
          have hsrC : ((Real.sqrt ((d J2 a : ℝ) / (d J2 r : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt ((d J2 b : ℝ) / (d J2 c : ℝ)) : ℝ) : ℂ) /
              ((Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ) =
              (((Real.sqrt ((d J2 r : ℝ) * (d J2 c : ℝ)) : ℝ) : ℂ))⁻¹ := by
            exact_mod_cast hsqrt_rat
          have houter : ∀ x y z : ℂ, x / (y * z) = x * (z⁻¹ * y⁻¹) := fun x y z => by
            rw [div_eq_mul_inv, mul_inv]; ring
          rw [div_eq_mul_inv] at hsrC
          rw [houter, houter, Complex.ofReal_mul]
          have hLHS : ((G a r : ℂ) * ((Real.sqrt ((d J2 a : ℝ) / (d J2 r : ℝ)) : ℝ) : ℂ) *
                ((G b c : ℂ) * ((Real.sqrt ((d J2 b : ℝ) / (d J2 c : ℝ)) : ℝ) : ℂ)) *
                (H_op * E3 n J2.1 c.1 r.1).trace) *
                (((Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ)⁻¹ * ((J2.1 + 1 : ℕ) : ℂ)⁻¹) =
              ((G a r : ℂ) * (G b c : ℂ)) *
                (((Real.sqrt ((d J2 a : ℝ) / (d J2 r : ℝ)) : ℝ) : ℂ) *
                  ((Real.sqrt ((d J2 b : ℝ) / (d J2 c : ℝ)) : ℝ) : ℂ) *
                  ((Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ)⁻¹) *
                ((H_op * E3 n J2.1 c.1 r.1).trace * ((J2.1 + 1 : ℕ) : ℂ)⁻¹) := by ring
          rw [hLHS, hsrC]; ring
        rw [hrew, Complex.re_ofReal_mul]
        dsimp only [momentZ]; rw [if_pos hrc]; ring
      · rw [if_neg hrc, Matrix.mul_zero, Matrix.trace_zero, zero_div, Complex.zero_re]
        have h0 : momentZ n d H_op J2 r c = 0 := by dsimp only [momentZ]; rw [if_neg hrc]
        rw [h0, mul_zero, zero_mul]
    -- Verify `hpush_gen` for all 6 elements `g0..g5` of `S₃`:
    have hsw12_comm : swap12 n * (S123 n).x = (S123 n).x * swap12 n ∧
        swap12 n * (S123 n).y = (S123 n).y * swap12 n ∧
        swap12 n * (S123 n).z = (S123 n).z * swap12 n := by
      have h1 : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
          swap12 n * (kron2 (kron A 1) 1 + kron2 (kron 1 A) 1 + kron2 1 A) =
          (kron2 (kron A 1) 1 + kron2 (kron 1 A) 1 + kron2 1 A) * swap12 n := by
        intro A
        have hs1 : swapMat (Fin (n + 1)) * kron A 1 = kron 1 A * swapMat (Fin (n + 1)) := by
          rw [← Matrix.mul_one (swapMat (Fin (n + 1)) * kron A 1), ← swapMat_mul_self,
            ← Matrix.mul_assoc, swapMat_mul_kron]
        have hs2 : swapMat (Fin (n + 1)) * kron 1 A = kron A 1 * swapMat (Fin (n + 1)) := by
          rw [← Matrix.mul_one (swapMat (Fin (n + 1)) * kron 1 A), ← swapMat_mul_self,
            ← Matrix.mul_assoc, swapMat_mul_kron]
        dsimp only [swap12]
        simp only [Matrix.mul_add, Matrix.add_mul, kron2_mul, hs1, hs2, Matrix.one_mul, Matrix.mul_one]
        rw [add_comm (kron2 (kron 1 A * swapMat (Fin (n + 1))) 1) (kron2 (kron A 1 * swapMat (Fin (n + 1))) 1)]
      exact ⟨h1 (dickeJx n), h1 (dickeJy n), h1 (dickeJz n)⟩
    have hg_comm_mul : ∀ A B : Matrix (Idx3 n) (Idx3 n) ℂ,
        (A * (S123 n).x = (S123 n).x * A ∧ A * (S123 n).y = (S123 n).y * A ∧ A * (S123 n).z = (S123 n).z * A) →
        (B * (S123 n).x = (S123 n).x * B ∧ B * (S123 n).y = (S123 n).y * B ∧ B * (S123 n).z = (S123 n).z * B) →
        (A * B) * (S123 n).x = (S123 n).x * (A * B) ∧
        (A * B) * (S123 n).y = (S123 n).y * (A * B) ∧
        (A * B) * (S123 n).z = (S123 n).z * (A * B) := by
      rintro A B ⟨hAx, hAy, hAz⟩ ⟨hBx, hBy, hBz⟩
      exact ⟨by rw [Matrix.mul_assoc, hBx, ← Matrix.mul_assoc, hAx, Matrix.mul_assoc],
        by rw [Matrix.mul_assoc, hBy, ← Matrix.mul_assoc, hAy, Matrix.mul_assoc],
        by rw [Matrix.mul_assoc, hBz, ← Matrix.mul_assoc, hAz, Matrix.mul_assoc]⟩
    have hsw23_comm : swap23 n * (S123 n).x = (S123 n).x * swap23 n ∧
        swap23 n * (S123 n).y = (S123 n).y * swap23 n ∧
        swap23 n * (S123 n).z = (S123 n).z * swap23 n :=
      ⟨comm_swap23_S123_x n, comm_swap23_S123_y n, comm_swap23_S123_z n⟩
    have hD_sign_pow : ∀ u : Fin (n + 1), (D_sign u : ℂ) = (-1 : ℂ) ^ (n - u.1) := by
      intro u; dsimp only [D_sign]
      rcases Nat.even_or_odd' (n - u.1) with ⟨k, hk | hk⟩
      · rw [hk]; simp [pow_mul]
      · rw [hk]; simp [pow_add, pow_mul]
    have hp0 := hpush_gen g0 G0 (by simp [g0]) (by simp [g0]) (by simp [g0])
      (fun u v h => by dsimp only [G0]; exact if_neg (fun ⟨h1, h2⟩ => h ⟨h2, h1 ▸ h2⟩))
      (fun u v hu hv' => by
        dsimp only [G0, g0]; rw [Matrix.mul_one, E3_trace hv' hu]
        by_cases huv : u = v
        · subst huv
          have hdu : (0 : ℝ) < (d J2 u : ℝ) := by exact_mod_cast hd_pos J2 u hu
          have hJne : ((J2.1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          rw [if_pos ⟨rfl, hu⟩, if_pos rfl, div_self hdu.ne', Real.sqrt_one, Complex.ofReal_one,
            one_mul, div_self hJne]
        · have : v.1 ≠ u.1 := fun h => huv (Fin.ext h).symm
          simp [huv, this])
    have hp1 := hpush_gen g1 G1 hsw12_comm.1 hsw12_comm.2.1 hsw12_comm.2.2
      (fun u v h => by dsimp only [G1]; exact if_neg (fun ⟨h1, h2⟩ => h ⟨h2, h1 ▸ h2⟩))
      (fun u v hu hv' => by
        dsimp only [G1, g1]
        rw [← E3_right_proj n J2.1 v.1 u.1, Matrix.mul_assoc, proj3Opt_mul_swap12, mul_smul_comm,
          E3_right_proj, Matrix.trace_smul, E3_trace hv' hu, smul_eq_mul]
        by_cases huv : u = v
        · subst huv
          have hdu : (0 : ℝ) < (d J2 u : ℝ) := by exact_mod_cast hd_pos J2 u hu
          have hJne : ((J2.1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          rw [if_pos ⟨rfl, hu⟩, if_pos rfl, div_self hdu.ne', Real.sqrt_one, Complex.ofReal_one,
            one_mul, mul_div_cancel_right₀ _ hJne, hD_sign_pow]
        · have : v.1 ≠ u.1 := fun h => huv (Fin.ext h).symm
          simp [huv, this])
    have hp2 := hpush_gen g2 G2 hsw23_comm.1 hsw23_comm.2.1 hsw23_comm.2.2
      (fun u v h => by dsimp only [G2]; rw [hRp_supp J2 u v h]; simp)
      (fun u v hu hv' => by dsimp only [G2, g2]; simpa using hRp_eq J2 hpar u v hu hv')
    have hg3c := hg_comm_mul (swap12 n) (swap23 n) hsw12_comm hsw23_comm
    have hp3 := hpush_gen g3 G3 hg3c.1 hg3c.2.1 hg3c.2.2
      (fun u v h => by dsimp only [G3]; rw [hRp_supp J2 u v h]; simp)
      (fun u v hu hv' => by
        dsimp only [G3, g3]
        rw [← Matrix.mul_assoc, ← E3_right_proj n J2.1 v.1 u.1, Matrix.mul_assoc (E3 n J2.1 v.1 u.1),
          proj3Opt_mul_swap12, mul_smul_comm, E3_right_proj, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
        rw [Complex.ofReal_mul, Complex.ofReal_ratCast, hD_sign_pow, hRp_eq J2 hpar u v hu hv']; ring)
    have hg4c := hg_comm_mul (swap23 n) (swap12 n) hsw23_comm hsw12_comm
    have hp4 := hpush_gen g4 G4 hg4c.1 hg4c.2.1 hg4c.2.2
      (fun u v h => by dsimp only [G4]; rw [hRp_supp J2 u v h]; simp)
      (fun u v hu hv' => by
        dsimp only [G4, g4]
        have hrot : (E3 n J2.1 v.1 u.1 * (swap23 n * swap12 n)).trace =
            ((swap12 n * E3 n J2.1 v.1 u.1) * swap23 n).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
        rw [hrot, ← E3_left_proj n J2.1 v.1 u.1, ← Matrix.mul_assoc, swap12_mul_proj3Opt,
          smul_mul_assoc, smul_mul_assoc, E3_left_proj, Matrix.trace_smul, smul_eq_mul]
        rw [Complex.ofReal_mul, Complex.ofReal_ratCast, hD_sign_pow, hRp_eq J2 hpar u v hu hv']; ring)
    have hg5c := hg_comm_mul (swap12 n * swap23 n) (swap12 n) hg3c hsw12_comm
    have hp5 := hpush_gen g5 G5 hg5c.1 hg5c.2.1 hg5c.2.2
      (fun u v h => by dsimp only [G5]; rw [hRp_supp J2 u v h]; simp)
      (fun u v hu hv' => by
        dsimp only [G5, g5]
        have hrot : (E3 n J2.1 v.1 u.1 * (swap12 n * swap23 n * swap12 n)).trace =
            ((swap12 n * E3 n J2.1 v.1 u.1 * swap12 n) * swap23 n).trace := by
          calc (E3 n J2.1 v.1 u.1 * (swap12 n * swap23 n * swap12 n)).trace
              = ((E3 n J2.1 v.1 u.1 * swap12 n * swap23 n) * swap12 n).trace := by simp only [Matrix.mul_assoc]
            _ = (swap12 n * (E3 n J2.1 v.1 u.1 * swap12 n * swap23 n)).trace := Matrix.trace_mul_comm _ _
            _ = _ := by simp only [Matrix.mul_assoc]
        have hconj : swap12 n * E3 n J2.1 v.1 u.1 * swap12 n =
            ((-1 : ℂ) ^ (n - v.1) * (-1 : ℂ) ^ (n - u.1)) • E3 n J2.1 v.1 u.1 := by
          calc swap12 n * E3 n J2.1 v.1 u.1 * swap12 n
              = (swap12 n * proj3Opt n J2.1 v.1) * E3 n J2.1 v.1 u.1 * (proj3Opt n J2.1 u.1 * swap12 n) := by
                  simp only [Matrix.mul_assoc, E3_left_proj, ← Matrix.mul_assoc (E3 n J2.1 v.1 u.1), E3_right_proj]
            _ = ((-1 : ℂ) ^ (n - v.1) • proj3Opt n J2.1 v.1) * E3 n J2.1 v.1 u.1 *
                  ((-1 : ℂ) ^ (n - u.1) • proj3Opt n J2.1 u.1) := by
                  rw [swap12_mul_proj3Opt, proj3Opt_mul_swap12]
            _ = ((-1 : ℂ) ^ (n - v.1) * (-1 : ℂ) ^ (n - u.1)) • E3 n J2.1 v.1 u.1 := by
                  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
                  rw [E3_left_proj, E3_right_proj, mul_comm]
        rw [hrot, hconj, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ratCast, hD_sign_pow, hD_sign_pow,
          hRp_eq J2 hpar u v hu hv']; ring)
    -- Combine via `hS3_P3`!
    dsimp only [momentZ]; rw [if_pos hv, ← hS3_P3]
    simp only [smul_mul_assoc, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
      mul_div_assoc, add_div, show ((1 : ℂ) / 6) = (((1 / 6 : ℝ) : ℂ)) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.add_re]
    dsimp only [g0, g1, g2, g3, g4, g5] at hp0 hp1 hp2 hp3 hp4 hp5
    rw [hp0, hp1, hp2, hp3, hp4, hp5]; ring
  · dsimp only [momentZ]; rw [if_neg hv]
    have h0 : ∀ (G : Fin (n + 1) → Fin (n + 1) → ℝ),
        (∀ u v, ¬ (IsValidPair3 n J2.1 u.1 ∧ IsValidPair3 n J2.1 v.1) → G u v = 0) → push G = 0 := by
      intro G hG0; dsimp only [push]
      refine Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun c _ => ?_))
      by_cases ha : IsValidPair3 n J2.1 a.1
      · have hb : ¬ IsValidPair3 n J2.1 b.1 := fun hb => hv ⟨ha, hb⟩
        rw [hG0 b c (fun h => hb h.1), mul_zero]
      · rw [hG0 a r (fun h => ha h.1), zero_mul, zero_mul]
    have hG0z : ∀ u v, ¬ (IsValidPair3 n J2.1 u.1 ∧ IsValidPair3 n J2.1 v.1) → G0 u v = 0 :=
      fun u v h => if_neg (fun ⟨h1, h2⟩ => h ⟨h2, h1 ▸ h2⟩)
    have hG1z : ∀ u v, ¬ (IsValidPair3 n J2.1 u.1 ∧ IsValidPair3 n J2.1 v.1) → G1 u v = 0 :=
      fun u v h => if_neg (fun ⟨h1, h2⟩ => h ⟨h2, h1 ▸ h2⟩)
    have hG2z : ∀ u v, ¬ (IsValidPair3 n J2.1 u.1 ∧ IsValidPair3 n J2.1 v.1) → G2 u v = 0 := by
      intro u v h; dsimp only [G2]; rw [hRp_supp J2 u v h]; simp
    have hG3z : ∀ u v, ¬ (IsValidPair3 n J2.1 u.1 ∧ IsValidPair3 n J2.1 v.1) → G3 u v = 0 := by
      intro u v h; dsimp only [G3]; rw [hRp_supp J2 u v h]; simp
    have hG4z : ∀ u v, ¬ (IsValidPair3 n J2.1 u.1 ∧ IsValidPair3 n J2.1 v.1) → G4 u v = 0 := by
      intro u v h; dsimp only [G4]; rw [hRp_supp J2 u v h]; simp
    have hG5z : ∀ u v, ¬ (IsValidPair3 n J2.1 u.1 ∧ IsValidPair3 n J2.1 v.1) → G5 u v = 0 := by
      intro u v h; dsimp only [G5]; rw [hRp_supp J2 u v h]; simp
    rw [h0 G0 hG0z, h0 G1 hG1z, h0 G2 hG2z, h0 G3 hG3z, h0 G4 hG4z, h0 G5 hG5z]; ring

/-- Symmetrized `S₃`-orbit pullback of `CZ` at `(J2, r, c)`. -/
def dualStatRHS (n : ℕ) (Rp CZ : Fin (3 * n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ)
    (J2 : Fin (3 * n + 1)) (r c : Fin (n + 1)) : ℚ :=
  let CZ_sym : Fin (n + 1) → Fin (n + 1) → ℚ := fun a b => (CZ J2 a b + CZ J2 b a) / 2
  let D_sign : Fin (n + 1) → ℚ := fun a => if (n - a.1) % 2 = 0 then 1 else -1
  let G0 : Fin (n + 1) → Fin (n + 1) → ℚ := fun a b => if a = b ∧ IsValidPair3 n J2.1 a.1 then 1 else 0
  let G1 : Fin (n + 1) → Fin (n + 1) → ℚ := fun a b => if a = b ∧ IsValidPair3 n J2.1 a.1 then D_sign a else 0
  let G2 : Fin (n + 1) → Fin (n + 1) → ℚ := Rp J2
  let G3 : Fin (n + 1) → Fin (n + 1) → ℚ := fun a b => D_sign a * Rp J2 a b
  let G4 : Fin (n + 1) → Fin (n + 1) → ℚ := fun a b => Rp J2 a b * D_sign b
  let G5 : Fin (n + 1) → Fin (n + 1) → ℚ := fun a b => D_sign a * Rp J2 a b * D_sign b
  let quad (G : Fin (n + 1) → Fin (n + 1) → ℚ) : ℚ :=
    ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), G a r * CZ_sym a b * G b c
  (quad G0 + quad G1 + quad G2 + quad G3 + quad G4 + quad G5) / 6

/-- Step 4: Stationarity pullback `∑_{J2 valid} ∑ r c, S_J * H_J = ∑_{J2 valid} ∑ a b, CZ * Z_J`. -/
lemma stat_pullback_sum {n : ℕ}
    (Rp S_J CZ : Fin (3 * n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ)
    (Z_J H_J : Fin (3 * n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (hZJ_symm : ∀ J2 a b, Z_J J2 a b = Z_J J2 b a)
    (hHJ_pos_supp : ∀ J2 r c, (¬ (IsValidPair3 n J2.1 r.1 ∧ IsValidPair3 n J2.1 c.1) ∨
      (n - r.1) % 2 ≠ 0 ∨ (n - c.1) % 2 ≠ 0) → H_J J2 r c = 0)
    (hZ_rec : ∀ J2 : Fin (3 * n + 1), J2.1 % 2 = n % 2 → ∀ a b : Fin (n + 1),
      let D_sign : Fin (n + 1) → ℝ := fun c => if (n - c.1) % 2 = 0 then 1 else -1
      let G0 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => if u = v ∧ IsValidPair3 n J2.1 u.1 then 1 else 0
      let G1 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => if u = v ∧ IsValidPair3 n J2.1 u.1 then D_sign u else 0
      let G2 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => (Rp J2 u v : ℝ)
      let G3 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => D_sign u * (Rp J2 u v : ℝ)
      let G4 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => (Rp J2 u v : ℝ) * D_sign v
      let G5 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => D_sign u * (Rp J2 u v : ℝ) * D_sign v
      let push (G : Fin (n + 1) → Fin (n + 1) → ℝ) : ℝ :=
        ∑ r : Fin (n + 1), ∑ c : Fin (n + 1), G a r * H_J J2 r c * G b c
      Z_J J2 a b = (push G0 + push G1 + push G2 + push G3 + push G4 + push G5) / 6)
    (hStat : ∀ J2 : Fin (3 * n + 1), J2.1 % 2 = n % 2 →
      ∀ r c : Fin (n + 1), IsValidPair3 n J2.1 r.1 → IsValidPair3 n J2.1 c.1 →
        (n - r.1) % 2 = 0 → (n - c.1) % 2 = 0 →
        S_J J2 r c = dualStatRHS n Rp CZ J2 r c) :
    (∑ J2 : Fin (3 * n + 1), if J2.1 % 2 = n % 2 then
      ∑ r : Fin (n + 1), ∑ c : Fin (n + 1), (S_J J2 r c : ℝ) * H_J J2 r c else 0) =
    ∑ J2 : Fin (3 * n + 1), if J2.1 % 2 = n % 2 then
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (CZ J2 a b : ℝ) * Z_J J2 a b else 0 := by
  refine Finset.sum_congr rfl (fun J2 _ => ?_)
  split_ifs with hpar
  · -- First replace `CZ` with `CZ_sym` using `Z_J` symmetry!
    have hsym_eq : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (CZ J2 a b : ℝ) * Z_J J2 a b) =
        ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (((CZ J2 a b : ℝ) + (CZ J2 b a : ℝ)) / 2) * Z_J J2 a b := by
      have hswap : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (CZ J2 b a : ℝ) * Z_J J2 a b) =
          ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (CZ J2 a b : ℝ) * Z_J J2 a b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by rw [hZJ_symm]))
      calc (∑ a, ∑ b, (CZ J2 a b : ℝ) * Z_J J2 a b)
          = ((∑ a, ∑ b, (CZ J2 a b : ℝ) * Z_J J2 a b) + (∑ a, ∑ b, (CZ J2 b a : ℝ) * Z_J J2 a b)) / 2 := by
              rw [hswap]; ring
        _ = _ := by
              simp_rw [← Finset.sum_add_distrib, Finset.sum_div]
              exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
    rw [hsym_eq]
    let D_sign : Fin (n + 1) → ℝ := fun c => if (n - c.1) % 2 = 0 then 1 else -1
    let G0 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => if u = v ∧ IsValidPair3 n J2.1 u.1 then 1 else 0
    let G1 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => if u = v ∧ IsValidPair3 n J2.1 u.1 then D_sign u else 0
    let G2 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => (Rp J2 u v : ℝ)
    let G3 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => D_sign u * (Rp J2 u v : ℝ)
    let G4 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => (Rp J2 u v : ℝ) * D_sign v
    let G5 : Fin (n + 1) → Fin (n + 1) → ℝ := fun u v => D_sign u * (Rp J2 u v : ℝ) * D_sign v
    have hpull : ∀ (G : Fin (n + 1) → Fin (n + 1) → ℝ),
        (∑ r : Fin (n + 1), ∑ c : Fin (n + 1),
          (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), G a r * (((CZ J2 a b : ℝ) + (CZ J2 b a : ℝ)) / 2) * G b c) *
            H_J J2 r c) =
        ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          (((CZ J2 a b : ℝ) + (CZ J2 b a : ℝ)) / 2) *
          (∑ r : Fin (n + 1), ∑ c : Fin (n + 1), G a r * H_J J2 r c * G b c) := by
      intro G
      have h1 : ∀ r c,
          (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), G a r * (((CZ J2 a b : ℝ) + (CZ J2 b a : ℝ)) / 2) * G b c) *
            H_J J2 r c =
          ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            (((CZ J2 a b : ℝ) + (CZ J2 b a : ℝ)) / 2) * (G a r * H_J J2 r c * G b c) := by
        intro r c; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun b _ => by ring)
      simp_rw [h1]
      have hswap : ∀ f : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ,
          (∑ r, ∑ c, ∑ a, ∑ b, f r c a b) = ∑ a, ∑ b, ∑ r, ∑ c, f r c a b := by
        intro f
        conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => (Finset.mul_sum _ _ _).symm)
    -- Substitute `hStat` for positive-parity valid `(r, c)` (all other `(r, c)` have `H_J J2 r c = 0`!):
    have hLHS_sub : (∑ r : Fin (n + 1), ∑ c : Fin (n + 1), (S_J J2 r c : ℝ) * H_J J2 r c) =
        ∑ r : Fin (n + 1), ∑ c : Fin (n + 1),
          ((∑ a, ∑ b, G0 a r * (((CZ J2 a b : ℝ) + (CZ J2 b a : ℝ)) / 2) * G0 b c) +
           (∑ a, ∑ b, G1 a r * (((CZ J2 a b : ℝ) + (CZ J2 b a : ℝ)) / 2) * G1 b c) +
           (∑ a, ∑ b, G2 a r * (((CZ J2 a b : ℝ) + (CZ J2 b a : ℝ)) / 2) * G2 b c) +
           (∑ a, ∑ b, G3 a r * (((CZ J2 a b : ℝ) + (CZ J2 b a : ℝ)) / 2) * G3 b c) +
           (∑ a, ∑ b, G4 a r * (((CZ J2 a b : ℝ) + (CZ J2 b a : ℝ)) / 2) * G4 b c) +
           (∑ a, ∑ b, G5 a r * (((CZ J2 a b : ℝ) + (CZ J2 b a : ℝ)) / 2) * G5 b c)) / 6 * H_J J2 r c := by
      refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
      by_cases hgood : (IsValidPair3 n J2.1 r.1 ∧ IsValidPair3 n J2.1 c.1) ∧
          (n - r.1) % 2 = 0 ∧ (n - c.1) % 2 = 0
      · rcases hgood with ⟨⟨hr, hc⟩, hpr, hpc⟩
        congr 1
        have hs := congrArg (Rat.cast (K := ℝ)) (hStat J2 hpar r c hr hc hpr hpc)
        dsimp only [dualStatRHS] at hs
        have hcast_ite : ∀ (p : Prop) [Decidable p] (x y : ℚ),
            ((if p then x else y : ℚ) : ℝ) = if p then (x : ℝ) else (y : ℝ) := fun p _ x y => by
          split_ifs <;> rfl
        simp only [Rat.cast_div, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_ofNat,
          Rat.cast_one, Rat.cast_zero, Rat.cast_neg, hcast_ite] at hs
        exact hs
      · have h0 : H_J J2 r c = 0 := by
          apply hHJ_pos_supp J2 r c; tauto
        rw [h0, mul_zero, mul_zero]
    rw [hLHS_sub]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib]
    rw [hpull G0, hpull G1, hpull G2, hpull G3, hpull G4, hpull G5]
    simp_rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [hZ_rec J2 hpar a b]
    dsimp only [D_sign, G0, G1, G2, G3, G4, G5]; ring
  · rfl

end PIQEC.Lower.ThreeCopy
