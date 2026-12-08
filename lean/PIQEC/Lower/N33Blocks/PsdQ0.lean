import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_1_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 1 qMat0 a b == matAt 1 qMat0 b a) && (if a.1 % 2 != b.1 % 2 then matAt 1 qMat0 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_1 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨1, by omega⟩ a b == qNum ⟨1, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨1, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨1, by omega⟩ = matAt 1 qMat0 := rfl
  rw [hq]; exact hQ_symm_par_1_raw
def qIdx_1_even : Fin 1 → Fin 34 := fun i => ([⟨16, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_1_even_r0 : List ℤ := [16777216]
def qLZ_1_even_arr : List (List ℤ) := [qLZ_1_even_r0]
def qDZ_1_even_arr : List ℤ := [19960]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_1_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨1, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 16777216 16777216
      (fun i j : Fin 1 => matAt 1 qMat0 (qIdx_1_even i) (qIdx_1_even j))
      (fun i j : Fin 1 => (qLZ_1_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_1_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 16777216 16777216
      (fun i j : Fin 1 => qNum ⟨1, by omega⟩ (qIdx_1_even i) (qIdx_1_even j))
      (fun i j : Fin 1 => (qLZ_1_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_1_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨1, by omega⟩ = matAt 1 qMat0 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_1_even := by decide
  have hpar : ∀ i : Fin 1, (qIdx_1_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 1).any (fun i => qIdx_1_even i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_1_even i == c)))
      then matAt 1 qMat0 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 1).any (fun i => qIdx_1_even i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_1_even i == c)))
      then qNum ⟨1, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨1, by omega⟩ = matAt 1 qMat0 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_1_even ∨ c ∉ Set.range qIdx_1_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨1, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 1).any (fun i => qIdx_1_even i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_1_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_1_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_1_odd : Fin 1 → Fin 34 := fun i => ([⟨17, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_1_odd_r0 : List ℤ := [8589934592]
def qLZ_1_odd_arr : List (List ℤ) := [qLZ_1_odd_r0]
def qDZ_1_odd_arr : List ℤ := [10550]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_1_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨1, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 1 => matAt 1 qMat0 (qIdx_1_odd i) (qIdx_1_odd j))
      (fun i j : Fin 1 => (qLZ_1_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_1_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 1 => qNum ⟨1, by omega⟩ (qIdx_1_odd i) (qIdx_1_odd j))
      (fun i j : Fin 1 => (qLZ_1_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_1_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨1, by omega⟩ = matAt 1 qMat0 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_1_odd := by decide
  have hpar : ∀ i : Fin 1, (qIdx_1_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 1).any (fun i => qIdx_1_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_1_odd i == c)))
      then matAt 1 qMat0 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 1).any (fun i => qIdx_1_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_1_odd i == c)))
      then qNum ⟨1, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨1, by omega⟩ = matAt 1 qMat0 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_1_odd ∨ c ∉ Set.range qIdx_1_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨1, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 1).any (fun i => qIdx_1_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_1_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_1_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_11_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 11 qMat5 a b == matAt 11 qMat5 b a) && (if a.1 % 2 != b.1 % 2 then matAt 11 qMat5 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_11 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨11, by omega⟩ a b == qNum ⟨11, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨11, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨11, by omega⟩ = matAt 11 qMat5 := rfl
  rw [hq]; exact hQ_symm_par_11_raw
def qIdx_11_even : Fin 6 → Fin 34 := fun i => ([⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_11_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0]
def qLZ_11_even_r1 : List ℤ := [-3091013412, 8589934592, 0, 0, 0, 0]
def qLZ_11_even_r2 : List ℤ := [2298690383, 1007964517, 8589934592, 0, 0, 0]
def qLZ_11_even_r3 : List ℤ := [-1131951934, 15703006891, 3257714590, 8589934592, 0, 0]
def qLZ_11_even_r4 : List ℤ := [-1790201473, -25327800946, 15325101063, -15716503016, 8589934592, 0]
def qLZ_11_even_r5 : List ℤ := [1067860218, 25281504854, -28838793187, 15863380188, -11417291839, 8589934592]
def qLZ_11_even_arr : List (List ℤ) := [qLZ_11_even_r0, qLZ_11_even_r1, qLZ_11_even_r2, qLZ_11_even_r3, qLZ_11_even_r4, qLZ_11_even_r5]
def qDZ_11_even_arr : List ℤ := [11529957, 1094392, 1913428, 125868, 201829, 128847]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_11_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨11, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 6 => matAt 11 qMat5 (qIdx_11_even i) (qIdx_11_even j))
      (fun i j : Fin 6 => (qLZ_11_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_11_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 6 => qNum ⟨11, by omega⟩ (qIdx_11_even i) (qIdx_11_even j))
      (fun i j : Fin 6 => (qLZ_11_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_11_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨11, by omega⟩ = matAt 11 qMat5 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_11_even := by decide
  have hpar : ∀ i : Fin 6, (qIdx_11_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 6).any (fun i => qIdx_11_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_11_even i == c)))
      then matAt 11 qMat5 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 6).any (fun i => qIdx_11_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_11_even i == c)))
      then qNum ⟨11, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨11, by omega⟩ = matAt 11 qMat5 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_11_even ∨ c ∉ Set.range qIdx_11_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨11, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 6).any (fun i => qIdx_11_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_11_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_11_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_11_odd : Fin 6 → Fin 34 := fun i => ([⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_11_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0]
def qLZ_11_odd_r1 : List ℤ := [16881018096, 17179869184, 0, 0, 0, 0]
def qLZ_11_odd_r2 : List ℤ := [65287376192, 9231204252, 17179869184, 0, 0, 0]
def qLZ_11_odd_r3 : List ℤ := [73402186863, 10377051503, 18323746441, 17179869184, 0, 0]
def qLZ_11_odd_r4 : List ℤ := [37777031030, 5340411653, 9429426094, 1659407005, 17179869184, 0]
def qLZ_11_odd_r5 : List ℤ := [-174828855725, -24717728715, -43642999123, -7683530413, -3265389405, 17179869184]
def qLZ_11_odd_arr : List (List ℤ) := [qLZ_11_odd_r0, qLZ_11_odd_r1, qLZ_11_odd_r2, qLZ_11_odd_r3, qLZ_11_odd_r4, qLZ_11_odd_r5]
def qDZ_11_odd_arr : List ℤ := [33986, 164489, 310366, 101922, 100168, 142909]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_11_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨11, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 6 => matAt 11 qMat5 (qIdx_11_odd i) (qIdx_11_odd j))
      (fun i j : Fin 6 => (qLZ_11_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_11_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 6 => qNum ⟨11, by omega⟩ (qIdx_11_odd i) (qIdx_11_odd j))
      (fun i j : Fin 6 => (qLZ_11_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_11_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨11, by omega⟩ = matAt 11 qMat5 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_11_odd := by decide
  have hpar : ∀ i : Fin 6, (qIdx_11_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 6).any (fun i => qIdx_11_odd i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_11_odd i == c)))
      then matAt 11 qMat5 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 6).any (fun i => qIdx_11_odd i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_11_odd i == c)))
      then qNum ⟨11, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨11, by omega⟩ = matAt 11 qMat5 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_11_odd ∨ c ∉ Set.range qIdx_11_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨11, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 6).any (fun i => qIdx_11_odd i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_11_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_11_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_21_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 21 qMat10 a b == matAt 21 qMat10 b a) && (if a.1 % 2 != b.1 % 2 then matAt 21 qMat10 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_21 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨21, by omega⟩ a b == qNum ⟨21, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨21, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨21, by omega⟩ = matAt 21 qMat10 := rfl
  rw [hq]; exact hQ_symm_par_21_raw
def qIdx_21_even : Fin 11 → Fin 34 := fun i => ([⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_21_even_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_21_even_r1 : List ℤ := [16001621512, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_21_even_r2 : List ℤ := [-1189021077, 13142275207, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_21_even_r3 : List ℤ := [-24825699458, 30658979632, 18909255303, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_21_even_r4 : List ℤ := [4067371040, 5878970603, -20694868620, 6857834401, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_21_even_r5 : List ℤ := [5069362173, 1447674166, -31046016769, 7772708204, 17935389715, 17179869184, 0, 0, 0, 0, 0]
def qLZ_21_even_r6 : List ℤ := [6069226594, 9610745899, 56554503863, -14703894253, -30242289821, -5989192543, 17179869184, 0, 0, 0, 0]
def qLZ_21_even_r7 : List ℤ := [22556732987, 5123642327, 98305992935, -34250834547, -58509286199, -11373220429, 17207738501, 17179869184, 0, 0, 0]
def qLZ_21_even_r8 : List ℤ := [4919155103, 1059070957, -84466060390, 23107207879, 48942940760, 9310315975, -12435209549, -8789362885, 17179869184, 0, 0]
def qLZ_21_even_r9 : List ℤ := [-7196312999, 16155480283, -32945838424, 18322133341, 26173460153, 4722281101, -6359773783, -5161578846, 3396682050, 17179869184, 0]
def qLZ_21_even_r10 : List ℤ := [13426259518, 3540730000, 18679101473, -8685129673, -11425455199, -2306225151, 4136299880, 3268626164, -60101827, -579318066, 17179869184]
def qLZ_21_even_arr : List (List ℤ) := [qLZ_21_even_r0, qLZ_21_even_r1, qLZ_21_even_r2, qLZ_21_even_r3, qLZ_21_even_r4, qLZ_21_even_r5, qLZ_21_even_r6, qLZ_21_even_r7, qLZ_21_even_r8, qLZ_21_even_r9, qLZ_21_even_r10]
def qDZ_21_even_arr : List ℤ := [4842432, 2639614, 1356281, 897666, 196591, 289363, 326370, 424370, 154824, 127042, 48839]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_21_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨21, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 11 => matAt 21 qMat10 (qIdx_21_even i) (qIdx_21_even j))
      (fun i j : Fin 11 => (qLZ_21_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_21_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 11 => qNum ⟨21, by omega⟩ (qIdx_21_even i) (qIdx_21_even j))
      (fun i j : Fin 11 => (qLZ_21_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_21_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨21, by omega⟩ = matAt 21 qMat10 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_21_even := by decide
  have hpar : ∀ i : Fin 11, (qIdx_21_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 11).any (fun i => qIdx_21_even i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_21_even i == c)))
      then matAt 21 qMat10 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 11).any (fun i => qIdx_21_even i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_21_even i == c)))
      then qNum ⟨21, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨21, by omega⟩ = matAt 21 qMat10 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_21_even ∨ c ∉ Set.range qIdx_21_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨21, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 11).any (fun i => qIdx_21_even i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_21_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_21_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_21_odd : Fin 11 → Fin 34 := fun i => ([⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_21_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_21_odd_r1 : List ℤ := [24388789212, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_21_odd_r2 : List ℤ := [-15853611139, -9231510988, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_21_odd_r3 : List ℤ := [1103938064, 16498662672, -18015636632, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_21_odd_r4 : List ℤ := [-14422257396, -36900558342, 38661788338, -30051927554, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_21_odd_r5 : List ℤ := [-9330273057, -58632313227, 63290133025, -55345519730, 19649238335, 17179869184, 0, 0, 0, 0, 0]
def qLZ_21_odd_r6 : List ℤ := [-412971516, 1997505925, -2272207299, 2277748040, -749225183, -402282275, 17179869184, 0, 0, 0, 0]
def qLZ_21_odd_r7 : List ℤ := [16405245898, -4543652598, 7214221424, -13873190889, 3847254581, 2900866749, -102965744, 17179869184, 0, 0, 0]
def qLZ_21_odd_r8 : List ℤ := [32585332392, -25943589912, 32971432580, -45025834429, 13659695604, 8823976567, -310878268, 12475126861, 17179869184, 0, 0]
def qLZ_21_odd_r9 : List ℤ := [-48639799598, -47259202444, 45425253504, -21628702908, 10300819771, 2408468662, 137769339, -7927666681, -3184270325, 17179869184, 0]
def qLZ_21_odd_r10 : List ℤ := [-37965570785, 13307212049, -19799828939, 34973420944, -9864717330, -7212952708, 321105893, -12395483838, -6446885990, 3806355393, 17179869184]
def qLZ_21_odd_arr : List (List ℤ) := [qLZ_21_odd_r0, qLZ_21_odd_r1, qLZ_21_odd_r2, qLZ_21_odd_r3, qLZ_21_odd_r4, qLZ_21_odd_r5, qLZ_21_odd_r6, qLZ_21_odd_r7, qLZ_21_odd_r8, qLZ_21_odd_r9, qLZ_21_odd_r10]
def qDZ_21_odd_arr : List ℤ := [858054, 464818, 71258, 1023872, 236437, 332295, 262401, 95069, 305521, 223466, 139934]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_21_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨21, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 11 => matAt 21 qMat10 (qIdx_21_odd i) (qIdx_21_odd j))
      (fun i j : Fin 11 => (qLZ_21_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_21_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 11 => qNum ⟨21, by omega⟩ (qIdx_21_odd i) (qIdx_21_odd j))
      (fun i j : Fin 11 => (qLZ_21_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_21_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨21, by omega⟩ = matAt 21 qMat10 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_21_odd := by decide
  have hpar : ∀ i : Fin 11, (qIdx_21_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 11).any (fun i => qIdx_21_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_21_odd i == c)))
      then matAt 21 qMat10 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 11).any (fun i => qIdx_21_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_21_odd i == c)))
      then qNum ⟨21, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨21, by omega⟩ = matAt 21 qMat10 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_21_odd ∨ c ∉ Set.range qIdx_21_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨21, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 11).any (fun i => qIdx_21_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_21_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_21_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_31_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 31 qMat15 a b == matAt 31 qMat15 b a) && (if a.1 % 2 != b.1 % 2 then matAt 31 qMat15 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_31 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨31, by omega⟩ a b == qNum ⟨31, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨31, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨31, by omega⟩ = matAt 31 qMat15 := rfl
  rw [hq]; exact hQ_symm_par_31_raw
def qIdx_31_even : Fin 16 → Fin 34 := fun i => ([⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_31_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_even_r1 : List ℤ := [25289963486, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_even_r2 : List ℤ := [17185584030, -4732558924, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_even_r3 : List ℤ := [-3248711360, -4779725116, 3108388024, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_even_r4 : List ℤ := [-19160602532, -1104588290, -3228089286, 138792136, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_even_r5 : List ℤ := [-7876488670, -13654533567, 9250383323, 1076270228, 277011774, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_even_r6 : List ℤ := [4408194336, -7212306466, 6722592263, 545471512, -12989033, 3010055249, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_even_r7 : List ℤ := [-9792444979, -3507704136, 725521821, 291639860, 213255577, 1569174196, 90022116, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_even_r8 : List ℤ := [9969773148, 13442082953, -8650326944, -1058708602, -311473916, -5777103612, -744866371, -220392061, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_even_r9 : List ℤ := [25670200464, -10909616373, 14188034315, 797399486, -366348236, 4393662586, 1112024145, -93687118, -2495693654, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_31_even_r10 : List ℤ := [-22920217181, 3637686464, -7786627737, -237329347, 387023517, -1340606056, -585848391, 149331870, 532290136, -2463016072, 8589934592, 0, 0, 0, 0, 0]
def qLZ_31_even_r11 : List ℤ := [-38115038765, -8193008474, -1512371039, 697940438, 775212358, 3794106138, -29717499, 395646126, -3163149283, -2447915580, 1791258597, 8589934592, 0, 0, 0, 0]
def qLZ_31_even_r12 : List ℤ := [-38525337021, -256564738, -7939243569, 77066670, 704782756, 432530562, -562578533, 318957988, -952082145, -3456164408, 2115657650, 2571390711, 8589934592, 0, 0, 0]
def qLZ_31_even_r13 : List ℤ := [30803203214, 32082228400, -19139929105, -2547559393, -873024437, -13852215319, -1674169840, -583564042, 9677388241, -1076281091, -528772797, -3196231679, -983114827, 8589934592, 0, 0]
def qLZ_31_even_r14 : List ℤ := [-5328436977, 6928418986, -6679873108, -525960173, 30925565, -2887953561, -541602407, -28609835, 1830240186, -1291544884, 535179476, 75562721, 446913775, 592966405, 8589934592, 0]
def qLZ_31_even_r15 : List ℤ := [47118010548, 11889380849, 532357468, -1028303157, -983793075, -5459819626, -85678991, -500527031, 4342093497, 2685949020, -2085657252, -3394211004, -2242925404, 1525214753, -214402373, 8589934592]
def qLZ_31_even_arr : List (List ℤ) := [qLZ_31_even_r0, qLZ_31_even_r1, qLZ_31_even_r2, qLZ_31_even_r3, qLZ_31_even_r4, qLZ_31_even_r5, qLZ_31_even_r6, qLZ_31_even_r7, qLZ_31_even_r8, qLZ_31_even_r9, qLZ_31_even_r10, qLZ_31_even_r11, qLZ_31_even_r12, qLZ_31_even_r13, qLZ_31_even_r14, qLZ_31_even_r15]
def qDZ_31_even_arr : List ℤ := [1333718, 4430954, 112430, 142815, 173513, 70855, 85824, 168621, 30965, 59146, 48079, 54377, 47226, 97510, 15861, 40603]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_31_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨31, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 16 => matAt 31 qMat15 (qIdx_31_even i) (qIdx_31_even j))
      (fun i j : Fin 16 => (qLZ_31_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_31_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 16 => qNum ⟨31, by omega⟩ (qIdx_31_even i) (qIdx_31_even j))
      (fun i j : Fin 16 => (qLZ_31_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_31_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨31, by omega⟩ = matAt 31 qMat15 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_31_even := by decide
  have hpar : ∀ i : Fin 16, (qIdx_31_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 16).any (fun i => qIdx_31_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_31_even i == c)))
      then matAt 31 qMat15 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 16).any (fun i => qIdx_31_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_31_even i == c)))
      then qNum ⟨31, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨31, by omega⟩ = matAt 31 qMat15 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_31_even ∨ c ∉ Set.range qIdx_31_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨31, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 16).any (fun i => qIdx_31_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_31_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_31_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_31_odd : Fin 16 → Fin 34 := fun i => ([⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_31_odd_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_odd_r1 : List ℤ := [203899833, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_odd_r2 : List ℤ := [-5459690357, 12493789209, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_odd_r3 : List ℤ := [-6640392576, 8811724335, -5015257090, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_odd_r4 : List ℤ := [-5189222066, -2150912705, -11763556554, 814767658, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_odd_r5 : List ℤ := [-1742734055, 743160541, -19524179395, -4116229325, 18325060527, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_odd_r6 : List ℤ := [-527520829, -21797300266, 10678009479, -7826818915, -11861505745, -282292638, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_odd_r7 : List ℤ := [-1793887079, -25174651334, 25801737122, -2240935732, -29498978589, -5110455531, 4132890656, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_odd_r8 : List ℤ := [52090842, -9815402148, 19012462322, -7514448115, -12077257253, -409434810, 4389222939, 2115983575, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_31_odd_r9 : List ℤ := [-2020644607, 6994283583, 23210967838, 2219025833, -15152018208, -3516999721, 755134858, 2913393760, -930897621, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_31_odd_r10 : List ℤ := [-62079582, 26073642186, 37965389101, 1829759232, -15852415459, -3543141241, 905468672, 2989766395, -1042090366, 4379963117, 8589934592, 0, 0, 0, 0, 0]
def qLZ_31_odd_r11 : List ℤ := [6912591849, 30971360124, -24162885771, -3118846226, 35822605196, 7756870109, -2772231342, -6873435502, 414608237, -14283371567, -2201088093, 8589934592, 0, 0, 0, 0]
def qLZ_31_odd_r12 : List ℤ := [21503386346, 42002426570, -19129147015, 1128230522, 33305469581, 6397814125, -4752332176, -6813994887, -1753336484, -10583999695, -1275266151, 5825163337, 8589934592, 0, 0, 0]
def qLZ_31_odd_r13 : List ℤ := [12273555362, 19417070089, 16999713801, 2166406358, -4965447506, -1339870587, -810416209, 551047660, -1277164186, 2300578914, 404430247, -231670803, 1022183672, 8589934592, 0, 0]
def qLZ_31_odd_r14 : List ℤ := [346334461, -1551481703, 28678841030, 6597347133, -27513060675, -6965075056, 195208675, 5183026981, -2687696866, 12928233731, 1803592202, -4146030535, 123819423, 2267628332, 8589934592, 0]
def qLZ_31_odd_r15 : List ℤ := [-1202976153, 17204373461, -119556475130, -23279525394, 116442040782, 28284781055, -2728640664, -21840321749, 9001107316, -51921043989, -7367405314, 16637321428, -90026456, -8733352876, -21303419003, 8589934592]
def qLZ_31_odd_arr : List (List ℤ) := [qLZ_31_odd_r0, qLZ_31_odd_r1, qLZ_31_odd_r2, qLZ_31_odd_r3, qLZ_31_odd_r4, qLZ_31_odd_r5, qLZ_31_odd_r6, qLZ_31_odd_r7, qLZ_31_odd_r8, qLZ_31_odd_r9, qLZ_31_odd_r10, qLZ_31_odd_r11, qLZ_31_odd_r12, qLZ_31_odd_r13, qLZ_31_odd_r14, qLZ_31_odd_r15]
def qDZ_31_odd_arr : List ℤ := [3852193, 1262932, 559343, 7370517, 110386, 360265, 263349, 249189, 97713, 34192, 110016, 42112, 137696, 36512, 24746, 205542]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_31_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨31, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 16 => matAt 31 qMat15 (qIdx_31_odd i) (qIdx_31_odd j))
      (fun i j : Fin 16 => (qLZ_31_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_31_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 16 => qNum ⟨31, by omega⟩ (qIdx_31_odd i) (qIdx_31_odd j))
      (fun i j : Fin 16 => (qLZ_31_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_31_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨31, by omega⟩ = matAt 31 qMat15 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_31_odd := by decide
  have hpar : ∀ i : Fin 16, (qIdx_31_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 16).any (fun i => qIdx_31_odd i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_31_odd i == c)))
      then matAt 31 qMat15 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 16).any (fun i => qIdx_31_odd i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_31_odd i == c)))
      then qNum ⟨31, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨31, by omega⟩ = matAt 31 qMat15 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_31_odd ∨ c ∉ Set.range qIdx_31_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨31, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 16).any (fun i => qIdx_31_odd i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_31_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_31_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_41_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 41 qMat20 a b == matAt 41 qMat20 b a) && (if a.1 % 2 != b.1 % 2 then matAt 41 qMat20 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_41 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨41, by omega⟩ a b == qNum ⟨41, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨41, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨41, by omega⟩ = matAt 41 qMat20 := rfl
  rw [hq]; exact hQ_symm_par_41_raw
def qIdx_41_even : Fin 15 → Fin 34 := fun i => ([⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_41_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_even_r1 : List ℤ := [18300546371, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_even_r2 : List ℤ := [-13970525358, 5686577534, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_even_r3 : List ℤ := [1521047664, -2234849561, -7968822526, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_even_r4 : List ℤ := [6169813432, -3883271021, -7452654985, 3591096586, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_even_r5 : List ℤ := [3122737796, 4870307008, -3230743479, 6638361949, 3130957049, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_even_r6 : List ℤ := [12691905881, 6902177086, -5039674812, 7382521594, 3740440862, 7840620959, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_even_r7 : List ℤ := [5219975708, -1759529392, 15785803049, -21212283293, -11661001482, -16869464650, -2057140172, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_even_r8 : List ℤ := [49992093507, -2182003688, -1483483706, -15485377271, -5673913245, -13209963349, 160590787, 7010697745, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_41_even_r9 : List ℤ := [11828171476, -2109859763, -5402610937, 890824543, 1591048631, -192846177, 354038407, 210053335, 1657483866, 8589934592, 0, 0, 0, 0, 0]
def qLZ_41_even_r10 : List ℤ := [-25716161925, 3779846407, -5517283889, 17322312853, 7850184663, 14850055325, 1070889810, -6180990450, -4768830792, 213979250, 8589934592, 0, 0, 0, 0]
def qLZ_41_even_r11 : List ℤ := [11003688073, 713636094, -7818625123, 6177998092, 4082410570, 4823439136, 1088363622, -1199636082, 1128283410, 804078101, 634021825, 8589934592, 0, 0, 0]
def qLZ_41_even_r12 : List ℤ := [24322726036, -9368160767, 10071302683, -26592701197, -12271785144, -23827464365, -2516934233, 8460537063, 5323793443, -329087724, -2257113347, -1052321341, 8589934592, 0, 0]
def qLZ_41_even_r13 : List ℤ := [3021864082, -3403796349, -1576718772, -1828830986, -257780110, -2600438786, -356064936, 465293526, 640957686, 393404172, -229520936, 4323362, 382379518, 8589934592, 0]
def qLZ_41_even_r14 : List ℤ := [3652310694, 7123133678, -4617005010, 9866036360, 4615923852, 9927388179, 1720291809, -2232268342, -323656430, 31126219, 1070104386, 646073981, -1369496522, -2490101635, 8589934592]
def qLZ_41_even_arr : List (List ℤ) := [qLZ_41_even_r0, qLZ_41_even_r1, qLZ_41_even_r2, qLZ_41_even_r3, qLZ_41_even_r4, qLZ_41_even_r5, qLZ_41_even_r6, qLZ_41_even_r7, qLZ_41_even_r8, qLZ_41_even_r9, qLZ_41_even_r10, qLZ_41_even_r11, qLZ_41_even_r12, qLZ_41_even_r13, qLZ_41_even_r14]
def qDZ_41_even_arr : List ℤ := [693905, 2725244, 2000647, 949132, 145350, 216138, 314094, 488356, 417417, 95678, 160746, 179924, 264268, 30273, 228040]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_41_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨41, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 15 => matAt 41 qMat20 (qIdx_41_even i) (qIdx_41_even j))
      (fun i j : Fin 15 => (qLZ_41_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_41_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 15 => qNum ⟨41, by omega⟩ (qIdx_41_even i) (qIdx_41_even j))
      (fun i j : Fin 15 => (qLZ_41_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_41_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨41, by omega⟩ = matAt 41 qMat20 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_41_even := by decide
  have hpar : ∀ i : Fin 15, (qIdx_41_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 15).any (fun i => qIdx_41_even i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_41_even i == c)))
      then matAt 41 qMat20 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 15).any (fun i => qIdx_41_even i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_41_even i == c)))
      then qNum ⟨41, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨41, by omega⟩ = matAt 41 qMat20 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_41_even ∨ c ∉ Set.range qIdx_41_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨41, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 15).any (fun i => qIdx_41_even i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_41_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_41_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_41_odd : Fin 15 → Fin 34 := fun i => ([⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_41_odd_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_odd_r1 : List ℤ := [6800158162, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_odd_r2 : List ℤ := [975185437, -1742419365, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_odd_r3 : List ℤ := [-10517587392, 8499606054, -5220155362, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_odd_r4 : List ℤ := [-5193365715, 3243772683, -1619061631, 2802790726, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_odd_r5 : List ℤ := [3176378628, 7384667817, -3191631254, 4508427006, 877504892, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_odd_r6 : List ℤ := [3016292616, 9603774017, -8240737817, 5782192336, 1008671161, 8449556433, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_odd_r7 : List ℤ := [-6142482897, 7095421730, 386642628, 5683245065, 1404808026, 5268310154, -1237765820, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_41_odd_r8 : List ℤ := [-9528029781, 180674243, 3343313900, 1512444975, 600685028, -1404078429, -2713073329, 3288867798, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_41_odd_r9 : List ℤ := [-8944863664, 7433055960, -10535937061, 5676669157, 1095896391, 3750622751, 4869850254, -470135228, -108261458, 8589934592, 0, 0, 0, 0, 0]
def qLZ_41_odd_r10 : List ℤ := [-5590553513, -5636095825, -15506982605, -4014718916, -1326852753, -8069915713, 9000489662, -8802173405, -4870844692, 2923788339, 8589934592, 0, 0, 0, 0]
def qLZ_41_odd_r11 : List ℤ := [-42324159057, -17787323282, -20560562232, -8005023325, -1829677548, -27274269038, 9934626341, -10012591648, -1095334741, 6211299344, 10526758864, 8589934592, 0, 0, 0]
def qLZ_41_odd_r12 : List ℤ := [-7057125673, -11681283204, -3319389460, -7328587473, -1669096434, -12497206028, 2240400819, -5207621619, -1791104176, 1434901029, 3181433655, 2058190122, 8589934592, 0, 0]
def qLZ_41_odd_r13 : List ℤ := [9048444182, -463017362, -7239856824, -1857598081, -796006913, 604618373, 4964139850, -5190908714, -4307985266, 645170410, 1720740985, 105922347, 302809983, 8589934592, 0]
def qLZ_41_odd_r14 : List ℤ := [-9364593575, -2182608333, -8925955685, -802163724, -324131075, -4934551024, 4614797343, -3590346771, -1318030978, 1956560141, 3262061804, 2119623294, 75642084, 252820220, 8589934592]
def qLZ_41_odd_arr : List (List ℤ) := [qLZ_41_odd_r0, qLZ_41_odd_r1, qLZ_41_odd_r2, qLZ_41_odd_r3, qLZ_41_odd_r4, qLZ_41_odd_r5, qLZ_41_odd_r6, qLZ_41_odd_r7, qLZ_41_odd_r8, qLZ_41_odd_r9, qLZ_41_odd_r10, qLZ_41_odd_r11, qLZ_41_odd_r12, qLZ_41_odd_r13, qLZ_41_odd_r14]
def qDZ_41_odd_arr : List ℤ := [350540, 455135, 1284720, 487682, 171421, 80885, 79353, 97456, 60271, 295895, 331330, 432618, 190374, 180586, 153196]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_41_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨41, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 15 => matAt 41 qMat20 (qIdx_41_odd i) (qIdx_41_odd j))
      (fun i j : Fin 15 => (qLZ_41_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_41_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 15 => qNum ⟨41, by omega⟩ (qIdx_41_odd i) (qIdx_41_odd j))
      (fun i j : Fin 15 => (qLZ_41_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_41_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨41, by omega⟩ = matAt 41 qMat20 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_41_odd := by decide
  have hpar : ∀ i : Fin 15, (qIdx_41_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 15).any (fun i => qIdx_41_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_41_odd i == c)))
      then matAt 41 qMat20 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 15).any (fun i => qIdx_41_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_41_odd i == c)))
      then qNum ⟨41, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨41, by omega⟩ = matAt 41 qMat20 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_41_odd ∨ c ∉ Set.range qIdx_41_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨41, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 15).any (fun i => qIdx_41_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_41_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_41_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_51_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 51 qMat25 a b == matAt 51 qMat25 b a) && (if a.1 % 2 != b.1 % 2 then matAt 51 qMat25 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_51 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨51, by omega⟩ a b == qNum ⟨51, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨51, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨51, by omega⟩ = matAt 51 qMat25 := rfl
  rw [hq]; exact hQ_symm_par_51_raw
def qIdx_51_even : Fin 12 → Fin 34 := fun i => ([⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_51_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_51_even_r1 : List ℤ := [15167755777, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_51_even_r2 : List ℤ := [3477775096, 1795940602, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_51_even_r3 : List ℤ := [-1086643373, -4796601788, -3555046848, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_51_even_r4 : List ℤ := [9301599394, 3210375751, 27804844939, 1544658784, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_51_even_r5 : List ℤ := [5653484284, -2491186015, 9859872482, 5844365262, 3744347679, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_51_even_r6 : List ℤ := [1911532192, 6476451525, -8128336906, -6734792018, -3770562608, -6056095515, 8589934592, 0, 0, 0, 0, 0]
def qLZ_51_even_r7 : List ℤ := [-3716829891, -2087847677, -4042555551, 496376181, -760649008, 263279545, -688856964, 8589934592, 0, 0, 0, 0]
def qLZ_51_even_r8 : List ℤ := [4082819799, 6065509261, 6195274442, -4829988255, 188286705, -3983846364, 4204275170, -692007101, 8589934592, 0, 0, 0]
def qLZ_51_even_r9 : List ℤ := [2337837330, -10524782746, -23888065030, 12545932315, -2807095290, 10368841206, -8943912711, 1652736531, -3729535989, 8589934592, 0, 0]
def qLZ_51_even_r10 : List ℤ := [2062046782, 5879293992, 5771653445, -5596957425, -49902564, -4698809563, 4603624980, -660387687, 1313244213, -2333502029, 8589934592, 0]
def qLZ_51_even_r11 : List ℤ := [-9482839858, -3587675973, -14762826512, -842694976, -3577287158, -1283584199, 188182170, 824800311, -745189073, 998642984, -294799744, 8589934592]
def qLZ_51_even_arr : List (List ℤ) := [qLZ_51_even_r0, qLZ_51_even_r1, qLZ_51_even_r2, qLZ_51_even_r3, qLZ_51_even_r4, qLZ_51_even_r5, qLZ_51_even_r6, qLZ_51_even_r7, qLZ_51_even_r8, qLZ_51_even_r9, qLZ_51_even_r10, qLZ_51_even_r11]
def qDZ_51_even_arr : List ℤ := [1280315, 637888, 115334, 642455, 1101668, 345084, 167151, 157497, 331677, 542627, 156295, 119839]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_51_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨51, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 12 => matAt 51 qMat25 (qIdx_51_even i) (qIdx_51_even j))
      (fun i j : Fin 12 => (qLZ_51_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_51_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 12 => qNum ⟨51, by omega⟩ (qIdx_51_even i) (qIdx_51_even j))
      (fun i j : Fin 12 => (qLZ_51_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_51_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨51, by omega⟩ = matAt 51 qMat25 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_51_even := by decide
  have hpar : ∀ i : Fin 12, (qIdx_51_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 12).any (fun i => qIdx_51_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_51_even i == c)))
      then matAt 51 qMat25 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 12).any (fun i => qIdx_51_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_51_even i == c)))
      then qNum ⟨51, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨51, by omega⟩ = matAt 51 qMat25 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_51_even ∨ c ∉ Set.range qIdx_51_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨51, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 12).any (fun i => qIdx_51_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_51_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_51_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_51_odd : Fin 13 → Fin 34 := fun i => ([⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_51_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_51_odd_r1 : List ℤ := [1097654469, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_51_odd_r2 : List ℤ := [2369088654, 652344756, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_51_odd_r3 : List ℤ := [-4867807517, -1342263284, -3027415222, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_51_odd_r4 : List ℤ := [-5005445948, -1376356352, -3115563038, 3241710335, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_51_odd_r5 : List ℤ := [-4179623902, -1153303859, -2599070981, 2713107650, 1422639970, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_51_odd_r6 : List ℤ := [-16005257851, -4412016234, -9954052075, 10383616216, 5452050077, 12777722986, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_51_odd_r7 : List ℤ := [-27054545705, -7454216936, -16827265403, 17547247123, 9220826643, 21587546482, 19255419565, 17179869184, 0, 0, 0, 0, 0]
def qLZ_51_odd_r8 : List ℤ := [-11930224492, -3286194098, -7420358907, 7736857521, 4066961194, 9517825731, 8490541084, 4814329007, 17179869184, 0, 0, 0, 0]
def qLZ_51_odd_r9 : List ℤ := [11795171521, 3246087324, 7337921123, -7645015296, -4025795638, -9400102742, -8390400581, -4761993508, -2189107278, 17179869184, 0, 0, 0]
def qLZ_51_odd_r10 : List ℤ := [33927912315, 9350511558, 21101979899, -22008590882, -11559813662, -27079847696, -24150668303, -13687236372, -6280190798, 1568209505, 17179869184, 0, 0]
def qLZ_51_odd_r11 : List ℤ := [27777350042, 7654299117, 17276777530, -18017735777, -9466003267, -22168056763, -19771133776, -11206630121, -5142422622, 1285157705, 3741119461, 17179869184, 0]
def qLZ_51_odd_r12 : List ℤ := [6820577317, 1880656259, 4242099113, -4425333930, -2323448429, -5446398551, -4855531618, -2750747841, -1261091963, 314231263, 919292928, 645640673, 17179869184]
def qLZ_51_odd_arr : List (List ℤ) := [qLZ_51_odd_r0, qLZ_51_odd_r1, qLZ_51_odd_r2, qLZ_51_odd_r3, qLZ_51_odd_r4, qLZ_51_odd_r5, qLZ_51_odd_r6, qLZ_51_odd_r7, qLZ_51_odd_r8, qLZ_51_odd_r9, qLZ_51_odd_r10, qLZ_51_odd_r11, qLZ_51_odd_r12]
def qDZ_51_odd_arr : List ℤ := [294173, 185664, 174277, 314089, 501259, 161232, 557503, 560019, 196213, 676074, 647333, 553814, 363376]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_51_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨51, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 13 => matAt 51 qMat25 (qIdx_51_odd i) (qIdx_51_odd j))
      (fun i j : Fin 13 => (qLZ_51_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_51_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 13 => qNum ⟨51, by omega⟩ (qIdx_51_odd i) (qIdx_51_odd j))
      (fun i j : Fin 13 => (qLZ_51_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_51_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨51, by omega⟩ = matAt 51 qMat25 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_51_odd := by decide
  have hpar : ∀ i : Fin 13, (qIdx_51_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 13).any (fun i => qIdx_51_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_51_odd i == c)))
      then matAt 51 qMat25 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 13).any (fun i => qIdx_51_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_51_odd i == c)))
      then qNum ⟨51, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨51, by omega⟩ = matAt 51 qMat25 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_51_odd ∨ c ∉ Set.range qIdx_51_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨51, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 13).any (fun i => qIdx_51_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_51_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_51_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_61_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 61 qMat30 a b == matAt 61 qMat30 b a) && (if a.1 % 2 != b.1 % 2 then matAt 61 qMat30 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_61 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨61, by omega⟩ a b == qNum ⟨61, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨61, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨61, by omega⟩ = matAt 61 qMat30 := rfl
  rw [hq]; exact hQ_symm_par_61_raw
def qIdx_61_even : Fin 10 → Fin 34 := fun i => ([⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_61_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_61_even_r1 : List ℤ := [174574, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_61_even_r2 : List ℤ := [92104, 197618, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_61_even_r3 : List ℤ := [-778829, 314993, -233558, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_61_even_r4 : List ℤ := [1224624, -987720, -200562, -4445182, 8589934592, 0, 0, 0, 0, 0]
def qLZ_61_even_r5 : List ℤ := [-640505, -1095261, -50616, -671496, 1890793, 8589934592, 0, 0, 0, 0]
def qLZ_61_even_r6 : List ℤ := [-73325, -267242, -38715, -642042, 1875562, 376368, 8589934592, 0, 0, 0]
def qLZ_61_even_r7 : List ℤ := [287959, -119954, 48566, -845586, 3104377, -260295, 255724, 8589934592, 0, 0]
def qLZ_61_even_r8 : List ℤ := [481725, 1018968, 122584, 1484500, -2139487, -1768600, -1109955, -112528, 8589934592, 0]
def qLZ_61_even_r9 : List ℤ := [-293599, -416240, -139697, 907300, -565430, 148852, 512, -119923, 437734, 8589934592]
def qLZ_61_even_arr : List (List ℤ) := [qLZ_61_even_r0, qLZ_61_even_r1, qLZ_61_even_r2, qLZ_61_even_r3, qLZ_61_even_r4, qLZ_61_even_r5, qLZ_61_even_r6, qLZ_61_even_r7, qLZ_61_even_r8, qLZ_61_even_r9]
def qDZ_61_even_arr : List ℤ := [395237, 175791, 363720, 200725, 107516, 350900, 159428, 390340, 187702, 171892]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_61_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨61, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 10 => matAt 61 qMat30 (qIdx_61_even i) (qIdx_61_even j))
      (fun i j : Fin 10 => (qLZ_61_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_61_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 10 => qNum ⟨61, by omega⟩ (qIdx_61_even i) (qIdx_61_even j))
      (fun i j : Fin 10 => (qLZ_61_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_61_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨61, by omega⟩ = matAt 61 qMat30 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_61_even := by decide
  have hpar : ∀ i : Fin 10, (qIdx_61_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 10).any (fun i => qIdx_61_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_61_even i == c)))
      then matAt 61 qMat30 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 10).any (fun i => qIdx_61_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_61_even i == c)))
      then qNum ⟨61, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨61, by omega⟩ = matAt 61 qMat30 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_61_even ∨ c ∉ Set.range qIdx_61_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨61, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 10).any (fun i => qIdx_61_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_61_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_61_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_61_odd : Fin 10 → Fin 34 := fun i => ([⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_61_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_61_odd_r1 : List ℤ := [-617788, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_61_odd_r2 : List ℤ := [398759, -491494, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_61_odd_r3 : List ℤ := [1072315, -967496, 845599, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_61_odd_r4 : List ℤ := [-423779, 618366, -270236, -455298, 17179869184, 0, 0, 0, 0, 0]
def qLZ_61_odd_r5 : List ℤ := [-750321, 550482, -442505, -774029, 215825, 17179869184, 0, 0, 0, 0]
def qLZ_61_odd_r6 : List ℤ := [-296148, 565340, -294327, -227616, 129029, 152150, 17179869184, 0, 0, 0]
def qLZ_61_odd_r7 : List ℤ := [-1708, -76054, 99639, 73948, -114078, -62768, -219022, 17179869184, 0, 0]
def qLZ_61_odd_r8 : List ℤ := [19177, 285659, -344158, -215571, 164925, 94023, 158367, -185971, 17179869184, 0]
def qLZ_61_odd_r9 : List ℤ := [180573, 48421, 234149, 238532, -51752, -545701, 47045, -26803, -137228, 17179869184]
def qLZ_61_odd_arr : List (List ℤ) := [qLZ_61_odd_r0, qLZ_61_odd_r1, qLZ_61_odd_r2, qLZ_61_odd_r3, qLZ_61_odd_r4, qLZ_61_odd_r5, qLZ_61_odd_r6, qLZ_61_odd_r7, qLZ_61_odd_r8, qLZ_61_odd_r9]
def qDZ_61_odd_arr : List ℤ := [784612, 438489, 492748, 659068, 848847, 195145, 204236, 212155, 301312, 299904]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_61_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨61, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 10 => matAt 61 qMat30 (qIdx_61_odd i) (qIdx_61_odd j))
      (fun i j : Fin 10 => (qLZ_61_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_61_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 10 => qNum ⟨61, by omega⟩ (qIdx_61_odd i) (qIdx_61_odd j))
      (fun i j : Fin 10 => (qLZ_61_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_61_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨61, by omega⟩ = matAt 61 qMat30 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_61_odd := by decide
  have hpar : ∀ i : Fin 10, (qIdx_61_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 10).any (fun i => qIdx_61_odd i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_61_odd i == c)))
      then matAt 61 qMat30 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 10).any (fun i => qIdx_61_odd i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_61_odd i == c)))
      then qNum ⟨61, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨61, by omega⟩ = matAt 61 qMat30 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_61_odd ∨ c ∉ Set.range qIdx_61_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨61, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 10).any (fun i => qIdx_61_odd i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_61_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_61_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_71_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 71 qMat35 a b == matAt 71 qMat35 b a) && (if a.1 % 2 != b.1 % 2 then matAt 71 qMat35 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_71 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨71, by omega⟩ a b == qNum ⟨71, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨71, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨71, by omega⟩ = matAt 71 qMat35 := rfl
  rw [hq]; exact hQ_symm_par_71_raw
def qIdx_71_even : Fin 7 → Fin 34 := fun i => ([⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_71_even_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0, 0]
def qLZ_71_even_r1 : List ℤ := [158632, 4294967296, 0, 0, 0, 0, 0]
def qLZ_71_even_r2 : List ℤ := [105966, 131256, 4294967296, 0, 0, 0, 0]
def qLZ_71_even_r3 : List ℤ := [-131621, -14497, -159714, 4294967296, 0, 0, 0]
def qLZ_71_even_r4 : List ℤ := [-99183, -191222, -963678, 92994, 4294967296, 0, 0]
def qLZ_71_even_r5 : List ℤ := [-126099, -121188, -367463, 20336, 349867, 4294967296, 0]
def qLZ_71_even_r6 : List ℤ := [-81178, -22001, -108291, -8794, -39809, 9884, 4294967296]
def qLZ_71_even_arr : List (List ℤ) := [qLZ_71_even_r0, qLZ_71_even_r1, qLZ_71_even_r2, qLZ_71_even_r3, qLZ_71_even_r4, qLZ_71_even_r5, qLZ_71_even_r6]
def qDZ_71_even_arr : List ℤ := [161431, 140517, 39015, 114261, 51353, 199987, 38689]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_71_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨71, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 7 => matAt 71 qMat35 (qIdx_71_even i) (qIdx_71_even j))
      (fun i j : Fin 7 => (qLZ_71_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_71_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 7 => qNum ⟨71, by omega⟩ (qIdx_71_even i) (qIdx_71_even j))
      (fun i j : Fin 7 => (qLZ_71_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_71_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨71, by omega⟩ = matAt 71 qMat35 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_71_even := by decide
  have hpar : ∀ i : Fin 7, (qIdx_71_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 7).any (fun i => qIdx_71_even i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_71_even i == c)))
      then matAt 71 qMat35 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 7).any (fun i => qIdx_71_even i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_71_even i == c)))
      then qNum ⟨71, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨71, by omega⟩ = matAt 71 qMat35 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_71_even ∨ c ∉ Set.range qIdx_71_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨71, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 7).any (fun i => qIdx_71_even i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_71_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_71_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_71_odd : Fin 8 → Fin 34 := fun i => ([⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_71_odd_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0, 0, 0]
def qLZ_71_odd_r1 : List ℤ := [-80750, 4294967296, 0, 0, 0, 0, 0, 0]
def qLZ_71_odd_r2 : List ℤ := [-17267, 76668, 4294967296, 0, 0, 0, 0, 0]
def qLZ_71_odd_r3 : List ℤ := [106240, -79502, 33394, 4294967296, 0, 0, 0, 0]
def qLZ_71_odd_r4 : List ℤ := [-165568, 41609, -21625, -90545, 4294967296, 0, 0, 0]
def qLZ_71_odd_r5 : List ℤ := [-159374, 127663, -538, -29461, 37090, 4294967296, 0, 0]
def qLZ_71_odd_r6 : List ℤ := [32734, 46116, 12391, 30014, -101503, -7401, 4294967296, 0]
def qLZ_71_odd_r7 : List ℤ := [-19206, -41835, -64741, -73637, 59197, 11631, -108728, 4294967296]
def qLZ_71_odd_arr : List (List ℤ) := [qLZ_71_odd_r0, qLZ_71_odd_r1, qLZ_71_odd_r2, qLZ_71_odd_r3, qLZ_71_odd_r4, qLZ_71_odd_r5, qLZ_71_odd_r6, qLZ_71_odd_r7]
def qDZ_71_odd_arr : List ℤ := [51461, 35126, 147236, 137297, 151585, 193995, 63378, 93912]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_71_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨71, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 8 => matAt 71 qMat35 (qIdx_71_odd i) (qIdx_71_odd j))
      (fun i j : Fin 8 => (qLZ_71_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_71_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 8 => qNum ⟨71, by omega⟩ (qIdx_71_odd i) (qIdx_71_odd j))
      (fun i j : Fin 8 => (qLZ_71_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_71_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨71, by omega⟩ = matAt 71 qMat35 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_71_odd := by decide
  have hpar : ∀ i : Fin 8, (qIdx_71_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 8).any (fun i => qIdx_71_odd i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_71_odd i == c)))
      then matAt 71 qMat35 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 8).any (fun i => qIdx_71_odd i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_71_odd i == c)))
      then qNum ⟨71, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨71, by omega⟩ = matAt 71 qMat35 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_71_odd ∨ c ∉ Set.range qIdx_71_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨71, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 8).any (fun i => qIdx_71_odd i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_71_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_71_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_81_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 81 qMat40 a b == matAt 81 qMat40 b a) && (if a.1 % 2 != b.1 % 2 then matAt 81 qMat40 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_81 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨81, by omega⟩ a b == qNum ⟨81, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨81, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨81, by omega⟩ = matAt 81 qMat40 := rfl
  rw [hq]; exact hQ_symm_par_81_raw
def qIdx_81_even : Fin 5 → Fin 34 := fun i => ([⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_81_even_r0 : List ℤ := [4294967296, 0, 0, 0, 0]
def qLZ_81_even_r1 : List ℤ := [-31360, 4294967296, 0, 0, 0]
def qLZ_81_even_r2 : List ℤ := [70381, -345425, 4294967296, 0, 0]
def qLZ_81_even_r3 : List ℤ := [-34614, -22371, 56437, 4294967296, 0]
def qLZ_81_even_r4 : List ℤ := [-59976, 56819, 50211, -49772, 4294967296]
def qLZ_81_even_arr : List (List ℤ) := [qLZ_81_even_r0, qLZ_81_even_r1, qLZ_81_even_r2, qLZ_81_even_r3, qLZ_81_even_r4]
def qDZ_81_even_arr : List ℤ := [264486, 58038, 72517, 200928, 259228]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_81_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨81, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 5 => matAt 81 qMat40 (qIdx_81_even i) (qIdx_81_even j))
      (fun i j : Fin 5 => (qLZ_81_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_81_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 5 => qNum ⟨81, by omega⟩ (qIdx_81_even i) (qIdx_81_even j))
      (fun i j : Fin 5 => (qLZ_81_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_81_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨81, by omega⟩ = matAt 81 qMat40 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_81_even := by decide
  have hpar : ∀ i : Fin 5, (qIdx_81_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 5).any (fun i => qIdx_81_even i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_81_even i == c)))
      then matAt 81 qMat40 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 5).any (fun i => qIdx_81_even i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_81_even i == c)))
      then qNum ⟨81, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨81, by omega⟩ = matAt 81 qMat40 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_81_even ∨ c ∉ Set.range qIdx_81_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨81, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 5).any (fun i => qIdx_81_even i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_81_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_81_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_81_odd : Fin 5 → Fin 34 := fun i => ([⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_81_odd_r0 : List ℤ := [4294967296, 0, 0, 0, 0]
def qLZ_81_odd_r1 : List ℤ := [-42049, 4294967296, 0, 0, 0]
def qLZ_81_odd_r2 : List ℤ := [-12682, 1963, 4294967296, 0, 0]
def qLZ_81_odd_r3 : List ℤ := [104314, -76303, 11156, 4294967296, 0]
def qLZ_81_odd_r4 : List ℤ := [29979, -11937, 21625, 7370, 4294967296]
def qLZ_81_odd_arr : List (List ℤ) := [qLZ_81_odd_r0, qLZ_81_odd_r1, qLZ_81_odd_r2, qLZ_81_odd_r3, qLZ_81_odd_r4]
def qDZ_81_odd_arr : List ℤ := [71464, 116692, 89456, 157785, 243012]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_81_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨81, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 5 => matAt 81 qMat40 (qIdx_81_odd i) (qIdx_81_odd j))
      (fun i j : Fin 5 => (qLZ_81_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_81_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 5 => qNum ⟨81, by omega⟩ (qIdx_81_odd i) (qIdx_81_odd j))
      (fun i j : Fin 5 => (qLZ_81_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_81_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨81, by omega⟩ = matAt 81 qMat40 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_81_odd := by decide
  have hpar : ∀ i : Fin 5, (qIdx_81_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 5).any (fun i => qIdx_81_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_81_odd i == c)))
      then matAt 81 qMat40 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 5).any (fun i => qIdx_81_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_81_odd i == c)))
      then qNum ⟨81, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨81, by omega⟩ = matAt 81 qMat40 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_81_odd ∨ c ∉ Set.range qIdx_81_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨81, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 5).any (fun i => qIdx_81_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_81_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_81_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_91_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 91 qMat45 a b == matAt 91 qMat45 b a) && (if a.1 % 2 != b.1 % 2 then matAt 91 qMat45 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_91 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨91, by omega⟩ a b == qNum ⟨91, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨91, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨91, by omega⟩ = matAt 91 qMat45 := rfl
  rw [hq]; exact hQ_symm_par_91_raw
def qIdx_91_even : Fin 2 → Fin 34 := fun i => ([⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_91_even_r0 : List ℤ := [536870912, 0]
def qLZ_91_even_r1 : List ℤ := [-25, 536870912]
def qLZ_91_even_arr : List (List ℤ) := [qLZ_91_even_r0, qLZ_91_even_r1]
def qDZ_91_even_arr : List ℤ := [17678, 33604]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_91_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨91, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 536870912 536870912
      (fun i j : Fin 2 => matAt 91 qMat45 (qIdx_91_even i) (qIdx_91_even j))
      (fun i j : Fin 2 => (qLZ_91_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_91_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 536870912 536870912
      (fun i j : Fin 2 => qNum ⟨91, by omega⟩ (qIdx_91_even i) (qIdx_91_even j))
      (fun i j : Fin 2 => (qLZ_91_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_91_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨91, by omega⟩ = matAt 91 qMat45 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_91_even := by decide
  have hpar : ∀ i : Fin 2, (qIdx_91_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 2).any (fun i => qIdx_91_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_91_even i == c)))
      then matAt 91 qMat45 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 2).any (fun i => qIdx_91_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_91_even i == c)))
      then qNum ⟨91, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨91, by omega⟩ = matAt 91 qMat45 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_91_even ∨ c ∉ Set.range qIdx_91_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨91, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 2).any (fun i => qIdx_91_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_91_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_91_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_91_odd : Fin 3 → Fin 34 := fun i => ([⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_91_odd_r0 : List ℤ := [2147483648, 0, 0]
def qLZ_91_odd_r1 : List ℤ := [14094, 2147483648, 0]
def qLZ_91_odd_r2 : List ℤ := [-16957, -43881, 2147483648]
def qLZ_91_odd_arr : List (List ℤ) := [qLZ_91_odd_r0, qLZ_91_odd_r1, qLZ_91_odd_r2]
def qDZ_91_odd_arr : List ℤ := [76160, 67653, 43916]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_91_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨91, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 3 => matAt 91 qMat45 (qIdx_91_odd i) (qIdx_91_odd j))
      (fun i j : Fin 3 => (qLZ_91_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_91_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 3 => qNum ⟨91, by omega⟩ (qIdx_91_odd i) (qIdx_91_odd j))
      (fun i j : Fin 3 => (qLZ_91_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_91_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨91, by omega⟩ = matAt 91 qMat45 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_91_odd := by decide
  have hpar : ∀ i : Fin 3, (qIdx_91_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 3).any (fun i => qIdx_91_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_91_odd i == c)))
      then matAt 91 qMat45 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 3).any (fun i => qIdx_91_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_91_odd i == c)))
      then qNum ⟨91, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨91, by omega⟩ = matAt 91 qMat45 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_91_odd ∨ c ∉ Set.range qIdx_91_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨91, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 3).any (fun i => qIdx_91_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_91_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_91_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

end PIQEC.Lower.N33
