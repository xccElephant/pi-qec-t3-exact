import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_5_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 5 qMat2 a b == matAt 5 qMat2 b a) && (if a.1 % 2 != b.1 % 2 then matAt 5 qMat2 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_5 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨5, by omega⟩ a b == qNum ⟨5, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨5, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨5, by omega⟩ = matAt 5 qMat2 := rfl
  rw [hq]; exact hQ_symm_par_5_raw
def qIdx_5_even : Fin 3 → Fin 34 := fun i => ([⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_5_even_r0 : List ℤ := [8589934592, 0, 0]
def qLZ_5_even_r1 : List ℤ := [-8167985190, 8589934592, 0]
def qLZ_5_even_r2 : List ℤ := [3448229341, -48654263546, 8589934592]
def qLZ_5_even_arr : List (List ℤ) := [qLZ_5_even_r0, qLZ_5_even_r1, qLZ_5_even_r2]
def qDZ_5_even_arr : List ℤ := [4756265, 181235, 103134]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_5_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨5, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 3 => matAt 5 qMat2 (qIdx_5_even i) (qIdx_5_even j))
      (fun i j : Fin 3 => (qLZ_5_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_5_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 3 => qNum ⟨5, by omega⟩ (qIdx_5_even i) (qIdx_5_even j))
      (fun i j : Fin 3 => (qLZ_5_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_5_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨5, by omega⟩ = matAt 5 qMat2 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_5_even := by decide
  have hpar : ∀ i : Fin 3, (qIdx_5_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 3).any (fun i => qIdx_5_even i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_5_even i == c)))
      then matAt 5 qMat2 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 3).any (fun i => qIdx_5_even i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_5_even i == c)))
      then qNum ⟨5, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨5, by omega⟩ = matAt 5 qMat2 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_5_even ∨ c ∉ Set.range qIdx_5_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨5, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 3).any (fun i => qIdx_5_even i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_5_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_5_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_5_odd : Fin 3 → Fin 34 := fun i => ([⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_5_odd_r0 : List ℤ := [4294967296, 0, 0]
def qLZ_5_odd_r1 : List ℤ := [-30076585370, 4294967296, 0]
def qLZ_5_odd_r2 : List ℤ := [-7078084022, 1026939760, 4294967296]
def qLZ_5_odd_arr : List (List ℤ) := [qLZ_5_odd_r0, qLZ_5_odd_r1, qLZ_5_odd_r2]
def qDZ_5_odd_arr : List ℤ := [18170, 253887, 561]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_5_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨5, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 3 => matAt 5 qMat2 (qIdx_5_odd i) (qIdx_5_odd j))
      (fun i j : Fin 3 => (qLZ_5_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_5_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 3 => qNum ⟨5, by omega⟩ (qIdx_5_odd i) (qIdx_5_odd j))
      (fun i j : Fin 3 => (qLZ_5_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_5_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨5, by omega⟩ = matAt 5 qMat2 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_5_odd := by decide
  have hpar : ∀ i : Fin 3, (qIdx_5_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 3).any (fun i => qIdx_5_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_5_odd i == c)))
      then matAt 5 qMat2 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 3).any (fun i => qIdx_5_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_5_odd i == c)))
      then qNum ⟨5, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨5, by omega⟩ = matAt 5 qMat2 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_5_odd ∨ c ∉ Set.range qIdx_5_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨5, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 3).any (fun i => qIdx_5_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_5_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_5_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_15_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 15 qMat7 a b == matAt 15 qMat7 b a) && (if a.1 % 2 != b.1 % 2 then matAt 15 qMat7 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_15 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨15, by omega⟩ a b == qNum ⟨15, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨15, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨15, by omega⟩ = matAt 15 qMat7 := rfl
  rw [hq]; exact hQ_symm_par_15_raw
def qIdx_15_even : Fin 8 → Fin 34 := fun i => ([⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_15_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_15_even_r1 : List ℤ := [2672961798, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_15_even_r2 : List ℤ := [-4112657309, -4123751012, 8589934592, 0, 0, 0, 0, 0]
def qLZ_15_even_r3 : List ℤ := [-437883690, -10217506987, 5892743697, 8589934592, 0, 0, 0, 0]
def qLZ_15_even_r4 : List ℤ := [3117972738, -12612984868, 4829083903, 11392907271, 8589934592, 0, 0, 0]
def qLZ_15_even_r5 : List ℤ := [7341489354, -2658890317, -3500662289, 5804610119, 4841140902, 8589934592, 0, 0]
def qLZ_15_even_r6 : List ℤ := [-4144504349, 1459369154, 2007796211, -3244961038, -2719330068, -1473857539, 8589934592, 0]
def qLZ_15_even_r7 : List ℤ := [2924436749, -60812442, -1933949821, 1535222905, 1669169926, 1012053219, -1064350812, 8589934592]
def qLZ_15_even_arr : List (List ℤ) := [qLZ_15_even_r0, qLZ_15_even_r1, qLZ_15_even_r2, qLZ_15_even_r3, qLZ_15_even_r4, qLZ_15_even_r5, qLZ_15_even_r6, qLZ_15_even_r7]
def qDZ_15_even_arr : List ℤ := [12021540, 6387719, 35762, 78502, 36378, 61682, 23168, 3666]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_15_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨15, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 8 => matAt 15 qMat7 (qIdx_15_even i) (qIdx_15_even j))
      (fun i j : Fin 8 => (qLZ_15_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_15_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 8 => qNum ⟨15, by omega⟩ (qIdx_15_even i) (qIdx_15_even j))
      (fun i j : Fin 8 => (qLZ_15_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_15_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨15, by omega⟩ = matAt 15 qMat7 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_15_even := by decide
  have hpar : ∀ i : Fin 8, (qIdx_15_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 8).any (fun i => qIdx_15_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_15_even i == c)))
      then matAt 15 qMat7 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 8).any (fun i => qIdx_15_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_15_even i == c)))
      then qNum ⟨15, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨15, by omega⟩ = matAt 15 qMat7 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_15_even ∨ c ∉ Set.range qIdx_15_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨15, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 8).any (fun i => qIdx_15_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_15_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_15_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_15_odd : Fin 8 → Fin 34 := fun i => ([⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_15_odd_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_15_odd_r1 : List ℤ := [1926943848, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_15_odd_r2 : List ℤ := [-3521534382, -11032879753, 8589934592, 0, 0, 0, 0, 0]
def qLZ_15_odd_r3 : List ℤ := [4298061692, 12684253761, 7907597674, 8589934592, 0, 0, 0, 0]
def qLZ_15_odd_r4 : List ℤ := [-604863291, 16521213029, 6924046776, 7124669123, 8589934592, 0, 0, 0]
def qLZ_15_odd_r5 : List ℤ := [2981514153, 16375520460, 2472489548, 6672906421, -1233519667, 8589934592, 0, 0]
def qLZ_15_odd_r6 : List ℤ := [1324595608, -35682713602, 2775499214, -11039940674, 6019057131, -11502052877, 8589934592, 0]
def qLZ_15_odd_r7 : List ℤ := [2448545141, -24965233922, -14715787668, -15820028615, 5525793750, -11172290931, 6197166985, 8589934592]
def qLZ_15_odd_arr : List (List ℤ) := [qLZ_15_odd_r0, qLZ_15_odd_r1, qLZ_15_odd_r2, qLZ_15_odd_r3, qLZ_15_odd_r4, qLZ_15_odd_r5, qLZ_15_odd_r6, qLZ_15_odd_r7]
def qDZ_15_odd_arr : List ℤ := [2141257, 178333, 428127, 457201, 1696889, 115493, 402854, 112149]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_15_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨15, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 8 => matAt 15 qMat7 (qIdx_15_odd i) (qIdx_15_odd j))
      (fun i j : Fin 8 => (qLZ_15_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_15_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 8 => qNum ⟨15, by omega⟩ (qIdx_15_odd i) (qIdx_15_odd j))
      (fun i j : Fin 8 => (qLZ_15_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_15_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨15, by omega⟩ = matAt 15 qMat7 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_15_odd := by decide
  have hpar : ∀ i : Fin 8, (qIdx_15_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 8).any (fun i => qIdx_15_odd i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_15_odd i == c)))
      then matAt 15 qMat7 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 8).any (fun i => qIdx_15_odd i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_15_odd i == c)))
      then qNum ⟨15, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨15, by omega⟩ = matAt 15 qMat7 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_15_odd ∨ c ∉ Set.range qIdx_15_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨15, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 8).any (fun i => qIdx_15_odd i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_15_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_15_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_25_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 25 qMat12 a b == matAt 25 qMat12 b a) && (if a.1 % 2 != b.1 % 2 then matAt 25 qMat12 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_25 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨25, by omega⟩ a b == qNum ⟨25, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨25, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨25, by omega⟩ = matAt 25 qMat12 := rfl
  rw [hq]; exact hQ_symm_par_25_raw
def qIdx_25_even : Fin 13 → Fin 34 := fun i => ([⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_25_even_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_25_even_r1 : List ℤ := [-7408242317, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_25_even_r2 : List ℤ := [-14869042090, 9565495073, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_25_even_r3 : List ℤ := [2542591207, -8196360107, -5728013548, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_25_even_r4 : List ℤ := [-12167722070, -33269845594, 17610265588, 17844095509, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_25_even_r5 : List ℤ := [-27922506144, 5843024346, 25436800998, 1428209237, 5154144134, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_25_even_r6 : List ℤ := [-12831168400, 19158493457, 4054876931, -5477221695, -5034906627, 3944452796, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_25_even_r7 : List ℤ := [40478707817, 2118737526, -49243207279, -3138326109, -14492613116, -16173303036, 7018301402, 17179869184, 0, 0, 0, 0, 0]
def qLZ_25_even_r8 : List ℤ := [-10481180616, -7325378100, 2286423675, 8581083494, 2680172821, 2605065481, 4729404849, 1401345286, 17179869184, 0, 0, 0, 0]
def qLZ_25_even_r9 : List ℤ := [18760600729, 50151943979, -8894336799, -33910653020, -17699518932, -4554513795, 3843410628, -1327475283, -25053693651, 17179869184, 0, 0, 0]
def qLZ_25_even_r10 : List ℤ := [27903949401, 82292411953, -43825908907, -42891438223, -37966811256, -10839652817, 31232868561, 10014113830, -17653963444, 11539446695, 17179869184, 0, 0]
def qLZ_25_even_r11 : List ℤ := [-13414948976, -46840023569, 8114620795, 29623143948, 16581216994, 3272439083, -6655808885, 465281957, 20176601562, -9208437810, -5281771629, 17179869184, 0]
def qLZ_25_even_r12 : List ℤ := [-6542450648, 47266725708, -2969044798, -21513484302, -15683294732, 2091300947, 18374992628, 1612340994, -7701374052, 5683105123, 6519414864, -3086202623, 17179869184]
def qLZ_25_even_arr : List (List ℤ) := [qLZ_25_even_r0, qLZ_25_even_r1, qLZ_25_even_r2, qLZ_25_even_r3, qLZ_25_even_r4, qLZ_25_even_r5, qLZ_25_even_r6, qLZ_25_even_r7, qLZ_25_even_r8, qLZ_25_even_r9, qLZ_25_even_r10, qLZ_25_even_r11, qLZ_25_even_r12]
def qDZ_25_even_arr : List ℤ := [4544422, 4152966, 549615, 202549, 2847995, 352132, 164015, 580300, 164856, 599810, 488793, 106671, 157795]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_25_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨25, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 13 => matAt 25 qMat12 (qIdx_25_even i) (qIdx_25_even j))
      (fun i j : Fin 13 => (qLZ_25_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_25_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 13 => qNum ⟨25, by omega⟩ (qIdx_25_even i) (qIdx_25_even j))
      (fun i j : Fin 13 => (qLZ_25_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_25_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨25, by omega⟩ = matAt 25 qMat12 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_25_even := by decide
  have hpar : ∀ i : Fin 13, (qIdx_25_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 13).any (fun i => qIdx_25_even i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_25_even i == c)))
      then matAt 25 qMat12 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 13).any (fun i => qIdx_25_even i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_25_even i == c)))
      then qNum ⟨25, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨25, by omega⟩ = matAt 25 qMat12 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_25_even ∨ c ∉ Set.range qIdx_25_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨25, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 13).any (fun i => qIdx_25_even i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_25_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_25_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_25_odd : Fin 13 → Fin 34 := fun i => ([⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_25_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_25_odd_r1 : List ℤ := [230987351, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_25_odd_r2 : List ℤ := [-3454623973, 9927303967, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_25_odd_r3 : List ℤ := [26118860324, -46288574875, -2861141214, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_25_odd_r4 : List ℤ := [30737439966, -72433081564, -3414564845, 22591328240, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_25_odd_r5 : List ℤ := [18486416498, -40677984947, -20453856186, 9439675994, 3975798689, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_25_odd_r6 : List ℤ := [16940649583, -27067800487, 22005747094, 14253031984, 6954591964, -12318627072, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_25_odd_r7 : List ℤ := [4815346266, -1721073392, 1846078053, 1917811903, 85934422, -989786429, 1159551971, 17179869184, 0, 0, 0, 0, 0]
def qLZ_25_odd_r8 : List ℤ := [7309983762, -17184701146, -29999598690, -226751677, -1159122110, 16367047532, -9290769555, -346468715, 17179869184, 0, 0, 0, 0]
def qLZ_25_odd_r9 : List ℤ := [317149999, -6968788661, -22168054181, -2663258003, -1531382920, 12120649499, -7473373736, -657455355, 4872977058, 17179869184, 0, 0, 0]
def qLZ_25_odd_r10 : List ℤ := [3701294647, 19391146556, -44885025298, -11865465387, -10692551476, 25033761452, -15254084122, 1447913789, 11151714043, 5618107187, 17179869184, 0, 0]
def qLZ_25_odd_r11 : List ℤ := [16811377450, -39818380645, -35445871636, 5968489409, 1943441140, 19155692557, -9868141359, -478554534, 7767496772, 4424709134, 5808613124, 17179869184, 0]
def qLZ_25_odd_r12 : List ℤ := [17233368307, -6072905813, -37650660817, -1632028888, -5706709895, 20839360099, -11025692821, 1884446768, 9419061297, 4350105430, 13777099941, 1139749821, 17179869184]
def qLZ_25_odd_arr : List (List ℤ) := [qLZ_25_odd_r0, qLZ_25_odd_r1, qLZ_25_odd_r2, qLZ_25_odd_r3, qLZ_25_odd_r4, qLZ_25_odd_r5, qLZ_25_odd_r6, qLZ_25_odd_r7, qLZ_25_odd_r8, qLZ_25_odd_r9, qLZ_25_odd_r10, qLZ_25_odd_r11, qLZ_25_odd_r12]
def qDZ_25_odd_arr : List ℤ := [5879399, 319663, 1252215, 2166531, 537610, 556142, 551394, 275846, 448797, 344737, 450525, 221734, 94666]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_25_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨25, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 13 => matAt 25 qMat12 (qIdx_25_odd i) (qIdx_25_odd j))
      (fun i j : Fin 13 => (qLZ_25_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_25_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 13 => qNum ⟨25, by omega⟩ (qIdx_25_odd i) (qIdx_25_odd j))
      (fun i j : Fin 13 => (qLZ_25_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_25_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨25, by omega⟩ = matAt 25 qMat12 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_25_odd := by decide
  have hpar : ∀ i : Fin 13, (qIdx_25_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 13).any (fun i => qIdx_25_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_25_odd i == c)))
      then matAt 25 qMat12 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 13).any (fun i => qIdx_25_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_25_odd i == c)))
      then qNum ⟨25, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨25, by omega⟩ = matAt 25 qMat12 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_25_odd ∨ c ∉ Set.range qIdx_25_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨25, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 13).any (fun i => qIdx_25_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_25_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_25_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_35_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 35 qMat17 a b == matAt 35 qMat17 b a) && (if a.1 % 2 != b.1 % 2 then matAt 35 qMat17 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_35 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨35, by omega⟩ a b == qNum ⟨35, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨35, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨35, by omega⟩ = matAt 35 qMat17 := rfl
  rw [hq]; exact hQ_symm_par_35_raw
def qIdx_35_even : Fin 16 → Fin 34 := fun i => ([⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_35_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_even_r1 : List ℤ := [2037679893, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_even_r2 : List ℤ := [-5737370897, -6846411235, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_even_r3 : List ℤ := [-876036313, 13713528414, -7805672171, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_even_r4 : List ℤ := [5409125931, -15468850625, 7827043001, -10199493736, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_even_r5 : List ℤ := [13083942501, -1860776485, -2700670812, -6614598435, -1870237462, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_even_r6 : List ℤ := [17180840144, 7627285351, -9383991974, -2589733932, -285113027, 9675488424, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_even_r7 : List ℤ := [-5445958459, 3739568371, -751635903, 4015778598, -3204833790, -1879097000, -992230654, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_even_r8 : List ℤ := [-3158119128, 5686252212, -2344987910, 4896316326, 2703231405, -2801664389, 285335439, -190071917, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_even_r9 : List ℤ := [3635924922, -613516181, -749823525, -2083526698, -2164627803, 2840518181, 454717631, 41979482, -549980695, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_35_even_r10 : List ℤ := [-20589353277, 4655369371, 2865289754, 10152666711, -7999124408, -8577790279, -4450630923, 1036722679, -609163269, 12237183, 8589934592, 0, 0, 0, 0, 0]
def qLZ_35_even_r11 : List ℤ := [-9927857215, -3251646912, 4910438941, 2729497819, 5048724733, -7409380118, -1896265709, 42501538, 935225176, -930402193, 899542025, 8589934592, 0, 0, 0, 0]
def qLZ_35_even_r12 : List ℤ := [-23688780744, -1594693120, 7659221507, 8605013510, -865508918, -12923515629, -5094308199, 801193545, 298166586, -789154176, 5119114406, 644534525, 8589934592, 0, 0, 0]
def qLZ_35_even_r13 : List ℤ := [-4968793017, 1940304327, 118603231, 2608716244, -4671169532, -1058107113, -1250395926, 408535804, -598265848, 326889864, 2091399712, -185806735, 12936049, 8589934592, 0, 0]
def qLZ_35_even_r14 : List ℤ := [-9357188465, -583480884, 2821961448, 2830201743, -5519376184, -3184113371, -2522109523, 645730106, -859173793, 373100446, 3544889329, -166971980, 316830285, 4202345828, 8589934592, 0]
def qLZ_35_even_r15 : List ℤ := [11841237174, -4985718850, -185111550, -6815166167, 7762619770, 3772340402, 2608823149, -749379961, 761559306, -321794407, -3936892791, 163254177, -354602160, -4333225116, -133942622, 8589934592]
def qLZ_35_even_arr : List (List ℤ) := [qLZ_35_even_r0, qLZ_35_even_r1, qLZ_35_even_r2, qLZ_35_even_r3, qLZ_35_even_r4, qLZ_35_even_r5, qLZ_35_even_r6, qLZ_35_even_r7, qLZ_35_even_r8, qLZ_35_even_r9, qLZ_35_even_r10, qLZ_35_even_r11, qLZ_35_even_r12, qLZ_35_even_r13, qLZ_35_even_r14, qLZ_35_even_r15]
def qDZ_35_even_arr : List ℤ := [2393523, 952218, 293431, 471784, 811260, 292094, 82197, 61792, 72039, 47466, 40440, 138351, 59606, 6594, 203049, 133333]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_35_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨35, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 16 => matAt 35 qMat17 (qIdx_35_even i) (qIdx_35_even j))
      (fun i j : Fin 16 => (qLZ_35_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_35_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 16 => qNum ⟨35, by omega⟩ (qIdx_35_even i) (qIdx_35_even j))
      (fun i j : Fin 16 => (qLZ_35_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_35_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨35, by omega⟩ = matAt 35 qMat17 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_35_even := by decide
  have hpar : ∀ i : Fin 16, (qIdx_35_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 16).any (fun i => qIdx_35_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_35_even i == c)))
      then matAt 35 qMat17 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 16).any (fun i => qIdx_35_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_35_even i == c)))
      then qNum ⟨35, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨35, by omega⟩ = matAt 35 qMat17 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_35_even ∨ c ∉ Set.range qIdx_35_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨35, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 16).any (fun i => qIdx_35_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_35_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_35_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_35_odd : Fin 17 → Fin 34 := fun i => ([⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_35_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_odd_r1 : List ℤ := [5367495125, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_odd_r2 : List ℤ := [-1069395609, -4174057378, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_odd_r3 : List ℤ := [-1877677291, -8438403013, 15403945265, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_odd_r4 : List ℤ := [7395441838, -11955376444, 9870307117, 26903652665, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_odd_r5 : List ℤ := [4925130194, 2254960361, 37183325586, -19808182791, -29176618777, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_odd_r6 : List ℤ := [4865146981, 1266308622, 41644659238, -23777365726, -33731168111, 16603963976, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_odd_r7 : List ℤ := [6398112045, 2513069500, 40852121330, -35399894678, -40136052352, 19416177929, 13973165671, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_odd_r8 : List ℤ := [-2789032030, 14087238374, 64237582497, -115158796690, -104167349887, 40752984405, 29470940075, 27528905952, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_odd_r9 : List ℤ := [-18135642471, 9869280579, 35965010018, -68976260500, -66021848361, 19837697668, 14403096681, 11771954607, 8605064099, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_35_odd_r10 : List ℤ := [-21603473165, 7321747714, 18665598960, -27219879407, -32699707050, 5250858064, 3853825764, 1014962596, 5763469357, 14692097779, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_35_odd_r11 : List ℤ := [1553439464, 4527128300, 29712926304, -34620527414, -35758319132, 15275937163, 11013609994, 9980631398, 2927529188, 1776558989, -496627459, 17179869184, 0, 0, 0, 0, 0]
def qLZ_35_odd_r12 : List ℤ := [42538996669, 3354143529, -9983561344, -65052638073, -23045262356, 22643307617, 16333844706, 22606033720, -1831377585, -26242456613, -16806462894, 2313038520, 17179869184, 0, 0, 0, 0]
def qLZ_35_odd_r13 : List ℤ := [248896526, -77726272, -28040014873, -18214058752, 2671260786, -2357265773, -1618110916, 679312082, 726474639, -3158795510, -3069949347, -69879056, 2724713227, 17179869184, 0, 0, 0]
def qLZ_35_odd_r14 : List ℤ := [-6476956501, 10871150737, -15978415966, -11472915269, -1987200259, -3459301498, -2441269453, -2154213228, 1868106047, 3887713632, 1168615293, -374470948, -61501811, 6246312418, 17179869184, 0, 0]
def qLZ_35_odd_r15 : List ℤ := [-44599875941, 2744622387, 54786436, -37744827943, -36248164595, -1775138190, -1091088744, -4486669815, 9446577335, 25089435273, 10359486372, -1208798211, -4691535413, 6606103922, 5389117806, 17179869184, 0]
def qLZ_35_odd_r16 : List ℤ := [-35389215162, -18230319873, -13671318442, 29089286790, 15924101318, -17048969564, -12200141185, -14767161357, 2351064024, 16497176805, 9318551781, -1693615865, -5607416289, -1043949837, 2775164429, 10652025746, 17179869184]
def qLZ_35_odd_arr : List (List ℤ) := [qLZ_35_odd_r0, qLZ_35_odd_r1, qLZ_35_odd_r2, qLZ_35_odd_r3, qLZ_35_odd_r4, qLZ_35_odd_r5, qLZ_35_odd_r6, qLZ_35_odd_r7, qLZ_35_odd_r8, qLZ_35_odd_r9, qLZ_35_odd_r10, qLZ_35_odd_r11, qLZ_35_odd_r12, qLZ_35_odd_r13, qLZ_35_odd_r14, qLZ_35_odd_r15, qLZ_35_odd_r16]
def qDZ_35_odd_arr : List ℤ := [2901080, 13370337, 2625491, 290724, 834572, 2516048, 614856, 255282, 754284, 367822, 296175, 304657, 1043134, 53414, 91981, 147856, 106979]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_35_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨35, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 17 => matAt 35 qMat17 (qIdx_35_odd i) (qIdx_35_odd j))
      (fun i j : Fin 17 => (qLZ_35_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_35_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 17 => qNum ⟨35, by omega⟩ (qIdx_35_odd i) (qIdx_35_odd j))
      (fun i j : Fin 17 => (qLZ_35_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_35_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨35, by omega⟩ = matAt 35 qMat17 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_35_odd := by decide
  have hpar : ∀ i : Fin 17, (qIdx_35_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 17).any (fun i => qIdx_35_odd i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_35_odd i == c)))
      then matAt 35 qMat17 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 17).any (fun i => qIdx_35_odd i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_35_odd i == c)))
      then qNum ⟨35, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨35, by omega⟩ = matAt 35 qMat17 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_35_odd ∨ c ∉ Set.range qIdx_35_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨35, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 17).any (fun i => qIdx_35_odd i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_35_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_35_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_45_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 45 qMat22 a b == matAt 45 qMat22 b a) && (if a.1 % 2 != b.1 % 2 then matAt 45 qMat22 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_45 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨45, by omega⟩ a b == qNum ⟨45, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨45, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨45, by omega⟩ = matAt 45 qMat22 := rfl
  rw [hq]; exact hQ_symm_par_45_raw
def qIdx_45_even : Fin 14 → Fin 34 := fun i => ([⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_45_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_45_even_r1 : List ℤ := [1320469970, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_45_even_r2 : List ℤ := [10045925861, -3976088547, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_45_even_r3 : List ℤ := [-3284150166, -4220192762, 11980556814, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_45_even_r4 : List ℤ := [-5641018462, -9803435330, 6596136092, 3234133442, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_45_even_r5 : List ℤ := [-789576947, -4692289478, -25572189, -539480295, 3456018676, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_45_even_r6 : List ℤ := [28835257624, 16367480647, -17188603438, -12217126253, -13673283363, 1376526303, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_45_even_r7 : List ℤ := [38891737656, 44484958877, -23178003091, -13301175404, -34471832550, -5299868415, 5185521977, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_45_even_r8 : List ℤ := [44758685990, 9345659350, -400892318, -6782231693, -12125602561, 120566552, 5403606783, 2928199337, 8589934592, 0, 0, 0, 0, 0]
def qLZ_45_even_r9 : List ℤ := [48529223508, -2121936801, 5871005789, -5621193002, -4954158265, 2329752745, 5903839572, 1111567450, 9962008358, 8589934592, 0, 0, 0, 0]
def qLZ_45_even_r10 : List ℤ := [34335097860, -19152835185, 6079935096, -5417579832, 8947704888, 6760432015, 5329996079, -3249318697, 9502711353, 6821632908, 8589934592, 0, 0, 0]
def qLZ_45_even_r11 : List ℤ := [-75645962427, 5235670585, -3639329058, 12067517568, 5842093306, -5745927547, -10199547977, -440599898, -15492034237, -9897541203, -2416054060, 8589934592, 0, 0]
def qLZ_45_even_r12 : List ℤ := [-94539752217, -21290747669, 9899890436, 19087230075, 25899423501, -2220978919, -12662158228, -5218387476, -14876987149, -8901195675, -1893036624, 2671032309, 8589934592, 0]
def qLZ_45_even_r13 : List ℤ := [-13041758047, -24015146696, 12569462875, 5811257428, 17632411519, 3378530517, -1722085853, -4215640783, 1357178327, 1383408505, 546012796, -382343491, 258545228, 8589934592]
def qLZ_45_even_arr : List (List ℤ) := [qLZ_45_even_r0, qLZ_45_even_r1, qLZ_45_even_r2, qLZ_45_even_r3, qLZ_45_even_r4, qLZ_45_even_r5, qLZ_45_even_r6, qLZ_45_even_r7, qLZ_45_even_r8, qLZ_45_even_r9, qLZ_45_even_r10, qLZ_45_even_r11, qLZ_45_even_r12, qLZ_45_even_r13]
def qDZ_45_even_arr : List ℤ := [730546, 1036325, 855774, 783052, 255321, 159083, 648411, 695721, 376868, 130416, 355533, 240941, 175118, 235565]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_45_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨45, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 14 => matAt 45 qMat22 (qIdx_45_even i) (qIdx_45_even j))
      (fun i j : Fin 14 => (qLZ_45_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_45_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 14 => qNum ⟨45, by omega⟩ (qIdx_45_even i) (qIdx_45_even j))
      (fun i j : Fin 14 => (qLZ_45_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_45_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨45, by omega⟩ = matAt 45 qMat22 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_45_even := by decide
  have hpar : ∀ i : Fin 14, (qIdx_45_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 14).any (fun i => qIdx_45_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_45_even i == c)))
      then matAt 45 qMat22 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 14).any (fun i => qIdx_45_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_45_even i == c)))
      then qNum ⟨45, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨45, by omega⟩ = matAt 45 qMat22 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_45_even ∨ c ∉ Set.range qIdx_45_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨45, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 14).any (fun i => qIdx_45_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_45_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_45_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_45_odd : Fin 14 → Fin 34 := fun i => ([⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_45_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_45_odd_r1 : List ℤ := [6771223343, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_45_odd_r2 : List ℤ := [17545348481, 13035766789, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_45_odd_r3 : List ℤ := [25186442550, 18713677542, 10964149619, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_45_odd_r4 : List ℤ := [29614403885, 22002806359, 12891436284, 10865137083, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_45_odd_r5 : List ℤ := [-5849328748, -4346505680, -2546100444, -2146308131, -1538704246, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_45_odd_r6 : List ℤ := [-11369641861, -8446945155, -4948923919, -4171430554, -2990731064, 685570099, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_45_odd_r7 : List ℤ := [-17633433512, -13101039742, -7676197277, -6469663327, -4638477060, 1061811215, 2650354864, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_45_odd_r8 : List ℤ := [-38420310170, -28545775565, -16724883295, -14096320574, -10106600938, 2313631739, 5773958496, 11941783834, 17179869184, 0, 0, 0, 0, 0]
def qLZ_45_odd_r9 : List ℤ := [-23515106418, -17471202541, -10236322620, -8627536419, -6185836357, 1417054460, 3534716677, 7309439548, 4022546276, 17179869184, 0, 0, 0, 0]
def qLZ_45_odd_r10 : List ℤ := [-1094033026, -813449883, -476642540, -401703575, -287874995, 67521410, 165062041, 341876693, 188149900, 61805396, 17179869184, 0, 0, 0]
def qLZ_45_odd_r11 : List ℤ := [-32073205997, -23830558731, -13962509987, -11767765050, -8436914771, 1932203419, 4820343069, 9969263166, 5484952657, 1780403899, 296370630, 17179869184, 0, 0]
def qLZ_45_odd_r12 : List ℤ := [-18364747979, -13644106393, -7993737988, -6737897641, -4830672681, 1107475914, 2762420825, 5707950214, 3140416538, 1019900566, 168002204, 2279238787, 17179869184, 0]
def qLZ_45_odd_r13 : List ℤ := [48653106833, 36149351089, 21179988296, 17850627315, 12797999883, -2928678305, -7309587160, -15118704091, -8318525557, -2699272260, -441017779, -6039374681, -1434561518, 17179869184]
def qLZ_45_odd_arr : List (List ℤ) := [qLZ_45_odd_r0, qLZ_45_odd_r1, qLZ_45_odd_r2, qLZ_45_odd_r3, qLZ_45_odd_r4, qLZ_45_odd_r5, qLZ_45_odd_r6, qLZ_45_odd_r7, qLZ_45_odd_r8, qLZ_45_odd_r9, qLZ_45_odd_r10, qLZ_45_odd_r11, qLZ_45_odd_r12, qLZ_45_odd_r13]
def qDZ_45_odd_arr : List ℤ := [665191, 353463, 1105416, 1045625, 792434, 373851, 285131, 192564, 519286, 604663, 157607, 340554, 630273, 382518]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_45_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨45, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 14 => matAt 45 qMat22 (qIdx_45_odd i) (qIdx_45_odd j))
      (fun i j : Fin 14 => (qLZ_45_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_45_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 14 => qNum ⟨45, by omega⟩ (qIdx_45_odd i) (qIdx_45_odd j))
      (fun i j : Fin 14 => (qLZ_45_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_45_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨45, by omega⟩ = matAt 45 qMat22 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_45_odd := by decide
  have hpar : ∀ i : Fin 14, (qIdx_45_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 14).any (fun i => qIdx_45_odd i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_45_odd i == c)))
      then matAt 45 qMat22 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 14).any (fun i => qIdx_45_odd i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_45_odd i == c)))
      then qNum ⟨45, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨45, by omega⟩ = matAt 45 qMat22 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_45_odd ∨ c ∉ Set.range qIdx_45_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨45, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 14).any (fun i => qIdx_45_odd i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_45_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_45_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_55_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 55 qMat27 a b == matAt 55 qMat27 b a) && (if a.1 % 2 != b.1 % 2 then matAt 55 qMat27 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_55 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨55, by omega⟩ a b == qNum ⟨55, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨55, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨55, by omega⟩ = matAt 55 qMat27 := rfl
  rw [hq]; exact hQ_symm_par_55_raw
def qIdx_55_even : Fin 11 → Fin 34 := fun i => ([⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_55_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_55_even_r1 : List ℤ := [-3534684971, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_55_even_r2 : List ℤ := [-9215257367, 2105566276, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_55_even_r3 : List ℤ := [534196223, 898620363, -12583111602, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_55_even_r4 : List ℤ := [-6336284438, -926397270, -24801783015, 19522714593, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_55_even_r5 : List ℤ := [-12320132159, 22225741394, -21416691326, 16943974219, 2280354324, 8589934592, 0, 0, 0, 0, 0]
def qLZ_55_even_r6 : List ℤ := [-5333503809, 10191435377, -3228347199, 3097977852, -242326740, 3048682477, 8589934592, 0, 0, 0, 0]
def qLZ_55_even_r7 : List ℤ := [-1120340169, 1979078314, -7296495416, 5243687692, 1183248085, 748181899, 474623560, 8589934592, 0, 0, 0]
def qLZ_55_even_r8 : List ℤ := [-16495469334, -2079007037, 294865316, 5941312766, 5559713090, -764505646, -582935090, -1781262256, 8589934592, 0, 0]
def qLZ_55_even_r9 : List ℤ := [-7192752999, 15984054360, -10703129048, 8336948809, 274707493, 4924334692, 6925957562, 1538293426, -771795927, 8589934592, 0]
def qLZ_55_even_r10 : List ℤ := [-6743066258, -2650834027, 871187760, 2095451784, 2575059403, -863617910, -1031128216, -913509269, 3588390139, -608611792, 8589934592]
def qLZ_55_even_arr : List (List ℤ) := [qLZ_55_even_r0, qLZ_55_even_r1, qLZ_55_even_r2, qLZ_55_even_r3, qLZ_55_even_r4, qLZ_55_even_r5, qLZ_55_even_r6, qLZ_55_even_r7, qLZ_55_even_r8, qLZ_55_even_r9, qLZ_55_even_r10]
def qDZ_55_even_arr : List ℤ := [2535827, 1460395, 773612, 3529592, 739692, 1484065, 91546, 55454, 450244, 104338, 155324]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_55_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨55, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 11 => matAt 55 qMat27 (qIdx_55_even i) (qIdx_55_even j))
      (fun i j : Fin 11 => (qLZ_55_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_55_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 11 => qNum ⟨55, by omega⟩ (qIdx_55_even i) (qIdx_55_even j))
      (fun i j : Fin 11 => (qLZ_55_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_55_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨55, by omega⟩ = matAt 55 qMat27 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_55_even := by decide
  have hpar : ∀ i : Fin 11, (qIdx_55_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 11).any (fun i => qIdx_55_even i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_55_even i == c)))
      then matAt 55 qMat27 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 11).any (fun i => qIdx_55_even i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_55_even i == c)))
      then qNum ⟨55, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨55, by omega⟩ = matAt 55 qMat27 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_55_even ∨ c ∉ Set.range qIdx_55_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨55, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 11).any (fun i => qIdx_55_even i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_55_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_55_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_55_odd : Fin 12 → Fin 34 := fun i => ([⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_55_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_55_odd_r1 : List ℤ := [10102543688, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_55_odd_r2 : List ℤ := [9250552450, 3444900574, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_55_odd_r3 : List ℤ := [-10405040635, -3874709883, -5138878150, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_55_odd_r4 : List ℤ := [2700905463, 1004329487, 1325115069, -1341138118, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_55_odd_r5 : List ℤ := [358194297, 134737766, 185234565, -186778363, 49864754, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_55_odd_r6 : List ℤ := [23530808665, 8763545023, 11625887420, -11759728720, 3532228463, 669089127, 17179869184, 0, 0, 0, 0, 0]
def qLZ_55_odd_r7 : List ℤ := [-13197008815, -4911026815, -6497261702, 6573431818, -1991420357, -350571057, -4015515230, 17179869184, 0, 0, 0, 0]
def qLZ_55_odd_r8 : List ℤ := [26924897062, 10020139293, 13260157134, -13415092146, 4061691970, 719842118, 8195204618, -7008134321, 17179869184, 0, 0, 0]
def qLZ_55_odd_r9 : List ℤ := [-10207754940, -3799298495, -5029914095, 5088427570, -1538748947, -276288508, -3109334621, 2655108249, -1779575175, 17179869184, 0, 0]
def qLZ_55_odd_r10 : List ℤ := [-20467026689, -7618751411, -10090266488, 10207982728, -3082738404, -558799265, -6237462664, 5320214059, -3566181851, 2810068011, 17179869184, 0]
def qLZ_55_odd_r11 : List ℤ := [-4781940691, -1780269103, -2359367833, 2386212043, -719149193, -132390691, -1458292696, 1241831503, -832807236, 656440064, 1493464800, 17179869184]
def qLZ_55_odd_arr : List (List ℤ) := [qLZ_55_odd_r0, qLZ_55_odd_r1, qLZ_55_odd_r2, qLZ_55_odd_r3, qLZ_55_odd_r4, qLZ_55_odd_r5, qLZ_55_odd_r6, qLZ_55_odd_r7, qLZ_55_odd_r8, qLZ_55_odd_r9, qLZ_55_odd_r10, qLZ_55_odd_r11]
def qDZ_55_odd_arr : List ℤ := [486634, 918901, 497480, 405966, 242991, 176456, 1022780, 391496, 953208, 333344, 269816, 397157]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_55_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨55, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 12 => matAt 55 qMat27 (qIdx_55_odd i) (qIdx_55_odd j))
      (fun i j : Fin 12 => (qLZ_55_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_55_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 12 => qNum ⟨55, by omega⟩ (qIdx_55_odd i) (qIdx_55_odd j))
      (fun i j : Fin 12 => (qLZ_55_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_55_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨55, by omega⟩ = matAt 55 qMat27 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_55_odd := by decide
  have hpar : ∀ i : Fin 12, (qIdx_55_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 12).any (fun i => qIdx_55_odd i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_55_odd i == c)))
      then matAt 55 qMat27 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 12).any (fun i => qIdx_55_odd i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_55_odd i == c)))
      then qNum ⟨55, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨55, by omega⟩ = matAt 55 qMat27 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_55_odd ∨ c ∉ Set.range qIdx_55_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨55, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 12).any (fun i => qIdx_55_odd i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_55_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_55_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_65_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 65 qMat32 a b == matAt 65 qMat32 b a) && (if a.1 % 2 != b.1 % 2 then matAt 65 qMat32 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_65 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨65, by omega⟩ a b == qNum ⟨65, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨65, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨65, by omega⟩ = matAt 65 qMat32 := rfl
  rw [hq]; exact hQ_symm_par_65_raw
def qIdx_65_even : Fin 9 → Fin 34 := fun i => ([⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_65_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_65_even_r1 : List ℤ := [-2127041659, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_65_even_r2 : List ℤ := [8420842950, -21645557766, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_65_even_r3 : List ℤ := [-1327852106, 3413311309, -1248524646, 8589934592, 0, 0, 0, 0, 0]
def qLZ_65_even_r4 : List ℤ := [2212167137, -5686075792, 2081439257, -205885246, 8589934592, 0, 0, 0, 0]
def qLZ_65_even_r5 : List ℤ := [3731960181, -9592862995, 3511624448, -347813081, 357782949, 8589934592, 0, 0, 0]
def qLZ_65_even_r6 : List ℤ := [-9237464138, 23744068137, -8688676031, 866190929, -882807048, -990814645, 8589934592, 0, 0]
def qLZ_65_even_r7 : List ℤ := [6035446244, -15514154568, 5677209712, -566687481, 576647347, 647669430, -977235764, 8589934592, 0]
def qLZ_65_even_r8 : List ℤ := [-2249966616, 5783159468, -2117060850, 209940588, -215388132, -241905824, 363728690, -836923167, 8589934592]
def qLZ_65_even_arr : List (List ℤ) := [qLZ_65_even_r0, qLZ_65_even_r1, qLZ_65_even_r2, qLZ_65_even_r3, qLZ_65_even_r4, qLZ_65_even_r5, qLZ_65_even_r6, qLZ_65_even_r7, qLZ_65_even_r8]
def qDZ_65_even_arr : List ℤ := [537474, 194598, 765487, 94475, 151545, 222169, 347836, 81602, 241882]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_65_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨65, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 9 => matAt 65 qMat32 (qIdx_65_even i) (qIdx_65_even j))
      (fun i j : Fin 9 => (qLZ_65_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_65_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 9 => qNum ⟨65, by omega⟩ (qIdx_65_even i) (qIdx_65_even j))
      (fun i j : Fin 9 => (qLZ_65_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_65_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨65, by omega⟩ = matAt 65 qMat32 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_65_even := by decide
  have hpar : ∀ i : Fin 9, (qIdx_65_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 9).any (fun i => qIdx_65_even i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_65_even i == c)))
      then matAt 65 qMat32 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 9).any (fun i => qIdx_65_even i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_65_even i == c)))
      then qNum ⟨65, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨65, by omega⟩ = matAt 65 qMat32 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_65_even ∨ c ∉ Set.range qIdx_65_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨65, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 9).any (fun i => qIdx_65_even i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_65_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_65_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_65_odd : Fin 9 → Fin 34 := fun i => ([⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_65_odd_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_65_odd_r1 : List ℤ := [132745, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_65_odd_r2 : List ℤ := [-82907, -74369, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_65_odd_r3 : List ℤ := [-85667, -206372, 43825, 8589934592, 0, 0, 0, 0, 0]
def qLZ_65_odd_r4 : List ℤ := [9913, 216973, -7098, -74897, 8589934592, 0, 0, 0, 0]
def qLZ_65_odd_r5 : List ℤ := [-423451, 18213, -7906, 19864, -46326, 8589934592, 0, 0, 0]
def qLZ_65_odd_r6 : List ℤ := [4813, 120439, -45562, -68295, -76546, 366979, 8589934592, 0, 0]
def qLZ_65_odd_r7 : List ℤ := [427806, 75842, -66023, 54436, 69903, -150752, 14521, 8589934592, 0]
def qLZ_65_odd_r8 : List ℤ := [391970, 215179, 2616, -24312, 140924, -283971, 11668, 171654, 8589934592]
def qLZ_65_odd_arr : List (List ℤ) := [qLZ_65_odd_r0, qLZ_65_odd_r1, qLZ_65_odd_r2, qLZ_65_odd_r3, qLZ_65_odd_r4, qLZ_65_odd_r5, qLZ_65_odd_r6, qLZ_65_odd_r7, qLZ_65_odd_r8]
def qDZ_65_odd_arr : List ℤ := [99965, 139359, 399576, 244178, 140197, 65696, 278224, 227621, 123144]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_65_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨65, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 9 => matAt 65 qMat32 (qIdx_65_odd i) (qIdx_65_odd j))
      (fun i j : Fin 9 => (qLZ_65_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_65_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 9 => qNum ⟨65, by omega⟩ (qIdx_65_odd i) (qIdx_65_odd j))
      (fun i j : Fin 9 => (qLZ_65_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_65_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨65, by omega⟩ = matAt 65 qMat32 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_65_odd := by decide
  have hpar : ∀ i : Fin 9, (qIdx_65_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 9).any (fun i => qIdx_65_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_65_odd i == c)))
      then matAt 65 qMat32 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 9).any (fun i => qIdx_65_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_65_odd i == c)))
      then qNum ⟨65, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨65, by omega⟩ = matAt 65 qMat32 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_65_odd ∨ c ∉ Set.range qIdx_65_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨65, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 9).any (fun i => qIdx_65_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_65_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_65_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_75_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 75 qMat37 a b == matAt 75 qMat37 b a) && (if a.1 % 2 != b.1 % 2 then matAt 75 qMat37 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_75 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨75, by omega⟩ a b == qNum ⟨75, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨75, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨75, by omega⟩ = matAt 75 qMat37 := rfl
  rw [hq]; exact hQ_symm_par_75_raw
def qIdx_75_even : Fin 6 → Fin 34 := fun i => ([⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_75_even_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0]
def qLZ_75_even_r1 : List ℤ := [20061, 4294967296, 0, 0, 0, 0]
def qLZ_75_even_r2 : List ℤ := [-94924, 1331, 4294967296, 0, 0, 0]
def qLZ_75_even_r3 : List ℤ := [74556, 139394, -16159, 4294967296, 0, 0]
def qLZ_75_even_r4 : List ℤ := [-12474, -120147, -76349, -42970, 4294967296, 0]
def qLZ_75_even_r5 : List ℤ := [57760, -9645, -66383, -65970, 60438, 4294967296]
def qLZ_75_even_arr : List (List ℤ) := [qLZ_75_even_r0, qLZ_75_even_r1, qLZ_75_even_r2, qLZ_75_even_r3, qLZ_75_even_r4, qLZ_75_even_r5]
def qDZ_75_even_arr : List ℤ := [113057, 231988, 200250, 244226, 77335, 49515]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_75_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨75, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 6 => matAt 75 qMat37 (qIdx_75_even i) (qIdx_75_even j))
      (fun i j : Fin 6 => (qLZ_75_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_75_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 6 => qNum ⟨75, by omega⟩ (qIdx_75_even i) (qIdx_75_even j))
      (fun i j : Fin 6 => (qLZ_75_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_75_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨75, by omega⟩ = matAt 75 qMat37 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_75_even := by decide
  have hpar : ∀ i : Fin 6, (qIdx_75_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 6).any (fun i => qIdx_75_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_75_even i == c)))
      then matAt 75 qMat37 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 6).any (fun i => qIdx_75_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_75_even i == c)))
      then qNum ⟨75, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨75, by omega⟩ = matAt 75 qMat37 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_75_even ∨ c ∉ Set.range qIdx_75_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨75, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 6).any (fun i => qIdx_75_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_75_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_75_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_75_odd : Fin 7 → Fin 34 := fun i => ([⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_75_odd_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0, 0]
def qLZ_75_odd_r1 : List ℤ := [-37081, 4294967296, 0, 0, 0, 0, 0]
def qLZ_75_odd_r2 : List ℤ := [21845, -75876, 4294967296, 0, 0, 0, 0]
def qLZ_75_odd_r3 : List ℤ := [-6578, 105121, 22667, 4294967296, 0, 0, 0]
def qLZ_75_odd_r4 : List ℤ := [-77592, 146548, -31428, 42544, 4294967296, 0, 0]
def qLZ_75_odd_r5 : List ℤ := [-24570, 92472, -66489, -35023, -39432, 4294967296, 0]
def qLZ_75_odd_r6 : List ℤ := [7834, -51773, -43609, -18094, -42847, 29733, 4294967296]
def qLZ_75_odd_arr : List (List ℤ) := [qLZ_75_odd_r0, qLZ_75_odd_r1, qLZ_75_odd_r2, qLZ_75_odd_r3, qLZ_75_odd_r4, qLZ_75_odd_r5, qLZ_75_odd_r6]
def qDZ_75_odd_arr : List ℤ := [145850, 39713, 66695, 174366, 107422, 108370, 82584]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_75_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨75, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 7 => matAt 75 qMat37 (qIdx_75_odd i) (qIdx_75_odd j))
      (fun i j : Fin 7 => (qLZ_75_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_75_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 7 => qNum ⟨75, by omega⟩ (qIdx_75_odd i) (qIdx_75_odd j))
      (fun i j : Fin 7 => (qLZ_75_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_75_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨75, by omega⟩ = matAt 75 qMat37 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_75_odd := by decide
  have hpar : ∀ i : Fin 7, (qIdx_75_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 7).any (fun i => qIdx_75_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_75_odd i == c)))
      then matAt 75 qMat37 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 7).any (fun i => qIdx_75_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_75_odd i == c)))
      then qNum ⟨75, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨75, by omega⟩ = matAt 75 qMat37 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_75_odd ∨ c ∉ Set.range qIdx_75_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨75, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 7).any (fun i => qIdx_75_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_75_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_75_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_85_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 85 qMat42 a b == matAt 85 qMat42 b a) && (if a.1 % 2 != b.1 % 2 then matAt 85 qMat42 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_85 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨85, by omega⟩ a b == qNum ⟨85, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨85, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨85, by omega⟩ = matAt 85 qMat42 := rfl
  rw [hq]; exact hQ_symm_par_85_raw
def qIdx_85_even : Fin 4 → Fin 34 := fun i => ([⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_85_even_r0 : List ℤ := [2147483648, 0, 0, 0]
def qLZ_85_even_r1 : List ℤ := [-15163, 2147483648, 0, 0]
def qLZ_85_even_r2 : List ℤ := [-34421, -22806, 2147483648, 0]
def qLZ_85_even_r3 : List ℤ := [-50095, 13776, 74570, 2147483648]
def qLZ_85_even_arr : List (List ℤ) := [qLZ_85_even_r0, qLZ_85_even_r1, qLZ_85_even_r2, qLZ_85_even_r3]
def qDZ_85_even_arr : List ℤ := [126136, 83576, 63338, 30991]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_85_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨85, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 4 => matAt 85 qMat42 (qIdx_85_even i) (qIdx_85_even j))
      (fun i j : Fin 4 => (qLZ_85_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_85_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 4 => qNum ⟨85, by omega⟩ (qIdx_85_even i) (qIdx_85_even j))
      (fun i j : Fin 4 => (qLZ_85_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_85_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨85, by omega⟩ = matAt 85 qMat42 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_85_even := by decide
  have hpar : ∀ i : Fin 4, (qIdx_85_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 4).any (fun i => qIdx_85_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_85_even i == c)))
      then matAt 85 qMat42 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 4).any (fun i => qIdx_85_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_85_even i == c)))
      then qNum ⟨85, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨85, by omega⟩ = matAt 85 qMat42 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_85_even ∨ c ∉ Set.range qIdx_85_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨85, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 4).any (fun i => qIdx_85_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_85_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_85_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_85_odd : Fin 4 → Fin 34 := fun i => ([⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_85_odd_r0 : List ℤ := [2147483648, 0, 0, 0]
def qLZ_85_odd_r1 : List ℤ := [-24901, 2147483648, 0, 0]
def qLZ_85_odd_r2 : List ℤ := [27757, -36622, 2147483648, 0]
def qLZ_85_odd_r3 : List ℤ := [32631, -16404, -10419, 2147483648]
def qLZ_85_odd_arr : List (List ℤ) := [qLZ_85_odd_r0, qLZ_85_odd_r1, qLZ_85_odd_r2, qLZ_85_odd_r3]
def qDZ_85_odd_arr : List ℤ := [58197, 49696, 27429, 114158]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_85_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨85, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 4 => matAt 85 qMat42 (qIdx_85_odd i) (qIdx_85_odd j))
      (fun i j : Fin 4 => (qLZ_85_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_85_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 4 => qNum ⟨85, by omega⟩ (qIdx_85_odd i) (qIdx_85_odd j))
      (fun i j : Fin 4 => (qLZ_85_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_85_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨85, by omega⟩ = matAt 85 qMat42 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_85_odd := by decide
  have hpar : ∀ i : Fin 4, (qIdx_85_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 4).any (fun i => qIdx_85_odd i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_85_odd i == c)))
      then matAt 85 qMat42 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 4).any (fun i => qIdx_85_odd i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_85_odd i == c)))
      then qNum ⟨85, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨85, by omega⟩ = matAt 85 qMat42 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_85_odd ∨ c ∉ Set.range qIdx_85_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨85, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 4).any (fun i => qIdx_85_odd i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_85_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_85_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_95_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 95 qMat47 a b == matAt 95 qMat47 b a) && (if a.1 % 2 != b.1 % 2 then matAt 95 qMat47 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_95 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨95, by omega⟩ a b == qNum ⟨95, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨95, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨95, by omega⟩ = matAt 95 qMat47 := rfl
  rw [hq]; exact hQ_symm_par_95_raw
def qIdx_95_even : Fin 1 → Fin 34 := fun i => ([⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_95_even_r0 : List ℤ := [536870912]
def qLZ_95_even_arr : List (List ℤ) := [qLZ_95_even_r0]
def qDZ_95_even_arr : List ℤ := [7719]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_95_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨95, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 536870912 536870912
      (fun i j : Fin 1 => matAt 95 qMat47 (qIdx_95_even i) (qIdx_95_even j))
      (fun i j : Fin 1 => (qLZ_95_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_95_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 536870912 536870912
      (fun i j : Fin 1 => qNum ⟨95, by omega⟩ (qIdx_95_even i) (qIdx_95_even j))
      (fun i j : Fin 1 => (qLZ_95_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_95_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨95, by omega⟩ = matAt 95 qMat47 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_95_even := by decide
  have hpar : ∀ i : Fin 1, (qIdx_95_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 1).any (fun i => qIdx_95_even i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_95_even i == c)))
      then matAt 95 qMat47 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 1).any (fun i => qIdx_95_even i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_95_even i == c)))
      then qNum ⟨95, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨95, by omega⟩ = matAt 95 qMat47 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_95_even ∨ c ∉ Set.range qIdx_95_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨95, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 1).any (fun i => qIdx_95_even i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_95_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_95_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_95_odd : Fin 2 → Fin 34 := fun i => ([⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_95_odd_r0 : List ℤ := [536870912, 0]
def qLZ_95_odd_r1 : List ℤ := [-1268, 536870912]
def qLZ_95_odd_arr : List (List ℤ) := [qLZ_95_odd_r0, qLZ_95_odd_r1]
def qDZ_95_odd_arr : List ℤ := [10558, 24125]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_95_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨95, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 536870912 536870912
      (fun i j : Fin 2 => matAt 95 qMat47 (qIdx_95_odd i) (qIdx_95_odd j))
      (fun i j : Fin 2 => (qLZ_95_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_95_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 536870912 536870912
      (fun i j : Fin 2 => qNum ⟨95, by omega⟩ (qIdx_95_odd i) (qIdx_95_odd j))
      (fun i j : Fin 2 => (qLZ_95_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_95_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨95, by omega⟩ = matAt 95 qMat47 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_95_odd := by decide
  have hpar : ∀ i : Fin 2, (qIdx_95_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 2).any (fun i => qIdx_95_odd i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_95_odd i == c)))
      then matAt 95 qMat47 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 2).any (fun i => qIdx_95_odd i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_95_odd i == c)))
      then qNum ⟨95, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨95, by omega⟩ = matAt 95 qMat47 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_95_odd ∨ c ∉ Set.range qIdx_95_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨95, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 2).any (fun i => qIdx_95_odd i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_95_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_95_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

end PIQEC.Lower.N33
