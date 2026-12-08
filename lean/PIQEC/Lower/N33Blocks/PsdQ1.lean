import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_3_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 3 qMat1 a b == matAt 3 qMat1 b a) && (if a.1 % 2 != b.1 % 2 then matAt 3 qMat1 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_3 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨3, by omega⟩ a b == qNum ⟨3, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨3, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨3, by omega⟩ = matAt 3 qMat1 := rfl
  rw [hq]; exact hQ_symm_par_3_raw
def qIdx_3_even : Fin 2 → Fin 34 := fun i => ([⟨16, by omega⟩, ⟨18, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_3_even_r0 : List ℤ := [8589934592, 0]
def qLZ_3_even_r1 : List ℤ := [-791913476, 8589934592]
def qLZ_3_even_arr : List (List ℤ) := [qLZ_3_even_r0, qLZ_3_even_r1]
def qDZ_3_even_arr : List ℤ := [6058600, 5710]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_3_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨3, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 2 => matAt 3 qMat1 (qIdx_3_even i) (qIdx_3_even j))
      (fun i j : Fin 2 => (qLZ_3_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_3_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 2 => qNum ⟨3, by omega⟩ (qIdx_3_even i) (qIdx_3_even j))
      (fun i j : Fin 2 => (qLZ_3_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_3_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨3, by omega⟩ = matAt 3 qMat1 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_3_even := by decide
  have hpar : ∀ i : Fin 2, (qIdx_3_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 2).any (fun i => qIdx_3_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_3_even i == c)))
      then matAt 3 qMat1 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 2).any (fun i => qIdx_3_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_3_even i == c)))
      then qNum ⟨3, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨3, by omega⟩ = matAt 3 qMat1 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_3_even ∨ c ∉ Set.range qIdx_3_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨3, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 2).any (fun i => qIdx_3_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_3_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_3_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_3_odd : Fin 2 → Fin 34 := fun i => ([⟨15, by omega⟩, ⟨17, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_3_odd_r0 : List ℤ := [17179869184, 0]
def qLZ_3_odd_r1 : List ℤ := [2457464, 17179869184]
def qLZ_3_odd_arr : List (List ℤ) := [qLZ_3_odd_r0, qLZ_3_odd_r1]
def qDZ_3_odd_arr : List ℤ := [47783, 16971]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_3_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨3, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 2 => matAt 3 qMat1 (qIdx_3_odd i) (qIdx_3_odd j))
      (fun i j : Fin 2 => (qLZ_3_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_3_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 2 => qNum ⟨3, by omega⟩ (qIdx_3_odd i) (qIdx_3_odd j))
      (fun i j : Fin 2 => (qLZ_3_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_3_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨3, by omega⟩ = matAt 3 qMat1 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_3_odd := by decide
  have hpar : ∀ i : Fin 2, (qIdx_3_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 2).any (fun i => qIdx_3_odd i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_3_odd i == c)))
      then matAt 3 qMat1 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 2).any (fun i => qIdx_3_odd i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_3_odd i == c)))
      then qNum ⟨3, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨3, by omega⟩ = matAt 3 qMat1 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_3_odd ∨ c ∉ Set.range qIdx_3_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨3, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 2).any (fun i => qIdx_3_odd i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_3_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_3_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_13_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 13 qMat6 a b == matAt 13 qMat6 b a) && (if a.1 % 2 != b.1 % 2 then matAt 13 qMat6 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_13 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨13, by omega⟩ a b == qNum ⟨13, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨13, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨13, by omega⟩ = matAt 13 qMat6 := rfl
  rw [hq]; exact hQ_symm_par_13_raw
def qIdx_13_even : Fin 7 → Fin 34 := fun i => ([⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_13_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_13_even_r1 : List ℤ := [-13769059603, 8589934592, 0, 0, 0, 0, 0]
def qLZ_13_even_r2 : List ℤ := [-866492122, -7115558533, 8589934592, 0, 0, 0, 0]
def qLZ_13_even_r3 : List ℤ := [8076559011, -9009074360, 22407662637, 8589934592, 0, 0, 0]
def qLZ_13_even_r4 : List ℤ := [22524962911, -34060989496, 27683749761, 4227872718, 8589934592, 0, 0]
def qLZ_13_even_r5 : List ℤ := [25162129740, -10282829957, 25362971572, 13909467488, -4842839743, 8589934592, 0]
def qLZ_13_even_r6 : List ℤ := [-1593931861, -8574956400, 19924749542, 4914741388, 3630108875, 2932016769, 8589934592]
def qLZ_13_even_arr : List (List ℤ) := [qLZ_13_even_r0, qLZ_13_even_r1, qLZ_13_even_r2, qLZ_13_even_r3, qLZ_13_even_r4, qLZ_13_even_r5, qLZ_13_even_r6]
def qDZ_13_even_arr : List ℤ := [338123, 1164291, 452077, 722457, 86246, 29034, 4641]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_13_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨13, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 7 => matAt 13 qMat6 (qIdx_13_even i) (qIdx_13_even j))
      (fun i j : Fin 7 => (qLZ_13_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_13_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 7 => qNum ⟨13, by omega⟩ (qIdx_13_even i) (qIdx_13_even j))
      (fun i j : Fin 7 => (qLZ_13_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_13_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨13, by omega⟩ = matAt 13 qMat6 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_13_even := by decide
  have hpar : ∀ i : Fin 7, (qIdx_13_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 7).any (fun i => qIdx_13_even i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_13_even i == c)))
      then matAt 13 qMat6 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 7).any (fun i => qIdx_13_even i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_13_even i == c)))
      then qNum ⟨13, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨13, by omega⟩ = matAt 13 qMat6 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_13_even ∨ c ∉ Set.range qIdx_13_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨13, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 7).any (fun i => qIdx_13_even i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_13_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_13_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_13_odd : Fin 7 → Fin 34 := fun i => ([⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_13_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_13_odd_r1 : List ℤ := [-12114386831, 17179869184, 0, 0, 0, 0, 0]
def qLZ_13_odd_r2 : List ℤ := [39556622136, 21003696892, 17179869184, 0, 0, 0, 0]
def qLZ_13_odd_r3 : List ℤ := [-14585297805, -4383165631, -3758206657, 17179869184, 0, 0, 0]
def qLZ_13_odd_r4 : List ℤ := [2430926796, -2377580495, -477863411, -110453395, 17179869184, 0, 0]
def qLZ_13_odd_r5 : List ℤ := [-5014905403, 75041502042, 25962702654, -6894938151, -16163890738, 17179869184, 0]
def qLZ_13_odd_r6 : List ℤ := [14300354955, 106009842786, 39889511472, -12734452205, -21305909152, 21582780415, 17179869184]
def qLZ_13_odd_arr : List (List ℤ) := [qLZ_13_odd_r0, qLZ_13_odd_r1, qLZ_13_odd_r2, qLZ_13_odd_r3, qLZ_13_odd_r4, qLZ_13_odd_r5, qLZ_13_odd_r6]
def qDZ_13_odd_arr : List ℤ := [1099783, 432196, 507162, 54099, 35782, 940406, 266354]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_13_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨13, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 7 => matAt 13 qMat6 (qIdx_13_odd i) (qIdx_13_odd j))
      (fun i j : Fin 7 => (qLZ_13_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_13_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 7 => qNum ⟨13, by omega⟩ (qIdx_13_odd i) (qIdx_13_odd j))
      (fun i j : Fin 7 => (qLZ_13_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_13_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨13, by omega⟩ = matAt 13 qMat6 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_13_odd := by decide
  have hpar : ∀ i : Fin 7, (qIdx_13_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 7).any (fun i => qIdx_13_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_13_odd i == c)))
      then matAt 13 qMat6 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 7).any (fun i => qIdx_13_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_13_odd i == c)))
      then qNum ⟨13, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨13, by omega⟩ = matAt 13 qMat6 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_13_odd ∨ c ∉ Set.range qIdx_13_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨13, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 7).any (fun i => qIdx_13_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_13_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_13_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_23_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 23 qMat11 a b == matAt 23 qMat11 b a) && (if a.1 % 2 != b.1 % 2 then matAt 23 qMat11 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_23 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨23, by omega⟩ a b == qNum ⟨23, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨23, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨23, by omega⟩ = matAt 23 qMat11 := rfl
  rw [hq]; exact hQ_symm_par_23_raw
def qIdx_23_even : Fin 12 → Fin 34 := fun i => ([⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_23_even_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_23_even_r1 : List ℤ := [6655705523, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_23_even_r2 : List ℤ := [-15760837958, 1502147840, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_23_even_r3 : List ℤ := [-11787593109, 3860913897, 11708555482, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_23_even_r4 : List ℤ := [-5810459418, 1440978621, 6470277461, -887490700, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_23_even_r5 : List ℤ := [2940798429, 14832105342, 750608726, -15319419213, 4704195381, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_23_even_r6 : List ℤ := [4838743642, 18891827033, 8044514316, 8976685181, 1197805315, 6252572323, 17179869184, 0, 0, 0, 0, 0]
def qLZ_23_even_r7 : List ℤ := [-2785424803, 6308687937, -6331616735, 18564361113, -6313614750, -5022967779, 6397970368, 17179869184, 0, 0, 0, 0]
def qLZ_23_even_r8 : List ℤ := [-7451274946, -49686824163, -13582189492, -37993077454, 2803506661, -10070518657, -35422449645, -9687234009, 17179869184, 0, 0, 0]
def qLZ_23_even_r9 : List ℤ := [18799044012, 23126732590, 6343093068, -11100464392, 5726464820, 14557746738, 13152819549, -4859189314, -1434528038, 17179869184, 0, 0]
def qLZ_23_even_r10 : List ℤ := [17807868213, -18435652843, -25885256961, -10467092561, -6677875792, -9953725043, -8472888081, 3895460194, 850359338, -3195299915, 17179869184, 0]
def qLZ_23_even_r11 : List ℤ := [-24807528961, 48195603613, 79796637543, 37788994212, 18606343677, 22755250820, 31424209514, -17691296133, -1589282876, 16904250714, -23256691674, 17179869184]
def qLZ_23_even_arr : List (List ℤ) := [qLZ_23_even_r0, qLZ_23_even_r1, qLZ_23_even_r2, qLZ_23_even_r3, qLZ_23_even_r4, qLZ_23_even_r5, qLZ_23_even_r6, qLZ_23_even_r7, qLZ_23_even_r8, qLZ_23_even_r9, qLZ_23_even_r10, qLZ_23_even_r11]
def qDZ_23_even_arr : List ℤ := [17529912, 7721329, 11486536, 3317674, 237773, 391647, 181773, 460043, 428511, 187127, 229061, 799657]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_23_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨23, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 12 => matAt 23 qMat11 (qIdx_23_even i) (qIdx_23_even j))
      (fun i j : Fin 12 => (qLZ_23_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_23_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 12 => qNum ⟨23, by omega⟩ (qIdx_23_even i) (qIdx_23_even j))
      (fun i j : Fin 12 => (qLZ_23_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_23_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨23, by omega⟩ = matAt 23 qMat11 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_23_even := by decide
  have hpar : ∀ i : Fin 12, (qIdx_23_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 12).any (fun i => qIdx_23_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_23_even i == c)))
      then matAt 23 qMat11 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 12).any (fun i => qIdx_23_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_23_even i == c)))
      then qNum ⟨23, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨23, by omega⟩ = matAt 23 qMat11 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_23_even ∨ c ∉ Set.range qIdx_23_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨23, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 12).any (fun i => qIdx_23_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_23_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_23_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_23_odd : Fin 12 → Fin 34 := fun i => ([⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_23_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_23_odd_r1 : List ℤ := [-8761990869, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_23_odd_r2 : List ℤ := [-3527196879, 15722422611, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_23_odd_r3 : List ℤ := [-8158868277, 3270670740, 12066771685, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_23_odd_r4 : List ℤ := [5860555661, -4568277053, 15983162791, 9142294485, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_23_odd_r5 : List ℤ := [12545306741, 3193141903, 8590953847, -3228791689, 3290065205, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_23_odd_r6 : List ℤ := [-10069082913, 33559511325, 57327088, -17180382559, -15687154284, -177554616, 17179869184, 0, 0, 0, 0, 0]
def qLZ_23_odd_r7 : List ℤ := [1889772928, 28438195202, 45008889174, 5608806702, 8074826510, 11905599883, -2243755716, 17179869184, 0, 0, 0, 0]
def qLZ_23_odd_r8 : List ℤ := [-6513422892, -8673086416, -5679839256, 5589344952, 892351955, -9532887855, -3006107215, -785993376, 17179869184, 0, 0, 0]
def qLZ_23_odd_r9 : List ℤ := [4677354823, -54967169786, -47877376647, 7056143644, 2949517657, -13270285178, -8984088406, -10666559427, 1565518448, 17179869184, 0, 0]
def qLZ_23_odd_r10 : List ℤ := [-8503896987, -61613570496, -37663113536, 23344754700, 9846397323, -28636061030, -17670108987, -7084259810, 4430466889, 4852985524, 17179869184, 0]
def qLZ_23_odd_r11 : List ℤ := [-11118415436, 4545523766, -14348276800, -5728694694, -9339457529, -10521843287, 6129244661, -3196806082, 601754622, 255864695, 398883243, 17179869184]
def qLZ_23_odd_arr : List (List ℤ) := [qLZ_23_odd_r0, qLZ_23_odd_r1, qLZ_23_odd_r2, qLZ_23_odd_r3, qLZ_23_odd_r4, qLZ_23_odd_r5, qLZ_23_odd_r6, qLZ_23_odd_r7, qLZ_23_odd_r8, qLZ_23_odd_r9, qLZ_23_odd_r10, qLZ_23_odd_r11]
def qDZ_23_odd_arr : List ℤ := [5020139, 1268975, 1308636, 404588, 522345, 144235, 475887, 215184, 136034, 275478, 167543, 71447]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_23_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨23, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 12 => matAt 23 qMat11 (qIdx_23_odd i) (qIdx_23_odd j))
      (fun i j : Fin 12 => (qLZ_23_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_23_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 12 => qNum ⟨23, by omega⟩ (qIdx_23_odd i) (qIdx_23_odd j))
      (fun i j : Fin 12 => (qLZ_23_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_23_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨23, by omega⟩ = matAt 23 qMat11 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_23_odd := by decide
  have hpar : ∀ i : Fin 12, (qIdx_23_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 12).any (fun i => qIdx_23_odd i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_23_odd i == c)))
      then matAt 23 qMat11 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 12).any (fun i => qIdx_23_odd i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_23_odd i == c)))
      then qNum ⟨23, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨23, by omega⟩ = matAt 23 qMat11 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_23_odd ∨ c ∉ Set.range qIdx_23_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨23, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 12).any (fun i => qIdx_23_odd i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_23_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_23_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_33_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 33 qMat16 a b == matAt 33 qMat16 b a) && (if a.1 % 2 != b.1 % 2 then matAt 33 qMat16 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_33 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨33, by omega⟩ a b == qNum ⟨33, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨33, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨33, by omega⟩ = matAt 33 qMat16 := rfl
  rw [hq]; exact hQ_symm_par_33_raw
def qIdx_33_even : Fin 17 → Fin 34 := fun i => ([⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_33_even_r0 : List ℤ := [34359738368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_even_r1 : List ℤ := [79677513185, 34359738368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_even_r2 : List ℤ := [-61639745346, 7956810774, 34359738368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_even_r3 : List ℤ := [-188613962981, 3717734516, 64211534141, 34359738368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_even_r4 : List ℤ := [-221574172169, 9774669628, 63710383596, 69044304392, 34359738368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_even_r5 : List ℤ := [-201429581171, 17607594738, 86239402852, 29400425782, 9222121879, 34359738368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_even_r6 : List ℤ := [-148143928594, 4646828776, 64532120200, 5329694777, -2551901237, 15535631393, 34359738368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_even_r7 : List ℤ := [19120464307, 18191905743, 2251918860, 13786338179, 8554946655, -801946517, -5886813567, 34359738368, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_even_r8 : List ℤ := [-35021573813, 3977490609, 8714539047, 17452552912, 8708875290, -669946279, -2481001897, 1647906946, 34359738368, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_even_r9 : List ℤ := [-39916754644, 60612124485, 48491234938, 51134610935, 27579010850, 6707136546, -12773873495, 17516954972, 17195593980, 34359738368, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_even_r10 : List ℤ := [-286723900910, 5166330805, 94554576911, 55631666004, 21174610210, 14211890905, 6384149964, -1935875831, 4617044756, -2224914166, 34359738368, 0, 0, 0, 0, 0, 0]
def qLZ_33_even_r11 : List ℤ := [-314809108585, 7588832435, 88232754777, 91084139152, 40541320899, 6469469205, -2125959109, 1531029252, 15017893251, 1805574873, 18679793001, 34359738368, 0, 0, 0, 0, 0]
def qLZ_33_even_r12 : List ℤ := [-166775128113, -2218038233, 53335908811, 26144036422, 8774427760, 8637453216, 5634019411, -2937791402, 440043285, -4067945356, 9067851363, 4735040038, 34359738368, 0, 0, 0, 0]
def qLZ_33_even_r13 : List ℤ := [-69198559786, -70598776666, -35890236949, -10658194735, -8332118603, -11293799007, 9442902794, -18790398676, -9548623501, -31419657822, 9653547202, 11659888924, 6474767887, 34359738368, 0, 0, 0]
def qLZ_33_even_r14 : List ℤ := [-118420703945, 56222846056, 75032294570, 55182061696, 26977973049, 12395805145, -7592146956, 14511732862, 14558217153, 23973410727, 2836522653, 1730420430, -1188464596, -7578394048, 34359738368, 0, 0]
def qLZ_33_even_r15 : List ℤ := [-482726837500, 32981615619, 157107838471, 139342749695, 61847044657, 16718122193, -3330123512, 6985014240, 23729647451, 11068684713, 26392981838, 25830480361, 9490465719, -447988430, 4329759987, 34359738368, 0]
def qLZ_33_even_r16 : List ℤ := [245490161270, 25958098957, -42584407918, -60639757371, -25811683430, 1575950878, -1768344328, 6902306488, -7084364063, 12256805242, -17267051660, -20072269376, -6432626699, -7002275476, 2329893012, -3538434765, 34359738368]
def qLZ_33_even_arr : List (List ℤ) := [qLZ_33_even_r0, qLZ_33_even_r1, qLZ_33_even_r2, qLZ_33_even_r3, qLZ_33_even_r4, qLZ_33_even_r5, qLZ_33_even_r6, qLZ_33_even_r7, qLZ_33_even_r8, qLZ_33_even_r9, qLZ_33_even_r10, qLZ_33_even_r11, qLZ_33_even_r12, qLZ_33_even_r13, qLZ_33_even_r14, qLZ_33_even_r15, qLZ_33_even_r16]
def qDZ_33_even_arr : List ℤ := [1434202, 24800732, 17333386, 34425818, 3694188, 686491, 717150, 953815, 209952, 1388643, 470831, 507134, 161053, 969771, 655023, 1064103, 363866]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_33_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨33, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 17 => matAt 33 qMat16 (qIdx_33_even i) (qIdx_33_even j))
      (fun i j : Fin 17 => (qLZ_33_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_33_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 17 => qNum ⟨33, by omega⟩ (qIdx_33_even i) (qIdx_33_even j))
      (fun i j : Fin 17 => (qLZ_33_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_33_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨33, by omega⟩ = matAt 33 qMat16 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_33_even := by decide
  have hpar : ∀ i : Fin 17, (qIdx_33_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 17).any (fun i => qIdx_33_even i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_33_even i == c)))
      then matAt 33 qMat16 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 17).any (fun i => qIdx_33_even i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_33_even i == c)))
      then qNum ⟨33, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨33, by omega⟩ = matAt 33 qMat16 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_33_even ∨ c ∉ Set.range qIdx_33_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨33, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 17).any (fun i => qIdx_33_even i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_33_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_33_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_33_odd : Fin 17 → Fin 34 := fun i => ([⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_33_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_odd_r1 : List ℤ := [6480326362, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_odd_r2 : List ℤ := [-2466884967, 6355128288, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_odd_r3 : List ℤ := [-4928402775, 7148257803, 27386023396, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_odd_r4 : List ℤ := [5401950012, 12163544530, 30342399111, 15425730865, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_odd_r5 : List ℤ := [-2933976644, 4697373268, 20513694516, 10842673407, 2894921570, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_odd_r6 : List ℤ := [-8648991870, 7176596962, 8398961014, 3722418539, 476510840, 708421142, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_odd_r7 : List ℤ := [2275385804, 43864633750, -10101894258, -11262313380, 4821932925, -15351930993, 59841455094, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_odd_r8 : List ℤ := [11384266526, 17846500091, -15932541341, -11128713391, 2301175356, -10029849164, 21275329077, 7522007539, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_odd_r9 : List ℤ := [2523793058, 3940249992, -23829428721, -13805679184, -2288781632, -8178538344, 12272457802, 3764124659, 2931778896, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_33_odd_r10 : List ℤ := [2766514470, 9877879340, -14352309584, -9270590893, -154187174, -7069452372, 16369247363, 4573828476, 3365437761, 6428795391, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_33_odd_r11 : List ℤ := [8965883856, -6635842878, 9077730941, 5978370903, 2065341691, 4264425008, -18533914667, -2517854351, -643453471, -6024349383, -779624580, 17179869184, 0, 0, 0, 0, 0]
def qLZ_33_odd_r12 : List ℤ := [-18343372747, -53854706235, -15839253838, -2045153608, -12743406530, 11018603761, -51789185525, -15344789001, -11650409749, -1791285110, -3541014574, -882812022, 17179869184, 0, 0, 0, 0]
def qLZ_33_odd_r13 : List ℤ := [-17670462687, -81086164463, -28719183614, -5743925334, -17984985614, 14866220950, -83275882286, -22143114381, -15719480047, -2746929767, -5125791909, -566474753, 20392883536, 17179869184, 0, 0, 0]
def qLZ_33_odd_r14 : List ℤ := [-6030446425, -14280717155, -5201786721, -1111648766, -3739602445, 2659918510, -12523682273, -4018513253, -3181467301, 72579251, -910761464, -367750641, 4156239624, 1121538523, 17179869184, 0, 0]
def qLZ_33_odd_r15 : List ℤ := [32073580894, 30262473471, 11430778243, 2692204453, 11611990313, -6091003181, 12574731723, 9358943752, 9521791306, -3689381574, 1985789594, 2524820849, -12503953019, -1905801250, -8891352950, 17179869184, 0]
def qLZ_33_odd_r16 : List ℤ := [9734002292, 34355055453, 8861935292, 601792759, 7589898545, -7335864001, 34906537909, 9827192199, 7238567239, 1918071648, 2297036938, 353627306, -8909688469, -2774242414, -3315240663, 1225970009, 17179869184]
def qLZ_33_odd_arr : List (List ℤ) := [qLZ_33_odd_r0, qLZ_33_odd_r1, qLZ_33_odd_r2, qLZ_33_odd_r3, qLZ_33_odd_r4, qLZ_33_odd_r5, qLZ_33_odd_r6, qLZ_33_odd_r7, qLZ_33_odd_r8, qLZ_33_odd_r9, qLZ_33_odd_r10, qLZ_33_odd_r11, qLZ_33_odd_r12, qLZ_33_odd_r13, qLZ_33_odd_r14, qLZ_33_odd_r15, qLZ_33_odd_r16]
def qDZ_33_odd_arr : List ℤ := [10880064, 4951647, 8404318, 587922, 393475, 128966, 105626, 1947513, 261271, 69423, 194519, 399472, 374096, 262642, 26017, 151228, 77743]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_33_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨33, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 17 => matAt 33 qMat16 (qIdx_33_odd i) (qIdx_33_odd j))
      (fun i j : Fin 17 => (qLZ_33_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_33_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 17 => qNum ⟨33, by omega⟩ (qIdx_33_odd i) (qIdx_33_odd j))
      (fun i j : Fin 17 => (qLZ_33_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_33_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨33, by omega⟩ = matAt 33 qMat16 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_33_odd := by decide
  have hpar : ∀ i : Fin 17, (qIdx_33_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 17).any (fun i => qIdx_33_odd i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_33_odd i == c)))
      then matAt 33 qMat16 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 17).any (fun i => qIdx_33_odd i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_33_odd i == c)))
      then qNum ⟨33, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨33, by omega⟩ = matAt 33 qMat16 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_33_odd ∨ c ∉ Set.range qIdx_33_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨33, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 17).any (fun i => qIdx_33_odd i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_33_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_33_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_43_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 43 qMat21 a b == matAt 43 qMat21 b a) && (if a.1 % 2 != b.1 % 2 then matAt 43 qMat21 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_43 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨43, by omega⟩ a b == qNum ⟨43, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨43, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨43, by omega⟩ = matAt 43 qMat21 := rfl
  rw [hq]; exact hQ_symm_par_43_raw
def qIdx_43_even : Fin 14 → Fin 34 := fun i => ([⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_43_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_43_even_r1 : List ℤ := [3598833951, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_43_even_r2 : List ℤ := [6321002618, -12736811085, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_43_even_r3 : List ℤ := [-6130442621, -6980474232, 2261324699, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_43_even_r4 : List ℤ := [-5694180853, -3868033467, 684290779, 4032203237, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_43_even_r5 : List ℤ := [24583876082, 6788051153, 2411080001, -14672049069, -17014724300, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_43_even_r6 : List ℤ := [39487636618, 17861578025, 105986785, -25488267532, -29370671288, 9132756492, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_43_even_r7 : List ℤ := [90005153831, 27887754828, 7183511545, -54553202357, -63183202478, 19898504409, 15847506699, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_43_even_r8 : List ℤ := [41899827395, 7216730976, 6466159480, -23809314525, -27726384541, 8849694834, 6931528412, 2585095398, 8589934592, 0, 0, 0, 0, 0]
def qLZ_43_even_r9 : List ℤ := [-55050735826, -14122434389, -5983692105, 32563081638, 37790126036, -11959416847, -9467337630, -3345880590, -1033522974, 8589934592, 0, 0, 0, 0]
def qLZ_43_even_r10 : List ℤ := [-43003097396, -9867709164, -5304861008, 25116381590, 29180372254, -9258851950, -7305577264, -2625071906, -843418992, 815170971, 8589934592, 0, 0, 0]
def qLZ_43_even_r11 : List ℤ := [32064185067, 5050935338, 5203623116, -18088980528, -21079625192, 6738598380, 5267465305, 1984777534, 694532329, -632963910, -531514475, 8589934592, 0, 0]
def qLZ_43_even_r12 : List ℤ := [81198859483, 12669426147, 13243516885, -45775563445, -53345547500, 17055898519, 13329828607, 5025997872, 1762155726, -1604651952, -1348168343, 1269345976, 8589934592, 0]
def qLZ_43_even_r13 : List ℤ := [-65102972274, -14232241673, -8412562626, 37825215423, 43964838196, -13967293582, -11003650743, -3985924663, -1292987333, 1236638281, 1020051527, -913626415, -1584539360, 8589934592]
def qLZ_43_even_arr : List (List ℤ) := [qLZ_43_even_r0, qLZ_43_even_r1, qLZ_43_even_r2, qLZ_43_even_r3, qLZ_43_even_r4, qLZ_43_even_r5, qLZ_43_even_r6, qLZ_43_even_r7, qLZ_43_even_r8, qLZ_43_even_r9, qLZ_43_even_r10, qLZ_43_even_r11, qLZ_43_even_r12, qLZ_43_even_r13]
def qDZ_43_even_arr : List ℤ := [369877, 570707, 1817709, 280081, 78779, 440172, 352742, 336859, 208161, 234970, 202366, 167479, 230618, 85292]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_43_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨43, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 14 => matAt 43 qMat21 (qIdx_43_even i) (qIdx_43_even j))
      (fun i j : Fin 14 => (qLZ_43_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_43_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 14 => qNum ⟨43, by omega⟩ (qIdx_43_even i) (qIdx_43_even j))
      (fun i j : Fin 14 => (qLZ_43_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_43_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨43, by omega⟩ = matAt 43 qMat21 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_43_even := by decide
  have hpar : ∀ i : Fin 14, (qIdx_43_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 14).any (fun i => qIdx_43_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_43_even i == c)))
      then matAt 43 qMat21 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 14).any (fun i => qIdx_43_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_43_even i == c)))
      then qNum ⟨43, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨43, by omega⟩ = matAt 43 qMat21 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_43_even ∨ c ∉ Set.range qIdx_43_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨43, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 14).any (fun i => qIdx_43_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_43_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_43_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_43_odd : Fin 15 → Fin 34 := fun i => ([⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_43_odd_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_43_odd_r1 : List ℤ := [2524057472, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_43_odd_r2 : List ℤ := [-4889056707, -3636649644, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_43_odd_r3 : List ℤ := [1082949714, -4234432393, 2189925976, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_43_odd_r4 : List ℤ := [10830360807, 3059505633, -2447695274, 1599018741, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_43_odd_r5 : List ℤ := [-580929234, -8487711384, 4593994094, 7873401571, 316264317, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_43_odd_r6 : List ℤ := [11566557263, -6820693829, 2794091207, 11354254475, 5213759497, 5854626027, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_43_odd_r7 : List ℤ := [6302511979, -6527354758, 3029795960, 8874593413, 3024693611, 4786976766, 3430013539, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_43_odd_r8 : List ℤ := [2763530957, -6000797545, 3011585068, 6892485768, 1531502325, 3881922555, 2432512340, 1685827490, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_43_odd_r9 : List ℤ := [13093940442, -10945947599, 4893329686, 15935540884, 6110983799, 8457922213, 6348281351, 3992714123, 3603101209, 8589934592, 0, 0, 0, 0, 0]
def qLZ_43_odd_r10 : List ℤ := [5587351816, -5138096291, 2338526879, 7246967284, 2638485397, 3874678239, 2848004664, 1810686631, 1659838250, 2847941236, 8589934592, 0, 0, 0, 0]
def qLZ_43_odd_r11 : List ℤ := [10051434277, 12443262542, -7421158007, -7699122161, 3328178278, -5349072446, -1297161573, -1697106521, -2712052554, -1439158307, -362124537, 8589934592, 0, 0, 0]
def qLZ_43_odd_r12 : List ℤ := [6641395602, -2130996750, 647578762, 4811232617, 2875786350, 2345789204, 2208395087, 1243636488, 926842508, 2183682500, 252548560, 1036256109, 8589934592, 0, 0]
def qLZ_43_odd_r13 : List ℤ := [1246003047, -14025997535, 7428253353, 13931016874, 1429787469, 8179285351, 4448356905, 3346287387, 3753351706, 4536069942, 694347551, -4580160230, 321224013, 8589934592, 0]
def qLZ_43_odd_r14 : List ℤ := [-5868484063, 32803785395, -17151623700, -33817624133, -4563670058, -19639017355, -11105186465, -8162826873, -8943106529, -11284311002, -1689401238, 9929556925, -889718940, -5474838327, 8589934592]
def qLZ_43_odd_arr : List (List ℤ) := [qLZ_43_odd_r0, qLZ_43_odd_r1, qLZ_43_odd_r2, qLZ_43_odd_r3, qLZ_43_odd_r4, qLZ_43_odd_r5, qLZ_43_odd_r6, qLZ_43_odd_r7, qLZ_43_odd_r8, qLZ_43_odd_r9, qLZ_43_odd_r10, qLZ_43_odd_r11, qLZ_43_odd_r12, qLZ_43_odd_r13, qLZ_43_odd_r14]
def qDZ_43_odd_arr : List ℤ := [683022, 146330, 270111, 301171, 317064, 432533, 479886, 254602, 154489, 181039, 165154, 188885, 125015, 82937, 353185]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_43_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨43, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 15 => matAt 43 qMat21 (qIdx_43_odd i) (qIdx_43_odd j))
      (fun i j : Fin 15 => (qLZ_43_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_43_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 15 => qNum ⟨43, by omega⟩ (qIdx_43_odd i) (qIdx_43_odd j))
      (fun i j : Fin 15 => (qLZ_43_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_43_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨43, by omega⟩ = matAt 43 qMat21 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_43_odd := by decide
  have hpar : ∀ i : Fin 15, (qIdx_43_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 15).any (fun i => qIdx_43_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_43_odd i == c)))
      then matAt 43 qMat21 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 15).any (fun i => qIdx_43_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_43_odd i == c)))
      then qNum ⟨43, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨43, by omega⟩ = matAt 43 qMat21 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_43_odd ∨ c ∉ Set.range qIdx_43_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨43, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 15).any (fun i => qIdx_43_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_43_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_43_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_53_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 53 qMat26 a b == matAt 53 qMat26 b a) && (if a.1 % 2 != b.1 % 2 then matAt 53 qMat26 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_53 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨53, by omega⟩ a b == qNum ⟨53, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨53, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨53, by omega⟩ = matAt 53 qMat26 := rfl
  rw [hq]; exact hQ_symm_par_53_raw
def qIdx_53_even : Fin 12 → Fin 34 := fun i => ([⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_53_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_53_even_r1 : List ℤ := [8764802182, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_53_even_r2 : List ℤ := [18719936546, 15144902785, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_53_even_r3 : List ℤ := [-5931089746, -4798484779, -1890059208, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_53_even_r4 : List ℤ := [-5669203560, -4586181226, -1811248859, 1218158145, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_53_even_r5 : List ℤ := [-5338339413, -4321392530, -1692348488, 1152742028, 289295972, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_53_even_r6 : List ℤ := [12372160191, 10013045934, 3937565280, -2664964462, -696703576, -1423658059, 8589934592, 0, 0, 0, 0, 0]
def qLZ_53_even_r7 : List ℤ := [-6501407380, -5258271908, -2073014932, 1398087362, 373734562, 707027582, -616481621, 8589934592, 0, 0, 0, 0]
def qLZ_53_even_r8 : List ℤ := [-13650167909, -11041943759, -4351652690, 2936231919, 782030435, 1496027210, -1297465703, 2340958591, 8589934592, 0, 0, 0]
def qLZ_53_even_r9 : List ℤ := [-36510012933, -29536088102, -11633042126, 7856494660, 2081349531, 4060678231, -3484402926, 6235076372, 6087512739, 8589934592, 0, 0]
def qLZ_53_even_r10 : List ℤ := [28310674798, 22905385258, 9022987930, -6092493089, -1616339374, -3136788165, 2700036119, -4837316253, -4723620115, -3947081772, 8589934592, 0]
def qLZ_53_even_r11 : List ℤ := [-4595952168, -3717966223, -1463327115, 989516959, 260273330, 519196402, -440052006, 781970617, 764086388, 641105758, -275886005, 8589934592]
def qLZ_53_even_arr : List (List ℤ) := [qLZ_53_even_r0, qLZ_53_even_r1, qLZ_53_even_r2, qLZ_53_even_r3, qLZ_53_even_r4, qLZ_53_even_r5, qLZ_53_even_r6, qLZ_53_even_r7, qLZ_53_even_r8, qLZ_53_even_r9, qLZ_53_even_r10, qLZ_53_even_r11]
def qDZ_53_even_arr : List ℤ := [72215, 720116, 681668, 97645, 299354, 140264, 349835, 88876, 166176, 390353, 285906, 103497]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_53_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨53, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 12 => matAt 53 qMat26 (qIdx_53_even i) (qIdx_53_even j))
      (fun i j : Fin 12 => (qLZ_53_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_53_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 12 => qNum ⟨53, by omega⟩ (qIdx_53_even i) (qIdx_53_even j))
      (fun i j : Fin 12 => (qLZ_53_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_53_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨53, by omega⟩ = matAt 53 qMat26 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_53_even := by decide
  have hpar : ∀ i : Fin 12, (qIdx_53_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 12).any (fun i => qIdx_53_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_53_even i == c)))
      then matAt 53 qMat26 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 12).any (fun i => qIdx_53_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_53_even i == c)))
      then qNum ⟨53, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨53, by omega⟩ = matAt 53 qMat26 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_53_even ∨ c ∉ Set.range qIdx_53_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨53, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 12).any (fun i => qIdx_53_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_53_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_53_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_53_odd : Fin 12 → Fin 34 := fun i => ([⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_53_odd_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_53_odd_r1 : List ℤ := [3343825260, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_53_odd_r2 : List ℤ := [-418817514, -885276071, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_53_odd_r3 : List ℤ := [-18760586656, -3283641516, -1082018137, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_53_odd_r4 : List ℤ := [1761911685, 1563120024, -1334573078, -48080431, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_53_odd_r5 : List ℤ := [-6100528048, -2855867963, 1695230135, 1310125545, -7113055545, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_53_odd_r6 : List ℤ := [-1868211390, 248718122, -766288071, 903588920, 2261396081, -825667742, 8589934592, 0, 0, 0, 0, 0]
def qLZ_53_odd_r7 : List ℤ := [-959307211, -3531635705, 3794958209, -1173406995, -13302170272, 7104511532, -779250849, 8589934592, 0, 0, 0, 0]
def qLZ_53_odd_r8 : List ℤ := [16188744629, 2831954713, 935258764, -5601321016, 114625119, -3092486558, -849569194, 1810630182, 8589934592, 0, 0, 0]
def qLZ_53_odd_r9 : List ℤ := [-6921185851, -3900724265, 2679199907, 1190961437, -10680939853, 6856686778, -300178071, 1803468380, -667568914, 8589934592, 0, 0]
def qLZ_53_odd_r10 : List ℤ := [-6627124281, -2098876426, 692628216, 1872670660, -3760264835, 3199916978, 116262226, 159498073, -1523788701, 1777698912, 8589934592, 0]
def qLZ_53_odd_r11 : List ℤ := [-5099802194, -1013340724, -155931768, 1710341833, -514902824, 1223927839, 237847169, -454078409, -1498210098, 460695440, 173382209, 8589934592]
def qLZ_53_odd_arr : List (List ℤ) := [qLZ_53_odd_r0, qLZ_53_odd_r1, qLZ_53_odd_r2, qLZ_53_odd_r3, qLZ_53_odd_r4, qLZ_53_odd_r5, qLZ_53_odd_r6, qLZ_53_odd_r7, qLZ_53_odd_r8, qLZ_53_odd_r9, qLZ_53_odd_r10, qLZ_53_odd_r11]
def qDZ_53_odd_arr : List ℤ := [358089, 348947, 296160, 1311383, 110562, 113495, 338109, 337020, 254966, 81496, 272949, 145049]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_53_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨53, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 12 => matAt 53 qMat26 (qIdx_53_odd i) (qIdx_53_odd j))
      (fun i j : Fin 12 => (qLZ_53_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_53_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 12 => qNum ⟨53, by omega⟩ (qIdx_53_odd i) (qIdx_53_odd j))
      (fun i j : Fin 12 => (qLZ_53_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_53_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨53, by omega⟩ = matAt 53 qMat26 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_53_odd := by decide
  have hpar : ∀ i : Fin 12, (qIdx_53_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 12).any (fun i => qIdx_53_odd i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_53_odd i == c)))
      then matAt 53 qMat26 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 12).any (fun i => qIdx_53_odd i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_53_odd i == c)))
      then qNum ⟨53, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨53, by omega⟩ = matAt 53 qMat26 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_53_odd ∨ c ∉ Set.range qIdx_53_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨53, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 12).any (fun i => qIdx_53_odd i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_53_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_53_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_63_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 63 qMat31 a b == matAt 63 qMat31 b a) && (if a.1 % 2 != b.1 % 2 then matAt 63 qMat31 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_63 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨63, by omega⟩ a b == qNum ⟨63, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨63, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨63, by omega⟩ = matAt 63 qMat31 := rfl
  rw [hq]; exact hQ_symm_par_63_raw
def qIdx_63_even : Fin 9 → Fin 34 := fun i => ([⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_63_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_63_even_r1 : List ℤ := [-2460621214, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_63_even_r2 : List ℤ := [5330155994, -1936136668, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_63_even_r3 : List ℤ := [-2443491309, 887544715, -2494837723, 8589934592, 0, 0, 0, 0, 0]
def qLZ_63_even_r4 : List ℤ := [-9304754226, 3380061264, -9499468220, 1693239257, 8589934592, 0, 0, 0, 0]
def qLZ_63_even_r5 : List ℤ := [-1388522161, 504199314, -1417480567, 252748156, 911197747, 8589934592, 0, 0, 0]
def qLZ_63_even_r6 : List ℤ := [-13072613777, 4748484377, -13346621151, 2379014471, 8579631826, 549575686, 8589934592, 0, 0]
def qLZ_63_even_r7 : List ℤ := [-16591684843, 6027632363, -16939175592, 3019562659, 10889739873, 696667752, 2674000410, 8589934592, 0]
def qLZ_63_even_r8 : List ℤ := [-4705280602, 1709663873, -4803926488, 856153050, 3088337139, 197405531, 758230138, 1330219915, 8589934592]
def qLZ_63_even_arr : List (List ℤ) := [qLZ_63_even_r0, qLZ_63_even_r1, qLZ_63_even_r2, qLZ_63_even_r3, qLZ_63_even_r4, qLZ_63_even_r5, qLZ_63_even_r6, qLZ_63_even_r7, qLZ_63_even_r8]
def qDZ_63_even_arr : List ℤ := [2596650, 383603, 264878, 249612, 249947, 168345, 410574, 224450, 65347]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_63_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨63, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 9 => matAt 63 qMat31 (qIdx_63_even i) (qIdx_63_even j))
      (fun i j : Fin 9 => (qLZ_63_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_63_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 9 => qNum ⟨63, by omega⟩ (qIdx_63_even i) (qIdx_63_even j))
      (fun i j : Fin 9 => (qLZ_63_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_63_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨63, by omega⟩ = matAt 63 qMat31 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_63_even := by decide
  have hpar : ∀ i : Fin 9, (qIdx_63_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 9).any (fun i => qIdx_63_even i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_63_even i == c)))
      then matAt 63 qMat31 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 9).any (fun i => qIdx_63_even i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_63_even i == c)))
      then qNum ⟨63, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨63, by omega⟩ = matAt 63 qMat31 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_63_even ∨ c ∉ Set.range qIdx_63_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨63, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 9).any (fun i => qIdx_63_even i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_63_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_63_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_63_odd : Fin 10 → Fin 34 := fun i => ([⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_63_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_63_odd_r1 : List ℤ := [-1641257, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_63_odd_r2 : List ℤ := [-497873, 1400585, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_63_odd_r3 : List ℤ := [359117, -1079893, -808755, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_63_odd_r4 : List ℤ := [-503479, 1423707, 1022976, -903818, 17179869184, 0, 0, 0, 0, 0]
def qLZ_63_odd_r5 : List ℤ := [-669507, 825664, 548640, -553329, 782940, 17179869184, 0, 0, 0, 0]
def qLZ_63_odd_r6 : List ℤ := [-151917, -133623, -293659, 350758, -447194, 77811, 17179869184, 0, 0, 0]
def qLZ_63_odd_r7 : List ℤ := [-751755, 2519986, 1592795, -1522825, 2049654, 957735, -833017, 17179869184, 0, 0]
def qLZ_63_odd_r8 : List ℤ := [-190698, 336196, 194153, 185339, 90828, 15541, 627601, 59356, 17179869184, 0]
def qLZ_63_odd_r9 : List ℤ := [426259, -1616038, -1225134, 614125, -1059276, -335147, 451808, -800899, -137399, 17179869184]
def qLZ_63_odd_arr : List (List ℤ) := [qLZ_63_odd_r0, qLZ_63_odd_r1, qLZ_63_odd_r2, qLZ_63_odd_r3, qLZ_63_odd_r4, qLZ_63_odd_r5, qLZ_63_odd_r6, qLZ_63_odd_r7, qLZ_63_odd_r8, qLZ_63_odd_r9]
def qDZ_63_odd_arr : List ℤ := [782899, 586257, 352288, 305395, 280421, 238585, 183058, 753798, 805417, 631793]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_63_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨63, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 10 => matAt 63 qMat31 (qIdx_63_odd i) (qIdx_63_odd j))
      (fun i j : Fin 10 => (qLZ_63_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_63_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 10 => qNum ⟨63, by omega⟩ (qIdx_63_odd i) (qIdx_63_odd j))
      (fun i j : Fin 10 => (qLZ_63_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_63_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨63, by omega⟩ = matAt 63 qMat31 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_63_odd := by decide
  have hpar : ∀ i : Fin 10, (qIdx_63_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 10).any (fun i => qIdx_63_odd i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_63_odd i == c)))
      then matAt 63 qMat31 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 10).any (fun i => qIdx_63_odd i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_63_odd i == c)))
      then qNum ⟨63, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨63, by omega⟩ = matAt 63 qMat31 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_63_odd ∨ c ∉ Set.range qIdx_63_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨63, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 10).any (fun i => qIdx_63_odd i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_63_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_63_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_73_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 73 qMat36 a b == matAt 73 qMat36 b a) && (if a.1 % 2 != b.1 % 2 then matAt 73 qMat36 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_73 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨73, by omega⟩ a b == qNum ⟨73, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨73, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨73, by omega⟩ = matAt 73 qMat36 := rfl
  rw [hq]; exact hQ_symm_par_73_raw
def qIdx_73_even : Fin 7 → Fin 34 := fun i => ([⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_73_even_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0, 0]
def qLZ_73_even_r1 : List ℤ := [-78922, 4294967296, 0, 0, 0, 0, 0]
def qLZ_73_even_r2 : List ℤ := [-12904, -20449, 4294967296, 0, 0, 0, 0]
def qLZ_73_even_r3 : List ℤ := [17327, -19753, 64549, 4294967296, 0, 0, 0]
def qLZ_73_even_r4 : List ℤ := [-142340, 52624, -32032, -95370, 4294967296, 0, 0]
def qLZ_73_even_r5 : List ℤ := [169348, 24637, -144042, -83072, 4726, 4294967296, 0]
def qLZ_73_even_r6 : List ℤ := [-50659, 184, 59609, 168263, -16991, -141166, 4294967296]
def qLZ_73_even_arr : List (List ℤ) := [qLZ_73_even_r0, qLZ_73_even_r1, qLZ_73_even_r2, qLZ_73_even_r3, qLZ_73_even_r4, qLZ_73_even_r5, qLZ_73_even_r6]
def qDZ_73_even_arr : List ℤ := [189739, 221478, 208600, 51020, 107798, 41685, 38967]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_73_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨73, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 7 => matAt 73 qMat36 (qIdx_73_even i) (qIdx_73_even j))
      (fun i j : Fin 7 => (qLZ_73_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_73_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 7 => qNum ⟨73, by omega⟩ (qIdx_73_even i) (qIdx_73_even j))
      (fun i j : Fin 7 => (qLZ_73_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_73_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨73, by omega⟩ = matAt 73 qMat36 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_73_even := by decide
  have hpar : ∀ i : Fin 7, (qIdx_73_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 7).any (fun i => qIdx_73_even i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_73_even i == c)))
      then matAt 73 qMat36 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 7).any (fun i => qIdx_73_even i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_73_even i == c)))
      then qNum ⟨73, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨73, by omega⟩ = matAt 73 qMat36 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_73_even ∨ c ∉ Set.range qIdx_73_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨73, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 7).any (fun i => qIdx_73_even i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_73_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_73_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_73_odd : Fin 7 → Fin 34 := fun i => ([⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_73_odd_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0, 0]
def qLZ_73_odd_r1 : List ℤ := [-29897, 4294967296, 0, 0, 0, 0, 0]
def qLZ_73_odd_r2 : List ℤ := [33872, -1242, 4294967296, 0, 0, 0, 0]
def qLZ_73_odd_r3 : List ℤ := [-10394, 39742, 13, 4294967296, 0, 0, 0]
def qLZ_73_odd_r4 : List ℤ := [-2186, 4297, -38869, 1559, 4294967296, 0, 0]
def qLZ_73_odd_r5 : List ℤ := [-9142, 18840, 1741, -30714, 31672, 4294967296, 0]
def qLZ_73_odd_r6 : List ℤ := [15926, 48767, 74237, 205786, -49993, -73563, 4294967296]
def qLZ_73_odd_arr : List (List ℤ) := [qLZ_73_odd_r0, qLZ_73_odd_r1, qLZ_73_odd_r2, qLZ_73_odd_r3, qLZ_73_odd_r4, qLZ_73_odd_r5, qLZ_73_odd_r6]
def qDZ_73_odd_arr : List ℤ := [119816, 160947, 83389, 56558, 49787, 75930, 80543]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_73_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨73, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 7 => matAt 73 qMat36 (qIdx_73_odd i) (qIdx_73_odd j))
      (fun i j : Fin 7 => (qLZ_73_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_73_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 7 => qNum ⟨73, by omega⟩ (qIdx_73_odd i) (qIdx_73_odd j))
      (fun i j : Fin 7 => (qLZ_73_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_73_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨73, by omega⟩ = matAt 73 qMat36 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_73_odd := by decide
  have hpar : ∀ i : Fin 7, (qIdx_73_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 7).any (fun i => qIdx_73_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_73_odd i == c)))
      then matAt 73 qMat36 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 7).any (fun i => qIdx_73_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_73_odd i == c)))
      then qNum ⟨73, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨73, by omega⟩ = matAt 73 qMat36 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_73_odd ∨ c ∉ Set.range qIdx_73_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨73, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 7).any (fun i => qIdx_73_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_73_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_73_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_83_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 83 qMat41 a b == matAt 83 qMat41 b a) && (if a.1 % 2 != b.1 % 2 then matAt 83 qMat41 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_83 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨83, by omega⟩ a b == qNum ⟨83, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨83, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨83, by omega⟩ = matAt 83 qMat41 := rfl
  rw [hq]; exact hQ_symm_par_83_raw
def qIdx_83_even : Fin 4 → Fin 34 := fun i => ([⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_83_even_r0 : List ℤ := [2147483648, 0, 0, 0]
def qLZ_83_even_r1 : List ℤ := [-3696, 2147483648, 0, 0]
def qLZ_83_even_r2 : List ℤ := [47984, 22461, 2147483648, 0]
def qLZ_83_even_r3 : List ℤ := [38906, -34445, 54151, 2147483648]
def qLZ_83_even_arr : List (List ℤ) := [qLZ_83_even_r0, qLZ_83_even_r1, qLZ_83_even_r2, qLZ_83_even_r3]
def qDZ_83_even_arr : List ℤ := [95239, 45208, 69924, 59731]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_83_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨83, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 4 => matAt 83 qMat41 (qIdx_83_even i) (qIdx_83_even j))
      (fun i j : Fin 4 => (qLZ_83_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_83_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 4 => qNum ⟨83, by omega⟩ (qIdx_83_even i) (qIdx_83_even j))
      (fun i j : Fin 4 => (qLZ_83_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_83_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨83, by omega⟩ = matAt 83 qMat41 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_83_even := by decide
  have hpar : ∀ i : Fin 4, (qIdx_83_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 4).any (fun i => qIdx_83_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_83_even i == c)))
      then matAt 83 qMat41 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 4).any (fun i => qIdx_83_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_83_even i == c)))
      then qNum ⟨83, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨83, by omega⟩ = matAt 83 qMat41 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_83_even ∨ c ∉ Set.range qIdx_83_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨83, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 4).any (fun i => qIdx_83_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_83_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_83_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_83_odd : Fin 5 → Fin 34 := fun i => ([⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_83_odd_r0 : List ℤ := [4294967296, 0, 0, 0, 0]
def qLZ_83_odd_r1 : List ℤ := [4914, 4294967296, 0, 0, 0]
def qLZ_83_odd_r2 : List ℤ := [61225, 2602, 4294967296, 0, 0]
def qLZ_83_odd_r3 : List ℤ := [-119606, -17508, -102862, 4294967296, 0]
def qLZ_83_odd_r4 : List ℤ := [-39870, 13613, 15424, -35773, 4294967296]
def qLZ_83_odd_arr : List (List ℤ) := [qLZ_83_odd_r0, qLZ_83_odd_r1, qLZ_83_odd_r2, qLZ_83_odd_r3, qLZ_83_odd_r4]
def qDZ_83_odd_arr : List ℤ := [98318, 206386, 78637, 84354, 90915]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_83_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨83, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 5 => matAt 83 qMat41 (qIdx_83_odd i) (qIdx_83_odd j))
      (fun i j : Fin 5 => (qLZ_83_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_83_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 5 => qNum ⟨83, by omega⟩ (qIdx_83_odd i) (qIdx_83_odd j))
      (fun i j : Fin 5 => (qLZ_83_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_83_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨83, by omega⟩ = matAt 83 qMat41 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_83_odd := by decide
  have hpar : ∀ i : Fin 5, (qIdx_83_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 5).any (fun i => qIdx_83_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_83_odd i == c)))
      then matAt 83 qMat41 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 5).any (fun i => qIdx_83_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_83_odd i == c)))
      then qNum ⟨83, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨83, by omega⟩ = matAt 83 qMat41 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_83_odd ∨ c ∉ Set.range qIdx_83_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨83, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 5).any (fun i => qIdx_83_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_83_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_83_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_93_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 93 qMat46 a b == matAt 93 qMat46 b a) && (if a.1 % 2 != b.1 % 2 then matAt 93 qMat46 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_93 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨93, by omega⟩ a b == qNum ⟨93, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨93, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨93, by omega⟩ = matAt 93 qMat46 := rfl
  rw [hq]; exact hQ_symm_par_93_raw
def qIdx_93_even : Fin 2 → Fin 34 := fun i => ([⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_93_even_r0 : List ℤ := [536870912, 0]
def qLZ_93_even_r1 : List ℤ := [-4196, 536870912]
def qLZ_93_even_arr : List (List ℤ) := [qLZ_93_even_r0, qLZ_93_even_r1]
def qDZ_93_even_arr : List ℤ := [26605, 9621]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_93_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨93, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 536870912 536870912
      (fun i j : Fin 2 => matAt 93 qMat46 (qIdx_93_even i) (qIdx_93_even j))
      (fun i j : Fin 2 => (qLZ_93_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_93_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 536870912 536870912
      (fun i j : Fin 2 => qNum ⟨93, by omega⟩ (qIdx_93_even i) (qIdx_93_even j))
      (fun i j : Fin 2 => (qLZ_93_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_93_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨93, by omega⟩ = matAt 93 qMat46 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_93_even := by decide
  have hpar : ∀ i : Fin 2, (qIdx_93_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 2).any (fun i => qIdx_93_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_93_even i == c)))
      then matAt 93 qMat46 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 2).any (fun i => qIdx_93_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_93_even i == c)))
      then qNum ⟨93, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨93, by omega⟩ = matAt 93 qMat46 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_93_even ∨ c ∉ Set.range qIdx_93_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨93, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 2).any (fun i => qIdx_93_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_93_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_93_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_93_odd : Fin 2 → Fin 34 := fun i => ([⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_93_odd_r0 : List ℤ := [1073741824, 0]
def qLZ_93_odd_r1 : List ℤ := [40814, 1073741824]
def qLZ_93_odd_arr : List (List ℤ) := [qLZ_93_odd_r0, qLZ_93_odd_r1]
def qDZ_93_odd_arr : List ℤ := [19375, 29323]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_93_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨93, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 1073741824 1073741824
      (fun i j : Fin 2 => matAt 93 qMat46 (qIdx_93_odd i) (qIdx_93_odd j))
      (fun i j : Fin 2 => (qLZ_93_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_93_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 1073741824 1073741824
      (fun i j : Fin 2 => qNum ⟨93, by omega⟩ (qIdx_93_odd i) (qIdx_93_odd j))
      (fun i j : Fin 2 => (qLZ_93_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_93_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨93, by omega⟩ = matAt 93 qMat46 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_93_odd := by decide
  have hpar : ∀ i : Fin 2, (qIdx_93_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 2).any (fun i => qIdx_93_odd i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_93_odd i == c)))
      then matAt 93 qMat46 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 2).any (fun i => qIdx_93_odd i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_93_odd i == c)))
      then qNum ⟨93, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨93, by omega⟩ = matAt 93 qMat46 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_93_odd ∨ c ∉ Set.range qIdx_93_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨93, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 2).any (fun i => qIdx_93_odd i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_93_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_93_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

end PIQEC.Lower.N33
