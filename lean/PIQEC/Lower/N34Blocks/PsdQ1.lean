import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_2_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 2 qMat1 a b == matAt 2 qMat1 b a) && (if a.1 % 2 != b.1 % 2 then matAt 2 qMat1 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_2 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨2, by omega⟩ a b == qNum ⟨2, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨2, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨2, by omega⟩ = matAt 2 qMat1 := rfl
  rw [hq]; exact hQ_symm_par_2_raw
def qIdx_2_even : Fin 2 → Fin 35 := fun i => ([⟨16, by omega⟩, ⟨18, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_2_even_r0 : List ℤ := [274877906944, 0]
def qLZ_2_even_r1 : List ℤ := [78184092, 274877906944]
def qLZ_2_even_arr : List (List ℤ) := [qLZ_2_even_r0, qLZ_2_even_r1]
def qDZ_2_even_arr : List ℤ := [48945, 15778]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_2_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨2, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 2 => matAt 2 qMat1 (qIdx_2_even i) (qIdx_2_even j))
      (fun i j : Fin 2 => (qLZ_2_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_2_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 2 => qNum ⟨2, by omega⟩ (qIdx_2_even i) (qIdx_2_even j))
      (fun i j : Fin 2 => (qLZ_2_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_2_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨2, by omega⟩ = matAt 2 qMat1 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_2_even := by decide
  have hpar : ∀ i : Fin 2, (qIdx_2_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 2).any (fun i => qIdx_2_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_2_even i == c)))
      then matAt 2 qMat1 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 2).any (fun i => qIdx_2_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_2_even i == c)))
      then qNum ⟨2, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨2, by omega⟩ = matAt 2 qMat1 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_2_even ∨ c ∉ Set.range qIdx_2_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨2, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 2).any (fun i => qIdx_2_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_2_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_2_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_2_odd : Fin 1 → Fin 35 := fun i => ([⟨17, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_2_odd_r0 : List ℤ := [536870912]
def qLZ_2_odd_arr : List (List ℤ) := [qLZ_2_odd_r0]
def qDZ_2_odd_arr : List ℤ := [10204]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_2_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨2, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 536870912 536870912
      (fun i j : Fin 1 => matAt 2 qMat1 (qIdx_2_odd i) (qIdx_2_odd j))
      (fun i j : Fin 1 => (qLZ_2_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_2_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 536870912 536870912
      (fun i j : Fin 1 => qNum ⟨2, by omega⟩ (qIdx_2_odd i) (qIdx_2_odd j))
      (fun i j : Fin 1 => (qLZ_2_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_2_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨2, by omega⟩ = matAt 2 qMat1 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_2_odd := by decide
  have hpar : ∀ i : Fin 1, (qIdx_2_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 1).any (fun i => qIdx_2_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_2_odd i == c)))
      then matAt 2 qMat1 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 1).any (fun i => qIdx_2_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_2_odd i == c)))
      then qNum ⟨2, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨2, by omega⟩ = matAt 2 qMat1 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_2_odd ∨ c ∉ Set.range qIdx_2_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨2, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 1).any (fun i => qIdx_2_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_2_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_2_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_12_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 12 qMat6 a b == matAt 12 qMat6 b a) && (if a.1 % 2 != b.1 % 2 then matAt 12 qMat6 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_12 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨12, by omega⟩ a b == qNum ⟨12, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨12, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨12, by omega⟩ = matAt 12 qMat6 := rfl
  rw [hq]; exact hQ_symm_par_12_raw
def qIdx_12_even : Fin 6 → Fin 35 := fun i => ([⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_12_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0]
def qLZ_12_even_r1 : List ℤ := [-71799504357, 137438953472, 0, 0, 0, 0]
def qLZ_12_even_r2 : List ℤ := [110220456151, 600315699227, 137438953472, 0, 0, 0]
def qLZ_12_even_r3 : List ℤ := [-83452450662, 412574880034, 56076732871, 137438953472, 0, 0]
def qLZ_12_even_r4 : List ℤ := [169109199448, 48822482650, 31810954837, -5993160652, 137438953472, 0]
def qLZ_12_even_r5 : List ℤ := [120163865210, -999252157060, -147346088427, -91752014784, -889258005, 137438953472]
def qLZ_12_even_arr : List (List ℤ) := [qLZ_12_even_r0, qLZ_12_even_r1, qLZ_12_even_r2, qLZ_12_even_r3, qLZ_12_even_r4, qLZ_12_even_r5]
def qDZ_12_even_arr : List ℤ := [1207205, 353550, 303659, 65232, 104781, 159183]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_12_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨12, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 6 => matAt 12 qMat6 (qIdx_12_even i) (qIdx_12_even j))
      (fun i j : Fin 6 => (qLZ_12_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_12_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 6 => qNum ⟨12, by omega⟩ (qIdx_12_even i) (qIdx_12_even j))
      (fun i j : Fin 6 => (qLZ_12_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_12_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨12, by omega⟩ = matAt 12 qMat6 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_12_even := by decide
  have hpar : ∀ i : Fin 6, (qIdx_12_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 6).any (fun i => qIdx_12_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_12_even i == c)))
      then matAt 12 qMat6 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 6).any (fun i => qIdx_12_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_12_even i == c)))
      then qNum ⟨12, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨12, by omega⟩ = matAt 12 qMat6 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_12_even ∨ c ∉ Set.range qIdx_12_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨12, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 6).any (fun i => qIdx_12_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_12_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_12_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_12_odd : Fin 7 → Fin 35 := fun i => ([⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_12_odd_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_12_odd_r1 : List ℤ := [-55142795847, 137438953472, 0, 0, 0, 0, 0]
def qLZ_12_odd_r2 : List ℤ := [33162269430, -169113905897, 137438953472, 0, 0, 0, 0]
def qLZ_12_odd_r3 : List ℤ := [92744753362, -126747494801, 63678798252, 137438953472, 0, 0, 0]
def qLZ_12_odd_r4 : List ℤ := [176662809822, 478930182791, -389227040218, 100780525839, 137438953472, 0, 0]
def qLZ_12_odd_r5 : List ℤ := [-122455388633, -689386910374, 522967533911, -74974848255, -150555077288, 137438953472, 0]
def qLZ_12_odd_r6 : List ℤ := [24828383009, 1456145830896, -1038676211493, 34199292899, 241056529701, -224635512053, 137438953472]
def qLZ_12_odd_arr : List (List ℤ) := [qLZ_12_odd_r0, qLZ_12_odd_r1, qLZ_12_odd_r2, qLZ_12_odd_r3, qLZ_12_odd_r4, qLZ_12_odd_r5, qLZ_12_odd_r6]
def qDZ_12_odd_arr : List ℤ := [14781705, 861507, 58996, 48543, 312689, 26920, 89718]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_12_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨12, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 7 => matAt 12 qMat6 (qIdx_12_odd i) (qIdx_12_odd j))
      (fun i j : Fin 7 => (qLZ_12_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_12_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 7 => qNum ⟨12, by omega⟩ (qIdx_12_odd i) (qIdx_12_odd j))
      (fun i j : Fin 7 => (qLZ_12_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_12_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨12, by omega⟩ = matAt 12 qMat6 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_12_odd := by decide
  have hpar : ∀ i : Fin 7, (qIdx_12_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 7).any (fun i => qIdx_12_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_12_odd i == c)))
      then matAt 12 qMat6 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 7).any (fun i => qIdx_12_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_12_odd i == c)))
      then qNum ⟨12, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨12, by omega⟩ = matAt 12 qMat6 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_12_odd ∨ c ∉ Set.range qIdx_12_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨12, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 7).any (fun i => qIdx_12_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_12_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_12_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_22_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 22 qMat11 a b == matAt 22 qMat11 b a) && (if a.1 % 2 != b.1 % 2 then matAt 22 qMat11 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_22 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨22, by omega⟩ a b == qNum ⟨22, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨22, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨22, by omega⟩ = matAt 22 qMat11 := rfl
  rw [hq]; exact hQ_symm_par_22_raw
def qIdx_22_even : Fin 12 → Fin 35 := fun i => ([⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_22_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_22_even_r1 : List ℤ := [-106542671576, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_22_even_r2 : List ℤ := [-54531600799, 203746585638, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_22_even_r3 : List ℤ := [-78353277187, 54787148953, 26944528150, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_22_even_r4 : List ℤ := [-385077492983, -246528257002, -230637915091, 708434728862, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_22_even_r5 : List ℤ := [-346676281108, -404045393674, -412591981452, 596787353699, 106358223908, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_22_even_r6 : List ℤ := [-1120799051279, -242642362805, -778848058083, 1174817065844, 207515005365, 417126183068, 137438953472, 0, 0, 0, 0, 0]
def qLZ_22_even_r7 : List ℤ := [-1265438022308, -152264232484, -787090421397, 1284618717979, 226298347809, 459489264245, 131605606264, 137438953472, 0, 0, 0, 0]
def qLZ_22_even_r8 : List ℤ := [-1798311305827, -490250169617, -1194229923529, 2123950664952, 374450540690, 614777998001, 140420736121, 127785710133, 137438953472, 0, 0, 0]
def qLZ_22_even_r9 : List ℤ := [-1417707289750, -278334710017, -986184932240, 1441083342672, 254623913881, 535923328200, 155682692892, 140959338743, 13376477389, 137438953472, 0, 0]
def qLZ_22_even_r10 : List ℤ := [-1146834803883, -413312878330, -832657394912, 1397223688499, 246799174301, 398974445327, 87833393650, 79389017780, 23582683169, 17042927627, 137438953472, 0]
def qLZ_22_even_r11 : List ℤ := [66033503230, 127760246626, 137407574620, -99679830308, -18237050276, -37894175300, -9002359132, -7500225545, -135512114, -5190491228, -1118138616, 137438953472]
def qLZ_22_even_arr : List (List ℤ) := [qLZ_22_even_r0, qLZ_22_even_r1, qLZ_22_even_r2, qLZ_22_even_r3, qLZ_22_even_r4, qLZ_22_even_r5, qLZ_22_even_r6, qLZ_22_even_r7, qLZ_22_even_r8, qLZ_22_even_r9, qLZ_22_even_r10, qLZ_22_even_r11]
def qDZ_22_even_arr : List ℤ := [494275, 804948, 888171, 84371, 980922, 121956, 631619, 118570, 135100, 50668, 34927, 15104]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_22_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨22, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 12 => matAt 22 qMat11 (qIdx_22_even i) (qIdx_22_even j))
      (fun i j : Fin 12 => (qLZ_22_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_22_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 12 => qNum ⟨22, by omega⟩ (qIdx_22_even i) (qIdx_22_even j))
      (fun i j : Fin 12 => (qLZ_22_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_22_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨22, by omega⟩ = matAt 22 qMat11 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_22_even := by decide
  have hpar : ∀ i : Fin 12, (qIdx_22_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 12).any (fun i => qIdx_22_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_22_even i == c)))
      then matAt 22 qMat11 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 12).any (fun i => qIdx_22_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_22_even i == c)))
      then qNum ⟨22, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨22, by omega⟩ = matAt 22 qMat11 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_22_even ∨ c ∉ Set.range qIdx_22_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨22, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 12).any (fun i => qIdx_22_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_22_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_22_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_22_odd : Fin 11 → Fin 35 := fun i => ([⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_22_odd_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_22_odd_r1 : List ℤ := [100180272763, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_22_odd_r2 : List ℤ := [-42815325315, -57361614726, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_22_odd_r3 : List ℤ := [-26706213750, 130987151745, 300522057619, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def qLZ_22_odd_r4 : List ℤ := [6778252474, 101381682492, -638980469172, -94052815841, 274877906944, 0, 0, 0, 0, 0, 0]
def qLZ_22_odd_r5 : List ℤ := [2812996049, -29501417864, 1043534130619, 193951885184, -224882408692, 274877906944, 0, 0, 0, 0, 0]
def qLZ_22_odd_r6 : List ℤ := [50437099578, -147398809882, -7264386200992, -1470642085635, 1518889626182, -1120611802758, 274877906944, 0, 0, 0, 0]
def qLZ_22_odd_r7 : List ℤ := [-25869503386, -501422438043, -11794394003393, -2457031072708, 2463466365178, -1842721770465, 441309878733, 274877906944, 0, 0, 0]
def qLZ_22_odd_r8 : List ℤ := [57121425376, -28091411609, 2405437213850, 455842486582, -522562722766, 373478778085, -85124326981, -29103740744, 274877906944, 0, 0]
def qLZ_22_odd_r9 : List ℤ := [7013006919, 159079389151, 750688662758, 194786394008, -146946353174, 124697505526, -32740451980, -26892230647, -21211237698, 274877906944, 0]
def qLZ_22_odd_r10 : List ℤ := [-9099965435, -133890357445, -5718164221851, -1157841728816, 1203136594259, -887368206859, 209842087567, 88530961215, -31042796746, 19002532894, 274877906944]
def qLZ_22_odd_arr : List (List ℤ) := [qLZ_22_odd_r0, qLZ_22_odd_r1, qLZ_22_odd_r2, qLZ_22_odd_r3, qLZ_22_odd_r4, qLZ_22_odd_r5, qLZ_22_odd_r6, qLZ_22_odd_r7, qLZ_22_odd_r8, qLZ_22_odd_r9, qLZ_22_odd_r10]
def qDZ_22_odd_arr : List ℤ := [333750736, 103913268, 502065, 515326, 643343, 749054, 9759645, 1290997, 412438, 109392, 417048]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_22_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨22, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 11 => matAt 22 qMat11 (qIdx_22_odd i) (qIdx_22_odd j))
      (fun i j : Fin 11 => (qLZ_22_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_22_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 11 => qNum ⟨22, by omega⟩ (qIdx_22_odd i) (qIdx_22_odd j))
      (fun i j : Fin 11 => (qLZ_22_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_22_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨22, by omega⟩ = matAt 22 qMat11 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_22_odd := by decide
  have hpar : ∀ i : Fin 11, (qIdx_22_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 11).any (fun i => qIdx_22_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_22_odd i == c)))
      then matAt 22 qMat11 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 11).any (fun i => qIdx_22_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_22_odd i == c)))
      then qNum ⟨22, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨22, by omega⟩ = matAt 22 qMat11 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_22_odd ∨ c ∉ Set.range qIdx_22_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨22, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 11).any (fun i => qIdx_22_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_22_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_22_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_32_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 32 qMat16 a b == matAt 32 qMat16 b a) && (if a.1 % 2 != b.1 % 2 then matAt 32 qMat16 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_32 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨32, by omega⟩ a b == qNum ⟨32, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨32, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨32, by omega⟩ = matAt 32 qMat16 := rfl
  rw [hq]; exact hQ_symm_par_32_raw
def qIdx_32_even : Fin 16 → Fin 35 := fun i => ([⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_32_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_even_r1 : List ℤ := [-59351476835, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_even_r2 : List ℤ := [-109992944675, 60741408170, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_even_r3 : List ℤ := [-140354692228, -11038430600, 60978953088, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_even_r4 : List ℤ := [-104002570569, -50856330584, -5623016598, 48871947650, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_even_r5 : List ℤ := [-87578530454, -41687388125, -139231478152, 15833409006, 176335347473, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_even_r6 : List ℤ := [17751484521, -39319505543, -228068437043, 302236401842, -335416277786, 197537709039, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_even_r7 : List ℤ := [151902473990, 50202313641, -116588188091, 140283542461, -933933332447, 157676573288, 203759858264, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_even_r8 : List ℤ := [243416795054, 160653367481, 5188878506, -187490922900, -696337220455, 37087266935, 92635619561, 114336033786, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_even_r9 : List ℤ := [286840979547, 201370590346, 65246415544, -389898534024, -1010683658321, 31762521489, 126797979440, 227624284028, 143020583374, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_32_even_r10 : List ℤ := [166029930108, 186298630589, 89575887066, -514064500339, -605778381452, 13550437018, 44637882152, 206463504641, 149297397375, 119997951939, 137438953472, 0, 0, 0, 0, 0]
def qLZ_32_even_r11 : List ℤ := [74727170658, 162330269857, 143327094270, -1365277943025, 607971453255, -99553874376, -251581498357, 209880151782, 226840215356, 218191579175, 262459995703, 137438953472, 0, 0, 0, 0]
def qLZ_32_even_r12 : List ℤ := [-45660555034, 114234682864, 111827709613, -399433536139, 979185570584, -144204014005, -254094036866, -135670334474, 21352300204, -24022710639, 39096149997, 28439833303, 137438953472, 0, 0, 0]
def qLZ_32_even_r13 : List ℤ := [-4891990852, 83094101209, -62404386841, -107520628753, 1260960631321, -76238815275, -263536813619, -289484325957, -52108037625, -122809727252, -39036360226, 18482624605, 156652486708, 137438953472, 0, 0]
def qLZ_32_even_r14 : List ℤ := [215243189769, 243949218154, -21369918591, -616742732464, 2830746487397, -324500491829, -662225296851, -620516101708, -78217610721, -243891076610, -70302443558, 56181247564, 349130552543, 271571575287, 137438953472, 0]
def qLZ_32_even_r15 : List ℤ := [-171316054743, -647996918587, -914692962318, -8293791689260, 6657797071833, 359074131515, -1559455534976, 1278470452066, 1104905169721, 1494080722775, 1833893929398, 829457681621, -367050125993, -305957192738, 34769157784, 137438953472]
def qLZ_32_even_arr : List (List ℤ) := [qLZ_32_even_r0, qLZ_32_even_r1, qLZ_32_even_r2, qLZ_32_even_r3, qLZ_32_even_r4, qLZ_32_even_r5, qLZ_32_even_r6, qLZ_32_even_r7, qLZ_32_even_r8, qLZ_32_even_r9, qLZ_32_even_r10, qLZ_32_even_r11, qLZ_32_even_r12, qLZ_32_even_r13, qLZ_32_even_r14, qLZ_32_even_r15]
def qDZ_32_even_arr : List ℤ := [22559479, 41248870, 25183026, 3296407, 512137, 290275, 1818614, 2392770, 239777, 319880, 127944, 564518, 303696, 176653, 407017, 14235567]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_32_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨32, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 16 => matAt 32 qMat16 (qIdx_32_even i) (qIdx_32_even j))
      (fun i j : Fin 16 => (qLZ_32_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_32_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 16 => qNum ⟨32, by omega⟩ (qIdx_32_even i) (qIdx_32_even j))
      (fun i j : Fin 16 => (qLZ_32_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_32_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨32, by omega⟩ = matAt 32 qMat16 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_32_even := by decide
  have hpar : ∀ i : Fin 16, (qIdx_32_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 16).any (fun i => qIdx_32_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_32_even i == c)))
      then matAt 32 qMat16 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 16).any (fun i => qIdx_32_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_32_even i == c)))
      then qNum ⟨32, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨32, by omega⟩ = matAt 32 qMat16 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_32_even ∨ c ∉ Set.range qIdx_32_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨32, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 16).any (fun i => qIdx_32_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_32_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_32_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_32_odd : Fin 17 → Fin 35 := fun i => ([⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_32_odd_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_odd_r1 : List ℤ := [80539352023, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_odd_r2 : List ℤ := [-459183815191, 384094534512, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_odd_r3 : List ℤ := [-499157381806, 22094810719, -31444557928, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_odd_r4 : List ℤ := [160486259928, 66047175583, -25427060836, -98668360184, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_odd_r5 : List ℤ := [600125495131, -167498643927, -67105173433, -1940054801, 1021681118827, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_odd_r6 : List ℤ := [-34419812273, -314269786679, -14096298898, 370580264289, -169029760698, 130170806891, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_odd_r7 : List ℤ := [-355119922780, -112471307733, 47665408038, 138030837914, 164632265665, 43031291009, 3117851735, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_odd_r8 : List ℤ := [-723667323543, -85259055270, 33003628683, -61700334785, 184253783362, -112700692393, -217905754697, 169493193952, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_odd_r9 : List ℤ := [-647992522103, 348224012499, 109727581268, -207754144956, 124251481593, -162907647839, -271539438450, 111744392050, 120520121177, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def qLZ_32_odd_r10 : List ℤ := [-319104093667, 236484603019, 234608831198, 501244357180, -582860032334, 129842895535, 368976091709, -42079072965, -147067539146, -146810841687, 274877906944, 0, 0, 0, 0, 0, 0]
def qLZ_32_odd_r11 : List ℤ := [-24257079643, 42383952221, 95634443875, -217581999734, 408824870075, 10983618333, -125523812220, 105937744724, 50155340519, 71880518743, -23391357004, 274877906944, 0, 0, 0, 0, 0]
def qLZ_32_odd_r12 : List ℤ := [677355890159, -722277045575, -143690702701, 406474024341, 98830843335, 296290123750, 379914225545, -33013115306, -143539221655, -251280111396, 23100255943, 4157086991, 274877906944, 0, 0, 0, 0]
def qLZ_32_odd_r13 : List ℤ := [-75994836447, -195111836141, -219705892967, 44529372913, -210495568197, -108397543647, -76223888209, -59597058238, 42521756855, 18302937963, -65979944775, -56916794754, -8739615286, 274877906944, 0, 0, 0]
def qLZ_32_odd_r14 : List ℤ := [-1645175076182, 1004374584798, -397802062635, -552551251404, -794440713389, -893282741633, -960009037976, -123998959764, 400698273502, 548624381182, -231812919268, -193056827471, -198579912958, 689838678021, 274877906944, 0, 0]
def qLZ_32_odd_r15 : List ℤ := [-1782395668995, 847914499603, -260596831197, -432284874561, -1052636940155, -846131660134, -813236193255, -101148275535, 358292812632, 486122603489, -163271449217, -181460011156, -186800996132, 616837146140, 219863947105, 274877906944, 0]
def qLZ_32_odd_r16 : List ℤ := [-2474420367854, 469238699917, 312207693468, 403194693729, -875193616147, -343645824910, -208238876956, 231390485155, 165581769883, 236869727403, 106227702504, -49544895341, -78655425628, 135443963892, 75175900317, 190569288919, 274877906944]
def qLZ_32_odd_arr : List (List ℤ) := [qLZ_32_odd_r0, qLZ_32_odd_r1, qLZ_32_odd_r2, qLZ_32_odd_r3, qLZ_32_odd_r4, qLZ_32_odd_r5, qLZ_32_odd_r6, qLZ_32_odd_r7, qLZ_32_odd_r8, qLZ_32_odd_r9, qLZ_32_odd_r10, qLZ_32_odd_r11, qLZ_32_odd_r12, qLZ_32_odd_r13, qLZ_32_odd_r14, qLZ_32_odd_r15, qLZ_32_odd_r16]
def qDZ_32_odd_arr : List ℤ := [41209403, 125821901, 172462277, 97588894, 24068396, 9900406, 2032121, 190147, 778919, 357657, 777317, 483943, 691814, 190691, 1144099, 208506, 538498]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_32_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨32, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 17 => matAt 32 qMat16 (qIdx_32_odd i) (qIdx_32_odd j))
      (fun i j : Fin 17 => (qLZ_32_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_32_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 17 => qNum ⟨32, by omega⟩ (qIdx_32_odd i) (qIdx_32_odd j))
      (fun i j : Fin 17 => (qLZ_32_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_32_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨32, by omega⟩ = matAt 32 qMat16 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_32_odd := by decide
  have hpar : ∀ i : Fin 17, (qIdx_32_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 17).any (fun i => qIdx_32_odd i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_32_odd i == c)))
      then matAt 32 qMat16 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 17).any (fun i => qIdx_32_odd i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_32_odd i == c)))
      then qNum ⟨32, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨32, by omega⟩ = matAt 32 qMat16 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_32_odd ∨ c ∉ Set.range qIdx_32_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨32, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 17).any (fun i => qIdx_32_odd i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_32_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_32_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_42_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 42 qMat21 a b == matAt 42 qMat21 b a) && (if a.1 % 2 != b.1 % 2 then matAt 42 qMat21 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_42 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨42, by omega⟩ a b == qNum ⟨42, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨42, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨42, by omega⟩ = matAt 42 qMat21 := rfl
  rw [hq]; exact hQ_symm_par_42_raw
def qIdx_42_even : Fin 16 → Fin 35 := fun i => ([⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_42_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_even_r1 : List ℤ := [37373877224, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_even_r2 : List ℤ := [128658972854, 480589305767, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_even_r3 : List ℤ := [80577502633, 897115302153, 181325771929, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_even_r4 : List ℤ := [41982730328, 449152192083, 151243382137, 23166636776, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_even_r5 : List ℤ := [39732801321, 552429231942, 175555968915, 37394900883, 124670941158, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_even_r6 : List ℤ := [162322386507, 1018721631932, 517891194215, -58113323268, 581339396268, 415485877223, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_even_r7 : List ℤ := [105342251195, 861116058148, 502217329692, -73563468931, 613584285619, 440285455438, 133765463212, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_even_r8 : List ℤ := [-52948897239, 648660234092, 586605118935, -125945837363, 859765442993, 626032241721, 184302109410, 201746767097, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_even_r9 : List ℤ := [-259562261790, 2455717223, 526195923858, -199113226145, 996738265145, 726672608958, 221449057014, 283843751174, 199988878193, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_42_even_r10 : List ℤ := [-429480491231, -338756353690, 416049245552, -179334412559, 929668822849, 693629283231, 193721700067, 298334090263, 263031772141, 135606180080, 137438953472, 0, 0, 0, 0, 0]
def qLZ_42_even_r11 : List ℤ := [-485848847584, -870236771390, 212385171007, -191924820428, 747002386238, 555309521476, 164794440500, 277620886804, 263718872096, 141879882445, 91945947020, 137438953472, 0, 0, 0, 0]
def qLZ_42_even_r12 : List ℤ := [-818211416674, -648627802347, 139662105780, -1614912147, 563355165955, 490850679308, 47787802554, 259583631629, 395695082110, 211312304967, 200204116494, 110608553729, 137438953472, 0, 0, 0]
def qLZ_42_even_r13 : List ℤ := [-191898372139, 676307229549, 5340302205, 224651779388, -213745125908, -88917317476, -126333247384, -58310401280, 74964625576, 35518884959, 85248276113, 7615221272, 86845120638, 137438953472, 0, 0]
def qLZ_42_even_r14 : List ℤ := [43218141450, 1297381861739, -106544800863, 373138735532, -663301882144, -410051209510, -240513655135, -222678192320, -57385864603, -36704415800, 50113368266, -35414162019, 99015534901, 95932360493, 137438953472, 0]
def qLZ_42_even_r15 : List ℤ := [136445820947, 1463787310412, 45880107433, 308975589992, -448796145387, -270573635857, -176844045875, -184317621330, -76752183558, -49996993713, 24696064885, -45164854949, 77600689317, 79419273859, 53954220569, 137438953472]
def qLZ_42_even_arr : List (List ℤ) := [qLZ_42_even_r0, qLZ_42_even_r1, qLZ_42_even_r2, qLZ_42_even_r3, qLZ_42_even_r4, qLZ_42_even_r5, qLZ_42_even_r6, qLZ_42_even_r7, qLZ_42_even_r8, qLZ_42_even_r9, qLZ_42_even_r10, qLZ_42_even_r11, qLZ_42_even_r12, qLZ_42_even_r13, qLZ_42_even_r14, qLZ_42_even_r15]
def qDZ_42_even_arr : List ℤ := [8419686, 665242, 1539498, 1781007, 919647, 193006, 2172687, 258341, 448760, 429008, 305629, 138230, 858094, 364238, 327594, 256178]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_42_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨42, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 16 => matAt 42 qMat21 (qIdx_42_even i) (qIdx_42_even j))
      (fun i j : Fin 16 => (qLZ_42_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_42_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 16 => qNum ⟨42, by omega⟩ (qIdx_42_even i) (qIdx_42_even j))
      (fun i j : Fin 16 => (qLZ_42_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_42_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨42, by omega⟩ = matAt 42 qMat21 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_42_even := by decide
  have hpar : ∀ i : Fin 16, (qIdx_42_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 16).any (fun i => qIdx_42_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_42_even i == c)))
      then matAt 42 qMat21 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 16).any (fun i => qIdx_42_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_42_even i == c)))
      then qNum ⟨42, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨42, by omega⟩ = matAt 42 qMat21 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_42_even ∨ c ∉ Set.range qIdx_42_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨42, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 16).any (fun i => qIdx_42_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_42_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_42_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_42_odd : Fin 15 → Fin 35 := fun i => ([⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_42_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_odd_r1 : List ℤ := [56870962839, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_odd_r2 : List ℤ := [-29661879752, -40397872063, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_odd_r3 : List ℤ := [-66306584619, -393556623677, 40846404558, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_odd_r4 : List ℤ := [-7924751828, 58880587476, -1511701054, -13260152988, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_odd_r5 : List ℤ := [7471484297, 315504880167, -82577720006, -61901761423, 9814000304, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_odd_r6 : List ℤ := [21400081675, 213076865375, -54775627109, -38443715018, 5283965973, 23417742213, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_odd_r7 : List ℤ := [178165299580, -228540789835, -72634861083, 80995631386, -39815668777, -2927873454, 7714321174, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_42_odd_r8 : List ℤ := [77892424025, -563030519127, 93584434824, 128767921198, -31447578661, -57430517255, -25465987001, 27984028079, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_42_odd_r9 : List ℤ := [22517887151, -186488658582, -120592046358, 41211084718, -25019884860, 29927408827, 21109093157, 48620607289, -22032771736, 68719476736, 0, 0, 0, 0, 0]
def qLZ_42_odd_r10 : List ℤ := [37668340308, 92838338043, -70754004686, -11537221616, -6211833955, 21724834803, 13585054319, 17382741273, -18705716085, 10116065060, 68719476736, 0, 0, 0, 0]
def qLZ_42_odd_r11 : List ℤ := [52390130921, -238918990302, 31999940828, 58315047483, -16779256433, -24323043599, -10064603071, 16977308700, 26713314330, 207221635, 12624416268, 68719476736, 0, 0, 0]
def qLZ_42_odd_r12 : List ℤ := [125611317722, -864828300647, 140668552565, 198827784967, -49885751643, -88372184079, -39091058306, 44921016320, 94824583282, -1771111892, -60854697890, 22481860547, 68719476736, 0, 0]
def qLZ_42_odd_r13 : List ℤ := [-51584057985, 183848374062, -59752215281, -47156796249, 11199471778, 31514411280, 15043817946, -5878489570, -31911247029, 8111660271, 51268763960, -9494667000, -4307519615, 68719476736, 0]
def qLZ_42_odd_r14 : List ℤ := [-333334418, 115876668932, 60251613523, -22819916479, 13123594540, -14886408102, -10318512571, -24746556766, 11472239026, -17382515507, -150141376138, 3345349832, -5594055276, -136839779, 68719476736]
def qLZ_42_odd_arr : List (List ℤ) := [qLZ_42_odd_r0, qLZ_42_odd_r1, qLZ_42_odd_r2, qLZ_42_odd_r3, qLZ_42_odd_r4, qLZ_42_odd_r5, qLZ_42_odd_r6, qLZ_42_odd_r7, qLZ_42_odd_r8, qLZ_42_odd_r9, qLZ_42_odd_r10, qLZ_42_odd_r11, qLZ_42_odd_r12, qLZ_42_odd_r13, qLZ_42_odd_r14]
def qDZ_42_odd_arr : List ℤ := [12668538, 1258961, 7624017, 1337990, 68790, 169520, 93803, 475740, 100248, 165998, 3040, 21741, 63606, 119465, 86356]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_42_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨42, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 15 => matAt 42 qMat21 (qIdx_42_odd i) (qIdx_42_odd j))
      (fun i j : Fin 15 => (qLZ_42_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_42_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 15 => qNum ⟨42, by omega⟩ (qIdx_42_odd i) (qIdx_42_odd j))
      (fun i j : Fin 15 => (qLZ_42_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_42_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨42, by omega⟩ = matAt 42 qMat21 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_42_odd := by decide
  have hpar : ∀ i : Fin 15, (qIdx_42_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 15).any (fun i => qIdx_42_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_42_odd i == c)))
      then matAt 42 qMat21 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 15).any (fun i => qIdx_42_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_42_odd i == c)))
      then qNum ⟨42, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨42, by omega⟩ = matAt 42 qMat21 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_42_odd ∨ c ∉ Set.range qIdx_42_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨42, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 15).any (fun i => qIdx_42_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_42_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_42_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_52_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 52 qMat26 a b == matAt 52 qMat26 b a) && (if a.1 % 2 != b.1 % 2 then matAt 52 qMat26 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_52 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨52, by omega⟩ a b == qNum ⟨52, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨52, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨52, by omega⟩ = matAt 52 qMat26 := rfl
  rw [hq]; exact hQ_symm_par_52_raw
def qIdx_52_even : Fin 13 → Fin 35 := fun i => ([⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_52_even_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_52_even_r1 : List ℤ := [9117934384, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_52_even_r2 : List ℤ := [-60262931951, -11620061140, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_52_even_r3 : List ℤ := [-19584804665, -3773968661, 6296208909, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_52_even_r4 : List ℤ := [-62312417431, -12016457255, 20041078567, 13163981839, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_52_even_r5 : List ℤ := [4218863268, 823698619, -1361800675, -890289700, -3131604868, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_52_even_r6 : List ℤ := [-26829836686, -5162456338, 8622537761, 5670592380, 19829343278, -257662431, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_52_even_r7 : List ℤ := [-63210116658, -12177785495, 20325701899, 13360770282, 46725762124, -623636655, 24622820056, 68719476736, 0, 0, 0, 0, 0]
def qLZ_52_even_r8 : List ℤ := [-100160981906, -19313018533, 32216496090, 21160547621, 74074445711, -1000563540, 38934368072, 25750190464, 68719476736, 0, 0, 0, 0]
def qLZ_52_even_r9 : List ℤ := [152410830021, 29391459962, -49022558191, -32200589271, -112723909650, 1523605524, -59234087392, -39170547931, -34485272113, 68719476736, 0, 0, 0]
def qLZ_52_even_r10 : List ℤ := [91971502775, 17730090855, -29577864429, -19433294382, -68012176504, 914346579, -35783887738, -23643294933, -20799236017, 19860288923, 68719476736, 0, 0]
def qLZ_52_even_r11 : List ℤ := [39961089091, 7688102468, -12843174704, -8448144336, -29532186668, 384200183, -15616343503, -10282740613, -9012974942, 8604276737, 5707008113, 68719476736, 0]
def qLZ_52_even_r12 : List ℤ := [-63517051392, -12253875024, 20434304546, 13419840718, 46977674718, -641687294, 24656482196, 16334029715, 14382774183, -13732341131, -9055856078, -2639425634, 68719476736]
def qLZ_52_even_arr : List (List ℤ) := [qLZ_52_even_r0, qLZ_52_even_r1, qLZ_52_even_r2, qLZ_52_even_r3, qLZ_52_even_r4, qLZ_52_even_r5, qLZ_52_even_r6, qLZ_52_even_r7, qLZ_52_even_r8, qLZ_52_even_r9, qLZ_52_even_r10, qLZ_52_even_r11, qLZ_52_even_r12]
def qDZ_52_even_arr : List ℤ := [548111, 65196, 251527, 89294, 76317, 126940, 20559, 62176, 85532, 91363, 43470, 51845, 43516]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_52_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨52, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 13 => matAt 52 qMat26 (qIdx_52_even i) (qIdx_52_even j))
      (fun i j : Fin 13 => (qLZ_52_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_52_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 13 => qNum ⟨52, by omega⟩ (qIdx_52_even i) (qIdx_52_even j))
      (fun i j : Fin 13 => (qLZ_52_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_52_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨52, by omega⟩ = matAt 52 qMat26 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_52_even := by decide
  have hpar : ∀ i : Fin 13, (qIdx_52_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 13).any (fun i => qIdx_52_even i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_52_even i == c)))
      then matAt 52 qMat26 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 13).any (fun i => qIdx_52_even i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_52_even i == c)))
      then qNum ⟨52, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨52, by omega⟩ = matAt 52 qMat26 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_52_even ∨ c ∉ Set.range qIdx_52_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨52, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 13).any (fun i => qIdx_52_even i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_52_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_52_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_52_odd : Fin 13 → Fin 35 := fun i => ([⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_52_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_52_odd_r1 : List ℤ := [-9803641366, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_52_odd_r2 : List ℤ := [38351972921, -72307618040, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_52_odd_r3 : List ℤ := [8117500544, -43996136918, -17599938004, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_52_odd_r4 : List ℤ := [-5864756888, -62842994235, 44100595913, 2682287159, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_52_odd_r5 : List ℤ := [127061807451, -146867993940, 89787827691, 49628087247, -33656470138, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_52_odd_r6 : List ℤ := [-2965760783, 48602534154, -9656395935, -24927186738, -10763878971, 327783700, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_52_odd_r7 : List ℤ := [7084304549, 252105887558, 31096014786, -194483791770, -54009851670, -1030605559, 43213477748, 68719476736, 0, 0, 0, 0, 0]
def qLZ_52_odd_r8 : List ℤ := [63245840014, 305180627765, 36462971501, -221936098099, -101982826467, 22640758935, 59327903193, 83322902494, 68719476736, 0, 0, 0, 0]
def qLZ_52_odd_r9 : List ℤ := [14947142017, -1445276252, 20642689341, -13501012242, -5377861995, 3304377168, 3308206983, 5220162443, 939982123, 68719476736, 0, 0, 0]
def qLZ_52_odd_r10 : List ℤ := [-15174621437, -265712599392, 288192169146, -74405172145, 128047698608, -51560849977, -21845984829, -13279316167, -20821154905, 5489470623, 68719476736, 0, 0]
def qLZ_52_odd_r11 : List ℤ := [11191803914, -272831739261, -352556272848, 490438376075, -19723015602, 58207057721, -68787377891, -118897583706, 3959875340, -9683386426, -49421887120, 68719476736, 0]
def qLZ_52_odd_r12 : List ℤ := [-28999436520, 54842186131, -55462163577, 4616523493, -4224756974, -3897761566, 595418695, -1044946243, 501925599, -1715283031, -3824981149, 2654163742, 68719476736]
def qLZ_52_odd_arr : List (List ℤ) := [qLZ_52_odd_r0, qLZ_52_odd_r1, qLZ_52_odd_r2, qLZ_52_odd_r3, qLZ_52_odd_r4, qLZ_52_odd_r5, qLZ_52_odd_r6, qLZ_52_odd_r7, qLZ_52_odd_r8, qLZ_52_odd_r9, qLZ_52_odd_r10, qLZ_52_odd_r11, qLZ_52_odd_r12]
def qDZ_52_odd_arr : List ℤ := [16307465, 4385365, 9932947, 43962, 54752, 118427, 48432, 213236, 181388, 35496, 348759, 168951, 7299]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_52_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨52, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 13 => matAt 52 qMat26 (qIdx_52_odd i) (qIdx_52_odd j))
      (fun i j : Fin 13 => (qLZ_52_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_52_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 13 => qNum ⟨52, by omega⟩ (qIdx_52_odd i) (qIdx_52_odd j))
      (fun i j : Fin 13 => (qLZ_52_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_52_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨52, by omega⟩ = matAt 52 qMat26 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_52_odd := by decide
  have hpar : ∀ i : Fin 13, (qIdx_52_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 13).any (fun i => qIdx_52_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_52_odd i == c)))
      then matAt 52 qMat26 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 13).any (fun i => qIdx_52_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_52_odd i == c)))
      then qNum ⟨52, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨52, by omega⟩ = matAt 52 qMat26 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_52_odd ∨ c ∉ Set.range qIdx_52_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨52, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 13).any (fun i => qIdx_52_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_52_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_52_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_62_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 62 qMat31 a b == matAt 62 qMat31 b a) && (if a.1 % 2 != b.1 % 2 then matAt 62 qMat31 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_62 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨62, by omega⟩ a b == qNum ⟨62, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨62, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨62, by omega⟩ = matAt 62 qMat31 := rfl
  rw [hq]; exact hQ_symm_par_62_raw
def qIdx_62_even : Fin 11 → Fin 35 := fun i => ([⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_62_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_62_even_r1 : List ℤ := [-1036175, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_62_even_r2 : List ℤ := [154862, -61129, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_62_even_r3 : List ℤ := [1376454, -1013548, 188157, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_62_even_r4 : List ℤ := [1075786, 191711, 1723852, 1988068, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_62_even_r5 : List ℤ := [-3717683, 3926325, 1306795, -4172828, -6545245, 137438953472, 0, 0, 0, 0, 0]
def qLZ_62_even_r6 : List ℤ := [-2005919, 2515136, -439011, -2177869, -2529712, 3586031, 137438953472, 0, 0, 0, 0]
def qLZ_62_even_r7 : List ℤ := [129546, -255579, 1716214, 358861, 793135, -754172, -2172401, 137438953472, 0, 0, 0]
def qLZ_62_even_r8 : List ℤ := [840469, -467857, 545378, 1268194, 3375594, -3371565, -3352136, -154814, 137438953472, 0, 0]
def qLZ_62_even_r9 : List ℤ := [656823, -2330848, -857435, -1026695, -1252230, 1041254, -805783, -1145439, -167536, 137438953472, 0]
def qLZ_62_even_r10 : List ℤ := [622568, -2363890, 1856509, 2051525, -309729, -3197107, -5427257, 1283869, -1140047, -2055085, 137438953472]
def qLZ_62_even_arr : List (List ℤ) := [qLZ_62_even_r0, qLZ_62_even_r1, qLZ_62_even_r2, qLZ_62_even_r3, qLZ_62_even_r4, qLZ_62_even_r5, qLZ_62_even_r6, qLZ_62_even_r7, qLZ_62_even_r8, qLZ_62_even_r9, qLZ_62_even_r10]
def qDZ_62_even_arr : List ℤ := [490223, 164075, 252180, 536685, 226338, 442707, 124029, 181462, 245344, 425077, 507425]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_62_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨62, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 11 => matAt 62 qMat31 (qIdx_62_even i) (qIdx_62_even j))
      (fun i j : Fin 11 => (qLZ_62_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_62_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 11 => qNum ⟨62, by omega⟩ (qIdx_62_even i) (qIdx_62_even j))
      (fun i j : Fin 11 => (qLZ_62_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_62_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨62, by omega⟩ = matAt 62 qMat31 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_62_even := by decide
  have hpar : ∀ i : Fin 11, (qIdx_62_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 11).any (fun i => qIdx_62_even i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_62_even i == c)))
      then matAt 62 qMat31 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 11).any (fun i => qIdx_62_even i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_62_even i == c)))
      then qNum ⟨62, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨62, by omega⟩ = matAt 62 qMat31 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_62_even ∨ c ∉ Set.range qIdx_62_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨62, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 11).any (fun i => qIdx_62_even i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_62_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_62_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_62_odd : Fin 10 → Fin 35 := fun i => ([⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_62_odd_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_62_odd_r1 : List ℤ := [23006053680, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_62_odd_r2 : List ℤ := [-88232641936, -75399828198, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_62_odd_r3 : List ℤ := [237366255974, 202835794250, -268814743179, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_62_odd_r4 : List ℤ := [143708190397, 122807286295, -162756322089, 70258272283, 137438953472, 0, 0, 0, 0, 0]
def qLZ_62_odd_r5 : List ℤ := [-609035050715, -520439554307, 689721712286, -297785362370, -150766885554, 137438953472, 0, 0, 0, 0]
def qLZ_62_odd_r6 : List ℤ := [58102872803, 49652663712, -65802458921, 28408747106, 14389313316, -6521725609, 137438953472, 0, 0, 0]
def qLZ_62_odd_r7 : List ℤ := [654241951293, 559074301378, -740914715947, 319912694765, 161966789201, -73441868300, 10716639791, 137438953472, 0, 0]
def qLZ_62_odd_r8 : List ℤ := [294385166680, 251565527368, -333407202386, 143885459775, 72897363517, -33027469200, 4815666468, 38030728895, 137438953472, 0]
def qLZ_62_odd_r9 : List ℤ := [-26121966320, -22323210157, 29581698610, -12776263437, -6465293526, 2933389581, -427728459, -3384792958, -433154192, 137438953472]
def qLZ_62_odd_arr : List (List ℤ) := [qLZ_62_odd_r0, qLZ_62_odd_r1, qLZ_62_odd_r2, qLZ_62_odd_r3, qLZ_62_odd_r4, qLZ_62_odd_r5, qLZ_62_odd_r6, qLZ_62_odd_r7, qLZ_62_odd_r8, qLZ_62_odd_r9]
def qDZ_62_odd_arr : List ℤ := [707294, 170796, 423543, 720672, 134060, 928856, 305240, 432173, 576552, 106885]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_62_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨62, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 10 => matAt 62 qMat31 (qIdx_62_odd i) (qIdx_62_odd j))
      (fun i j : Fin 10 => (qLZ_62_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_62_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 10 => qNum ⟨62, by omega⟩ (qIdx_62_odd i) (qIdx_62_odd j))
      (fun i j : Fin 10 => (qLZ_62_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_62_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨62, by omega⟩ = matAt 62 qMat31 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_62_odd := by decide
  have hpar : ∀ i : Fin 10, (qIdx_62_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 10).any (fun i => qIdx_62_odd i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_62_odd i == c)))
      then matAt 62 qMat31 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 10).any (fun i => qIdx_62_odd i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_62_odd i == c)))
      then qNum ⟨62, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨62, by omega⟩ = matAt 62 qMat31 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_62_odd ∨ c ∉ Set.range qIdx_62_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨62, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 10).any (fun i => qIdx_62_odd i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_62_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_62_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_72_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 72 qMat36 a b == matAt 72 qMat36 b a) && (if a.1 % 2 != b.1 % 2 then matAt 72 qMat36 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_72 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨72, by omega⟩ a b == qNum ⟨72, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨72, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨72, by omega⟩ = matAt 72 qMat36 := rfl
  rw [hq]; exact hQ_symm_par_72_raw
def qIdx_72_even : Fin 8 → Fin 35 := fun i => ([⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_72_even_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_72_even_r1 : List ℤ := [-939932, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_72_even_r2 : List ℤ := [951353, -355481, 68719476736, 0, 0, 0, 0, 0]
def qLZ_72_even_r3 : List ℤ := [-201314, -20737, -967441, 68719476736, 0, 0, 0, 0]
def qLZ_72_even_r4 : List ℤ := [-392770, 359101, -1791746, 3047, 68719476736, 0, 0, 0]
def qLZ_72_even_r5 : List ℤ := [-472390, 305371, -158260, 105304, -819026, 68719476736, 0, 0]
def qLZ_72_even_r6 : List ℤ := [343586, -53082, -413453, 597149, -926699, 32909, 68719476736, 0]
def qLZ_72_even_r7 : List ℤ := [336691, 140664, 835033, -922035, 618363, 112445, -881230, 68719476736]
def qLZ_72_even_arr : List (List ℤ) := [qLZ_72_even_r0, qLZ_72_even_r1, qLZ_72_even_r2, qLZ_72_even_r3, qLZ_72_even_r4, qLZ_72_even_r5, qLZ_72_even_r6, qLZ_72_even_r7]
def qDZ_72_even_arr : List ℤ := [87661, 292414, 66088, 109465, 180737, 310038, 149369, 259017]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_72_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨72, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 8 => matAt 72 qMat36 (qIdx_72_even i) (qIdx_72_even j))
      (fun i j : Fin 8 => (qLZ_72_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_72_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 8 => qNum ⟨72, by omega⟩ (qIdx_72_even i) (qIdx_72_even j))
      (fun i j : Fin 8 => (qLZ_72_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_72_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨72, by omega⟩ = matAt 72 qMat36 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_72_even := by decide
  have hpar : ∀ i : Fin 8, (qIdx_72_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 8).any (fun i => qIdx_72_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_72_even i == c)))
      then matAt 72 qMat36 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 8).any (fun i => qIdx_72_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_72_even i == c)))
      then qNum ⟨72, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨72, by omega⟩ = matAt 72 qMat36 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_72_even ∨ c ∉ Set.range qIdx_72_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨72, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 8).any (fun i => qIdx_72_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_72_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_72_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_72_odd : Fin 8 → Fin 35 := fun i => ([⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_72_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_72_odd_r1 : List ℤ := [22427423, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_72_odd_r2 : List ℤ := [-22977247, -35672106, 68719476736, 0, 0, 0, 0, 0]
def qLZ_72_odd_r3 : List ℤ := [1960291, -13422603, 3925092, 68719476736, 0, 0, 0, 0]
def qLZ_72_odd_r4 : List ℤ := [-3130788, 1353249, 462231, -1487168, 68719476736, 0, 0, 0]
def qLZ_72_odd_r5 : List ℤ := [-10078788, 27014107, -4868087, -10189588, 3093190, 68719476736, 0, 0]
def qLZ_72_odd_r6 : List ℤ := [-121949431, -114145158, 44178325, 4802435, 2477809, 7432909, 68719476736, 0]
def qLZ_72_odd_r7 : List ℤ := [12759585, 7255008, -5440289, -316928, -1048771, -4244879, -87343115, 68719476736]
def qLZ_72_odd_arr : List (List ℤ) := [qLZ_72_odd_r0, qLZ_72_odd_r1, qLZ_72_odd_r2, qLZ_72_odd_r3, qLZ_72_odd_r4, qLZ_72_odd_r5, qLZ_72_odd_r6, qLZ_72_odd_r7]
def qDZ_72_odd_arr : List ℤ := [205626, 114312, 258011, 164852, 113246, 79245, 66989, 116997]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_72_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨72, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 8 => matAt 72 qMat36 (qIdx_72_odd i) (qIdx_72_odd j))
      (fun i j : Fin 8 => (qLZ_72_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_72_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 8 => qNum ⟨72, by omega⟩ (qIdx_72_odd i) (qIdx_72_odd j))
      (fun i j : Fin 8 => (qLZ_72_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_72_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨72, by omega⟩ = matAt 72 qMat36 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_72_odd := by decide
  have hpar : ∀ i : Fin 8, (qIdx_72_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 8).any (fun i => qIdx_72_odd i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_72_odd i == c)))
      then matAt 72 qMat36 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 8).any (fun i => qIdx_72_odd i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_72_odd i == c)))
      then qNum ⟨72, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨72, by omega⟩ = matAt 72 qMat36 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_72_odd ∨ c ∉ Set.range qIdx_72_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨72, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 8).any (fun i => qIdx_72_odd i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_72_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_72_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_82_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 82 qMat41 a b == matAt 82 qMat41 b a) && (if a.1 % 2 != b.1 % 2 then matAt 82 qMat41 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_82 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨82, by omega⟩ a b == qNum ⟨82, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨82, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨82, by omega⟩ = matAt 82 qMat41 := rfl
  rw [hq]; exact hQ_symm_par_82_raw
def qIdx_82_even : Fin 6 → Fin 35 := fun i => ([⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_82_even_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0]
def qLZ_82_even_r1 : List ℤ := [-2505163, 68719476736, 0, 0, 0, 0]
def qLZ_82_even_r2 : List ℤ := [2850542, -1168371, 68719476736, 0, 0, 0]
def qLZ_82_even_r3 : List ℤ := [-2346941, 892818, -1091977, 68719476736, 0, 0]
def qLZ_82_even_r4 : List ℤ := [-3974546, 1050249, -1265788, 840269, 68719476736, 0]
def qLZ_82_even_r5 : List ℤ := [-97158, 502445, -426014, 122317, 592744, 68719476736]
def qLZ_82_even_arr : List (List ℤ) := [qLZ_82_even_r0, qLZ_82_even_r1, qLZ_82_even_r2, qLZ_82_even_r3, qLZ_82_even_r4, qLZ_82_even_r5]
def qDZ_82_even_arr : List ℤ := [79809, 358516, 268970, 362065, 184584, 381223]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_82_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨82, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 6 => matAt 82 qMat41 (qIdx_82_even i) (qIdx_82_even j))
      (fun i j : Fin 6 => (qLZ_82_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_82_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 6 => qNum ⟨82, by omega⟩ (qIdx_82_even i) (qIdx_82_even j))
      (fun i j : Fin 6 => (qLZ_82_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_82_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨82, by omega⟩ = matAt 82 qMat41 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_82_even := by decide
  have hpar : ∀ i : Fin 6, (qIdx_82_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 6).any (fun i => qIdx_82_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_82_even i == c)))
      then matAt 82 qMat41 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 6).any (fun i => qIdx_82_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_82_even i == c)))
      then qNum ⟨82, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨82, by omega⟩ = matAt 82 qMat41 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_82_even ∨ c ∉ Set.range qIdx_82_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨82, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 6).any (fun i => qIdx_82_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_82_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_82_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_82_odd : Fin 5 → Fin 35 := fun i => ([⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_82_odd_r0 : List ℤ := [34359738368, 0, 0, 0, 0]
def qLZ_82_odd_r1 : List ℤ := [153487, 34359738368, 0, 0, 0]
def qLZ_82_odd_r2 : List ℤ := [-6756975, -156937, 34359738368, 0, 0]
def qLZ_82_odd_r3 : List ℤ := [4820530, -381441, -4491839, 34359738368, 0]
def qLZ_82_odd_r4 : List ℤ := [-1531732, -874037, 4045710, -3840372, 34359738368]
def qLZ_82_odd_arr : List (List ℤ) := [qLZ_82_odd_r0, qLZ_82_odd_r1, qLZ_82_odd_r2, qLZ_82_odd_r3, qLZ_82_odd_r4]
def qDZ_82_odd_arr : List ℤ := [34244, 33590, 104593, 80675, 159606]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_82_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨82, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 5 => matAt 82 qMat41 (qIdx_82_odd i) (qIdx_82_odd j))
      (fun i j : Fin 5 => (qLZ_82_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_82_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 5 => qNum ⟨82, by omega⟩ (qIdx_82_odd i) (qIdx_82_odd j))
      (fun i j : Fin 5 => (qLZ_82_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_82_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨82, by omega⟩ = matAt 82 qMat41 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_82_odd := by decide
  have hpar : ∀ i : Fin 5, (qIdx_82_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 5).any (fun i => qIdx_82_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_82_odd i == c)))
      then matAt 82 qMat41 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 5).any (fun i => qIdx_82_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_82_odd i == c)))
      then qNum ⟨82, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨82, by omega⟩ = matAt 82 qMat41 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_82_odd ∨ c ∉ Set.range qIdx_82_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨82, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 5).any (fun i => qIdx_82_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_82_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_82_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_92_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 92 qMat46 a b == matAt 92 qMat46 b a) && (if a.1 % 2 != b.1 % 2 then matAt 92 qMat46 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_92 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨92, by omega⟩ a b == qNum ⟨92, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨92, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨92, by omega⟩ = matAt 92 qMat46 := rfl
  rw [hq]; exact hQ_symm_par_92_raw
def qIdx_92_even : Fin 3 → Fin 35 := fun i => ([⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_92_even_r0 : List ℤ := [8589934592, 0, 0]
def qLZ_92_even_r1 : List ℤ := [-105027, 8589934592, 0]
def qLZ_92_even_r2 : List ℤ := [146696, -66646, 8589934592]
def qLZ_92_even_arr : List (List ℤ) := [qLZ_92_even_r0, qLZ_92_even_r1, qLZ_92_even_r2]
def qDZ_92_even_arr : List ℤ := [32324, 18732, 27806]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_92_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨92, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 3 => matAt 92 qMat46 (qIdx_92_even i) (qIdx_92_even j))
      (fun i j : Fin 3 => (qLZ_92_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_92_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 3 => qNum ⟨92, by omega⟩ (qIdx_92_even i) (qIdx_92_even j))
      (fun i j : Fin 3 => (qLZ_92_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_92_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨92, by omega⟩ = matAt 92 qMat46 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_92_even := by decide
  have hpar : ∀ i : Fin 3, (qIdx_92_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 3).any (fun i => qIdx_92_even i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_92_even i == c)))
      then matAt 92 qMat46 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 3).any (fun i => qIdx_92_even i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_92_even i == c)))
      then qNum ⟨92, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨92, by omega⟩ = matAt 92 qMat46 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_92_even ∨ c ∉ Set.range qIdx_92_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨92, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 3).any (fun i => qIdx_92_even i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_92_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_92_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_92_odd : Fin 3 → Fin 35 := fun i => ([⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_92_odd_r0 : List ℤ := [17179869184, 0, 0]
def qLZ_92_odd_r1 : List ℤ := [-4671, 17179869184, 0]
def qLZ_92_odd_r2 : List ℤ := [-109997, -750067, 17179869184]
def qLZ_92_odd_arr : List (List ℤ) := [qLZ_92_odd_r0, qLZ_92_odd_r1, qLZ_92_odd_r2]
def qDZ_92_odd_arr : List ℤ := [98821, 39719, 31425]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_92_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨92, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 3 => matAt 92 qMat46 (qIdx_92_odd i) (qIdx_92_odd j))
      (fun i j : Fin 3 => (qLZ_92_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_92_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 3 => qNum ⟨92, by omega⟩ (qIdx_92_odd i) (qIdx_92_odd j))
      (fun i j : Fin 3 => (qLZ_92_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_92_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨92, by omega⟩ = matAt 92 qMat46 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_92_odd := by decide
  have hpar : ∀ i : Fin 3, (qIdx_92_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 3).any (fun i => qIdx_92_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_92_odd i == c)))
      then matAt 92 qMat46 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 3).any (fun i => qIdx_92_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_92_odd i == c)))
      then qNum ⟨92, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨92, by omega⟩ = matAt 92 qMat46 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_92_odd ∨ c ∉ Set.range qIdx_92_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨92, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 3).any (fun i => qIdx_92_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_92_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_92_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_102_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 102 qMat51 a b == matAt 102 qMat51 b a) && (if a.1 % 2 != b.1 % 2 then matAt 102 qMat51 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_102 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨102, by omega⟩ a b == qNum ⟨102, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨102, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨102, by omega⟩ = matAt 102 qMat51 := rfl
  rw [hq]; exact hQ_symm_par_102_raw
def qIdx_102_even : Fin 1 → Fin 35 := fun i => ([⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_102_even_r0 : List ℤ := [4294967296]
def qLZ_102_even_arr : List (List ℤ) := [qLZ_102_even_r0]
def qDZ_102_even_arr : List ℤ := [8276]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_102_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨102, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 1 => matAt 102 qMat51 (qIdx_102_even i) (qIdx_102_even j))
      (fun i j : Fin 1 => (qLZ_102_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_102_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 1 => qNum ⟨102, by omega⟩ (qIdx_102_even i) (qIdx_102_even j))
      (fun i j : Fin 1 => (qLZ_102_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_102_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨102, by omega⟩ = matAt 102 qMat51 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_102_even := by decide
  have hpar : ∀ i : Fin 1, (qIdx_102_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 1).any (fun i => qIdx_102_even i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_102_even i == c)))
      then matAt 102 qMat51 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 1).any (fun i => qIdx_102_even i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_102_even i == c)))
      then qNum ⟨102, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨102, by omega⟩ = matAt 102 qMat51 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_102_even ∨ c ∉ Set.range qIdx_102_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨102, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 1).any (fun i => qIdx_102_even i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_102_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_102_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

end PIQEC.Lower.N34
