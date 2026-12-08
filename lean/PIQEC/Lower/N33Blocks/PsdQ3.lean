import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_7_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 7 qMat3 a b == matAt 7 qMat3 b a) && (if a.1 % 2 != b.1 % 2 then matAt 7 qMat3 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_7 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨7, by omega⟩ a b == qNum ⟨7, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨7, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨7, by omega⟩ = matAt 7 qMat3 := rfl
  rw [hq]; exact hQ_symm_par_7_raw
def qIdx_7_even : Fin 4 → Fin 34 := fun i => ([⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_7_even_r0 : List ℤ := [8589934592, 0, 0, 0]
def qLZ_7_even_r1 : List ℤ := [-4977569406, 8589934592, 0, 0]
def qLZ_7_even_r2 : List ℤ := [7401671418, -8334731674, 8589934592, 0]
def qLZ_7_even_r3 : List ℤ := [8232097067, -9256234176, 1078539038, 8589934592]
def qLZ_7_even_arr : List (List ℤ) := [qLZ_7_even_r0, qLZ_7_even_r1, qLZ_7_even_r2, qLZ_7_even_r3]
def qDZ_7_even_arr : List ℤ := [5624418, 7661, 33899, 29693]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_7_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨7, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 4 => matAt 7 qMat3 (qIdx_7_even i) (qIdx_7_even j))
      (fun i j : Fin 4 => (qLZ_7_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_7_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 4 => qNum ⟨7, by omega⟩ (qIdx_7_even i) (qIdx_7_even j))
      (fun i j : Fin 4 => (qLZ_7_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_7_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨7, by omega⟩ = matAt 7 qMat3 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_7_even := by decide
  have hpar : ∀ i : Fin 4, (qIdx_7_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 4).any (fun i => qIdx_7_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_7_even i == c)))
      then matAt 7 qMat3 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 4).any (fun i => qIdx_7_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_7_even i == c)))
      then qNum ⟨7, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨7, by omega⟩ = matAt 7 qMat3 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_7_even ∨ c ∉ Set.range qIdx_7_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨7, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 4).any (fun i => qIdx_7_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_7_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_7_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_7_odd : Fin 4 → Fin 34 := fun i => ([⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_7_odd_r0 : List ℤ := [8589934592, 0, 0, 0]
def qLZ_7_odd_r1 : List ℤ := [4445057254, 8589934592, 0, 0]
def qLZ_7_odd_r2 : List ℤ := [16199184194, 1780030905, 8589934592, 0]
def qLZ_7_odd_r3 : List ℤ := [-4600048390, -508959460, -1769814796, 8589934592]
def qLZ_7_odd_arr : List (List ℤ) := [qLZ_7_odd_r0, qLZ_7_odd_r1, qLZ_7_odd_r2, qLZ_7_odd_r3]
def qDZ_7_odd_arr : List ℤ := [281374, 18199, 17786, 37201]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_7_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨7, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 4 => matAt 7 qMat3 (qIdx_7_odd i) (qIdx_7_odd j))
      (fun i j : Fin 4 => (qLZ_7_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_7_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 4 => qNum ⟨7, by omega⟩ (qIdx_7_odd i) (qIdx_7_odd j))
      (fun i j : Fin 4 => (qLZ_7_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_7_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨7, by omega⟩ = matAt 7 qMat3 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_7_odd := by decide
  have hpar : ∀ i : Fin 4, (qIdx_7_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 4).any (fun i => qIdx_7_odd i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_7_odd i == c)))
      then matAt 7 qMat3 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 4).any (fun i => qIdx_7_odd i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_7_odd i == c)))
      then qNum ⟨7, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨7, by omega⟩ = matAt 7 qMat3 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_7_odd ∨ c ∉ Set.range qIdx_7_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨7, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 4).any (fun i => qIdx_7_odd i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_7_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_7_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_17_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 17 qMat8 a b == matAt 17 qMat8 b a) && (if a.1 % 2 != b.1 % 2 then matAt 17 qMat8 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_17 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨17, by omega⟩ a b == qNum ⟨17, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨17, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨17, by omega⟩ = matAt 17 qMat8 := rfl
  rw [hq]; exact hQ_symm_par_17_raw
def qIdx_17_even : Fin 9 → Fin 34 := fun i => ([⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_17_even_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_17_even_r1 : List ℤ := [23016979103, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_17_even_r2 : List ℤ := [-11480305667, -5767573548, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_17_even_r3 : List ℤ := [-6498275445, -3844264170, 7653609773, 17179869184, 0, 0, 0, 0, 0]
def qLZ_17_even_r4 : List ℤ := [5355300670, 13771755595, -3360278631, -20412103987, 17179869184, 0, 0, 0, 0]
def qLZ_17_even_r5 : List ℤ := [12986304205, 30404538776, -24985135455, -123205915301, 71146456957, 17179869184, 0, 0, 0]
def qLZ_17_even_r6 : List ℤ := [8727214626, 53349193400, -32662815060, -131735704862, 84680196079, 12551297550, 17179869184, 0, 0]
def qLZ_17_even_r7 : List ℤ := [24178471768, -35946681784, -15411232749, -116483154181, 37376405178, 31792671726, -35667382612, 17179869184, 0]
def qLZ_17_even_r8 : List ℤ := [-30125095449, 76197156898, 6515046837, 47622183412, 18263612254, -28007936169, 50294387249, -18818406263, 17179869184]
def qLZ_17_even_arr : List (List ℤ) := [qLZ_17_even_r0, qLZ_17_even_r1, qLZ_17_even_r2, qLZ_17_even_r3, qLZ_17_even_r4, qLZ_17_even_r5, qLZ_17_even_r6, qLZ_17_even_r7, qLZ_17_even_r8]
def qDZ_17_even_arr : List ℤ := [5213028, 3538176, 7509885, 148504, 354939, 2038540, 364788, 993383, 384235]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_17_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨17, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 9 => matAt 17 qMat8 (qIdx_17_even i) (qIdx_17_even j))
      (fun i j : Fin 9 => (qLZ_17_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_17_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 9 => qNum ⟨17, by omega⟩ (qIdx_17_even i) (qIdx_17_even j))
      (fun i j : Fin 9 => (qLZ_17_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_17_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨17, by omega⟩ = matAt 17 qMat8 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_17_even := by decide
  have hpar : ∀ i : Fin 9, (qIdx_17_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 9).any (fun i => qIdx_17_even i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_17_even i == c)))
      then matAt 17 qMat8 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 9).any (fun i => qIdx_17_even i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_17_even i == c)))
      then qNum ⟨17, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨17, by omega⟩ = matAt 17 qMat8 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_17_even ∨ c ∉ Set.range qIdx_17_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨17, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 9).any (fun i => qIdx_17_even i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_17_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_17_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_17_odd : Fin 9 → Fin 34 := fun i => ([⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_17_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_17_odd_r1 : List ℤ := [-62758923105, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_17_odd_r2 : List ℤ := [-34928338415, 11418448396, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_17_odd_r3 : List ℤ := [-32402299480, 19486711900, -5869528334, 17179869184, 0, 0, 0, 0, 0]
def qLZ_17_odd_r4 : List ℤ := [66325875061, -11293228279, -2371249956, 6222362829, 17179869184, 0, 0, 0, 0]
def qLZ_17_odd_r5 : List ℤ := [-11819231256, -5806764404, -27626295207, -2745578695, -15897903757, 17179869184, 0, 0, 0]
def qLZ_17_odd_r6 : List ℤ := [-11877865484, -8514273076, 23678680346, -21430785575, -8564025312, -6930932732, 17179869184, 0, 0]
def qLZ_17_odd_r7 : List ℤ := [-47982040379, 15376564808, 75734275431, -17279464276, 10633160110, -27713213223, 18001593163, 17179869184, 0]
def qLZ_17_odd_r8 : List ℤ := [-65085039804, 22755207439, -5617190006, 11114537446, -4898983760, 2024960965, -7350325282, 18637473, 17179869184]
def qLZ_17_odd_arr : List (List ℤ) := [qLZ_17_odd_r0, qLZ_17_odd_r1, qLZ_17_odd_r2, qLZ_17_odd_r3, qLZ_17_odd_r4, qLZ_17_odd_r5, qLZ_17_odd_r6, qLZ_17_odd_r7, qLZ_17_odd_r8]
def qDZ_17_odd_arr : List ℤ := [120267, 822400, 324237, 5749877, 143978, 354469, 223416, 405120, 133244]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_17_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨17, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 9 => matAt 17 qMat8 (qIdx_17_odd i) (qIdx_17_odd j))
      (fun i j : Fin 9 => (qLZ_17_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_17_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 9 => qNum ⟨17, by omega⟩ (qIdx_17_odd i) (qIdx_17_odd j))
      (fun i j : Fin 9 => (qLZ_17_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_17_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨17, by omega⟩ = matAt 17 qMat8 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_17_odd := by decide
  have hpar : ∀ i : Fin 9, (qIdx_17_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 9).any (fun i => qIdx_17_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_17_odd i == c)))
      then matAt 17 qMat8 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 9).any (fun i => qIdx_17_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_17_odd i == c)))
      then qNum ⟨17, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨17, by omega⟩ = matAt 17 qMat8 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_17_odd ∨ c ∉ Set.range qIdx_17_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨17, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 9).any (fun i => qIdx_17_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_17_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_17_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_27_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 27 qMat13 a b == matAt 27 qMat13 b a) && (if a.1 % 2 != b.1 % 2 then matAt 27 qMat13 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_27 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨27, by omega⟩ a b == qNum ⟨27, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨27, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨27, by omega⟩ = matAt 27 qMat13 := rfl
  rw [hq]; exact hQ_symm_par_27_raw
def qIdx_27_even : Fin 14 → Fin 34 := fun i => ([⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_27_even_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_27_even_r1 : List ℤ := [9459656862, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_27_even_r2 : List ℤ := [2162103352, 17978544617, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_27_even_r3 : List ℤ := [-2446214123, 11102586341, 17973638325, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_27_even_r4 : List ℤ := [-3535052207, 1534245411, -4930798853, 8106696959, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_27_even_r5 : List ℤ := [7786600167, 784464060, -4866225103, -28272936082, -7949215600, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_27_even_r6 : List ℤ := [2778037389, 9892780961, -6245146375, 2943550739, -6426216586, 9314921598, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_27_even_r7 : List ℤ := [-2199189609, -26627704266, 1301099784, 2211125430, 21843406476, -17142376030, -24957729831, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_27_even_r8 : List ℤ := [-10967787005, -5342452537, -8834793451, 29908261351, 71114297993, -12057203366, -22540649851, 25081806741, 17179869184, 0, 0, 0, 0, 0]
def qLZ_27_even_r9 : List ℤ := [3521424642, 13211139185, 20588331837, -18355159425, -88133294130, 8738714398, 31429262293, -33525750941, -20315139036, 17179869184, 0, 0, 0, 0]
def qLZ_27_even_r10 : List ℤ := [-14880007564, 7377725597, 26774210613, 28247021444, -19287161415, -11914862103, 7149759879, -8775522603, -6263209550, 7727156527, 17179869184, 0, 0, 0]
def qLZ_27_even_r11 : List ℤ := [-9992853784, -6249842896, 3733382476, 15227169802, 40954889154, -9486900619, -19605261767, 17327422702, 8191739389, -5059771392, 2733822503, 17179869184, 0, 0]
def qLZ_27_even_r12 : List ℤ := [23071234375, -48241988236, -67249022155, -45764665082, 7195037872, 7627406042, -5332684012, 5811850339, 1709668319, -6716409232, -16187838459, -21773216695, 17179869184, 0]
def qLZ_27_even_r13 : List ℤ := [-22790060929, 49591676978, 67099270321, 74926862426, -2292446278, -25068210356, 8299034097, -7952003053, -2592234614, 9055349698, 18958482397, 13792616656, -9372533696, 17179869184]
def qLZ_27_even_arr : List (List ℤ) := [qLZ_27_even_r0, qLZ_27_even_r1, qLZ_27_even_r2, qLZ_27_even_r3, qLZ_27_even_r4, qLZ_27_even_r5, qLZ_27_even_r6, qLZ_27_even_r7, qLZ_27_even_r8, qLZ_27_even_r9, qLZ_27_even_r10, qLZ_27_even_r11, qLZ_27_even_r12, qLZ_27_even_r13]
def qDZ_27_even_arr : List ℤ := [7085123, 10162435, 14628374, 2429543, 1357043, 2183793, 1876249, 1205508, 4203297, 537544, 341163, 84765, 745776, 587363]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_27_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨27, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 14 => matAt 27 qMat13 (qIdx_27_even i) (qIdx_27_even j))
      (fun i j : Fin 14 => (qLZ_27_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_27_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 14 => qNum ⟨27, by omega⟩ (qIdx_27_even i) (qIdx_27_even j))
      (fun i j : Fin 14 => (qLZ_27_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_27_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨27, by omega⟩ = matAt 27 qMat13 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_27_even := by decide
  have hpar : ∀ i : Fin 14, (qIdx_27_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 14).any (fun i => qIdx_27_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_27_even i == c)))
      then matAt 27 qMat13 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 14).any (fun i => qIdx_27_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_27_even i == c)))
      then qNum ⟨27, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨27, by omega⟩ = matAt 27 qMat13 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_27_even ∨ c ∉ Set.range qIdx_27_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨27, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 14).any (fun i => qIdx_27_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_27_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_27_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_27_odd : Fin 14 → Fin 34 := fun i => ([⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_27_odd_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_27_odd_r1 : List ℤ := [3610513466, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_27_odd_r2 : List ℤ := [5892639579, 2125451207, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_27_odd_r3 : List ℤ := [8076582602, 7216375899, 2270536569, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_27_odd_r4 : List ℤ := [9093204763, 9571145166, 10158942489, -1289727917, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_27_odd_r5 : List ℤ := [4417651091, 9276760105, 6763303255, -206291947, 1342733069, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_27_odd_r6 : List ℤ := [4147867618, 64887543, 15581990254, -4300218055, 186887517, 2211090447, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_27_odd_r7 : List ℤ := [-8335021, -2151075654, 3151880804, -1895502111, 11049891098, -6194096252, -982123800, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_27_odd_r8 : List ℤ := [-7964978838, -1238238457, -3117053900, 6588145796, -9086144889, 3429728143, 532343125, -3356511386, 8589934592, 0, 0, 0, 0, 0]
def qLZ_27_odd_r9 : List ℤ := [-1511053950, 5434853633, 759024447, 8518764318, -14424410132, 8555250926, 1371382247, -7733451134, 6716774696, 8589934592, 0, 0, 0, 0]
def qLZ_27_odd_r10 : List ℤ := [3729886455, 217058589, -3680792536, 13057356106, -11785858955, 1007101333, -1935432508, -4688269405, 5950246150, 4931766436, 8589934592, 0, 0, 0]
def qLZ_27_odd_r11 : List ℤ := [9877713942, 14120820070, -4931013554, 15438614068, -12400105253, 7098451679, -4286272518, -8022225212, 5375334190, 7017717368, 6519829100, 8589934592, 0, 0]
def qLZ_27_odd_r12 : List ℤ := [364872088, 7864631725, -16666386541, 14583272953, -1487017096, -1360863763, -8775763168, -473803903, 4277323058, 2719318256, 6313994319, 7822850574, 8589934592, 0]
def qLZ_27_odd_r13 : List ℤ := [-9809724170, -9132841267, -4449701234, -7612284198, 17154382157, -10389629448, -1866535333, 10847161309, -3500866037, -6905253558, -3006787603, -4803437876, 7302673641, 8589934592]
def qLZ_27_odd_arr : List (List ℤ) := [qLZ_27_odd_r0, qLZ_27_odd_r1, qLZ_27_odd_r2, qLZ_27_odd_r3, qLZ_27_odd_r4, qLZ_27_odd_r5, qLZ_27_odd_r6, qLZ_27_odd_r7, qLZ_27_odd_r8, qLZ_27_odd_r9, qLZ_27_odd_r10, qLZ_27_odd_r11, qLZ_27_odd_r12, qLZ_27_odd_r13]
def qDZ_27_odd_arr : List ℤ := [4473639, 2692002, 1410405, 3665582, 1437338, 103276, 141270, 248303, 162894, 85657, 87654, 47768, 54633, 144573]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_27_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨27, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 14 => matAt 27 qMat13 (qIdx_27_odd i) (qIdx_27_odd j))
      (fun i j : Fin 14 => (qLZ_27_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_27_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 14 => qNum ⟨27, by omega⟩ (qIdx_27_odd i) (qIdx_27_odd j))
      (fun i j : Fin 14 => (qLZ_27_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_27_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨27, by omega⟩ = matAt 27 qMat13 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_27_odd := by decide
  have hpar : ∀ i : Fin 14, (qIdx_27_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 14).any (fun i => qIdx_27_odd i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_27_odd i == c)))
      then matAt 27 qMat13 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 14).any (fun i => qIdx_27_odd i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_27_odd i == c)))
      then qNum ⟨27, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨27, by omega⟩ = matAt 27 qMat13 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_27_odd ∨ c ∉ Set.range qIdx_27_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨27, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 14).any (fun i => qIdx_27_odd i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_27_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_27_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_37_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 37 qMat18 a b == matAt 37 qMat18 b a) && (if a.1 % 2 != b.1 % 2 then matAt 37 qMat18 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_37 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨37, by omega⟩ a b == qNum ⟨37, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨37, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨37, by omega⟩ = matAt 37 qMat18 := rfl
  rw [hq]; exact hQ_symm_par_37_raw
def qIdx_37_even : Fin 16 → Fin 34 := fun i => ([⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_37_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_even_r1 : List ℤ := [1858558014, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_even_r2 : List ℤ := [440170665, 1332337809, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_even_r3 : List ℤ := [-159936599, -2159060089, -2725087263, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_even_r4 : List ℤ := [-4984253249, 6744933471, 14062850464, -28690859242, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_even_r5 : List ℤ := [6763241263, 6060872667, 14736789724, -25792606756, 1570063738, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_even_r6 : List ℤ := [-4458638502, -5042165609, -11467235182, 20454906387, -1503753421, -3983098492, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_even_r7 : List ℤ := [2451992511, -4580092993, -11710147226, 22970928091, -3811127075, -1273057031, 819786593, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_even_r8 : List ℤ := [-7211819599, -11802488710, -40244453887, 72396677831, -7731885154, -11169710481, 5819589426, 3642712324, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_even_r9 : List ℤ := [-6533704055, 5477696196, 12248795033, -25574384706, 5330700524, -360176627, -107626595, -2630218155, -842617805, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_37_even_r10 : List ℤ := [39115024004, -11088068918, -9312919007, 33086836443, -15683274917, 14932692896, -6403716385, 7948568667, -3395640938, -19330572227, 8589934592, 0, 0, 0, 0, 0]
def qLZ_37_even_r11 : List ℤ := [15786232121, 13197253016, 5995461648, -10078109361, -3053856506, 6443197130, -3035726777, 1874496965, -1456714242, -5359622717, 2444171060, 8589934592, 0, 0, 0, 0]
def qLZ_37_even_r12 : List ℤ := [8554460196, -2053679642, -12852601458, 26050433704, -5949140054, 676691414, -33430234, 3014343776, 1022485862, -4936419797, 1835516779, 1082448361, 8589934592, 0, 0, 0]
def qLZ_37_even_r13 : List ℤ := [-22707622587, -12837938908, -43030683335, 72579282777, -3342346678, -18033476550, 8929808999, 1314171122, 8124249391, 5951101570, -3792435637, -1378313905, 9582888865, 8589934592, 0, 0]
def qLZ_37_even_r14 : List ℤ := [4795723261, 17205446912, 18897110298, -37715566811, 3816737237, 4575938652, -2481528857, -1584192180, -2076893255, 869736914, 18580676, 3507014032, 753264424, -2217211159, 8589934592, 0]
def qLZ_37_even_r15 : List ℤ := [-17597112764, 14903141744, 14674325602, -36801532366, 10071900674, -5302942824, 2001064409, -4915958679, 674876973, 10410867018, -4324878474, 1773247238, -182198290, -854495341, 2890598575, 8589934592]
def qLZ_37_even_arr : List (List ℤ) := [qLZ_37_even_r0, qLZ_37_even_r1, qLZ_37_even_r2, qLZ_37_even_r3, qLZ_37_even_r4, qLZ_37_even_r5, qLZ_37_even_r6, qLZ_37_even_r7, qLZ_37_even_r8, qLZ_37_even_r9, qLZ_37_even_r10, qLZ_37_even_r11, qLZ_37_even_r12, qLZ_37_even_r13, qLZ_37_even_r14, qLZ_37_even_r15]
def qDZ_37_even_arr : List ℤ := [603373, 1804293, 639335, 28232, 411595, 436473, 217011, 212056, 486324, 159514, 948318, 202953, 23426, 164139, 60607, 104508]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_37_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨37, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 16 => matAt 37 qMat18 (qIdx_37_even i) (qIdx_37_even j))
      (fun i j : Fin 16 => (qLZ_37_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_37_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 16 => qNum ⟨37, by omega⟩ (qIdx_37_even i) (qIdx_37_even j))
      (fun i j : Fin 16 => (qLZ_37_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_37_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨37, by omega⟩ = matAt 37 qMat18 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_37_even := by decide
  have hpar : ∀ i : Fin 16, (qIdx_37_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 16).any (fun i => qIdx_37_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_37_even i == c)))
      then matAt 37 qMat18 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 16).any (fun i => qIdx_37_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_37_even i == c)))
      then qNum ⟨37, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨37, by omega⟩ = matAt 37 qMat18 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_37_even ∨ c ∉ Set.range qIdx_37_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨37, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 16).any (fun i => qIdx_37_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_37_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_37_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_37_odd : Fin 16 → Fin 34 := fun i => ([⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_37_odd_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_odd_r1 : List ℤ := [6376713371, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_odd_r2 : List ℤ := [1928188654, -3470550466, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_odd_r3 : List ℤ := [-831200831, -9963854510, 10011899394, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_odd_r4 : List ℤ := [-7040214440, -12906998406, 10591459178, 7669612812, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_odd_r5 : List ℤ := [-602007631, -4306551775, -1361151677, 4598343129, 318009066, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_odd_r6 : List ℤ := [-10965744019, 2371121511, 6254306877, -7234170776, 3119038276, -16637034647, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_odd_r7 : List ℤ := [-8018212749, -2398839135, 8619447306, -2464545555, 2817841857, -11184717657, 3869347095, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_odd_r8 : List ℤ := [-9434002374, 3867034553, 4554681154, -7785830252, 2514466497, -15720104166, 5101221570, 6379632149, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_37_odd_r9 : List ℤ := [584192183, 6823770316, -5633992362, -4853783296, -963146996, -2278929879, 387668748, -96143583, 602203927, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_37_odd_r10 : List ℤ := [63853000, -3090945929, -1221848341, 3508496262, 83160911, 5060404292, -1133586845, -1342231397, -659715432, -213394578, 8589934592, 0, 0, 0, 0, 0]
def qLZ_37_odd_r11 : List ℤ := [3110309280, 580673769, -2351087867, 985236033, -1000748706, 3770564491, -1368802796, -1837616666, -562986404, 16444892, 39485244, 8589934592, 0, 0, 0, 0]
def qLZ_37_odd_r12 : List ℤ := [11693209157, -5827019074, 770380550, 8604117066, -2595500907, 14286974858, -5146785040, -6069673276, -2647437156, -551893744, 161586237, 397109925, 8589934592, 0, 0, 0]
def qLZ_37_odd_r13 : List ℤ := [-4124218982, -19787147248, 16166030529, 13502631566, 3405606578, 5133529102, -382175108, 1186799941, -1402754707, -1421583277, 601874846, -113499832, 1061415765, 8589934592, 0, 0]
def qLZ_37_odd_r14 : List ℤ := [-10579242542, -19040445335, 5826786169, 14441457700, 4281861002, 10254449822, -458821320, 494976405, -1257961618, -1252898924, 1251928583, -228733967, -246328659, 2941718099, 8589934592, 0]
def qLZ_37_odd_r15 : List ℤ := [-15465555345, -34508582812, 25670141258, 22230473366, 7883945980, 5879519557, 1405637759, 4482951198, -1469068039, -2373205646, 1342702339, -433090601, 547710591, 5130048748, 7895640396, 8589934592]
def qLZ_37_odd_arr : List (List ℤ) := [qLZ_37_odd_r0, qLZ_37_odd_r1, qLZ_37_odd_r2, qLZ_37_odd_r3, qLZ_37_odd_r4, qLZ_37_odd_r5, qLZ_37_odd_r6, qLZ_37_odd_r7, qLZ_37_odd_r8, qLZ_37_odd_r9, qLZ_37_odd_r10, qLZ_37_odd_r11, qLZ_37_odd_r12, qLZ_37_odd_r13, qLZ_37_odd_r14, qLZ_37_odd_r15]
def qDZ_37_odd_arr : List ℤ := [2328460, 1047199, 154916, 156392, 189571, 105587, 375412, 71784, 114235, 133494, 145116, 127916, 141246, 174401, 108072, 206557]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_37_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨37, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 16 => matAt 37 qMat18 (qIdx_37_odd i) (qIdx_37_odd j))
      (fun i j : Fin 16 => (qLZ_37_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_37_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 16 => qNum ⟨37, by omega⟩ (qIdx_37_odd i) (qIdx_37_odd j))
      (fun i j : Fin 16 => (qLZ_37_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_37_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨37, by omega⟩ = matAt 37 qMat18 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_37_odd := by decide
  have hpar : ∀ i : Fin 16, (qIdx_37_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 16).any (fun i => qIdx_37_odd i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_37_odd i == c)))
      then matAt 37 qMat18 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 16).any (fun i => qIdx_37_odd i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_37_odd i == c)))
      then qNum ⟨37, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨37, by omega⟩ = matAt 37 qMat18 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_37_odd ∨ c ∉ Set.range qIdx_37_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨37, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 16).any (fun i => qIdx_37_odd i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_37_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_37_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_47_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 47 qMat23 a b == matAt 47 qMat23 b a) && (if a.1 % 2 != b.1 % 2 then matAt 47 qMat23 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_47 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨47, by omega⟩ a b == qNum ⟨47, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨47, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨47, by omega⟩ = matAt 47 qMat23 := rfl
  rw [hq]; exact hQ_symm_par_47_raw
def qIdx_47_even : Fin 13 → Fin 34 := fun i => ([⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_47_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_47_even_r1 : List ℤ := [-3405949498, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_47_even_r2 : List ℤ := [-7734940108, 10205900214, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_47_even_r3 : List ℤ := [3383240814, -3757394817, 12573802850, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_47_even_r4 : List ℤ := [8729616380, -10640128253, 10798470603, 9196640269, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_47_even_r5 : List ℤ := [4312496367, -4933580498, 12758682916, 8229655298, 3135786233, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_47_even_r6 : List ℤ := [2130556584, -4444697685, -39617169824, -18737046198, -6040679446, -3964840585, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_47_even_r7 : List ℤ := [-1745142149, 454446278, -40420128195, -20837953445, -7096138181, -4327303663, 4928902969, 8589934592, 0, 0, 0, 0, 0]
def qLZ_47_even_r8 : List ℤ := [1284843085, -2753760202, -25557250482, -12126757567, -3918333815, -2564028437, 3150093021, 2164910787, 8589934592, 0, 0, 0, 0]
def qLZ_47_even_r9 : List ℤ := [1044041610, -1286732730, 949881093, 930338365, 405557870, 173718840, -102159812, -112873091, -37267150, 8589934592, 0, 0, 0]
def qLZ_47_even_r10 : List ℤ := [-13949370412, 17582786078, -3962860493, -8095126387, -3976119204, -1416837247, 291050952, 751641294, -106510556, -993879003, 8589934592, 0, 0]
def qLZ_47_even_r11 : List ℤ := [-37924605292, 47922017960, -8071752190, -20666126151, -10363621802, -3571947636, 459586771, 1812330965, -473649462, -2683164811, 6410249998, 8589934592, 0]
def qLZ_47_even_r12 : List ℤ := [2174018339, -1400887670, 31236528368, 16466227014, 5680492374, 3404155625, -3797860256, -2755805524, -2077504707, 371078470, -567452866, -548842864, 8589934592]
def qLZ_47_even_arr : List (List ℤ) := [qLZ_47_even_r0, qLZ_47_even_r1, qLZ_47_even_r2, qLZ_47_even_r3, qLZ_47_even_r4, qLZ_47_even_r5, qLZ_47_even_r6, qLZ_47_even_r7, qLZ_47_even_r8, qLZ_47_even_r9, qLZ_47_even_r10, qLZ_47_even_r11, qLZ_47_even_r12]
def qDZ_47_even_arr : List ℤ := [940539, 105714, 1192655, 764224, 244007, 240428, 513516, 325827, 152737, 48740, 265305, 490096, 169470]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_47_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨47, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 13 => matAt 47 qMat23 (qIdx_47_even i) (qIdx_47_even j))
      (fun i j : Fin 13 => (qLZ_47_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_47_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 13 => qNum ⟨47, by omega⟩ (qIdx_47_even i) (qIdx_47_even j))
      (fun i j : Fin 13 => (qLZ_47_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_47_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨47, by omega⟩ = matAt 47 qMat23 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_47_even := by decide
  have hpar : ∀ i : Fin 13, (qIdx_47_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 13).any (fun i => qIdx_47_even i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_47_even i == c)))
      then matAt 47 qMat23 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 13).any (fun i => qIdx_47_even i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_47_even i == c)))
      then qNum ⟨47, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨47, by omega⟩ = matAt 47 qMat23 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_47_even ∨ c ∉ Set.range qIdx_47_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨47, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 13).any (fun i => qIdx_47_even i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_47_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_47_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_47_odd : Fin 14 → Fin 34 := fun i => ([⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_47_odd_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_47_odd_r1 : List ℤ := [4046522026, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_47_odd_r2 : List ℤ := [-2009590327, -701389274, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_47_odd_r3 : List ℤ := [13726010988, 6142123480, -1245789805, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_47_odd_r4 : List ℤ := [2207245204, -392423012, -7927559988, -1297460210, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_47_odd_r5 : List ℤ := [-1356561255, -1161365075, -2977198480, -1672286107, 2673438846, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_47_odd_r6 : List ℤ := [-12472269170, -6017676186, -1308614082, -7175769211, 2146090676, 1455965461, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_47_odd_r7 : List ℤ := [2033424422, 1412446340, 2629406100, 1930536958, -2428620133, -1410327953, -1988395286, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_47_odd_r8 : List ℤ := [2502201606, 2093981827, 5228027665, 3002295797, -4702832424, -2704216648, -3581149712, 1328534748, 8589934592, 0, 0, 0, 0, 0]
def qLZ_47_odd_r9 : List ℤ := [10893931179, 5179564810, 716385144, 6133818347, -1506888349, -1063614108, -3050218453, 388582029, 1428928561, 8589934592, 0, 0, 0, 0]
def qLZ_47_odd_r10 : List ℤ := [-23744639951, -12051146206, -5825315444, -14711481968, 6953205719, 4389406225, 9073200893, -1890980425, -7458536609, -3492628539, 8589934592, 0, 0, 0]
def qLZ_47_odd_r11 : List ℤ := [-1979007328, -1507425824, -3301571939, -2112151510, 3002980403, 1734301570, 2358809780, -846848275, -3490732362, -417971813, 907973662, 8589934592, 0, 0]
def qLZ_47_odd_r12 : List ℤ := [5762814793, 4258003328, 8877294618, 5918777098, -8109959628, -4692243821, -6449694208, 2285004162, 9413638165, 1183209257, -2492809132, -1213534227, 8589934592, 0]
def qLZ_47_odd_r13 : List ℤ := [-18320473093, -8321214367, 974297242, -9630123177, 658233847, 729064647, 3888113689, -120354291, -183339701, -2448305275, 1935689363, -263453828, 281984270, 8589934592]
def qLZ_47_odd_arr : List (List ℤ) := [qLZ_47_odd_r0, qLZ_47_odd_r1, qLZ_47_odd_r2, qLZ_47_odd_r3, qLZ_47_odd_r4, qLZ_47_odd_r5, qLZ_47_odd_r6, qLZ_47_odd_r7, qLZ_47_odd_r8, qLZ_47_odd_r9, qLZ_47_odd_r10, qLZ_47_odd_r11, qLZ_47_odd_r12, qLZ_47_odd_r13]
def qDZ_47_odd_arr : List ℤ := [205375, 89357, 132305, 205134, 962717, 157504, 93002, 183888, 80042, 71778, 145762, 108088, 241285, 48547]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_47_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨47, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 14 => matAt 47 qMat23 (qIdx_47_odd i) (qIdx_47_odd j))
      (fun i j : Fin 14 => (qLZ_47_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_47_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 14 => qNum ⟨47, by omega⟩ (qIdx_47_odd i) (qIdx_47_odd j))
      (fun i j : Fin 14 => (qLZ_47_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_47_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨47, by omega⟩ = matAt 47 qMat23 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_47_odd := by decide
  have hpar : ∀ i : Fin 14, (qIdx_47_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 14).any (fun i => qIdx_47_odd i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_47_odd i == c)))
      then matAt 47 qMat23 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 14).any (fun i => qIdx_47_odd i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_47_odd i == c)))
      then qNum ⟨47, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨47, by omega⟩ = matAt 47 qMat23 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_47_odd ∨ c ∉ Set.range qIdx_47_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨47, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 14).any (fun i => qIdx_47_odd i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_47_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_47_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_57_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 57 qMat28 a b == matAt 57 qMat28 b a) && (if a.1 % 2 != b.1 % 2 then matAt 57 qMat28 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_57 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨57, by omega⟩ a b == qNum ⟨57, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨57, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨57, by omega⟩ = matAt 57 qMat28 := rfl
  rw [hq]; exact hQ_symm_par_57_raw
def qIdx_57_even : Fin 11 → Fin 34 := fun i => ([⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_57_even_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_57_even_r1 : List ℤ := [-2712570379, 4294967296, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_57_even_r2 : List ℤ := [2863944812, -2200412051, 4294967296, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_57_even_r3 : List ℤ := [-5892579060, 17057404012, -9856582878, 4294967296, 0, 0, 0, 0, 0, 0, 0]
def qLZ_57_even_r4 : List ℤ := [2413414866, -2049992823, 1599402745, -218511932, 4294967296, 0, 0, 0, 0, 0, 0]
def qLZ_57_even_r5 : List ℤ := [1658334805, 3044390515, -1099886103, 1194734079, 528696613, 4294967296, 0, 0, 0, 0, 0]
def qLZ_57_even_r6 : List ℤ := [7492377647, -10983004029, 7246438968, -2073184077, 838030878, 552052958, 4294967296, 0, 0, 0, 0]
def qLZ_57_even_r7 : List ℤ := [1822110968, 2483039758, -782832142, 1052301495, 526939867, 722056751, 414726114, 4294967296, 0, 0, 0]
def qLZ_57_even_r8 : List ℤ := [2313336947, -4368620775, 2719960359, -935357545, 197674462, 58831313, 368708775, 25779158, 4294967296, 0, 0]
def qLZ_57_even_r9 : List ℤ := [3964985333, 9649770051, -3800653253, 3572333103, 1412523054, 2055820306, 992055892, 2016925588, -25250051, 4294967296, 0]
def qLZ_57_even_r10 : List ℤ := [1836040657, -759391490, 821554491, 75457757, 326505430, 355663251, 349372525, 332218660, 122778974, 509298529, 4294967296]
def qLZ_57_even_arr : List (List ℤ) := [qLZ_57_even_r0, qLZ_57_even_r1, qLZ_57_even_r2, qLZ_57_even_r3, qLZ_57_even_r4, qLZ_57_even_r5, qLZ_57_even_r6, qLZ_57_even_r7, qLZ_57_even_r8, qLZ_57_even_r9, qLZ_57_even_r10]
def qDZ_57_even_arr : List ℤ := [811378, 171284, 72610, 2212853, 104641, 145768, 168695, 110416, 61810, 165864, 89494]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_57_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨57, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 11 => matAt 57 qMat28 (qIdx_57_even i) (qIdx_57_even j))
      (fun i j : Fin 11 => (qLZ_57_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_57_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 11 => qNum ⟨57, by omega⟩ (qIdx_57_even i) (qIdx_57_even j))
      (fun i j : Fin 11 => (qLZ_57_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_57_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨57, by omega⟩ = matAt 57 qMat28 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_57_even := by decide
  have hpar : ∀ i : Fin 11, (qIdx_57_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 11).any (fun i => qIdx_57_even i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_57_even i == c)))
      then matAt 57 qMat28 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 11).any (fun i => qIdx_57_even i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_57_even i == c)))
      then qNum ⟨57, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨57, by omega⟩ = matAt 57 qMat28 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_57_even ∨ c ∉ Set.range qIdx_57_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨57, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 11).any (fun i => qIdx_57_even i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_57_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_57_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_57_odd : Fin 11 → Fin 34 := fun i => ([⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_57_odd_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_57_odd_r1 : List ℤ := [-205904, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_57_odd_r2 : List ℤ := [-129507, -1300196, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_57_odd_r3 : List ℤ := [294073, -216998, -44884, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_57_odd_r4 : List ℤ := [-83799, -939625, 115485, -81799, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_57_odd_r5 : List ℤ := [-82245, 1550110, -184017, -235823, -130042, 8589934592, 0, 0, 0, 0, 0]
def qLZ_57_odd_r6 : List ℤ := [-435796, 6894083, -608516, -171398, -1419292, 855523, 8589934592, 0, 0, 0, 0]
def qLZ_57_odd_r7 : List ℤ := [-486332, -3745492, 386927, -56627, 1745852, -318232, -5578423, 8589934592, 0, 0, 0]
def qLZ_57_odd_r8 : List ℤ := [-39811, 3766079, -346116, -9406, -554572, 628279, 6974727, -1073465, 8589934592, 0, 0]
def qLZ_57_odd_r9 : List ℤ := [-113149, 7629272, -667530, -157488, -1531068, 923033, 13546825, -3072599, 2020235, 8589934592, 0]
def qLZ_57_odd_r10 : List ℤ := [326726, -848127, 88084, 69895, 86602, -72850, -1785127, 139144, -174039, -1277917, 8589934592]
def qLZ_57_odd_arr : List (List ℤ) := [qLZ_57_odd_r0, qLZ_57_odd_r1, qLZ_57_odd_r2, qLZ_57_odd_r3, qLZ_57_odd_r4, qLZ_57_odd_r5, qLZ_57_odd_r6, qLZ_57_odd_r7, qLZ_57_odd_r8, qLZ_57_odd_r9, qLZ_57_odd_r10]
def qDZ_57_odd_arr : List ℤ := [106367, 119645, 322340, 177461, 82485, 252481, 80585, 170513, 308620, 124843, 230033]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_57_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨57, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 11 => matAt 57 qMat28 (qIdx_57_odd i) (qIdx_57_odd j))
      (fun i j : Fin 11 => (qLZ_57_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_57_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 11 => qNum ⟨57, by omega⟩ (qIdx_57_odd i) (qIdx_57_odd j))
      (fun i j : Fin 11 => (qLZ_57_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_57_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨57, by omega⟩ = matAt 57 qMat28 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_57_odd := by decide
  have hpar : ∀ i : Fin 11, (qIdx_57_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 11).any (fun i => qIdx_57_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_57_odd i == c)))
      then matAt 57 qMat28 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 11).any (fun i => qIdx_57_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_57_odd i == c)))
      then qNum ⟨57, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨57, by omega⟩ = matAt 57 qMat28 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_57_odd ∨ c ∉ Set.range qIdx_57_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨57, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 11).any (fun i => qIdx_57_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_57_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_57_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_67_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 67 qMat33 a b == matAt 67 qMat33 b a) && (if a.1 % 2 != b.1 % 2 then matAt 67 qMat33 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_67 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨67, by omega⟩ a b == qNum ⟨67, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨67, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨67, by omega⟩ = matAt 67 qMat33 := rfl
  rw [hq]; exact hQ_symm_par_67_raw
def qIdx_67_even : Fin 8 → Fin 34 := fun i => ([⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_67_even_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0, 0, 0]
def qLZ_67_even_r1 : List ℤ := [-146224, 4294967296, 0, 0, 0, 0, 0, 0]
def qLZ_67_even_r2 : List ℤ := [-13648, -26025, 4294967296, 0, 0, 0, 0, 0]
def qLZ_67_even_r3 : List ℤ := [-50888, -26169, 95455, 4294967296, 0, 0, 0, 0]
def qLZ_67_even_r4 : List ℤ := [-104229, 139431, -61458, 26203, 4294967296, 0, 0, 0]
def qLZ_67_even_r5 : List ℤ := [-28553, 74622, -27511, 77464, 76587, 4294967296, 0, 0]
def qLZ_67_even_r6 : List ℤ := [-240450, 30048, -171432, -49487, -70935, -107501, 4294967296, 0]
def qLZ_67_even_r7 : List ℤ := [66881, 18019, -82665, -111304, -86923, 64495, 50505, 4294967296]
def qLZ_67_even_arr : List (List ℤ) := [qLZ_67_even_r0, qLZ_67_even_r1, qLZ_67_even_r2, qLZ_67_even_r3, qLZ_67_even_r4, qLZ_67_even_r5, qLZ_67_even_r6, qLZ_67_even_r7]
def qDZ_67_even_arr : List ℤ := [109667, 219007, 170939, 162490, 158715, 157019, 182025, 71663]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_67_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨67, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 8 => matAt 67 qMat33 (qIdx_67_even i) (qIdx_67_even j))
      (fun i j : Fin 8 => (qLZ_67_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_67_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 8 => qNum ⟨67, by omega⟩ (qIdx_67_even i) (qIdx_67_even j))
      (fun i j : Fin 8 => (qLZ_67_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_67_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨67, by omega⟩ = matAt 67 qMat33 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_67_even := by decide
  have hpar : ∀ i : Fin 8, (qIdx_67_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 8).any (fun i => qIdx_67_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_67_even i == c)))
      then matAt 67 qMat33 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 8).any (fun i => qIdx_67_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_67_even i == c)))
      then qNum ⟨67, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨67, by omega⟩ = matAt 67 qMat33 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_67_even ∨ c ∉ Set.range qIdx_67_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨67, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 8).any (fun i => qIdx_67_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_67_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_67_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_67_odd : Fin 9 → Fin 34 := fun i => ([⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_67_odd_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_67_odd_r1 : List ℤ := [-415296, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_67_odd_r2 : List ℤ := [-167788, 115334, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_67_odd_r3 : List ℤ := [-59755, -56830, -56527, 8589934592, 0, 0, 0, 0, 0]
def qLZ_67_odd_r4 : List ℤ := [-440646, 50926, 44826, -54900, 8589934592, 0, 0, 0, 0]
def qLZ_67_odd_r5 : List ℤ := [-1875284, 299975, 100750, 136904, 248043, 8589934592, 0, 0, 0]
def qLZ_67_odd_r6 : List ℤ := [-329396, 37433, -40109, 179765, 60029, 467134, 8589934592, 0, 0]
def qLZ_67_odd_r7 : List ℤ := [31978, 50656, 28663, -70007, -44630, 37716, 45546, 8589934592, 0]
def qLZ_67_odd_r8 : List ℤ := [21417, -132675, -158197, 3429, -6188, -184866, 65777, -49414, 8589934592]
def qLZ_67_odd_arr : List (List ℤ) := [qLZ_67_odd_r0, qLZ_67_odd_r1, qLZ_67_odd_r2, qLZ_67_odd_r3, qLZ_67_odd_r4, qLZ_67_odd_r5, qLZ_67_odd_r6, qLZ_67_odd_r7, qLZ_67_odd_r8]
def qDZ_67_odd_arr : List ℤ := [110319, 214928, 301191, 100792, 259848, 93965, 263440, 158412, 397314]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_67_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨67, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 9 => matAt 67 qMat33 (qIdx_67_odd i) (qIdx_67_odd j))
      (fun i j : Fin 9 => (qLZ_67_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_67_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 9 => qNum ⟨67, by omega⟩ (qIdx_67_odd i) (qIdx_67_odd j))
      (fun i j : Fin 9 => (qLZ_67_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_67_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨67, by omega⟩ = matAt 67 qMat33 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_67_odd := by decide
  have hpar : ∀ i : Fin 9, (qIdx_67_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 9).any (fun i => qIdx_67_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_67_odd i == c)))
      then matAt 67 qMat33 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 9).any (fun i => qIdx_67_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_67_odd i == c)))
      then qNum ⟨67, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨67, by omega⟩ = matAt 67 qMat33 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_67_odd ∨ c ∉ Set.range qIdx_67_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨67, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 9).any (fun i => qIdx_67_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_67_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_67_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_77_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 77 qMat38 a b == matAt 77 qMat38 b a) && (if a.1 % 2 != b.1 % 2 then matAt 77 qMat38 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_77 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨77, by omega⟩ a b == qNum ⟨77, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨77, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨77, by omega⟩ = matAt 77 qMat38 := rfl
  rw [hq]; exact hQ_symm_par_77_raw
def qIdx_77_even : Fin 6 → Fin 34 := fun i => ([⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_77_even_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0]
def qLZ_77_even_r1 : List ℤ := [-29631, 4294967296, 0, 0, 0, 0]
def qLZ_77_even_r2 : List ℤ := [18146, -463478, 4294967296, 0, 0, 0]
def qLZ_77_even_r3 : List ℤ := [-33823, 570865, -149021, 4294967296, 0, 0]
def qLZ_77_even_r4 : List ℤ := [-285545, 307345, -100542, -56840, 4294967296, 0]
def qLZ_77_even_r5 : List ℤ := [-76797, 62750, -9553, 155261, 92493, 4294967296]
def qLZ_77_even_arr : List (List ℤ) := [qLZ_77_even_r0, qLZ_77_even_r1, qLZ_77_even_r2, qLZ_77_even_r3, qLZ_77_even_r4, qLZ_77_even_r5]
def qDZ_77_even_arr : List ℤ := [141355, 68144, 170219, 130415, 157001, 75586]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_77_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨77, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 6 => matAt 77 qMat38 (qIdx_77_even i) (qIdx_77_even j))
      (fun i j : Fin 6 => (qLZ_77_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_77_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 6 => qNum ⟨77, by omega⟩ (qIdx_77_even i) (qIdx_77_even j))
      (fun i j : Fin 6 => (qLZ_77_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_77_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨77, by omega⟩ = matAt 77 qMat38 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_77_even := by decide
  have hpar : ∀ i : Fin 6, (qIdx_77_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 6).any (fun i => qIdx_77_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_77_even i == c)))
      then matAt 77 qMat38 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 6).any (fun i => qIdx_77_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_77_even i == c)))
      then qNum ⟨77, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨77, by omega⟩ = matAt 77 qMat38 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_77_even ∨ c ∉ Set.range qIdx_77_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨77, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 6).any (fun i => qIdx_77_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_77_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_77_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_77_odd : Fin 6 → Fin 34 := fun i => ([⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_77_odd_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0]
def qLZ_77_odd_r1 : List ℤ := [1137, 4294967296, 0, 0, 0, 0]
def qLZ_77_odd_r2 : List ℤ := [16468, -6298, 4294967296, 0, 0, 0]
def qLZ_77_odd_r3 : List ℤ := [-19604, 73604, -43923, 4294967296, 0, 0]
def qLZ_77_odd_r4 : List ℤ := [40625, 3944, 133913, 50534, 4294967296, 0]
def qLZ_77_odd_r5 : List ℤ := [13681, 16027, 58212, 9862, 47450, 4294967296]
def qLZ_77_odd_arr : List (List ℤ) := [qLZ_77_odd_r0, qLZ_77_odd_r1, qLZ_77_odd_r2, qLZ_77_odd_r3, qLZ_77_odd_r4, qLZ_77_odd_r5]
def qDZ_77_odd_arr : List ℤ := [136722, 78291, 113655, 247797, 179017, 101360]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_77_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨77, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 6 => matAt 77 qMat38 (qIdx_77_odd i) (qIdx_77_odd j))
      (fun i j : Fin 6 => (qLZ_77_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_77_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 6 => qNum ⟨77, by omega⟩ (qIdx_77_odd i) (qIdx_77_odd j))
      (fun i j : Fin 6 => (qLZ_77_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_77_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨77, by omega⟩ = matAt 77 qMat38 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_77_odd := by decide
  have hpar : ∀ i : Fin 6, (qIdx_77_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 6).any (fun i => qIdx_77_odd i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_77_odd i == c)))
      then matAt 77 qMat38 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 6).any (fun i => qIdx_77_odd i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_77_odd i == c)))
      then qNum ⟨77, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨77, by omega⟩ = matAt 77 qMat38 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_77_odd ∨ c ∉ Set.range qIdx_77_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨77, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 6).any (fun i => qIdx_77_odd i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_77_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_77_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_87_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 87 qMat43 a b == matAt 87 qMat43 b a) && (if a.1 % 2 != b.1 % 2 then matAt 87 qMat43 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_87 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨87, by omega⟩ a b == qNum ⟨87, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨87, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨87, by omega⟩ = matAt 87 qMat43 := rfl
  rw [hq]; exact hQ_symm_par_87_raw
def qIdx_87_even : Fin 3 → Fin 34 := fun i => ([⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_87_even_r0 : List ℤ := [2147483648, 0, 0]
def qLZ_87_even_r1 : List ℤ := [-6496, 2147483648, 0]
def qLZ_87_even_r2 : List ℤ := [172154, -28620, 2147483648]
def qLZ_87_even_arr : List (List ℤ) := [qLZ_87_even_r0, qLZ_87_even_r1, qLZ_87_even_r2]
def qDZ_87_even_arr : List ℤ := [46828, 79418, 127133]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_87_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨87, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 3 => matAt 87 qMat43 (qIdx_87_even i) (qIdx_87_even j))
      (fun i j : Fin 3 => (qLZ_87_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_87_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 3 => qNum ⟨87, by omega⟩ (qIdx_87_even i) (qIdx_87_even j))
      (fun i j : Fin 3 => (qLZ_87_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_87_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨87, by omega⟩ = matAt 87 qMat43 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_87_even := by decide
  have hpar : ∀ i : Fin 3, (qIdx_87_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 3).any (fun i => qIdx_87_even i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_87_even i == c)))
      then matAt 87 qMat43 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 3).any (fun i => qIdx_87_even i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_87_even i == c)))
      then qNum ⟨87, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨87, by omega⟩ = matAt 87 qMat43 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_87_even ∨ c ∉ Set.range qIdx_87_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨87, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 3).any (fun i => qIdx_87_even i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_87_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_87_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_87_odd : Fin 4 → Fin 34 := fun i => ([⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_87_odd_r0 : List ℤ := [1073741824, 0, 0, 0]
def qLZ_87_odd_r1 : List ℤ := [7217, 1073741824, 0, 0]
def qLZ_87_odd_r2 : List ℤ := [-8816, 8062, 1073741824, 0]
def qLZ_87_odd_r3 : List ℤ := [-34245, -10517, 3043, 1073741824]
def qLZ_87_odd_arr : List (List ℤ) := [qLZ_87_odd_r0, qLZ_87_odd_r1, qLZ_87_odd_r2, qLZ_87_odd_r3]
def qDZ_87_odd_arr : List ℤ := [31909, 37959, 65579, 24725]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_87_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨87, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 1073741824 1073741824
      (fun i j : Fin 4 => matAt 87 qMat43 (qIdx_87_odd i) (qIdx_87_odd j))
      (fun i j : Fin 4 => (qLZ_87_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_87_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 1073741824 1073741824
      (fun i j : Fin 4 => qNum ⟨87, by omega⟩ (qIdx_87_odd i) (qIdx_87_odd j))
      (fun i j : Fin 4 => (qLZ_87_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_87_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨87, by omega⟩ = matAt 87 qMat43 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_87_odd := by decide
  have hpar : ∀ i : Fin 4, (qIdx_87_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 4).any (fun i => qIdx_87_odd i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_87_odd i == c)))
      then matAt 87 qMat43 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 4).any (fun i => qIdx_87_odd i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_87_odd i == c)))
      then qNum ⟨87, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨87, by omega⟩ = matAt 87 qMat43 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_87_odd ∨ c ∉ Set.range qIdx_87_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨87, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 4).any (fun i => qIdx_87_odd i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_87_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_87_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_97_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 97 qMat48 a b == matAt 97 qMat48 b a) && (if a.1 % 2 != b.1 % 2 then matAt 97 qMat48 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_97 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨97, by omega⟩ a b == qNum ⟨97, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨97, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨97, by omega⟩ = matAt 97 qMat48 := rfl
  rw [hq]; exact hQ_symm_par_97_raw
def qIdx_97_even : Fin 1 → Fin 34 := fun i => ([⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_97_even_r0 : List ℤ := [536870912]
def qLZ_97_even_arr : List (List ℤ) := [qLZ_97_even_r0]
def qDZ_97_even_arr : List ℤ := [12149]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_97_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨97, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 536870912 536870912
      (fun i j : Fin 1 => matAt 97 qMat48 (qIdx_97_even i) (qIdx_97_even j))
      (fun i j : Fin 1 => (qLZ_97_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_97_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 536870912 536870912
      (fun i j : Fin 1 => qNum ⟨97, by omega⟩ (qIdx_97_even i) (qIdx_97_even j))
      (fun i j : Fin 1 => (qLZ_97_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_97_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨97, by omega⟩ = matAt 97 qMat48 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_97_even := by decide
  have hpar : ∀ i : Fin 1, (qIdx_97_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 1).any (fun i => qIdx_97_even i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_97_even i == c)))
      then matAt 97 qMat48 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 1).any (fun i => qIdx_97_even i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_97_even i == c)))
      then qNum ⟨97, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨97, by omega⟩ = matAt 97 qMat48 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_97_even ∨ c ∉ Set.range qIdx_97_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨97, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 1).any (fun i => qIdx_97_even i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_97_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_97_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_97_odd : Fin 1 → Fin 34 := fun i => ([⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_97_odd_r0 : List ℤ := [268435456]
def qLZ_97_odd_arr : List (List ℤ) := [qLZ_97_odd_r0]
def qDZ_97_odd_arr : List ℤ := [6734]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_97_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨97, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 268435456 268435456
      (fun i j : Fin 1 => matAt 97 qMat48 (qIdx_97_odd i) (qIdx_97_odd j))
      (fun i j : Fin 1 => (qLZ_97_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_97_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 268435456 268435456
      (fun i j : Fin 1 => qNum ⟨97, by omega⟩ (qIdx_97_odd i) (qIdx_97_odd j))
      (fun i j : Fin 1 => (qLZ_97_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_97_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨97, by omega⟩ = matAt 97 qMat48 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_97_odd := by decide
  have hpar : ∀ i : Fin 1, (qIdx_97_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 1).any (fun i => qIdx_97_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_97_odd i == c)))
      then matAt 97 qMat48 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 1).any (fun i => qIdx_97_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_97_odd i == c)))
      then qNum ⟨97, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨97, by omega⟩ = matAt 97 qMat48 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_97_odd ∨ c ∉ Set.range qIdx_97_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨97, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 1).any (fun i => qIdx_97_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_97_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_97_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

end PIQEC.Lower.N33
