import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_4_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 4 qMat2 a b == matAt 4 qMat2 b a) && (if a.1 % 2 != b.1 % 2 then matAt 4 qMat2 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_4 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨4, by omega⟩ a b == qNum ⟨4, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨4, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨4, by omega⟩ = matAt 4 qMat2 := rfl
  rw [hq]; exact hQ_symm_par_4_raw
def qIdx_4_even : Fin 2 → Fin 35 := fun i => ([⟨16, by omega⟩, ⟨18, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_4_even_r0 : List ℤ := [137438953472, 0]
def qLZ_4_even_r1 : List ℤ := [25115177, 137438953472]
def qLZ_4_even_arr : List (List ℤ) := [qLZ_4_even_r0, qLZ_4_even_r1]
def qDZ_4_even_arr : List ℤ := [23531, 39304]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_4_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨4, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 2 => matAt 4 qMat2 (qIdx_4_even i) (qIdx_4_even j))
      (fun i j : Fin 2 => (qLZ_4_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_4_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 2 => qNum ⟨4, by omega⟩ (qIdx_4_even i) (qIdx_4_even j))
      (fun i j : Fin 2 => (qLZ_4_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_4_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨4, by omega⟩ = matAt 4 qMat2 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_4_even := by decide
  have hpar : ∀ i : Fin 2, (qIdx_4_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 2).any (fun i => qIdx_4_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_4_even i == c)))
      then matAt 4 qMat2 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 2).any (fun i => qIdx_4_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_4_even i == c)))
      then qNum ⟨4, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨4, by omega⟩ = matAt 4 qMat2 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_4_even ∨ c ∉ Set.range qIdx_4_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨4, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 2).any (fun i => qIdx_4_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_4_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_4_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_4_odd : Fin 3 → Fin 35 := fun i => ([⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_4_odd_r0 : List ℤ := [137438953472, 0, 0]
def qLZ_4_odd_r1 : List ℤ := [-101727500236, 137438953472, 0]
def qLZ_4_odd_r2 : List ℤ := [-29216593864, 206782481160, 137438953472]
def qLZ_4_odd_arr : List (List ℤ) := [qLZ_4_odd_r0, qLZ_4_odd_r1, qLZ_4_odd_r2]
def qDZ_4_odd_arr : List ℤ := [18941894, 20723, 151012]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_4_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨4, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 3 => matAt 4 qMat2 (qIdx_4_odd i) (qIdx_4_odd j))
      (fun i j : Fin 3 => (qLZ_4_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_4_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 3 => qNum ⟨4, by omega⟩ (qIdx_4_odd i) (qIdx_4_odd j))
      (fun i j : Fin 3 => (qLZ_4_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_4_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨4, by omega⟩ = matAt 4 qMat2 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_4_odd := by decide
  have hpar : ∀ i : Fin 3, (qIdx_4_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 3).any (fun i => qIdx_4_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_4_odd i == c)))
      then matAt 4 qMat2 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 3).any (fun i => qIdx_4_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_4_odd i == c)))
      then qNum ⟨4, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨4, by omega⟩ = matAt 4 qMat2 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_4_odd ∨ c ∉ Set.range qIdx_4_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨4, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 3).any (fun i => qIdx_4_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_4_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_4_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_14_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 14 qMat7 a b == matAt 14 qMat7 b a) && (if a.1 % 2 != b.1 % 2 then matAt 14 qMat7 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_14 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨14, by omega⟩ a b == qNum ⟨14, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨14, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨14, by omega⟩ = matAt 14 qMat7 := rfl
  rw [hq]; exact hQ_symm_par_14_raw
def qIdx_14_even : Fin 8 → Fin 35 := fun i => ([⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_14_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_14_even_r1 : List ℤ := [58508710105, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_14_even_r2 : List ℤ := [-40574886432, -168604600120, 137438953472, 0, 0, 0, 0, 0]
def qLZ_14_even_r3 : List ℤ := [201523958303, 169494614452, -65910960484, 137438953472, 0, 0, 0, 0]
def qLZ_14_even_r4 : List ℤ := [2242129941, -46221590916, 23377231407, -5229694283, 137438953472, 0, 0, 0]
def qLZ_14_even_r5 : List ℤ := [21889961036, 30029725722, -13003582300, 12915238181, -5913102826, 137438953472, 0, 0]
def qLZ_14_even_r6 : List ℤ := [175592868023, -1007718942115, 521801563105, -63107551326, 528175422942, -92834494942, 137438953472, 0]
def qLZ_14_even_r7 : List ℤ := [145256543355, -477172528788, 252966518980, -4682360634, 272159025750, -44849346077, 67901327189, 137438953472]
def qLZ_14_even_arr : List (List ℤ) := [qLZ_14_even_r0, qLZ_14_even_r1, qLZ_14_even_r2, qLZ_14_even_r3, qLZ_14_even_r4, qLZ_14_even_r5, qLZ_14_even_r6, qLZ_14_even_r7]
def qDZ_14_even_arr : List ℤ := [3069867, 378863, 205945, 143966, 27947, 34397, 2246340, 62785]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_14_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨14, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 8 => matAt 14 qMat7 (qIdx_14_even i) (qIdx_14_even j))
      (fun i j : Fin 8 => (qLZ_14_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_14_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 8 => qNum ⟨14, by omega⟩ (qIdx_14_even i) (qIdx_14_even j))
      (fun i j : Fin 8 => (qLZ_14_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_14_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨14, by omega⟩ = matAt 14 qMat7 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_14_even := by decide
  have hpar : ∀ i : Fin 8, (qIdx_14_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 8).any (fun i => qIdx_14_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_14_even i == c)))
      then matAt 14 qMat7 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 8).any (fun i => qIdx_14_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_14_even i == c)))
      then qNum ⟨14, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨14, by omega⟩ = matAt 14 qMat7 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_14_even ∨ c ∉ Set.range qIdx_14_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨14, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 8).any (fun i => qIdx_14_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_14_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_14_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_14_odd : Fin 7 → Fin 35 := fun i => ([⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_14_odd_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_14_odd_r1 : List ℤ := [37804279837, 137438953472, 0, 0, 0, 0, 0]
def qLZ_14_odd_r2 : List ℤ := [-23138447166, 33887408836, 137438953472, 0, 0, 0, 0]
def qLZ_14_odd_r3 : List ℤ := [24846323705, 81387293614, 445038418061, 137438953472, 0, 0, 0]
def qLZ_14_odd_r4 : List ℤ := [5340424143, -370250530625, 478274309025, 152031938193, 137438953472, 0, 0]
def qLZ_14_odd_r5 : List ℤ := [20985210803, -48650215284, 973247963638, 298700457087, 60540701912, 137438953472, 0]
def qLZ_14_odd_r6 : List ℤ := [41543050777, 88508096905, 539844393860, 165367687698, 19970495192, 44838273874, 137438953472]
def qLZ_14_odd_arr : List (List ℤ) := [qLZ_14_odd_r0, qLZ_14_odd_r1, qLZ_14_odd_r2, qLZ_14_odd_r3, qLZ_14_odd_r4, qLZ_14_odd_r5, qLZ_14_odd_r6]
def qDZ_14_odd_arr : List ℤ := [82755882, 9461629, 1102656, 1345898, 213821, 102903, 97670]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_14_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨14, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 7 => matAt 14 qMat7 (qIdx_14_odd i) (qIdx_14_odd j))
      (fun i j : Fin 7 => (qLZ_14_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_14_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 7 => qNum ⟨14, by omega⟩ (qIdx_14_odd i) (qIdx_14_odd j))
      (fun i j : Fin 7 => (qLZ_14_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_14_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨14, by omega⟩ = matAt 14 qMat7 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_14_odd := by decide
  have hpar : ∀ i : Fin 7, (qIdx_14_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 7).any (fun i => qIdx_14_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_14_odd i == c)))
      then matAt 14 qMat7 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 7).any (fun i => qIdx_14_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_14_odd i == c)))
      then qNum ⟨14, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨14, by omega⟩ = matAt 14 qMat7 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_14_odd ∨ c ∉ Set.range qIdx_14_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨14, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 7).any (fun i => qIdx_14_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_14_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_14_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_24_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 24 qMat12 a b == matAt 24 qMat12 b a) && (if a.1 % 2 != b.1 % 2 then matAt 24 qMat12 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_24 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨24, by omega⟩ a b == qNum ⟨24, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨24, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨24, by omega⟩ = matAt 24 qMat12 := rfl
  rw [hq]; exact hQ_symm_par_24_raw
def qIdx_24_even : Fin 12 → Fin 35 := fun i => ([⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_24_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_24_even_r1 : List ℤ := [146727021405, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_24_even_r2 : List ℤ := [-252933484896, 164049531186, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_24_even_r3 : List ℤ := [-481210476612, 109485748487, 174378115555, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_24_even_r4 : List ℤ := [-1049688563378, -33757102229, 278184676414, 195206255719, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_24_even_r5 : List ℤ := [-1707611967250, -2723690376, 472118417308, 315798843651, 204909500071, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_24_even_r6 : List ℤ := [-918441741523, 49126137708, 272895394349, 168152206767, 102074547322, 33295159655, 137438953472, 0, 0, 0, 0, 0]
def qLZ_24_even_r7 : List ℤ := [-1047152571580, 2350068004, 291018837157, 193534885389, 125007014875, 36712880670, 61208437718, 137438953472, 0, 0, 0, 0]
def qLZ_24_even_r8 : List ℤ := [18415316788, -376193185984, -146140809363, 9365886813, 58327783415, -9323386623, -143287339426, 18192971676, 137438953472, 0, 0, 0]
def qLZ_24_even_r9 : List ℤ := [1046662710733, -512845282499, -482269397098, -176120382791, -42804582891, -48452683267, -254286957664, 6436735634, 109672422693, 137438953472, 0, 0]
def qLZ_24_even_r10 : List ℤ := [2398227165083, -760750310809, -949701069678, -417594718002, -164762282116, -101542331855, -425752094492, -5352905992, 159656220536, 174501157274, 137438953472, 0]
def qLZ_24_even_r11 : List ℤ := [930575085071, -104006099252, -296831881032, -168514193726, -94689446360, -34982985231, -92669797031, -11324288825, 19731357927, 25291994686, 9309815187, 137438953472]
def qLZ_24_even_arr : List (List ℤ) := [qLZ_24_even_r0, qLZ_24_even_r1, qLZ_24_even_r2, qLZ_24_even_r3, qLZ_24_even_r4, qLZ_24_even_r5, qLZ_24_even_r6, qLZ_24_even_r7, qLZ_24_even_r8, qLZ_24_even_r9, qLZ_24_even_r10, qLZ_24_even_r11]
def qDZ_24_even_arr : List ℤ := [414059, 5588718, 2601075, 468940, 868608, 227595, 44175, 92685, 429836, 222137, 225625, 4646]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_24_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨24, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 12 => matAt 24 qMat12 (qIdx_24_even i) (qIdx_24_even j))
      (fun i j : Fin 12 => (qLZ_24_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_24_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 12 => qNum ⟨24, by omega⟩ (qIdx_24_even i) (qIdx_24_even j))
      (fun i j : Fin 12 => (qLZ_24_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_24_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨24, by omega⟩ = matAt 24 qMat12 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_24_even := by decide
  have hpar : ∀ i : Fin 12, (qIdx_24_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 12).any (fun i => qIdx_24_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_24_even i == c)))
      then matAt 24 qMat12 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 12).any (fun i => qIdx_24_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_24_even i == c)))
      then qNum ⟨24, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨24, by omega⟩ = matAt 24 qMat12 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_24_even ∨ c ∉ Set.range qIdx_24_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨24, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 12).any (fun i => qIdx_24_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_24_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_24_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_24_odd : Fin 13 → Fin 35 := fun i => ([⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_24_odd_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_24_odd_r1 : List ℤ := [-25918882958, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_24_odd_r2 : List ℤ := [119980017982, 18480521165, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_24_odd_r3 : List ℤ := [-197539720335, -14974095106, -117400412840, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_24_odd_r4 : List ℤ := [-39939338331, -48061770992, -77085342176, 53679993048, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_24_odd_r5 : List ℤ := [-9560522034, -19571903142, 102839465668, 110102839847, 48313237184, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_24_odd_r6 : List ℤ := [-34395820412, 8059065498, 403685967092, 58701890592, 86071291750, 127597341830, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_24_odd_r7 : List ℤ := [24367940894, -32647086628, 38157626940, -124455320132, 91383055197, -50119524646, 54538865468, 137438953472, 0, 0, 0, 0, 0]
def qLZ_24_odd_r8 : List ℤ := [-37425791019, -9965533878, -65904576943, -11527625854, -89193438087, -19443555939, -22601212264, -34968268193, 137438953472, 0, 0, 0, 0]
def qLZ_24_odd_r9 : List ℤ := [-31899814044, 99772073316, 125152865552, 256691739043, -143647108221, 148751615271, -52204280863, -207299487797, 70163573353, 137438953472, 0, 0, 0]
def qLZ_24_odd_r10 : List ℤ := [-180319855404, 169704135639, 562848127362, -165914613267, 147668135204, 68200297550, 265021477834, 173014630221, 38418525120, -79943475001, 137438953472, 0, 0]
def qLZ_24_odd_r11 : List ℤ := [40760865438, 188199548154, 341464422658, -64097523953, -327602444086, 15071146044, 25031985692, -124604496762, 301664796659, 59970203251, 43792553648, 137438953472, 0]
def qLZ_24_odd_r12 : List ℤ := [-328050494185, -470768500609, -1754721169225, -84059924484, 1056620794464, -315997864966, -146709036902, 561672732606, -954956852039, -331564018670, -148769631181, -380589955273, 137438953472]
def qLZ_24_odd_arr : List (List ℤ) := [qLZ_24_odd_r0, qLZ_24_odd_r1, qLZ_24_odd_r2, qLZ_24_odd_r3, qLZ_24_odd_r4, qLZ_24_odd_r5, qLZ_24_odd_r6, qLZ_24_odd_r7, qLZ_24_odd_r8, qLZ_24_odd_r9, qLZ_24_odd_r10, qLZ_24_odd_r11, qLZ_24_odd_r12]
def qDZ_24_odd_arr : List ℤ := [29253947, 26904321, 7324077, 48264169, 28536330, 136039, 455688, 159320, 29586, 83908, 354697, 157358, 316505]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_24_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨24, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 13 => matAt 24 qMat12 (qIdx_24_odd i) (qIdx_24_odd j))
      (fun i j : Fin 13 => (qLZ_24_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_24_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 13 => qNum ⟨24, by omega⟩ (qIdx_24_odd i) (qIdx_24_odd j))
      (fun i j : Fin 13 => (qLZ_24_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_24_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨24, by omega⟩ = matAt 24 qMat12 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_24_odd := by decide
  have hpar : ∀ i : Fin 13, (qIdx_24_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 13).any (fun i => qIdx_24_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_24_odd i == c)))
      then matAt 24 qMat12 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 13).any (fun i => qIdx_24_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_24_odd i == c)))
      then qNum ⟨24, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨24, by omega⟩ = matAt 24 qMat12 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_24_odd ∨ c ∉ Set.range qIdx_24_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨24, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 13).any (fun i => qIdx_24_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_24_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_24_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_34_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 34 qMat17 a b == matAt 34 qMat17 b a) && (if a.1 % 2 != b.1 % 2 then matAt 34 qMat17 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_34 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨34, by omega⟩ a b == qNum ⟨34, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨34, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨34, by omega⟩ = matAt 34 qMat17 := rfl
  rw [hq]; exact hQ_symm_par_34_raw
def qIdx_34_even : Fin 18 → Fin 35 := fun i => ([⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_34_even_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_even_r1 : List ℤ := [386453072808, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_even_r2 : List ℤ := [276568515760, 185231904016, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_even_r3 : List ℤ := [134645469943, 172653346565, 231577083612, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_even_r4 : List ℤ := [74802554333, 413947199452, 369920524881, 379207659516, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_even_r5 : List ℤ := [-25935324224, 404761282626, 259151199467, 207052572578, 268681193475, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_even_r6 : List ℤ := [-103192526199, 386794614892, 304286142427, 275778601897, 281927381655, 190265736173, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_even_r7 : List ℤ := [-6020250335, 176785918469, 372462075448, 686043001843, 48080429164, -100633043083, 1279826248, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_even_r8 : List ℤ := [133288290098, -250701847847, 286157616918, 464291173548, -281527735958, -340279100984, -125184295453, 205663461998, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_even_r9 : List ℤ := [162637595162, -474814343973, 93423688177, 542034244430, -459760966112, -515513711983, -208005103279, 307439021081, 201126539252, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_even_r10 : List ℤ := [157910616266, -319612113693, 121782914727, 124230788246, -301630038149, -286659303806, -125047567382, 98388530217, 148100712027, 53815859227, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_even_r11 : List ℤ := [294679429990, -269001283266, 279242795712, -14307930739, -307838996624, -258361130148, -122174852548, 15444281829, 184204831526, 1065398576, 264726109155, 274877906944, 0, 0, 0, 0, 0, 0]
def qLZ_34_even_r12 : List ℤ := [105115476882, 11931348764, 132873057470, 170736039785, -55686922349, -82555247198, -30889332179, 57285127931, 47998570478, 23473180149, 30270609654, 9533533489, 274877906944, 0, 0, 0, 0, 0]
def qLZ_34_even_r13 : List ℤ := [-192823394044, 83626991508, 115656171125, 1214167794739, -278780665, -263113620350, -44227386973, 474576820925, 25701487582, 228505678620, -329638416380, -174519700407, 18567058594, 274877906944, 0, 0, 0, 0]
def qLZ_34_even_r14 : List ℤ := [-348756939641, -4971370264, -265055366049, 566332813384, 77670070251, -62261162976, 11262112329, 260802885613, -86065168959, 145253654728, -342243194535, -167764358370, -13813153611, 145761637945, 274877906944, 0, 0, 0]
def qLZ_34_even_r15 : List ℤ := [-424830072521, -286700428610, -250987414758, 801425030974, -111233712049, -278320884960, -65774982392, 401839242458, 1899083210, 217395079851, -326709741123, -177842384299, -13311622057, 168962509714, 196523633829, 274877906944, 0, 0]
def qLZ_34_even_r16 : List ℤ := [-177843641102, -25957269752, -515412137775, -1814068724308, 265345129803, 614525778319, 181474781418, -703104948901, -206629816942, -333092219748, 233893851650, 150998445741, -60013020033, -198489224524, -144985179410, -41623846993, 274877906944, 0]
def qLZ_34_even_r17 : List ℤ := [260311095431, 267918730122, -1004151104807, -2519105204271, 357532655360, 843399019763, 197630733187, -952794715259, -403083231781, -388902101633, 108933976039, 117357974587, -62473075829, -207294443200, -121450162108, -75152604144, 213864436170, 274877906944]
def qLZ_34_even_arr : List (List ℤ) := [qLZ_34_even_r0, qLZ_34_even_r1, qLZ_34_even_r2, qLZ_34_even_r3, qLZ_34_even_r4, qLZ_34_even_r5, qLZ_34_even_r6, qLZ_34_even_r7, qLZ_34_even_r8, qLZ_34_even_r9, qLZ_34_even_r10, qLZ_34_even_r11, qLZ_34_even_r12, qLZ_34_even_r13, qLZ_34_even_r14, qLZ_34_even_r15, qLZ_34_even_r16, qLZ_34_even_r17]
def qDZ_34_even_arr : List ℤ := [177380827, 64076042, 104011350, 5151566, 1455302, 803793, 431628, 1175777, 882275, 673193, 301430, 876731, 208946, 1345934, 381407, 673223, 446367, 721176]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_34_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨34, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 18 => matAt 34 qMat17 (qIdx_34_even i) (qIdx_34_even j))
      (fun i j : Fin 18 => (qLZ_34_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 18 => qDZ_34_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 18 => qNum ⟨34, by omega⟩ (qIdx_34_even i) (qIdx_34_even j))
      (fun i j : Fin 18 => (qLZ_34_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 18 => qDZ_34_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨34, by omega⟩ = matAt 34 qMat17 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_34_even := by decide
  have hpar : ∀ i : Fin 18, (qIdx_34_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 18).any (fun i => qIdx_34_even i == r)) ||
          !((List.finRange 18).any (fun i => qIdx_34_even i == c)))
      then matAt 34 qMat17 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 18).any (fun i => qIdx_34_even i == r)) ||
          !((List.finRange 18).any (fun i => qIdx_34_even i == c)))
      then qNum ⟨34, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨34, by omega⟩ = matAt 34 qMat17 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_34_even ∨ c ∉ Set.range qIdx_34_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨34, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 18).any (fun i => qIdx_34_even i == r)) ||
          !((List.finRange 18).any (fun i => qIdx_34_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_34_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_34_odd : Fin 17 → Fin 35 := fun i => ([⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_34_odd_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_odd_r1 : List ℤ := [175129318399, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_odd_r2 : List ℤ := [-151192209414, 21404232731, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_odd_r3 : List ℤ := [-170062831510, 80432665471, -49672686868, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_odd_r4 : List ℤ := [-4284369557, -69377720691, -116381400587, 1805283467417, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_odd_r5 : List ℤ := [-92012135556, -208943580827, 19792874240, -246314641645, 2953898101, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_odd_r6 : List ℤ := [-250421050361, 3900488686, -115961147678, -817506449871, 3803811158, 659476041204, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_odd_r7 : List ℤ := [29397042849, 64233101762, -148546749252, -306295617008, 1706991295, 234218632889, 102222418430, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_odd_r8 : List ℤ := [218617687276, 36763635004, -245467856568, 195064666838, 11960088408, -97881797142, -20043313130, 20930377930, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_odd_r9 : List ℤ := [205805943225, 7554879927, -125772684248, -320332799221, 54016804686, 449139845585, 157101740685, 136396066347, 1868889289, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def qLZ_34_odd_r10 : List ℤ := [81912653769, -303313645046, -141051483729, -1551359094992, 38449045369, 1287787288165, 376130895700, 260868524807, -33504421063, 386036788034, 274877906944, 0, 0, 0, 0, 0, 0]
def qLZ_34_odd_r11 : List ℤ := [-231426897480, -369640096041, -214664123842, 1192077282899, 261422477287, 445498027596, 93598246687, 33641688451, -3533011009, 86677463497, 61559705384, 274877906944, 0, 0, 0, 0, 0]
def qLZ_34_odd_r12 : List ℤ := [-246513077467, -277978529176, 74501685920, -463266285727, 38269636856, 554774028894, 131159935051, 48858594590, -38377327648, 102348290662, 99134529667, 51884343030, 274877906944, 0, 0, 0, 0]
def qLZ_34_odd_r13 : List ℤ := [-817379899, -59720791382, 161874543086, -1602542392179, -87493059344, 714437468681, 220341554607, 142920212442, -45902897822, 213130362597, 121572463690, -69915796734, 53198062324, 274877906944, 0, 0, 0]
def qLZ_34_odd_r14 : List ℤ := [91455758527, -35134226853, -539696448609, 1464540409202, 34252188013, -829128741312, -268851392100, -154073317325, 95314320870, -299731266535, -136175325703, 80237173513, -75771285830, -177362855531, 274877906944, 0, 0]
def qLZ_34_odd_r15 : List ℤ := [21410657752, -866855141569, -1801345186229, 3716833675929, 515159462261, -9162424520, -102855159299, -26518537681, 195430124012, -178514639362, -32520670186, 485308341513, -75137975415, -434374487971, 444493232310, 274877906944, 0]
def qLZ_34_odd_r16 : List ℤ := [-278689420834, 222317184520, 239274226602, 2085359270054, 7251228670, -1425698695040, -438863686291, -333376186361, 21748184834, -461373893974, -225137730552, 31362380174, -38121783165, -105407259720, 11734475188, -20262563275, 274877906944]
def qLZ_34_odd_arr : List (List ℤ) := [qLZ_34_odd_r0, qLZ_34_odd_r1, qLZ_34_odd_r2, qLZ_34_odd_r3, qLZ_34_odd_r4, qLZ_34_odd_r5, qLZ_34_odd_r6, qLZ_34_odd_r7, qLZ_34_odd_r8, qLZ_34_odd_r9, qLZ_34_odd_r10, qLZ_34_odd_r11, qLZ_34_odd_r12, qLZ_34_odd_r13, qLZ_34_odd_r14, qLZ_34_odd_r15, qLZ_34_odd_r16]
def qDZ_34_odd_arr : List ℤ := [236856733, 240017835, 128160747, 5633737, 246550724, 793802, 4650206, 348671, 666269, 511320, 989867, 906527, 335828, 334086, 614496, 1802856, 313428]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_34_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨34, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 17 => matAt 34 qMat17 (qIdx_34_odd i) (qIdx_34_odd j))
      (fun i j : Fin 17 => (qLZ_34_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_34_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 17 => qNum ⟨34, by omega⟩ (qIdx_34_odd i) (qIdx_34_odd j))
      (fun i j : Fin 17 => (qLZ_34_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_34_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨34, by omega⟩ = matAt 34 qMat17 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_34_odd := by decide
  have hpar : ∀ i : Fin 17, (qIdx_34_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 17).any (fun i => qIdx_34_odd i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_34_odd i == c)))
      then matAt 34 qMat17 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 17).any (fun i => qIdx_34_odd i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_34_odd i == c)))
      then qNum ⟨34, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨34, by omega⟩ = matAt 34 qMat17 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_34_odd ∨ c ∉ Set.range qIdx_34_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨34, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 17).any (fun i => qIdx_34_odd i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_34_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_34_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_44_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 44 qMat22 a b == matAt 44 qMat22 b a) && (if a.1 % 2 != b.1 % 2 then matAt 44 qMat22 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_44 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨44, by omega⟩ a b == qNum ⟨44, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨44, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨44, by omega⟩ = matAt 44 qMat22 := rfl
  rw [hq]; exact hQ_symm_par_44_raw
def qIdx_44_even : Fin 15 → Fin 35 := fun i => ([⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_44_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_even_r1 : List ℤ := [75199639454, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_even_r2 : List ℤ := [-239272415443, -112866295461, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_even_r3 : List ℤ := [-466855407845, -329582549020, 1129088773, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_even_r4 : List ℤ := [-897958761806, -644456224494, -82595184516, 302512148482, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_even_r5 : List ℤ := [-1490607088312, -940060389102, 159965453323, 318412373289, 91792261228, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_even_r6 : List ℤ := [-1907098827604, -1275438981613, -144266842049, 598159745313, 227063142671, 109260580565, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_even_r7 : List ℤ := [-2139078704848, -1440873817207, -223013652516, 703606560918, 274506922375, 116251494343, 155872368488, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_even_r8 : List ℤ := [-910855170084, -782562173610, -805873559560, 694843363318, 335208662546, -27060235402, 276754118429, 141881387895, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_44_even_r9 : List ℤ := [1293377885916, 451408888885, -1767333763080, 621907011666, 426006184940, -272892512493, 491118696113, 262788191914, 243167290185, 137438953472, 0, 0, 0, 0, 0]
def qLZ_44_even_r10 : List ℤ := [1854697863232, 922621656559, -1378949183686, 249265841855, 256220862870, -266851769386, 362775446108, 197658282791, 192392372228, 101225533636, 137438953472, 0, 0, 0, 0]
def qLZ_44_even_r11 : List ℤ := [5165389761613, 2787976958803, -2771323803591, 111075594519, 376637677766, -630539726400, 669221590340, 371106563902, 386337425437, 211242175791, 186148355361, 137438953472, 0, 0, 0]
def qLZ_44_even_r12 : List ℤ := [4772898875102, 2673792675084, -2130828600536, -134954165324, 214896901908, -536646008337, 487996491161, 274452238682, 298187502343, 168066802602, 156272400278, 63080942098, 137438953472, 0, 0]
def qLZ_44_even_r13 : List ℤ := [3255879977310, 1862552116467, -1350120307332, -153972608594, 118209255911, -353969305337, 311981511718, 176400003765, 191278690574, 110110855543, 111528690854, 43217719618, 49956330013, 137438953472, 0]
def qLZ_44_even_r14 : List ℤ := [2223048692067, 1306670053001, -718908523439, -213780805619, 15189123035, -220733098471, 143764595787, 83964301224, 101371204489, 60913785281, 62325479997, 27285795791, 32712730805, 25572065244, 137438953472]
def qLZ_44_even_arr : List (List ℤ) := [qLZ_44_even_r0, qLZ_44_even_r1, qLZ_44_even_r2, qLZ_44_even_r3, qLZ_44_even_r4, qLZ_44_even_r5, qLZ_44_even_r6, qLZ_44_even_r7, qLZ_44_even_r8, qLZ_44_even_r9, qLZ_44_even_r10, qLZ_44_even_r11, qLZ_44_even_r12, qLZ_44_even_r13, qLZ_44_even_r14]
def qDZ_44_even_arr : List ℤ := [178442, 146062, 419802, 7746117, 1380191, 701024, 1681766, 587187, 1249004, 1384080, 208168, 497482, 201775, 100656, 327344]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_44_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨44, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 15 => matAt 44 qMat22 (qIdx_44_even i) (qIdx_44_even j))
      (fun i j : Fin 15 => (qLZ_44_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_44_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 15 => qNum ⟨44, by omega⟩ (qIdx_44_even i) (qIdx_44_even j))
      (fun i j : Fin 15 => (qLZ_44_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_44_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨44, by omega⟩ = matAt 44 qMat22 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_44_even := by decide
  have hpar : ∀ i : Fin 15, (qIdx_44_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 15).any (fun i => qIdx_44_even i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_44_even i == c)))
      then matAt 44 qMat22 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 15).any (fun i => qIdx_44_even i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_44_even i == c)))
      then qNum ⟨44, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨44, by omega⟩ = matAt 44 qMat22 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_44_even ∨ c ∉ Set.range qIdx_44_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨44, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 15).any (fun i => qIdx_44_even i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_44_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_44_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_44_odd : Fin 15 → Fin 35 := fun i => ([⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_44_odd_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_odd_r1 : List ℤ := [-58619934273, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_odd_r2 : List ℤ := [94871056362, 4084424601, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_odd_r3 : List ℤ := [-64342244372, -33120127519, -251964494983, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_odd_r4 : List ℤ := [-29276054135, -47128573858, 167522471922, 120965961816, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_odd_r5 : List ℤ := [-70601906348, -17582044595, 59183897106, 49156464568, 36072187802, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_odd_r6 : List ℤ := [-28567063846, 15355111961, 104233727292, -13805136809, -99740200893, 350060994515, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_odd_r7 : List ℤ := [51927565853, 50839216241, 76218445156, 33867212360, -223433295331, 721486934512, 282225863864, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_44_odd_r8 : List ℤ := [102485703592, 65903828405, 610442074258, 88129084725, -864738142310, 3044297056266, 1173613649963, 469219735809, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_44_odd_r9 : List ℤ := [-57069634324, 35634574757, -102392709402, 135128291023, -210412249547, 772132662401, 295984366046, 144758115249, 13379177348, 137438953472, 0, 0, 0, 0, 0]
def qLZ_44_odd_r10 : List ℤ := [-117757900500, -45762053182, 19399490281, -21603516473, 165769212654, -434430628850, -177359683797, -92309486463, -4878991876, -34107681090, 137438953472, 0, 0, 0, 0]
def qLZ_44_odd_r11 : List ℤ := [-83401210284, -43476248952, -15661648565, -117545086029, 148160712072, -587369521112, -227475366840, -120934233467, -5379842641, -74427512000, 39194176358, 137438953472, 0, 0, 0]
def qLZ_44_odd_r12 : List ℤ := [79345000554, -29003005615, 66366808462, 39158782981, -194785306650, 657442566884, 256356998341, 108151929017, 30108832529, 10894274436, -12092063352, 2267360923, 137438953472, 0, 0]
def qLZ_44_odd_r13 : List ℤ := [240856402278, 105623689012, -598829830617, 162941278956, -932324591772, 2382134634813, 963795600122, 482419352552, 48637059827, 246635295359, -174336652710, -11272141360, 111673945125, 137438953472, 0]
def qLZ_44_odd_r14 : List ℤ := [-65104106708, -37467528566, -139042895688, -134203122654, 324101677247, -1228092849679, -472204381441, -212617253337, -35292615129, -71556579369, 24303380592, 35188932690, -13067393119, -1475072157, 137438953472]
def qLZ_44_odd_arr : List (List ℤ) := [qLZ_44_odd_r0, qLZ_44_odd_r1, qLZ_44_odd_r2, qLZ_44_odd_r3, qLZ_44_odd_r4, qLZ_44_odd_r5, qLZ_44_odd_r6, qLZ_44_odd_r7, qLZ_44_odd_r8, qLZ_44_odd_r9, qLZ_44_odd_r10, qLZ_44_odd_r11, qLZ_44_odd_r12, qLZ_44_odd_r13, qLZ_44_odd_r14]
def qDZ_44_odd_arr : List ℤ := [36979017, 110983911, 12134178, 79530243, 1324558, 305116, 4440006, 797030, 1711956, 215723, 145427, 171056, 175794, 1068469, 107892]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_44_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨44, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 15 => matAt 44 qMat22 (qIdx_44_odd i) (qIdx_44_odd j))
      (fun i j : Fin 15 => (qLZ_44_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_44_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 15 => qNum ⟨44, by omega⟩ (qIdx_44_odd i) (qIdx_44_odd j))
      (fun i j : Fin 15 => (qLZ_44_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_44_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨44, by omega⟩ = matAt 44 qMat22 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_44_odd := by decide
  have hpar : ∀ i : Fin 15, (qIdx_44_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 15).any (fun i => qIdx_44_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_44_odd i == c)))
      then matAt 44 qMat22 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 15).any (fun i => qIdx_44_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_44_odd i == c)))
      then qNum ⟨44, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨44, by omega⟩ = matAt 44 qMat22 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_44_odd ∨ c ∉ Set.range qIdx_44_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨44, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 15).any (fun i => qIdx_44_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_44_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_44_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_54_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 54 qMat27 a b == matAt 54 qMat27 b a) && (if a.1 % 2 != b.1 % 2 then matAt 54 qMat27 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_54 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨54, by omega⟩ a b == qNum ⟨54, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨54, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨54, by omega⟩ = matAt 54 qMat27 := rfl
  rw [hq]; exact hQ_symm_par_54_raw
def qIdx_54_even : Fin 13 → Fin 35 := fun i => ([⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_54_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_54_even_r1 : List ℤ := [80785840725, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_54_even_r2 : List ℤ := [-49583455845, -24947800018, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_54_even_r3 : List ℤ := [-142984698602, -71938578965, 34424874303, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_54_even_r4 : List ℤ := [-301708899305, -151801569310, 72642330996, 80424588694, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_54_even_r5 : List ℤ := [-211072742322, -106202015025, 50821596193, 56264073727, 73520541021, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_54_even_r6 : List ℤ := [-174201161449, -87647400380, 41943610811, 46435658054, 60676661835, 18574754964, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_54_even_r7 : List ℤ := [-109805156409, -55248772499, 26437125861, 29268439557, 38246668918, 11709143335, 29252876309, 137438953472, 0, 0, 0, 0, 0]
def qLZ_54_even_r8 : List ℤ := [214131342346, 107738220158, -51559069984, -57083394479, -74588741278, -22828702856, -57038879258, -26875848774, 137438953472, 0, 0, 0, 0]
def qLZ_54_even_r9 : List ℤ := [7697608507, 3877916877, -1856989447, -2055012560, -2686617170, -820897048, -2042533598, -948148909, 334585483, 137438953472, 0, 0, 0]
def qLZ_54_even_r10 : List ℤ := [-24886126712, -12520077901, 5989791358, 6632304496, 8665553568, 2653695439, 6633602923, 3137683076, -1037981103, -39671183, 137438953472, 0, 0]
def qLZ_54_even_r11 : List ℤ := [-335607856422, -168854672875, 80805820896, 89461301668, 116897100859, 35782964943, 89407709316, 42155239453, -14111104920, -700562981, 3408769851, 137438953472, 0]
def qLZ_54_even_r12 : List ℤ := [4721689514, 2375925907, -1135909727, -1258637604, -1644309519, -502467696, -1258068354, -593567693, 199952705, 8930508, -45901133, -522284347, 137438953472]
def qLZ_54_even_arr : List (List ℤ) := [qLZ_54_even_r0, qLZ_54_even_r1, qLZ_54_even_r2, qLZ_54_even_r3, qLZ_54_even_r4, qLZ_54_even_r5, qLZ_54_even_r6, qLZ_54_even_r7, qLZ_54_even_r8, qLZ_54_even_r9, qLZ_54_even_r10, qLZ_54_even_r11, qLZ_54_even_r12]
def qDZ_54_even_arr : List ℤ := [499414, 298411, 269547, 641079, 748141, 402434, 111164, 98419, 515922, 346223, 232170, 286131, 130360]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_54_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨54, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 13 => matAt 54 qMat27 (qIdx_54_even i) (qIdx_54_even j))
      (fun i j : Fin 13 => (qLZ_54_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_54_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 13 => qNum ⟨54, by omega⟩ (qIdx_54_even i) (qIdx_54_even j))
      (fun i j : Fin 13 => (qLZ_54_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_54_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨54, by omega⟩ = matAt 54 qMat27 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_54_even := by decide
  have hpar : ∀ i : Fin 13, (qIdx_54_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 13).any (fun i => qIdx_54_even i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_54_even i == c)))
      then matAt 54 qMat27 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 13).any (fun i => qIdx_54_even i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_54_even i == c)))
      then qNum ⟨54, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨54, by omega⟩ = matAt 54 qMat27 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_54_even ∨ c ∉ Set.range qIdx_54_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨54, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 13).any (fun i => qIdx_54_even i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_54_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_54_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_54_odd : Fin 12 → Fin 35 := fun i => ([⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_54_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_54_odd_r1 : List ℤ := [-119951786903, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_54_odd_r2 : List ℤ := [-93114414982, 25463661991, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_54_odd_r3 : List ℤ := [75948443944, -36332533078, -17269398462, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_54_odd_r4 : List ℤ := [-269000198579, 45099407575, 100065017269, -22869717322, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_54_odd_r5 : List ℤ := [-309144978060, 43729022662, 118804884609, -21192468615, 75223004196, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_54_odd_r6 : List ℤ := [505675587421, 75804183695, -264115643467, -57385270658, -211932978391, -165782251491, 68719476736, 0, 0, 0, 0, 0]
def qLZ_54_odd_r7 : List ℤ := [80088705814, 40334069192, -55276329208, -26778334167, -50665096704, -42578724994, 19199687011, 68719476736, 0, 0, 0, 0]
def qLZ_54_odd_r8 : List ℤ := [398685639032, -3775847910, -178008289626, -5610134553, -128698253068, -94126985837, 24251278359, 15073328337, 68719476736, 0, 0, 0]
def qLZ_54_odd_r9 : List ℤ := [347778777658, -15911611269, -149468380214, 3077509983, -104724203753, -74868951726, 16813123547, 9056468716, 10882103927, 68719476736, 0, 0]
def qLZ_54_odd_r10 : List ℤ := [-1080969365520, 248525524808, 370455672780, -134031869450, 205488588776, 118209481194, 17022660659, 37522534525, -21193159164, -134518805558, 68719476736, 0]
def qLZ_54_odd_r11 : List ℤ := [-110474045135, 26135815775, 37375338407, -14089945125, 20496228788, 11633072174, 2039905437, 4139073383, -2168460516, -13464533314, 6165827024, 68719476736]
def qLZ_54_odd_arr : List (List ℤ) := [qLZ_54_odd_r0, qLZ_54_odd_r1, qLZ_54_odd_r2, qLZ_54_odd_r3, qLZ_54_odd_r4, qLZ_54_odd_r5, qLZ_54_odd_r6, qLZ_54_odd_r7, qLZ_54_odd_r8, qLZ_54_odd_r9, qLZ_54_odd_r10, qLZ_54_odd_r11]
def qDZ_54_odd_arr : List ℤ := [697938, 4470732, 179690, 123587, 623329, 131169, 1312077, 78821, 170549, 26094, 325462, 9795]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_54_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨54, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 12 => matAt 54 qMat27 (qIdx_54_odd i) (qIdx_54_odd j))
      (fun i j : Fin 12 => (qLZ_54_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_54_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 12 => qNum ⟨54, by omega⟩ (qIdx_54_odd i) (qIdx_54_odd j))
      (fun i j : Fin 12 => (qLZ_54_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_54_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨54, by omega⟩ = matAt 54 qMat27 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_54_odd := by decide
  have hpar : ∀ i : Fin 12, (qIdx_54_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 12).any (fun i => qIdx_54_odd i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_54_odd i == c)))
      then matAt 54 qMat27 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 12).any (fun i => qIdx_54_odd i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_54_odd i == c)))
      then qNum ⟨54, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨54, by omega⟩ = matAt 54 qMat27 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_54_odd ∨ c ∉ Set.range qIdx_54_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨54, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 12).any (fun i => qIdx_54_odd i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_54_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_54_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_64_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 64 qMat32 a b == matAt 64 qMat32 b a) && (if a.1 % 2 != b.1 % 2 then matAt 64 qMat32 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_64 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨64, by omega⟩ a b == qNum ⟨64, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨64, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨64, by omega⟩ = matAt 64 qMat32 := rfl
  rw [hq]; exact hQ_symm_par_64_raw
def qIdx_64_even : Fin 10 → Fin 35 := fun i => ([⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_64_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_64_even_r1 : List ℤ := [-3684342, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_64_even_r2 : List ℤ := [-2626194, 2123949, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_64_even_r3 : List ℤ := [6224657, -4426716, -92093, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_64_even_r4 : List ℤ := [-7826785, 5472878, 2040593, -2366328, 137438953472, 0, 0, 0, 0, 0]
def qLZ_64_even_r5 : List ℤ := [-3962668, 2504494, 795315, -1350286, 7312664, 137438953472, 0, 0, 0, 0]
def qLZ_64_even_r6 : List ℤ := [2628210, 2571095, -1645291, -65402, -4119848, -2428491, 137438953472, 0, 0, 0]
def qLZ_64_even_r7 : List ℤ := [-1024162, 1556772, 638724, 102961, 2029783, -369329, 775504, 137438953472, 0, 0]
def qLZ_64_even_r8 : List ℤ := [124426, 4512530, 174302, -331604, 3730882, 857437, 2081593, 247046, 137438953472, 0]
def qLZ_64_even_r9 : List ℤ := [-3106232, -1942380, -1317579, -1130672, 4251374, 3047514, -6241596, -3039811, 141239, 137438953472]
def qLZ_64_even_arr : List (List ℤ) := [qLZ_64_even_r0, qLZ_64_even_r1, qLZ_64_even_r2, qLZ_64_even_r3, qLZ_64_even_r4, qLZ_64_even_r5, qLZ_64_even_r6, qLZ_64_even_r7, qLZ_64_even_r8, qLZ_64_even_r9]
def qDZ_64_even_arr : List ℤ := [393499, 242692, 309853, 456751, 107187, 136693, 145207, 148715, 208479, 193093]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_64_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨64, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 10 => matAt 64 qMat32 (qIdx_64_even i) (qIdx_64_even j))
      (fun i j : Fin 10 => (qLZ_64_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_64_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 10 => qNum ⟨64, by omega⟩ (qIdx_64_even i) (qIdx_64_even j))
      (fun i j : Fin 10 => (qLZ_64_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_64_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨64, by omega⟩ = matAt 64 qMat32 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_64_even := by decide
  have hpar : ∀ i : Fin 10, (qIdx_64_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 10).any (fun i => qIdx_64_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_64_even i == c)))
      then matAt 64 qMat32 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 10).any (fun i => qIdx_64_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_64_even i == c)))
      then qNum ⟨64, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨64, by omega⟩ = matAt 64 qMat32 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_64_even ∨ c ∉ Set.range qIdx_64_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨64, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 10).any (fun i => qIdx_64_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_64_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_64_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_64_odd : Fin 10 → Fin 35 := fun i => ([⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_64_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_64_odd_r1 : List ℤ := [23853255484, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_64_odd_r2 : List ℤ := [-36971852887, -23293043455, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_64_odd_r3 : List ℤ := [33934176452, 21387597539, -9792538958, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_64_odd_r4 : List ℤ := [45245238869, 28479082963, -13040524096, 17037062602, 68719476736, 0, 0, 0, 0, 0]
def qLZ_64_odd_r5 : List ℤ := [-95414235006, -60102104409, 27526481368, -35985417557, -56433867021, 68719476736, 0, 0, 0, 0]
def qLZ_64_odd_r6 : List ℤ := [-45414814605, -28604421190, 13097137597, -17127535146, -26871293591, 9766340144, 68719476736, 0, 0, 0]
def qLZ_64_odd_r7 : List ℤ := [-54337675814, -34229319107, 15674080924, -20496848497, -32142156202, 11686571527, 11109451697, 68719476736, 0, 0]
def qLZ_64_odd_r8 : List ℤ := [-162551943943, -102383861626, 46872825540, -61294587267, -96204737497, 34950836865, 33229368004, 98393919670, 68719476736, 0]
def qLZ_64_odd_r9 : List ℤ := [-31420288222, -19789076435, 9060154676, -11843905985, -18599584107, 6755768056, 6422394728, 19008901591, 5830815871, 68719476736]
def qLZ_64_odd_arr : List (List ℤ) := [qLZ_64_odd_r0, qLZ_64_odd_r1, qLZ_64_odd_r2, qLZ_64_odd_r3, qLZ_64_odd_r4, qLZ_64_odd_r5, qLZ_64_odd_r6, qLZ_64_odd_r7, qLZ_64_odd_r8, qLZ_64_odd_r9]
def qDZ_64_odd_arr : List ℤ := [4778216, 94317, 249430, 147922, 102319, 362246, 127204, 44451, 226525, 109664]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_64_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨64, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 10 => matAt 64 qMat32 (qIdx_64_odd i) (qIdx_64_odd j))
      (fun i j : Fin 10 => (qLZ_64_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_64_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 10 => qNum ⟨64, by omega⟩ (qIdx_64_odd i) (qIdx_64_odd j))
      (fun i j : Fin 10 => (qLZ_64_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_64_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨64, by omega⟩ = matAt 64 qMat32 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_64_odd := by decide
  have hpar : ∀ i : Fin 10, (qIdx_64_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 10).any (fun i => qIdx_64_odd i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_64_odd i == c)))
      then matAt 64 qMat32 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 10).any (fun i => qIdx_64_odd i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_64_odd i == c)))
      then qNum ⟨64, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨64, by omega⟩ = matAt 64 qMat32 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_64_odd ∨ c ∉ Set.range qIdx_64_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨64, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 10).any (fun i => qIdx_64_odd i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_64_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_64_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_74_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 74 qMat37 a b == matAt 74 qMat37 b a) && (if a.1 % 2 != b.1 % 2 then matAt 74 qMat37 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_74 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨74, by omega⟩ a b == qNum ⟨74, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨74, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨74, by omega⟩ = matAt 74 qMat37 := rfl
  rw [hq]; exact hQ_symm_par_74_raw
def qIdx_74_even : Fin 8 → Fin 35 := fun i => ([⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_74_even_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_74_even_r1 : List ℤ := [-1214029, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_74_even_r2 : List ℤ := [1671059, -535650, 68719476736, 0, 0, 0, 0, 0]
def qLZ_74_even_r3 : List ℤ := [2732554, -1997585, 831087, 68719476736, 0, 0, 0, 0]
def qLZ_74_even_r4 : List ℤ := [-5213874, 2639886, -1414982, -2089070, 68719476736, 0, 0, 0]
def qLZ_74_even_r5 : List ℤ := [-2440890, 1472711, -703803, -684295, 1340985, 68719476736, 0, 0]
def qLZ_74_even_r6 : List ℤ := [909753, 77626, 223626, 849328, -927206, -356140, 68719476736, 0]
def qLZ_74_even_r7 : List ℤ := [-2837495, 1174147, -898527, -833308, 2315334, 3650660, -1223829, 68719476736]
def qLZ_74_even_arr : List (List ℤ) := [qLZ_74_even_r0, qLZ_74_even_r1, qLZ_74_even_r2, qLZ_74_even_r3, qLZ_74_even_r4, qLZ_74_even_r5, qLZ_74_even_r6, qLZ_74_even_r7]
def qDZ_74_even_arr : List ℤ := [107460, 88720, 306633, 299185, 333709, 80240, 156511, 209759]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_74_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨74, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 8 => matAt 74 qMat37 (qIdx_74_even i) (qIdx_74_even j))
      (fun i j : Fin 8 => (qLZ_74_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_74_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 8 => qNum ⟨74, by omega⟩ (qIdx_74_even i) (qIdx_74_even j))
      (fun i j : Fin 8 => (qLZ_74_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_74_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨74, by omega⟩ = matAt 74 qMat37 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_74_even := by decide
  have hpar : ∀ i : Fin 8, (qIdx_74_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 8).any (fun i => qIdx_74_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_74_even i == c)))
      then matAt 74 qMat37 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 8).any (fun i => qIdx_74_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_74_even i == c)))
      then qNum ⟨74, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨74, by omega⟩ = matAt 74 qMat37 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_74_even ∨ c ∉ Set.range qIdx_74_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨74, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 8).any (fun i => qIdx_74_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_74_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_74_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_74_odd : Fin 7 → Fin 35 := fun i => ([⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_74_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_74_odd_r1 : List ℤ := [3885799, 68719476736, 0, 0, 0, 0, 0]
def qLZ_74_odd_r2 : List ℤ := [-479776, -719552, 68719476736, 0, 0, 0, 0]
def qLZ_74_odd_r3 : List ℤ := [-2733270, 173448, -323344, 68719476736, 0, 0, 0]
def qLZ_74_odd_r4 : List ℤ := [-538113, -1182560, -4683363, 632181, 68719476736, 0, 0]
def qLZ_74_odd_r5 : List ℤ := [-7228270, -3806008, -3449949, 2228229, 7232632, 68719476736, 0]
def qLZ_74_odd_r6 : List ℤ := [-2071975, -511730, 787984, 621019, 228462, 4177297, 68719476736]
def qLZ_74_odd_arr : List (List ℤ) := [qLZ_74_odd_r0, qLZ_74_odd_r1, qLZ_74_odd_r2, qLZ_74_odd_r3, qLZ_74_odd_r4, qLZ_74_odd_r5, qLZ_74_odd_r6]
def qDZ_74_odd_arr : List ℤ := [303318, 286283, 105229, 257425, 135004, 82813, 106230]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_74_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨74, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 7 => matAt 74 qMat37 (qIdx_74_odd i) (qIdx_74_odd j))
      (fun i j : Fin 7 => (qLZ_74_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_74_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 7 => qNum ⟨74, by omega⟩ (qIdx_74_odd i) (qIdx_74_odd j))
      (fun i j : Fin 7 => (qLZ_74_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_74_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨74, by omega⟩ = matAt 74 qMat37 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_74_odd := by decide
  have hpar : ∀ i : Fin 7, (qIdx_74_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 7).any (fun i => qIdx_74_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_74_odd i == c)))
      then matAt 74 qMat37 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 7).any (fun i => qIdx_74_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_74_odd i == c)))
      then qNum ⟨74, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨74, by omega⟩ = matAt 74 qMat37 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_74_odd ∨ c ∉ Set.range qIdx_74_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨74, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 7).any (fun i => qIdx_74_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_74_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_74_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_84_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 84 qMat42 a b == matAt 84 qMat42 b a) && (if a.1 % 2 != b.1 % 2 then matAt 84 qMat42 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_84 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨84, by omega⟩ a b == qNum ⟨84, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨84, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨84, by omega⟩ = matAt 84 qMat42 := rfl
  rw [hq]; exact hQ_symm_par_84_raw
def qIdx_84_even : Fin 5 → Fin 35 := fun i => ([⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_84_even_r0 : List ℤ := [68719476736, 0, 0, 0, 0]
def qLZ_84_even_r1 : List ℤ := [-120324, 68719476736, 0, 0, 0]
def qLZ_84_even_r2 : List ℤ := [-406529, 219328, 68719476736, 0, 0]
def qLZ_84_even_r3 : List ℤ := [343909, -393726, -43186, 68719476736, 0]
def qLZ_84_even_r4 : List ℤ := [-66691, 117796, 299017, -577253, 68719476736]
def qLZ_84_even_arr : List (List ℤ) := [qLZ_84_even_r0, qLZ_84_even_r1, qLZ_84_even_r2, qLZ_84_even_r3, qLZ_84_even_r4]
def qDZ_84_even_arr : List ℤ := [212288, 327809, 265810, 83590, 133549]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_84_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨84, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 5 => matAt 84 qMat42 (qIdx_84_even i) (qIdx_84_even j))
      (fun i j : Fin 5 => (qLZ_84_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_84_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 5 => qNum ⟨84, by omega⟩ (qIdx_84_even i) (qIdx_84_even j))
      (fun i j : Fin 5 => (qLZ_84_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_84_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨84, by omega⟩ = matAt 84 qMat42 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_84_even := by decide
  have hpar : ∀ i : Fin 5, (qIdx_84_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 5).any (fun i => qIdx_84_even i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_84_even i == c)))
      then matAt 84 qMat42 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 5).any (fun i => qIdx_84_even i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_84_even i == c)))
      then qNum ⟨84, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨84, by omega⟩ = matAt 84 qMat42 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_84_even ∨ c ∉ Set.range qIdx_84_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨84, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 5).any (fun i => qIdx_84_even i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_84_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_84_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_84_odd : Fin 5 → Fin 35 := fun i => ([⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_84_odd_r0 : List ℤ := [34359738368, 0, 0, 0, 0]
def qLZ_84_odd_r1 : List ℤ := [-957370, 34359738368, 0, 0, 0]
def qLZ_84_odd_r2 : List ℤ := [2829822, -1711892, 34359738368, 0, 0]
def qLZ_84_odd_r3 : List ℤ := [-2643497, 1769965, 1462439, 34359738368, 0]
def qLZ_84_odd_r4 : List ℤ := [-521631, 460574, -614751, -412436, 34359738368]
def qLZ_84_odd_arr : List (List ℤ) := [qLZ_84_odd_r0, qLZ_84_odd_r1, qLZ_84_odd_r2, qLZ_84_odd_r3, qLZ_84_odd_r4]
def qDZ_84_odd_arr : List ℤ := [53015, 75549, 95239, 38741, 55966]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_84_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨84, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 5 => matAt 84 qMat42 (qIdx_84_odd i) (qIdx_84_odd j))
      (fun i j : Fin 5 => (qLZ_84_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_84_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 5 => qNum ⟨84, by omega⟩ (qIdx_84_odd i) (qIdx_84_odd j))
      (fun i j : Fin 5 => (qLZ_84_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_84_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨84, by omega⟩ = matAt 84 qMat42 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_84_odd := by decide
  have hpar : ∀ i : Fin 5, (qIdx_84_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 5).any (fun i => qIdx_84_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_84_odd i == c)))
      then matAt 84 qMat42 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 5).any (fun i => qIdx_84_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_84_odd i == c)))
      then qNum ⟨84, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨84, by omega⟩ = matAt 84 qMat42 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_84_odd ∨ c ∉ Set.range qIdx_84_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨84, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 5).any (fun i => qIdx_84_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_84_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_84_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_94_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 94 qMat47 a b == matAt 94 qMat47 b a) && (if a.1 % 2 != b.1 % 2 then matAt 94 qMat47 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_94 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨94, by omega⟩ a b == qNum ⟨94, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨94, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨94, by omega⟩ = matAt 94 qMat47 := rfl
  rw [hq]; exact hQ_symm_par_94_raw
def qIdx_94_even : Fin 3 → Fin 35 := fun i => ([⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_94_even_r0 : List ℤ := [34359738368, 0, 0]
def qLZ_94_even_r1 : List ℤ := [189436, 34359738368, 0]
def qLZ_94_even_r2 : List ℤ := [-509574, -1170633, 34359738368]
def qLZ_94_even_arr : List (List ℤ) := [qLZ_94_even_r0, qLZ_94_even_r1, qLZ_94_even_r2]
def qDZ_94_even_arr : List ℤ := [50393, 44757, 158706]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_94_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨94, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 3 => matAt 94 qMat47 (qIdx_94_even i) (qIdx_94_even j))
      (fun i j : Fin 3 => (qLZ_94_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_94_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 3 => qNum ⟨94, by omega⟩ (qIdx_94_even i) (qIdx_94_even j))
      (fun i j : Fin 3 => (qLZ_94_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_94_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨94, by omega⟩ = matAt 94 qMat47 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_94_even := by decide
  have hpar : ∀ i : Fin 3, (qIdx_94_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 3).any (fun i => qIdx_94_even i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_94_even i == c)))
      then matAt 94 qMat47 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 3).any (fun i => qIdx_94_even i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_94_even i == c)))
      then qNum ⟨94, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨94, by omega⟩ = matAt 94 qMat47 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_94_even ∨ c ∉ Set.range qIdx_94_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨94, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 3).any (fun i => qIdx_94_even i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_94_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_94_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_94_odd : Fin 2 → Fin 35 := fun i => ([⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_94_odd_r0 : List ℤ := [8589934592, 0]
def qLZ_94_odd_r1 : List ℤ := [225798, 8589934592]
def qLZ_94_odd_arr : List (List ℤ) := [qLZ_94_odd_r0, qLZ_94_odd_r1]
def qDZ_94_odd_arr : List ℤ := [10585, 22222]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_94_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨94, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 2 => matAt 94 qMat47 (qIdx_94_odd i) (qIdx_94_odd j))
      (fun i j : Fin 2 => (qLZ_94_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_94_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 2 => qNum ⟨94, by omega⟩ (qIdx_94_odd i) (qIdx_94_odd j))
      (fun i j : Fin 2 => (qLZ_94_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_94_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨94, by omega⟩ = matAt 94 qMat47 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_94_odd := by decide
  have hpar : ∀ i : Fin 2, (qIdx_94_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 2).any (fun i => qIdx_94_odd i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_94_odd i == c)))
      then matAt 94 qMat47 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 2).any (fun i => qIdx_94_odd i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_94_odd i == c)))
      then qNum ⟨94, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨94, by omega⟩ = matAt 94 qMat47 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_94_odd ∨ c ∉ Set.range qIdx_94_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨94, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 2).any (fun i => qIdx_94_odd i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_94_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_94_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

end PIQEC.Lower.N34
