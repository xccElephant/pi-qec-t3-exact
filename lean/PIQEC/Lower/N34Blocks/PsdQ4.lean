import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_8_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 8 qMat4 a b == matAt 8 qMat4 b a) && (if a.1 % 2 != b.1 % 2 then matAt 8 qMat4 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_8 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨8, by omega⟩ a b == qNum ⟨8, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨8, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨8, by omega⟩ = matAt 8 qMat4 := rfl
  rw [hq]; exact hQ_symm_par_8_raw
def qIdx_8_even : Fin 4 → Fin 35 := fun i => ([⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_8_even_r0 : List ℤ := [274877906944, 0, 0, 0]
def qLZ_8_even_r1 : List ℤ := [-466059899989, 274877906944, 0, 0]
def qLZ_8_even_r2 : List ℤ := [-171487607099, 67504114471, 274877906944, 0]
def qLZ_8_even_r3 : List ℤ := [20334589429, -7999379972, -9411785282, 274877906944]
def qLZ_8_even_arr : List (List ℤ) := [qLZ_8_even_r0, qLZ_8_even_r1, qLZ_8_even_r2, qLZ_8_even_r3]
def qDZ_8_even_arr : List ℤ := [2478756, 466656, 48610, 32856]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_8_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨8, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 4 => matAt 8 qMat4 (qIdx_8_even i) (qIdx_8_even j))
      (fun i j : Fin 4 => (qLZ_8_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_8_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 4 => qNum ⟨8, by omega⟩ (qIdx_8_even i) (qIdx_8_even j))
      (fun i j : Fin 4 => (qLZ_8_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_8_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨8, by omega⟩ = matAt 8 qMat4 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_8_even := by decide
  have hpar : ∀ i : Fin 4, (qIdx_8_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 4).any (fun i => qIdx_8_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_8_even i == c)))
      then matAt 8 qMat4 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 4).any (fun i => qIdx_8_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_8_even i == c)))
      then qNum ⟨8, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨8, by omega⟩ = matAt 8 qMat4 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_8_even ∨ c ∉ Set.range qIdx_8_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨8, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 4).any (fun i => qIdx_8_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_8_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_8_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_8_odd : Fin 5 → Fin 35 := fun i => ([⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_8_odd_r0 : List ℤ := [137438953472, 0, 0, 0, 0]
def qLZ_8_odd_r1 : List ℤ := [-81044489247, 137438953472, 0, 0, 0]
def qLZ_8_odd_r2 : List ℤ := [195510239689, -493151516730, 137438953472, 0, 0]
def qLZ_8_odd_r3 : List ℤ := [-317193234054, -956136991107, 270242320801, 137438953472, 0]
def qLZ_8_odd_r4 : List ℤ := [-316339821887, 350960138356, -76495937627, 13236481385, 137438953472]
def qLZ_8_odd_arr : List (List ℤ) := [qLZ_8_odd_r0, qLZ_8_odd_r1, qLZ_8_odd_r2, qLZ_8_odd_r3, qLZ_8_odd_r4]
def qDZ_8_odd_arr : List ℤ := [6341500, 177406, 296198, 606419, 23841]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_8_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨8, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 5 => matAt 8 qMat4 (qIdx_8_odd i) (qIdx_8_odd j))
      (fun i j : Fin 5 => (qLZ_8_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_8_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 5 => qNum ⟨8, by omega⟩ (qIdx_8_odd i) (qIdx_8_odd j))
      (fun i j : Fin 5 => (qLZ_8_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_8_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨8, by omega⟩ = matAt 8 qMat4 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_8_odd := by decide
  have hpar : ∀ i : Fin 5, (qIdx_8_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 5).any (fun i => qIdx_8_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_8_odd i == c)))
      then matAt 8 qMat4 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 5).any (fun i => qIdx_8_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_8_odd i == c)))
      then qNum ⟨8, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨8, by omega⟩ = matAt 8 qMat4 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_8_odd ∨ c ∉ Set.range qIdx_8_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨8, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 5).any (fun i => qIdx_8_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_8_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_8_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_18_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 18 qMat9 a b == matAt 18 qMat9 b a) && (if a.1 % 2 != b.1 % 2 then matAt 18 qMat9 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_18 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨18, by omega⟩ a b == qNum ⟨18, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨18, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨18, by omega⟩ = matAt 18 qMat9 := rfl
  rw [hq]; exact hQ_symm_par_18_raw
def qIdx_18_even : Fin 10 → Fin 35 := fun i => ([⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_18_even_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_18_even_r1 : List ℤ := [-5244073448, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_18_even_r2 : List ℤ := [-252954753043, -456410941098, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def qLZ_18_even_r3 : List ℤ := [-246103339137, 151284525739, -128470358307, 274877906944, 0, 0, 0, 0, 0, 0]
def qLZ_18_even_r4 : List ℤ := [-338531894809, 481931727993, -336374716923, 378735686106, 274877906944, 0, 0, 0, 0, 0]
def qLZ_18_even_r5 : List ℤ := [-69278260604, 270953538594, -216096121384, 181427018824, 114289607006, 274877906944, 0, 0, 0, 0]
def qLZ_18_even_r6 : List ℤ := [64561019594, -793095737908, 400709144436, -232487145638, -160517338284, -52803751874, 274877906944, 0, 0, 0]
def qLZ_18_even_r7 : List ℤ := [754389384226, -802234090160, 446722693065, -609435124941, -374402065747, -53611402568, 106119714511, 274877906944, 0, 0]
def qLZ_18_even_r8 : List ℤ := [196602504829, 330910129406, -209023060124, 30850409861, 30697454862, 97819714604, -25271057877, 30993757139, 274877906944, 0]
def qLZ_18_even_r9 : List ℤ := [-706844805648, -9487062536, -61711892591, 405590162476, 229903536763, 32508139898, 16890270268, -106747481360, -191145314045, 274877906944]
def qLZ_18_even_arr : List (List ℤ) := [qLZ_18_even_r0, qLZ_18_even_r1, qLZ_18_even_r2, qLZ_18_even_r3, qLZ_18_even_r4, qLZ_18_even_r5, qLZ_18_even_r6, qLZ_18_even_r7, qLZ_18_even_r8, qLZ_18_even_r9]
def qDZ_18_even_arr : List ℤ := [1130420, 697279, 1611886, 1127265, 814905, 103360, 497603, 636884, 99619, 220518]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_18_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨18, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 10 => matAt 18 qMat9 (qIdx_18_even i) (qIdx_18_even j))
      (fun i j : Fin 10 => (qLZ_18_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_18_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 10 => qNum ⟨18, by omega⟩ (qIdx_18_even i) (qIdx_18_even j))
      (fun i j : Fin 10 => (qLZ_18_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_18_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨18, by omega⟩ = matAt 18 qMat9 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_18_even := by decide
  have hpar : ∀ i : Fin 10, (qIdx_18_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 10).any (fun i => qIdx_18_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_18_even i == c)))
      then matAt 18 qMat9 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 10).any (fun i => qIdx_18_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_18_even i == c)))
      then qNum ⟨18, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨18, by omega⟩ = matAt 18 qMat9 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_18_even ∨ c ∉ Set.range qIdx_18_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨18, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 10).any (fun i => qIdx_18_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_18_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_18_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_18_odd : Fin 9 → Fin 35 := fun i => ([⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_18_odd_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_18_odd_r1 : List ℤ := [404273763663, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def qLZ_18_odd_r2 : List ℤ := [43746525904, 28174044715, 274877906944, 0, 0, 0, 0, 0, 0]
def qLZ_18_odd_r3 : List ℤ := [60726636587, 130207772552, 40730867116, 274877906944, 0, 0, 0, 0, 0]
def qLZ_18_odd_r4 : List ℤ := [18061060639, 240644977351, -33155587954, -510452531839, 274877906944, 0, 0, 0, 0]
def qLZ_18_odd_r5 : List ℤ := [-115462175200, 273190780682, 59252200231, -1984503051526, 956672405340, 274877906944, 0, 0, 0]
def qLZ_18_odd_r6 : List ℤ := [-94532932890, 329476767876, 408788338088, -5057992017070, 1971620112704, 479470267639, 274877906944, 0, 0]
def qLZ_18_odd_r7 : List ℤ := [-26399956255, 417859173193, -232272424891, 1521948657879, 448206678371, 442893671508, -430867827215, 274877906944, 0]
def qLZ_18_odd_r8 : List ℤ := [-18629869107, -48361802771, 366360821011, -3804495373686, 328482460867, -396365315351, 601907931544, -351306884885, 274877906944]
def qLZ_18_odd_arr : List (List ℤ) := [qLZ_18_odd_r0, qLZ_18_odd_r1, qLZ_18_odd_r2, qLZ_18_odd_r3, qLZ_18_odd_r4, qLZ_18_odd_r5, qLZ_18_odd_r6, qLZ_18_odd_r7, qLZ_18_odd_r8]
def qDZ_18_odd_arr : List ℤ := [186522699, 63204203, 67254978, 142404, 11183453, 1913155, 1578364, 4965873, 350539]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_18_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨18, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 9 => matAt 18 qMat9 (qIdx_18_odd i) (qIdx_18_odd j))
      (fun i j : Fin 9 => (qLZ_18_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_18_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 9 => qNum ⟨18, by omega⟩ (qIdx_18_odd i) (qIdx_18_odd j))
      (fun i j : Fin 9 => (qLZ_18_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_18_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨18, by omega⟩ = matAt 18 qMat9 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_18_odd := by decide
  have hpar : ∀ i : Fin 9, (qIdx_18_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 9).any (fun i => qIdx_18_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_18_odd i == c)))
      then matAt 18 qMat9 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 9).any (fun i => qIdx_18_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_18_odd i == c)))
      then qNum ⟨18, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨18, by omega⟩ = matAt 18 qMat9 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_18_odd ∨ c ∉ Set.range qIdx_18_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨18, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 9).any (fun i => qIdx_18_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_18_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_18_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_28_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 28 qMat14 a b == matAt 28 qMat14 b a) && (if a.1 % 2 != b.1 % 2 then matAt 28 qMat14 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_28 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨28, by omega⟩ a b == qNum ⟨28, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨28, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨28, by omega⟩ = matAt 28 qMat14 := rfl
  rw [hq]; exact hQ_symm_par_28_raw
def qIdx_28_even : Fin 14 → Fin 35 := fun i => ([⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_28_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_28_even_r1 : List ℤ := [70701785325, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_28_even_r2 : List ℤ := [213852527333, 428040516320, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_28_even_r3 : List ℤ := [231467434236, 579920359458, 355502634457, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_28_even_r4 : List ℤ := [374161047289, 423431647465, 559080922902, 335287237633, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_28_even_r5 : List ℤ := [314472952379, 96037049726, 405632658250, 349531706214, 201633301256, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_28_even_r6 : List ℤ := [340450708551, -235749561996, 621048675560, 558494899805, 311204260116, 170604252178, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_28_even_r7 : List ℤ := [257370923603, -759948002727, 316189340496, 579114887634, 445739615966, 351061799505, 22081707734, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_28_even_r8 : List ℤ := [91045687433, -463275583900, 449082984072, 744342864357, 537428600779, 514666235472, -169338768977, 184630095044, 137438953472, 0, 0, 0, 0, 0]
def qLZ_28_even_r9 : List ℤ := [23757815106, 664368322200, 235081690798, 434585144619, 336319761715, 489038023216, -456091330665, 226935433431, 210463561854, 137438953472, 0, 0, 0, 0]
def qLZ_28_even_r10 : List ℤ := [9539285005, 1534027558687, 7380664167, -15506469813, 5558348500, 246195034955, -520714257701, 158660878268, 195381261818, 124196509811, 137438953472, 0, 0, 0]
def qLZ_28_even_r11 : List ℤ := [158172279547, 2500770803058, -485337882048, -570441167894, -295660560954, 93657124539, -690330503433, 145988283589, 170951263981, 153941015105, 126374435094, 137438953472, 0, 0]
def qLZ_28_even_r12 : List ℤ := [17529824757, 410945963139, -449522378421, -342949491025, -134412642752, -8973255782, -163868063179, 41964848086, 5700448606, 27448595741, 30847912180, 51478645760, 137438953472, 0]
def qLZ_28_even_r13 : List ℤ := [152117825881, -1771395739542, -1131956798215, -502359413554, -16061338734, -57977924852, 265996021708, -640893924, -238391129057, -101396461341, -40420867458, 105170779779, 452426194519, 137438953472]
def qLZ_28_even_arr : List (List ℤ) := [qLZ_28_even_r0, qLZ_28_even_r1, qLZ_28_even_r2, qLZ_28_even_r3, qLZ_28_even_r4, qLZ_28_even_r5, qLZ_28_even_r6, qLZ_28_even_r7, qLZ_28_even_r8, qLZ_28_even_r9, qLZ_28_even_r10, qLZ_28_even_r11, qLZ_28_even_r12, qLZ_28_even_r13]
def qDZ_28_even_arr : List ℤ := [23291017, 2780639, 2324514, 1666377, 4603118, 624949, 241502, 386549, 1655077, 699776, 343892, 584586, 71271, 442750]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_28_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨28, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 14 => matAt 28 qMat14 (qIdx_28_even i) (qIdx_28_even j))
      (fun i j : Fin 14 => (qLZ_28_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_28_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 14 => qNum ⟨28, by omega⟩ (qIdx_28_even i) (qIdx_28_even j))
      (fun i j : Fin 14 => (qLZ_28_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_28_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨28, by omega⟩ = matAt 28 qMat14 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_28_even := by decide
  have hpar : ∀ i : Fin 14, (qIdx_28_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 14).any (fun i => qIdx_28_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_28_even i == c)))
      then matAt 28 qMat14 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 14).any (fun i => qIdx_28_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_28_even i == c)))
      then qNum ⟨28, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨28, by omega⟩ = matAt 28 qMat14 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_28_even ∨ c ∉ Set.range qIdx_28_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨28, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 14).any (fun i => qIdx_28_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_28_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_28_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_28_odd : Fin 15 → Fin 35 := fun i => ([⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_28_odd_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_28_odd_r1 : List ℤ := [-78120882723, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_28_odd_r2 : List ℤ := [-374023845188, 84742990501, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_28_odd_r3 : List ℤ := [43968999903, -85239457192, -62591660483, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_28_odd_r4 : List ℤ := [85920379899, -112704169995, -73161659953, 86287032624, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_28_odd_r5 : List ℤ := [-41558269647, -111807940359, -70799259511, 34139996012, 30469809058, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_28_odd_r6 : List ℤ := [8489681713, -52354604118, -35930362518, 5670147173, -124956972, 91281026379, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_28_odd_r7 : List ℤ := [60772792901, 19545257525, 29832935893, 34606977182, -39565511374, -134647291827, -108877406497, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_28_odd_r8 : List ℤ := [569049914276, 190623601519, 74357457166, -2932173931, 13038602349, 329788324821, 692508800016, -84177741663, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_28_odd_r9 : List ℤ := [-8907271434, 75595975174, 70688964629, -25090541366, 28420040144, 387083909651, 538315297963, -89309928713, 79325254482, 137438953472, 0, 0, 0, 0, 0]
def qLZ_28_odd_r10 : List ℤ := [53798590071, 48358826126, 26677209785, 77028001544, -132608149312, -532193723789, -585556718034, 151132121965, -63196264369, -167722347421, 137438953472, 0, 0, 0, 0]
def qLZ_28_odd_r11 : List ℤ := [178553708178, 116211611957, -40453105786, 24778599237, -81155343720, -91101851814, -49727111790, 43892854130, -1155864149, -73871236916, 37232265342, 137438953472, 0, 0, 0]
def qLZ_28_odd_r12 : List ℤ := [16683650221, 123751674524, -96208838859, -93264429152, -38435367635, 456836004194, 504044653517, -91943490367, 40778082363, 83987659111, -43591231988, 123897487310, 137438953472, 0, 0]
def qLZ_28_odd_r13 : List ℤ := [167846671083, 220579968269, -109476499710, -551905248893, -426035924405, 282295339223, 259089229826, -90551977231, -48885856684, 11614413783, -117325130036, 257266428534, 205739612636, 137438953472, 0]
def qLZ_28_odd_r14 : List ℤ := [-187170903582, 81680651496, 149711551179, 417768407066, 380278290937, -737958606455, -767577143086, 123719750177, -13426879268, -111462687333, 80395161951, -246921493894, -183352401903, -105223278246, 137438953472]
def qLZ_28_odd_arr : List (List ℤ) := [qLZ_28_odd_r0, qLZ_28_odd_r1, qLZ_28_odd_r2, qLZ_28_odd_r3, qLZ_28_odd_r4, qLZ_28_odd_r5, qLZ_28_odd_r6, qLZ_28_odd_r7, qLZ_28_odd_r8, qLZ_28_odd_r9, qLZ_28_odd_r10, qLZ_28_odd_r11, qLZ_28_odd_r12, qLZ_28_odd_r13, qLZ_28_odd_r14]
def qDZ_28_odd_arr : List ℤ := [11872474, 49800101, 114125675, 179536006, 133572472, 12678100, 49031, 266125, 4180905, 166095, 323997, 82281, 277309, 1536786, 408057]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_28_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨28, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 15 => matAt 28 qMat14 (qIdx_28_odd i) (qIdx_28_odd j))
      (fun i j : Fin 15 => (qLZ_28_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_28_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 15 => qNum ⟨28, by omega⟩ (qIdx_28_odd i) (qIdx_28_odd j))
      (fun i j : Fin 15 => (qLZ_28_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_28_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨28, by omega⟩ = matAt 28 qMat14 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_28_odd := by decide
  have hpar : ∀ i : Fin 15, (qIdx_28_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 15).any (fun i => qIdx_28_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_28_odd i == c)))
      then matAt 28 qMat14 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 15).any (fun i => qIdx_28_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_28_odd i == c)))
      then qNum ⟨28, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨28, by omega⟩ = matAt 28 qMat14 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_28_odd ∨ c ∉ Set.range qIdx_28_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨28, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 15).any (fun i => qIdx_28_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_28_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_28_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_38_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 38 qMat19 a b == matAt 38 qMat19 b a) && (if a.1 % 2 != b.1 % 2 then matAt 38 qMat19 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_38 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨38, by omega⟩ a b == qNum ⟨38, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨38, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨38, by omega⟩ = matAt 38 qMat19 := rfl
  rw [hq]; exact hQ_symm_par_38_raw
def qIdx_38_even : Fin 17 → Fin 35 := fun i => ([⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_38_even_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_even_r1 : List ℤ := [797394202906, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_even_r2 : List ℤ := [175378211045, 64540547224, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_even_r3 : List ℤ := [594700425301, 298446235079, 411525228867, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_even_r4 : List ℤ := [523606046106, 533270866330, 705942584550, 616400482186, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_even_r5 : List ℤ := [206773390872, 378135320784, 203379644545, 484577598222, 206090938859, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_even_r6 : List ℤ := [-792596621255, -2913621223, 206253999744, 299258876104, 196580576772, 110450322714, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_even_r7 : List ℤ := [-1920875100958, -256107070393, 245596031020, 350138582212, 309633233356, 154100205188, 393005327970, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_even_r8 : List ℤ := [-2135280809644, -431404216471, 110078502230, 167636234559, 246427275412, 106886258648, 392682349618, 235958756027, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_even_r9 : List ℤ := [-2709951793551, -586786230128, -37339230581, 147378717686, 291410548209, 142794886371, 470339515821, 281825754832, 231331983790, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_even_r10 : List ℤ := [-3285341829366, -781947938991, -73581557012, 74400001484, 304486567335, 132992910858, 554981463874, 338830068585, 292823714416, 80959454381, 274877906944, 0, 0, 0, 0, 0, 0]
def qLZ_38_even_r11 : List ℤ := [-2062046647369, -748850897427, -206704347182, -337297301422, 14638974286, -52750812389, 285929584157, 196465505599, 221016038235, 48821902505, 42116747690, 274877906944, 0, 0, 0, 0, 0]
def qLZ_38_even_r12 : List ℤ := [-818421979686, -770730195166, -612350838550, -849202529316, -309443779870, -227611146151, -29573729441, 24745596769, 124039041799, 27570070606, 39415589584, 241710395615, 274877906944, 0, 0, 0, 0]
def qLZ_38_even_r13 : List ℤ := [1773103535311, -1024753882240, -1257442575061, -2211163303492, -1139334873546, -762518311055, -697387227730, -313322562729, -3328157533, -35188804622, 45154612381, 552159942133, 409705297094, 274877906944, 0, 0, 0]
def qLZ_38_even_r14 : List ℤ := [1723138844150, -1220956398215, -1520676634624, -2491135289848, -1255508701285, -830809372701, -751310355778, -334506147928, 7523870501, -28345421662, 53975355045, 607713411889, 457093181333, 241346451776, 274877906944, 0, 0]
def qLZ_38_even_r15 : List ℤ := [3293338312801, -977178513960, -2555907592650, -2765247844912, -1454187107073, -781659324745, -1167830660701, -603316687911, -248063689036, -18464155115, 33859133039, 417895306804, 446760116242, 181750616218, 135470561588, 274877906944, 0]
def qLZ_38_even_r16 : List ℤ := [2340283486308, 553935599820, -24694715381, -61125265798, -216343858299, -82565138605, -405117153969, -249065533124, -218288134650, -53913684525, -33317356086, -73181851768, -5581087046, 14644503701, 7312002739, 11727723120, 274877906944]
def qLZ_38_even_arr : List (List ℤ) := [qLZ_38_even_r0, qLZ_38_even_r1, qLZ_38_even_r2, qLZ_38_even_r3, qLZ_38_even_r4, qLZ_38_even_r5, qLZ_38_even_r6, qLZ_38_even_r7, qLZ_38_even_r8, qLZ_38_even_r9, qLZ_38_even_r10, qLZ_38_even_r11, qLZ_38_even_r12, qLZ_38_even_r13, qLZ_38_even_r14, qLZ_38_even_r15, qLZ_38_even_r16]
def qDZ_38_even_arr : List ℤ := [1941659, 23363416, 14431516, 1227508, 2735560, 1071956, 1061050, 1206786, 302060, 432684, 749055, 319754, 361131, 902585, 400184, 1487065, 473609]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_38_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨38, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 17 => matAt 38 qMat19 (qIdx_38_even i) (qIdx_38_even j))
      (fun i j : Fin 17 => (qLZ_38_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_38_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 17 => qNum ⟨38, by omega⟩ (qIdx_38_even i) (qIdx_38_even j))
      (fun i j : Fin 17 => (qLZ_38_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_38_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨38, by omega⟩ = matAt 38 qMat19 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_38_even := by decide
  have hpar : ∀ i : Fin 17, (qIdx_38_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 17).any (fun i => qIdx_38_even i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_38_even i == c)))
      then matAt 38 qMat19 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 17).any (fun i => qIdx_38_even i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_38_even i == c)))
      then qNum ⟨38, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨38, by omega⟩ = matAt 38 qMat19 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_38_even ∨ c ∉ Set.range qIdx_38_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨38, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 17).any (fun i => qIdx_38_even i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_38_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_38_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_38_odd : Fin 16 → Fin 35 := fun i => ([⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_38_odd_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_odd_r1 : List ℤ := [-96884862809, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_odd_r2 : List ℤ := [-125493267848, 66150518340, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_odd_r3 : List ℤ := [-131992751991, 5034232177, -28136557689, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_odd_r4 : List ℤ := [-183502828071, 134337808309, 204931427298, 230428952294, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_odd_r5 : List ℤ := [-81824123380, 69725535846, -32779136389, 317916053025, 90373620214, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_odd_r6 : List ℤ := [-69280514305, 38573907658, -120511830876, 272416953410, 51290564259, 127316920125, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_odd_r7 : List ℤ := [104690954726, 43895600676, -88864699422, -119233617623, -46188075892, -5417738362, 15935551169, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_odd_r8 : List ℤ := [25417715895, -15708007425, -144634240136, -86672845005, -64865983982, 2003038027, 39329497557, 27692616483, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_38_odd_r9 : List ℤ := [-60072985076, 39207591123, 179906465717, 233750508428, 119697359227, 44475071792, -41459375210, -39750789240, -43470449152, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_38_odd_r10 : List ℤ := [366196915497, -118925465133, 45610289654, -42883247486, 31252130127, 3716995610, -46325882956, 3159530506, -39855642301, 42265374749, 137438953472, 0, 0, 0, 0, 0]
def qLZ_38_odd_r11 : List ℤ := [229937803494, -21893543475, 167182460740, -180908365902, 10861662846, -80868695597, -76862275955, 5477073270, -41059850289, 39352482619, 60942411319, 137438953472, 0, 0, 0, 0]
def qLZ_38_odd_r12 : List ℤ := [389902695595, -68357030760, -101945350450, -14253302971, 8022087927, 58588526276, -427460609, 43902733009, -12852527546, 16703428659, 87392310388, 45286921736, 137438953472, 0, 0, 0]
def qLZ_38_odd_r13 : List ℤ := [293077753220, -23569883617, -371267057862, -712305799166, -297180834769, -149254749662, 64859651597, 135201948333, 92588716224, -100949567986, -17661582085, -4773928499, 44239202846, 137438953472, 0, 0]
def qLZ_38_odd_r14 : List ℤ := [266722736883, 212357810847, 216685517341, -357015213763, -8893648339, -123241664513, -97040724682, 86493606791, -36671796237, 30890215763, 64908437147, 172105798804, 22958663161, 49691068889, 137438953472, 0]
def qLZ_38_odd_r15 : List ℤ := [108327520593, 328555888683, 530018120842, -1619928565327, -343572131295, -677756458382, -227564539617, 133431028991, -3358242072, -27351011157, -40685207512, 269678214914, -49230019288, 128729701747, 199085928329, 137438953472]
def qLZ_38_odd_arr : List (List ℤ) := [qLZ_38_odd_r0, qLZ_38_odd_r1, qLZ_38_odd_r2, qLZ_38_odd_r3, qLZ_38_odd_r4, qLZ_38_odd_r5, qLZ_38_odd_r6, qLZ_38_odd_r7, qLZ_38_odd_r8, qLZ_38_odd_r9, qLZ_38_odd_r10, qLZ_38_odd_r11, qLZ_38_odd_r12, qLZ_38_odd_r13, qLZ_38_odd_r14, qLZ_38_odd_r15]
def qDZ_38_odd_arr : List ℤ := [12317201, 66001083, 29513493, 3455917, 1427941, 513005, 167936, 265613, 271021, 286562, 375148, 125659, 280007, 439465, 288474, 633187]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_38_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨38, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 16 => matAt 38 qMat19 (qIdx_38_odd i) (qIdx_38_odd j))
      (fun i j : Fin 16 => (qLZ_38_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_38_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 16 => qNum ⟨38, by omega⟩ (qIdx_38_odd i) (qIdx_38_odd j))
      (fun i j : Fin 16 => (qLZ_38_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_38_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨38, by omega⟩ = matAt 38 qMat19 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_38_odd := by decide
  have hpar : ∀ i : Fin 16, (qIdx_38_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 16).any (fun i => qIdx_38_odd i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_38_odd i == c)))
      then matAt 38 qMat19 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 16).any (fun i => qIdx_38_odd i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_38_odd i == c)))
      then qNum ⟨38, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨38, by omega⟩ = matAt 38 qMat19 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_38_odd ∨ c ∉ Set.range qIdx_38_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨38, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 16).any (fun i => qIdx_38_odd i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_38_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_38_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_48_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 48 qMat24 a b == matAt 48 qMat24 b a) && (if a.1 % 2 != b.1 % 2 then matAt 48 qMat24 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_48 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨48, by omega⟩ a b == qNum ⟨48, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨48, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨48, by omega⟩ = matAt 48 qMat24 := rfl
  rw [hq]; exact hQ_symm_par_48_raw
def qIdx_48_even : Fin 14 → Fin 35 := fun i => ([⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_48_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_48_even_r1 : List ℤ := [-130668442213, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_48_even_r2 : List ℤ := [9547729720, -5486565501, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_48_even_r3 : List ℤ := [-51807273253, 29734197634, -3541981285, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_48_even_r4 : List ℤ := [64514059622, -37032513176, 4452659689, -20428776260, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_48_even_r5 : List ℤ := [78836258149, -45275243102, 5511564200, -24932258807, 23281815876, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_48_even_r6 : List ℤ := [-36895133946, 21165907041, -2504617920, 11700250028, -10870528652, -11073296503, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_48_even_r7 : List ℤ := [-189560089341, 108808282250, -13069044184, 60018489388, -55910682995, -57352540597, 36113173731, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_48_even_r8 : List ℤ := [-89559855153, 51416378682, -6194273944, 28352123481, -26432645329, -27152193537, 17015948401, 16132118611, 137438953472, 0, 0, 0, 0, 0]
def qLZ_48_even_r9 : List ℤ := [77436241184, -44427255748, 5251870742, -24570931126, 22827888661, 23245428857, -14902197097, -13945607502, -14609969880, 137438953472, 0, 0, 0, 0]
def qLZ_48_even_r10 : List ℤ := [618729764354, -355168996956, 42655801638, -195961942828, 182525756922, 187253425980, -117821310733, -111462219584, -117066513603, 48978420266, 137438953472, 0, 0, 0]
def qLZ_48_even_r11 : List ℤ := [-68286505398, 39184594213, -4650321266, 21662730560, -20126681070, -20550090078, 13096202932, 12300182960, 12887325584, -5471070177, -9941556843, 137438953472, 0, 0]
def qLZ_48_even_r12 : List ℤ := [-167531456179, 96167575838, -11537175440, 53076774070, -49441294083, -50682433741, 31911780719, 30170715647, 31706334351, -13288604219, -24395582012, 12109509576, 137438953472, 0]
def qLZ_48_even_r13 : List ℤ := [619622001388, -355624346710, 42475242919, -196375468708, 182716540555, 187030321166, -118387812931, -111615534706, -117114080528, 49321864019, 90213134794, -45198973020, -38725269823, 137438953472]
def qLZ_48_even_arr : List (List ℤ) := [qLZ_48_even_r0, qLZ_48_even_r1, qLZ_48_even_r2, qLZ_48_even_r3, qLZ_48_even_r4, qLZ_48_even_r5, qLZ_48_even_r6, qLZ_48_even_r7, qLZ_48_even_r8, qLZ_48_even_r9, qLZ_48_even_r10, qLZ_48_even_r11, qLZ_48_even_r12, qLZ_48_even_r13]
def qDZ_48_even_arr : List ℤ := [255108, 308571, 85432, 100234, 118038, 121242, 74452, 383582, 129693, 234980, 975008, 74813, 204373, 528889]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_48_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨48, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 14 => matAt 48 qMat24 (qIdx_48_even i) (qIdx_48_even j))
      (fun i j : Fin 14 => (qLZ_48_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_48_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 14 => qNum ⟨48, by omega⟩ (qIdx_48_even i) (qIdx_48_even j))
      (fun i j : Fin 14 => (qLZ_48_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_48_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨48, by omega⟩ = matAt 48 qMat24 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_48_even := by decide
  have hpar : ∀ i : Fin 14, (qIdx_48_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 14).any (fun i => qIdx_48_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_48_even i == c)))
      then matAt 48 qMat24 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 14).any (fun i => qIdx_48_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_48_even i == c)))
      then qNum ⟨48, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨48, by omega⟩ = matAt 48 qMat24 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_48_even ∨ c ∉ Set.range qIdx_48_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨48, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 14).any (fun i => qIdx_48_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_48_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_48_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_48_odd : Fin 14 → Fin 35 := fun i => ([⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_48_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_48_odd_r1 : List ℤ := [38954522083, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_48_odd_r2 : List ℤ := [33163107064, -35880046894, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_48_odd_r3 : List ℤ := [-14767378344, -3061490425, 39015964313, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_48_odd_r4 : List ℤ := [-34550631408, -14151857803, 16319753631, 77300024832, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_48_odd_r5 : List ℤ := [-48439507324, -19007531174, -34670665421, -898980027, 68739870942, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_48_odd_r6 : List ℤ := [-143639186671, -57061247946, -90165472790, -67618006609, 31586517545, 65062054255, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_48_odd_r7 : List ℤ := [38316938594, 47108719121, -115895169258, -187843610625, -93992102675, -77689160287, 20459212728, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_48_odd_r8 : List ℤ := [93259488970, 126182972359, 206927326685, -187955789894, -144085868703, -96819224103, 9782433122, -53114720295, 68719476736, 0, 0, 0, 0, 0]
def qLZ_48_odd_r9 : List ℤ := [-29426781107, 144515273410, -84738882208, -64110412582, -141140661760, -94309644246, 41389670711, 47135953471, 6547886691, 68719476736, 0, 0, 0, 0]
def qLZ_48_odd_r10 : List ℤ := [-4445956223, -29755486251, -50093264704, 223571944, 48806383708, 32106511068, -8796251174, 1408571595, -11118288515, -3903952124, 68719476736, 0, 0, 0]
def qLZ_48_odd_r11 : List ℤ := [122863754787, -90316018527, 137115191759, 44893942011, -77213151832, -93417916257, -22906715266, -22877387121, -8409324426, -34939495182, 3212169301, 68719476736, 0, 0]
def qLZ_48_odd_r12 : List ℤ := [437118317227, -82049163044, 688745192193, 137856334454, -132574908234, -189568013547, -126674975117, -147508385669, 54285731689, -101790980138, -3794561732, 101213712698, 68719476736, 0]
def qLZ_48_odd_r13 : List ℤ := [-33848516361, -17429749914, 36515287843, 60322427145, 93698066330, 80350004701, -14207897679, -15839622160, 6113114069, -7614440567, 1796460733, -7069515982, 7028584757, 68719476736]
def qLZ_48_odd_arr : List (List ℤ) := [qLZ_48_odd_r0, qLZ_48_odd_r1, qLZ_48_odd_r2, qLZ_48_odd_r3, qLZ_48_odd_r4, qLZ_48_odd_r5, qLZ_48_odd_r6, qLZ_48_odd_r7, qLZ_48_odd_r8, qLZ_48_odd_r9, qLZ_48_odd_r10, qLZ_48_odd_r11, qLZ_48_odd_r12, qLZ_48_odd_r13]
def qDZ_48_odd_arr : List ℤ := [9349483, 22231183, 4677898, 16639889, 11134520, 83108, 250803, 159119, 3135607, 385304, 83276, 129112, 422476, 43965]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_48_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨48, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 14 => matAt 48 qMat24 (qIdx_48_odd i) (qIdx_48_odd j))
      (fun i j : Fin 14 => (qLZ_48_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_48_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 14 => qNum ⟨48, by omega⟩ (qIdx_48_odd i) (qIdx_48_odd j))
      (fun i j : Fin 14 => (qLZ_48_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_48_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨48, by omega⟩ = matAt 48 qMat24 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_48_odd := by decide
  have hpar : ∀ i : Fin 14, (qIdx_48_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 14).any (fun i => qIdx_48_odd i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_48_odd i == c)))
      then matAt 48 qMat24 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 14).any (fun i => qIdx_48_odd i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_48_odd i == c)))
      then qNum ⟨48, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨48, by omega⟩ = matAt 48 qMat24 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_48_odd ∨ c ∉ Set.range qIdx_48_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨48, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 14).any (fun i => qIdx_48_odd i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_48_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_48_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_58_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 58 qMat29 a b == matAt 58 qMat29 b a) && (if a.1 % 2 != b.1 % 2 then matAt 58 qMat29 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_58 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨58, by omega⟩ a b == qNum ⟨58, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨58, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨58, by omega⟩ = matAt 58 qMat29 := rfl
  rw [hq]; exact hQ_symm_par_58_raw
def qIdx_58_even : Fin 12 → Fin 35 := fun i => ([⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_58_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_58_even_r1 : List ℤ := [36770191647, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_58_even_r2 : List ℤ := [-48713714152, -43029843698, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_58_even_r3 : List ℤ := [9522566971, 8412105383, -11511863040, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_58_even_r4 : List ℤ := [13085767993, 11557384386, -15818468260, 3448857252, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_58_even_r5 : List ℤ := [-3320205292, -2933482712, 4012739246, -876845698, -1247419827, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_58_even_r6 : List ℤ := [-87533517254, -77315334720, 105811950948, -23089663492, -32894462950, 10846511228, 137438953472, 0, 0, 0, 0, 0]
def qLZ_58_even_r7 : List ℤ := [-103806777932, -91695959673, 125486999221, -27373997146, -39008606900, 12864262253, 53169022773, 137438953472, 0, 0, 0, 0]
def qLZ_58_even_r8 : List ℤ := [10966173228, 9681446753, -13256030663, 2883637334, 4131935404, -1352923082, -5614765924, -6876400720, 137438953472, 0, 0, 0]
def qLZ_58_even_r9 : List ℤ := [-66374381602, -58629869825, 80236488079, -17504899845, -24941333100, 8226479226, 33997859551, 41653210202, -1864637264, 137438953472, 0, 0]
def qLZ_58_even_r10 : List ℤ := [-81656516162, -72131616354, 98709594616, -21526802807, -30685697278, 10124017456, 41823223295, 51249302714, -2295780116, 28950968949, 137438953472, 0]
def qLZ_58_even_r11 : List ℤ := [15971131849, 14108869986, -19305633337, 4212040337, 6000032571, -1980897649, -8180204687, -10023705594, 449144742, -5661181446, -2180898321, 137438953472]
def qLZ_58_even_arr : List (List ℤ) := [qLZ_58_even_r0, qLZ_58_even_r1, qLZ_58_even_r2, qLZ_58_even_r3, qLZ_58_even_r4, qLZ_58_even_r5, qLZ_58_even_r6, qLZ_58_even_r7, qLZ_58_even_r8, qLZ_58_even_r9, qLZ_58_even_r10, qLZ_58_even_r11]
def qDZ_58_even_arr : List ℤ := [532774, 315897, 233530, 119596, 113216, 84000, 534186, 348410, 431951, 206949, 548265, 192851]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_58_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨58, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 12 => matAt 58 qMat29 (qIdx_58_even i) (qIdx_58_even j))
      (fun i j : Fin 12 => (qLZ_58_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_58_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 12 => qNum ⟨58, by omega⟩ (qIdx_58_even i) (qIdx_58_even j))
      (fun i j : Fin 12 => (qLZ_58_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_58_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨58, by omega⟩ = matAt 58 qMat29 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_58_even := by decide
  have hpar : ∀ i : Fin 12, (qIdx_58_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 12).any (fun i => qIdx_58_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_58_even i == c)))
      then matAt 58 qMat29 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 12).any (fun i => qIdx_58_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_58_even i == c)))
      then qNum ⟨58, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨58, by omega⟩ = matAt 58 qMat29 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_58_even ∨ c ∉ Set.range qIdx_58_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨58, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 12).any (fun i => qIdx_58_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_58_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_58_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_58_odd : Fin 11 → Fin 35 := fun i => ([⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_58_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_58_odd_r1 : List ℤ := [-29316401375, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_58_odd_r2 : List ℤ := [36277734902, 20149051680, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_58_odd_r3 : List ℤ := [16066716201, -94293192560, -14322538493, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_58_odd_r4 : List ℤ := [-221888461978, -119329474136, -86567012573, 112399798859, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_58_odd_r5 : List ℤ := [-15481321055, 78136754330, 11276278067, -48238475595, -1112293358, 68719476736, 0, 0, 0, 0, 0]
def qLZ_58_odd_r6 : List ℤ := [42973864953, 275555804826, 67303487296, -185601754238, -27142680075, 7663834424, 68719476736, 0, 0, 0, 0]
def qLZ_58_odd_r7 : List ℤ := [-95598111697, 50851741564, -16833035991, -17955138973, 19658463250, 2830028483, 2466696789, 68719476736, 0, 0, 0]
def qLZ_58_odd_r8 : List ℤ := [385604776556, 143288607533, 137653229179, -153650086949, -100670261747, -948411382, 9057982268, -118971632569, 68719476736, 0, 0]
def qLZ_58_odd_r9 : List ℤ := [601223604654, 301027109579, 230134981607, -289895811814, -161723920976, 832473662, 18334445323, -174786865173, 36610846866, 68719476736, 0]
def qLZ_58_odd_r10 : List ℤ := [-94546051107, -6642674819, -28043011471, 19187719789, 22933885926, 1094865632, -659604953, 33086094953, -4769859900, -3953434224, 68719476736]
def qLZ_58_odd_arr : List (List ℤ) := [qLZ_58_odd_r0, qLZ_58_odd_r1, qLZ_58_odd_r2, qLZ_58_odd_r3, qLZ_58_odd_r4, qLZ_58_odd_r5, qLZ_58_odd_r6, qLZ_58_odd_r7, qLZ_58_odd_r8, qLZ_58_odd_r9, qLZ_58_odd_r10]
def qDZ_58_odd_arr : List ℤ := [1101982, 3688649, 116098, 70183, 587533, 157659, 275198, 23760, 327611, 422586, 60606]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_58_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨58, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 11 => matAt 58 qMat29 (qIdx_58_odd i) (qIdx_58_odd j))
      (fun i j : Fin 11 => (qLZ_58_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_58_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 11 => qNum ⟨58, by omega⟩ (qIdx_58_odd i) (qIdx_58_odd j))
      (fun i j : Fin 11 => (qLZ_58_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_58_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨58, by omega⟩ = matAt 58 qMat29 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_58_odd := by decide
  have hpar : ∀ i : Fin 11, (qIdx_58_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 11).any (fun i => qIdx_58_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_58_odd i == c)))
      then matAt 58 qMat29 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 11).any (fun i => qIdx_58_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_58_odd i == c)))
      then qNum ⟨58, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨58, by omega⟩ = matAt 58 qMat29 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_58_odd ∨ c ∉ Set.range qIdx_58_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨58, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 11).any (fun i => qIdx_58_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_58_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_58_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_68_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 68 qMat34 a b == matAt 68 qMat34 b a) && (if a.1 % 2 != b.1 % 2 then matAt 68 qMat34 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_68 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨68, by omega⟩ a b == qNum ⟨68, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨68, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨68, by omega⟩ = matAt 68 qMat34 := rfl
  rw [hq]; exact hQ_symm_par_68_raw
def qIdx_68_even : Fin 9 → Fin 35 := fun i => ([⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_68_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_68_even_r1 : List ℤ := [-693540, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_68_even_r2 : List ℤ := [104400, -407496, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_68_even_r3 : List ℤ := [-2772589, -983486, 1417193, 137438953472, 0, 0, 0, 0, 0]
def qLZ_68_even_r4 : List ℤ := [-2963364, 2850386, 1757139, -2330, 137438953472, 0, 0, 0, 0]
def qLZ_68_even_r5 : List ℤ := [-5057655, 1921837, 464215, 387159, 4520261, 137438953472, 0, 0, 0]
def qLZ_68_even_r6 : List ℤ := [-823103, 2151108, -1542897, 450667, 1424924, 2390413, 137438953472, 0, 0]
def qLZ_68_even_r7 : List ℤ := [1669191, 427813, -1654087, -815144, -1419140, 627791, 1084500, 137438953472, 0]
def qLZ_68_even_r8 : List ℤ := [286586, -23908, -360529, -1181470, 1032177, 1538606, -219492, 346158, 137438953472]
def qLZ_68_even_arr : List (List ℤ) := [qLZ_68_even_r0, qLZ_68_even_r1, qLZ_68_even_r2, qLZ_68_even_r3, qLZ_68_even_r4, qLZ_68_even_r5, qLZ_68_even_r6, qLZ_68_even_r7, qLZ_68_even_r8]
def qDZ_68_even_arr : List ℤ := [156146, 236225, 118253, 448785, 286571, 161794, 526712, 427980, 239132]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_68_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨68, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 9 => matAt 68 qMat34 (qIdx_68_even i) (qIdx_68_even j))
      (fun i j : Fin 9 => (qLZ_68_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_68_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 9 => qNum ⟨68, by omega⟩ (qIdx_68_even i) (qIdx_68_even j))
      (fun i j : Fin 9 => (qLZ_68_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_68_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨68, by omega⟩ = matAt 68 qMat34 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_68_even := by decide
  have hpar : ∀ i : Fin 9, (qIdx_68_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 9).any (fun i => qIdx_68_even i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_68_even i == c)))
      then matAt 68 qMat34 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 9).any (fun i => qIdx_68_even i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_68_even i == c)))
      then qNum ⟨68, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨68, by omega⟩ = matAt 68 qMat34 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_68_even ∨ c ∉ Set.range qIdx_68_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨68, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 9).any (fun i => qIdx_68_even i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_68_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_68_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_68_odd : Fin 9 → Fin 35 := fun i => ([⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_68_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_68_odd_r1 : List ℤ := [-129295653272, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_68_odd_r2 : List ℤ := [37307996346, -19642387741, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_68_odd_r3 : List ℤ := [-90131319210, 47450971936, -12801039983, 68719476736, 0, 0, 0, 0, 0]
def qLZ_68_odd_r4 : List ℤ := [-174141227251, 91678837062, -24695858966, 23414182037, 68719476736, 0, 0, 0, 0]
def qLZ_68_odd_r5 : List ℤ := [-127435499132, 67088657404, -18036590375, 17128120653, 13401538830, 68719476736, 0, 0, 0]
def qLZ_68_odd_r6 : List ℤ := [-152889115395, 80489434001, -21708033138, 20566166413, 16077948589, 7095693450, 68719476736, 0, 0]
def qLZ_68_odd_r7 : List ℤ := [432362509768, -227622426869, 61351848097, -58128491156, -45448308739, -20064561864, -16003650545, 68719476736, 0]
def qLZ_68_odd_r8 : List ℤ := [132356827580, -69680642584, 18750788843, -17794496090, -13916966624, -6147416582, -4896173299, 16633847181, 68719476736]
def qLZ_68_odd_arr : List (List ℤ) := [qLZ_68_odd_r0, qLZ_68_odd_r1, qLZ_68_odd_r2, qLZ_68_odd_r3, qLZ_68_odd_r4, qLZ_68_odd_r5, qLZ_68_odd_r6, qLZ_68_odd_r7, qLZ_68_odd_r8]
def qDZ_68_odd_arr : List ℤ := [335058, 3221467, 32673, 76841, 156376, 190130, 261401, 199752, 189797]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_68_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨68, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 9 => matAt 68 qMat34 (qIdx_68_odd i) (qIdx_68_odd j))
      (fun i j : Fin 9 => (qLZ_68_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_68_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 9 => qNum ⟨68, by omega⟩ (qIdx_68_odd i) (qIdx_68_odd j))
      (fun i j : Fin 9 => (qLZ_68_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_68_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨68, by omega⟩ = matAt 68 qMat34 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_68_odd := by decide
  have hpar : ∀ i : Fin 9, (qIdx_68_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 9).any (fun i => qIdx_68_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_68_odd i == c)))
      then matAt 68 qMat34 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 9).any (fun i => qIdx_68_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_68_odd i == c)))
      then qNum ⟨68, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨68, by omega⟩ = matAt 68 qMat34 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_68_odd ∨ c ∉ Set.range qIdx_68_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨68, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 9).any (fun i => qIdx_68_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_68_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_68_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_78_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 78 qMat39 a b == matAt 78 qMat39 b a) && (if a.1 % 2 != b.1 % 2 then matAt 78 qMat39 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_78 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨78, by omega⟩ a b == qNum ⟨78, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨78, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨78, by omega⟩ = matAt 78 qMat39 := rfl
  rw [hq]; exact hQ_symm_par_78_raw
def qIdx_78_even : Fin 7 → Fin 35 := fun i => ([⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_78_even_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_78_even_r1 : List ℤ := [-414841, 68719476736, 0, 0, 0, 0, 0]
def qLZ_78_even_r2 : List ℤ := [147423, -1194462, 68719476736, 0, 0, 0, 0]
def qLZ_78_even_r3 : List ℤ := [-52838, 949957, -196687, 68719476736, 0, 0, 0]
def qLZ_78_even_r4 : List ℤ := [-1095253, 1292521, -615672, 819903, 68719476736, 0, 0]
def qLZ_78_even_r5 : List ℤ := [-927571, 1697949, -543648, 1154507, 463608, 68719476736, 0]
def qLZ_78_even_r6 : List ℤ := [-208095, 346569, -392992, -32712, 73793, 519463, 68719476736]
def qLZ_78_even_arr : List (List ℤ) := [qLZ_78_even_r0, qLZ_78_even_r1, qLZ_78_even_r2, qLZ_78_even_r3, qLZ_78_even_r4, qLZ_78_even_r5, qLZ_78_even_r6]
def qDZ_78_even_arr : List ℤ := [311647, 114744, 177300, 78991, 271947, 271903, 211093]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_78_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨78, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 7 => matAt 78 qMat39 (qIdx_78_even i) (qIdx_78_even j))
      (fun i j : Fin 7 => (qLZ_78_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_78_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 7 => qNum ⟨78, by omega⟩ (qIdx_78_even i) (qIdx_78_even j))
      (fun i j : Fin 7 => (qLZ_78_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_78_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨78, by omega⟩ = matAt 78 qMat39 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_78_even := by decide
  have hpar : ∀ i : Fin 7, (qIdx_78_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 7).any (fun i => qIdx_78_even i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_78_even i == c)))
      then matAt 78 qMat39 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 7).any (fun i => qIdx_78_even i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_78_even i == c)))
      then qNum ⟨78, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨78, by omega⟩ = matAt 78 qMat39 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_78_even ∨ c ∉ Set.range qIdx_78_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨78, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 7).any (fun i => qIdx_78_even i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_78_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_78_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_78_odd : Fin 6 → Fin 35 := fun i => ([⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_78_odd_r0 : List ℤ := [34359738368, 0, 0, 0, 0, 0]
def qLZ_78_odd_r1 : List ℤ := [24371305225, 34359738368, 0, 0, 0, 0]
def qLZ_78_odd_r2 : List ℤ := [-7799519962, -6763284628, 34359738368, 0, 0, 0]
def qLZ_78_odd_r3 : List ℤ := [30786495359, 26699396503, -9668611477, 34359738368, 0, 0]
def qLZ_78_odd_r4 : List ℤ := [-137734800575, -119458089897, 43250943207, -67080811946, 34359738368, 0]
def qLZ_78_odd_r5 : List ℤ := [-9799894949, -8499591393, 3076953423, -4773526869, 1980841598, 34359738368]
def qLZ_78_odd_arr : List (List ℤ) := [qLZ_78_odd_r0, qLZ_78_odd_r1, qLZ_78_odd_r2, qLZ_78_odd_r3, qLZ_78_odd_r4, qLZ_78_odd_r5]
def qDZ_78_odd_arr : List ℤ := [5509195, 93504, 31800, 75161, 456849, 55631]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_78_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨78, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 6 => matAt 78 qMat39 (qIdx_78_odd i) (qIdx_78_odd j))
      (fun i j : Fin 6 => (qLZ_78_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_78_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 6 => qNum ⟨78, by omega⟩ (qIdx_78_odd i) (qIdx_78_odd j))
      (fun i j : Fin 6 => (qLZ_78_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_78_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨78, by omega⟩ = matAt 78 qMat39 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_78_odd := by decide
  have hpar : ∀ i : Fin 6, (qIdx_78_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 6).any (fun i => qIdx_78_odd i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_78_odd i == c)))
      then matAt 78 qMat39 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 6).any (fun i => qIdx_78_odd i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_78_odd i == c)))
      then qNum ⟨78, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨78, by omega⟩ = matAt 78 qMat39 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_78_odd ∨ c ∉ Set.range qIdx_78_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨78, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 6).any (fun i => qIdx_78_odd i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_78_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_78_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_88_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 88 qMat44 a b == matAt 88 qMat44 b a) && (if a.1 % 2 != b.1 % 2 then matAt 88 qMat44 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_88 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨88, by omega⟩ a b == qNum ⟨88, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨88, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨88, by omega⟩ = matAt 88 qMat44 := rfl
  rw [hq]; exact hQ_symm_par_88_raw
def qIdx_88_even : Fin 4 → Fin 35 := fun i => ([⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_88_even_r0 : List ℤ := [17179869184, 0, 0, 0]
def qLZ_88_even_r1 : List ℤ := [-171861, 17179869184, 0, 0]
def qLZ_88_even_r2 : List ℤ := [276564, -119665, 17179869184, 0]
def qLZ_88_even_r3 : List ℤ := [114228, -135879, 16605, 17179869184]
def qLZ_88_even_arr : List (List ℤ) := [qLZ_88_even_r0, qLZ_88_even_r1, qLZ_88_even_r2, qLZ_88_even_r3]
def qDZ_88_even_arr : List ℤ := [79859, 70220, 41243, 26204]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_88_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨88, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 4 => matAt 88 qMat44 (qIdx_88_even i) (qIdx_88_even j))
      (fun i j : Fin 4 => (qLZ_88_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_88_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 4 => qNum ⟨88, by omega⟩ (qIdx_88_even i) (qIdx_88_even j))
      (fun i j : Fin 4 => (qLZ_88_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_88_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨88, by omega⟩ = matAt 88 qMat44 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_88_even := by decide
  have hpar : ∀ i : Fin 4, (qIdx_88_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 4).any (fun i => qIdx_88_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_88_even i == c)))
      then matAt 88 qMat44 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 4).any (fun i => qIdx_88_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_88_even i == c)))
      then qNum ⟨88, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨88, by omega⟩ = matAt 88 qMat44 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_88_even ∨ c ∉ Set.range qIdx_88_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨88, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 4).any (fun i => qIdx_88_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_88_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_88_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_88_odd : Fin 4 → Fin 35 := fun i => ([⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_88_odd_r0 : List ℤ := [34359738368, 0, 0, 0]
def qLZ_88_odd_r1 : List ℤ := [-261723, 34359738368, 0, 0]
def qLZ_88_odd_r2 : List ℤ := [-3703877, -1695435, 34359738368, 0]
def qLZ_88_odd_r3 : List ℤ := [-2173271, 644583, 2150119, 34359738368]
def qLZ_88_odd_arr : List (List ℤ) := [qLZ_88_odd_r0, qLZ_88_odd_r1, qLZ_88_odd_r2, qLZ_88_odd_r3]
def qDZ_88_odd_arr : List ℤ := [74438, 48718, 193307, 107926]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_88_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨88, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 4 => matAt 88 qMat44 (qIdx_88_odd i) (qIdx_88_odd j))
      (fun i j : Fin 4 => (qLZ_88_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_88_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 4 => qNum ⟨88, by omega⟩ (qIdx_88_odd i) (qIdx_88_odd j))
      (fun i j : Fin 4 => (qLZ_88_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_88_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨88, by omega⟩ = matAt 88 qMat44 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_88_odd := by decide
  have hpar : ∀ i : Fin 4, (qIdx_88_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 4).any (fun i => qIdx_88_odd i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_88_odd i == c)))
      then matAt 88 qMat44 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 4).any (fun i => qIdx_88_odd i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_88_odd i == c)))
      then qNum ⟨88, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨88, by omega⟩ = matAt 88 qMat44 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_88_odd ∨ c ∉ Set.range qIdx_88_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨88, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 4).any (fun i => qIdx_88_odd i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_88_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_88_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_98_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 98 qMat49 a b == matAt 98 qMat49 b a) && (if a.1 % 2 != b.1 % 2 then matAt 98 qMat49 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_98 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨98, by omega⟩ a b == qNum ⟨98, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨98, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨98, by omega⟩ = matAt 98 qMat49 := rfl
  rw [hq]; exact hQ_symm_par_98_raw
def qIdx_98_even : Fin 2 → Fin 35 := fun i => ([⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_98_even_r0 : List ℤ := [8589934592, 0]
def qLZ_98_even_r1 : List ℤ := [-7864, 8589934592]
def qLZ_98_even_arr : List (List ℤ) := [qLZ_98_even_r0, qLZ_98_even_r1]
def qDZ_98_even_arr : List ℤ := [49834, 16834]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_98_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨98, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 2 => matAt 98 qMat49 (qIdx_98_even i) (qIdx_98_even j))
      (fun i j : Fin 2 => (qLZ_98_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_98_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 2 => qNum ⟨98, by omega⟩ (qIdx_98_even i) (qIdx_98_even j))
      (fun i j : Fin 2 => (qLZ_98_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_98_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨98, by omega⟩ = matAt 98 qMat49 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_98_even := by decide
  have hpar : ∀ i : Fin 2, (qIdx_98_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 2).any (fun i => qIdx_98_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_98_even i == c)))
      then matAt 98 qMat49 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 2).any (fun i => qIdx_98_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_98_even i == c)))
      then qNum ⟨98, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨98, by omega⟩ = matAt 98 qMat49 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_98_even ∨ c ∉ Set.range qIdx_98_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨98, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 2).any (fun i => qIdx_98_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_98_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_98_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_98_odd : Fin 1 → Fin 35 := fun i => ([⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_98_odd_r0 : List ℤ := [2147483648]
def qLZ_98_odd_arr : List (List ℤ) := [qLZ_98_odd_r0]
def qDZ_98_odd_arr : List ℤ := [5060]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_98_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨98, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 1 => matAt 98 qMat49 (qIdx_98_odd i) (qIdx_98_odd j))
      (fun i j : Fin 1 => (qLZ_98_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_98_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 1 => qNum ⟨98, by omega⟩ (qIdx_98_odd i) (qIdx_98_odd j))
      (fun i j : Fin 1 => (qLZ_98_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_98_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨98, by omega⟩ = matAt 98 qMat49 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_98_odd := by decide
  have hpar : ∀ i : Fin 1, (qIdx_98_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 1).any (fun i => qIdx_98_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_98_odd i == c)))
      then matAt 98 qMat49 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 1).any (fun i => qIdx_98_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_98_odd i == c)))
      then qNum ⟨98, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨98, by omega⟩ = matAt 98 qMat49 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_98_odd ∨ c ∉ Set.range qIdx_98_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨98, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 1).any (fun i => qIdx_98_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_98_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_98_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

end PIQEC.Lower.N34
