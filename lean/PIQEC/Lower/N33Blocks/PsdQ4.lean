import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_9_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 9 qMat4 a b == matAt 9 qMat4 b a) && (if a.1 % 2 != b.1 % 2 then matAt 9 qMat4 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_9 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨9, by omega⟩ a b == qNum ⟨9, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨9, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨9, by omega⟩ = matAt 9 qMat4 := rfl
  rw [hq]; exact hQ_symm_par_9_raw
def qIdx_9_even : Fin 5 → Fin 34 := fun i => ([⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_9_even_r0 : List ℤ := [17179869184, 0, 0, 0, 0]
def qLZ_9_even_r1 : List ℤ := [11655299051, 17179869184, 0, 0, 0]
def qLZ_9_even_r2 : List ℤ := [-3247855287, -3484019629, 17179869184, 0, 0]
def qLZ_9_even_r3 : List ℤ := [10354489371, 5054572313, 36873308785, 17179869184, 0]
def qLZ_9_even_r4 : List ℤ := [19312198166, 14058965334, 5538101391, 5193814354, 17179869184]
def qLZ_9_even_arr : List (List ℤ) := [qLZ_9_even_r0, qLZ_9_even_r1, qLZ_9_even_r2, qLZ_9_even_r3, qLZ_9_even_r4]
def qDZ_9_even_arr : List ℤ := [10115835, 80298, 136177, 251901, 48787]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_9_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨9, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 5 => matAt 9 qMat4 (qIdx_9_even i) (qIdx_9_even j))
      (fun i j : Fin 5 => (qLZ_9_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_9_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 5 => qNum ⟨9, by omega⟩ (qIdx_9_even i) (qIdx_9_even j))
      (fun i j : Fin 5 => (qLZ_9_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_9_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨9, by omega⟩ = matAt 9 qMat4 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_9_even := by decide
  have hpar : ∀ i : Fin 5, (qIdx_9_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 5).any (fun i => qIdx_9_even i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_9_even i == c)))
      then matAt 9 qMat4 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 5).any (fun i => qIdx_9_even i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_9_even i == c)))
      then qNum ⟨9, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨9, by omega⟩ = matAt 9 qMat4 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_9_even ∨ c ∉ Set.range qIdx_9_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨9, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 5).any (fun i => qIdx_9_even i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_9_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_9_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_9_odd : Fin 5 → Fin 34 := fun i => ([⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_9_odd_r0 : List ℤ := [34359738368, 0, 0, 0, 0]
def qLZ_9_odd_r1 : List ℤ := [-2607386381, 34359738368, 0, 0, 0]
def qLZ_9_odd_r2 : List ℤ := [-12863340488, 1558790097, 34359738368, 0, 0]
def qLZ_9_odd_r3 : List ℤ := [30327855293, -3671544335, -23554789763, 34359738368, 0]
def qLZ_9_odd_r4 : List ℤ := [2157117257, -261282368, -1671532238, 1164324617, 34359738368]
def qLZ_9_odd_arr : List (List ℤ) := [qLZ_9_odd_r0, qLZ_9_odd_r1, qLZ_9_odd_r2, qLZ_9_odd_r3, qLZ_9_odd_r4]
def qDZ_9_odd_arr : List ℤ := [912458, 154619, 117884, 284420, 53748]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_9_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨9, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 5 => matAt 9 qMat4 (qIdx_9_odd i) (qIdx_9_odd j))
      (fun i j : Fin 5 => (qLZ_9_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_9_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 5 => qNum ⟨9, by omega⟩ (qIdx_9_odd i) (qIdx_9_odd j))
      (fun i j : Fin 5 => (qLZ_9_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_9_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨9, by omega⟩ = matAt 9 qMat4 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_9_odd := by decide
  have hpar : ∀ i : Fin 5, (qIdx_9_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 5).any (fun i => qIdx_9_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_9_odd i == c)))
      then matAt 9 qMat4 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 5).any (fun i => qIdx_9_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_9_odd i == c)))
      then qNum ⟨9, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨9, by omega⟩ = matAt 9 qMat4 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_9_odd ∨ c ∉ Set.range qIdx_9_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨9, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 5).any (fun i => qIdx_9_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_9_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_9_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_19_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 19 qMat9 a b == matAt 19 qMat9 b a) && (if a.1 % 2 != b.1 % 2 then matAt 19 qMat9 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_19 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨19, by omega⟩ a b == qNum ⟨19, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨19, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨19, by omega⟩ = matAt 19 qMat9 := rfl
  rw [hq]; exact hQ_symm_par_19_raw
def qIdx_19_even : Fin 10 → Fin 34 := fun i => ([⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_19_even_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_19_even_r1 : List ℤ := [11044032619, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_19_even_r2 : List ℤ := [240197183, 35225312845, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_19_even_r3 : List ℤ := [14161124554, 18121815733, 5651555356, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_19_even_r4 : List ℤ := [-407970878, 1487613217, 2813493348, -2978170962, 17179869184, 0, 0, 0, 0, 0]
def qLZ_19_even_r5 : List ℤ := [-13486378617, -26458647946, 15547262268, -85573141145, 37025835653, 17179869184, 0, 0, 0, 0]
def qLZ_19_even_r6 : List ℤ := [-6118655038, 24254692025, 90904494097, -106667883764, 85790770129, 27855818284, 17179869184, 0, 0, 0]
def qLZ_19_even_r7 : List ℤ := [34440752547, -12301437838, 58603903485, -122198546591, 78040157835, 29090985199, 10174105528, 17179869184, 0, 0]
def qLZ_19_even_r8 : List ℤ := [-14875682508, -47166093638, -11534401209, -105381064972, 25052650446, 17433299649, -8331098495, 5269983497, 17179869184, 0]
def qLZ_19_even_r9 : List ℤ := [10207608612, 55343983972, 73837682591, 37485808129, 36252498304, 1388432582, 22033624193, -4554862690, -11081916106, 17179869184]
def qLZ_19_even_arr : List (List ℤ) := [qLZ_19_even_r0, qLZ_19_even_r1, qLZ_19_even_r2, qLZ_19_even_r3, qLZ_19_even_r4, qLZ_19_even_r5, qLZ_19_even_r6, qLZ_19_even_r7, qLZ_19_even_r8, qLZ_19_even_r9]
def qDZ_19_even_arr : List ℤ := [6861059, 2625349, 3325489, 1860885, 104107, 4402464, 5423840, 333484, 450988, 279801]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_19_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨19, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 10 => matAt 19 qMat9 (qIdx_19_even i) (qIdx_19_even j))
      (fun i j : Fin 10 => (qLZ_19_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_19_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 10 => qNum ⟨19, by omega⟩ (qIdx_19_even i) (qIdx_19_even j))
      (fun i j : Fin 10 => (qLZ_19_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_19_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨19, by omega⟩ = matAt 19 qMat9 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_19_even := by decide
  have hpar : ∀ i : Fin 10, (qIdx_19_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 10).any (fun i => qIdx_19_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_19_even i == c)))
      then matAt 19 qMat9 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 10).any (fun i => qIdx_19_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_19_even i == c)))
      then qNum ⟨19, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨19, by omega⟩ = matAt 19 qMat9 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_19_even ∨ c ∉ Set.range qIdx_19_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨19, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 10).any (fun i => qIdx_19_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_19_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_19_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_19_odd : Fin 10 → Fin 34 := fun i => ([⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_19_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_19_odd_r1 : List ℤ := [3727531818, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_19_odd_r2 : List ℤ := [-6680473323, 12731339003, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_19_odd_r3 : List ℤ := [-3021162554, -1065374273, 1747848050, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_19_odd_r4 : List ℤ := [-40885684319, -90195454970, -2897612735, 12506739820, 17179869184, 0, 0, 0, 0, 0]
def qLZ_19_odd_r5 : List ℤ := [-31055293423, -74415076603, 6105380964, 22214527346, 24674675395, 17179869184, 0, 0, 0, 0]
def qLZ_19_odd_r6 : List ℤ := [12208940297, -1837966136, -1613670701, 5783543573, 6881026091, 10062139982, 17179869184, 0, 0, 0]
def qLZ_19_odd_r7 : List ℤ := [12996011262, 8221682729, -10911455034, -9493708557, -8532092837, -7858416726, 678967558, 17179869184, 0, 0]
def qLZ_19_odd_r8 : List ℤ := [-13153818570, 3276269761, 7914503183, 738707927, -861345673, -2428468940, -5659106652, -7162111079, 17179869184, 0]
def qLZ_19_odd_r9 : List ℤ := [-155577714, 29150985422, 15995174392, 6711195901, 3880354497, 8773641905, 1102883353, -16228624160, 6482219570, 17179869184]
def qLZ_19_odd_arr : List (List ℤ) := [qLZ_19_odd_r0, qLZ_19_odd_r1, qLZ_19_odd_r2, qLZ_19_odd_r3, qLZ_19_odd_r4, qLZ_19_odd_r5, qLZ_19_odd_r6, qLZ_19_odd_r7, qLZ_19_odd_r8, qLZ_19_odd_r9]
def qDZ_19_odd_arr : List ℤ := [1222220, 76531, 295761, 152693, 2864853, 2547410, 292139, 117818, 58949, 139461]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_19_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨19, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 10 => matAt 19 qMat9 (qIdx_19_odd i) (qIdx_19_odd j))
      (fun i j : Fin 10 => (qLZ_19_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_19_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 10 => qNum ⟨19, by omega⟩ (qIdx_19_odd i) (qIdx_19_odd j))
      (fun i j : Fin 10 => (qLZ_19_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_19_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨19, by omega⟩ = matAt 19 qMat9 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_19_odd := by decide
  have hpar : ∀ i : Fin 10, (qIdx_19_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 10).any (fun i => qIdx_19_odd i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_19_odd i == c)))
      then matAt 19 qMat9 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 10).any (fun i => qIdx_19_odd i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_19_odd i == c)))
      then qNum ⟨19, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨19, by omega⟩ = matAt 19 qMat9 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_19_odd ∨ c ∉ Set.range qIdx_19_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨19, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 10).any (fun i => qIdx_19_odd i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_19_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_19_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_29_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 29 qMat14 a b == matAt 29 qMat14 b a) && (if a.1 % 2 != b.1 % 2 then matAt 29 qMat14 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_29 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨29, by omega⟩ a b == qNum ⟨29, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨29, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨29, by omega⟩ = matAt 29 qMat14 := rfl
  rw [hq]; exact hQ_symm_par_29_raw
def qIdx_29_even : Fin 15 → Fin 34 := fun i => ([⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_29_even_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_even_r1 : List ℤ := [27502690459, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_even_r2 : List ℤ := [34383503563, 22427386709, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_even_r3 : List ℤ := [48088002708, 18913147903, 3827262347, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_even_r4 : List ℤ := [-15015447409, -8021473810, -121064319, 2820153854, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_even_r5 : List ℤ := [-27495334892, -4624656439, 1957203238, -5059387489, 1493524652, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_even_r6 : List ℤ := [8133292774, 1157411164, 12783049583, -8328335871, -2470371441, -484317230, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_even_r7 : List ℤ := [6725621052, 6492496254, -7071048598, 8709496336, 1964212711, 926425746, -8886809735, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_even_r8 : List ℤ := [-8141181569, -1451412098, -17029077273, -5036233666, -2984270097, -4247336151, -9322354502, 1673360402, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_29_even_r9 : List ℤ := [-4634044230, 10478735715, 12635818356, -5943744140, 508583559, 15083233091, 5486682896, -762081370, -4302112534, 17179869184, 0, 0, 0, 0, 0]
def qLZ_29_even_r10 : List ℤ := [-340366383, 5546889206, 13777676234, -4208284000, 473962773, 9280808486, 8038696723, -1628442549, -6103009319, 4092220669, 17179869184, 0, 0, 0, 0]
def qLZ_29_even_r11 : List ℤ := [25750319379, -7231132916, -36407396444, 25226718201, 1353092406, -29114984189, -25060753780, 6095594686, 12060394910, -12604243475, -6740998504, 17179869184, 0, 0, 0]
def qLZ_29_even_r12 : List ℤ := [-14204246364, -10571490469, -21794104575, 1864679745, -796952087, -8953353189, -12792813787, 2510950988, 10847371204, -4815886194, -3061146100, 3042235081, 17179869184, 0, 0]
def qLZ_29_even_r13 : List ℤ := [36952357092, -60860442, 5340481974, 1040414585, -3525469191, -18542506027, 9494525897, -3013253640, -2223736858, -4177128246, -186854087, -114358518, -2625008076, 17179869184, 0]
def qLZ_29_even_r14 : List ℤ := [63698680185, 35341300822, 23527821402, 12261930324, 1597123299, 5958824638, 8203693577, -57358930, -13059545797, 5583904309, 2789470280, -1253131240, -10277798029, -1078065297, 17179869184]
def qLZ_29_even_arr : List (List ℤ) := [qLZ_29_even_r0, qLZ_29_even_r1, qLZ_29_even_r2, qLZ_29_even_r3, qLZ_29_even_r4, qLZ_29_even_r5, qLZ_29_even_r6, qLZ_29_even_r7, qLZ_29_even_r8, qLZ_29_even_r9, qLZ_29_even_r10, qLZ_29_even_r11, qLZ_29_even_r12, qLZ_29_even_r13, qLZ_29_even_r14]
def qDZ_29_even_arr : List ℤ := [1315520, 6890048, 8169348, 7154180, 253127, 150695, 528565, 401675, 333195, 272577, 283111, 668761, 112233, 314711, 390742]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_29_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨29, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 15 => matAt 29 qMat14 (qIdx_29_even i) (qIdx_29_even j))
      (fun i j : Fin 15 => (qLZ_29_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_29_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 15 => qNum ⟨29, by omega⟩ (qIdx_29_even i) (qIdx_29_even j))
      (fun i j : Fin 15 => (qLZ_29_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_29_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨29, by omega⟩ = matAt 29 qMat14 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_29_even := by decide
  have hpar : ∀ i : Fin 15, (qIdx_29_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 15).any (fun i => qIdx_29_even i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_29_even i == c)))
      then matAt 29 qMat14 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 15).any (fun i => qIdx_29_even i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_29_even i == c)))
      then qNum ⟨29, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨29, by omega⟩ = matAt 29 qMat14 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_29_even ∨ c ∉ Set.range qIdx_29_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨29, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 15).any (fun i => qIdx_29_even i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_29_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_29_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_29_odd : Fin 15 → Fin 34 := fun i => ([⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_29_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_odd_r1 : List ℤ := [7015624565, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_odd_r2 : List ℤ := [-12247237061, 11712404706, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_odd_r3 : List ℤ := [-18214678309, 3904443620, 11669196291, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_odd_r4 : List ℤ := [6071132992, 13659791371, 8235043407, -1350387797, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_odd_r5 : List ℤ := [37515432149, 8643596609, 19565650689, -2754765146, 9379601598, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_odd_r6 : List ℤ := [42154142977, -10006685094, 15941613332, 3527645411, 3892209488, 16864933896, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_odd_r7 : List ℤ := [35533679092, 6273882289, -5652703177, 2206250680, 4072622580, 2967679536, 1218681341, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_29_odd_r8 : List ℤ := [48696989061, 3586084945, -32733792144, 22510472648, -2110999185, -7151011482, 1901401260, 32041303714, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_29_odd_r9 : List ℤ := [22829925610, 11492678194, -19656024928, 23981059249, -1079885475, -8333296547, -64803415, 26119689766, 14040686358, 17179869184, 0, 0, 0, 0, 0]
def qLZ_29_odd_r10 : List ℤ := [17302259522, 17492840200, -26637274962, 32045517995, -2356143092, -14306447359, -2291772163, 33388851738, 18446220982, 17794796554, 17179869184, 0, 0, 0, 0]
def qLZ_29_odd_r11 : List ℤ := [20768170757, 33446645351, -29426910653, 59630426456, -2276816979, -20376395484, -1192959708, 53439065032, 30930641711, 35030551835, 8906992340, 17179869184, 0, 0, 0]
def qLZ_29_odd_r12 : List ℤ := [24759335275, 6817602311, -23259629779, 36234006050, -4241847757, -9486345759, 3541245303, 32438771201, 19082407863, 17749830525, 4067484709, 5648061864, 17179869184, 0, 0]
def qLZ_29_odd_r13 : List ℤ := [61854758228, -7012926095, -36334954004, -16366976615, 1418868757, -839201629, -3028148955, 13015923316, 1001605447, -15589024601, -4648582122, -10889653240, -6182306761, 17179869184, 0]
def qLZ_29_odd_r14 : List ℤ := [27638046109, -25840639121, -55136063751, -79939952004, -944734632, -6574455039, -19781598451, -23647674455, -23735136174, -51791560346, -12770925517, -27659115856, -21405223712, 23592285274, 17179869184]
def qLZ_29_odd_arr : List (List ℤ) := [qLZ_29_odd_r0, qLZ_29_odd_r1, qLZ_29_odd_r2, qLZ_29_odd_r3, qLZ_29_odd_r4, qLZ_29_odd_r5, qLZ_29_odd_r6, qLZ_29_odd_r7, qLZ_29_odd_r8, qLZ_29_odd_r9, qLZ_29_odd_r10, qLZ_29_odd_r11, qLZ_29_odd_r12, qLZ_29_odd_r13, qLZ_29_odd_r14]
def qDZ_29_odd_arr : List ℤ := [3849742, 9348160, 3629534, 4969800, 342914, 1134634, 642376, 429022, 1368487, 184435, 306639, 397245, 128481, 421657, 863902]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_29_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨29, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 15 => matAt 29 qMat14 (qIdx_29_odd i) (qIdx_29_odd j))
      (fun i j : Fin 15 => (qLZ_29_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_29_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 15 => qNum ⟨29, by omega⟩ (qIdx_29_odd i) (qIdx_29_odd j))
      (fun i j : Fin 15 => (qLZ_29_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_29_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨29, by omega⟩ = matAt 29 qMat14 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_29_odd := by decide
  have hpar : ∀ i : Fin 15, (qIdx_29_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 15).any (fun i => qIdx_29_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_29_odd i == c)))
      then matAt 29 qMat14 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 15).any (fun i => qIdx_29_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_29_odd i == c)))
      then qNum ⟨29, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨29, by omega⟩ = matAt 29 qMat14 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_29_odd ∨ c ∉ Set.range qIdx_29_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨29, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 15).any (fun i => qIdx_29_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_29_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_29_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_39_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 39 qMat19 a b == matAt 39 qMat19 b a) && (if a.1 % 2 != b.1 % 2 then matAt 39 qMat19 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_39 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨39, by omega⟩ a b == qNum ⟨39, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨39, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨39, by omega⟩ = matAt 39 qMat19 := rfl
  rw [hq]; exact hQ_symm_par_39_raw
def qIdx_39_even : Fin 15 → Fin 34 := fun i => ([⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_39_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_even_r1 : List ℤ := [10338096477, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_even_r2 : List ℤ := [-4166762708, 13566620675, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_even_r3 : List ℤ := [270907567, 2522849970, -2452201824, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_even_r4 : List ℤ := [-875543999, 8382799635, -4053463562, 2809547899, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_even_r5 : List ℤ := [4932536261, 7996737736, 8483636220, -1984209488, -2998903164, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_even_r6 : List ℤ := [6448573203, 7098456340, -9416055971, 3875566327, 5996507306, -3749483960, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_even_r7 : List ℤ := [6834079610, -9476093583, 6998975079, -4450200659, -7000533474, 4260564970, -5207023062, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_even_r8 : List ℤ := [3273123237, 342679945, -22310164978, 7434256423, 11419427659, -8200167864, 9177944959, -7617150574, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_39_even_r9 : List ℤ := [-3555348582, 10119648622, -789981229, 2180403063, 3490410081, -1687801282, 2560265811, -3159817352, 158453822, 8589934592, 0, 0, 0, 0, 0]
def qLZ_39_even_r10 : List ℤ := [-3617582283, -9592419671, 1036790268, -1632548142, -2591392223, 1092612979, -2150193375, 1932541373, -225420976, -875322615, 8589934592, 0, 0, 0, 0]
def qLZ_39_even_r11 : List ℤ := [5493267904, -4193975803, -15556902367, 4222239231, 6410391583, -4966066836, 5327517683, -3777908532, 1849860042, -299302008, -82748993, 8589934592, 0, 0, 0]
def qLZ_39_even_r12 : List ℤ := [-1643223684, -1174891510, 38779541422, -13327690797, -20504387487, 14676243266, -16297402973, 14055186749, -4635457051, -1160639642, 472528699, -2351208888, 8589934592, 0, 0]
def qLZ_39_even_r13 : List ℤ := [-895614975, -9627823461, -22624041628, 6247699714, 9510411311, -7630205755, 7544858483, -6189389441, 2605285829, -341594242, 110540567, 1417124293, -4098900152, 8589934592, 0]
def qLZ_39_even_r14 : List ℤ := [155910483, -4666739219, 8212461151, -3575787546, -5553881566, 3619898586, -4365705973, 4054969524, -1015979507, -748709520, 248239180, -462638246, 1610091156, -28818299, 8589934592]
def qLZ_39_even_arr : List (List ℤ) := [qLZ_39_even_r0, qLZ_39_even_r1, qLZ_39_even_r2, qLZ_39_even_r3, qLZ_39_even_r4, qLZ_39_even_r5, qLZ_39_even_r6, qLZ_39_even_r7, qLZ_39_even_r8, qLZ_39_even_r9, qLZ_39_even_r10, qLZ_39_even_r11, qLZ_39_even_r12, qLZ_39_even_r13, qLZ_39_even_r14]
def qDZ_39_even_arr : List ℤ := [2971584, 3592827, 1363019, 168910, 212799, 123766, 141361, 78716, 222115, 48291, 111463, 204708, 150333, 112014, 118155]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_39_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨39, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 15 => matAt 39 qMat19 (qIdx_39_even i) (qIdx_39_even j))
      (fun i j : Fin 15 => (qLZ_39_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_39_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 15 => qNum ⟨39, by omega⟩ (qIdx_39_even i) (qIdx_39_even j))
      (fun i j : Fin 15 => (qLZ_39_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_39_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨39, by omega⟩ = matAt 39 qMat19 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_39_even := by decide
  have hpar : ∀ i : Fin 15, (qIdx_39_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 15).any (fun i => qIdx_39_even i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_39_even i == c)))
      then matAt 39 qMat19 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 15).any (fun i => qIdx_39_even i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_39_even i == c)))
      then qNum ⟨39, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨39, by omega⟩ = matAt 39 qMat19 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_39_even ∨ c ∉ Set.range qIdx_39_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨39, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 15).any (fun i => qIdx_39_even i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_39_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_39_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_39_odd : Fin 16 → Fin 34 := fun i => ([⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_39_odd_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_odd_r1 : List ℤ := [8769965059, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_odd_r2 : List ℤ := [3966375290, 5723015145, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_odd_r3 : List ℤ := [1908887698, 3101568103, -3933460570, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_odd_r4 : List ℤ := [3314949818, 5955323687, -25396350427, 27396556142, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_odd_r5 : List ℤ := [620429208, -2259261332, -27031820725, 22876393181, 7033673564, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_odd_r6 : List ℤ := [8339584721, 5260020440, -24006830996, 22631957470, 6687794934, 2913812263, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_odd_r7 : List ℤ := [16221626226, 5266513809, -5901553290, 1270952673, 898860778, 2650323871, 6192692133, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_odd_r8 : List ℤ := [6520603649, 7982753492, 9202217174, -4918943136, -1856802428, -1512637219, -851284637, 186912199, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_39_odd_r9 : List ℤ := [8915269817, -2390125940, -22132423231, 13508529896, 4831711630, 4648206733, 7540014327, 4187984638, -1292899676, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_39_odd_r10 : List ℤ := [5098348597, -9668981510, -14757430115, 2058635696, 1953753955, 4840073771, 7131237916, 5354792536, -1997095293, 3318260378, 8589934592, 0, 0, 0, 0, 0]
def qLZ_39_odd_r11 : List ℤ := [536520410, -3452956256, 2220529907, -5547377345, -1245784887, 698278979, 991127769, 1544893297, -441965721, 805426171, 987940859, 8589934592, 0, 0, 0, 0]
def qLZ_39_odd_r12 : List ℤ := [-23970903523, -2712346960, 2820464587, 8349078788, 1151181731, -4507267610, -9933562040, -9417249875, 380765934, -3607842168, -3610131235, -1816210771, 8589934592, 0, 0, 0]
def qLZ_39_odd_r13 : List ℤ := [-8316699687, -4304265991, -41487146275, 39562754226, 11576839318, 3597441508, 3233240854, -3151507870, -1689636948, 381465414, -175269252, -974278942, 3516583556, 8589934592, 0, 0]
def qLZ_39_odd_r14 : List ℤ := [-5616506994, 9269989957, -28338123085, 38244881241, 9945141828, -419541476, -1512393814, -6563400386, 592418214, -2411631363, -3280358459, -2183670478, 4860573545, 3924032717, 8589934592, 0]
def qLZ_39_odd_r15 : List ℤ := [-14933998681, -1063796918, -34594035652, 39781856274, 10872909452, 778378126, -1532016724, -7036077026, -814180244, -1620052798, -2249034393, -1882162629, 5723767270, 5842357221, 2439499326, 8589934592]
def qLZ_39_odd_arr : List (List ℤ) := [qLZ_39_odd_r0, qLZ_39_odd_r1, qLZ_39_odd_r2, qLZ_39_odd_r3, qLZ_39_odd_r4, qLZ_39_odd_r5, qLZ_39_odd_r6, qLZ_39_odd_r7, qLZ_39_odd_r8, qLZ_39_odd_r9, qLZ_39_odd_r10, qLZ_39_odd_r11, qLZ_39_odd_r12, qLZ_39_odd_r13, qLZ_39_odd_r14, qLZ_39_odd_r15]
def qDZ_39_odd_arr : List ℤ := [1308155, 2314029, 163978, 121265, 849167, 334682, 128251, 283164, 207899, 280106, 281483, 115956, 209244, 117980, 108837, 139727]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_39_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨39, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 16 => matAt 39 qMat19 (qIdx_39_odd i) (qIdx_39_odd j))
      (fun i j : Fin 16 => (qLZ_39_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_39_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 16 => qNum ⟨39, by omega⟩ (qIdx_39_odd i) (qIdx_39_odd j))
      (fun i j : Fin 16 => (qLZ_39_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_39_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨39, by omega⟩ = matAt 39 qMat19 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_39_odd := by decide
  have hpar : ∀ i : Fin 16, (qIdx_39_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 16).any (fun i => qIdx_39_odd i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_39_odd i == c)))
      then matAt 39 qMat19 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 16).any (fun i => qIdx_39_odd i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_39_odd i == c)))
      then qNum ⟨39, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨39, by omega⟩ = matAt 39 qMat19 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_39_odd ∨ c ∉ Set.range qIdx_39_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨39, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 16).any (fun i => qIdx_39_odd i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_39_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_39_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_49_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 49 qMat24 a b == matAt 49 qMat24 b a) && (if a.1 % 2 != b.1 % 2 then matAt 49 qMat24 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_49 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨49, by omega⟩ a b == qNum ⟨49, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨49, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨49, by omega⟩ = matAt 49 qMat24 := rfl
  rw [hq]; exact hQ_symm_par_49_raw
def qIdx_49_even : Fin 13 → Fin 34 := fun i => ([⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_49_even_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_49_even_r1 : List ℤ := [2028151186, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_49_even_r2 : List ℤ := [2521039786, -8043642203, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_49_even_r3 : List ℤ := [8526790424, -5134205539, 4479967092, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_49_even_r4 : List ℤ := [10256035285, -15403507677, 7673653052, 6905986981, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_49_even_r5 : List ℤ := [1453030576, -14728767462, 4195883729, 2607870650, 2640887769, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_49_even_r6 : List ℤ := [6259600364, -3247456640, 3161027524, 3416229272, 1965039867, 145412841, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_49_even_r7 : List ℤ := [3124704900, 16402647422, -2888114978, -635751768, -1836906070, -2842694979, 773569641, 8589934592, 0, 0, 0, 0, 0]
def qLZ_49_even_r8 : List ℤ := [-12669375334, 14801449220, -8434359601, -7982169272, -5262883456, -1625085082, -2361388877, 442390981, 8589934592, 0, 0, 0, 0]
def qLZ_49_even_r9 : List ℤ := [5586757180, -3517327727, 2974432775, 3128945557, 1850245220, 230430875, 1069421499, 444940103, -2637446618, 8589934592, 0, 0, 0]
def qLZ_49_even_r10 : List ℤ := [4463341780, -16351407580, 5731479558, 4259410037, 3596143341, 2373039102, 728589438, -2527585459, -3435766140, 55404262, 8589934592, 0, 0]
def qLZ_49_even_r11 : List ℤ := [22494514466, 6442657266, 6871146926, 9922582724, 4228539908, -2404718088, 4504677083, 6187644043, -8598150114, 1527478428, -758964327, 8589934592, 0]
def qLZ_49_even_r12 : List ℤ := [-16212275858, 37314853706, -15347412237, -12601537653, -9608005548, -5051263571, -2849688970, 4483286286, 10312287247, -510661719, -1182512318, 681025492, 8589934592]
def qLZ_49_even_arr : List (List ℤ) := [qLZ_49_even_r0, qLZ_49_even_r1, qLZ_49_even_r2, qLZ_49_even_r3, qLZ_49_even_r4, qLZ_49_even_r5, qLZ_49_even_r6, qLZ_49_even_r7, qLZ_49_even_r8, qLZ_49_even_r9, qLZ_49_even_r10, qLZ_49_even_r11, qLZ_49_even_r12]
def qDZ_49_even_arr : List ℤ := [685680, 1683719, 270872, 354488, 393199, 245557, 177555, 181746, 126926, 126212, 296368, 260418, 179528]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_49_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨49, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 13 => matAt 49 qMat24 (qIdx_49_even i) (qIdx_49_even j))
      (fun i j : Fin 13 => (qLZ_49_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_49_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 13 => qNum ⟨49, by omega⟩ (qIdx_49_even i) (qIdx_49_even j))
      (fun i j : Fin 13 => (qLZ_49_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_49_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨49, by omega⟩ = matAt 49 qMat24 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_49_even := by decide
  have hpar : ∀ i : Fin 13, (qIdx_49_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 13).any (fun i => qIdx_49_even i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_49_even i == c)))
      then matAt 49 qMat24 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 13).any (fun i => qIdx_49_even i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_49_even i == c)))
      then qNum ⟨49, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨49, by omega⟩ = matAt 49 qMat24 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_49_even ∨ c ∉ Set.range qIdx_49_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨49, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 13).any (fun i => qIdx_49_even i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_49_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_49_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_49_odd : Fin 13 → Fin 34 := fun i => ([⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_49_odd_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_49_odd_r1 : List ℤ := [-4117821321, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_49_odd_r2 : List ℤ := [4174875578, -3144719868, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_49_odd_r3 : List ℤ := [4060083389, -6703475229, 1073623974, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_49_odd_r4 : List ℤ := [-9136088401, 15945511353, -1515048476, -11501227730, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_49_odd_r5 : List ℤ := [-5063547212, 5500738516, -4331067481, -3649687404, 712057770, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def qLZ_49_odd_r6 : List ℤ := [-12531011048, 14416447508, -9877486281, -9688382898, 2078402233, 11329536707, 8589934592, 0, 0, 0, 0, 0, 0]
def qLZ_49_odd_r7 : List ℤ := [12033690586, -12926061323, 10446749034, 8553498114, -1634304809, -12067277389, -4687503098, 8589934592, 0, 0, 0, 0, 0]
def qLZ_49_odd_r8 : List ℤ := [25961611362, -28853459552, 21527399732, 19243143796, -3906189205, -24784895753, -9679634193, 4882563590, 8589934592, 0, 0, 0, 0]
def qLZ_49_odd_r9 : List ℤ := [28288144979, -30918381512, 24001195505, 20542317034, -4051194980, -27678971155, -10780289899, 5473872926, 4914108784, 8589934592, 0, 0, 0]
def qLZ_49_odd_r10 : List ℤ := [10602418526, -14146222281, 6319059847, 9787654423, -2525595584, -7067184742, -2894409937, 1296807403, 1262935948, 837595661, 8589934592, 0, 0]
def qLZ_49_odd_r11 : List ℤ := [-16479107938, 19737849850, -12175232492, -13376470491, 3040063472, 13892944165, 5506522391, -2679016899, -2471851189, -1734324401, -818894234, 8589934592, 0]
def qLZ_49_odd_r12 : List ℤ := [2140498903, -1884858853, 2291739507, 1184227166, -127062450, -2681164657, -1019393937, 547978260, 474891075, 355874390, -23433727, -75977706, 8589934592]
def qLZ_49_odd_arr : List (List ℤ) := [qLZ_49_odd_r0, qLZ_49_odd_r1, qLZ_49_odd_r2, qLZ_49_odd_r3, qLZ_49_odd_r4, qLZ_49_odd_r5, qLZ_49_odd_r6, qLZ_49_odd_r7, qLZ_49_odd_r8, qLZ_49_odd_r9, qLZ_49_odd_r10, qLZ_49_odd_r11, qLZ_49_odd_r12]
def qDZ_49_odd_arr : List ℤ := [144643, 377737, 299499, 71199, 245252, 81212, 197837, 201943, 332013, 251410, 147119, 200990, 191903]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_49_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨49, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 13 => matAt 49 qMat24 (qIdx_49_odd i) (qIdx_49_odd j))
      (fun i j : Fin 13 => (qLZ_49_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_49_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 13 => qNum ⟨49, by omega⟩ (qIdx_49_odd i) (qIdx_49_odd j))
      (fun i j : Fin 13 => (qLZ_49_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_49_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨49, by omega⟩ = matAt 49 qMat24 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_49_odd := by decide
  have hpar : ∀ i : Fin 13, (qIdx_49_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 13).any (fun i => qIdx_49_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_49_odd i == c)))
      then matAt 49 qMat24 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 13).any (fun i => qIdx_49_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_49_odd i == c)))
      then qNum ⟨49, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨49, by omega⟩ = matAt 49 qMat24 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_49_odd ∨ c ∉ Set.range qIdx_49_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨49, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 13).any (fun i => qIdx_49_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_49_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_49_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_59_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 59 qMat29 a b == matAt 59 qMat29 b a) && (if a.1 % 2 != b.1 % 2 then matAt 59 qMat29 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_59 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨59, by omega⟩ a b == qNum ⟨59, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨59, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨59, by omega⟩ = matAt 59 qMat29 := rfl
  rw [hq]; exact hQ_symm_par_59_raw
def qIdx_59_even : Fin 10 → Fin 34 := fun i => ([⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_59_even_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_59_even_r1 : List ℤ := [-1599664461, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_59_even_r2 : List ℤ := [-321149640, 717306381, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_59_even_r3 : List ℤ := [9492327212, -21220083807, -5860305545, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_59_even_r4 : List ℤ := [5757967263, -12874980298, -3554261031, 9589985521, 17179869184, 0, 0, 0, 0, 0]
def qLZ_59_even_r5 : List ℤ := [14038395158, -31387970692, -8668016700, 23379362279, 12070726908, 17179869184, 0, 0, 0, 0]
def qLZ_59_even_r6 : List ℤ := [-154378210, 345894718, 94688523, -257356035, -134736241, -57514539, 17179869184, 0, 0, 0]
def qLZ_59_even_r7 : List ℤ := [-23839282567, 53296981596, 14717510241, -39698365317, -20493793737, -8836922623, 148977515, 17179869184, 0, 0]
def qLZ_59_even_r8 : List ℤ := [-6697161305, 14972508176, 4134065980, -11152137645, -5756255750, -2482604592, 42100138, 3375635424, 17179869184, 0]
def qLZ_59_even_r9 : List ℤ := [883768012, -1975230383, -545389122, 1471426208, 759837397, 327468137, -5460800, -445284631, -38162417, 17179869184]
def qLZ_59_even_arr : List (List ℤ) := [qLZ_59_even_r0, qLZ_59_even_r1, qLZ_59_even_r2, qLZ_59_even_r3, qLZ_59_even_r4, qLZ_59_even_r5, qLZ_59_even_r6, qLZ_59_even_r7, qLZ_59_even_r8, qLZ_59_even_r9]
def qDZ_59_even_arr : List ℤ := [176979, 404337, 232616, 2521056, 236995, 953690, 433145, 830148, 816640, 187766]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_59_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨59, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 10 => matAt 59 qMat29 (qIdx_59_even i) (qIdx_59_even j))
      (fun i j : Fin 10 => (qLZ_59_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_59_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 10 => qNum ⟨59, by omega⟩ (qIdx_59_even i) (qIdx_59_even j))
      (fun i j : Fin 10 => (qLZ_59_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_59_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨59, by omega⟩ = matAt 59 qMat29 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_59_even := by decide
  have hpar : ∀ i : Fin 10, (qIdx_59_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 10).any (fun i => qIdx_59_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_59_even i == c)))
      then matAt 59 qMat29 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 10).any (fun i => qIdx_59_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_59_even i == c)))
      then qNum ⟨59, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨59, by omega⟩ = matAt 59 qMat29 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_59_even ∨ c ∉ Set.range qIdx_59_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨59, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 10).any (fun i => qIdx_59_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_59_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_59_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_59_odd : Fin 11 → Fin 34 := fun i => ([⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_59_odd_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_59_odd_r1 : List ℤ := [-134830, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_59_odd_r2 : List ℤ := [311967, 28644, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_59_odd_r3 : List ℤ := [46670, -94815, 22945, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def qLZ_59_odd_r4 : List ℤ := [232943, 236474, 259099, -216418, 17179869184, 0, 0, 0, 0, 0, 0]
def qLZ_59_odd_r5 : List ℤ := [-470085, -130373, -133651, -572264, -402955, 17179869184, 0, 0, 0, 0, 0]
def qLZ_59_odd_r6 : List ℤ := [-306668, 123859, -139225, -209799, -37911, 16030, 17179869184, 0, 0, 0, 0]
def qLZ_59_odd_r7 : List ℤ := [-225714, 120732, 142895, -127778, -21971, 29812, 74961, 17179869184, 0, 0, 0]
def qLZ_59_odd_r8 : List ℤ := [172880, 331963, 138309, -659230, 504943, -102150, -6628, 122745, 17179869184, 0, 0]
def qLZ_59_odd_r9 : List ℤ := [-260711, -547705, -257985, 888810, -701600, 108367, 200431, -394302, -950949, 17179869184, 0]
def qLZ_59_odd_r10 : List ℤ := [-23382, -333835, 9914, 310121, 79329, 5993, -303792, 6727, -147692, -30710, 17179869184]
def qLZ_59_odd_arr : List (List ℤ) := [qLZ_59_odd_r0, qLZ_59_odd_r1, qLZ_59_odd_r2, qLZ_59_odd_r3, qLZ_59_odd_r4, qLZ_59_odd_r5, qLZ_59_odd_r6, qLZ_59_odd_r7, qLZ_59_odd_r8, qLZ_59_odd_r9, qLZ_59_odd_r10]
def qDZ_59_odd_arr : List ℤ := [252331, 381265, 479923, 169518, 359808, 641985, 192011, 268748, 362226, 635626, 805150]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_59_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨59, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 11 => matAt 59 qMat29 (qIdx_59_odd i) (qIdx_59_odd j))
      (fun i j : Fin 11 => (qLZ_59_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_59_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 11 => qNum ⟨59, by omega⟩ (qIdx_59_odd i) (qIdx_59_odd j))
      (fun i j : Fin 11 => (qLZ_59_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_59_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨59, by omega⟩ = matAt 59 qMat29 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_59_odd := by decide
  have hpar : ∀ i : Fin 11, (qIdx_59_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 11).any (fun i => qIdx_59_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_59_odd i == c)))
      then matAt 59 qMat29 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 11).any (fun i => qIdx_59_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_59_odd i == c)))
      then qNum ⟨59, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨59, by omega⟩ = matAt 59 qMat29 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_59_odd ∨ c ∉ Set.range qIdx_59_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨59, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 11).any (fun i => qIdx_59_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_59_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_59_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_69_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 69 qMat34 a b == matAt 69 qMat34 b a) && (if a.1 % 2 != b.1 % 2 then matAt 69 qMat34 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_69 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨69, by omega⟩ a b == qNum ⟨69, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨69, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨69, by omega⟩ = matAt 69 qMat34 := rfl
  rw [hq]; exact hQ_symm_par_69_raw
def qIdx_69_even : Fin 8 → Fin 34 := fun i => ([⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_69_even_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0, 0, 0]
def qLZ_69_even_r1 : List ℤ := [-64610, 4294967296, 0, 0, 0, 0, 0, 0]
def qLZ_69_even_r2 : List ℤ := [31004, -535184, 4294967296, 0, 0, 0, 0, 0]
def qLZ_69_even_r3 : List ℤ := [66503, -228193, 17243, 4294967296, 0, 0, 0, 0]
def qLZ_69_even_r4 : List ℤ := [7734, 126836, -24276, -106484, 4294967296, 0, 0, 0]
def qLZ_69_even_r5 : List ℤ := [-462590, 362605, 134080, -153564, -181552, 4294967296, 0, 0]
def qLZ_69_even_r6 : List ℤ := [-91600, 343278, -239227, 83953, 102779, -67354, 4294967296, 0]
def qLZ_69_even_r7 : List ℤ := [-5998, -207571, 41768, 118450, 17830, 28589, -36120, 4294967296]
def qLZ_69_even_arr : List (List ℤ) := [qLZ_69_even_r0, qLZ_69_even_r1, qLZ_69_even_r2, qLZ_69_even_r3, qLZ_69_even_r4, qLZ_69_even_r5, qLZ_69_even_r6, qLZ_69_even_r7]
def qDZ_69_even_arr : List ℤ := [122764, 55588, 131589, 74347, 44448, 202142, 176312, 48283]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_69_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨69, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 8 => matAt 69 qMat34 (qIdx_69_even i) (qIdx_69_even j))
      (fun i j : Fin 8 => (qLZ_69_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_69_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 8 => qNum ⟨69, by omega⟩ (qIdx_69_even i) (qIdx_69_even j))
      (fun i j : Fin 8 => (qLZ_69_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_69_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨69, by omega⟩ = matAt 69 qMat34 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_69_even := by decide
  have hpar : ∀ i : Fin 8, (qIdx_69_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 8).any (fun i => qIdx_69_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_69_even i == c)))
      then matAt 69 qMat34 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 8).any (fun i => qIdx_69_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_69_even i == c)))
      then qNum ⟨69, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨69, by omega⟩ = matAt 69 qMat34 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_69_even ∨ c ∉ Set.range qIdx_69_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨69, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 8).any (fun i => qIdx_69_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_69_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_69_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_69_odd : Fin 8 → Fin 34 := fun i => ([⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_69_odd_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0, 0, 0]
def qLZ_69_odd_r1 : List ℤ := [-2140633, 4294967296, 0, 0, 0, 0, 0, 0]
def qLZ_69_odd_r2 : List ℤ := [2760372, -2044356, 4294967296, 0, 0, 0, 0, 0]
def qLZ_69_odd_r3 : List ℤ := [-236484, 161874, -208701, 4294967296, 0, 0, 0, 0]
def qLZ_69_odd_r4 : List ℤ := [-1295699, 1005313, -1098743, 495410, 4294967296, 0, 0, 0]
def qLZ_69_odd_r5 : List ℤ := [-1233827, 948623, -976667, 334267, 1092051, 4294967296, 0, 0]
def qLZ_69_odd_r6 : List ℤ := [-459059, 334119, -426833, 321516, 568539, 234381, 4294967296, 0]
def qLZ_69_odd_r7 : List ℤ := [-251509, 256895, -193296, 71918, 266538, 178230, 55718, 4294967296]
def qLZ_69_odd_arr : List (List ℤ) := [qLZ_69_odd_r0, qLZ_69_odd_r1, qLZ_69_odd_r2, qLZ_69_odd_r3, qLZ_69_odd_r4, qLZ_69_odd_r5, qLZ_69_odd_r6, qLZ_69_odd_r7]
def qDZ_69_odd_arr : List ℤ := [42467, 156370, 185722, 43223, 79470, 147380, 64451, 128038]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_69_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨69, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 8 => matAt 69 qMat34 (qIdx_69_odd i) (qIdx_69_odd j))
      (fun i j : Fin 8 => (qLZ_69_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_69_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 8 => qNum ⟨69, by omega⟩ (qIdx_69_odd i) (qIdx_69_odd j))
      (fun i j : Fin 8 => (qLZ_69_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_69_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨69, by omega⟩ = matAt 69 qMat34 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_69_odd := by decide
  have hpar : ∀ i : Fin 8, (qIdx_69_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 8).any (fun i => qIdx_69_odd i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_69_odd i == c)))
      then matAt 69 qMat34 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 8).any (fun i => qIdx_69_odd i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_69_odd i == c)))
      then qNum ⟨69, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨69, by omega⟩ = matAt 69 qMat34 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_69_odd ∨ c ∉ Set.range qIdx_69_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨69, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 8).any (fun i => qIdx_69_odd i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_69_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_69_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_79_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 79 qMat39 a b == matAt 79 qMat39 b a) && (if a.1 % 2 != b.1 % 2 then matAt 79 qMat39 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_79 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨79, by omega⟩ a b == qNum ⟨79, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨79, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨79, by omega⟩ = matAt 79 qMat39 := rfl
  rw [hq]; exact hQ_symm_par_79_raw
def qIdx_79_even : Fin 5 → Fin 34 := fun i => ([⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_79_even_r0 : List ℤ := [4294967296, 0, 0, 0, 0]
def qLZ_79_even_r1 : List ℤ := [-12251, 4294967296, 0, 0, 0]
def qLZ_79_even_r2 : List ℤ := [-169016, 13732, 4294967296, 0, 0]
def qLZ_79_even_r3 : List ℤ := [98799, 10550, -169042, 4294967296, 0]
def qLZ_79_even_r4 : List ℤ := [14604, -40568, 65118, -211544, 4294967296]
def qLZ_79_even_arr : List (List ℤ) := [qLZ_79_even_r0, qLZ_79_even_r1, qLZ_79_even_r2, qLZ_79_even_r3, qLZ_79_even_r4]
def qDZ_79_even_arr : List ℤ := [207441, 197676, 84386, 63586, 132053]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_79_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨79, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 5 => matAt 79 qMat39 (qIdx_79_even i) (qIdx_79_even j))
      (fun i j : Fin 5 => (qLZ_79_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_79_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 5 => qNum ⟨79, by omega⟩ (qIdx_79_even i) (qIdx_79_even j))
      (fun i j : Fin 5 => (qLZ_79_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_79_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨79, by omega⟩ = matAt 79 qMat39 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_79_even := by decide
  have hpar : ∀ i : Fin 5, (qIdx_79_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 5).any (fun i => qIdx_79_even i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_79_even i == c)))
      then matAt 79 qMat39 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 5).any (fun i => qIdx_79_even i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_79_even i == c)))
      then qNum ⟨79, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨79, by omega⟩ = matAt 79 qMat39 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_79_even ∨ c ∉ Set.range qIdx_79_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨79, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 5).any (fun i => qIdx_79_even i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_79_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_79_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_79_odd : Fin 6 → Fin 34 := fun i => ([⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_79_odd_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0]
def qLZ_79_odd_r1 : List ℤ := [-12267, 4294967296, 0, 0, 0, 0]
def qLZ_79_odd_r2 : List ℤ := [-16590, -200415, 4294967296, 0, 0, 0]
def qLZ_79_odd_r3 : List ℤ := [-24453, 82499, -138106, 4294967296, 0, 0]
def qLZ_79_odd_r4 : List ℤ := [-75428, 41398, -36480, 36301, 4294967296, 0]
def qLZ_79_odd_r5 : List ℤ := [4753, 62699, -129470, 21177, 54342, 4294967296]
def qLZ_79_odd_arr : List (List ℤ) := [qLZ_79_odd_r0, qLZ_79_odd_r1, qLZ_79_odd_r2, qLZ_79_odd_r3, qLZ_79_odd_r4, qLZ_79_odd_r5]
def qDZ_79_odd_arr : List ℤ := [173394, 139485, 96855, 135009, 59795, 146209]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_79_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨79, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 6 => matAt 79 qMat39 (qIdx_79_odd i) (qIdx_79_odd j))
      (fun i j : Fin 6 => (qLZ_79_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_79_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 6 => qNum ⟨79, by omega⟩ (qIdx_79_odd i) (qIdx_79_odd j))
      (fun i j : Fin 6 => (qLZ_79_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_79_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨79, by omega⟩ = matAt 79 qMat39 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_79_odd := by decide
  have hpar : ∀ i : Fin 6, (qIdx_79_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 6).any (fun i => qIdx_79_odd i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_79_odd i == c)))
      then matAt 79 qMat39 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 6).any (fun i => qIdx_79_odd i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_79_odd i == c)))
      then qNum ⟨79, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨79, by omega⟩ = matAt 79 qMat39 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_79_odd ∨ c ∉ Set.range qIdx_79_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨79, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 6).any (fun i => qIdx_79_odd i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_79_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_79_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_89_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 89 qMat44 a b == matAt 89 qMat44 b a) && (if a.1 % 2 != b.1 % 2 then matAt 89 qMat44 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_89 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨89, by omega⟩ a b == qNum ⟨89, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨89, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨89, by omega⟩ = matAt 89 qMat44 := rfl
  rw [hq]; exact hQ_symm_par_89_raw
def qIdx_89_even : Fin 3 → Fin 34 := fun i => ([⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_89_even_r0 : List ℤ := [1073741824, 0, 0]
def qLZ_89_even_r1 : List ℤ := [2828, 1073741824, 0]
def qLZ_89_even_r2 : List ℤ := [-33154, -6374, 1073741824]
def qLZ_89_even_arr : List (List ℤ) := [qLZ_89_even_r0, qLZ_89_even_r1, qLZ_89_even_r2]
def qDZ_89_even_arr : List ℤ := [25098, 63397, 51540]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_89_even : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨89, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 1073741824 1073741824
      (fun i j : Fin 3 => matAt 89 qMat44 (qIdx_89_even i) (qIdx_89_even j))
      (fun i j : Fin 3 => (qLZ_89_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_89_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 1073741824 1073741824
      (fun i j : Fin 3 => qNum ⟨89, by omega⟩ (qIdx_89_even i) (qIdx_89_even j))
      (fun i j : Fin 3 => (qLZ_89_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_89_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨89, by omega⟩ = matAt 89 qMat44 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_89_even := by decide
  have hpar : ∀ i : Fin 3, (qIdx_89_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 3).any (fun i => qIdx_89_even i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_89_even i == c)))
      then matAt 89 qMat44 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 3).any (fun i => qIdx_89_even i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_89_even i == c)))
      then qNum ⟨89, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨89, by omega⟩ = matAt 89 qMat44 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_89_even ∨ c ∉ Set.range qIdx_89_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨89, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 3).any (fun i => qIdx_89_even i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_89_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_89_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_89_odd : Fin 3 → Fin 34 := fun i => ([⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_89_odd_r0 : List ℤ := [2147483648, 0, 0]
def qLZ_89_odd_r1 : List ℤ := [-30426, 2147483648, 0]
def qLZ_89_odd_r2 : List ℤ := [49325, -14990, 2147483648]
def qLZ_89_odd_arr : List (List ℤ) := [qLZ_89_odd_r0, qLZ_89_odd_r1, qLZ_89_odd_r2]
def qDZ_89_odd_arr : List ℤ := [53243, 33473, 46607]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_89_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨89, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 3 => matAt 89 qMat44 (qIdx_89_odd i) (qIdx_89_odd j))
      (fun i j : Fin 3 => (qLZ_89_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_89_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 3 => qNum ⟨89, by omega⟩ (qIdx_89_odd i) (qIdx_89_odd j))
      (fun i j : Fin 3 => (qLZ_89_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_89_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨89, by omega⟩ = matAt 89 qMat44 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_89_odd := by decide
  have hpar : ∀ i : Fin 3, (qIdx_89_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 3).any (fun i => qIdx_89_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_89_odd i == c)))
      then matAt 89 qMat44 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 3).any (fun i => qIdx_89_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_89_odd i == c)))
      then qNum ⟨89, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨89, by omega⟩ = matAt 89 qMat44 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_89_odd ∨ c ∉ Set.range qIdx_89_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨89, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 3).any (fun i => qIdx_89_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_89_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_89_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_99_raw : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (matAt 99 qMat49 a b == matAt 99 qMat49 b a) && (if a.1 % 2 != b.1 % 2 then matAt 99 qMat49 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_99 : allFin (fun a : Fin 34 => allFin (fun b : Fin 34 => (qNum ⟨99, by omega⟩ a b == qNum ⟨99, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨99, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨99, by omega⟩ = matAt 99 qMat49 := rfl
  rw [hq]; exact hQ_symm_par_99_raw
def qIdx_99_odd : Fin 1 → Fin 34 := fun i => ([⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_99_odd_r0 : List ℤ := [268435456]
def qLZ_99_odd_arr : List (List ℤ) := [qLZ_99_odd_r0]
def qDZ_99_odd_arr : List ℤ := [10948]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_99_odd : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨99, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 268435456 268435456
      (fun i j : Fin 1 => matAt 99 qMat49 (qIdx_99_odd i) (qIdx_99_odd j))
      (fun i j : Fin 1 => (qLZ_99_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_99_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 268435456 268435456
      (fun i j : Fin 1 => qNum ⟨99, by omega⟩ (qIdx_99_odd i) (qIdx_99_odd j))
      (fun i j : Fin 1 => (qLZ_99_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_99_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨99, by omega⟩ = matAt 99 qMat49 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_99_odd := by decide
  have hpar : ∀ i : Fin 1, (qIdx_99_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 1).any (fun i => qIdx_99_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_99_odd i == c)))
      then matAt 99 qMat49 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 1).any (fun i => qIdx_99_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_99_odd i == c)))
      then qNum ⟨99, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨99, by omega⟩ = matAt 99 qMat49 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range qIdx_99_odd ∨ c ∉ Set.range qIdx_99_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨99, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 1).any (fun i => qIdx_99_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_99_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_99_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

end PIQEC.Lower.N33
