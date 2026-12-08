import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_0_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 0 qMat0 a b == matAt 0 qMat0 b a) && (if a.1 % 2 != b.1 % 2 then matAt 0 qMat0 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_0 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨0, by omega⟩ a b == qNum ⟨0, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨0, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨0, by omega⟩ = matAt 0 qMat0 := rfl
  rw [hq]; exact hQ_symm_par_0_raw
def qIdx_0_odd : Fin 1 → Fin 35 := fun i => ([⟨17, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_0_odd_r0 : List ℤ := [274877906944]
def qLZ_0_odd_arr : List (List ℤ) := [qLZ_0_odd_r0]
def qDZ_0_odd_arr : List ℤ := [9611]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_0_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨0, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 1 => matAt 0 qMat0 (qIdx_0_odd i) (qIdx_0_odd j))
      (fun i j : Fin 1 => (qLZ_0_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_0_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 1 => qNum ⟨0, by omega⟩ (qIdx_0_odd i) (qIdx_0_odd j))
      (fun i j : Fin 1 => (qLZ_0_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_0_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨0, by omega⟩ = matAt 0 qMat0 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_0_odd := by decide
  have hpar : ∀ i : Fin 1, (qIdx_0_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 1).any (fun i => qIdx_0_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_0_odd i == c)))
      then matAt 0 qMat0 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 1).any (fun i => qIdx_0_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_0_odd i == c)))
      then qNum ⟨0, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨0, by omega⟩ = matAt 0 qMat0 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_0_odd ∨ c ∉ Set.range qIdx_0_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨0, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 1).any (fun i => qIdx_0_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_0_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_0_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_10_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 10 qMat5 a b == matAt 10 qMat5 b a) && (if a.1 % 2 != b.1 % 2 then matAt 10 qMat5 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_10 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨10, by omega⟩ a b == qNum ⟨10, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨10, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨10, by omega⟩ = matAt 10 qMat5 := rfl
  rw [hq]; exact hQ_symm_par_10_raw
def qIdx_10_even : Fin 6 → Fin 35 := fun i => ([⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_10_even_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0]
def qLZ_10_even_r1 : List ℤ := [263646715510, 274877906944, 0, 0, 0, 0]
def qLZ_10_even_r2 : List ℤ := [409708020652, 251971967786, 274877906944, 0, 0, 0]
def qLZ_10_even_r3 : List ℤ := [14112311726, 8640391607, 7625834131, 274877906944, 0, 0]
def qLZ_10_even_r4 : List ℤ := [708654584273, 435794394804, 386770204491, 11991323039, 274877906944, 0]
def qLZ_10_even_r5 : List ℤ := [-16935027346, -10432695827, -9275548756, -76480860, -2625942489, 274877906944]
def qLZ_10_even_arr : List (List ℤ) := [qLZ_10_even_r0, qLZ_10_even_r1, qLZ_10_even_r2, qLZ_10_even_r3, qLZ_10_even_r4, qLZ_10_even_r5]
def qDZ_10_even_arr : List ℤ := [95941, 287050, 206252, 42584, 233979, 78605]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_10_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨10, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 6 => matAt 10 qMat5 (qIdx_10_even i) (qIdx_10_even j))
      (fun i j : Fin 6 => (qLZ_10_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_10_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 6 => qNum ⟨10, by omega⟩ (qIdx_10_even i) (qIdx_10_even j))
      (fun i j : Fin 6 => (qLZ_10_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_10_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨10, by omega⟩ = matAt 10 qMat5 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_10_even := by decide
  have hpar : ∀ i : Fin 6, (qIdx_10_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 6).any (fun i => qIdx_10_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_10_even i == c)))
      then matAt 10 qMat5 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 6).any (fun i => qIdx_10_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_10_even i == c)))
      then qNum ⟨10, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨10, by omega⟩ = matAt 10 qMat5 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_10_even ∨ c ∉ Set.range qIdx_10_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨10, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 6).any (fun i => qIdx_10_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_10_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_10_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_10_odd : Fin 5 → Fin 35 := fun i => ([⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_10_odd_r0 : List ℤ := [137438953472, 0, 0, 0, 0]
def qLZ_10_odd_r1 : List ℤ := [-273441754212, 137438953472, 0, 0, 0]
def qLZ_10_odd_r2 : List ℤ := [159479174280, 14261959169, 137438953472, 0, 0]
def qLZ_10_odd_r3 : List ℤ := [25275031615, 56405912429, 295213065276, 137438953472, 0]
def qLZ_10_odd_r4 : List ℤ := [-212082198842, 272856545559, 888944657357, -6859383382, 137438953472]
def qLZ_10_odd_arr : List (List ℤ) := [qLZ_10_odd_r0, qLZ_10_odd_r1, qLZ_10_odd_r2, qLZ_10_odd_r3, qLZ_10_odd_r4]
def qDZ_10_odd_arr : List ℤ := [7879266, 14757368, 3493, 48513, 63336]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_10_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨10, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 5 => matAt 10 qMat5 (qIdx_10_odd i) (qIdx_10_odd j))
      (fun i j : Fin 5 => (qLZ_10_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_10_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 5 => qNum ⟨10, by omega⟩ (qIdx_10_odd i) (qIdx_10_odd j))
      (fun i j : Fin 5 => (qLZ_10_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_10_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨10, by omega⟩ = matAt 10 qMat5 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_10_odd := by decide
  have hpar : ∀ i : Fin 5, (qIdx_10_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 5).any (fun i => qIdx_10_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_10_odd i == c)))
      then matAt 10 qMat5 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 5).any (fun i => qIdx_10_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_10_odd i == c)))
      then qNum ⟨10, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨10, by omega⟩ = matAt 10 qMat5 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_10_odd ∨ c ∉ Set.range qIdx_10_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨10, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 5).any (fun i => qIdx_10_odd i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_10_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_10_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_20_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 20 qMat10 a b == matAt 20 qMat10 b a) && (if a.1 % 2 != b.1 % 2 then matAt 20 qMat10 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_20 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨20, by omega⟩ a b == qNum ⟨20, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨20, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨20, by omega⟩ = matAt 20 qMat10 := rfl
  rw [hq]; exact hQ_symm_par_20_raw
def qIdx_20_even : Fin 10 → Fin 35 := fun i => ([⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_20_even_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_20_even_r1 : List ℤ := [528441162623, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_20_even_r2 : List ℤ := [369429923867, 73132751495, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def qLZ_20_even_r3 : List ℤ := [470888093016, 159776285428, 50628321724, 274877906944, 0, 0, 0, 0, 0, 0]
def qLZ_20_even_r4 : List ℤ := [414019149544, -365966142454, -584563736830, 80299516126, 274877906944, 0, 0, 0, 0, 0]
def qLZ_20_even_r5 : List ℤ := [460025482445, -93647244416, -169854433919, 105900448911, 117689810955, 274877906944, 0, 0, 0, 0]
def qLZ_20_even_r6 : List ℤ := [6369554132, 67994960202, -12684199445, 24305908472, -18429052585, -39875552638, 274877906944, 0, 0, 0]
def qLZ_20_even_r7 : List ℤ := [-116889053237, 224425811942, -140019232749, 64500198695, -61102658148, -187952335318, 463076062533, 274877906944, 0, 0]
def qLZ_20_even_r8 : List ℤ := [88068355827, -337142896616, 160735365705, -108947346493, 89390945149, 249804268541, -625563024469, -222413691473, 274877906944, 0]
def qLZ_20_even_r9 : List ℤ := [-66584402246, -168644222545, 232880870264, -105253675575, 3939982104, 139009092729, -436963334183, -157175471344, 109045136764, 274877906944]
def qLZ_20_even_arr : List (List ℤ) := [qLZ_20_even_r0, qLZ_20_even_r1, qLZ_20_even_r2, qLZ_20_even_r3, qLZ_20_even_r4, qLZ_20_even_r5, qLZ_20_even_r6, qLZ_20_even_r7, qLZ_20_even_r8, qLZ_20_even_r9]
def qDZ_20_even_arr : List ℤ := [1042789, 995354, 892113, 175532, 15558032, 193586, 68187, 567961, 434512, 111506]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_20_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨20, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 10 => matAt 20 qMat10 (qIdx_20_even i) (qIdx_20_even j))
      (fun i j : Fin 10 => (qLZ_20_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_20_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 10 => qNum ⟨20, by omega⟩ (qIdx_20_even i) (qIdx_20_even j))
      (fun i j : Fin 10 => (qLZ_20_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_20_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨20, by omega⟩ = matAt 20 qMat10 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_20_even := by decide
  have hpar : ∀ i : Fin 10, (qIdx_20_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 10).any (fun i => qIdx_20_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_20_even i == c)))
      then matAt 20 qMat10 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 10).any (fun i => qIdx_20_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_20_even i == c)))
      then qNum ⟨20, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨20, by omega⟩ = matAt 20 qMat10 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_20_even ∨ c ∉ Set.range qIdx_20_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨20, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 10).any (fun i => qIdx_20_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_20_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_20_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_20_odd : Fin 11 → Fin 35 := fun i => ([⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_20_odd_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_20_odd_r1 : List ℤ := [150408161730, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_20_odd_r2 : List ℤ := [107121791527, 47800813705, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_20_odd_r3 : List ℤ := [-174629705131, -193912107014, 28306433399, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def qLZ_20_odd_r4 : List ℤ := [-41643768873, -31741982083, -54463194188, -1138929293921, 274877906944, 0, 0, 0, 0, 0, 0]
def qLZ_20_odd_r5 : List ℤ := [14834902765, -14914749078, 185265336936, -537465046817, 133819855355, 274877906944, 0, 0, 0, 0, 0]
def qLZ_20_odd_r6 : List ℤ := [39922802658, 107787396621, 186545589835, 4444853068830, -1040854608600, -230545831530, 274877906944, 0, 0, 0, 0]
def qLZ_20_odd_r7 : List ℤ := [-80105624861, -70249446852, -1238996157417, 8720005254173, -2080375903338, -1287753096648, 390839612644, 274877906944, 0, 0, 0]
def qLZ_20_odd_r8 : List ℤ := [-68301963058, 125947189905, -396917923507, 3629166424825, -872348068486, -476917845521, 173301378111, 87746825579, 274877906944, 0, 0]
def qLZ_20_odd_r9 : List ℤ := [-54224919315, 21655029714, 1134989138202, 4438179297342, -992151519461, 274140127455, 296566069725, -117106619751, -9610917125, 274877906944, 0]
def qLZ_20_odd_r10 : List ℤ := [17584428, -162841207432, -2619077844889, -3834458996093, 803808975787, -1095819045708, -348455174172, 333319995113, 83701737774, -400469840115, 274877906944]
def qLZ_20_odd_arr : List (List ℤ) := [qLZ_20_odd_r0, qLZ_20_odd_r1, qLZ_20_odd_r2, qLZ_20_odd_r3, qLZ_20_odd_r4, qLZ_20_odd_r5, qLZ_20_odd_r6, qLZ_20_odd_r7, qLZ_20_odd_r8, qLZ_20_odd_r9, qLZ_20_odd_r10]
def qDZ_20_odd_arr : List ℤ := [171783175, 234412072, 15024738, 566121, 4146351, 263712, 1625162, 4120772, 100758, 894588, 612383]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_20_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨20, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 11 => matAt 20 qMat10 (qIdx_20_odd i) (qIdx_20_odd j))
      (fun i j : Fin 11 => (qLZ_20_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_20_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 11 => qNum ⟨20, by omega⟩ (qIdx_20_odd i) (qIdx_20_odd j))
      (fun i j : Fin 11 => (qLZ_20_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_20_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨20, by omega⟩ = matAt 20 qMat10 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_20_odd := by decide
  have hpar : ∀ i : Fin 11, (qIdx_20_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 11).any (fun i => qIdx_20_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_20_odd i == c)))
      then matAt 20 qMat10 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 11).any (fun i => qIdx_20_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_20_odd i == c)))
      then qNum ⟨20, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨20, by omega⟩ = matAt 20 qMat10 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_20_odd ∨ c ∉ Set.range qIdx_20_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨20, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 11).any (fun i => qIdx_20_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_20_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_20_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_30_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 30 qMat15 a b == matAt 30 qMat15 b a) && (if a.1 % 2 != b.1 % 2 then matAt 30 qMat15 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_30 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨30, by omega⟩ a b == qNum ⟨30, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨30, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨30, by omega⟩ = matAt 30 qMat15 := rfl
  rw [hq]; exact hQ_symm_par_30_raw
def qIdx_30_even : Fin 16 → Fin 35 := fun i => ([⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_30_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_even_r1 : List ℤ := [-136710708697, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_even_r2 : List ℤ := [-118037903152, 97477183393, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_even_r3 : List ℤ := [-93428660681, 37275423385, 292817179516, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_even_r4 : List ℤ := [-106314296057, -4235277169, 425356790563, 58469709461, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_even_r5 : List ℤ := [22915288817, -41821359213, 864483230285, 63909171606, 365379824433, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_even_r6 : List ℤ := [127734359565, -144828827570, 625473889601, 30733531314, 359618901297, 123602824706, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_even_r7 : List ℤ := [29426676311, -172928216989, 265019682838, -30720955851, 393633289090, 156175652949, 236127706327, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_even_r8 : List ℤ := [8484379171, -36901647317, 167876110204, -50302703926, 190710537908, 74523611668, 91114395375, 37735232868, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_even_r9 : List ℤ := [-69881929150, 157665905487, -124950656432, -49097865762, 245781120562, 132613332172, 258739953347, 247634041651, 45110987001, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_30_even_r10 : List ℤ := [-197857435240, 244386156310, -495239348050, 122340226069, 34334399139, 69447244440, 277117523924, 363874123787, -80620726684, 193442240756, 137438953472, 0, 0, 0, 0, 0]
def qLZ_30_even_r11 : List ℤ := [-152200998885, 249492193242, -295599831028, 270525470764, 49699522572, 72892639034, 298940800763, 395063525389, -162170080093, 227846016758, 181495387309, 137438953472, 0, 0, 0, 0]
def qLZ_30_even_r12 : List ℤ := [98189997620, 76940489413, 453159264143, 1008858552340, 443817563845, 243123043868, 747296061832, 817627152033, -606030031507, 471659192395, 529715430358, 407983823580, 137438953472, 0, 0, 0]
def qLZ_30_even_r13 : List ℤ := [125078621667, -256859444127, 1268473315369, 31289721947, 665440830816, 218963339217, 184477413291, -29952299101, 37227726592, -40093964937, -30867022415, -2430238855, 7872371821, 137438953472, 0, 0]
def qLZ_30_even_r14 : List ℤ := [-96144113309, 222441126432, 1595732735116, -1119556867365, 714571507225, 189990428275, -358912258529, -685286378871, 858663795855, -355986365179, -630004158987, -486580826869, -154072793051, 65767997538, 137438953472, 0]
def qLZ_30_even_r15 : List ℤ := [-983424151138, 1192024151153, 1188939140728, -3024931305567, 258637982500, -48127851404, -1420837457775, -1751589941094, 2174153939067, -879534151567, -1592887121105, -1291130031286, -428095190501, 96708194307, 307573926675, 137438953472]
def qLZ_30_even_arr : List (List ℤ) := [qLZ_30_even_r0, qLZ_30_even_r1, qLZ_30_even_r2, qLZ_30_even_r3, qLZ_30_even_r4, qLZ_30_even_r5, qLZ_30_even_r6, qLZ_30_even_r7, qLZ_30_even_r8, qLZ_30_even_r9, qLZ_30_even_r10, qLZ_30_even_r11, qLZ_30_even_r12, qLZ_30_even_r13, qLZ_30_even_r14, qLZ_30_even_r15]
def qDZ_30_even_arr : List ℤ := [6447961, 29753886, 1143594, 13476847, 5661282, 1484119, 309014, 675546, 123358, 771586, 686601, 209486, 986762, 284051, 1178368, 724790]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_30_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨30, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 16 => matAt 30 qMat15 (qIdx_30_even i) (qIdx_30_even j))
      (fun i j : Fin 16 => (qLZ_30_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_30_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 16 => qNum ⟨30, by omega⟩ (qIdx_30_even i) (qIdx_30_even j))
      (fun i j : Fin 16 => (qLZ_30_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_30_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨30, by omega⟩ = matAt 30 qMat15 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_30_even := by decide
  have hpar : ∀ i : Fin 16, (qIdx_30_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 16).any (fun i => qIdx_30_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_30_even i == c)))
      then matAt 30 qMat15 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 16).any (fun i => qIdx_30_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_30_even i == c)))
      then qNum ⟨30, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨30, by omega⟩ = matAt 30 qMat15 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_30_even ∨ c ∉ Set.range qIdx_30_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨30, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 16).any (fun i => qIdx_30_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_30_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_30_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_30_odd : Fin 15 → Fin 35 := fun i => ([⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_30_odd_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_odd_r1 : List ℤ := [-49919330409, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_odd_r2 : List ℤ := [-87583245539, 2403335454, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_odd_r3 : List ℤ := [-88003799337, -109121322253, -12781488267, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_odd_r4 : List ℤ := [-188384914856, -34004146103, -57927581854, 122965170596, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_odd_r5 : List ℤ := [28667791167, 63398701318, -47887432777, -70985400594, 268144264596, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_odd_r6 : List ℤ := [-6907063071, 105685609847, -32698271948, 23448771794, -242768937509, -130468340350, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_odd_r7 : List ℤ := [30463960607, 129472038245, -34991151785, 295256337385, -43073176848, 37430355777, 36204865003, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_30_odd_r8 : List ℤ := [2338593542, 44663848030, -56381481987, 421243506385, 589639419728, 385820922727, -178218158971, 188418807773, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_30_odd_r9 : List ℤ := [-21485003876, -108563721825, 74526058738, 342643404277, 225776862595, 188343341747, -156649274614, 127101978505, 73323898348, 137438953472, 0, 0, 0, 0, 0]
def qLZ_30_odd_r10 : List ℤ := [42957155443, -66201041346, 60420780743, 190968884194, -646690677509, -295525283835, 152099324423, 31367502123, -17515743202, 41412746794, 137438953472, 0, 0, 0, 0]
def qLZ_30_odd_r11 : List ℤ := [186395551271, -62554751184, 2798694822, 91377497123, 1141227314372, 679582185114, -416204154912, 149883497353, 127123322886, 8272439020, -76653855072, 137438953472, 0, 0, 0]
def qLZ_30_odd_r12 : List ℤ := [179048635621, 82542591555, -84486343021, -39281909636, 1784478836334, 991024172789, -546354683289, 157094442793, 163216832664, -33877509951, -183402150812, 102053942116, 137438953472, 0, 0]
def qLZ_30_odd_r13 : List ℤ := [60782895430, 291691775958, -52845713963, -177484791854, 94624017925, 40966875223, 48927427561, -4358253203, 1510755857, -33964691802, -45507804962, -2576538362, 11285061763, 137438953472, 0]
def qLZ_30_odd_r14 : List ℤ := [-405759485470, -29544310308, 73902788673, 487032116052, -503315007830, -269323872057, 133884826201, 37913787173, -2943705576, 46583435692, 68732269332, -73427029287, -32511873605, -13136067161, 137438953472]
def qLZ_30_odd_arr : List (List ℤ) := [qLZ_30_odd_r0, qLZ_30_odd_r1, qLZ_30_odd_r2, qLZ_30_odd_r3, qLZ_30_odd_r4, qLZ_30_odd_r5, qLZ_30_odd_r6, qLZ_30_odd_r7, qLZ_30_odd_r8, qLZ_30_odd_r9, qLZ_30_odd_r10, qLZ_30_odd_r11, qLZ_30_odd_r12, qLZ_30_odd_r13, qLZ_30_odd_r14]
def qDZ_30_odd_arr : List ℤ := [44564691, 91238187, 222964725, 30281132, 638838, 2091702, 191755, 1616639, 569917, 289944, 201438, 242816, 269746, 120258, 337397]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_30_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨30, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 15 => matAt 30 qMat15 (qIdx_30_odd i) (qIdx_30_odd j))
      (fun i j : Fin 15 => (qLZ_30_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_30_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 15 => qNum ⟨30, by omega⟩ (qIdx_30_odd i) (qIdx_30_odd j))
      (fun i j : Fin 15 => (qLZ_30_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_30_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨30, by omega⟩ = matAt 30 qMat15 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_30_odd := by decide
  have hpar : ∀ i : Fin 15, (qIdx_30_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 15).any (fun i => qIdx_30_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_30_odd i == c)))
      then matAt 30 qMat15 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 15).any (fun i => qIdx_30_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_30_odd i == c)))
      then qNum ⟨30, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨30, by omega⟩ = matAt 30 qMat15 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_30_odd ∨ c ∉ Set.range qIdx_30_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨30, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 15).any (fun i => qIdx_30_odd i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_30_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_30_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_40_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 40 qMat20 a b == matAt 40 qMat20 b a) && (if a.1 % 2 != b.1 % 2 then matAt 40 qMat20 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_40 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨40, by omega⟩ a b == qNum ⟨40, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨40, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨40, by omega⟩ = matAt 40 qMat20 := rfl
  rw [hq]; exact hQ_symm_par_40_raw
def qIdx_40_even : Fin 16 → Fin 35 := fun i => ([⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_40_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_even_r1 : List ℤ := [-56463834677, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_even_r2 : List ℤ := [-39892172974, 26301209095, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_even_r3 : List ℤ := [9455443507, -71587015300, -16004765775, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_even_r4 : List ℤ := [42421421281, -317347400053, -72368846568, 169123715730, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_even_r5 : List ℤ := [-38915046260, -387323158933, -66691280891, 227748150975, 168394910141, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_even_r6 : List ℤ := [-169045807631, -415539833234, -40934187063, 274583014350, 202924171798, 162124449229, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_even_r7 : List ℤ := [-269897254565, -27745855544, 59546734827, 79854105251, 58811694567, 101934617030, 69860319651, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_even_r8 : List ℤ := [-303176816239, 398186783821, 151366466175, -152271529204, -112987748845, 8547563458, 62338228325, 117455226767, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_even_r9 : List ℤ := [-172914850243, 447841955715, 129745030088, -211263791747, -156499566630, -49595998047, 27248967392, 72791855784, 43145597411, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_40_even_r10 : List ℤ := [-133250772690, 910198153904, 211417820713, -480981389556, -356163883217, -177685892764, -251505769, 71045251564, 60258159234, 128609382728, 137438953472, 0, 0, 0, 0, 0]
def qLZ_40_even_r11 : List ℤ := [-25879588193, 1144055545586, 231788898007, -638089107786, -472412333114, -273254068994, -36419892476, 39379928897, 57930451815, 140682146944, 113561611399, 137438953472, 0, 0, 0, 0]
def qLZ_40_even_r12 : List ℤ := [298259773095, 945869902024, 115176680899, -602904175320, -446300354294, -338493217989, -111506116622, -79961221387, 7983864539, 69708135907, 104040188528, 108082968738, 137438953472, 0, 0, 0]
def qLZ_40_even_r13 : List ℤ := [366195699614, -1593622103525, -402134090239, 810704328067, 600406205910, 264385942062, -33338174197, -171115475166, -121936845429, -244068669675, -147965722886, -78177435229, 6770395542, 137438953472, 0, 0]
def qLZ_40_even_r14 : List ℤ := [160493396146, -2340097960629, -500184194097, 1279463001241, 947441158980, 521085094879, 47094463921, -118448630976, -131946452164, -303440438283, -229197891168, -159987234887, -18937921180, 30041898826, 137438953472, 0]
def qLZ_40_even_r15 : List ℤ := [127129045567, -2893347348262, -601501171293, 1598638449116, 1183823195635, 669405317455, 76412501979, -121385164601, -154227843557, -364754565569, -285782475628, -206554634377, -28955070413, 33679106765, 103146539318, 137438953472]
def qLZ_40_even_arr : List (List ℤ) := [qLZ_40_even_r0, qLZ_40_even_r1, qLZ_40_even_r2, qLZ_40_even_r3, qLZ_40_even_r4, qLZ_40_even_r5, qLZ_40_even_r6, qLZ_40_even_r7, qLZ_40_even_r8, qLZ_40_even_r9, qLZ_40_even_r10, qLZ_40_even_r11, qLZ_40_even_r12, qLZ_40_even_r13, qLZ_40_even_r14, qLZ_40_even_r15]
def qDZ_40_even_arr : List ℤ := [15663971, 297502, 141039, 393144, 1688993, 405363, 547849, 448988, 504329, 137247, 189160, 146888, 459736, 403749, 178430, 235167]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_40_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨40, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 16 => matAt 40 qMat20 (qIdx_40_even i) (qIdx_40_even j))
      (fun i j : Fin 16 => (qLZ_40_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_40_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 16 => qNum ⟨40, by omega⟩ (qIdx_40_even i) (qIdx_40_even j))
      (fun i j : Fin 16 => (qLZ_40_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_40_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨40, by omega⟩ = matAt 40 qMat20 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_40_even := by decide
  have hpar : ∀ i : Fin 16, (qIdx_40_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 16).any (fun i => qIdx_40_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_40_even i == c)))
      then matAt 40 qMat20 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 16).any (fun i => qIdx_40_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_40_even i == c)))
      then qNum ⟨40, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨40, by omega⟩ = matAt 40 qMat20 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_40_even ∨ c ∉ Set.range qIdx_40_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨40, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 16).any (fun i => qIdx_40_even i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_40_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_40_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_40_odd : Fin 16 → Fin 35 := fun i => ([⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_40_odd_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_odd_r1 : List ℤ := [101949625964, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_odd_r2 : List ℤ := [19762131956, 66542215167, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_odd_r3 : List ℤ := [-68803438653, 23038470787, -2606178891, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_odd_r4 : List ℤ := [43054379151, 37841024208, -2062041127, -89229258962, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_odd_r5 : List ℤ := [-45927333804, -36375607564, 52511827451, 505465555910, -281211861122, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_odd_r6 : List ℤ := [-105716026956, 35410795780, 36916276469, 611801140063, -289822302313, 132043460606, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_odd_r7 : List ℤ := [-61164022358, 27296334949, -8348567172, 1467150308, 23137371394, -9494573240, 9285537170, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_odd_r8 : List ℤ := [-9879792602, 162016524378, -48183444665, -229010492006, 205301188755, -76656515394, 11741867390, 147831269526, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_40_odd_r9 : List ℤ := [-248816444134, 89089546722, -82959571154, -509926392428, 359659857182, -161376966761, -15639021329, 258207343182, 113380463754, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_40_odd_r10 : List ℤ := [-261446471239, -31794079246, 15336687646, -213718256790, 130957500438, -71634920502, -16979076502, 131580330272, 4562774293, 68368912999, 137438953472, 0, 0, 0, 0, 0]
def qLZ_40_odd_r11 : List ℤ := [-136304909475, 31200244711, 2945461810, -395561927720, 237450658955, -109719153705, -29533072168, 121009755876, 38980167170, 51692418114, 53941005549, 137438953472, 0, 0, 0, 0]
def qLZ_40_odd_r12 : List ℤ := [-120253619958, 59341630607, 75635199613, -377561908606, 222311738901, -101003586174, -31223820553, 107515022359, 29499566092, 48880079251, 68386659612, 114810745305, 137438953472, 0, 0, 0]
def qLZ_40_odd_r13 : List ℤ := [-134455540641, -16339235861, 106022262257, 1205045331927, -629825989623, 279651369362, 119986947179, -45347493608, -63509139439, -44690718994, -17083962433, -120972933742, -3264277546, 137438953472, 0, 0]
def qLZ_40_odd_r14 : List ℤ := [-6278989486, -162047371505, -96298465734, -1354189293928, 642674502766, -308223057109, -162945962308, 5421693324, -26961370160, 89681548397, 71634708368, 173732144029, 1518789767, -95727005013, 137438953472, 0]
def qLZ_40_odd_r15 : List ℤ := [15385612367, -152086883043, -155983342309, -42577258668, -15613138231, -4480310511, -16380230201, -62409552346, -36911383252, -438654781, -35681683268, -73277491097, -87563390366, -27792323643, 40725321868, 137438953472]
def qLZ_40_odd_arr : List (List ℤ) := [qLZ_40_odd_r0, qLZ_40_odd_r1, qLZ_40_odd_r2, qLZ_40_odd_r3, qLZ_40_odd_r4, qLZ_40_odd_r5, qLZ_40_odd_r6, qLZ_40_odd_r7, qLZ_40_odd_r8, qLZ_40_odd_r9, qLZ_40_odd_r10, qLZ_40_odd_r11, qLZ_40_odd_r12, qLZ_40_odd_r13, qLZ_40_odd_r14, qLZ_40_odd_r15]
def qDZ_40_odd_arr : List ℤ := [38243131, 36102369, 212962797, 2536333, 276797, 2164261, 722077, 92251, 341093, 677597, 359185, 110510, 218876, 653515, 383513, 295948]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_40_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨40, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 16 => matAt 40 qMat20 (qIdx_40_odd i) (qIdx_40_odd j))
      (fun i j : Fin 16 => (qLZ_40_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_40_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 16 => qNum ⟨40, by omega⟩ (qIdx_40_odd i) (qIdx_40_odd j))
      (fun i j : Fin 16 => (qLZ_40_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => qDZ_40_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨40, by omega⟩ = matAt 40 qMat20 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_40_odd := by decide
  have hpar : ∀ i : Fin 16, (qIdx_40_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 16).any (fun i => qIdx_40_odd i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_40_odd i == c)))
      then matAt 40 qMat20 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 16).any (fun i => qIdx_40_odd i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_40_odd i == c)))
      then qNum ⟨40, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨40, by omega⟩ = matAt 40 qMat20 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_40_odd ∨ c ∉ Set.range qIdx_40_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨40, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 16).any (fun i => qIdx_40_odd i == r)) ||
          !((List.finRange 16).any (fun i => qIdx_40_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_40_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_50_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 50 qMat25 a b == matAt 50 qMat25 b a) && (if a.1 % 2 != b.1 % 2 then matAt 50 qMat25 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_50 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨50, by omega⟩ a b == qNum ⟨50, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨50, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨50, by omega⟩ = matAt 50 qMat25 := rfl
  rw [hq]; exact hQ_symm_par_50_raw
def qIdx_50_even : Fin 14 → Fin 35 := fun i => ([⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_50_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_50_even_r1 : List ℤ := [-10884495167, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_50_even_r2 : List ℤ := [25087764101, -130899904836, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_50_even_r3 : List ℤ := [21864345794, -117399948889, 57084714018, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_50_even_r4 : List ℤ := [47417422081, -73361225081, 76585245048, 58570525264, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_50_even_r5 : List ℤ := [-665989774, -93347852731, 23507534880, 24451641574, -52963265925, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_50_even_r6 : List ℤ := [-64537339477, 32640332602, -86727184775, -61715966634, -199530327299, 101336185573, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_50_even_r7 : List ℤ := [-63564159632, 103255417803, -103943198625, -79829349302, -157892440779, 47354951127, 46712134047, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_50_even_r8 : List ℤ := [71340534239, -187016705962, 135191043022, 108644165029, 138577900870, -686799174, -41315913192, -61362909670, 137438953472, 0, 0, 0, 0, 0]
def qLZ_50_even_r9 : List ℤ := [162732942759, -397981071245, 300922353741, 240165012789, 331643632856, -22675049364, -98713746932, -141133809232, 73426549514, 137438953472, 0, 0, 0, 0]
def qLZ_50_even_r10 : List ℤ := [60782191817, -168319088960, 117523272015, 94971873060, 113191291255, 6037170873, -33797959394, -51916510348, 29183917565, 24734200187, 137438953472, 0, 0, 0]
def qLZ_50_even_r11 : List ℤ := [-8249575325, -15511575714, -5958224691, -2617831784, -36195383635, 27469842595, 10579646632, 8601507444, -532564529, -1142981931, 1798112126, 137438953472, 0, 0]
def qLZ_50_even_r12 : List ℤ := [-72756400479, 110977565917, -117097640823, -89443524601, -184648146445, 59530852489, 54595973167, 65817161687, -26847478572, -24385876426, -31744125983, 16376973134, 137438953472, 0]
def qLZ_50_even_r13 : List ℤ := [48587140456, -154821488717, 99222266760, 81346989956, 79461943193, 19792231848, -23845962729, -40675105092, 25134402067, 20939071933, 36693783984, 5186870588, -6594258021, 137438953472]
def qLZ_50_even_arr : List (List ℤ) := [qLZ_50_even_r0, qLZ_50_even_r1, qLZ_50_even_r2, qLZ_50_even_r3, qLZ_50_even_r4, qLZ_50_even_r5, qLZ_50_even_r6, qLZ_50_even_r7, qLZ_50_even_r8, qLZ_50_even_r9, qLZ_50_even_r10, qLZ_50_even_r11, qLZ_50_even_r12, qLZ_50_even_r13]
def qDZ_50_even_arr : List ℤ := [434630, 274782, 520729, 283437, 1081900, 193559, 629779, 276040, 411548, 805485, 107893, 95227, 201083, 220401]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_50_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨50, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 14 => matAt 50 qMat25 (qIdx_50_even i) (qIdx_50_even j))
      (fun i j : Fin 14 => (qLZ_50_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_50_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 14 => qNum ⟨50, by omega⟩ (qIdx_50_even i) (qIdx_50_even j))
      (fun i j : Fin 14 => (qLZ_50_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_50_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨50, by omega⟩ = matAt 50 qMat25 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_50_even := by decide
  have hpar : ∀ i : Fin 14, (qIdx_50_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 14).any (fun i => qIdx_50_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_50_even i == c)))
      then matAt 50 qMat25 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 14).any (fun i => qIdx_50_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_50_even i == c)))
      then qNum ⟨50, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨50, by omega⟩ = matAt 50 qMat25 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_50_even ∨ c ∉ Set.range qIdx_50_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨50, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 14).any (fun i => qIdx_50_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_50_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_50_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_50_odd : Fin 13 → Fin 35 := fun i => ([⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_50_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_50_odd_r1 : List ℤ := [-6380303052, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_50_odd_r2 : List ℤ := [-25272926791, -49579429733, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_50_odd_r3 : List ℤ := [-41268986172, -31077788907, 90248542687, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_50_odd_r4 : List ℤ := [-16550694131, -31987509572, 49745476481, 34032045941, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_50_odd_r5 : List ℤ := [-65305106119, -52328267532, 3476093301, 51355527985, 866923655702, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_50_odd_r6 : List ℤ := [-27584948210, 19826513928, -107200984367, 33642006740, 450712324281, 37045661160, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_50_odd_r7 : List ℤ := [98155023542, 171123110303, -85975057753, 40724969133, -263183921014, -26201338142, 38048042202, 68719476736, 0, 0, 0, 0, 0]
def qLZ_50_odd_r8 : List ℤ := [60750715337, 19540442694, -27140468847, -109833789733, -333961462535, -17787130728, -47637868008, -14619241575, 68719476736, 0, 0, 0, 0]
def qLZ_50_odd_r9 : List ℤ := [27561990803, -35394066278, -28324945026, -32332919170, 99387401207, 11063177663, -12076680390, -5931334387, 23181222649, 68719476736, 0, 0, 0]
def qLZ_50_odd_r10 : List ℤ := [-17782830355, -55322825878, -127598914551, 29333615208, 863547908574, 71449424221, 44619158101, 73407262, -2609490720, 13671169512, 68719476736, 0, 0]
def qLZ_50_odd_r11 : List ℤ := [-89437340108, 298279847360, -204687902326, 300652487065, 163622244610, -8455362449, 245656397737, 99435012581, -198325325129, -28070435535, -7643208310, 68719476736, 0]
def qLZ_50_odd_r12 : List ℤ := [17331363218, 102050417642, 87616329629, 16017686270, -656286635234, -57760656288, -14502053356, 19807342191, -13605273204, -14262911316, -37877073059, 5603958610, 68719476736]
def qLZ_50_odd_arr : List (List ℤ) := [qLZ_50_odd_r0, qLZ_50_odd_r1, qLZ_50_odd_r2, qLZ_50_odd_r3, qLZ_50_odd_r4, qLZ_50_odd_r5, qLZ_50_odd_r6, qLZ_50_odd_r7, qLZ_50_odd_r8, qLZ_50_odd_r9, qLZ_50_odd_r10, qLZ_50_odd_r11, qLZ_50_odd_r12]
def qDZ_50_odd_arr : List ℤ := [25557736, 8025234, 16190257, 14293591, 149297, 8812580, 280344, 436332, 119362, 182987, 152304, 579557, 45000]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_50_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨50, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 13 => matAt 50 qMat25 (qIdx_50_odd i) (qIdx_50_odd j))
      (fun i j : Fin 13 => (qLZ_50_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_50_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 13 => qNum ⟨50, by omega⟩ (qIdx_50_odd i) (qIdx_50_odd j))
      (fun i j : Fin 13 => (qLZ_50_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_50_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨50, by omega⟩ = matAt 50 qMat25 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_50_odd := by decide
  have hpar : ∀ i : Fin 13, (qIdx_50_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 13).any (fun i => qIdx_50_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_50_odd i == c)))
      then matAt 50 qMat25 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 13).any (fun i => qIdx_50_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_50_odd i == c)))
      then qNum ⟨50, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨50, by omega⟩ = matAt 50 qMat25 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_50_odd ∨ c ∉ Set.range qIdx_50_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨50, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 13).any (fun i => qIdx_50_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_50_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_50_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_60_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 60 qMat30 a b == matAt 60 qMat30 b a) && (if a.1 % 2 != b.1 % 2 then matAt 60 qMat30 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_60 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨60, by omega⟩ a b == qNum ⟨60, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨60, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨60, by omega⟩ = matAt 60 qMat30 := rfl
  rw [hq]; exact hQ_symm_par_60_raw
def qIdx_60_even : Fin 11 → Fin 35 := fun i => ([⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_60_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_60_even_r1 : List ℤ := [261475, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_60_even_r2 : List ℤ := [1122355, 5213533, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_60_even_r3 : List ℤ := [1957163, 421426, 1170404, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_60_even_r4 : List ℤ := [-317141, -105030, 426678, 177168, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_60_even_r5 : List ℤ := [1011847, 706006, 184168, -3324553, -2390766, 137438953472, 0, 0, 0, 0, 0]
def qLZ_60_even_r6 : List ℤ := [-2547092, -179026, -1014662, 713996, 2421756, -3244050, 137438953472, 0, 0, 0, 0]
def qLZ_60_even_r7 : List ℤ := [2232648, 3828082, 1499126, -54721, -2571667, 2089113, -7644384, 137438953472, 0, 0, 0]
def qLZ_60_even_r8 : List ℤ := [353328, -463786, -1361470, -770652, 871279, 209571, -1817851, 1283706, 137438953472, 0, 0]
def qLZ_60_even_r9 : List ℤ := [10189, -1220837, 798697, 1824034, 469278, -1091627, 4916515, -3920921, -1352992, 137438953472, 0]
def qLZ_60_even_r10 : List ℤ := [-592850, 323308, -468512, -862826, 932501, 235055, -3248030, 387456, 306321, -3999074, 137438953472]
def qLZ_60_even_arr : List (List ℤ) := [qLZ_60_even_r0, qLZ_60_even_r1, qLZ_60_even_r2, qLZ_60_even_r3, qLZ_60_even_r4, qLZ_60_even_r5, qLZ_60_even_r6, qLZ_60_even_r7, qLZ_60_even_r8, qLZ_60_even_r9, qLZ_60_even_r10]
def qDZ_60_even_arr : List ℤ := [504250, 115100, 363867, 230303, 127395, 367733, 137827, 263314, 444886, 182796, 294194]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_60_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨60, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 11 => matAt 60 qMat30 (qIdx_60_even i) (qIdx_60_even j))
      (fun i j : Fin 11 => (qLZ_60_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_60_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 11 => qNum ⟨60, by omega⟩ (qIdx_60_even i) (qIdx_60_even j))
      (fun i j : Fin 11 => (qLZ_60_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_60_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨60, by omega⟩ = matAt 60 qMat30 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_60_even := by decide
  have hpar : ∀ i : Fin 11, (qIdx_60_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 11).any (fun i => qIdx_60_even i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_60_even i == c)))
      then matAt 60 qMat30 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 11).any (fun i => qIdx_60_even i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_60_even i == c)))
      then qNum ⟨60, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨60, by omega⟩ = matAt 60 qMat30 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_60_even ∨ c ∉ Set.range qIdx_60_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨60, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 11).any (fun i => qIdx_60_even i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_60_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_60_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_60_odd : Fin 11 → Fin 35 := fun i => ([⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_60_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_60_odd_r1 : List ℤ := [33288174193, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_60_odd_r2 : List ℤ := [-17300035421, -111333306616, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_60_odd_r3 : List ℤ := [107061847233, 437702519051, -218113948894, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_60_odd_r4 : List ℤ := [42568125586, -314186046803, 173004078474, -43752194243, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_60_odd_r5 : List ℤ := [-208460224382, 11567752973, -34852240362, 2656284172, -49064710012, 68719476736, 0, 0, 0, 0, 0]
def qLZ_60_odd_r6 : List ℤ := [-21716389688, -348635747946, 182483403661, -48200964437, 24591697610, -6519506060, 68719476736, 0, 0, 0, 0]
def qLZ_60_odd_r7 : List ℤ := [74497228989, -198585257862, 115902485317, -27895545353, 34041932378, -19152859989, 8708364292, 68719476736, 0, 0, 0]
def qLZ_60_odd_r8 : List ℤ := [-155662927939, 1301472226671, -713819047829, 181144723197, -146402638101, 66422403562, -49424607558, -52490123474, 68719476736, 0, 0]
def qLZ_60_odd_r9 : List ℤ := [-76970508981, 1277867175718, -690438203430, 177485837761, -126249477490, 51748653660, -46762036846, -45203607395, 52622940966, 68719476736, 0]
def qLZ_60_odd_r10 : List ℤ := [-1035719138, -37520026876, 19818939650, -5193863998, 2947138878, -932872189, 1298667274, 1051477552, -1350669140, -1069949988, 68719476736]
def qLZ_60_odd_arr : List (List ℤ) := [qLZ_60_odd_r0, qLZ_60_odd_r1, qLZ_60_odd_r2, qLZ_60_odd_r3, qLZ_60_odd_r4, qLZ_60_odd_r5, qLZ_60_odd_r6, qLZ_60_odd_r7, qLZ_60_odd_r8, qLZ_60_odd_r9, qLZ_60_odd_r10]
def qDZ_60_odd_arr : List ℤ := [6133559, 182371, 273140, 670995, 294997, 401294, 228872, 188656, 686079, 157236, 128515]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_60_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨60, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 11 => matAt 60 qMat30 (qIdx_60_odd i) (qIdx_60_odd j))
      (fun i j : Fin 11 => (qLZ_60_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_60_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 11 => qNum ⟨60, by omega⟩ (qIdx_60_odd i) (qIdx_60_odd j))
      (fun i j : Fin 11 => (qLZ_60_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => qDZ_60_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨60, by omega⟩ = matAt 60 qMat30 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_60_odd := by decide
  have hpar : ∀ i : Fin 11, (qIdx_60_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 11).any (fun i => qIdx_60_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_60_odd i == c)))
      then matAt 60 qMat30 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 11).any (fun i => qIdx_60_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_60_odd i == c)))
      then qNum ⟨60, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨60, by omega⟩ = matAt 60 qMat30 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_60_odd ∨ c ∉ Set.range qIdx_60_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨60, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 11).any (fun i => qIdx_60_odd i == r)) ||
          !((List.finRange 11).any (fun i => qIdx_60_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_60_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_70_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 70 qMat35 a b == matAt 70 qMat35 b a) && (if a.1 % 2 != b.1 % 2 then matAt 70 qMat35 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_70 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨70, by omega⟩ a b == qNum ⟨70, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨70, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨70, by omega⟩ = matAt 70 qMat35 := rfl
  rw [hq]; exact hQ_symm_par_70_raw
def qIdx_70_even : Fin 9 → Fin 35 := fun i => ([⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_70_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_70_even_r1 : List ℤ := [-4336045, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_70_even_r2 : List ℤ := [-3572796, 1373679, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_70_even_r3 : List ℤ := [4875549, -1582665, -1195860, 137438953472, 0, 0, 0, 0, 0]
def qLZ_70_even_r4 : List ℤ := [-2578257, -45780, 708810, -1683573, 137438953472, 0, 0, 0, 0]
def qLZ_70_even_r5 : List ℤ := [-10168616, 2830003, 855041, -2277731, 1047112, 137438953472, 0, 0, 0]
def qLZ_70_even_r6 : List ℤ := [-3801572, 1522005, -512747, -1702750, 393160, 5030246, 137438953472, 0, 0]
def qLZ_70_even_r7 : List ℤ := [-3408996, 1465212, 393721, -1092142, 932566, 6632132, 1822348, 137438953472, 0]
def qLZ_70_even_r8 : List ℤ := [1503756, -500527, -153336, 1453603, 317236, -772010, 385443, -165255, 137438953472]
def qLZ_70_even_arr : List (List ℤ) := [qLZ_70_even_r0, qLZ_70_even_r1, qLZ_70_even_r2, qLZ_70_even_r3, qLZ_70_even_r4, qLZ_70_even_r5, qLZ_70_even_r6, qLZ_70_even_r7, qLZ_70_even_r8]
def qDZ_70_even_arr : List ℤ := [180245, 365487, 539637, 223140, 517407, 224309, 530895, 332759, 132863]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_70_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨70, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 9 => matAt 70 qMat35 (qIdx_70_even i) (qIdx_70_even j))
      (fun i j : Fin 9 => (qLZ_70_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_70_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 9 => qNum ⟨70, by omega⟩ (qIdx_70_even i) (qIdx_70_even j))
      (fun i j : Fin 9 => (qLZ_70_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_70_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨70, by omega⟩ = matAt 70 qMat35 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_70_even := by decide
  have hpar : ∀ i : Fin 9, (qIdx_70_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 9).any (fun i => qIdx_70_even i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_70_even i == c)))
      then matAt 70 qMat35 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 9).any (fun i => qIdx_70_even i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_70_even i == c)))
      then qNum ⟨70, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨70, by omega⟩ = matAt 70 qMat35 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_70_even ∨ c ∉ Set.range qIdx_70_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨70, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 9).any (fun i => qIdx_70_even i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_70_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_70_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_70_odd : Fin 8 → Fin 35 := fun i => ([⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_70_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_70_odd_r1 : List ℤ := [-36944499, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_70_odd_r2 : List ℤ := [247853867, -124737333, 68719476736, 0, 0, 0, 0, 0]
def qLZ_70_odd_r3 : List ℤ := [27880737, -9109896, 18045772, 68719476736, 0, 0, 0, 0]
def qLZ_70_odd_r4 : List ℤ := [-71494950, 46639921, -62101443, -5729050, 68719476736, 0, 0, 0]
def qLZ_70_odd_r5 : List ℤ := [135757269, -87110634, 133496952, 12492624, -44332341, 68719476736, 0, 0]
def qLZ_70_odd_r6 : List ℤ := [-278081574, 128596318, -190387987, -15687000, 58840042, -123914910, 68719476736, 0]
def qLZ_70_odd_r7 : List ℤ := [39767019, -16592734, 29722971, 3805032, -8791540, 21286143, -142917822, 68719476736]
def qLZ_70_odd_arr : List (List ℤ) := [qLZ_70_odd_r0, qLZ_70_odd_r1, qLZ_70_odd_r2, qLZ_70_odd_r3, qLZ_70_odd_r4, qLZ_70_odd_r5, qLZ_70_odd_r6, qLZ_70_odd_r7]
def qDZ_70_odd_arr : List ℤ := [177346, 67771, 313693, 312330, 313572, 312953, 64777, 150020]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_70_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨70, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 8 => matAt 70 qMat35 (qIdx_70_odd i) (qIdx_70_odd j))
      (fun i j : Fin 8 => (qLZ_70_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_70_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 8 => qNum ⟨70, by omega⟩ (qIdx_70_odd i) (qIdx_70_odd j))
      (fun i j : Fin 8 => (qLZ_70_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_70_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨70, by omega⟩ = matAt 70 qMat35 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_70_odd := by decide
  have hpar : ∀ i : Fin 8, (qIdx_70_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 8).any (fun i => qIdx_70_odd i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_70_odd i == c)))
      then matAt 70 qMat35 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 8).any (fun i => qIdx_70_odd i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_70_odd i == c)))
      then qNum ⟨70, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨70, by omega⟩ = matAt 70 qMat35 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_70_odd ∨ c ∉ Set.range qIdx_70_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨70, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 8).any (fun i => qIdx_70_odd i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_70_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_70_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_80_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 80 qMat40 a b == matAt 80 qMat40 b a) && (if a.1 % 2 != b.1 % 2 then matAt 80 qMat40 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_80 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨80, by omega⟩ a b == qNum ⟨80, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨80, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨80, by omega⟩ = matAt 80 qMat40 := rfl
  rw [hq]; exact hQ_symm_par_80_raw
def qIdx_80_even : Fin 6 → Fin 35 := fun i => ([⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_80_even_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0]
def qLZ_80_even_r1 : List ℤ := [253183, 68719476736, 0, 0, 0, 0]
def qLZ_80_even_r2 : List ℤ := [-853349, -289125, 68719476736, 0, 0, 0]
def qLZ_80_even_r3 : List ℤ := [45199, 402648, -141232, 68719476736, 0, 0]
def qLZ_80_even_r4 : List ℤ := [-20804, -131115, 704921, 173311, 68719476736, 0]
def qLZ_80_even_r5 : List ℤ := [1468, 6859, 159009, -250327, 814988, 68719476736]
def qLZ_80_even_arr : List (List ℤ) := [qLZ_80_even_r0, qLZ_80_even_r1, qLZ_80_even_r2, qLZ_80_even_r3, qLZ_80_even_r4, qLZ_80_even_r5]
def qDZ_80_even_arr : List ℤ := [324825, 210663, 295680, 125998, 86545, 264150]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_80_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨80, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 6 => matAt 80 qMat40 (qIdx_80_even i) (qIdx_80_even j))
      (fun i j : Fin 6 => (qLZ_80_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_80_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 6 => qNum ⟨80, by omega⟩ (qIdx_80_even i) (qIdx_80_even j))
      (fun i j : Fin 6 => (qLZ_80_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_80_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨80, by omega⟩ = matAt 80 qMat40 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_80_even := by decide
  have hpar : ∀ i : Fin 6, (qIdx_80_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 6).any (fun i => qIdx_80_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_80_even i == c)))
      then matAt 80 qMat40 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 6).any (fun i => qIdx_80_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_80_even i == c)))
      then qNum ⟨80, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨80, by omega⟩ = matAt 80 qMat40 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_80_even ∨ c ∉ Set.range qIdx_80_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨80, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 6).any (fun i => qIdx_80_even i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_80_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_80_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_80_odd : Fin 6 → Fin 35 := fun i => ([⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_80_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0]
def qLZ_80_odd_r1 : List ℤ := [-738724, 68719476736, 0, 0, 0, 0]
def qLZ_80_odd_r2 : List ℤ := [961724, -1877966, 68719476736, 0, 0, 0]
def qLZ_80_odd_r3 : List ℤ := [836841, 1772869, -627922, 68719476736, 0, 0]
def qLZ_80_odd_r4 : List ℤ := [-10275445, 2978787, -4484255, -5624492, 68719476736, 0]
def qLZ_80_odd_r5 : List ℤ := [-1329294, 2124126, -2512505, 1081152, 6702148, 68719476736]
def qLZ_80_odd_arr : List (List ℤ) := [qLZ_80_odd_r0, qLZ_80_odd_r1, qLZ_80_odd_r2, qLZ_80_odd_r3, qLZ_80_odd_r4, qLZ_80_odd_r5]
def qDZ_80_odd_arr : List ℤ := [325505, 184662, 79959, 335575, 74626, 209644]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_80_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨80, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 6 => matAt 80 qMat40 (qIdx_80_odd i) (qIdx_80_odd j))
      (fun i j : Fin 6 => (qLZ_80_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_80_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 6 => qNum ⟨80, by omega⟩ (qIdx_80_odd i) (qIdx_80_odd j))
      (fun i j : Fin 6 => (qLZ_80_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => qDZ_80_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨80, by omega⟩ = matAt 80 qMat40 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_80_odd := by decide
  have hpar : ∀ i : Fin 6, (qIdx_80_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 6).any (fun i => qIdx_80_odd i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_80_odd i == c)))
      then matAt 80 qMat40 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 6).any (fun i => qIdx_80_odd i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_80_odd i == c)))
      then qNum ⟨80, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨80, by omega⟩ = matAt 80 qMat40 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_80_odd ∨ c ∉ Set.range qIdx_80_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨80, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 6).any (fun i => qIdx_80_odd i == r)) ||
          !((List.finRange 6).any (fun i => qIdx_80_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_80_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_90_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 90 qMat45 a b == matAt 90 qMat45 b a) && (if a.1 % 2 != b.1 % 2 then matAt 90 qMat45 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_90 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨90, by omega⟩ a b == qNum ⟨90, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨90, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨90, by omega⟩ = matAt 90 qMat45 := rfl
  rw [hq]; exact hQ_symm_par_90_raw
def qIdx_90_even : Fin 4 → Fin 35 := fun i => ([⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_90_even_r0 : List ℤ := [34359738368, 0, 0, 0]
def qLZ_90_even_r1 : List ℤ := [-57505, 34359738368, 0, 0]
def qLZ_90_even_r2 : List ℤ := [-444437, 347400, 34359738368, 0]
def qLZ_90_even_r3 : List ℤ := [-936311, -251509, 301201, 34359738368]
def qLZ_90_even_arr : List (List ℤ) := [qLZ_90_even_r0, qLZ_90_even_r1, qLZ_90_even_r2, qLZ_90_even_r3]
def qDZ_90_even_arr : List ℤ := [47958, 57249, 95257, 206275]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_90_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨90, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 4 => matAt 90 qMat45 (qIdx_90_even i) (qIdx_90_even j))
      (fun i j : Fin 4 => (qLZ_90_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_90_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 4 => qNum ⟨90, by omega⟩ (qIdx_90_even i) (qIdx_90_even j))
      (fun i j : Fin 4 => (qLZ_90_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_90_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨90, by omega⟩ = matAt 90 qMat45 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_90_even := by decide
  have hpar : ∀ i : Fin 4, (qIdx_90_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 4).any (fun i => qIdx_90_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_90_even i == c)))
      then matAt 90 qMat45 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 4).any (fun i => qIdx_90_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_90_even i == c)))
      then qNum ⟨90, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨90, by omega⟩ = matAt 90 qMat45 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_90_even ∨ c ∉ Set.range qIdx_90_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨90, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 4).any (fun i => qIdx_90_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_90_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_90_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_90_odd : Fin 3 → Fin 35 := fun i => ([⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_90_odd_r0 : List ℤ := [34359738368, 0, 0]
def qLZ_90_odd_r1 : List ℤ := [1113426, 34359738368, 0]
def qLZ_90_odd_r2 : List ℤ := [1187139, -930746, 34359738368]
def qLZ_90_odd_arr : List (List ℤ) := [qLZ_90_odd_r0, qLZ_90_odd_r1, qLZ_90_odd_r2]
def qDZ_90_odd_arr : List ℤ := [153739, 48816, 81205]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_90_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨90, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 3 => matAt 90 qMat45 (qIdx_90_odd i) (qIdx_90_odd j))
      (fun i j : Fin 3 => (qLZ_90_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_90_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 3 => qNum ⟨90, by omega⟩ (qIdx_90_odd i) (qIdx_90_odd j))
      (fun i j : Fin 3 => (qLZ_90_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_90_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨90, by omega⟩ = matAt 90 qMat45 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_90_odd := by decide
  have hpar : ∀ i : Fin 3, (qIdx_90_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 3).any (fun i => qIdx_90_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_90_odd i == c)))
      then matAt 90 qMat45 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 3).any (fun i => qIdx_90_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_90_odd i == c)))
      then qNum ⟨90, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨90, by omega⟩ = matAt 90 qMat45 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_90_odd ∨ c ∉ Set.range qIdx_90_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨90, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 3).any (fun i => qIdx_90_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_90_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_90_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_100_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 100 qMat50 a b == matAt 100 qMat50 b a) && (if a.1 % 2 != b.1 % 2 then matAt 100 qMat50 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_100 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨100, by omega⟩ a b == qNum ⟨100, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨100, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨100, by omega⟩ = matAt 100 qMat50 := rfl
  rw [hq]; exact hQ_symm_par_100_raw
def qIdx_100_even : Fin 1 → Fin 35 := fun i => ([⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_100_even_r0 : List ℤ := [4294967296]
def qLZ_100_even_arr : List (List ℤ) := [qLZ_100_even_r0]
def qDZ_100_even_arr : List ℤ := [4552]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_100_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨100, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 1 => matAt 100 qMat50 (qIdx_100_even i) (qIdx_100_even j))
      (fun i j : Fin 1 => (qLZ_100_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_100_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 1 => qNum ⟨100, by omega⟩ (qIdx_100_even i) (qIdx_100_even j))
      (fun i j : Fin 1 => (qLZ_100_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_100_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨100, by omega⟩ = matAt 100 qMat50 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_100_even := by decide
  have hpar : ∀ i : Fin 1, (qIdx_100_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 1).any (fun i => qIdx_100_even i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_100_even i == c)))
      then matAt 100 qMat50 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 1).any (fun i => qIdx_100_even i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_100_even i == c)))
      then qNum ⟨100, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨100, by omega⟩ = matAt 100 qMat50 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_100_even ∨ c ∉ Set.range qIdx_100_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨100, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 1).any (fun i => qIdx_100_even i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_100_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_100_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_100_odd : Fin 1 → Fin 35 := fun i => ([⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_100_odd_r0 : List ℤ := [2147483648]
def qLZ_100_odd_arr : List (List ℤ) := [qLZ_100_odd_r0]
def qDZ_100_odd_arr : List ℤ := [8875]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_100_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨100, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 1 => matAt 100 qMat50 (qIdx_100_odd i) (qIdx_100_odd j))
      (fun i j : Fin 1 => (qLZ_100_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_100_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 2147483648 2147483648
      (fun i j : Fin 1 => qNum ⟨100, by omega⟩ (qIdx_100_odd i) (qIdx_100_odd j))
      (fun i j : Fin 1 => (qLZ_100_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => qDZ_100_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨100, by omega⟩ = matAt 100 qMat50 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_100_odd := by decide
  have hpar : ∀ i : Fin 1, (qIdx_100_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 1).any (fun i => qIdx_100_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_100_odd i == c)))
      then matAt 100 qMat50 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 1).any (fun i => qIdx_100_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_100_odd i == c)))
      then qNum ⟨100, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨100, by omega⟩ = matAt 100 qMat50 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_100_odd ∨ c ∉ Set.range qIdx_100_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨100, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 1).any (fun i => qIdx_100_odd i == r)) ||
          !((List.finRange 1).any (fun i => qIdx_100_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_100_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

end PIQEC.Lower.N34
