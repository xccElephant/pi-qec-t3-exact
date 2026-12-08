import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_6_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 6 qMat3 a b == matAt 6 qMat3 b a) && (if a.1 % 2 != b.1 % 2 then matAt 6 qMat3 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_6 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨6, by omega⟩ a b == qNum ⟨6, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨6, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨6, by omega⟩ = matAt 6 qMat3 := rfl
  rw [hq]; exact hQ_symm_par_6_raw
def qIdx_6_even : Fin 4 → Fin 35 := fun i => ([⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_6_even_r0 : List ℤ := [137438953472, 0, 0, 0]
def qLZ_6_even_r1 : List ℤ := [168441433475, 137438953472, 0, 0]
def qLZ_6_even_r2 : List ℤ := [300690175890, 200060314214, 137438953472, 0]
def qLZ_6_even_r3 : List ℤ := [-58984160021, -39163583929, -12686819785, 137438953472]
def qLZ_6_even_arr : List (List ℤ) := [qLZ_6_even_r0, qLZ_6_even_r1, qLZ_6_even_r2, qLZ_6_even_r3]
def qDZ_6_even_arr : List ℤ := [409982, 18694, 19000, 44677]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_6_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨6, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 4 => matAt 6 qMat3 (qIdx_6_even i) (qIdx_6_even j))
      (fun i j : Fin 4 => (qLZ_6_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_6_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 4 => qNum ⟨6, by omega⟩ (qIdx_6_even i) (qIdx_6_even j))
      (fun i j : Fin 4 => (qLZ_6_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_6_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨6, by omega⟩ = matAt 6 qMat3 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_6_even := by decide
  have hpar : ∀ i : Fin 4, (qIdx_6_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 4).any (fun i => qIdx_6_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_6_even i == c)))
      then matAt 6 qMat3 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 4).any (fun i => qIdx_6_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_6_even i == c)))
      then qNum ⟨6, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨6, by omega⟩ = matAt 6 qMat3 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_6_even ∨ c ∉ Set.range qIdx_6_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨6, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 4).any (fun i => qIdx_6_even i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_6_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_6_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_6_odd : Fin 3 → Fin 35 := fun i => ([⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_6_odd_r0 : List ℤ := [68719476736, 0, 0]
def qLZ_6_odd_r1 : List ℤ := [-37237353902, 68719476736, 0]
def qLZ_6_odd_r2 : List ℤ := [-101428224814, 31904621541, 68719476736]
def qLZ_6_odd_arr : List (List ℤ) := [qLZ_6_odd_r0, qLZ_6_odd_r1, qLZ_6_odd_r2]
def qDZ_6_odd_arr : List ℤ := [5632263, 18556, 15229]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_6_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨6, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 3 => matAt 6 qMat3 (qIdx_6_odd i) (qIdx_6_odd j))
      (fun i j : Fin 3 => (qLZ_6_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_6_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 3 => qNum ⟨6, by omega⟩ (qIdx_6_odd i) (qIdx_6_odd j))
      (fun i j : Fin 3 => (qLZ_6_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => qDZ_6_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨6, by omega⟩ = matAt 6 qMat3 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_6_odd := by decide
  have hpar : ∀ i : Fin 3, (qIdx_6_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 3).any (fun i => qIdx_6_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_6_odd i == c)))
      then matAt 6 qMat3 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 3).any (fun i => qIdx_6_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_6_odd i == c)))
      then qNum ⟨6, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨6, by omega⟩ = matAt 6 qMat3 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_6_odd ∨ c ∉ Set.range qIdx_6_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨6, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 3).any (fun i => qIdx_6_odd i == r)) ||
          !((List.finRange 3).any (fun i => qIdx_6_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_6_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_16_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 16 qMat8 a b == matAt 16 qMat8 b a) && (if a.1 % 2 != b.1 % 2 then matAt 16 qMat8 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_16 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨16, by omega⟩ a b == qNum ⟨16, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨16, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨16, by omega⟩ = matAt 16 qMat8 := rfl
  rw [hq]; exact hQ_symm_par_16_raw
def qIdx_16_even : Fin 8 → Fin 35 := fun i => ([⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_16_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_16_even_r1 : List ℤ := [-20231814366, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_16_even_r2 : List ℤ := [46313783602, -42250872489, 137438953472, 0, 0, 0, 0, 0]
def qLZ_16_even_r3 : List ℤ := [-106586591856, 33346751011, -6985110198, 137438953472, 0, 0, 0, 0]
def qLZ_16_even_r4 : List ℤ := [-21662458092, -2563241049, 39618420290, 27074854824, 137438953472, 0, 0, 0]
def qLZ_16_even_r5 : List ℤ := [-62998651810, 28374071511, -42156998662, 40131559050, -22022719091, 137438953472, 0, 0]
def qLZ_16_even_r6 : List ℤ := [148545783294, -73854720277, 129871456948, -87153475869, 85218509634, -165638116786, 137438953472, 0]
def qLZ_16_even_r7 : List ℤ := [130283659472, -57096176235, 80211221487, -84694753737, 37986499611, -122508178417, 61306456306, 137438953472]
def qLZ_16_even_arr : List (List ℤ) := [qLZ_16_even_r0, qLZ_16_even_r1, qLZ_16_even_r2, qLZ_16_even_r3, qLZ_16_even_r4, qLZ_16_even_r5, qLZ_16_even_r6, qLZ_16_even_r7]
def qDZ_16_even_arr : List ℤ := [2358020, 50929, 979251, 96446, 30953, 27680, 81210, 21487]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_16_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨16, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 8 => matAt 16 qMat8 (qIdx_16_even i) (qIdx_16_even j))
      (fun i j : Fin 8 => (qLZ_16_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_16_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 8 => qNum ⟨16, by omega⟩ (qIdx_16_even i) (qIdx_16_even j))
      (fun i j : Fin 8 => (qLZ_16_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => qDZ_16_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨16, by omega⟩ = matAt 16 qMat8 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_16_even := by decide
  have hpar : ∀ i : Fin 8, (qIdx_16_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 8).any (fun i => qIdx_16_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_16_even i == c)))
      then matAt 16 qMat8 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 8).any (fun i => qIdx_16_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_16_even i == c)))
      then qNum ⟨16, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨16, by omega⟩ = matAt 16 qMat8 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_16_even ∨ c ∉ Set.range qIdx_16_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨16, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 8).any (fun i => qIdx_16_even i == r)) ||
          !((List.finRange 8).any (fun i => qIdx_16_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_16_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_16_odd : Fin 9 → Fin 35 := fun i => ([⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_16_odd_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_16_odd_r1 : List ℤ := [370604740121, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def qLZ_16_odd_r2 : List ℤ := [-23862173435, -26915573541, 274877906944, 0, 0, 0, 0, 0, 0]
def qLZ_16_odd_r3 : List ℤ := [-281869827209, 34109616887, 232753616417, 274877906944, 0, 0, 0, 0, 0]
def qLZ_16_odd_r4 : List ℤ := [-49685408082, 34652601280, -39362184595, 28861936143, 274877906944, 0, 0, 0, 0]
def qLZ_16_odd_r5 : List ℤ := [-58753570503, -34993580437, 49442964195, 21370583388, -2983745836, 274877906944, 0, 0, 0]
def qLZ_16_odd_r6 : List ℤ := [50861928108, 93772074843, -442123493726, -94485615919, 431587425180, -132232628483, 274877906944, 0, 0]
def qLZ_16_odd_r7 : List ℤ := [2324600561, -36323120015, 332242257428, 72390846013, -329148123328, 77675460780, -191781025631, 274877906944, 0]
def qLZ_16_odd_r8 : List ℤ := [107558543366, -111246201690, 27659357066, -94481423881, -249836216445, 45866716584, -61409130616, -3819835422, 274877906944]
def qLZ_16_odd_arr : List (List ℤ) := [qLZ_16_odd_r0, qLZ_16_odd_r1, qLZ_16_odd_r2, qLZ_16_odd_r3, qLZ_16_odd_r4, qLZ_16_odd_r5, qLZ_16_odd_r6, qLZ_16_odd_r7, qLZ_16_odd_r8]
def qDZ_16_odd_arr : List ℤ := [67319085, 158829740, 11288021, 818963, 65446, 123652, 405441, 251050, 251100]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_16_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨16, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 9 => matAt 16 qMat8 (qIdx_16_odd i) (qIdx_16_odd j))
      (fun i j : Fin 9 => (qLZ_16_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_16_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 9 => qNum ⟨16, by omega⟩ (qIdx_16_odd i) (qIdx_16_odd j))
      (fun i j : Fin 9 => (qLZ_16_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_16_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨16, by omega⟩ = matAt 16 qMat8 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_16_odd := by decide
  have hpar : ∀ i : Fin 9, (qIdx_16_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 9).any (fun i => qIdx_16_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_16_odd i == c)))
      then matAt 16 qMat8 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 9).any (fun i => qIdx_16_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_16_odd i == c)))
      then qNum ⟨16, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨16, by omega⟩ = matAt 16 qMat8 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_16_odd ∨ c ∉ Set.range qIdx_16_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨16, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 9).any (fun i => qIdx_16_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_16_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_16_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_26_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 26 qMat13 a b == matAt 26 qMat13 b a) && (if a.1 % 2 != b.1 % 2 then matAt 26 qMat13 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_26 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨26, by omega⟩ a b == qNum ⟨26, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨26, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨26, by omega⟩ = matAt 26 qMat13 := rfl
  rw [hq]; exact hQ_symm_par_26_raw
def qIdx_26_even : Fin 14 → Fin 35 := fun i => ([⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_26_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_26_even_r1 : List ℤ := [72578296692, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_26_even_r2 : List ℤ := [201992310114, 165796224834, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_26_even_r3 : List ℤ := [166887031859, 130053488213, 175283989264, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_26_even_r4 : List ℤ := [25443545889, -73549137642, 217473338023, 465873165081, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_26_even_r5 : List ℤ := [-177493072868, -123546581353, -26187461146, 474456945122, 167471530193, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_26_even_r6 : List ℤ := [-262783385046, -148644605666, -90552659954, 604384598998, 222000864630, 194074107332, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_26_even_r7 : List ℤ := [-12246793502, -303989211075, 130793138720, 574103272092, 181839052125, 78682029579, -13538438045, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_26_even_r8 : List ℤ := [-56762288657, -161559664408, -102383252405, 230063210187, 98173279137, 91894349901, 24230170459, 37452919275, 137438953472, 0, 0, 0, 0, 0]
def qLZ_26_even_r9 : List ℤ := [-99324732432, 181193577736, -361894640808, 201791715108, 126183093127, 237054251014, 117175945727, -51448992737, 175391789529, 137438953472, 0, 0, 0, 0]
def qLZ_26_even_r10 : List ℤ := [43603570327, 704608587371, -380535343296, 208482948939, 127588339877, 317482890701, 181533468434, -151751486157, 132264303715, 226740972038, 137438953472, 0, 0, 0]
def qLZ_26_even_r11 : List ℤ := [340040134782, 1936311413938, -518635480562, 576532782912, 268440402326, 652745670439, 383737683044, -384989218908, 122822448600, 514256123601, 268076206683, 137438953472, 0, 0]
def qLZ_26_even_r12 : List ℤ := [25067461018, 1220948665495, -210248522240, 520279562732, 200341160083, 401395314714, 226733679760, -284504378173, -107776909374, 295436777591, 170554739248, 69981837753, 137438953472, 0]
def qLZ_26_even_r13 : List ℤ := [301944004943, 1037058662686, -43531229629, 331437213573, 115053450519, 259146158731, 156544631473, -186479335862, -23662022012, 229817218256, 141552936745, 62827202657, 40668102198, 137438953472]
def qLZ_26_even_arr : List (List ℤ) := [qLZ_26_even_r0, qLZ_26_even_r1, qLZ_26_even_r2, qLZ_26_even_r3, qLZ_26_even_r4, qLZ_26_even_r5, qLZ_26_even_r6, qLZ_26_even_r7, qLZ_26_even_r8, qLZ_26_even_r9, qLZ_26_even_r10, qLZ_26_even_r11, qLZ_26_even_r12, qLZ_26_even_r13]
def qDZ_26_even_arr : List ℤ := [1029539, 3828827, 1297353, 12588355, 1935231, 619235, 124814, 411574, 89540, 333209, 235965, 517875, 129315, 38566]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_26_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨26, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 14 => matAt 26 qMat13 (qIdx_26_even i) (qIdx_26_even j))
      (fun i j : Fin 14 => (qLZ_26_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_26_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 14 => qNum ⟨26, by omega⟩ (qIdx_26_even i) (qIdx_26_even j))
      (fun i j : Fin 14 => (qLZ_26_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_26_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨26, by omega⟩ = matAt 26 qMat13 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_26_even := by decide
  have hpar : ∀ i : Fin 14, (qIdx_26_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 14).any (fun i => qIdx_26_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_26_even i == c)))
      then matAt 26 qMat13 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 14).any (fun i => qIdx_26_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_26_even i == c)))
      then qNum ⟨26, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨26, by omega⟩ = matAt 26 qMat13 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_26_even ∨ c ∉ Set.range qIdx_26_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨26, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 14).any (fun i => qIdx_26_even i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_26_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_26_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_26_odd : Fin 13 → Fin 35 := fun i => ([⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_26_odd_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_26_odd_r1 : List ℤ := [-273603531409, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_26_odd_r2 : List ℤ := [56129556134, 200044358977, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_26_odd_r3 : List ℤ := [-62448999537, 67904001612, -15744688642, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_26_odd_r4 : List ℤ := [-71264222121, 107708781465, -3004367610, -123453414343, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_26_odd_r5 : List ℤ := [22715012782, 96012112555, 48380207634, -33121978022, 143037646002, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_26_odd_r6 : List ℤ := [3268138428, 36364983053, 141598149475, -97456158096, -48419615591, 58594923747, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_26_odd_r7 : List ℤ := [142334428104, -194710054277, -36661980513, -179472691048, -367388941857, -450005009276, 49010542240, 137438953472, 0, 0, 0, 0, 0]
def qLZ_26_odd_r8 : List ℤ := [103083784018, -22596246384, -65043770664, -301707750659, 357625674326, 136637733979, -54741234034, -2905213844, 137438953472, 0, 0, 0, 0]
def qLZ_26_odd_r9 : List ℤ := [257397307144, -58017153669, 135820458964, 243959191735, -185066220826, 104304241175, 70702994060, -22817259836, -56102442475, 137438953472, 0, 0, 0]
def qLZ_26_odd_r10 : List ℤ := [18203522428, -169465560686, 407926298054, 589094416151, -1117356017234, -232505089116, 413958364623, 7637413910, -239809314799, 138185139414, 137438953472, 0, 0]
def qLZ_26_odd_r11 : List ℤ := [-177245251529, 152339584130, -12418953657, -713431308840, 585117569777, 163508321354, 33122438362, 13505604203, 170378940125, -147505613625, -37978893950, 137438953472, 0]
def qLZ_26_odd_r12 : List ℤ := [-201795839013, 88027782886, 182014861575, 485756494653, -557430409445, -123227921818, 148132354572, -13632632244, -176355980279, 50138936063, 52575158646, -29417479510, 137438953472]
def qLZ_26_odd_arr : List (List ℤ) := [qLZ_26_odd_r0, qLZ_26_odd_r1, qLZ_26_odd_r2, qLZ_26_odd_r3, qLZ_26_odd_r4, qLZ_26_odd_r5, qLZ_26_odd_r6, qLZ_26_odd_r7, qLZ_26_odd_r8, qLZ_26_odd_r9, qLZ_26_odd_r10, qLZ_26_odd_r11, qLZ_26_odd_r12]
def qDZ_26_odd_arr : List ℤ := [42489604, 78004200, 30512573, 14228400, 4206052, 537066, 338686, 768055, 375174, 176196, 521883, 248234, 123972]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_26_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨26, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 13 => matAt 26 qMat13 (qIdx_26_odd i) (qIdx_26_odd j))
      (fun i j : Fin 13 => (qLZ_26_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_26_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 13 => qNum ⟨26, by omega⟩ (qIdx_26_odd i) (qIdx_26_odd j))
      (fun i j : Fin 13 => (qLZ_26_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => qDZ_26_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨26, by omega⟩ = matAt 26 qMat13 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_26_odd := by decide
  have hpar : ∀ i : Fin 13, (qIdx_26_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 13).any (fun i => qIdx_26_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_26_odd i == c)))
      then matAt 26 qMat13 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 13).any (fun i => qIdx_26_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_26_odd i == c)))
      then qNum ⟨26, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨26, by omega⟩ = matAt 26 qMat13 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_26_odd ∨ c ∉ Set.range qIdx_26_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨26, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 13).any (fun i => qIdx_26_odd i == r)) ||
          !((List.finRange 13).any (fun i => qIdx_26_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_26_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_36_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 36 qMat18 a b == matAt 36 qMat18 b a) && (if a.1 % 2 != b.1 % 2 then matAt 36 qMat18 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_36 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨36, by omega⟩ a b == qNum ⟨36, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨36, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨36, by omega⟩ = matAt 36 qMat18 := rfl
  rw [hq]; exact hQ_symm_par_36_raw
def qIdx_36_even : Fin 17 → Fin 35 := fun i => ([⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_36_even_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_even_r1 : List ℤ := [258595237354, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_even_r2 : List ℤ := [167066173203, 247777491301, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_even_r3 : List ℤ := [166047079694, 239361819881, 802265763300, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_even_r4 : List ℤ := [199925450327, 129219352010, 408637532424, 195215110547, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_even_r5 : List ℤ := [296539306391, 68353676556, -6910696121, 117773297225, 394397100443, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_even_r6 : List ℤ := [216850038097, -12561222003, -220011387671, 259346694140, 957147734976, 564725157143, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_even_r7 : List ℤ := [530087368254, -114014636231, -2228379058439, 87674609676, 2507078774147, 1759022565003, 777087525571, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_even_r8 : List ℤ := [570138410629, -36156192135, -3193639432923, -226917563420, 2691800132145, 2042912122747, 917815771886, 301867022533, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_even_r9 : List ℤ := [374331713886, 188300770754, -2473277630156, -297412433543, 1908849102193, 1516747617349, 755744094636, 268549125917, 192842401103, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_even_r10 : List ℤ := [452665081709, 520650518553, -2486756645448, -105077096498, 2730433394057, 2019788613068, 1140787952669, 335004300973, 243004975638, 304692576322, 274877906944, 0, 0, 0, 0, 0, 0]
def qLZ_36_even_r11 : List ℤ := [345684736105, 447264811798, -1291213986597, 360241770902, 2731487761513, 1793981786937, 1083356036902, 220085767546, 147103613469, 236815677282, 172175358509, 274877906944, 0, 0, 0, 0, 0]
def qLZ_36_even_r12 : List ℤ := [453906820868, 363715266213, -715067682848, 348700412513, 2025243842210, 1296727511349, 709784357750, 137945780805, 88538184749, 133773612042, 98178997636, 127947225290, 274877906944, 0, 0, 0, 0]
def qLZ_36_even_r13 : List ℤ := [358785249204, -366264025936, -1242571890639, -2060826793953, -4825719288637, -2458177618770, -1964709988453, -47435601644, 29693793020, -278530450161, -450944112586, -767812214202, -157594145944, 274877906944, 0, 0, 0]
def qLZ_36_even_r14 : List ℤ := [280684073565, -450368130420, -2103886202278, -2201100121508, -4383930433500, -2080410568270, -1743536154453, 26148618595, 81069216144, -230345862153, -435025370955, -754724141415, -167491739608, 234834193006, 274877906944, 0, 0]
def qLZ_36_even_r15 : List ℤ := [-168784836413, -735702716206, -2507596711546, -4041461231585, -9401030095915, -4799366291673, -3439409577917, -51255806708, 95072028578, -371746300871, -714978501082, -1271444447527, -320079599925, 393356856513, 373307031121, 274877906944, 0]
def qLZ_36_even_r16 : List ℤ := [-942182559330, 649707954189, 4401951156528, 2098344131269, 1822126693946, 285799426126, 1030263685202, -217952737514, -185580496579, 225314136928, 471744075670, 797796881464, 156593122883, -243851130833, -230403247812, 5852253866, 274877906944]
def qLZ_36_even_arr : List (List ℤ) := [qLZ_36_even_r0, qLZ_36_even_r1, qLZ_36_even_r2, qLZ_36_even_r3, qLZ_36_even_r4, qLZ_36_even_r5, qLZ_36_even_r6, qLZ_36_even_r7, qLZ_36_even_r8, qLZ_36_even_r9, qLZ_36_even_r10, qLZ_36_even_r11, qLZ_36_even_r12, qLZ_36_even_r13, qLZ_36_even_r14, qLZ_36_even_r15, qLZ_36_even_r16]
def qDZ_36_even_arr : List ℤ := [55429208, 55175510, 3759919, 3084774, 557094, 538186, 1278450, 2197157, 1496436, 602192, 1180006, 664680, 299644, 2843845, 434839, 946035, 454365]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_36_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨36, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 17 => matAt 36 qMat18 (qIdx_36_even i) (qIdx_36_even j))
      (fun i j : Fin 17 => (qLZ_36_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_36_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 17 => qNum ⟨36, by omega⟩ (qIdx_36_even i) (qIdx_36_even j))
      (fun i j : Fin 17 => (qLZ_36_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_36_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨36, by omega⟩ = matAt 36 qMat18 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_36_even := by decide
  have hpar : ∀ i : Fin 17, (qIdx_36_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 17).any (fun i => qIdx_36_even i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_36_even i == c)))
      then matAt 36 qMat18 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 17).any (fun i => qIdx_36_even i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_36_even i == c)))
      then qNum ⟨36, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨36, by omega⟩ = matAt 36 qMat18 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_36_even ∨ c ∉ Set.range qIdx_36_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨36, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 17).any (fun i => qIdx_36_even i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_36_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_36_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_36_odd : Fin 17 → Fin 35 := fun i => ([⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_36_odd_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_odd_r1 : List ℤ := [611672764850, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_odd_r2 : List ℤ := [-239123366952, 122997612165, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_odd_r3 : List ℤ := [-19559790564, -62816496021, 278781004926, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_odd_r4 : List ℤ := [-981674174131, 39076991307, -189526146716, -173840118085, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_odd_r5 : List ℤ := [723744320420, 375623878605, 148495673680, -68640412529, -80565491600, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_odd_r6 : List ℤ := [955298463768, -38632890451, -127083942964, -186213223718, -312974429951, 39963774333, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_odd_r7 : List ℤ := [253269424599, -98810620694, -127998339869, -94108507294, -114373585779, -8293190134, 102221723508, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_odd_r8 : List ℤ := [-257501509473, 1739337408, 6203099199, 64269631901, 101008310034, -12766183068, -76170107392, -12346778975, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_odd_r9 : List ℤ := [-784034457449, 145659402423, -151445298250, 33911699033, 376242091630, 4315615915, -232920548646, -43604211504, 115563714755, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def qLZ_36_odd_r10 : List ℤ := [857813032542, 61100934958, -101650683135, 239310349495, 3461890057, 46078771701, -120307716782, -37926566140, 90120058078, 78724485929, 274877906944, 0, 0, 0, 0, 0, 0]
def qLZ_36_odd_r11 : List ℤ := [-296147468228, 246934292922, 40760672140, 134452447500, 275566179963, 43915706201, -228387459403, -56079935025, 111688764358, 134423304043, 72496771856, 274877906944, 0, 0, 0, 0, 0]
def qLZ_36_odd_r12 : List ℤ := [-319645918716, 278547607511, -57464466552, -65457587747, 231089155782, 59269198130, -134693387671, -36618343876, 62242946338, 119485338512, 17536250475, 80846812882, 274877906944, 0, 0, 0, 0]
def qLZ_36_odd_r13 : List ℤ := [-1810665076283, 252110874008, 267738798320, -79437099024, 432337417464, -16641367091, -198170773242, -32698275454, 50370131547, 83862885355, -122508508588, 64776266728, 99950773475, 274877906944, 0, 0, 0]
def qLZ_36_odd_r14 : List ℤ := [-620353347187, -277813887500, 395066505503, 144385245800, -107115127315, -107902346603, 66366369391, 31035280391, -59854053734, -149625025351, -92856574703, -82530178025, -146962955410, 28663453970, 274877906944, 0, 0]
def qLZ_36_odd_r15 : List ℤ := [-479565920185, -638266833176, 349634740266, 490106857347, -127580053540, -202805739969, -14113175975, 29992509863, 1166240756, -180118651002, -6338300651, -125407471070, -307135892339, -4366200430, 134182876071, 274877906944, 0]
def qLZ_36_odd_r16 : List ℤ := [725954317583, 76678094423, -467226003014, -291523674316, -85744048835, 68374853164, 117588405837, 16562576202, -30303602823, 48088524828, 20169341976, 2121540478, 94860378551, -32243083173, -80338878406, -59524600337, 274877906944]
def qLZ_36_odd_arr : List (List ℤ) := [qLZ_36_odd_r0, qLZ_36_odd_r1, qLZ_36_odd_r2, qLZ_36_odd_r3, qLZ_36_odd_r4, qLZ_36_odd_r5, qLZ_36_odd_r6, qLZ_36_odd_r7, qLZ_36_odd_r8, qLZ_36_odd_r9, qLZ_36_odd_r10, qLZ_36_odd_r11, qLZ_36_odd_r12, qLZ_36_odd_r13, qLZ_36_odd_r14, qLZ_36_odd_r15, qLZ_36_odd_r16]
def qDZ_36_odd_arr : List ℤ := [9526408, 279831177, 70719937, 72996040, 7750267, 1105041, 1273946, 568435, 158990, 518076, 668147, 355287, 241196, 854968, 609968, 931391, 475499]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_36_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨36, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 17 => matAt 36 qMat18 (qIdx_36_odd i) (qIdx_36_odd j))
      (fun i j : Fin 17 => (qLZ_36_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_36_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 274877906944 274877906944
      (fun i j : Fin 17 => qNum ⟨36, by omega⟩ (qIdx_36_odd i) (qIdx_36_odd j))
      (fun i j : Fin 17 => (qLZ_36_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => qDZ_36_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨36, by omega⟩ = matAt 36 qMat18 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_36_odd := by decide
  have hpar : ∀ i : Fin 17, (qIdx_36_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 17).any (fun i => qIdx_36_odd i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_36_odd i == c)))
      then matAt 36 qMat18 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 17).any (fun i => qIdx_36_odd i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_36_odd i == c)))
      then qNum ⟨36, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨36, by omega⟩ = matAt 36 qMat18 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_36_odd ∨ c ∉ Set.range qIdx_36_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨36, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 17).any (fun i => qIdx_36_odd i == r)) ||
          !((List.finRange 17).any (fun i => qIdx_36_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_36_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_46_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 46 qMat23 a b == matAt 46 qMat23 b a) && (if a.1 % 2 != b.1 % 2 then matAt 46 qMat23 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_46 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨46, by omega⟩ a b == qNum ⟨46, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨46, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨46, by omega⟩ = matAt 46 qMat23 := rfl
  rw [hq]; exact hQ_symm_par_46_raw
def qIdx_46_even : Fin 15 → Fin 35 := fun i => ([⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_46_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_46_even_r1 : List ℤ := [-6394747275, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_46_even_r2 : List ℤ := [-87023957868, 51696281478, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_46_even_r3 : List ℤ := [39621940696, 76478498823, 7250006263, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_46_even_r4 : List ℤ := [106012038432, 36463775985, -33136958465, 57613268524, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_46_even_r5 : List ℤ := [-71094927014, 167396158961, 82123605566, 80995986124, 13142867973, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_46_even_r6 : List ℤ := [-369899133711, -23679991266, 147995901401, -136312875396, -117619132563, 25495730065, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_46_even_r7 : List ℤ := [-230033613167, -152577248596, 49004226728, -170701449504, -101809413527, -68628178636, 93621062383, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_46_even_r8 : List ℤ := [-218168677563, -306321997449, -3974452030, -262650736238, -130160725783, -164122125762, 109100369480, 100828592352, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_46_even_r9 : List ℤ := [-295911124032, -710432752981, -97440911851, -540041143001, -237870177219, -403450000479, 185205184158, 209321556433, 203537300556, 137438953472, 0, 0, 0, 0, 0]
def qLZ_46_even_r10 : List ℤ := [-298980860797, -239203813453, 50935527798, -247328629948, -140825598817, -114304622421, 126890795227, 93964370360, 75756285108, 20368294454, 137438953472, 0, 0, 0, 0]
def qLZ_46_even_r11 : List ℤ := [-508274996965, -241245452255, 138211407597, -317400575168, -205013929740, -92891863159, 194818267819, 119019017541, 83831656501, 17125716662, 51848894669, 137438953472, 0, 0, 0]
def qLZ_46_even_r12 : List ℤ := [-280305995922, -347656535519, 9227550036, -308827681381, -157686996202, -182745485406, 134422732646, 118304436594, 104455141464, 31960614030, 32195983420, 14923358319, 137438953472, 0, 0]
def qLZ_46_even_r13 : List ℤ := [-367622610322, -263614534512, 72150651799, -285107026099, -166815767804, -121825569439, 152151870704, 108001323581, 84838297931, 21794701528, 39069212526, 23507754023, 35222628219, 137438953472, 0]
def qLZ_46_even_r14 : List ℤ := [29517740981, 321674857140, 88034476660, 210287518398, 75878353425, 193854971934, -49874601378, -82261914583, -88238938045, -33101468020, -7931633109, 4276284355, -33368540090, 29543728, 137438953472]
def qLZ_46_even_arr : List (List ℤ) := [qLZ_46_even_r0, qLZ_46_even_r1, qLZ_46_even_r2, qLZ_46_even_r3, qLZ_46_even_r4, qLZ_46_even_r5, qLZ_46_even_r6, qLZ_46_even_r7, qLZ_46_even_r8, qLZ_46_even_r9, qLZ_46_even_r10, qLZ_46_even_r11, qLZ_46_even_r12, qLZ_46_even_r13, qLZ_46_even_r14]
def qDZ_46_even_arr : List ℤ := [1158906, 80355, 398929, 491234, 564468, 486676, 1239885, 253220, 272562, 655632, 163896, 349292, 107058, 295164, 148414]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_46_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨46, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 15 => matAt 46 qMat23 (qIdx_46_even i) (qIdx_46_even j))
      (fun i j : Fin 15 => (qLZ_46_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_46_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 15 => qNum ⟨46, by omega⟩ (qIdx_46_even i) (qIdx_46_even j))
      (fun i j : Fin 15 => (qLZ_46_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => qDZ_46_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨46, by omega⟩ = matAt 46 qMat23 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_46_even := by decide
  have hpar : ∀ i : Fin 15, (qIdx_46_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 15).any (fun i => qIdx_46_even i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_46_even i == c)))
      then matAt 46 qMat23 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 15).any (fun i => qIdx_46_even i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_46_even i == c)))
      then qNum ⟨46, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨46, by omega⟩ = matAt 46 qMat23 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_46_even ∨ c ∉ Set.range qIdx_46_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨46, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 15).any (fun i => qIdx_46_even i == r)) ||
          !((List.finRange 15).any (fun i => qIdx_46_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_46_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_46_odd : Fin 14 → Fin 35 := fun i => ([⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_46_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_46_odd_r1 : List ℤ := [-1789657283, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_46_odd_r2 : List ℤ := [-14207267, -28693334479, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_46_odd_r3 : List ℤ := [-37247953656, -1061641066, 10261206553, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_46_odd_r4 : List ℤ := [-26019820012, -17826688759, -9107671654, 56452088229, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_46_odd_r5 : List ℤ := [-13772090828, -12069812287, -20279293540, 12409757752, -13048530681, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_46_odd_r6 : List ℤ := [28468023866, 88989716091, 36699243178, -103930482708, -151625270975, 22601464821, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_46_odd_r7 : List ℤ := [143202677877, 89686185461, 15549941891, -118443987423, -59200367108, -120122159236, 25161509640, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_46_odd_r8 : List ℤ := [99996331406, -16427166444, 51033624189, 35303573089, 239128180248, -315288825075, -59814815030, 57033860465, 68719476736, 0, 0, 0, 0, 0]
def qLZ_46_odd_r9 : List ℤ := [63693112002, -53767892526, 76225399326, 213347418621, 688566532845, -760576777507, -171568985675, 101631666267, 162091759994, 68719476736, 0, 0, 0, 0]
def qLZ_46_odd_r10 : List ℤ := [29908317236, -20746899571, 4636046277, 55141390527, 151025028269, -145845544067, -39517225820, 13891700931, 33901985690, 12228253818, 68719476736, 0, 0, 0]
def qLZ_46_odd_r11 : List ℤ := [20811566955, 17186495620, -147818787525, -252326160207, -775516897081, 903577260477, 180225577343, -123975213566, -185753430486, -74235566540, -16783988167, 68719476736, 0, 0]
def qLZ_46_odd_r12 : List ℤ := [34341644703, -210778677081, -387847164625, -180042980310, -684191432338, 1126014786237, 102354656092, -193852463632, -189284440562, -101887670635, -4979930416, 155615630159, 68719476736, 0]
def qLZ_46_odd_r13 : List ℤ := [-42556843539, -37080424276, -3386594829, 117571392631, 177903335266, -102610418994, -46125223289, -14420894302, 33759057876, 16347980216, 1765989819, -16759494421, -2258677146, 68719476736]
def qLZ_46_odd_arr : List (List ℤ) := [qLZ_46_odd_r0, qLZ_46_odd_r1, qLZ_46_odd_r2, qLZ_46_odd_r3, qLZ_46_odd_r4, qLZ_46_odd_r5, qLZ_46_odd_r6, qLZ_46_odd_r7, qLZ_46_odd_r8, qLZ_46_odd_r9, qLZ_46_odd_r10, qLZ_46_odd_r11, qLZ_46_odd_r12, qLZ_46_odd_r13]
def qDZ_46_odd_arr : List ℤ := [11787920, 30152209, 18203234, 1617111, 826674, 41405, 436494, 98844, 363226, 350026, 41962, 132522, 437613, 89808]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_46_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨46, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 14 => matAt 46 qMat23 (qIdx_46_odd i) (qIdx_46_odd j))
      (fun i j : Fin 14 => (qLZ_46_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_46_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 14 => qNum ⟨46, by omega⟩ (qIdx_46_odd i) (qIdx_46_odd j))
      (fun i j : Fin 14 => (qLZ_46_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => qDZ_46_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨46, by omega⟩ = matAt 46 qMat23 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_46_odd := by decide
  have hpar : ∀ i : Fin 14, (qIdx_46_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 14).any (fun i => qIdx_46_odd i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_46_odd i == c)))
      then matAt 46 qMat23 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 14).any (fun i => qIdx_46_odd i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_46_odd i == c)))
      then qNum ⟨46, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨46, by omega⟩ = matAt 46 qMat23 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_46_odd ∨ c ∉ Set.range qIdx_46_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨46, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 14).any (fun i => qIdx_46_odd i == r)) ||
          !((List.finRange 14).any (fun i => qIdx_46_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_46_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_56_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 56 qMat28 a b == matAt 56 qMat28 b a) && (if a.1 % 2 != b.1 % 2 then matAt 56 qMat28 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_56 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨56, by omega⟩ a b == qNum ⟨56, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨56, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨56, by omega⟩ = matAt 56 qMat28 := rfl
  rw [hq]; exact hQ_symm_par_56_raw
def qIdx_56_even : Fin 12 → Fin 35 := fun i => ([⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_56_even_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_56_even_r1 : List ℤ := [-20441298969, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_56_even_r2 : List ℤ := [-32698225318, 22116340593, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_56_even_r3 : List ℤ := [64733006786, -43781346147, -40531455531, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_56_even_r4 : List ℤ := [-26026717602, 17601502067, 16295141570, -11652266097, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_56_even_r5 : List ℤ := [-80222685044, 54256551223, 50229496829, -35915760704, 9688721977, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_56_even_r6 : List ℤ := [-122607226806, 82920015125, 76764861944, -54890086486, 14808984227, 29134619191, 68719476736, 0, 0, 0, 0, 0]
def qLZ_56_even_r7 : List ℤ := [-17884806289, 12094456038, 11197068826, -8005887037, 2160950710, 4250323174, 4313925136, 68719476736, 0, 0, 0, 0]
def qLZ_56_even_r8 : List ℤ := [19005206106, -12850763978, -11897649585, 8507938217, -2296006154, -4516735520, -4584644757, -1067063804, 68719476736, 0, 0, 0]
def qLZ_56_even_r9 : List ℤ := [45969132283, -31089697265, -28781193226, 20579725952, -5552380818, -10923647774, -11086059373, -2575764178, 6946755196, 68719476736, 0, 0]
def qLZ_56_even_r10 : List ℤ := [92750451273, -62729830692, -58071647190, 41524478326, -11203030411, -22039611217, -22367654359, -5197398618, 14016836239, 7112834267, 68719476736, 0]
def qLZ_56_even_r11 : List ℤ := [10792251408, -7300533318, -6757942690, 4831797082, -1302968412, -2564861908, -2601904660, -604254211, 1627777490, 827934257, 1941180132, 68719476736]
def qLZ_56_even_arr : List (List ℤ) := [qLZ_56_even_r0, qLZ_56_even_r1, qLZ_56_even_r2, qLZ_56_even_r3, qLZ_56_even_r4, qLZ_56_even_r5, qLZ_56_even_r6, qLZ_56_even_r7, qLZ_56_even_r8, qLZ_56_even_r9, qLZ_56_even_r10, qLZ_56_even_r11]
def qDZ_56_even_arr : List ℤ := [1891295, 81174, 112038, 217780, 187696, 280602, 305361, 109221, 42416, 193694, 158006, 39532]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_56_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨56, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 12 => matAt 56 qMat28 (qIdx_56_even i) (qIdx_56_even j))
      (fun i j : Fin 12 => (qLZ_56_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_56_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 12 => qNum ⟨56, by omega⟩ (qIdx_56_even i) (qIdx_56_even j))
      (fun i j : Fin 12 => (qLZ_56_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_56_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨56, by omega⟩ = matAt 56 qMat28 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_56_even := by decide
  have hpar : ∀ i : Fin 12, (qIdx_56_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 12).any (fun i => qIdx_56_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_56_even i == c)))
      then matAt 56 qMat28 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 12).any (fun i => qIdx_56_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_56_even i == c)))
      then qNum ⟨56, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨56, by omega⟩ = matAt 56 qMat28 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_56_even ∨ c ∉ Set.range qIdx_56_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨56, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 12).any (fun i => qIdx_56_even i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_56_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_56_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_56_odd : Fin 12 → Fin 35 := fun i => ([⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_56_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_56_odd_r1 : List ℤ := [-46017331096, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_56_odd_r2 : List ℤ := [-14527945541, 44078125914, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_56_odd_r3 : List ℤ := [-22191926743, -35945862430, -109931848279, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_56_odd_r4 : List ℤ := [95457615619, 67840526695, 188098304039, -66215479645, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def qLZ_56_odd_r5 : List ℤ := [8715805830, 83464872777, 192874312636, -60895222515, 40355755224, 68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_56_odd_r6 : List ℤ := [25810093917, 298847736793, 468268589798, -107590432496, 85716727923, 84612197700, 68719476736, 0, 0, 0, 0, 0]
def qLZ_56_odd_r7 : List ℤ := [14662877671, 53366962748, 73763341129, -14448955727, 14107973720, 7881522142, 11980018759, 68719476736, 0, 0, 0, 0]
def qLZ_56_odd_r8 : List ℤ := [10159751460, 57257083024, 96011285515, -23806406222, 18778812784, 17440446343, 9737435863, 10735478371, 68719476736, 0, 0, 0]
def qLZ_56_odd_r9 : List ℤ := [-46087067481, -36610208930, -113173597670, 41451642325, -30930115007, -22190099688, -954063564, 626252063, -3186739251, 68719476736, 0, 0]
def qLZ_56_odd_r10 : List ℤ := [45179196427, -174832389489, -180356246712, 15679543550, -17462115276, -26255565192, -41996540715, -52773804893, -12803939049, -20958748805, 68719476736, 0]
def qLZ_56_odd_r11 : List ℤ := [-36445083719, -20757845709, -46701392855, 14965548089, -14390725094, -1955589177, -4111264807, -11379201423, -2351648344, 6200776519, -1708040996, 68719476736]
def qLZ_56_odd_arr : List (List ℤ) := [qLZ_56_odd_r0, qLZ_56_odd_r1, qLZ_56_odd_r2, qLZ_56_odd_r3, qLZ_56_odd_r4, qLZ_56_odd_r5, qLZ_56_odd_r6, qLZ_56_odd_r7, qLZ_56_odd_r8, qLZ_56_odd_r9, qLZ_56_odd_r10, qLZ_56_odd_r11]
def qDZ_56_odd_arr : List ℤ := [16501672, 5343152, 268959, 504735, 522492, 166934, 717847, 30730, 53652, 88291, 195917, 31415]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_56_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨56, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 12 => matAt 56 qMat28 (qIdx_56_odd i) (qIdx_56_odd j))
      (fun i j : Fin 12 => (qLZ_56_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_56_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 12 => qNum ⟨56, by omega⟩ (qIdx_56_odd i) (qIdx_56_odd j))
      (fun i j : Fin 12 => (qLZ_56_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => qDZ_56_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨56, by omega⟩ = matAt 56 qMat28 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_56_odd := by decide
  have hpar : ∀ i : Fin 12, (qIdx_56_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 12).any (fun i => qIdx_56_odd i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_56_odd i == c)))
      then matAt 56 qMat28 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 12).any (fun i => qIdx_56_odd i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_56_odd i == c)))
      then qNum ⟨56, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨56, by omega⟩ = matAt 56 qMat28 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_56_odd ∨ c ∉ Set.range qIdx_56_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨56, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 12).any (fun i => qIdx_56_odd i == r)) ||
          !((List.finRange 12).any (fun i => qIdx_56_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_56_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_66_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 66 qMat33 a b == matAt 66 qMat33 b a) && (if a.1 % 2 != b.1 % 2 then matAt 66 qMat33 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_66 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨66, by omega⟩ a b == qNum ⟨66, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨66, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨66, by omega⟩ = matAt 66 qMat33 := rfl
  rw [hq]; exact hQ_symm_par_66_raw
def qIdx_66_even : Fin 10 → Fin 35 := fun i => ([⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_66_even_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_66_even_r1 : List ℤ := [-4517660, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_66_even_r2 : List ℤ := [142313, 723256, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_66_even_r3 : List ℤ := [1289517, -2200296, -1549019, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_66_even_r4 : List ℤ := [310820, 673507, 1652661, -567870, 137438953472, 0, 0, 0, 0, 0]
def qLZ_66_even_r5 : List ℤ := [-3911874, 2607147, 1075202, -2227641, 2061457, 137438953472, 0, 0, 0, 0]
def qLZ_66_even_r6 : List ℤ := [42184, 527129, -1733760, 279588, -3495176, -2426690, 137438953472, 0, 0, 0]
def qLZ_66_even_r7 : List ℤ := [-929817, 1587949, 663979, -2239252, -1598237, -205138, 5670176, 137438953472, 0, 0]
def qLZ_66_even_r8 : List ℤ := [-1390512, 2451108, 819545, -2928443, 3323149, 2136706, 1186844, -201847, 137438953472, 0]
def qLZ_66_even_r9 : List ℤ := [1052450, -330212, 1640033, 685609, 3513543, 347199, -7045184, -744875, 6276842, 137438953472]
def qLZ_66_even_arr : List (List ℤ) := [qLZ_66_even_r0, qLZ_66_even_r1, qLZ_66_even_r2, qLZ_66_even_r3, qLZ_66_even_r4, qLZ_66_even_r5, qLZ_66_even_r6, qLZ_66_even_r7, qLZ_66_even_r8, qLZ_66_even_r9]
def qDZ_66_even_arr : List ℤ := [414655, 351933, 228754, 214705, 208762, 182539, 139220, 603351, 107423, 462668]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_66_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨66, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 10 => matAt 66 qMat33 (qIdx_66_even i) (qIdx_66_even j))
      (fun i j : Fin 10 => (qLZ_66_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_66_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 10 => qNum ⟨66, by omega⟩ (qIdx_66_even i) (qIdx_66_even j))
      (fun i j : Fin 10 => (qLZ_66_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => qDZ_66_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨66, by omega⟩ = matAt 66 qMat33 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_66_even := by decide
  have hpar : ∀ i : Fin 10, (qIdx_66_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 10).any (fun i => qIdx_66_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_66_even i == c)))
      then matAt 66 qMat33 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 10).any (fun i => qIdx_66_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_66_even i == c)))
      then qNum ⟨66, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨66, by omega⟩ = matAt 66 qMat33 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_66_even ∨ c ∉ Set.range qIdx_66_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨66, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 10).any (fun i => qIdx_66_even i == r)) ||
          !((List.finRange 10).any (fun i => qIdx_66_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_66_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_66_odd : Fin 9 → Fin 35 := fun i => ([⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_66_odd_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def qLZ_66_odd_r1 : List ℤ := [-8126809, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def qLZ_66_odd_r2 : List ℤ := [12823203, -11249417, 137438953472, 0, 0, 0, 0, 0, 0]
def qLZ_66_odd_r3 : List ℤ := [-12192088, 21805059, -44125953, 137438953472, 0, 0, 0, 0, 0]
def qLZ_66_odd_r4 : List ℤ := [-16164307, 11318484, -41178622, 16079625, 137438953472, 0, 0, 0, 0]
def qLZ_66_odd_r5 : List ℤ := [-11152336, 11542197, -32287211, 20301032, 38684183, 137438953472, 0, 0, 0]
def qLZ_66_odd_r6 : List ℤ := [-20605865, 13096806, -66973273, 11432481, 62155299, 22074637, 137438953472, 0, 0]
def qLZ_66_odd_r7 : List ℤ := [-1844147, 8393689, -2836025, 5686829, 7764032, 1599281, -544772, 137438953472, 0]
def qLZ_66_odd_r8 : List ℤ := [490674, 202880, 3879902, 3068335, 1262438, -2966295, -3507373, 12848576, 137438953472]
def qLZ_66_odd_arr : List (List ℤ) := [qLZ_66_odd_r0, qLZ_66_odd_r1, qLZ_66_odd_r2, qLZ_66_odd_r3, qLZ_66_odd_r4, qLZ_66_odd_r5, qLZ_66_odd_r6, qLZ_66_odd_r7, qLZ_66_odd_r8]
def qDZ_66_odd_arr : List ℤ := [509084, 486182, 172459, 403640, 156675, 316903, 551740, 204863, 131084]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_66_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨66, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 9 => matAt 66 qMat33 (qIdx_66_odd i) (qIdx_66_odd j))
      (fun i j : Fin 9 => (qLZ_66_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_66_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 137438953472 137438953472
      (fun i j : Fin 9 => qNum ⟨66, by omega⟩ (qIdx_66_odd i) (qIdx_66_odd j))
      (fun i j : Fin 9 => (qLZ_66_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => qDZ_66_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨66, by omega⟩ = matAt 66 qMat33 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_66_odd := by decide
  have hpar : ∀ i : Fin 9, (qIdx_66_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 9).any (fun i => qIdx_66_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_66_odd i == c)))
      then matAt 66 qMat33 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 9).any (fun i => qIdx_66_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_66_odd i == c)))
      then qNum ⟨66, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨66, by omega⟩ = matAt 66 qMat33 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_66_odd ∨ c ∉ Set.range qIdx_66_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨66, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 9).any (fun i => qIdx_66_odd i == r)) ||
          !((List.finRange 9).any (fun i => qIdx_66_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_66_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_76_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 76 qMat38 a b == matAt 76 qMat38 b a) && (if a.1 % 2 != b.1 % 2 then matAt 76 qMat38 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_76 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨76, by omega⟩ a b == qNum ⟨76, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨76, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨76, by omega⟩ = matAt 76 qMat38 := rfl
  rw [hq]; exact hQ_symm_par_76_raw
def qIdx_76_even : Fin 7 → Fin 35 := fun i => ([⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_76_even_r0 : List ℤ := [34359738368, 0, 0, 0, 0, 0, 0]
def qLZ_76_even_r1 : List ℤ := [-252262, 34359738368, 0, 0, 0, 0, 0]
def qLZ_76_even_r2 : List ℤ := [558633, -94025, 34359738368, 0, 0, 0, 0]
def qLZ_76_even_r3 : List ℤ := [-1000493, 618362, -1519306, 34359738368, 0, 0, 0]
def qLZ_76_even_r4 : List ℤ := [-146944, 6920, -470604, 1070193, 34359738368, 0, 0]
def qLZ_76_even_r5 : List ℤ := [240179, -46626, 518990, -2411134, -776327, 34359738368, 0]
def qLZ_76_even_r6 : List ℤ := [-399325, 235559, -729971, 3606592, 466596, -1008502, 34359738368]
def qLZ_76_even_arr : List (List ℤ) := [qLZ_76_even_r0, qLZ_76_even_r1, qLZ_76_even_r2, qLZ_76_even_r3, qLZ_76_even_r4, qLZ_76_even_r5, qLZ_76_even_r6]
def qDZ_76_even_arr : List ℤ := [109049, 157111, 85249, 59832, 53234, 79393, 81352]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_76_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨76, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 7 => matAt 76 qMat38 (qIdx_76_even i) (qIdx_76_even j))
      (fun i j : Fin 7 => (qLZ_76_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_76_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 7 => qNum ⟨76, by omega⟩ (qIdx_76_even i) (qIdx_76_even j))
      (fun i j : Fin 7 => (qLZ_76_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_76_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨76, by omega⟩ = matAt 76 qMat38 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_76_even := by decide
  have hpar : ∀ i : Fin 7, (qIdx_76_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 7).any (fun i => qIdx_76_even i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_76_even i == c)))
      then matAt 76 qMat38 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 7).any (fun i => qIdx_76_even i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_76_even i == c)))
      then qNum ⟨76, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨76, by omega⟩ = matAt 76 qMat38 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_76_even ∨ c ∉ Set.range qIdx_76_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨76, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 7).any (fun i => qIdx_76_even i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_76_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_76_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_76_odd : Fin 7 → Fin 35 := fun i => ([⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_76_odd_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0]
def qLZ_76_odd_r1 : List ℤ := [-18241216, 68719476736, 0, 0, 0, 0, 0]
def qLZ_76_odd_r2 : List ℤ := [9715449, -9094770, 68719476736, 0, 0, 0, 0]
def qLZ_76_odd_r3 : List ℤ := [10999880, -6154280, 6599486, 68719476736, 0, 0, 0]
def qLZ_76_odd_r4 : List ℤ := [-25063727, 13313193, -11066804, -5923921, 68719476736, 0, 0]
def qLZ_76_odd_r5 : List ℤ := [-41194168, 52203957, -68914574, -17498338, 19979428, 68719476736, 0]
def qLZ_76_odd_r6 : List ℤ := [-5584155, 2090155, 427148, 466856, -889726, 76627, 68719476736]
def qLZ_76_odd_arr : List (List ℤ) := [qLZ_76_odd_r0, qLZ_76_odd_r1, qLZ_76_odd_r2, qLZ_76_odd_r3, qLZ_76_odd_r4, qLZ_76_odd_r5, qLZ_76_odd_r6]
def qDZ_76_odd_arr : List ℤ := [67234, 88862, 87930, 139535, 259938, 122467, 113761]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_76_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨76, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 7 => matAt 76 qMat38 (qIdx_76_odd i) (qIdx_76_odd j))
      (fun i j : Fin 7 => (qLZ_76_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_76_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 68719476736 68719476736
      (fun i j : Fin 7 => qNum ⟨76, by omega⟩ (qIdx_76_odd i) (qIdx_76_odd j))
      (fun i j : Fin 7 => (qLZ_76_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => qDZ_76_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨76, by omega⟩ = matAt 76 qMat38 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_76_odd := by decide
  have hpar : ∀ i : Fin 7, (qIdx_76_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 7).any (fun i => qIdx_76_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_76_odd i == c)))
      then matAt 76 qMat38 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 7).any (fun i => qIdx_76_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_76_odd i == c)))
      then qNum ⟨76, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨76, by omega⟩ = matAt 76 qMat38 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_76_odd ∨ c ∉ Set.range qIdx_76_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨76, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 7).any (fun i => qIdx_76_odd i == r)) ||
          !((List.finRange 7).any (fun i => qIdx_76_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_76_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_86_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 86 qMat43 a b == matAt 86 qMat43 b a) && (if a.1 % 2 != b.1 % 2 then matAt 86 qMat43 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_86 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨86, by omega⟩ a b == qNum ⟨86, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨86, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨86, by omega⟩ = matAt 86 qMat43 := rfl
  rw [hq]; exact hQ_symm_par_86_raw
def qIdx_86_even : Fin 5 → Fin 35 := fun i => ([⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_86_even_r0 : List ℤ := [34359738368, 0, 0, 0, 0]
def qLZ_86_even_r1 : List ℤ := [147211, 34359738368, 0, 0, 0]
def qLZ_86_even_r2 : List ℤ := [206773, 151931, 34359738368, 0, 0]
def qLZ_86_even_r3 : List ℤ := [-394659, -699274, -357248, 34359738368, 0]
def qLZ_86_even_r4 : List ℤ := [-512980, 239481, 73850, -203304, 34359738368]
def qLZ_86_even_arr : List (List ℤ) := [qLZ_86_even_r0, qLZ_86_even_r1, qLZ_86_even_r2, qLZ_86_even_r3, qLZ_86_even_r4]
def qDZ_86_even_arr : List ℤ := [126519, 41875, 108280, 115783, 122531]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_86_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨86, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 5 => matAt 86 qMat43 (qIdx_86_even i) (qIdx_86_even j))
      (fun i j : Fin 5 => (qLZ_86_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_86_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 34359738368 34359738368
      (fun i j : Fin 5 => qNum ⟨86, by omega⟩ (qIdx_86_even i) (qIdx_86_even j))
      (fun i j : Fin 5 => (qLZ_86_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => qDZ_86_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨86, by omega⟩ = matAt 86 qMat43 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_86_even := by decide
  have hpar : ∀ i : Fin 5, (qIdx_86_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 5).any (fun i => qIdx_86_even i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_86_even i == c)))
      then matAt 86 qMat43 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 5).any (fun i => qIdx_86_even i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_86_even i == c)))
      then qNum ⟨86, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨86, by omega⟩ = matAt 86 qMat43 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_86_even ∨ c ∉ Set.range qIdx_86_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨86, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 5).any (fun i => qIdx_86_even i == r)) ||
          !((List.finRange 5).any (fun i => qIdx_86_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_86_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_86_odd : Fin 4 → Fin 35 := fun i => ([⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_86_odd_r0 : List ℤ := [17179869184, 0, 0, 0]
def qLZ_86_odd_r1 : List ℤ := [-214894, 17179869184, 0, 0]
def qLZ_86_odd_r2 : List ℤ := [971195, -806416, 17179869184, 0]
def qLZ_86_odd_r3 : List ℤ := [826095, -450953, 559935, 17179869184]
def qLZ_86_odd_arr : List (List ℤ) := [qLZ_86_odd_r0, qLZ_86_odd_r1, qLZ_86_odd_r2, qLZ_86_odd_r3]
def qDZ_86_odd_arr : List ℤ := [18044, 61176, 93199, 79813]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_86_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨86, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 4 => matAt 86 qMat43 (qIdx_86_odd i) (qIdx_86_odd j))
      (fun i j : Fin 4 => (qLZ_86_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_86_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 17179869184 17179869184
      (fun i j : Fin 4 => qNum ⟨86, by omega⟩ (qIdx_86_odd i) (qIdx_86_odd j))
      (fun i j : Fin 4 => (qLZ_86_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => qDZ_86_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨86, by omega⟩ = matAt 86 qMat43 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_86_odd := by decide
  have hpar : ∀ i : Fin 4, (qIdx_86_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 4).any (fun i => qIdx_86_odd i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_86_odd i == c)))
      then matAt 86 qMat43 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 4).any (fun i => qIdx_86_odd i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_86_odd i == c)))
      then qNum ⟨86, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨86, by omega⟩ = matAt 86 qMat43 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_86_odd ∨ c ∉ Set.range qIdx_86_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨86, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 4).any (fun i => qIdx_86_odd i == r)) ||
          !((List.finRange 4).any (fun i => qIdx_86_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_86_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hQ_symm_par_96_raw : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (matAt 96 qMat48 a b == matAt 96 qMat48 b a) && (if a.1 % 2 != b.1 % 2 then matAt 96 qMat48 a b == 0 else true))) = true := by decide
lemma hQ_symm_par_96 : allFin (fun a : Fin 35 => allFin (fun b : Fin 35 => (qNum ⟨96, by omega⟩ a b == qNum ⟨96, by omega⟩ b a) && (if a.1 % 2 != b.1 % 2 then qNum ⟨96, by omega⟩ a b == 0 else true))) = true := by
  have hq : qNum ⟨96, by omega⟩ = matAt 96 qMat48 := rfl
  rw [hq]; exact hQ_symm_par_96_raw
def qIdx_96_even : Fin 2 → Fin 35 := fun i => ([⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_96_even_r0 : List ℤ := [4294967296, 0]
def qLZ_96_even_r1 : List ℤ := [116909, 4294967296]
def qLZ_96_even_arr : List (List ℤ) := [qLZ_96_even_r0, qLZ_96_even_r1]
def qDZ_96_even_arr : List ℤ := [12501, 19952]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_96_even : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 0 ∧ b.1 % 2 = 0 then (((qNum ⟨96, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 2 => matAt 96 qMat48 (qIdx_96_even i) (qIdx_96_even j))
      (fun i j : Fin 2 => (qLZ_96_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_96_even_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 4294967296 4294967296
      (fun i j : Fin 2 => qNum ⟨96, by omega⟩ (qIdx_96_even i) (qIdx_96_even j))
      (fun i j : Fin 2 => (qLZ_96_even_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_96_even_arr.getD k.1 0) = true := by
    have hq : qNum ⟨96, by omega⟩ = matAt 96 qMat48 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_96_even := by decide
  have hpar : ∀ i : Fin 2, (qIdx_96_even i).1 % 2 = 0 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 2).any (fun i => qIdx_96_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_96_even i == c)))
      then matAt 96 qMat48 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) &&
         (!((List.finRange 2).any (fun i => qIdx_96_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_96_even i == c)))
      then qNum ⟨96, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨96, by omega⟩ = matAt 96 qMat48 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_96_even ∨ c ∉ Set.range qIdx_96_even) →
      (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then (((qNum ⟨96, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 2).any (fun i => qIdx_96_even i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_96_even i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_96_even hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

def qIdx_96_odd : Fin 2 → Fin 35 := fun i => ([⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def qLZ_96_odd_r0 : List ℤ := [8589934592, 0]
def qLZ_96_odd_r1 : List ℤ := [-535737, 8589934592]
def qLZ_96_odd_arr : List (List ℤ) := [qLZ_96_odd_r0, qLZ_96_odd_r1]
def qDZ_96_odd_arr : List ℤ := [17847, 45345]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hQ_psd_96_odd : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (if a.1 % 2 = 1 ∧ b.1 % 2 = 1 then (((qNum ⟨96, by omega⟩ a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) * x b := by
  have hchk_raw : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 2 => matAt 96 qMat48 (qIdx_96_odd i) (qIdx_96_odd j))
      (fun i j : Fin 2 => (qLZ_96_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_96_odd_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB roundDen 8589934592 8589934592
      (fun i j : Fin 2 => qNum ⟨96, by omega⟩ (qIdx_96_odd i) (qIdx_96_odd j))
      (fun i j : Fin 2 => (qLZ_96_odd_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => qDZ_96_odd_arr.getD k.1 0) = true := by
    have hq : qNum ⟨96, by omega⟩ = matAt 96 qMat48 := rfl; rw [hq]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective qIdx_96_odd := by decide
  have hpar : ∀ i : Fin 2, (qIdx_96_odd i).1 % 2 = 1 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 2).any (fun i => qIdx_96_odd i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_96_odd i == c)))
      then matAt 96 qMat48 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) &&
         (!((List.finRange 2).any (fun i => qIdx_96_odd i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_96_odd i == c)))
      then qNum ⟨96, by omega⟩ r c == 0 else true)) = true := by
    have hq : qNum ⟨96, by omega⟩ = matAt 96 qMat48 := rfl; rw [hq]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range qIdx_96_odd ∨ c ∉ Set.range qIdx_96_odd) →
      (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then (((qNum ⟨96, by omega⟩ r c : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) else 0) = 0 := by
    intro r c hnot
    by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
    · rw [if_pos hp]
      have h1 := allFin_true (allFin_true hB r) c
      have hnf : (!((List.finRange 2).any (fun i => qIdx_96_odd i == r)) ||
          !((List.finRange 2).any (fun i => qIdx_96_odd i == c))) = true := by
        rcases hnot with hr | hc
        · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
        · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
          intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
      rw [if_pos (by simp [hp, hnf])] at h1
      rw [beq_iff_eq.mp h1]; simp
    · rw [if_neg hp]
  apply quadForm_nonneg_of_submatrix qIdx_96_odd hinj _ hsupp
  intro y; simpa only [hpar, and_self, ↓reduceIte] using hsub y

end PIQEC.Lower.N34
