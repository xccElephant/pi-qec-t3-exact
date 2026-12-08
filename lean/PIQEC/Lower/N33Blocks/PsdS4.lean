import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

def sIdx_9 : Fin 5 → Fin 34 := fun i => ([⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_9_r0 : List ℤ := [17179869184, 0, 0, 0, 0]
def sLZ_9_r1 : List ℤ := [-21876447758, 17179869184, 0, 0, 0]
def sLZ_9_r2 : List ℤ := [-19880469999, 10795488285, 17179869184, 0, 0]
def sLZ_9_r3 : List ℤ := [-11845099460, 6436238578, 5885532737, 17179869184, 0]
def sLZ_9_r4 : List ℤ := [-9713212124, 5274906887, 4831422705, 1152996930, 17179869184]
def sLZ_9_arr : List (List ℤ) := [sLZ_9_r0, sLZ_9_r1, sLZ_9_r2, sLZ_9_r3, sLZ_9_r4]
def sDZ_9_arr : List ℤ := [2660465, 195301, 59855, 63462, 13510]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_9 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨9, by omega⟩ r c : ℚ) / (sjDen ⟨9, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 43221337913849240820355298348264560955712256977045903593899442825598417354056458567680000000000000000000 17179869184 17179869184
      (fun i j : Fin 5 => matAt 9 sjMat4 (sIdx_9 i) (sIdx_9 j))
      (fun i j : Fin 5 => (sLZ_9_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => sDZ_9_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨9, by omega⟩) 17179869184 17179869184
      (fun i j : Fin 5 => sjNum ⟨9, by omega⟩ (sIdx_9 i) (sIdx_9 j))
      (fun i j : Fin 5 => (sLZ_9_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => sDZ_9_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨9, by omega⟩ = 43221337913849240820355298348264560955712256977045903593899442825598417354056458567680000000000000000000 := rfl; have h2 : sjNum ⟨9, by omega⟩ = matAt 9 sjMat4 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_9 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 5).any (fun i => sIdx_9 i == r)) ||
         !((List.finRange 5).any (fun i => sIdx_9 i == c))
      then matAt 9 sjMat4 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 5).any (fun i => sIdx_9 i == r)) ||
         !((List.finRange 5).any (fun i => sIdx_9 i == c))
      then sjNum ⟨9, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨9, by omega⟩ = matAt 9 sjMat4 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_9 ∨ c ∉ Set.range sIdx_9) →
      (((sjNum ⟨9, by omega⟩ r c : ℚ) / (sjDen ⟨9, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 5).any (fun i => sIdx_9 i == r)) ||
        !((List.finRange 5).any (fun i => sIdx_9 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_9 hinj _ hsupp hsub

def sIdx_19 : Fin 10 → Fin 34 := fun i => ([⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_19_r0 : List ℤ := [34359738368, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_19_r1 : List ℤ := [-13176227893, 34359738368, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_19_r2 : List ℤ := [34365681262, -47648945318, 34359738368, 0, 0, 0, 0, 0, 0, 0]
def sLZ_19_r3 : List ℤ := [-2457868526, 129406946325, -25039973738, 34359738368, 0, 0, 0, 0, 0, 0]
def sLZ_19_r4 : List ℤ := [36566187675, -19456311887, 12704008110, 4829663206, 34359738368, 0, 0, 0, 0, 0]
def sLZ_19_r5 : List ℤ := [-9653421599, 106859597527, -22566338034, 23391560051, -17020575, 34359738368, 0, 0, 0, 0]
def sLZ_19_r6 : List ℤ := [18245449814, -46686865651, 13316767962, -6557811449, 3693935183, -6539408319, 34359738368, 0, 0, 0]
def sLZ_19_r7 : List ℤ := [21845594423, -16814132205, 8562673405, 1625717027, 5345820770, -930300457, 2921210489, 34359738368, 0, 0]
def sLZ_19_r8 : List ℤ := [759689888, 5921312205, -930050827, 1634612835, 339535042, 1115992840, -4813027, 452947352, 34359738368, 0]
def sLZ_19_r9 : List ℤ := [-15349269055, -71518492299, 9716563710, -21349596360, -5725889792, -14077682276, -766379847, -7704573909, -2527925411, 34359738368]
def sLZ_19_arr : List (List ℤ) := [sLZ_19_r0, sLZ_19_r1, sLZ_19_r2, sLZ_19_r3, sLZ_19_r4, sLZ_19_r5, sLZ_19_r6, sLZ_19_r7, sLZ_19_r8, sLZ_19_r9]
def sDZ_19_arr : List ℤ := [15953067, 881670, 707218, 3369081, 711898, 366993, 405370, 207086, 96247, 277809]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_19 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨19, by omega⟩ r c : ℚ) / (sjDen ⟨19, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 99151064040871090243613996624295028174667364750749549475587992761548191997359247224115955792221050389921792000000000000000000000 34359738368 34359738368
      (fun i j : Fin 10 => matAt 19 sjMat9 (sIdx_19 i) (sIdx_19 j))
      (fun i j : Fin 10 => (sLZ_19_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => sDZ_19_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨19, by omega⟩) 34359738368 34359738368
      (fun i j : Fin 10 => sjNum ⟨19, by omega⟩ (sIdx_19 i) (sIdx_19 j))
      (fun i j : Fin 10 => (sLZ_19_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => sDZ_19_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨19, by omega⟩ = 99151064040871090243613996624295028174667364750749549475587992761548191997359247224115955792221050389921792000000000000000000000 := rfl; have h2 : sjNum ⟨19, by omega⟩ = matAt 19 sjMat9 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_19 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 10).any (fun i => sIdx_19 i == r)) ||
         !((List.finRange 10).any (fun i => sIdx_19 i == c))
      then matAt 19 sjMat9 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 10).any (fun i => sIdx_19 i == r)) ||
         !((List.finRange 10).any (fun i => sIdx_19 i == c))
      then sjNum ⟨19, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨19, by omega⟩ = matAt 19 sjMat9 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_19 ∨ c ∉ Set.range sIdx_19) →
      (((sjNum ⟨19, by omega⟩ r c : ℚ) / (sjDen ⟨19, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 10).any (fun i => sIdx_19 i == r)) ||
        !((List.finRange 10).any (fun i => sIdx_19 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_19 hinj _ hsupp hsub

def sIdx_29 : Fin 15 → Fin 34 := fun i => ([⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_29_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_29_r1 : List ℤ := [5180932692, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_29_r2 : List ℤ := [4200915538, -835490435, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_29_r3 : List ℤ := [14673917737, -4054025322, 16208092029, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_29_r4 : List ℤ := [18339896388, -8564640851, 13229890034, 6676170556, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_29_r5 : List ℤ := [13346410550, 1404497404, -3249724870, 1745451637, 11856289544, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_29_r6 : List ℤ := [1482418342, 2920800482, 17962094123, 2045549202, -6083674373, -15988409632, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_29_r7 : List ℤ := [5287072018, 245108885, 5363275104, 6509280590, -1904381300, 17745287657, -19029890115, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def sLZ_29_r8 : List ℤ := [68193281, 2239918977, -12570791429, -8208446122, -15890437919, -22007413996, 14628029618, -9904973742, 17179869184, 0, 0, 0, 0, 0, 0]
def sLZ_29_r9 : List ℤ := [-2118692987, 2920949449, -811929325, 629482056, 5610675484, 8004764168, -4229860712, 1861131090, -4550248032, 17179869184, 0, 0, 0, 0, 0]
def sLZ_29_r10 : List ℤ := [-7038534182, 1515108280, 21791910473, 686420750, 7367737310, -19810522043, 23468845516, -12129066836, -5715967597, 4040503444, 17179869184, 0, 0, 0, 0]
def sLZ_29_r11 : List ℤ := [6924533250, -4399011195, -12997706504, -2948417693, -1718190199, -786508144, -649702957, -2999838480, 6082643443, -3930467558, -3007866994, 17179869184, 0, 0, 0]
def sLZ_29_r12 : List ℤ := [-2692471685, -3090742503, 3493016756, 1051560393, -13464815262, -5567276609, -2857183424, 5357795712, 5414709443, -8654377797, -2561807612, -1074165943, 17179869184, 0, 0]
def sLZ_29_r13 : List ℤ := [-4437919702, -3755553289, -23028353900, -4384733643, 13893419623, 16106875855, -8832250281, -3240623585, -3791813649, 7309331296, -2129746211, 5598165235, -8866870495, 17179869184, 0]
def sLZ_29_r14 : List ℤ := [-25201534566, 3986264831, -14559770476, -4047890053, 7537880633, 15985713535, -10995432067, 2440031040, -9015134657, 11722304023, -110851004, -1576997565, -4885644604, 5563828242, 17179869184]
def sLZ_29_arr : List (List ℤ) := [sLZ_29_r0, sLZ_29_r1, sLZ_29_r2, sLZ_29_r3, sLZ_29_r4, sLZ_29_r5, sLZ_29_r6, sLZ_29_r7, sLZ_29_r8, sLZ_29_r9, sLZ_29_r10, sLZ_29_r11, sLZ_29_r12, sLZ_29_r13, sLZ_29_r14]
def sDZ_29_arr : List ℤ := [3672739, 24565050, 1091457, 544662, 2051827, 632269, 751864, 1306781, 491036, 73119, 532923, 165642, 153815, 252188, 440347]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_29 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨29, by omega⟩ r c : ℚ) / (sjDen ⟨29, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 270514373862087665996088248847756744603222482268690273616238619746458667759935701463636439127274482785061391233621863011195745118191616000000000000000000000 17179869184 17179869184
      (fun i j : Fin 15 => matAt 29 sjMat14 (sIdx_29 i) (sIdx_29 j))
      (fun i j : Fin 15 => (sLZ_29_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => sDZ_29_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨29, by omega⟩) 17179869184 17179869184
      (fun i j : Fin 15 => sjNum ⟨29, by omega⟩ (sIdx_29 i) (sIdx_29 j))
      (fun i j : Fin 15 => (sLZ_29_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => sDZ_29_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨29, by omega⟩ = 270514373862087665996088248847756744603222482268690273616238619746458667759935701463636439127274482785061391233621863011195745118191616000000000000000000000 := rfl; have h2 : sjNum ⟨29, by omega⟩ = matAt 29 sjMat14 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_29 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 15).any (fun i => sIdx_29 i == r)) ||
         !((List.finRange 15).any (fun i => sIdx_29 i == c))
      then matAt 29 sjMat14 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 15).any (fun i => sIdx_29 i == r)) ||
         !((List.finRange 15).any (fun i => sIdx_29 i == c))
      then sjNum ⟨29, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨29, by omega⟩ = matAt 29 sjMat14 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_29 ∨ c ∉ Set.range sIdx_29) →
      (((sjNum ⟨29, by omega⟩ r c : ℚ) / (sjDen ⟨29, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 15).any (fun i => sIdx_29 i == r)) ||
        !((List.finRange 15).any (fun i => sIdx_29 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_29 hinj _ hsupp hsub

def sIdx_39 : Fin 16 → Fin 34 := fun i => ([⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_39_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_39_r1 : List ℤ := [-1780791765, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_39_r2 : List ℤ := [-1303519862, -10917826828, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_39_r3 : List ℤ := [46486502, -4512306821, 12473212894, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_39_r4 : List ℤ := [940561666, 13138784398, -15290445251, -5833060209, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_39_r5 : List ℤ := [3370359656, 2517589908, -21382670268, -9157747280, 16757310649, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_39_r6 : List ℤ := [1131311800, 286530855, 22729249879, 19040278904, 7845616742, 3639599443, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_39_r7 : List ℤ := [-1913446447, -6300630670, -7912813861, -8634655214, -2972625954, -877504018, -3546161466, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_39_r8 : List ℤ := [-1828171838, -291505573, 2198780442, -5328049294, -22291233778, -9708387832, -7158203144, -547655435, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def sLZ_39_r9 : List ℤ := [2858098237, 660657813, 4763367962, -1316894042, -19930705460, -8802563735, -5385085444, -1654308251, 4660601093, 8589934592, 0, 0, 0, 0, 0, 0]
def sLZ_39_r10 : List ℤ := [2282793478, -4411542840, -17430713528, -14633838748, -5440199555, -2279510900, -5990344137, 850835392, 683767024, 695980275, 8589934592, 0, 0, 0, 0, 0]
def sLZ_39_r11 : List ℤ := [-5255270720, 6750123214, 14693975285, 10483533308, -1421102813, -884103716, 3133870129, -620810107, 553981726, -417485291, -1820782433, 8589934592, 0, 0, 0, 0]
def sLZ_39_r12 : List ℤ := [-6505485943, 7117044037, -2544539821, 2641069597, 15622957929, 6413251207, 5016377413, 1202155796, -3553668590, -3254472472, -1624456286, 2264716499, 8589934592, 0, 0, 0]
def sLZ_39_r13 : List ℤ := [-968359738, -2033768987, -5244331620, -143643341, 15453601531, 6901294236, 3754092294, 1297589881, -3623530470, -2444752976, -179866450, -331425906, 2780518866, 8589934592, 0, 0]
def sLZ_39_r14 : List ℤ := [-3355717600, -12308359294, 9870507926, -574862835, -13237960901, -4715130949, -3810877985, 1030190057, 1856833441, 588884904, 117439319, 587811050, -618398453, -1267782880, 8589934592, 0]
def sLZ_39_r15 : List ℤ := [513544541, 2671607044, -10073715575, -7584932371, -3858358956, -2009491977, -3193920699, 19773775, 806355447, 551799257, 524200878, -361485594, -537118437, -782984273, -294903242, 8589934592]
def sLZ_39_arr : List (List ℤ) := [sLZ_39_r0, sLZ_39_r1, sLZ_39_r2, sLZ_39_r3, sLZ_39_r4, sLZ_39_r5, sLZ_39_r6, sLZ_39_r7, sLZ_39_r8, sLZ_39_r9, sLZ_39_r10, sLZ_39_r11, sLZ_39_r12, sLZ_39_r13, sLZ_39_r14, sLZ_39_r15]
def sDZ_39_arr : List ℤ := [7792849, 3470055, 417036, 410595, 300766, 1007477, 518734, 141698, 378347, 326288, 204685, 164347, 142142, 58656, 99313, 123791]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_39 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨39, by omega⟩ r c : ℚ) / (sjDen ⟨39, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 79648519257245538376777936550389314939327713285166130366499945169489539384395130850865611715696539609078134235290030954956559719858176000000000000000000000 8589934592 8589934592
      (fun i j : Fin 16 => matAt 39 sjMat19 (sIdx_39 i) (sIdx_39 j))
      (fun i j : Fin 16 => (sLZ_39_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => sDZ_39_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨39, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 16 => sjNum ⟨39, by omega⟩ (sIdx_39 i) (sIdx_39 j))
      (fun i j : Fin 16 => (sLZ_39_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => sDZ_39_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨39, by omega⟩ = 79648519257245538376777936550389314939327713285166130366499945169489539384395130850865611715696539609078134235290030954956559719858176000000000000000000000 := rfl; have h2 : sjNum ⟨39, by omega⟩ = matAt 39 sjMat19 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_39 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 16).any (fun i => sIdx_39 i == r)) ||
         !((List.finRange 16).any (fun i => sIdx_39 i == c))
      then matAt 39 sjMat19 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 16).any (fun i => sIdx_39 i == r)) ||
         !((List.finRange 16).any (fun i => sIdx_39 i == c))
      then sjNum ⟨39, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨39, by omega⟩ = matAt 39 sjMat19 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_39 ∨ c ∉ Set.range sIdx_39) →
      (((sjNum ⟨39, by omega⟩ r c : ℚ) / (sjDen ⟨39, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 16).any (fun i => sIdx_39 i == r)) ||
        !((List.finRange 16).any (fun i => sIdx_39 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_39 hinj _ hsupp hsub

def sIdx_49 : Fin 13 → Fin 34 := fun i => ([⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_49_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_49_r1 : List ℤ := [-1032761460, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_49_r2 : List ℤ := [-2863158026, -11262438833, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_49_r3 : List ℤ := [966209972, 1963929589, -7681276419, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_49_r4 : List ℤ := [384213346, -6435906319, 7723044868, -7003368490, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_49_r5 : List ℤ := [-5578000913, -5725137202, 418551814, 3496213441, -406614754, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def sLZ_49_r6 : List ℤ := [-6495000250, -15077232253, 12546507370, -7379994417, 2004246102, 5878377405, 8589934592, 0, 0, 0, 0, 0, 0]
def sLZ_49_r7 : List ℤ := [-3930663068, 14573808241, -9907758063, 7319839509, -3018386498, 1252404610, -2776203362, 8589934592, 0, 0, 0, 0, 0]
def sLZ_49_r8 : List ℤ := [-915820556, -10610858197, 2601463897, 1492290415, 891239499, 3266025636, 1639935346, -1521219673, 8589934592, 0, 0, 0, 0]
def sLZ_49_r9 : List ℤ := [2172039292, -3158498338, 2668166660, -2615085318, 929669510, -1408015011, 577935644, -1085825302, 264362987, 8589934592, 0, 0, 0]
def sLZ_49_r10 : List ℤ := [-1098836141, -8571619602, -2051057086, 6469602782, -23873764, 4137704488, 754950468, -1055485318, 1278629342, 103135385, 8589934592, 0, 0]
def sLZ_49_r11 : List ℤ := [-1178251652, -4854824358, 7121507757, -6469695941, 1289961876, 299958405, 1659336793, -632891463, -55097590, 187505414, -467691751, 8589934592, 0]
def sLZ_49_r12 : List ℤ := [-1188359512, -4688975470, -3130301869, 6204857660, -431415131, 3295889840, 168118300, -393447626, 858847418, -40110993, 1268768801, -333991276, 8589934592]
def sLZ_49_arr : List (List ℤ) := [sLZ_49_r0, sLZ_49_r1, sLZ_49_r2, sLZ_49_r3, sLZ_49_r4, sLZ_49_r5, sLZ_49_r6, sLZ_49_r7, sLZ_49_r8, sLZ_49_r9, sLZ_49_r10, sLZ_49_r11, sLZ_49_r12]
def sDZ_49_arr : List ℤ := [17753182, 1119378, 288909, 1822558, 175644, 105903, 177895, 244967, 186431, 153755, 166485, 193758, 206104]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_49 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨49, by omega⟩ r c : ℚ) / (sjDen ⟨49, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 217069410929026178921087866153852597280077751432033917720059528263265635266682991195298985265186628395287136427415961600000000000000000000 8589934592 8589934592
      (fun i j : Fin 13 => matAt 49 sjMat24 (sIdx_49 i) (sIdx_49 j))
      (fun i j : Fin 13 => (sLZ_49_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => sDZ_49_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨49, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 13 => sjNum ⟨49, by omega⟩ (sIdx_49 i) (sIdx_49 j))
      (fun i j : Fin 13 => (sLZ_49_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => sDZ_49_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨49, by omega⟩ = 217069410929026178921087866153852597280077751432033917720059528263265635266682991195298985265186628395287136427415961600000000000000000000 := rfl; have h2 : sjNum ⟨49, by omega⟩ = matAt 49 sjMat24 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_49 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 13).any (fun i => sIdx_49 i == r)) ||
         !((List.finRange 13).any (fun i => sIdx_49 i == c))
      then matAt 49 sjMat24 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 13).any (fun i => sIdx_49 i == r)) ||
         !((List.finRange 13).any (fun i => sIdx_49 i == c))
      then sjNum ⟨49, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨49, by omega⟩ = matAt 49 sjMat24 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_49 ∨ c ∉ Set.range sIdx_49) →
      (((sjNum ⟨49, by omega⟩ r c : ℚ) / (sjDen ⟨49, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 13).any (fun i => sIdx_49 i == r)) ||
        !((List.finRange 13).any (fun i => sIdx_49 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_49 hinj _ hsupp hsub

def sIdx_59 : Fin 11 → Fin 34 := fun i => ([⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_59_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_59_r1 : List ℤ := [-866312017, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_59_r2 : List ℤ := [-5873961006, -4156141893, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_59_r3 : List ℤ := [5380077508, 29470176, -1271311013, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def sLZ_59_r4 : List ℤ := [2513674765, 4808776122, -1971375568, 1145944292, 8589934592, 0, 0, 0, 0, 0, 0]
def sLZ_59_r5 : List ℤ := [-16212279890, -11111409061, 6997173862, -8818343109, -5223765537, 8589934592, 0, 0, 0, 0, 0]
def sLZ_59_r6 : List ℤ := [-3973655260, 2739791429, 145595625, -2552816419, 845545322, -29237714, 8589934592, 0, 0, 0, 0]
def sLZ_59_r7 : List ℤ := [-3894714243, -154280563, 958500172, -2298574227, -276259219, 545561201, 1095051459, 8589934592, 0, 0, 0]
def sLZ_59_r8 : List ℤ := [-2049756832, 4148821445, -710643827, -1513309413, 1500627040, -568182020, 2456466676, 473307360, 8589934592, 0, 0]
def sLZ_59_r9 : List ℤ := [4843473816, -6542731412, 742518458, 3341962090, -2276943101, 683169290, -4354978094, -949824600, -1766642947, 8589934592, 0]
def sLZ_59_r10 : List ℤ := [-1235846142, -3726041560, 1360322834, -465866100, -1518326371, 916667784, -1287119608, -36890471, -680369542, 475735301, 8589934592]
def sLZ_59_arr : List (List ℤ) := [sLZ_59_r0, sLZ_59_r1, sLZ_59_r2, sLZ_59_r3, sLZ_59_r4, sLZ_59_r5, sLZ_59_r6, sLZ_59_r7, sLZ_59_r8, sLZ_59_r9, sLZ_59_r10]
def sDZ_59_arr : List ℤ := [7186527, 8482976, 295757, 82678, 192095, 589202, 87826, 107662, 168700, 337688, 378979]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_59 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨59, by omega⟩ r c : ℚ) / (sjDen ⟨59, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 8058526381276508228772509042618904615406213848092495227151399321005054091388737144339921846559652851902799308390400000000000000000000 8589934592 8589934592
      (fun i j : Fin 11 => matAt 59 sjMat29 (sIdx_59 i) (sIdx_59 j))
      (fun i j : Fin 11 => (sLZ_59_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => sDZ_59_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨59, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 11 => sjNum ⟨59, by omega⟩ (sIdx_59 i) (sIdx_59 j))
      (fun i j : Fin 11 => (sLZ_59_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => sDZ_59_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨59, by omega⟩ = 8058526381276508228772509042618904615406213848092495227151399321005054091388737144339921846559652851902799308390400000000000000000000 := rfl; have h2 : sjNum ⟨59, by omega⟩ = matAt 59 sjMat29 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_59 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 11).any (fun i => sIdx_59 i == r)) ||
         !((List.finRange 11).any (fun i => sIdx_59 i == c))
      then matAt 59 sjMat29 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 11).any (fun i => sIdx_59 i == r)) ||
         !((List.finRange 11).any (fun i => sIdx_59 i == c))
      then sjNum ⟨59, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨59, by omega⟩ = matAt 59 sjMat29 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_59 ∨ c ∉ Set.range sIdx_59) →
      (((sjNum ⟨59, by omega⟩ r c : ℚ) / (sjDen ⟨59, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 11).any (fun i => sIdx_59 i == r)) ||
        !((List.finRange 11).any (fun i => sIdx_59 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_59 hinj _ hsupp hsub

def sIdx_69 : Fin 8 → Fin 34 := fun i => ([⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_69_r0 : List ℤ := [2147483648, 0, 0, 0, 0, 0, 0, 0]
def sLZ_69_r1 : List ℤ := [-7926456609, 2147483648, 0, 0, 0, 0, 0, 0]
def sLZ_69_r2 : List ℤ := [8417141524, -1333106686, 2147483648, 0, 0, 0, 0, 0]
def sLZ_69_r3 : List ℤ := [-574611325, 237105423, -718562298, 2147483648, 0, 0, 0, 0]
def sLZ_69_r4 : List ℤ := [-4869682763, 827612053, -893874603, 1430968112, 2147483648, 0, 0, 0]
def sLZ_69_r5 : List ℤ := [2789754610, -588989368, 1017135321, -2235163512, -483181489, 2147483648, 0, 0]
def sLZ_69_r6 : List ℤ := [473966023, 153330127, -941115787, 2742056880, 198563966, -211153705, 2147483648, 0]
def sLZ_69_r7 : List ℤ := [-694505084, 98130494, -39818271, -41528759, 66542865, -5748993, -49423218, 2147483648]
def sLZ_69_arr : List (List ℤ) := [sLZ_69_r0, sLZ_69_r1, sLZ_69_r2, sLZ_69_r3, sLZ_69_r4, sLZ_69_r5, sLZ_69_r6, sLZ_69_r7]
def sDZ_69_arr : List ℤ := [223495, 130846, 159290, 43097, 32841, 63631, 25235, 47765]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_69 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨69, by omega⟩ r c : ℚ) / (sjDen ⟨69, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 9867200407686352623148838298912732519312566038406365454173223486279556454778348391567999239290360408949391360000000000000000000 2147483648 2147483648
      (fun i j : Fin 8 => matAt 69 sjMat34 (sIdx_69 i) (sIdx_69 j))
      (fun i j : Fin 8 => (sLZ_69_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => sDZ_69_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨69, by omega⟩) 2147483648 2147483648
      (fun i j : Fin 8 => sjNum ⟨69, by omega⟩ (sIdx_69 i) (sIdx_69 j))
      (fun i j : Fin 8 => (sLZ_69_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => sDZ_69_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨69, by omega⟩ = 9867200407686352623148838298912732519312566038406365454173223486279556454778348391567999239290360408949391360000000000000000000 := rfl; have h2 : sjNum ⟨69, by omega⟩ = matAt 69 sjMat34 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_69 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 8).any (fun i => sIdx_69 i == r)) ||
         !((List.finRange 8).any (fun i => sIdx_69 i == c))
      then matAt 69 sjMat34 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 8).any (fun i => sIdx_69 i == r)) ||
         !((List.finRange 8).any (fun i => sIdx_69 i == c))
      then sjNum ⟨69, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨69, by omega⟩ = matAt 69 sjMat34 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_69 ∨ c ∉ Set.range sIdx_69) →
      (((sjNum ⟨69, by omega⟩ r c : ℚ) / (sjDen ⟨69, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 8).any (fun i => sIdx_69 i == r)) ||
        !((List.finRange 8).any (fun i => sIdx_69 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_69 hinj _ hsupp hsub

def sIdx_79 : Fin 6 → Fin 34 := fun i => ([⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_79_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0]
def sLZ_79_r1 : List ℤ := [-244938, 4294967296, 0, 0, 0, 0]
def sLZ_79_r2 : List ℤ := [216600, -264462, 4294967296, 0, 0, 0]
def sLZ_79_r3 : List ℤ := [-171197, 150262, -208826, 4294967296, 0, 0]
def sLZ_79_r4 : List ℤ := [-221028, 153878, -195198, 99836, 4294967296, 0]
def sLZ_79_r5 : List ℤ := [-64590, 76006, -150930, 35318, 117686, 4294967296]
def sLZ_79_arr : List (List ℤ) := [sLZ_79_r0, sLZ_79_r1, sLZ_79_r2, sLZ_79_r3, sLZ_79_r4, sLZ_79_r5]
def sDZ_79_arr : List ℤ := [173403, 139485, 96852, 135008, 59796, 146204]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_79 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨79, by omega⟩ r c : ℚ) / (sjDen ⟨79, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 1660441845709658356299494571612880167341299523714611136702076980784206745730722972853390817624064000000000000000000 4294967296 4294967296
      (fun i j : Fin 6 => matAt 79 sjMat39 (sIdx_79 i) (sIdx_79 j))
      (fun i j : Fin 6 => (sLZ_79_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => sDZ_79_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨79, by omega⟩) 4294967296 4294967296
      (fun i j : Fin 6 => sjNum ⟨79, by omega⟩ (sIdx_79 i) (sIdx_79 j))
      (fun i j : Fin 6 => (sLZ_79_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => sDZ_79_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨79, by omega⟩ = 1660441845709658356299494571612880167341299523714611136702076980784206745730722972853390817624064000000000000000000 := rfl; have h2 : sjNum ⟨79, by omega⟩ = matAt 79 sjMat39 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_79 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 6).any (fun i => sIdx_79 i == r)) ||
         !((List.finRange 6).any (fun i => sIdx_79 i == c))
      then matAt 79 sjMat39 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 6).any (fun i => sIdx_79 i == r)) ||
         !((List.finRange 6).any (fun i => sIdx_79 i == c))
      then sjNum ⟨79, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨79, by omega⟩ = matAt 79 sjMat39 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_79 ∨ c ∉ Set.range sIdx_79) →
      (((sjNum ⟨79, by omega⟩ r c : ℚ) / (sjDen ⟨79, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 6).any (fun i => sIdx_79 i == r)) ||
        !((List.finRange 6).any (fun i => sIdx_79 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_79 hinj _ hsupp hsub

def sIdx_89 : Fin 3 → Fin 34 := fun i => ([⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_89_r0 : List ℤ := [2147483648, 0, 0]
def sLZ_89_r1 : List ℤ := [-72839, 2147483648, 0]
def sLZ_89_r2 : List ℤ := [175366, -77189, 2147483648]
def sLZ_89_arr : List (List ℤ) := [sLZ_89_r0, sLZ_89_r1, sLZ_89_r2]
def sDZ_89_arr : List ℤ := [53244, 33472, 46609]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_89 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨89, by omega⟩ r c : ℚ) / (sjDen ⟨89, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 7784749797332958049985502764103837898655180895980059948673802822603933362631475200000000000000000 2147483648 2147483648
      (fun i j : Fin 3 => matAt 89 sjMat44 (sIdx_89 i) (sIdx_89 j))
      (fun i j : Fin 3 => (sLZ_89_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => sDZ_89_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨89, by omega⟩) 2147483648 2147483648
      (fun i j : Fin 3 => sjNum ⟨89, by omega⟩ (sIdx_89 i) (sIdx_89 j))
      (fun i j : Fin 3 => (sLZ_89_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => sDZ_89_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨89, by omega⟩ = 7784749797332958049985502764103837898655180895980059948673802822603933362631475200000000000000000 := rfl; have h2 : sjNum ⟨89, by omega⟩ = matAt 89 sjMat44 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_89 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 3).any (fun i => sIdx_89 i == r)) ||
         !((List.finRange 3).any (fun i => sIdx_89 i == c))
      then matAt 89 sjMat44 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 3).any (fun i => sIdx_89 i == r)) ||
         !((List.finRange 3).any (fun i => sIdx_89 i == c))
      then sjNum ⟨89, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨89, by omega⟩ = matAt 89 sjMat44 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_89 ∨ c ∉ Set.range sIdx_89) →
      (((sjNum ⟨89, by omega⟩ r c : ℚ) / (sjDen ⟨89, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 3).any (fun i => sIdx_89 i == r)) ||
        !((List.finRange 3).any (fun i => sIdx_89 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_89 hinj _ hsupp hsub

def sIdx_99 : Fin 1 → Fin 34 := fun i => ([⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_99_r0 : List ℤ := [268435456]
def sLZ_99_arr : List (List ℤ) := [sLZ_99_r0]
def sDZ_99_arr : List ℤ := [10947]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_99 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨99, by omega⟩ r c : ℚ) / (sjDen ⟨99, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 1204318376035674085129558844185939093767717811366669278964459438080000000000000000 268435456 268435456
      (fun i j : Fin 1 => matAt 99 sjMat49 (sIdx_99 i) (sIdx_99 j))
      (fun i j : Fin 1 => (sLZ_99_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => sDZ_99_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨99, by omega⟩) 268435456 268435456
      (fun i j : Fin 1 => sjNum ⟨99, by omega⟩ (sIdx_99 i) (sIdx_99 j))
      (fun i j : Fin 1 => (sLZ_99_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => sDZ_99_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨99, by omega⟩ = 1204318376035674085129558844185939093767717811366669278964459438080000000000000000 := rfl; have h2 : sjNum ⟨99, by omega⟩ = matAt 99 sjMat49 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_99 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 1).any (fun i => sIdx_99 i == r)) ||
         !((List.finRange 1).any (fun i => sIdx_99 i == c))
      then matAt 99 sjMat49 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 1).any (fun i => sIdx_99 i == r)) ||
         !((List.finRange 1).any (fun i => sIdx_99 i == c))
      then sjNum ⟨99, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨99, by omega⟩ = matAt 99 sjMat49 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_99 ∨ c ∉ Set.range sIdx_99) →
      (((sjNum ⟨99, by omega⟩ r c : ℚ) / (sjDen ⟨99, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 1).any (fun i => sIdx_99 i == r)) ||
        !((List.finRange 1).any (fun i => sIdx_99 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_99 hinj _ hsupp hsub

end PIQEC.Lower.N33
