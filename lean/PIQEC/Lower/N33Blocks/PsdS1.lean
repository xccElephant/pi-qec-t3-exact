import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

def sIdx_3 : Fin 2 → Fin 34 := fun i => ([⟨15, by omega⟩, ⟨17, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_3_r0 : List ℤ := [4294967296, 0]
def sLZ_3_r1 : List ℤ := [-4996405307, 4294967296]
def sLZ_3_arr : List (List ℤ) := [sLZ_3_r0, sLZ_3_r1]
def sDZ_3_arr : List ℤ := [315251, 6125]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_3 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨3, by omega⟩ r c : ℚ) / (sjDen ⟨3, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 5589306592896199644402914513325085208566958944186628526424719360000000000000000 4294967296 4294967296
      (fun i j : Fin 2 => matAt 3 sjMat1 (sIdx_3 i) (sIdx_3 j))
      (fun i j : Fin 2 => (sLZ_3_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => sDZ_3_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨3, by omega⟩) 4294967296 4294967296
      (fun i j : Fin 2 => sjNum ⟨3, by omega⟩ (sIdx_3 i) (sIdx_3 j))
      (fun i j : Fin 2 => (sLZ_3_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => sDZ_3_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨3, by omega⟩ = 5589306592896199644402914513325085208566958944186628526424719360000000000000000 := rfl; have h2 : sjNum ⟨3, by omega⟩ = matAt 3 sjMat1 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_3 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 2).any (fun i => sIdx_3 i == r)) ||
         !((List.finRange 2).any (fun i => sIdx_3 i == c))
      then matAt 3 sjMat1 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 2).any (fun i => sIdx_3 i == r)) ||
         !((List.finRange 2).any (fun i => sIdx_3 i == c))
      then sjNum ⟨3, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨3, by omega⟩ = matAt 3 sjMat1 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_3 ∨ c ∉ Set.range sIdx_3) →
      (((sjNum ⟨3, by omega⟩ r c : ℚ) / (sjDen ⟨3, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 2).any (fun i => sIdx_3 i == r)) ||
        !((List.finRange 2).any (fun i => sIdx_3 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_3 hinj _ hsupp hsub

def sIdx_13 : Fin 7 → Fin 34 := fun i => ([⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_13_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0]
def sLZ_13_r1 : List ℤ := [-4932010242, 17179869184, 0, 0, 0, 0, 0]
def sLZ_13_r2 : List ℤ := [18412091839, -7951492514, 17179869184, 0, 0, 0, 0]
def sLZ_13_r3 : List ℤ := [-399721533, 26219245650, -7690668358, 17179869184, 0, 0, 0]
def sLZ_13_r4 : List ℤ := [2784541042, 4051374526, -14973094255, 3619775579, 17179869184, 0, 0]
def sLZ_13_r5 : List ℤ := [-20851861796, 10011148602, -12856228560, 4308768651, 6452191321, 17179869184, 0]
def sLZ_13_r6 : List ℤ := [-28111351106, 14888101521, 6622491889, 4314099934, -13531429016, 3908280133, 17179869184]
def sLZ_13_arr : List (List ℤ) := [sLZ_13_r0, sLZ_13_r1, sLZ_13_r2, sLZ_13_r3, sLZ_13_r4, sLZ_13_r5, sLZ_13_r6]
def sDZ_13_arr : List ℤ := [404350, 1687168, 1373015, 226015, 148476, 108862, 204819]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_13 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨13, by omega⟩ r c : ℚ) / (sjDen ⟨13, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 835043305040532859055928911892283279225333165981339436357172974075104378124020421398364160000000000000000000000 17179869184 17179869184
      (fun i j : Fin 7 => matAt 13 sjMat6 (sIdx_13 i) (sIdx_13 j))
      (fun i j : Fin 7 => (sLZ_13_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => sDZ_13_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨13, by omega⟩) 17179869184 17179869184
      (fun i j : Fin 7 => sjNum ⟨13, by omega⟩ (sIdx_13 i) (sIdx_13 j))
      (fun i j : Fin 7 => (sLZ_13_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => sDZ_13_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨13, by omega⟩ = 835043305040532859055928911892283279225333165981339436357172974075104378124020421398364160000000000000000000000 := rfl; have h2 : sjNum ⟨13, by omega⟩ = matAt 13 sjMat6 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_13 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 7).any (fun i => sIdx_13 i == r)) ||
         !((List.finRange 7).any (fun i => sIdx_13 i == c))
      then matAt 13 sjMat6 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 7).any (fun i => sIdx_13 i == r)) ||
         !((List.finRange 7).any (fun i => sIdx_13 i == c))
      then sjNum ⟨13, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨13, by omega⟩ = matAt 13 sjMat6 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_13 ∨ c ∉ Set.range sIdx_13) →
      (((sjNum ⟨13, by omega⟩ r c : ℚ) / (sjDen ⟨13, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 7).any (fun i => sIdx_13 i == r)) ||
        !((List.finRange 7).any (fun i => sIdx_13 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_13 hinj _ hsupp hsub

def sIdx_23 : Fin 12 → Fin 34 := fun i => ([⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_23_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_23_r1 : List ℤ := [-4663342839, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_23_r2 : List ℤ := [2793500085, 12233740217, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_23_r3 : List ℤ := [-13240690052, 26566477674, 34243221761, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_23_r4 : List ℤ := [-619019367, -2322227507, 3729857633, 2335276689, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def sLZ_23_r5 : List ℤ := [1211661698, -5895229137, 8739243078, 3963563626, 4389050665, 17179869184, 0, 0, 0, 0, 0, 0]
def sLZ_23_r6 : List ℤ := [-3363251968, 1595461836, -33827467604, -10885063280, -10897662319, -31683409104, 17179869184, 0, 0, 0, 0, 0]
def sLZ_23_r7 : List ℤ := [-3159448258, -4307805864, 47335681113, 19384099934, 14473209608, 51700694518, -14742263914, 17179869184, 0, 0, 0, 0]
def sLZ_23_r8 : List ℤ := [6211813525, -3377971357, -10963009379, -6155135679, -2609532374, -7450672569, 2629813260, -2601981150, 17179869184, 0, 0, 0]
def sLZ_23_r9 : List ℤ := [14428299623, -172124095, -16934920765, -13027447480, -5199664051, -20022545378, 3934243764, -8486851566, 4142023756, 17179869184, 0, 0]
def sLZ_23_r10 : List ℤ := [1386900647, 4522717359, 7752637537, 1094671660, 1719498928, -145751645, -2938021105, -2516571864, -272251971, 926362657, 17179869184, 0]
def sLZ_23_r11 : List ℤ := [7534734990, 3792199405, -9353873841, -8088752295, -5450852207, -13713650963, 5045848801, -2736705643, 2688766546, 2257647260, -2286498940, 17179869184]
def sLZ_23_arr : List (List ℤ) := [sLZ_23_r0, sLZ_23_r1, sLZ_23_r2, sLZ_23_r3, sLZ_23_r4, sLZ_23_r5, sLZ_23_r6, sLZ_23_r7, sLZ_23_r8, sLZ_23_r9, sLZ_23_r10, sLZ_23_r11]
def sDZ_23_arr : List ℤ := [6454500, 4341314, 364190, 706185, 272955, 206937, 186819, 250011, 141988, 276764, 73759, 84452]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_23 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨23, by omega⟩ r c : ℚ) / (sjDen ⟨23, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 778012858024248473790319783277573794168710562790610581329554932739804341686846964590623218161043871146071441221730959360000000000000000000000 17179869184 17179869184
      (fun i j : Fin 12 => matAt 23 sjMat11 (sIdx_23 i) (sIdx_23 j))
      (fun i j : Fin 12 => (sLZ_23_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => sDZ_23_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨23, by omega⟩) 17179869184 17179869184
      (fun i j : Fin 12 => sjNum ⟨23, by omega⟩ (sIdx_23 i) (sIdx_23 j))
      (fun i j : Fin 12 => (sLZ_23_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => sDZ_23_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨23, by omega⟩ = 778012858024248473790319783277573794168710562790610581329554932739804341686846964590623218161043871146071441221730959360000000000000000000000 := rfl; have h2 : sjNum ⟨23, by omega⟩ = matAt 23 sjMat11 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_23 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 12).any (fun i => sIdx_23 i == r)) ||
         !((List.finRange 12).any (fun i => sIdx_23 i == c))
      then matAt 23 sjMat11 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 12).any (fun i => sIdx_23 i == r)) ||
         !((List.finRange 12).any (fun i => sIdx_23 i == c))
      then sjNum ⟨23, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨23, by omega⟩ = matAt 23 sjMat11 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_23 ∨ c ∉ Set.range sIdx_23) →
      (((sjNum ⟨23, by omega⟩ r c : ℚ) / (sjDen ⟨23, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 12).any (fun i => sIdx_23 i == r)) ||
        !((List.finRange 12).any (fun i => sIdx_23 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_23 hinj _ hsupp hsub

def sIdx_33 : Fin 17 → Fin 34 := fun i => ([⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_33_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_33_r1 : List ℤ := [-22405047537, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_33_r2 : List ℤ := [-9896996355, -2395249874, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_33_r3 : List ℤ := [3329791909, -8673383024, -5833770598, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_33_r4 : List ℤ := [8205699609, -545810292, -4991313159, 5400016290, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_33_r5 : List ℤ := [6030416113, 8569103902, 2812725346, -16025381263, -4094701528, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_33_r6 : List ℤ := [-7453255847, 5457482306, 165119256, -3252328971, -7697124647, 6225802338, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_33_r7 : List ℤ := [-14748327043, 5448801370, 5565316923, -12641561490, -17541915546, 10693271015, 21100290937, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_33_r8 : List ℤ := [-12017588256, 1461773613, 3993511697, -14531256132, -33116565980, 20151870938, 40392591035, 11366389650, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_33_r9 : List ℤ := [-3675840626, -2396864491, 2656575843, -15621609326, -12075343387, 5160166275, 2662586027, 7869774505, 7568013485, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def sLZ_33_r10 : List ℤ := [3709286075, 194152982, 877604330, 1495903294, -2800757338, 3971039494, 6819812975, -463125116, 385553425, -4789504180, 17179869184, 0, 0, 0, 0, 0, 0]
def sLZ_33_r11 : List ℤ := [2980527755, 10413091187, -6318230856, 50577204176, 9435950623, 3622855139, 40684918061, -19410345266, -15814827730, -57319914443, 6829852617, 17179869184, 0, 0, 0, 0, 0]
def sLZ_33_r12 : List ℤ := [3870090375, -1270078145, 3223334824, 9576446822, 7682341313, -3882316867, -4266287367, -4580037607, -4296004748, -9428643069, 1240190973, 1407056323, 17179869184, 0, 0, 0, 0]
def sLZ_33_r13 : List ℤ := [850164740, 532279815, 12896391164, -30554708522, 25853062492, -18138880577, -66242019822, 754214070, -4719006465, 29900177851, -6425177231, -8405488380, 3328207521, 17179869184, 0, 0, 0]
def sLZ_33_r14 : List ℤ := [-7896306401, -3755881111, 1297763539, -1773930904, 3551863466, -8465120183, -12745472359, 2086085210, 629251075, 9938348465, -2459822779, -2281187767, -848358186, 2068177203, 17179869184, 0, 0]
def sLZ_33_r15 : List ℤ := [18099060087, 8787762369, -9254247914, -11185846414, 10124708486, 4223675016, -14126374721, -3860791414, -3962269068, 1953542556, -756318536, -1409772808, -5773793255, 1219015468, -11677102404, 17179869184, 0]
def sLZ_33_r16 : List ℤ := [-4219476029, 4875158166, 6488810144, 2474026246, 2239488218, 1145973667, 3963092610, -3411772449, -3808016083, -9554843345, 1039197491, 1490584881, 4709866461, 1041735902, -1429015588, -2576331178, 17179869184]
def sLZ_33_arr : List (List ℤ) := [sLZ_33_r0, sLZ_33_r1, sLZ_33_r2, sLZ_33_r3, sLZ_33_r4, sLZ_33_r5, sLZ_33_r6, sLZ_33_r7, sLZ_33_r8, sLZ_33_r9, sLZ_33_r10, sLZ_33_r11, sLZ_33_r12, sLZ_33_r13, sLZ_33_r14, sLZ_33_r15, sLZ_33_r16]
def sDZ_33_arr : List ℤ := [10069379, 5247637, 17385768, 1376600, 475988, 260631, 168219, 504712, 657412, 235779, 197517, 976869, 77832, 502452, 49059, 174109, 90264]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_33 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨33, by omega⟩ r c : ℚ) / (sjDen ⟨33, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 196511825243965876821101886108849473651342344201662024271018932955394501763603549946064140400936975805008738079772892937940069564258839429120000000000000000000000 17179869184 17179869184
      (fun i j : Fin 17 => matAt 33 sjMat16 (sIdx_33 i) (sIdx_33 j))
      (fun i j : Fin 17 => (sLZ_33_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => sDZ_33_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨33, by omega⟩) 17179869184 17179869184
      (fun i j : Fin 17 => sjNum ⟨33, by omega⟩ (sIdx_33 i) (sIdx_33 j))
      (fun i j : Fin 17 => (sLZ_33_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => sDZ_33_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨33, by omega⟩ = 196511825243965876821101886108849473651342344201662024271018932955394501763603549946064140400936975805008738079772892937940069564258839429120000000000000000000000 := rfl; have h2 : sjNum ⟨33, by omega⟩ = matAt 33 sjMat16 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_33 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 17).any (fun i => sIdx_33 i == r)) ||
         !((List.finRange 17).any (fun i => sIdx_33 i == c))
      then matAt 33 sjMat16 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 17).any (fun i => sIdx_33 i == r)) ||
         !((List.finRange 17).any (fun i => sIdx_33 i == c))
      then sjNum ⟨33, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨33, by omega⟩ = matAt 33 sjMat16 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_33 ∨ c ∉ Set.range sIdx_33) →
      (((sjNum ⟨33, by omega⟩ r c : ℚ) / (sjDen ⟨33, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 17).any (fun i => sIdx_33 i == r)) ||
        !((List.finRange 17).any (fun i => sIdx_33 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_33 hinj _ hsupp hsub

def sIdx_43 : Fin 15 → Fin 34 := fun i => ([⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_43_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_43_r1 : List ℤ := [-843091209, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_43_r2 : List ℤ := [-7390975757, -14911720434, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_43_r3 : List ℤ := [158987565, -2327825547, -1577891530, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_43_r4 : List ℤ := [2631838731, 8084522322, -2703844011, -326909657, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_43_r5 : List ℤ := [5991867012, -4395752932, -8020311509, 9847768571, -3880463178, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_43_r6 : List ℤ := [3073740361, -18617757704, 1174322569, -2586708266, 23360025058, 1539328553, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_43_r7 : List ℤ := [-4403566425, -9252122819, -3231265399, 6806673603, -12609658669, 5784861248, -1408573841, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def sLZ_43_r8 : List ℤ := [-13639973976, 656597023, -8095418804, 17820913838, 11202810129, 4926983468, 1382358575, -958785079, 8589934592, 0, 0, 0, 0, 0, 0]
def sLZ_43_r9 : List ℤ := [1716296623, -4632447545, -3605597078, 8263430021, -17945903057, 5004124184, -3734297369, 3587948470, -598750087, 8589934592, 0, 0, 0, 0, 0]
def sLZ_43_r10 : List ℤ := [-7236424182, 8174479745, -6236810441, 8739975738, 5213649162, 2254968058, 22184532, -551312275, 4333806312, -1086760210, 8589934592, 0, 0, 0, 0]
def sLZ_43_r11 : List ℤ := [1251125521, 2974582535, 7540891689, -16804508056, 9321733437, -6587151140, 2724145069, -1335934413, -3350644055, -5998092658, -621442646, 8589934592, 0, 0, 0]
def sLZ_43_r12 : List ℤ := [3121560424, -389123946, 6854491259, -9968142975, -1263302093, -4702333535, -283708298, -1206966961, -2961531355, -1188563435, -1386104751, 1366390962, 8589934592, 0, 0]
def sLZ_43_r13 : List ℤ := [-5709145702, 3509844887, 5467258302, -2834290772, -6625283986, -3953884059, -2877434224, -1099877340, -8010390, 120653868, -374270397, -350880485, 1845169351, 8589934592, 0]
def sLZ_43_r14 : List ℤ := [3299895776, 8405000000, -1807472778, -4276063335, -4145245047, -324999860, -911116378, 1200262524, -1870495386, -744040181, 682977671, 2932859778, -962659674, -1544941787, 8589934592]
def sLZ_43_arr : List (List ℤ) := [sLZ_43_r0, sLZ_43_r1, sLZ_43_r2, sLZ_43_r3, sLZ_43_r4, sLZ_43_r5, sLZ_43_r6, sLZ_43_r7, sLZ_43_r8, sLZ_43_r9, sLZ_43_r10, sLZ_43_r11, sLZ_43_r12, sLZ_43_r13, sLZ_43_r14]
def sDZ_43_arr : List ℤ := [3766301, 2760088, 1953740, 302656, 824692, 891279, 4188613, 512975, 1742973, 173674, 211659, 115740, 146669, 130479, 300675]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_43 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨43, by omega⟩ r c : ℚ) / (sjDen ⟨43, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 68094331414584357627127308978909691905641406994236783018274693862762803938558056985627020631347693725602163578592071603065978880000000000000000000000 8589934592 8589934592
      (fun i j : Fin 15 => matAt 43 sjMat21 (sIdx_43 i) (sIdx_43 j))
      (fun i j : Fin 15 => (sLZ_43_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => sDZ_43_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨43, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 15 => sjNum ⟨43, by omega⟩ (sIdx_43 i) (sIdx_43 j))
      (fun i j : Fin 15 => (sLZ_43_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => sDZ_43_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨43, by omega⟩ = 68094331414584357627127308978909691905641406994236783018274693862762803938558056985627020631347693725602163578592071603065978880000000000000000000000 := rfl; have h2 : sjNum ⟨43, by omega⟩ = matAt 43 sjMat21 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_43 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 15).any (fun i => sIdx_43 i == r)) ||
         !((List.finRange 15).any (fun i => sIdx_43 i == c))
      then matAt 43 sjMat21 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 15).any (fun i => sIdx_43 i == r)) ||
         !((List.finRange 15).any (fun i => sIdx_43 i == c))
      then sjNum ⟨43, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨43, by omega⟩ = matAt 43 sjMat21 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_43 ∨ c ∉ Set.range sIdx_43) →
      (((sjNum ⟨43, by omega⟩ r c : ℚ) / (sjDen ⟨43, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 15).any (fun i => sIdx_43 i == r)) ||
        !((List.finRange 15).any (fun i => sIdx_43 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_43 hinj _ hsupp hsub

def sIdx_53 : Fin 12 → Fin 34 := fun i => ([⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_53_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_53_r1 : List ℤ := [-457807975, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_53_r2 : List ℤ := [-6721657206, -9140050664, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_53_r3 : List ℤ := [2264624581, 720526675, -11026859599, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_53_r4 : List ℤ := [-2430408570, 5329505112, -3004675479, 613647065, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def sLZ_53_r5 : List ℤ := [-7454210171, -12739911544, 5610525306, 1073701268, -6375314449, 8589934592, 0, 0, 0, 0, 0, 0]
def sLZ_53_r6 : List ℤ := [-9945808378, 12415139684, -8938507684, 3291522464, 15529388963, -499571173, 8589934592, 0, 0, 0, 0, 0]
def sLZ_53_r7 : List ℤ := [86875246, -4913571163, 474269183, 1331607008, -3625326903, 2213758971, -338028025, 8589934592, 0, 0, 0, 0]
def sLZ_53_r8 : List ℤ := [2533364418, 6091031855, 837387986, -2965699396, 2894842937, -3956911892, -298086701, -837985541, 8589934592, 0, 0, 0]
def sLZ_53_r9 : List ℤ := [-1105038873, -6324401304, 109671062, 2206417100, -3958805915, 3369213473, -127485640, 762990720, -1848712563, 8589934592, 0, 0]
def sLZ_53_r10 : List ℤ := [-1285554386, 3339493744, -4360446312, 2162512147, 3852613875, -94307364, 1058555819, 239112970, -1099162919, 1146049852, 8589934592, 0]
def sLZ_53_r11 : List ℤ := [-3209907082, -782464590, -2166958869, 2183038690, 1472160757, 1959975568, 895717313, 346252914, -1323273553, 1563395850, 404423181, 8589934592]
def sLZ_53_arr : List (List ℤ) := [sLZ_53_r0, sLZ_53_r1, sLZ_53_r2, sLZ_53_r3, sLZ_53_r4, sLZ_53_r5, sLZ_53_r6, sLZ_53_r7, sLZ_53_r8, sLZ_53_r9, sLZ_53_r10, sLZ_53_r11]
def sDZ_53_arr : List ℤ := [7313654, 4304906, 1284390, 2615749, 132996, 291213, 597128, 229790, 146003, 59836, 282689, 152002]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_53 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨53, by omega⟩ r c : ℚ) / (sjDen ⟨53, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 153610033775635599893206427022370780457482557342641755632967850050431410826173991731274757462343345501646807367680000000000000000000000 8589934592 8589934592
      (fun i j : Fin 12 => matAt 53 sjMat26 (sIdx_53 i) (sIdx_53 j))
      (fun i j : Fin 12 => (sLZ_53_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => sDZ_53_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨53, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 12 => sjNum ⟨53, by omega⟩ (sIdx_53 i) (sIdx_53 j))
      (fun i j : Fin 12 => (sLZ_53_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => sDZ_53_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨53, by omega⟩ = 153610033775635599893206427022370780457482557342641755632967850050431410826173991731274757462343345501646807367680000000000000000000000 := rfl; have h2 : sjNum ⟨53, by omega⟩ = matAt 53 sjMat26 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_53 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 12).any (fun i => sIdx_53 i == r)) ||
         !((List.finRange 12).any (fun i => sIdx_53 i == c))
      then matAt 53 sjMat26 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 12).any (fun i => sIdx_53 i == r)) ||
         !((List.finRange 12).any (fun i => sIdx_53 i == c))
      then sjNum ⟨53, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨53, by omega⟩ = matAt 53 sjMat26 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_53 ∨ c ∉ Set.range sIdx_53) →
      (((sjNum ⟨53, by omega⟩ r c : ℚ) / (sjDen ⟨53, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 12).any (fun i => sIdx_53 i == r)) ||
        !((List.finRange 12).any (fun i => sIdx_53 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_53 hinj _ hsupp hsub

def sIdx_63 : Fin 10 → Fin 34 := fun i => ([⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_63_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_63_r1 : List ℤ := [-492745163, 4294967296, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_63_r2 : List ℤ := [-1556537995, -6068293345, 4294967296, 0, 0, 0, 0, 0, 0, 0]
def sLZ_63_r3 : List ℤ := [1835397794, 12973359280, -8031331633, 4294967296, 0, 0, 0, 0, 0, 0]
def sLZ_63_r4 : List ℤ := [-1771998303, -9875525358, 6196405468, -2754720304, 4294967296, 0, 0, 0, 0, 0]
def sLZ_63_r5 : List ℤ := [-2526648454, -6877497685, 4600715055, -1741186521, 1495873868, 4294967296, 0, 0, 0, 0]
def sLZ_63_r6 : List ℤ := [-599893572, 7196848078, -4097920995, 2266824755, -815769291, 1933261135, 4294967296, 0, 0, 0]
def sLZ_63_r7 : List ℤ := [-2125930491, -9897119171, 6287428721, -2712964266, 1804096561, 1641739583, -1226871683, 4294967296, 0, 0]
def sLZ_63_r8 : List ℤ := [1373449726, 11678640215, -7168296444, 3356936388, -1866091535, -283326526, 3723270555, -95261634, 4294967296, 0]
def sLZ_63_r9 : List ℤ := [862552017, -1846647918, 894859994, -678888655, 45453016, -1528476569, -2752363533, -50452944, 68808415, 4294967296]
def sLZ_63_arr : List (List ℤ) := [sLZ_63_r0, sLZ_63_r1, sLZ_63_r2, sLZ_63_r3, sLZ_63_r4, sLZ_63_r5, sLZ_63_r6, sLZ_63_r7, sLZ_63_r8, sLZ_63_r9]
def sDZ_63_arr : List ℤ := [19321872, 232479, 435049, 191909, 34929, 27738, 16211, 143942, 153110, 107865]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_63 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨63, by omega⟩ r c : ℚ) / (sjDen ⟨63, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 39096444396661809453654125902080779423181709372386246375476710768313582740253170051836652083699565789309674769612800000000000000000000 4294967296 4294967296
      (fun i j : Fin 10 => matAt 63 sjMat31 (sIdx_63 i) (sIdx_63 j))
      (fun i j : Fin 10 => (sLZ_63_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => sDZ_63_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨63, by omega⟩) 4294967296 4294967296
      (fun i j : Fin 10 => sjNum ⟨63, by omega⟩ (sIdx_63 i) (sIdx_63 j))
      (fun i j : Fin 10 => (sLZ_63_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => sDZ_63_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨63, by omega⟩ = 39096444396661809453654125902080779423181709372386246375476710768313582740253170051836652083699565789309674769612800000000000000000000 := rfl; have h2 : sjNum ⟨63, by omega⟩ = matAt 63 sjMat31 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_63 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 10).any (fun i => sIdx_63 i == r)) ||
         !((List.finRange 10).any (fun i => sIdx_63 i == c))
      then matAt 63 sjMat31 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 10).any (fun i => sIdx_63 i == r)) ||
         !((List.finRange 10).any (fun i => sIdx_63 i == c))
      then sjNum ⟨63, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨63, by omega⟩ = matAt 63 sjMat31 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_63 ∨ c ∉ Set.range sIdx_63) →
      (((sjNum ⟨63, by omega⟩ r c : ℚ) / (sjDen ⟨63, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 10).any (fun i => sIdx_63 i == r)) ||
        !((List.finRange 10).any (fun i => sIdx_63 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_63 hinj _ hsupp hsub

def sIdx_73 : Fin 7 → Fin 34 := fun i => ([⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_73_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0, 0]
def sLZ_73_r1 : List ℤ := [-5235660512, 4294967296, 0, 0, 0, 0, 0]
def sLZ_73_r2 : List ℤ := [6907441634, -3541451921, 4294967296, 0, 0, 0, 0]
def sLZ_73_r3 : List ℤ := [-6141110024, 3148564258, -2586538827, 4294967296, 0, 0, 0]
def sLZ_73_r4 : List ℤ := [-6950387032, 3563486387, -2927455497, 2144481258, 4294967296, 0, 0]
def sLZ_73_r5 : List ℤ := [-4242379823, 2175090745, -1786860883, 1308975311, 1025038141, 4294967296, 0]
def sLZ_73_r6 : List ℤ := [286541361, -146892336, 120726253, -88343666, -69270793, -25306599, 4294967296]
def sLZ_73_arr : List (List ℤ) := [sLZ_73_r0, sLZ_73_r1, sLZ_73_r2, sLZ_73_r3, sLZ_73_r4, sLZ_73_r5, sLZ_73_r6]
def sDZ_73_arr : List ℤ := [356345, 429173, 258470, 101202, 81747, 83180, 80569]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_73 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨73, by omega⟩ r c : ℚ) / (sjDen ⟨73, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 71233974435960789269553224219506624530715136344451902699756093053845012989058622253479189812441933414400000000000000000000 4294967296 4294967296
      (fun i j : Fin 7 => matAt 73 sjMat36 (sIdx_73 i) (sIdx_73 j))
      (fun i j : Fin 7 => (sLZ_73_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => sDZ_73_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨73, by omega⟩) 4294967296 4294967296
      (fun i j : Fin 7 => sjNum ⟨73, by omega⟩ (sIdx_73 i) (sIdx_73 j))
      (fun i j : Fin 7 => (sLZ_73_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => sDZ_73_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨73, by omega⟩ = 71233974435960789269553224219506624530715136344451902699756093053845012989058622253479189812441933414400000000000000000000 := rfl; have h2 : sjNum ⟨73, by omega⟩ = matAt 73 sjMat36 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_73 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 7).any (fun i => sIdx_73 i == r)) ||
         !((List.finRange 7).any (fun i => sIdx_73 i == c))
      then matAt 73 sjMat36 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 7).any (fun i => sIdx_73 i == r)) ||
         !((List.finRange 7).any (fun i => sIdx_73 i == c))
      then sjNum ⟨73, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨73, by omega⟩ = matAt 73 sjMat36 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_73 ∨ c ∉ Set.range sIdx_73) →
      (((sjNum ⟨73, by omega⟩ r c : ℚ) / (sjDen ⟨73, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 7).any (fun i => sIdx_73 i == r)) ||
        !((List.finRange 7).any (fun i => sIdx_73 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_73 hinj _ hsupp hsub

def sIdx_83 : Fin 5 → Fin 34 := fun i => ([⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_83_r0 : List ℤ := [2147483648, 0, 0, 0, 0]
def sLZ_83_r1 : List ℤ := [-1196372422, 2147483648, 0, 0, 0]
def sLZ_83_r2 : List ℤ := [1105189669, -209052851, 2147483648, 0, 0]
def sLZ_83_r3 : List ℤ := [-1943829954, 367664255, -959184425, 2147483648, 0]
def sLZ_83_r4 : List ℤ := [-790181451, 149468208, -389887016, 358988266, 2147483648]
def sLZ_83_arr : List (List ℤ) := [sLZ_83_r0, sLZ_83_r1, sLZ_83_r2, sLZ_83_r3, sLZ_83_r4]
def sDZ_83_arr : List ℤ := [6279109, 97031, 30739, 43806, 30825]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_83 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨83, by omega⟩ r c : ℚ) / (sjDen ⟨83, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 8528001033297725830262545899408031929032749047260881170358270664970621094823337454541635584000000000000000000 2147483648 2147483648
      (fun i j : Fin 5 => matAt 83 sjMat41 (sIdx_83 i) (sIdx_83 j))
      (fun i j : Fin 5 => (sLZ_83_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => sDZ_83_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨83, by omega⟩) 2147483648 2147483648
      (fun i j : Fin 5 => sjNum ⟨83, by omega⟩ (sIdx_83 i) (sIdx_83 j))
      (fun i j : Fin 5 => (sLZ_83_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => sDZ_83_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨83, by omega⟩ = 8528001033297725830262545899408031929032749047260881170358270664970621094823337454541635584000000000000000000 := rfl; have h2 : sjNum ⟨83, by omega⟩ = matAt 83 sjMat41 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_83 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 5).any (fun i => sIdx_83 i == r)) ||
         !((List.finRange 5).any (fun i => sIdx_83 i == c))
      then matAt 83 sjMat41 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 5).any (fun i => sIdx_83 i == r)) ||
         !((List.finRange 5).any (fun i => sIdx_83 i == c))
      then sjNum ⟨83, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨83, by omega⟩ = matAt 83 sjMat41 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_83 ∨ c ∉ Set.range sIdx_83) →
      (((sjNum ⟨83, by omega⟩ r c : ℚ) / (sjDen ⟨83, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 5).any (fun i => sIdx_83 i == r)) ||
        !((List.finRange 5).any (fun i => sIdx_83 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_83 hinj _ hsupp hsub

def sIdx_93 : Fin 2 → Fin 34 := fun i => ([⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_93_r0 : List ℤ := [1073741824, 0]
def sLZ_93_r1 : List ℤ := [157876, 1073741824]
def sLZ_93_arr : List (List ℤ) := [sLZ_93_r0, sLZ_93_r1]
def sDZ_93_arr : List ℤ := [19375, 29326]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_93 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨93, by omega⟩ r c : ℚ) / (sjDen ⟨93, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 163362301408870386073360592193022629898183916934248731412436868820631552000000000000000000 1073741824 1073741824
      (fun i j : Fin 2 => matAt 93 sjMat46 (sIdx_93 i) (sIdx_93 j))
      (fun i j : Fin 2 => (sLZ_93_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => sDZ_93_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨93, by omega⟩) 1073741824 1073741824
      (fun i j : Fin 2 => sjNum ⟨93, by omega⟩ (sIdx_93 i) (sIdx_93 j))
      (fun i j : Fin 2 => (sLZ_93_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => sDZ_93_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨93, by omega⟩ = 163362301408870386073360592193022629898183916934248731412436868820631552000000000000000000 := rfl; have h2 : sjNum ⟨93, by omega⟩ = matAt 93 sjMat46 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_93 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 2).any (fun i => sIdx_93 i == r)) ||
         !((List.finRange 2).any (fun i => sIdx_93 i == c))
      then matAt 93 sjMat46 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 2).any (fun i => sIdx_93 i == r)) ||
         !((List.finRange 2).any (fun i => sIdx_93 i == c))
      then sjNum ⟨93, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨93, by omega⟩ = matAt 93 sjMat46 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_93 ∨ c ∉ Set.range sIdx_93) →
      (((sjNum ⟨93, by omega⟩ r c : ℚ) / (sjDen ⟨93, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 2).any (fun i => sIdx_93 i == r)) ||
        !((List.finRange 2).any (fun i => sIdx_93 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_93 hinj _ hsupp hsub

end PIQEC.Lower.N33
