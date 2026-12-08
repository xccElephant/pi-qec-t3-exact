import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

def sIdx_4 : Fin 2 → Fin 35 := fun i => ([⟨16, by omega⟩, ⟨18, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_4_r0 : List ℤ := [137438953472, 0]
def sLZ_4_r1 : List ℤ := [32895589, 137438953472]
def sLZ_4_arr : List (List ℤ) := [sLZ_4_r0, sLZ_4_r1]
def sDZ_4_arr : List ℤ := [23533, 39249]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_4 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨4, by omega⟩ r c : ℚ) / (sjDen ⟨4, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 106002710590787870387566783302602560963515192606827250356388322344960000000000000000000 137438953472 137438953472
      (fun i j : Fin 2 => matAt 4 sjMat2 (sIdx_4 i) (sIdx_4 j))
      (fun i j : Fin 2 => (sLZ_4_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => sDZ_4_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨4, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 2 => sjNum ⟨4, by omega⟩ (sIdx_4 i) (sIdx_4 j))
      (fun i j : Fin 2 => (sLZ_4_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => sDZ_4_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨4, by omega⟩ = 106002710590787870387566783302602560963515192606827250356388322344960000000000000000000 := rfl; have h2 : sjNum ⟨4, by omega⟩ = matAt 4 sjMat2 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_4 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 2).any (fun i => sIdx_4 i == r)) ||
         !((List.finRange 2).any (fun i => sIdx_4 i == c))
      then matAt 4 sjMat2 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 2).any (fun i => sIdx_4 i == r)) ||
         !((List.finRange 2).any (fun i => sIdx_4 i == c))
      then sjNum ⟨4, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨4, by omega⟩ = matAt 4 sjMat2 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_4 ∨ c ∉ Set.range sIdx_4) →
      (((sjNum ⟨4, by omega⟩ r c : ℚ) / (sjDen ⟨4, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 2).any (fun i => sIdx_4 i == r)) ||
        !((List.finRange 2).any (fun i => sIdx_4 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_4 hinj _ hsupp hsub

def sIdx_14 : Fin 8 → Fin 35 := fun i => ([⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_14_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0]
def sLZ_14_r1 : List ℤ := [-88691829201, 137438953472, 0, 0, 0, 0, 0, 0]
def sLZ_14_r2 : List ℤ := [67752927952, -159764942476, 137438953472, 0, 0, 0, 0, 0]
def sLZ_14_r3 : List ℤ := [-17761830162, -178753910684, 86935691539, 137438953472, 0, 0, 0, 0]
def sLZ_14_r4 : List ℤ := [102902697853, 28146470645, -22111182649, -51851045901, 137438953472, 0, 0, 0]
def sLZ_14_r5 : List ℤ := [-111460285136, 24760638829, -2448078496, 27384174053, -67005151262, 137438953472, 0, 0]
def sLZ_14_r6 : List ℤ := [-150169958879, 1991301157, 11679964875, 53210883710, -95078108349, 50208302247, 137438953472, 0]
def sLZ_14_r7 : List ℤ := [-14982572463, 72603784458, -33445324501, -32444452335, 1278659944, 6774677337, 956359969, 137438953472]
def sLZ_14_arr : List (List ℤ) := [sLZ_14_r0, sLZ_14_r1, sLZ_14_r2, sLZ_14_r3, sLZ_14_r4, sLZ_14_r5, sLZ_14_r6, sLZ_14_r7]
def sDZ_14_arr : List ℤ := [9204637, 9963276, 175016, 125745, 47387, 46567, 119606, 38048]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_14 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨14, by omega⟩ r c : ℚ) / (sjDen ⟨14, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 35149045074538139159924878516899576249053357309837918401494232147420862269230011311841871199060623360000000000000000000000 137438953472 137438953472
      (fun i j : Fin 8 => matAt 14 sjMat7 (sIdx_14 i) (sIdx_14 j))
      (fun i j : Fin 8 => (sLZ_14_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => sDZ_14_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨14, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 8 => sjNum ⟨14, by omega⟩ (sIdx_14 i) (sIdx_14 j))
      (fun i j : Fin 8 => (sLZ_14_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => sDZ_14_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨14, by omega⟩ = 35149045074538139159924878516899576249053357309837918401494232147420862269230011311841871199060623360000000000000000000000 := rfl; have h2 : sjNum ⟨14, by omega⟩ = matAt 14 sjMat7 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_14 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 8).any (fun i => sIdx_14 i == r)) ||
         !((List.finRange 8).any (fun i => sIdx_14 i == c))
      then matAt 14 sjMat7 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 8).any (fun i => sIdx_14 i == r)) ||
         !((List.finRange 8).any (fun i => sIdx_14 i == c))
      then sjNum ⟨14, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨14, by omega⟩ = matAt 14 sjMat7 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_14 ∨ c ∉ Set.range sIdx_14) →
      (((sjNum ⟨14, by omega⟩ r c : ℚ) / (sjDen ⟨14, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 8).any (fun i => sIdx_14 i == r)) ||
        !((List.finRange 8).any (fun i => sIdx_14 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_14 hinj _ hsupp hsub

def sIdx_24 : Fin 12 → Fin 35 := fun i => ([⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_24_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_24_r1 : List ℤ := [341099763, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_24_r2 : List ℤ := [221441493522, 13091538213, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_24_r3 : List ℤ := [-67161506038, 811426900340, 7722822845, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_24_r4 : List ℤ := [20935248231, 95731066811, 14780794035, 15645248819, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def sLZ_24_r5 : List ℤ := [38740947036, 298092707883, 33309738120, 48964859240, 33144589093, 137438953472, 0, 0, 0, 0, 0, 0]
def sLZ_24_r6 : List ℤ := [42942720904, 142820183531, 27675166348, 23231028168, 19599131117, 13627020127, 137438953472, 0, 0, 0, 0, 0]
def sLZ_24_r7 : List ℤ := [107362988850, -23514339068, 50429522977, -4893890628, 14295218396, 7240202209, 35431925728, 137438953472, 0, 0, 0, 0]
def sLZ_24_r8 : List ℤ := [53071112902, 238301614961, 37239952675, 38947027642, 29761178317, 21118876951, 56145606539, 9232710707, 137438953472, 0, 0, 0]
def sLZ_24_r9 : List ℤ := [-69361035791, 240142609495, -21491305789, 40392861123, 11171153708, 11119061033, 11983074386, -17774332437, 4659103748, 137438953472, 0, 0]
def sLZ_24_r10 : List ℤ := [113689634827, -83709667277, 50503534124, -14920361442, 9831674658, 3569259351, 28444770313, 25834055708, 2222404008, -37399730610, 137438953472, 0]
def sLZ_24_r11 : List ℤ := [-26960834940, 414717696555, 7485140104, 68881161127, 33679461305, 26951073966, 54150068578, -10738477521, 11629703756, 54664009327, -4739603363, 137438953472]
def sLZ_24_arr : List (List ℤ) := [sLZ_24_r0, sLZ_24_r1, sLZ_24_r2, sLZ_24_r3, sLZ_24_r4, sLZ_24_r5, sLZ_24_r6, sLZ_24_r7, sLZ_24_r8, sLZ_24_r9, sLZ_24_r10, sLZ_24_r11]
def sDZ_24_arr : List ℤ := [3266266, 338422, 501130, 9656343, 43757, 156097, 29188, 96983, 182764, 50821, 166871, 21618]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_24 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨24, by omega⟩ r c : ℚ) / (sjDen ⟨24, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 88915755202771254147465118088865576476424064318926923580520563741691924764211081667499796361262156702408164711054966784000000000000000000000 137438953472 137438953472
      (fun i j : Fin 12 => matAt 24 sjMat12 (sIdx_24 i) (sIdx_24 j))
      (fun i j : Fin 12 => (sLZ_24_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => sDZ_24_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨24, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 12 => sjNum ⟨24, by omega⟩ (sIdx_24 i) (sIdx_24 j))
      (fun i j : Fin 12 => (sLZ_24_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => sDZ_24_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨24, by omega⟩ = 88915755202771254147465118088865576476424064318926923580520563741691924764211081667499796361262156702408164711054966784000000000000000000000 := rfl; have h2 : sjNum ⟨24, by omega⟩ = matAt 24 sjMat12 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_24 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 12).any (fun i => sIdx_24 i == r)) ||
         !((List.finRange 12).any (fun i => sIdx_24 i == c))
      then matAt 24 sjMat12 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 12).any (fun i => sIdx_24 i == r)) ||
         !((List.finRange 12).any (fun i => sIdx_24 i == c))
      then sjNum ⟨24, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨24, by omega⟩ = matAt 24 sjMat12 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_24 ∨ c ∉ Set.range sIdx_24) →
      (((sjNum ⟨24, by omega⟩ r c : ℚ) / (sjDen ⟨24, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 12).any (fun i => sIdx_24 i == r)) ||
        !((List.finRange 12).any (fun i => sIdx_24 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_24 hinj _ hsupp hsub

def sIdx_34 : Fin 18 → Fin 35 := fun i => ([⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_34_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_34_r1 : List ℤ := [4789200537, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_34_r2 : List ℤ := [44318718743, -399695555817, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_34_r3 : List ℤ := [-153734796785, -9429731614, -223822032118, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_34_r4 : List ℤ := [-65614826146, 209492903691, -150403630971, 87976172835, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_34_r5 : List ℤ := [24040414686, 159898488715, -30749326834, -82479242443, -72728730717, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_34_r6 : List ℤ := [127983298760, -355453523339, 205903590286, -22849004702, 43761322737, -178246790807, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_34_r7 : List ℤ := [-76867715093, -298984275766, 425139097852, -119558827991, 206603850261, -376058676412, 176395352225, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_34_r8 : List ℤ := [-9872548146, -197217441482, -376902265009, 130257941034, -625871289115, 787673170423, -367265787090, -395149355479, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_34_r9 : List ℤ := [-91666728240, 251933455831, 339762345197, -347709330473, 76365325291, -36485415180, -45880605725, 174725629544, -22995969549, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_34_r10 : List ℤ := [127690712571, 89798825645, -172407761748, -31248451217, -249802876277, 358230425652, -149976791195, -191326013224, 73912592137, -14899005567, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def sLZ_34_r11 : List ℤ := [50724498685, 96121512156, 318879960200, -109260452314, 480395586395, -624427886288, 306114358199, 297620471363, -184899754606, -7737262118, -64964052839, 274877906944, 0, 0, 0, 0, 0, 0]
def sLZ_34_r12 : List ℤ := [-84140536531, 208274589360, -141670630075, 11278023938, -74519718426, 170575308689, -119175721618, -41616754518, 26381718551, 40696811178, 10044640920, -13766449716, 274877906944, 0, 0, 0, 0, 0]
def sLZ_34_r13 : List ℤ := [-231777782942, 104088431291, -338302686313, 176121540969, -250313750868, 388765369448, -247548917805, -143319793637, 109261929235, 39682849748, -15346069852, -48696048085, 65185673671, 274877906944, 0, 0, 0, 0]
def sLZ_34_r14 : List ℤ := [-112225117162, -157908868653, 90945869503, 140184629397, 278202781738, -413385074539, 192756628125, 171182797576, -85014662284, -40919413266, -106740760545, 20366650241, -18621160804, 2670948801, 274877906944, 0, 0, 0]
def sLZ_34_r15 : List ℤ := [144728724076, 228361769737, 134232691600, -162304887175, 185573285268, -191696573360, 106495323590, 94374422056, -92281945755, 4426851722, 36190910112, 38112925791, -13294684657, -39095445891, -31632712117, 274877906944, 0, 0]
def sLZ_34_r16 : List ℤ := [-172471023455, -146576735701, -99102342672, 174456457713, -22561442034, -212114509, -24377955738, -738684587, 31142038775, -8347297420, -67274657876, -20310609792, 14076897447, 34080941297, 57815719470, -25449701811, 274877906944, 0]
def sLZ_34_r17 : List ℤ := [-30348134769, 8938890126, -18914804231, 5428449558, -28909000194, 43480618772, -29542799563, -9643083130, 13508543232, 12124981270, -3262481739, -6444963898, 8270213431, 7713389075, -1116594655, -4005761346, 11157920236, 274877906944]
def sLZ_34_arr : List (List ℤ) := [sLZ_34_r0, sLZ_34_r1, sLZ_34_r2, sLZ_34_r3, sLZ_34_r4, sLZ_34_r5, sLZ_34_r6, sLZ_34_r7, sLZ_34_r8, sLZ_34_r9, sLZ_34_r10, sLZ_34_r11, sLZ_34_r12, sLZ_34_r13, sLZ_34_r14, sLZ_34_r15, sLZ_34_r16, sLZ_34_r17]
def sDZ_34_arr : List ℤ := [39256583, 31276562, 7703686, 856819, 490346, 498631, 529011, 1589799, 2295813, 762321, 233233, 685957, 232380, 587120, 213105, 603928, 152392, 146908]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_34 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨34, by omega⟩ r c : ℚ) / (sjDen ⟨34, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 602037971211160209731049717105299226036544293965542468967624310388163387522250399582610680303122835304775916707628105666009610199109629937149686516285440000000000000000000000 274877906944 274877906944
      (fun i j : Fin 18 => matAt 34 sjMat17 (sIdx_34 i) (sIdx_34 j))
      (fun i j : Fin 18 => (sLZ_34_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 18 => sDZ_34_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨34, by omega⟩) 274877906944 274877906944
      (fun i j : Fin 18 => sjNum ⟨34, by omega⟩ (sIdx_34 i) (sIdx_34 j))
      (fun i j : Fin 18 => (sLZ_34_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 18 => sDZ_34_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨34, by omega⟩ = 602037971211160209731049717105299226036544293965542468967624310388163387522250399582610680303122835304775916707628105666009610199109629937149686516285440000000000000000000000 := rfl; have h2 : sjNum ⟨34, by omega⟩ = matAt 34 sjMat17 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_34 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 18).any (fun i => sIdx_34 i == r)) ||
         !((List.finRange 18).any (fun i => sIdx_34 i == c))
      then matAt 34 sjMat17 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 18).any (fun i => sIdx_34 i == r)) ||
         !((List.finRange 18).any (fun i => sIdx_34 i == c))
      then sjNum ⟨34, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨34, by omega⟩ = matAt 34 sjMat17 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_34 ∨ c ∉ Set.range sIdx_34) →
      (((sjNum ⟨34, by omega⟩ r c : ℚ) / (sjDen ⟨34, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 18).any (fun i => sIdx_34 i == r)) ||
        !((List.finRange 18).any (fun i => sIdx_34 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_34 hinj _ hsupp hsub

def sIdx_44 : Fin 15 → Fin 35 := fun i => ([⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_44_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_44_r1 : List ℤ := [-5209041546, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_44_r2 : List ℤ := [-75186132880, 1978738864, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_44_r3 : List ℤ := [195951981561, -5149100313, -67112202112, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_44_r4 : List ℤ := [131640864428, -3475162489, -45084551749, 37387073736, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_44_r5 : List ℤ := [19202741139, -519163813, -6589023648, 5463624792, 1642652890, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_44_r6 : List ℤ := [-147889296513, 3884613398, 50678429207, -41998346292, -12526428108, -5498881789, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_44_r7 : List ℤ := [-173518851297, 4553907757, 59400347477, -49262347213, -14692029794, -6422858725, 23847603462, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def sLZ_44_r8 : List ℤ := [-77750168137, 2040655396, 26637505647, -22082235989, -6584146653, -2900917653, 10701560347, 8431468494, 137438953472, 0, 0, 0, 0, 0, 0]
def sLZ_44_r9 : List ℤ := [29431544008, -780245120, -10114927686, 8357861343, 2492866759, 1123850257, -4060758285, -3182767303, -1478435729, 137438953472, 0, 0, 0, 0, 0]
def sLZ_44_r10 : List ℤ := [-15478078484, 408450293, 5315002512, -4406170782, -1319825458, -588179433, 2140754358, 1654085120, 780923240, -390631508, 137438953472, 0, 0, 0, 0]
def sLZ_44_r11 : List ℤ := [-10593006657, 262996377, 3614732812, -3009049140, -890753868, -370784594, 1450029932, 1158587234, 538339744, -247857430, 399525002, 137438953472, 0, 0, 0]
def sLZ_44_r12 : List ℤ := [1462815466, -38972294, -493878350, 408991648, 126903923, 54232276, -174203339, -150181057, -56582172, 29205081, -37086562, -11006309, 137438953472, 0, 0]
def sLZ_44_r13 : List ℤ := [34142330989, -910511182, -11697997864, 9697436317, 2909544570, 1327126119, -4657997314, -3680116572, -1701660410, 954682115, -1101746178, -239277022, 118701344, 137438953472, 0]
def sLZ_44_r14 : List ℤ := [165812865631, -4353505780, -56746058345, 47094380511, 14066650880, 6199555635, -22756135801, -17963643483, -8305072806, 4577328804, -5375009322, -1212153969, 415851812, 14105284429, 137438953472]
def sLZ_44_arr : List (List ℤ) := [sLZ_44_r0, sLZ_44_r1, sLZ_44_r2, sLZ_44_r3, sLZ_44_r4, sLZ_44_r5, sLZ_44_r6, sLZ_44_r7, sLZ_44_r8, sLZ_44_r9, sLZ_44_r10, sLZ_44_r11, sLZ_44_r12, sLZ_44_r13, sLZ_44_r14]
def sDZ_44_arr : List ℤ := [5962240, 103269, 114352, 292083, 391177, 119085, 247828, 314307, 262723, 174246, 78402, 237940, 99832, 65592, 349083]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_44 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨44, by omega⟩ r c : ℚ) / (sjDen ⟨44, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 4965472549998019935949630355323165452987014031679206814448386912876703426443522682733700514412819808459724236136362936877115097743360000000000000000000000 137438953472 137438953472
      (fun i j : Fin 15 => matAt 44 sjMat22 (sIdx_44 i) (sIdx_44 j))
      (fun i j : Fin 15 => (sLZ_44_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => sDZ_44_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨44, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 15 => sjNum ⟨44, by omega⟩ (sIdx_44 i) (sIdx_44 j))
      (fun i j : Fin 15 => (sLZ_44_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => sDZ_44_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨44, by omega⟩ = 4965472549998019935949630355323165452987014031679206814448386912876703426443522682733700514412819808459724236136362936877115097743360000000000000000000000 := rfl; have h2 : sjNum ⟨44, by omega⟩ = matAt 44 sjMat22 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_44 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 15).any (fun i => sIdx_44 i == r)) ||
         !((List.finRange 15).any (fun i => sIdx_44 i == c))
      then matAt 44 sjMat22 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 15).any (fun i => sIdx_44 i == r)) ||
         !((List.finRange 15).any (fun i => sIdx_44 i == c))
      then sjNum ⟨44, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨44, by omega⟩ = matAt 44 sjMat22 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_44 ∨ c ∉ Set.range sIdx_44) →
      (((sjNum ⟨44, by omega⟩ r c : ℚ) / (sjDen ⟨44, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 15).any (fun i => sIdx_44 i == r)) ||
        !((List.finRange 15).any (fun i => sIdx_44 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_44 hinj _ hsupp hsub

def sIdx_54 : Fin 13 → Fin 35 := fun i => ([⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_54_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_54_r1 : List ℤ := [-499745295, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_54_r2 : List ℤ := [1831683275, -11103397935, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_54_r3 : List ℤ := [-1438300575, 8667467930, -21554927072, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_54_r4 : List ℤ := [-745416593, 4554620356, -11304308425, 4400962234, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_54_r5 : List ℤ := [2400167775, -14506131689, 36038704528, -14044102044, -18554146018, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def sLZ_54_r6 : List ℤ := [752357839, -4585706804, 11380380816, -4432004331, -5863834139, 7980112775, 137438953472, 0, 0, 0, 0, 0, 0]
def sLZ_54_r7 : List ℤ := [1623167320, -9818671070, 24399517370, -9509994401, -12555252122, 17109711125, 22780908970, 137438953472, 0, 0, 0, 0, 0]
def sLZ_54_r8 : List ℤ := [3396215072, -20486326696, 50917220688, -19849599736, -26197055711, 35704933139, 47524330257, 65453133794, 137438953472, 0, 0, 0, 0]
def sLZ_54_r9 : List ℤ := [-3529937065, 21305816081, -52959072678, 20642870742, 27254181685, -37135510750, -49424760481, -68078368187, -22063620475, 137438953472, 0, 0, 0]
def sLZ_54_r10 : List ℤ := [-618849237, 3730174586, -9255256760, 3605913303, 4763226917, -6494599572, -8657794104, -11905787484, -3857066877, 4531784443, 137438953472, 0, 0]
def sLZ_54_r11 : List ℤ := [-2084144864, 12556335417, -31218540661, 12169301101, 16059749666, -21893283811, -29137473601, -40137721715, -13007995075, 15291584022, 3958083221, 137438953472, 0]
def sLZ_54_r12 : List ℤ := [-380967836, 2294277473, -5703635047, 2223797929, 2933739171, -4001263251, -5325397020, -7332505517, -2376885753, 2793016688, 723936009, 2445967463, 137438953472]
def sLZ_54_arr : List (List ℤ) := [sLZ_54_r0, sLZ_54_r1, sLZ_54_r2, sLZ_54_r3, sLZ_54_r4, sLZ_54_r5, sLZ_54_r6, sLZ_54_r7, sLZ_54_r8, sLZ_54_r9, sLZ_54_r10, sLZ_54_r11, sLZ_54_r12]
def sDZ_54_arr : List ℤ := [169076, 214924, 307930, 493437, 183876, 412340, 79801, 114712, 570042, 426603, 233730, 231206, 131013]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_54 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨54, by omega⟩ r c : ℚ) / (sjDen ⟨54, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 1334410998005909886983802003342520184434602230791781150972072672733616788475980082393628826977005834597060068276490846863360000000000000000000000 137438953472 137438953472
      (fun i j : Fin 13 => matAt 54 sjMat27 (sIdx_54 i) (sIdx_54 j))
      (fun i j : Fin 13 => (sLZ_54_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => sDZ_54_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨54, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 13 => sjNum ⟨54, by omega⟩ (sIdx_54 i) (sIdx_54 j))
      (fun i j : Fin 13 => (sLZ_54_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => sDZ_54_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨54, by omega⟩ = 1334410998005909886983802003342520184434602230791781150972072672733616788475980082393628826977005834597060068276490846863360000000000000000000000 := rfl; have h2 : sjNum ⟨54, by omega⟩ = matAt 54 sjMat27 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_54 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 13).any (fun i => sIdx_54 i == r)) ||
         !((List.finRange 13).any (fun i => sIdx_54 i == c))
      then matAt 54 sjMat27 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 13).any (fun i => sIdx_54 i == r)) ||
         !((List.finRange 13).any (fun i => sIdx_54 i == c))
      then sjNum ⟨54, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨54, by omega⟩ = matAt 54 sjMat27 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_54 ∨ c ∉ Set.range sIdx_54) →
      (((sjNum ⟨54, by omega⟩ r c : ℚ) / (sjDen ⟨54, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 13).any (fun i => sIdx_54 i == r)) ||
        !((List.finRange 13).any (fun i => sIdx_54 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_54 hinj _ hsupp hsub

def sIdx_64 : Fin 10 → Fin 35 := fun i => ([⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_64_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_64_r1 : List ℤ := [-23386114580, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_64_r2 : List ℤ := [-17586919699, 9157952694, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def sLZ_64_r3 : List ℤ := [36548866569, -19026267495, -9666844304, 68719476736, 0, 0, 0, 0, 0, 0]
def sLZ_64_r4 : List ℤ := [-15456681591, 8045954391, 4086468628, -4491029797, 68719476736, 0, 0, 0, 0, 0]
def sLZ_64_r5 : List ℤ := [-39192579817, 20403066357, 10370237507, -11383937558, 35906509681, 68719476736, 0, 0, 0, 0]
def sLZ_64_r6 : List ℤ := [9704461849, -5048026274, -2568838126, 2819337726, -8888173699, -7434453669, 68719476736, 0, 0, 0]
def sLZ_64_r7 : List ℤ := [-5582294869, 2906851694, 1479147424, -1620119995, 5104776531, 4274921010, -924993341, 68719476736, 0, 0]
def sLZ_64_r8 : List ℤ := [29316629659, -15263692926, -7765202084, 8511325906, -26835932436, -22452952655, 4850441447, -2659466058, 68719476736, 0]
def sLZ_64_r9 : List ℤ := [-3583663221, 1872314609, 956059979, -1036557961, 3262136512, 2743384480, -584220947, 331038889, -899542087, 68719476736]
def sLZ_64_arr : List (List ℤ) := [sLZ_64_r0, sLZ_64_r1, sLZ_64_r2, sLZ_64_r3, sLZ_64_r4, sLZ_64_r5, sLZ_64_r6, sLZ_64_r7, sLZ_64_r8, sLZ_64_r9]
def sDZ_64_arr : List ℤ := [37259262, 107645, 131039, 231339, 26226, 63159, 40787, 41895, 79911, 63902]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_64 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨64, by omega⟩ r c : ℚ) / (sjDen ⟨64, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 100100246585033359089936225343698900647929767984129372650880273102282537550119120748404656433223363892890471195573695283200000000000000000000 68719476736 68719476736
      (fun i j : Fin 10 => matAt 64 sjMat32 (sIdx_64 i) (sIdx_64 j))
      (fun i j : Fin 10 => (sLZ_64_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => sDZ_64_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨64, by omega⟩) 68719476736 68719476736
      (fun i j : Fin 10 => sjNum ⟨64, by omega⟩ (sIdx_64 i) (sIdx_64 j))
      (fun i j : Fin 10 => (sLZ_64_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => sDZ_64_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨64, by omega⟩ = 100100246585033359089936225343698900647929767984129372650880273102282537550119120748404656433223363892890471195573695283200000000000000000000 := rfl; have h2 : sjNum ⟨64, by omega⟩ = matAt 64 sjMat32 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_64 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 10).any (fun i => sIdx_64 i == r)) ||
         !((List.finRange 10).any (fun i => sIdx_64 i == c))
      then matAt 64 sjMat32 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 10).any (fun i => sIdx_64 i == r)) ||
         !((List.finRange 10).any (fun i => sIdx_64 i == c))
      then sjNum ⟨64, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨64, by omega⟩ = matAt 64 sjMat32 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_64 ∨ c ∉ Set.range sIdx_64) →
      (((sjNum ⟨64, by omega⟩ r c : ℚ) / (sjDen ⟨64, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 10).any (fun i => sIdx_64 i == r)) ||
        !((List.finRange 10).any (fun i => sIdx_64 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_64 hinj _ hsupp hsub

def sIdx_74 : Fin 8 → Fin 35 := fun i => ([⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_74_r0 : List ℤ := [34359738368, 0, 0, 0, 0, 0, 0, 0]
def sLZ_74_r1 : List ℤ := [-83676091608, 34359738368, 0, 0, 0, 0, 0, 0]
def sLZ_74_r2 : List ℤ := [105902888804, -39650266220, 34359738368, 0, 0, 0, 0, 0]
def sLZ_74_r3 : List ℤ := [64114526013, -24003864839, 4780333862, 34359738368, 0, 0, 0, 0]
def sLZ_74_r4 : List ℤ := [631962097630, -236620679704, 47122818202, 26984607620, 34359738368, 0, 0, 0]
def sLZ_74_r5 : List ℤ := [-40872828597, 15301412621, -3047069258, -1745239208, -1938096515, 34359738368, 0, 0]
def sLZ_74_r6 : List ℤ := [-313187017024, 117262119481, -23352669005, -13373059154, -14859346215, 5956037385, 34359738368, 0]
def sLZ_74_r7 : List ℤ := [-73032867932, 27343804907, -5446021113, -3119192240, -3464592411, 1391172956, 2703941997, 34359738368]
def sLZ_74_arr : List (List ℤ) := [sLZ_74_r0, sLZ_74_r1, sLZ_74_r2, sLZ_74_r3, sLZ_74_r4, sLZ_74_r5, sLZ_74_r6, sLZ_74_r7]
def sDZ_74_arr : List ℤ := [159819, 317045, 177784, 144734, 1182059, 24286, 93385, 89624]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_74 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨74, by omega⟩ r c : ℚ) / (sjDen ⟨74, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 3106502640722945840882761556168212838311386468698652794293484497186747245022122936201784171030175588771974136148787200000000000000000000 34359738368 34359738368
      (fun i j : Fin 8 => matAt 74 sjMat37 (sIdx_74 i) (sIdx_74 j))
      (fun i j : Fin 8 => (sLZ_74_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => sDZ_74_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨74, by omega⟩) 34359738368 34359738368
      (fun i j : Fin 8 => sjNum ⟨74, by omega⟩ (sIdx_74 i) (sIdx_74 j))
      (fun i j : Fin 8 => (sLZ_74_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => sDZ_74_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨74, by omega⟩ = 3106502640722945840882761556168212838311386468698652794293484497186747245022122936201784171030175588771974136148787200000000000000000000 := rfl; have h2 : sjNum ⟨74, by omega⟩ = matAt 74 sjMat37 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_74 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 8).any (fun i => sIdx_74 i == r)) ||
         !((List.finRange 8).any (fun i => sIdx_74 i == c))
      then matAt 74 sjMat37 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 8).any (fun i => sIdx_74 i == r)) ||
         !((List.finRange 8).any (fun i => sIdx_74 i == c))
      then sjNum ⟨74, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨74, by omega⟩ = matAt 74 sjMat37 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_74 ∨ c ∉ Set.range sIdx_74) →
      (((sjNum ⟨74, by omega⟩ r c : ℚ) / (sjDen ⟨74, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 8).any (fun i => sIdx_74 i == r)) ||
        !((List.finRange 8).any (fun i => sIdx_74 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_74 hinj _ hsupp hsub

def sIdx_84 : Fin 5 → Fin 35 := fun i => ([⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_84_r0 : List ℤ := [68719476736, 0, 0, 0, 0]
def sLZ_84_r1 : List ℤ := [-3487833, 68719476736, 0, 0, 0]
def sLZ_84_r2 : List ℤ := [-1178421, 180302, 68719476736, 0, 0]
def sLZ_84_r3 : List ℤ := [4294503, -1831372, -221952, 68719476736, 0]
def sLZ_84_r4 : List ℤ := [1830248, -1057159, 166620, 3399030, 68719476736]
def sLZ_84_arr : List (List ℤ) := [sLZ_84_r0, sLZ_84_r1, sLZ_84_r2, sLZ_84_r3, sLZ_84_r4]
def sDZ_84_arr : List ℤ := [212295, 327803, 265802, 83596, 133545]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_84 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨84, by omega⟩ r c : ℚ) / (sjDen ⟨84, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 2635538400770493100048578807679488329198019651102141977007030239576570450250549716191404351946752000000000000000000 68719476736 68719476736
      (fun i j : Fin 5 => matAt 84 sjMat42 (sIdx_84 i) (sIdx_84 j))
      (fun i j : Fin 5 => (sLZ_84_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => sDZ_84_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨84, by omega⟩) 68719476736 68719476736
      (fun i j : Fin 5 => sjNum ⟨84, by omega⟩ (sIdx_84 i) (sIdx_84 j))
      (fun i j : Fin 5 => (sLZ_84_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => sDZ_84_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨84, by omega⟩ = 2635538400770493100048578807679488329198019651102141977007030239576570450250549716191404351946752000000000000000000 := rfl; have h2 : sjNum ⟨84, by omega⟩ = matAt 84 sjMat42 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_84 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 5).any (fun i => sIdx_84 i == r)) ||
         !((List.finRange 5).any (fun i => sIdx_84 i == c))
      then matAt 84 sjMat42 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 5).any (fun i => sIdx_84 i == r)) ||
         !((List.finRange 5).any (fun i => sIdx_84 i == c))
      then sjNum ⟨84, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨84, by omega⟩ = matAt 84 sjMat42 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_84 ∨ c ∉ Set.range sIdx_84) →
      (((sjNum ⟨84, by omega⟩ r c : ℚ) / (sjDen ⟨84, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 5).any (fun i => sIdx_84 i == r)) ||
        !((List.finRange 5).any (fun i => sIdx_84 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_84 hinj _ hsupp hsub

def sIdx_94 : Fin 3 → Fin 35 := fun i => ([⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_94_r0 : List ℤ := [34359738368, 0, 0]
def sLZ_94_r1 : List ℤ := [908413, 34359738368, 0]
def sLZ_94_r2 : List ℤ := [-2915028, -6446098, 34359738368]
def sLZ_94_arr : List (List ℤ) := [sLZ_94_r0, sLZ_94_r1, sLZ_94_r2]
def sDZ_94_arr : List ℤ := [50392, 44758, 158713]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_94 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨94, by omega⟩ r c : ℚ) / (sjDen ⟨94, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 1639087574162494595792488240636091622159402614348526678297669965351651695712323239936000000000000000000 34359738368 34359738368
      (fun i j : Fin 3 => matAt 94 sjMat47 (sIdx_94 i) (sIdx_94 j))
      (fun i j : Fin 3 => (sLZ_94_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => sDZ_94_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨94, by omega⟩) 34359738368 34359738368
      (fun i j : Fin 3 => sjNum ⟨94, by omega⟩ (sIdx_94 i) (sIdx_94 j))
      (fun i j : Fin 3 => (sLZ_94_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => sDZ_94_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨94, by omega⟩ = 1639087574162494595792488240636091622159402614348526678297669965351651695712323239936000000000000000000 := rfl; have h2 : sjNum ⟨94, by omega⟩ = matAt 94 sjMat47 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_94 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 3).any (fun i => sIdx_94 i == r)) ||
         !((List.finRange 3).any (fun i => sIdx_94 i == c))
      then matAt 94 sjMat47 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 3).any (fun i => sIdx_94 i == r)) ||
         !((List.finRange 3).any (fun i => sIdx_94 i == c))
      then sjNum ⟨94, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨94, by omega⟩ = matAt 94 sjMat47 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_94 ∨ c ∉ Set.range sIdx_94) →
      (((sjNum ⟨94, by omega⟩ r c : ℚ) / (sjDen ⟨94, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 3).any (fun i => sIdx_94 i == r)) ||
        !((List.finRange 3).any (fun i => sIdx_94 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_94 hinj _ hsupp hsub

end PIQEC.Lower.N34
