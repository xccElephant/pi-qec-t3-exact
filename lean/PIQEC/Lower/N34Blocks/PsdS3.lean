import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

def sIdx_6 : Fin 4 → Fin 35 := fun i => ([⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_6_r0 : List ℤ := [274877906944, 0, 0, 0]
def sLZ_6_r1 : List ℤ := [-134960850242, 274877906944, 0, 0]
def sLZ_6_r2 : List ℤ := [132926250599, -237329601248, 274877906944, 0]
def sLZ_6_r3 : List ℤ := [-88518598740, 157640008709, -64378304360, 274877906944]
def sLZ_6_arr : List (List ℤ) := [sLZ_6_r0, sLZ_6_r1, sLZ_6_r2, sLZ_6_r3]
def sDZ_6_arr : List ℤ := [38324, 183034, 56396, 111003]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_6 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨6, by omega⟩ r c : ℚ) / (sjDen ⟨6, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 534331719211056663885808096806255883236404663159518067439488716498014188863488000000000000000000000 274877906944 274877906944
      (fun i j : Fin 4 => matAt 6 sjMat3 (sIdx_6 i) (sIdx_6 j))
      (fun i j : Fin 4 => (sLZ_6_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => sDZ_6_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨6, by omega⟩) 274877906944 274877906944
      (fun i j : Fin 4 => sjNum ⟨6, by omega⟩ (sIdx_6 i) (sIdx_6 j))
      (fun i j : Fin 4 => (sLZ_6_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => sDZ_6_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨6, by omega⟩ = 534331719211056663885808096806255883236404663159518067439488716498014188863488000000000000000000000 := rfl; have h2 : sjNum ⟨6, by omega⟩ = matAt 6 sjMat3 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_6 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 4).any (fun i => sIdx_6 i == r)) ||
         !((List.finRange 4).any (fun i => sIdx_6 i == c))
      then matAt 6 sjMat3 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 4).any (fun i => sIdx_6 i == r)) ||
         !((List.finRange 4).any (fun i => sIdx_6 i == c))
      then sjNum ⟨6, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨6, by omega⟩ = matAt 6 sjMat3 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_6 ∨ c ∉ Set.range sIdx_6) →
      (((sjNum ⟨6, by omega⟩ r c : ℚ) / (sjDen ⟨6, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 4).any (fun i => sIdx_6 i == r)) ||
        !((List.finRange 4).any (fun i => sIdx_6 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_6 hinj _ hsupp hsub

def sIdx_16 : Fin 8 → Fin 35 := fun i => ([⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_16_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0]
def sLZ_16_r1 : List ℤ := [110362060429, 274877906944, 0, 0, 0, 0, 0, 0]
def sLZ_16_r2 : List ℤ := [-13994365168, -8973009117, 274877906944, 0, 0, 0, 0, 0]
def sLZ_16_r3 : List ℤ := [561275248530, 332507944799, -26430180867, 274877906944, 0, 0, 0, 0]
def sLZ_16_r4 : List ℤ := [45861984218, 25800829469, -1471848702, 19410815364, 274877906944, 0, 0, 0]
def sLZ_16_r5 : List ℤ := [4382685376, 1867126748, 160391417, 1690066889, 2258712146, 274877906944, 0, 0]
def sLZ_16_r6 : List ℤ := [-1582877288, -1462646655, 338667561, -826172035, 1395986249, 1022972099, 274877906944, 0]
def sLZ_16_r7 : List ℤ := [185189572942, 109560056493, -8638978913, 79779307499, 9898369873, 1094345252, -234023151, 274877906944]
def sLZ_16_arr : List (List ℤ) := [sLZ_16_r0, sLZ_16_r1, sLZ_16_r2, sLZ_16_r3, sLZ_16_r4, sLZ_16_r5, sLZ_16_r6, sLZ_16_r7]
def sDZ_16_arr : List ℤ := [3948021, 170767, 212801, 902245, 73028, 63668, 92038, 63819]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_16 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨16, by omega⟩ r c : ℚ) / (sjDen ⟨16, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 86838817242976579100990876335869541321190647471364268991926926481863306782803557358668152374149775360000000000000000000000 274877906944 274877906944
      (fun i j : Fin 8 => matAt 16 sjMat8 (sIdx_16 i) (sIdx_16 j))
      (fun i j : Fin 8 => (sLZ_16_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => sDZ_16_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨16, by omega⟩) 274877906944 274877906944
      (fun i j : Fin 8 => sjNum ⟨16, by omega⟩ (sIdx_16 i) (sIdx_16 j))
      (fun i j : Fin 8 => (sLZ_16_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => sDZ_16_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨16, by omega⟩ = 86838817242976579100990876335869541321190647471364268991926926481863306782803557358668152374149775360000000000000000000000 := rfl; have h2 : sjNum ⟨16, by omega⟩ = matAt 16 sjMat8 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_16 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 8).any (fun i => sIdx_16 i == r)) ||
         !((List.finRange 8).any (fun i => sIdx_16 i == c))
      then matAt 16 sjMat8 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 8).any (fun i => sIdx_16 i == r)) ||
         !((List.finRange 8).any (fun i => sIdx_16 i == c))
      then sjNum ⟨16, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨16, by omega⟩ = matAt 16 sjMat8 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_16 ∨ c ∉ Set.range sIdx_16) →
      (((sjNum ⟨16, by omega⟩ r c : ℚ) / (sjDen ⟨16, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 8).any (fun i => sIdx_16 i == r)) ||
        !((List.finRange 8).any (fun i => sIdx_16 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_16 hinj _ hsupp hsub

def sIdx_26 : Fin 14 → Fin 35 := fun i => ([⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_26_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_26_r1 : List ℤ := [36967495600, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_26_r2 : List ℤ := [62383660855, 25934794363, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_26_r3 : List ℤ := [41815354480, 1158076887, 10666392007, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_26_r4 : List ℤ := [7142104196, -502877971673, 860983744, 32070131667, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_26_r5 : List ℤ := [21688966174, -233425262787, 5068756983, 18790226458, 53676805824, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_26_r6 : List ℤ := [-15849804697, -146508198725, -4320767042, 5557306116, 31075777186, 42141098507, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def sLZ_26_r7 : List ℤ := [-9837119010, 76005599939, -2367953282, -6583127722, -17742815224, -26593389756, -3062162295, 137438953472, 0, 0, 0, 0, 0, 0]
def sLZ_26_r8 : List ℤ := [-46832756026, -44513618132, -12033625028, -7189948548, 5696663058, 1410493695, 6277027580, 351881313, 137438953472, 0, 0, 0, 0, 0]
def sLZ_26_r9 : List ℤ := [-23109107830, 95106701827, -5706396946, -10589732706, -23141819879, -36319402610, -2899809729, 1679834318, 12423140428, 137438953472, 0, 0, 0, 0]
def sLZ_26_r10 : List ℤ := [-43363201386, 39367380681, -10910568102, -11509521959, -12557485794, -24274128565, 1679754451, 1147123049, 33147667838, 8708602763, 137438953472, 0, 0, 0]
def sLZ_26_r11 : List ℤ := [-35027516480, -204976520131, -9276240737, 5035519193, 42357541392, 55358625009, 13467099519, -2066778267, 44848507722, -7843766887, 3002378867, 137438953472, 0, 0]
def sLZ_26_r12 : List ℤ := [-48597631985, 320751721241, -11733455777, -29716802918, -75420685277, -114868727213, -12260510626, 4739905934, 16391971965, 27091084208, 11834869901, -8908952258, 137438953472, 0]
def sLZ_26_r13 : List ℤ := [-96373743729, 65676821269, -24426428614, -24349083078, -23129948973, -46975112574, 4859906055, 2526944977, 76749802358, 18317273912, 15607584690, 3603428598, 23372094231, 137438953472]
def sLZ_26_arr : List (List ℤ) := [sLZ_26_r0, sLZ_26_r1, sLZ_26_r2, sLZ_26_r3, sLZ_26_r4, sLZ_26_r5, sLZ_26_r6, sLZ_26_r7, sLZ_26_r8, sLZ_26_r9, sLZ_26_r10, sLZ_26_r11, sLZ_26_r12, sLZ_26_r13]
def sDZ_26_arr : List ℤ := [7585278, 2071139, 109042, 88803, 769441, 47156, 82526, 159453, 19629, 39308, 67719, 132905, 65778, 18174]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_26 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨26, by omega⟩ r c : ℚ) / (sjDen ⟨26, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 1173867117457433545717858895899841694205846444161648340323715156896538889876740836634801459706514270743069663228898946370764800000000000000000000000 137438953472 137438953472
      (fun i j : Fin 14 => matAt 26 sjMat13 (sIdx_26 i) (sIdx_26 j))
      (fun i j : Fin 14 => (sLZ_26_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => sDZ_26_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨26, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 14 => sjNum ⟨26, by omega⟩ (sIdx_26 i) (sIdx_26 j))
      (fun i j : Fin 14 => (sLZ_26_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => sDZ_26_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨26, by omega⟩ = 1173867117457433545717858895899841694205846444161648340323715156896538889876740836634801459706514270743069663228898946370764800000000000000000000000 := rfl; have h2 : sjNum ⟨26, by omega⟩ = matAt 26 sjMat13 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_26 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 14).any (fun i => sIdx_26 i == r)) ||
         !((List.finRange 14).any (fun i => sIdx_26 i == c))
      then matAt 26 sjMat13 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 14).any (fun i => sIdx_26 i == r)) ||
         !((List.finRange 14).any (fun i => sIdx_26 i == c))
      then sjNum ⟨26, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨26, by omega⟩ = matAt 26 sjMat13 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_26 ∨ c ∉ Set.range sIdx_26) →
      (((sjNum ⟨26, by omega⟩ r c : ℚ) / (sjDen ⟨26, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 14).any (fun i => sIdx_26 i == r)) ||
        !((List.finRange 14).any (fun i => sIdx_26 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_26 hinj _ hsupp hsub

def sIdx_36 : Fin 17 → Fin 35 := fun i => ([⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_36_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_36_r1 : List ℤ := [-60017855456, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_36_r2 : List ℤ := [-101813341512, -65429326941, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_36_r3 : List ℤ := [37859631153, 55850821364, -8716790816, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_36_r4 : List ℤ := [39694134307, -1210225678, -128120609840, -14918364837, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_36_r5 : List ℤ := [-12086520435, 7810828100, 462452231778, 96591221783, -246922951951, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_36_r6 : List ℤ := [-103889922026, 63275875243, 22027596877, -6109097607, -9373978016, -20876626308, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_36_r7 : List ℤ := [-226954201348, 182119016736, -134360659703, -36591421237, 61768695520, -126071106117, 279349667556, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_36_r8 : List ℤ := [-109740950816, 86712083110, -294908414863, -66732334428, 153181039149, -179801786638, 148005274721, 39102172461, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_36_r9 : List ℤ := [-8148012792, -184105101778, 165250868558, -31903169854, -22708707206, 24472697162, -97937521534, -28420643203, -17717577460, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def sLZ_36_r10 : List ℤ := [15543457543, -98952105852, 386312401408, 51996126257, -175772215842, 176263060995, -85879579337, -27565057653, -30122073567, 41991452838, 274877906944, 0, 0, 0, 0, 0, 0]
def sLZ_36_r11 : List ℤ := [-11582322913, 218357573779, -256624610280, 18322943048, 64322391868, -70828587403, 136405459952, 39115948599, 27580992871, -94164592099, -20849169217, 274877906944, 0, 0, 0, 0, 0]
def sLZ_36_r12 : List ℤ := [4561482131, -179039035117, 75234364562, -45160703322, 20665843952, -14013876188, -99942787112, -27183714296, -13845189234, 77428817360, 10979541391, -80696979087, 274877906944, 0, 0, 0, 0]
def sLZ_36_r13 : List ℤ := [68961253578, -381196549125, 613346415236, 18294064287, -211971238411, 232985428020, -286109682800, -81476347598, -64798837346, 158856664665, 45016313942, -177814854896, 60119352135, 274877906944, 0, 0, 0]
def sLZ_36_r14 : List ℤ := [-37350193628, 49850215368, -329765378022, -64090105781, 167600068911, -173067581602, 74406811075, 22937891291, 27351606585, -17941360935, -17702587333, 26756551440, 1233188532, -21837325694, 274877906944, 0, 0]
def sLZ_36_r15 : List ℤ := [185185022298, 192916402950, 195026610352, 166976740813, -214253595115, 251826242818, -57605269827, -11102608045, -27829382554, -105461565510, 5479550878, 94298083245, -59568673630, -9955962271, -114673616179, 274877906944, 0]
def sLZ_36_r16 : List ℤ := [-3703580795, 155928310485, 189625724053, 93296598067, -154304299615, 143651734245, 71607433709, 15941596128, -3306448706, -66984668290, 1725847545, 64727055253, -38984164076, -12913874522, -59082908295, 25687677294, 274877906944]
def sLZ_36_arr : List (List ℤ) := [sLZ_36_r0, sLZ_36_r1, sLZ_36_r2, sLZ_36_r3, sLZ_36_r4, sLZ_36_r5, sLZ_36_r6, sLZ_36_r7, sLZ_36_r8, sLZ_36_r9, sLZ_36_r10, sLZ_36_r11, sLZ_36_r12, sLZ_36_r13, sLZ_36_r14, sLZ_36_r15, sLZ_36_r16]
def sDZ_36_arr : List ℤ := [303809929, 26656412, 789478, 229624, 130440, 541032, 119133, 772486, 474539, 287710, 572945, 214362, 279531, 539139, 114650, 762103, 184245]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_36 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨36, by omega⟩ r c : ℚ) / (sjDen ⟨36, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 1964384821597897610844958497012344770834462425267290888347362879777974030821356134203104499049672973987095166550289524246497230472734614487040000000000000000000000 274877906944 274877906944
      (fun i j : Fin 17 => matAt 36 sjMat18 (sIdx_36 i) (sIdx_36 j))
      (fun i j : Fin 17 => (sLZ_36_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => sDZ_36_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨36, by omega⟩) 274877906944 274877906944
      (fun i j : Fin 17 => sjNum ⟨36, by omega⟩ (sIdx_36 i) (sIdx_36 j))
      (fun i j : Fin 17 => (sLZ_36_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => sDZ_36_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨36, by omega⟩ = 1964384821597897610844958497012344770834462425267290888347362879777974030821356134203104499049672973987095166550289524246497230472734614487040000000000000000000000 := rfl; have h2 : sjNum ⟨36, by omega⟩ = matAt 36 sjMat18 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_36 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 17).any (fun i => sIdx_36 i == r)) ||
         !((List.finRange 17).any (fun i => sIdx_36 i == c))
      then matAt 36 sjMat18 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 17).any (fun i => sIdx_36 i == r)) ||
         !((List.finRange 17).any (fun i => sIdx_36 i == c))
      then sjNum ⟨36, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨36, by omega⟩ = matAt 36 sjMat18 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_36 ∨ c ∉ Set.range sIdx_36) →
      (((sjNum ⟨36, by omega⟩ r c : ℚ) / (sjDen ⟨36, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 17).any (fun i => sIdx_36 i == r)) ||
        !((List.finRange 17).any (fun i => sIdx_36 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_36 hinj _ hsupp hsub

def sIdx_46 : Fin 15 → Fin 35 := fun i => ([⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_46_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_46_r1 : List ℤ := [44118086649, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_46_r2 : List ℤ := [-144626014775, -147849211414, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_46_r3 : List ℤ := [48513419372, 15464408114, 21573203249, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_46_r4 : List ℤ := [62560810365, 135225342453, 7224585816, -5617136162, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_46_r5 : List ℤ := [70285794826, -12586809876, -38023904380, 14269008596, -9899569321, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_46_r6 : List ℤ := [-142547209326, -177476057421, -119142714590, -75609396526, -4049044951, 19737561321, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_46_r7 : List ℤ := [-22933840650, -131527765633, -58020755461, -4438640447, -11048382617, 54802503757, 15502186643, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def sLZ_46_r8 : List ℤ := [-54184298477, 117859415489, 37125985020, -36157205424, 17544239129, -88708974981, 8954853240, -28703549468, 68719476736, 0, 0, 0, 0, 0, 0]
def sLZ_46_r9 : List ℤ := [71725211793, -116347489194, 34768570127, 80577844955, -17126470165, 78955622178, -45317307168, 26406123017, -59382267681, 68719476736, 0, 0, 0, 0, 0]
def sLZ_46_r10 : List ℤ := [46377968334, 144586532585, 11562260225, -12923029745, 8257645325, -33683172868, 2177947471, -14334826447, 22149938906, -3286278563, 68719476736, 0, 0, 0, 0]
def sLZ_46_r11 : List ℤ := [-107916187734, -94919583852, -101837809914, -73934634756, 108347404, 2311115396, 58193005487, 3258599613, 20348943163, -9078461896, 2426292611, 68719476736, 0, 0, 0]
def sLZ_46_r12 : List ℤ := [-12237118212, -26405172971, 32366030466, 18555144418, -48346258, -5404018099, -15290545809, -450959871, -5830429725, 3038457060, -3664278535, -3501303766, 68719476736, 0, 0]
def sLZ_46_r13 : List ℤ := [409192584, 108398130079, 171475003051, 59592904829, 14869991382, -89463084451, -65131461516, -27857356087, 14306930105, 8326140376, -3243416772, -14998633485, 82467485103, 68719476736, 0]
def sLZ_46_r14 : List ℤ := [6332323231, 18534795485, -40463793519, -23192265018, -267256448, 7254634482, 19301254496, 1178164539, 6279639222, -3648063158, 3738490481, 4441141621, -26654547029, -3546452612, 68719476736]
def sLZ_46_arr : List (List ℤ) := [sLZ_46_r0, sLZ_46_r1, sLZ_46_r2, sLZ_46_r3, sLZ_46_r4, sLZ_46_r5, sLZ_46_r6, sLZ_46_r7, sLZ_46_r8, sLZ_46_r9, sLZ_46_r10, sLZ_46_r11, sLZ_46_r12, sLZ_46_r13, sLZ_46_r14]
def sDZ_46_arr : List ℤ := [4139224, 1536998, 1976143, 176234, 182258, 85823, 452127, 48137, 43949, 154253, 34122, 119324, 6810, 128245, 24426]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_46 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨46, by omega⟩ r c : ℚ) / (sjDen ⟨46, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 171150330446740261622093642034543149656148143219581171051199719124686373422095888213374358156356767866058580054061871441296307624345600000000000000000000000 68719476736 68719476736
      (fun i j : Fin 15 => matAt 46 sjMat23 (sIdx_46 i) (sIdx_46 j))
      (fun i j : Fin 15 => (sLZ_46_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => sDZ_46_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨46, by omega⟩) 68719476736 68719476736
      (fun i j : Fin 15 => sjNum ⟨46, by omega⟩ (sIdx_46 i) (sIdx_46 j))
      (fun i j : Fin 15 => (sLZ_46_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => sDZ_46_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨46, by omega⟩ = 171150330446740261622093642034543149656148143219581171051199719124686373422095888213374358156356767866058580054061871441296307624345600000000000000000000000 := rfl; have h2 : sjNum ⟨46, by omega⟩ = matAt 46 sjMat23 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_46 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 15).any (fun i => sIdx_46 i == r)) ||
         !((List.finRange 15).any (fun i => sIdx_46 i == c))
      then matAt 46 sjMat23 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 15).any (fun i => sIdx_46 i == r)) ||
         !((List.finRange 15).any (fun i => sIdx_46 i == c))
      then sjNum ⟨46, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨46, by omega⟩ = matAt 46 sjMat23 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_46 ∨ c ∉ Set.range sIdx_46) →
      (((sjNum ⟨46, by omega⟩ r c : ℚ) / (sjDen ⟨46, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 15).any (fun i => sIdx_46 i == r)) ||
        !((List.finRange 15).any (fun i => sIdx_46 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_46 hinj _ hsupp hsub

def sIdx_56 : Fin 12 → Fin 35 := fun i => ([⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_56_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_56_r1 : List ℤ := [-183809330189, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_56_r2 : List ℤ := [239288659367, -85717136257, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_56_r3 : List ℤ := [-75612617985, 27087738947, -12431898944, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_56_r4 : List ℤ := [-252947947169, 90609025865, -41577805871, 7920900595, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def sLZ_56_r5 : List ℤ := [615952450318, -220643575242, 101250657191, -19298597033, -35699620911, 68719476736, 0, 0, 0, 0, 0, 0]
def sLZ_56_r6 : List ℤ := [-475753122436, 170418588072, -78199108727, 14896405807, 27577054970, -28009074991, 68719476736, 0, 0, 0, 0, 0]
def sLZ_56_r7 : List ℤ := [-43923345724, 15733850899, -7220458595, 1376558246, 2545286534, -2585437661, 1704183228, 68719476736, 0, 0, 0, 0]
def sLZ_56_r8 : List ℤ := [-238569724808, 85458326090, -39214484166, 7470409307, 13828916009, -14045616042, 9252347221, 1376612044, 68719476736, 0, 0, 0]
def sLZ_56_r9 : List ℤ := [138063662387, -49455167394, 22692461365, -4320119066, -8002094726, 8128982451, -5351816421, -792312224, -8887438531, 68719476736, 0, 0]
def sLZ_56_r10 : List ℤ := [-128527492897, 46041707007, -21125053584, 4028624035, 7450475270, -7567122413, 4983586456, 742578888, 8279753224, -1039463421, 68719476736, 0]
def sLZ_56_r11 : List ℤ := [16823030044, -6025143893, 2763352282, -526412232, -974584107, 991266822, -652452606, -97385193, -1083742153, 137613453, -189110458, 68719476736]
def sLZ_56_arr : List (List ℤ) := [sLZ_56_r0, sLZ_56_r1, sLZ_56_r2, sLZ_56_r3, sLZ_56_r4, sLZ_56_r5, sLZ_56_r6, sLZ_56_r7, sLZ_56_r8, sLZ_56_r9, sLZ_56_r10, sLZ_56_r11]
def sDZ_56_arr : List ℤ := [888766, 1548740, 183957, 130439, 227683, 429342, 237832, 108022, 52336, 186807, 122228, 39181]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_56 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨56, by omega⟩ r c : ℚ) / (sjDen ⟨56, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 524832700874750027060276817676191434095417067316561522479004555208444818121988733778958706262409331399015330057258270720000000000000000000000 68719476736 68719476736
      (fun i j : Fin 12 => matAt 56 sjMat28 (sIdx_56 i) (sIdx_56 j))
      (fun i j : Fin 12 => (sLZ_56_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => sDZ_56_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨56, by omega⟩) 68719476736 68719476736
      (fun i j : Fin 12 => sjNum ⟨56, by omega⟩ (sIdx_56 i) (sIdx_56 j))
      (fun i j : Fin 12 => (sLZ_56_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => sDZ_56_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨56, by omega⟩ = 524832700874750027060276817676191434095417067316561522479004555208444818121988733778958706262409331399015330057258270720000000000000000000000 := rfl; have h2 : sjNum ⟨56, by omega⟩ = matAt 56 sjMat28 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_56 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 12).any (fun i => sIdx_56 i == r)) ||
         !((List.finRange 12).any (fun i => sIdx_56 i == c))
      then matAt 56 sjMat28 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 12).any (fun i => sIdx_56 i == r)) ||
         !((List.finRange 12).any (fun i => sIdx_56 i == c))
      then sjNum ⟨56, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨56, by omega⟩ = matAt 56 sjMat28 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_56 ∨ c ∉ Set.range sIdx_56) →
      (((sjNum ⟨56, by omega⟩ r c : ℚ) / (sjDen ⟨56, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 12).any (fun i => sIdx_56 i == r)) ||
        !((List.finRange 12).any (fun i => sIdx_56 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_56 hinj _ hsupp hsub

def sIdx_66 : Fin 10 → Fin 35 := fun i => ([⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_66_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_66_r1 : List ℤ := [-1298132136, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_66_r2 : List ℤ := [-14246655240, 329396446, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def sLZ_66_r3 : List ℤ := [33651199781, -771554909, -13682035951, 68719476736, 0, 0, 0, 0, 0, 0]
def sLZ_66_r4 : List ℤ := [-16682578198, 382916864, 6787085213, -11582426046, 68719476736, 0, 0, 0, 0, 0]
def sLZ_66_r5 : List ℤ := [-49355437745, 1135239499, 20066584374, -34247668427, 16266252458, 68719476736, 0, 0, 0, 0]
def sLZ_66_r6 : List ℤ := [-26152408811, 604150795, 10629162893, -18136436932, 8610225655, 16808520548, 68719476736, 0, 0, 0]
def sLZ_66_r7 : List ℤ := [-13764729359, 318154371, 5602446786, -9553435986, 4545787815, 8843477168, 6156700436, 68719476736, 0, 0]
def sLZ_66_r8 : List ℤ := [9882191068, -224914128, -4015749074, 6866787011, -3261276900, -6351438200, -4417262731, -318451739, 68719476736, 0]
def sLZ_66_r9 : List ℤ := [-12868418244, 290364791, 5220340554, -8946896414, 4243801559, 8274942813, 5767193506, 410973878, -3700730230, 68719476736]
def sLZ_66_arr : List (List ℤ) := [sLZ_66_r0, sLZ_66_r1, sLZ_66_r2, sLZ_66_r3, sLZ_66_r4, sLZ_66_r5, sLZ_66_r6, sLZ_66_r7, sLZ_66_r8, sLZ_66_r9]
def sDZ_66_arr : List ℤ := [95555306, 143255, 89126, 112991, 77844, 108642, 44426, 270655, 21837, 200050]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_66 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨66, by omega⟩ r c : ℚ) / (sjDen ⟨66, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 2023170406724865777626198584372023800409028270823510330319408504865785118394820537514397595820745849825211637970239488000000000000000000000 68719476736 68719476736
      (fun i j : Fin 10 => matAt 66 sjMat33 (sIdx_66 i) (sIdx_66 j))
      (fun i j : Fin 10 => (sLZ_66_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => sDZ_66_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨66, by omega⟩) 68719476736 68719476736
      (fun i j : Fin 10 => sjNum ⟨66, by omega⟩ (sIdx_66 i) (sIdx_66 j))
      (fun i j : Fin 10 => (sLZ_66_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => sDZ_66_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨66, by omega⟩ = 2023170406724865777626198584372023800409028270823510330319408504865785118394820537514397595820745849825211637970239488000000000000000000000 := rfl; have h2 : sjNum ⟨66, by omega⟩ = matAt 66 sjMat33 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_66 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 10).any (fun i => sIdx_66 i == r)) ||
         !((List.finRange 10).any (fun i => sIdx_66 i == c))
      then matAt 66 sjMat33 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 10).any (fun i => sIdx_66 i == r)) ||
         !((List.finRange 10).any (fun i => sIdx_66 i == c))
      then sjNum ⟨66, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨66, by omega⟩ = matAt 66 sjMat33 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_66 ∨ c ∉ Set.range sIdx_66) →
      (((sjNum ⟨66, by omega⟩ r c : ℚ) / (sjDen ⟨66, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 10).any (fun i => sIdx_66 i == r)) ||
        !((List.finRange 10).any (fun i => sIdx_66 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_66 hinj _ hsupp hsub

def sIdx_76 : Fin 7 → Fin 35 := fun i => ([⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_76_r0 : List ℤ := [34359738368, 0, 0, 0, 0, 0, 0]
def sLZ_76_r1 : List ℤ := [-1338142, 34359738368, 0, 0, 0, 0, 0]
def sLZ_76_r2 : List ℤ := [948951, -1070694, 34359738368, 0, 0, 0, 0]
def sLZ_76_r3 : List ℤ := [-922110, 3316156, -1633238, 34359738368, 0, 0, 0]
def sLZ_76_r4 : List ℤ := [-391878, 1954232, -1726788, 4557063, 34359738368, 0, 0]
def sLZ_76_r5 : List ℤ := [-338078, 919116, -815206, 2181832, 2965575, 34359738368, 0]
def sLZ_76_r6 : List ℤ := [-705215, 3101655, -306131, 5490212, 3350489, 1678698, 34359738368]
def sLZ_76_arr : List (List ℤ) := [sLZ_76_r0, sLZ_76_r1, sLZ_76_r2, sLZ_76_r3, sLZ_76_r4, sLZ_76_r5, sLZ_76_r6]
def sDZ_76_arr : List ℤ := [109048, 157123, 85249, 59829, 53239, 79392, 81358]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_76 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨76, by omega⟩ r c : ℚ) / (sjDen ⟨76, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 494773407412787970636671334758556626080721899155181269855241532864187176832417741509410939728690473615666184192000000000000000000000 34359738368 34359738368
      (fun i j : Fin 7 => matAt 76 sjMat38 (sIdx_76 i) (sIdx_76 j))
      (fun i j : Fin 7 => (sLZ_76_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => sDZ_76_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨76, by omega⟩) 34359738368 34359738368
      (fun i j : Fin 7 => sjNum ⟨76, by omega⟩ (sIdx_76 i) (sIdx_76 j))
      (fun i j : Fin 7 => (sLZ_76_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => sDZ_76_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨76, by omega⟩ = 494773407412787970636671334758556626080721899155181269855241532864187176832417741509410939728690473615666184192000000000000000000000 := rfl; have h2 : sjNum ⟨76, by omega⟩ = matAt 76 sjMat38 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_76 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 7).any (fun i => sIdx_76 i == r)) ||
         !((List.finRange 7).any (fun i => sIdx_76 i == c))
      then matAt 76 sjMat38 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 7).any (fun i => sIdx_76 i == r)) ||
         !((List.finRange 7).any (fun i => sIdx_76 i == c))
      then sjNum ⟨76, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨76, by omega⟩ = matAt 76 sjMat38 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_76 ∨ c ∉ Set.range sIdx_76) →
      (((sjNum ⟨76, by omega⟩ r c : ℚ) / (sjDen ⟨76, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 7).any (fun i => sIdx_76 i == r)) ||
        !((List.finRange 7).any (fun i => sIdx_76 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_76 hinj _ hsupp hsub

def sIdx_86 : Fin 5 → Fin 35 := fun i => ([⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_86_r0 : List ℤ := [17179869184, 0, 0, 0, 0]
def sLZ_86_r1 : List ℤ := [-5770577397, 17179869184, 0, 0, 0]
def sLZ_86_r2 : List ℤ := [9435322396, -15206908367, 17179869184, 0, 0]
def sLZ_86_r3 : List ℤ := [-16592197435, 26740004969, -4487949200, 17179869184, 0]
def sLZ_86_r4 : List ℤ := [-4983505025, 8030814532, -1347828250, 1520631114, 17179869184]
def sLZ_86_arr : List (List ℤ) := [sLZ_86_r0, sLZ_86_r1, sLZ_86_r2, sLZ_86_r3, sLZ_86_r4]
def sDZ_86_arr : List ℤ := [3022678, 9923, 44340, 58848, 45982]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_86 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨86, by omega⟩ r c : ℚ) / (sjDen ⟨86, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 643737827774402050299221835209070425235148477999086402429878075758645081239358407690429223895040000000000000000000 17179869184 17179869184
      (fun i j : Fin 5 => matAt 86 sjMat43 (sIdx_86 i) (sIdx_86 j))
      (fun i j : Fin 5 => (sLZ_86_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => sDZ_86_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨86, by omega⟩) 17179869184 17179869184
      (fun i j : Fin 5 => sjNum ⟨86, by omega⟩ (sIdx_86 i) (sIdx_86 j))
      (fun i j : Fin 5 => (sLZ_86_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => sDZ_86_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨86, by omega⟩ = 643737827774402050299221835209070425235148477999086402429878075758645081239358407690429223895040000000000000000000 := rfl; have h2 : sjNum ⟨86, by omega⟩ = matAt 86 sjMat43 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_86 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 5).any (fun i => sIdx_86 i == r)) ||
         !((List.finRange 5).any (fun i => sIdx_86 i == c))
      then matAt 86 sjMat43 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 5).any (fun i => sIdx_86 i == r)) ||
         !((List.finRange 5).any (fun i => sIdx_86 i == c))
      then sjNum ⟨86, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨86, by omega⟩ = matAt 86 sjMat43 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_86 ∨ c ∉ Set.range sIdx_86) →
      (((sjNum ⟨86, by omega⟩ r c : ℚ) / (sjDen ⟨86, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 5).any (fun i => sIdx_86 i == r)) ||
        !((List.finRange 5).any (fun i => sIdx_86 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_86 hinj _ hsupp hsub

def sIdx_96 : Fin 2 → Fin 35 := fun i => ([⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_96_r0 : List ℤ := [4294967296, 0]
def sLZ_96_r1 : List ℤ := [718704, 4294967296]
def sLZ_96_arr : List (List ℤ) := [sLZ_96_r0, sLZ_96_r1]
def sDZ_96_arr : List ℤ := [12501, 19954]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_96 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨96, by omega⟩ r c : ℚ) / (sjDen ⟨96, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 75908190519261024940540408116086492266652663492477269816023586079267880960000000000000000000 4294967296 4294967296
      (fun i j : Fin 2 => matAt 96 sjMat48 (sIdx_96 i) (sIdx_96 j))
      (fun i j : Fin 2 => (sLZ_96_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => sDZ_96_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨96, by omega⟩) 4294967296 4294967296
      (fun i j : Fin 2 => sjNum ⟨96, by omega⟩ (sIdx_96 i) (sIdx_96 j))
      (fun i j : Fin 2 => (sLZ_96_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => sDZ_96_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨96, by omega⟩ = 75908190519261024940540408116086492266652663492477269816023586079267880960000000000000000000 := rfl; have h2 : sjNum ⟨96, by omega⟩ = matAt 96 sjMat48 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_96 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 2).any (fun i => sIdx_96 i == r)) ||
         !((List.finRange 2).any (fun i => sIdx_96 i == c))
      then matAt 96 sjMat48 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 2).any (fun i => sIdx_96 i == r)) ||
         !((List.finRange 2).any (fun i => sIdx_96 i == c))
      then sjNum ⟨96, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨96, by omega⟩ = matAt 96 sjMat48 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_96 ∨ c ∉ Set.range sIdx_96) →
      (((sjNum ⟨96, by omega⟩ r c : ℚ) / (sjDen ⟨96, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 2).any (fun i => sIdx_96 i == r)) ||
        !((List.finRange 2).any (fun i => sIdx_96 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_96 hinj _ hsupp hsub

end PIQEC.Lower.N34
