import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

def sIdx_7 : Fin 4 → Fin 34 := fun i => ([⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_7_r0 : List ℤ := [8589934592, 0, 0, 0]
def sLZ_7_r1 : List ℤ := [3245204920, 8589934592, 0, 0]
def sLZ_7_r2 : List ℤ := [7682920196, 613213367, 8589934592, 0]
def sLZ_7_r3 : List ℤ := [1917373005, 150954664, 808920254, 8589934592]
def sLZ_7_arr : List (List ℤ) := [sLZ_7_r0, sLZ_7_r1, sLZ_7_r2, sLZ_7_r3]
def sDZ_7_arr : List ℤ := [1644002, 17713, 7840, 37027]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_7 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨7, by omega⟩ r c : ℚ) / (sjDen ⟨7, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 67617836372637903098998003126977126425892757358974599265096412001713731110174720000000000000000000 8589934592 8589934592
      (fun i j : Fin 4 => matAt 7 sjMat3 (sIdx_7 i) (sIdx_7 j))
      (fun i j : Fin 4 => (sLZ_7_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => sDZ_7_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨7, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 4 => sjNum ⟨7, by omega⟩ (sIdx_7 i) (sIdx_7 j))
      (fun i j : Fin 4 => (sLZ_7_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => sDZ_7_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨7, by omega⟩ = 67617836372637903098998003126977126425892757358974599265096412001713731110174720000000000000000000 := rfl; have h2 : sjNum ⟨7, by omega⟩ = matAt 7 sjMat3 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_7 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 4).any (fun i => sIdx_7 i == r)) ||
         !((List.finRange 4).any (fun i => sIdx_7 i == c))
      then matAt 7 sjMat3 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 4).any (fun i => sIdx_7 i == r)) ||
         !((List.finRange 4).any (fun i => sIdx_7 i == c))
      then sjNum ⟨7, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨7, by omega⟩ = matAt 7 sjMat3 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_7 ∨ c ∉ Set.range sIdx_7) →
      (((sjNum ⟨7, by omega⟩ r c : ℚ) / (sjDen ⟨7, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 4).any (fun i => sIdx_7 i == r)) ||
        !((List.finRange 4).any (fun i => sIdx_7 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_7 hinj _ hsupp hsub

def sIdx_17 : Fin 9 → Fin 34 := fun i => ([⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_17_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_17_r1 : List ℤ := [7065034846, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def sLZ_17_r2 : List ℤ := [35210714553, -8382369439, 17179869184, 0, 0, 0, 0, 0, 0]
def sLZ_17_r3 : List ℤ := [37403322512, -15263251607, 19510558999, 17179869184, 0, 0, 0, 0, 0]
def sLZ_17_r4 : List ℤ := [12162724785, 24250644507, -9461093958, -6541464142, 17179869184, 0, 0, 0, 0]
def sLZ_17_r5 : List ℤ := [-39327546200, 1488344338, 17964408696, 5962739919, -17641737158, 17179869184, 0, 0, 0]
def sLZ_17_r6 : List ℤ := [-28429691550, 9746447401, 12204488756, 2844566634, -9407180969, 13027891804, 17179869184, 0, 0]
def sLZ_17_r7 : List ℤ := [21525257538, 13615456771, 710949236, -2012236676, 10124746887, 568837256, 910429568, 17179869184, 0]
def sLZ_17_r8 : List ℤ := [62445064821, 4405160485, 20219382485, 4760893536, 9368578987, 1525121589, 1696114774, 5406454842, 17179869184]
def sLZ_17_arr : List (List ℤ) := [sLZ_17_r0, sLZ_17_r1, sLZ_17_r2, sLZ_17_r3, sLZ_17_r4, sLZ_17_r5, sLZ_17_r6, sLZ_17_r7, sLZ_17_r8]
def sDZ_17_arr : List ℤ := [310509, 281210, 1311065, 209560, 200126, 1136269, 138009, 93822, 182309]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_17 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨17, by omega⟩ r c : ℚ) / (sjDen ⟨17, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 21856005736901362055948763870693661266941679641769647747187394177408479373959228666249278159585280000000000000000000000 17179869184 17179869184
      (fun i j : Fin 9 => matAt 17 sjMat8 (sIdx_17 i) (sIdx_17 j))
      (fun i j : Fin 9 => (sLZ_17_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => sDZ_17_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨17, by omega⟩) 17179869184 17179869184
      (fun i j : Fin 9 => sjNum ⟨17, by omega⟩ (sIdx_17 i) (sIdx_17 j))
      (fun i j : Fin 9 => (sLZ_17_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => sDZ_17_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨17, by omega⟩ = 21856005736901362055948763870693661266941679641769647747187394177408479373959228666249278159585280000000000000000000000 := rfl; have h2 : sjNum ⟨17, by omega⟩ = matAt 17 sjMat8 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_17 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 9).any (fun i => sIdx_17 i == r)) ||
         !((List.finRange 9).any (fun i => sIdx_17 i == c))
      then matAt 17 sjMat8 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 9).any (fun i => sIdx_17 i == r)) ||
         !((List.finRange 9).any (fun i => sIdx_17 i == c))
      then sjNum ⟨17, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨17, by omega⟩ = matAt 17 sjMat8 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_17 ∨ c ∉ Set.range sIdx_17) →
      (((sjNum ⟨17, by omega⟩ r c : ℚ) / (sjDen ⟨17, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 9).any (fun i => sIdx_17 i == r)) ||
        !((List.finRange 9).any (fun i => sIdx_17 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_17 hinj _ hsupp hsub

def sIdx_27 : Fin 14 → Fin 34 := fun i => ([⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_27_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_27_r1 : List ℤ := [-5088455539, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_27_r2 : List ℤ := [-6643592623, 27310217777, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_27_r3 : List ℤ := [-8957051958, 35226321587, 10383660814, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_27_r4 : List ℤ := [2353593690, 17692614599, 5963120929, 1475653026, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_27_r5 : List ℤ := [-2225508958, -12058406814, -6158078168, 1167968452, -1688486796, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_27_r6 : List ℤ := [374047577, -8623099964, -3736993230, 454002410, -481846248, 2807939036, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def sLZ_27_r7 : List ℤ := [2390413442, -10674912291, -3699678381, 105359985, 226348406, 1363648217, 774136600, 8589934592, 0, 0, 0, 0, 0, 0]
def sLZ_27_r8 : List ℤ := [2570208003, -11662267503, -3899790600, -8238113, 183787732, 1106434171, 698556709, 1378826449, 8589934592, 0, 0, 0, 0, 0]
def sLZ_27_r9 : List ℤ := [4086268010, -1630100844, 196835728, -175004862, 1714363679, -1228419038, -209627497, 528449139, 630000416, 8589934592, 0, 0, 0, 0]
def sLZ_27_r10 : List ℤ := [3070650292, 3967957485, 1916698926, -85099211, 1692952386, -1351122925, -413836465, -305655707, -383658014, 1194237705, 8589934592, 0, 0, 0]
def sLZ_27_r11 : List ℤ := [-1890347972, 3916017324, 693109731, 231502563, -620357235, 1030545715, 143326155, -1020803507, -1300766958, -1313701882, 966900484, 8589934592, 0, 0]
def sLZ_27_r12 : List ℤ := [5052032842, 10518863849, 4778108726, -166497080, 3232460940, -3190587040, -1043274739, -603929520, -681700913, 2354966346, 6981991179, -251759998, 8589934592, 0]
def sLZ_27_r13 : List ℤ := [-66151894, -13689666761, -3401932145, -2438488814, -3176407186, -2710255753, -1338555430, -1415872309, -1330359461, -1517005698, -1769512269, 3417158951, -648917652, 8589934592]
def sLZ_27_arr : List (List ℤ) := [sLZ_27_r0, sLZ_27_r1, sLZ_27_r2, sLZ_27_r3, sLZ_27_r4, sLZ_27_r5, sLZ_27_r6, sLZ_27_r7, sLZ_27_r8, sLZ_27_r9, sLZ_27_r10, sLZ_27_r11, sLZ_27_r12, sLZ_27_r13]
def sDZ_27_arr : List ℤ := [2221269, 225019, 2284115, 123086, 95294, 162266, 61827, 62940, 53234, 31902, 12466, 4802, 18151, 171615]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_27 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨27, by omega⟩ r c : ℚ) / (sjDen ⟨27, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 33564573693900385412015658119454111858963422280221922415332455032563006612560663701408895928950457801498363739221302226179850240000000000000000000000 8589934592 8589934592
      (fun i j : Fin 14 => matAt 27 sjMat13 (sIdx_27 i) (sIdx_27 j))
      (fun i j : Fin 14 => (sLZ_27_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => sDZ_27_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨27, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 14 => sjNum ⟨27, by omega⟩ (sIdx_27 i) (sIdx_27 j))
      (fun i j : Fin 14 => (sLZ_27_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => sDZ_27_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨27, by omega⟩ = 33564573693900385412015658119454111858963422280221922415332455032563006612560663701408895928950457801498363739221302226179850240000000000000000000000 := rfl; have h2 : sjNum ⟨27, by omega⟩ = matAt 27 sjMat13 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_27 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 14).any (fun i => sIdx_27 i == r)) ||
         !((List.finRange 14).any (fun i => sIdx_27 i == c))
      then matAt 27 sjMat13 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 14).any (fun i => sIdx_27 i == r)) ||
         !((List.finRange 14).any (fun i => sIdx_27 i == c))
      then sjNum ⟨27, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨27, by omega⟩ = matAt 27 sjMat13 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_27 ∨ c ∉ Set.range sIdx_27) →
      (((sjNum ⟨27, by omega⟩ r c : ℚ) / (sjDen ⟨27, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 14).any (fun i => sIdx_27 i == r)) ||
        !((List.finRange 14).any (fun i => sIdx_27 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_27 hinj _ hsupp hsub

def sIdx_37 : Fin 16 → Fin 34 := fun i => ([⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_37_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_37_r1 : List ℤ := [-1954628039, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_37_r2 : List ℤ := [-5115925179, 1719984352, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_37_r3 : List ℤ := [718481792, -1394987855, -3629168556, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_37_r4 : List ℤ := [8105786921, -745628883, -11713441243, 3588996566, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_37_r5 : List ℤ := [231507034, -534446965, 9829744585, -6888460957, -3498052076, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_37_r6 : List ℤ := [-4526460847, 23229988566, 6605008673, -9815532176, 2380978111, -1992666554, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_37_r7 : List ℤ := [-3717018071, -16909419960, -959922493, 13664986376, 405754152, -5892282380, -6530488238, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_37_r8 : List ℤ := [-4380512537, 15297632212, -5493638912, 7608721643, 8987715421, -15835789300, 4027089253, 3997601805, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def sLZ_37_r9 : List ℤ := [-1988659960, -19997219654, 7544418449, 8057532536, -2949804191, 1083490830, -7399908819, 7319836038, -799230205, 8589934592, 0, 0, 0, 0, 0, 0]
def sLZ_37_r10 : List ℤ := [-3833662338, 22607487939, -5756691431, -23275569213, -7378647931, 14215309143, 9883904723, -20299506044, -7763376006, -5541475156, 8589934592, 0, 0, 0, 0, 0]
def sLZ_37_r11 : List ℤ := [-83750957, 8077942894, -798847820, -16693122052, -7362794468, 14128970001, 4432656562, -13090320722, -6552710677, -2931219648, 3972349736, 8589934592, 0, 0, 0, 0]
def sLZ_37_r12 : List ℤ := [-2344864748, -6598033877, 9057312629, 3179548342, -553566987, -769625486, -2973308706, 5495248520, 1361899998, 1801750839, -1558760549, -693962325, 8589934592, 0, 0, 0]
def sLZ_37_r13 : List ℤ := [-3778143632, -4899683255, -4814456243, 15921665293, 6300183297, -14364903467, -2975850844, 8971269530, 4468477669, 1015363502, -1576333162, -1286665636, 81305650, 8589934592, 0, 0]
def sLZ_37_r14 : List ℤ := [7692976772, 4370759650, 325073317, -5373102440, 1011116022, 3381386510, 1868846404, -1428208564, 943814223, 637388411, -1471862651, -496800277, 63413576, -617704509, 8589934592, 0]
def sLZ_37_r15 : List ℤ := [-1372649387, 7527401092, 6163436840, -3508970078, 999738870, -650096362, 2197862369, 554409184, 1944901658, 456394415, -881386311, -548410181, 486788081, 17136224, 1008893886, 8589934592]
def sLZ_37_arr : List (List ℤ) := [sLZ_37_r0, sLZ_37_r1, sLZ_37_r2, sLZ_37_r3, sLZ_37_r4, sLZ_37_r5, sLZ_37_r6, sLZ_37_r7, sLZ_37_r8, sLZ_37_r9, sLZ_37_r10, sLZ_37_r11, sLZ_37_r12, sLZ_37_r13, sLZ_37_r14, sLZ_37_r15]
def sDZ_37_arr : List ℤ := [6705639, 890772, 1578074, 50711, 196075, 151641, 1106737, 244857, 313603, 169649, 586952, 171975, 118874, 139390, 42910, 162472]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_37 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨37, by omega⟩ r c : ℚ) / (sjDen ⟨37, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 2328904071849284747859003992701441957290284014186144162763156291505542087263015521955134845488202912546144275885673419735571921633280000000000000000000000 8589934592 8589934592
      (fun i j : Fin 16 => matAt 37 sjMat18 (sIdx_37 i) (sIdx_37 j))
      (fun i j : Fin 16 => (sLZ_37_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => sDZ_37_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨37, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 16 => sjNum ⟨37, by omega⟩ (sIdx_37 i) (sIdx_37 j))
      (fun i j : Fin 16 => (sLZ_37_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => sDZ_37_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨37, by omega⟩ = 2328904071849284747859003992701441957290284014186144162763156291505542087263015521955134845488202912546144275885673419735571921633280000000000000000000000 := rfl; have h2 : sjNum ⟨37, by omega⟩ = matAt 37 sjMat18 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_37 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 16).any (fun i => sIdx_37 i == r)) ||
         !((List.finRange 16).any (fun i => sIdx_37 i == c))
      then matAt 37 sjMat18 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 16).any (fun i => sIdx_37 i == r)) ||
         !((List.finRange 16).any (fun i => sIdx_37 i == c))
      then sjNum ⟨37, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨37, by omega⟩ = matAt 37 sjMat18 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_37 ∨ c ∉ Set.range sIdx_37) →
      (((sjNum ⟨37, by omega⟩ r c : ℚ) / (sjDen ⟨37, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 16).any (fun i => sIdx_37 i == r)) ||
        !((List.finRange 16).any (fun i => sIdx_37 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_37 hinj _ hsupp hsub

def sIdx_47 : Fin 14 → Fin 34 := fun i => ([⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_47_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_47_r1 : List ℤ := [6318998505, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_47_r2 : List ℤ := [-11897564141, -2625325579, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_47_r3 : List ℤ := [-1119883828, -191420020, 1570774961, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_47_r4 : List ℤ := [2400191169, 11358032131, 990874029, 2123636221, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_47_r5 : List ℤ := [-5039378524, -15346427460, 5243202789, -1284668534, -5304825125, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_47_r6 : List ℤ := [-14745249888, -19699838764, -2652982061, 4773019508, -5476075997, 1501426483, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def sLZ_47_r7 : List ℤ := [-7368293566, -2464918438, 6354051291, 23099579499, -2775885952, -241467461, 3221158085, 8589934592, 0, 0, 0, 0, 0, 0]
def sLZ_47_r8 : List ℤ := [-1176589294, 4169109387, 9112041458, 22404992031, 65091523, 372762334, -544481423, 5652086044, 8589934592, 0, 0, 0, 0, 0]
def sLZ_47_r9 : List ℤ := [3011923696, 7154344481, 1606540831, 14053551213, 1030540477, -2174870780, 397348286, 4003699338, 3571266673, 8589934592, 0, 0, 0, 0]
def sLZ_47_r10 : List ℤ := [-3652321908, -15218355182, -546104915, -28483702730, -3206448290, 6231219659, -2272978433, -7260729192, -6417353536, -6531222601, 8589934592, 0, 0, 0]
def sLZ_47_r11 : List ℤ := [-2514130985, 618135939, -3473354111, -30953658471, 2707593940, 547526490, -3926833758, -7696759181, -7827032713, -4371152893, 2637616602, 8589934592, 0, 0]
def sLZ_47_r12 : List ℤ := [5172122592, 15573333596, 4782081699, -6988656465, 6087305631, -1009787111, -6982997493, -2125058061, 307786628, -2348952779, 1194958630, 2496664979, 8589934592, 0]
def sLZ_47_r13 : List ℤ := [6278536315, -3788846745, -3960103609, -8416313649, -2084800510, 1464909105, -27895273, -1269042440, -2397031471, 20969816, 741458480, -1172146845, -897982314, 8589934592]
def sLZ_47_arr : List (List ℤ) := [sLZ_47_r0, sLZ_47_r1, sLZ_47_r2, sLZ_47_r3, sLZ_47_r4, sLZ_47_r5, sLZ_47_r6, sLZ_47_r7, sLZ_47_r8, sLZ_47_r9, sLZ_47_r10, sLZ_47_r11, sLZ_47_r12, sLZ_47_r13]
def sDZ_47_arr : List ℤ := [2872593, 516590, 1199613, 141118, 448678, 430180, 422022, 1071694, 169993, 89951, 195047, 170148, 260155, 53134]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_47 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨47, by omega⟩ r c : ℚ) / (sjDen ⟨47, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 34142066195147183188253794551021321156833221242839459596084370986227304014809607626340274316014250108432490654977117902602240000000000000000000000 8589934592 8589934592
      (fun i j : Fin 14 => matAt 47 sjMat23 (sIdx_47 i) (sIdx_47 j))
      (fun i j : Fin 14 => (sLZ_47_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => sDZ_47_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨47, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 14 => sjNum ⟨47, by omega⟩ (sIdx_47 i) (sIdx_47 j))
      (fun i j : Fin 14 => (sLZ_47_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => sDZ_47_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨47, by omega⟩ = 34142066195147183188253794551021321156833221242839459596084370986227304014809607626340274316014250108432490654977117902602240000000000000000000000 := rfl; have h2 : sjNum ⟨47, by omega⟩ = matAt 47 sjMat23 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_47 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 14).any (fun i => sIdx_47 i == r)) ||
         !((List.finRange 14).any (fun i => sIdx_47 i == c))
      then matAt 47 sjMat23 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 14).any (fun i => sIdx_47 i == r)) ||
         !((List.finRange 14).any (fun i => sIdx_47 i == c))
      then sjNum ⟨47, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨47, by omega⟩ = matAt 47 sjMat23 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_47 ∨ c ∉ Set.range sIdx_47) →
      (((sjNum ⟨47, by omega⟩ r c : ℚ) / (sjDen ⟨47, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 14).any (fun i => sIdx_47 i == r)) ||
        !((List.finRange 14).any (fun i => sIdx_47 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_47 hinj _ hsupp hsub

def sIdx_57 : Fin 11 → Fin 34 := fun i => ([⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_57_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_57_r1 : List ℤ := [-1123625027, 4294967296, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_57_r2 : List ℤ := [-3124024127, -4171471745, 4294967296, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_57_r3 : List ℤ := [3681630274, 2481488227, -879616134, 4294967296, 0, 0, 0, 0, 0, 0, 0]
def sLZ_57_r4 : List ℤ := [-737322811, -3446226746, 709972360, -816205073, 4294967296, 0, 0, 0, 0, 0, 0]
def sLZ_57_r5 : List ℤ := [-3967904022, 887459460, 310395165, -639558780, -598366564, 4294967296, 0, 0, 0, 0, 0]
def sLZ_57_r6 : List ℤ := [-749893195, 4498617547, -730312086, 694320464, -3282916034, 260237419, 4294967296, 0, 0, 0, 0]
def sLZ_57_r7 : List ℤ := [115114760, -884055102, 130058467, -197912035, 991669349, -177842825, -431765872, 4294967296, 0, 0, 0]
def sLZ_57_r8 : List ℤ := [174140646, 2216299733, -414306858, 484774686, -1827346540, 124716471, 1061832710, -233121517, 4294967296, 0, 0]
def sLZ_57_r9 : List ℤ := [2703856099, 839842515, -469282478, 724633039, -756635614, -333629485, -221922536, 36876500, 18650469, 4294967296, 0]
def sLZ_57_r10 : List ℤ := [117395323, 1703562560, -322730549, 349374699, -1279279830, 50663807, 835981578, -33018890, 28699974, 66527265, 4294967296]
def sLZ_57_arr : List (List ℤ) := [sLZ_57_r0, sLZ_57_r1, sLZ_57_r2, sLZ_57_r3, sLZ_57_r4, sLZ_57_r5, sLZ_57_r6, sLZ_57_r7, sLZ_57_r8, sLZ_57_r9, sLZ_57_r10]
def sDZ_57_arr : List ℤ := [2130161, 3154666, 174130, 78898, 22025, 109226, 17550, 58075, 123768, 34487, 82820]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_57 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨57, by omega⟩ r c : ℚ) / (sjDen ⟨57, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 46892287132427957365702100032480694960337882305710640330406849497227685445581013555426269365756600646848185630720000000000000000000000 4294967296 4294967296
      (fun i j : Fin 11 => matAt 57 sjMat28 (sIdx_57 i) (sIdx_57 j))
      (fun i j : Fin 11 => (sLZ_57_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => sDZ_57_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨57, by omega⟩) 4294967296 4294967296
      (fun i j : Fin 11 => sjNum ⟨57, by omega⟩ (sIdx_57 i) (sIdx_57 j))
      (fun i j : Fin 11 => (sLZ_57_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => sDZ_57_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨57, by omega⟩ = 46892287132427957365702100032480694960337882305710640330406849497227685445581013555426269365756600646848185630720000000000000000000000 := rfl; have h2 : sjNum ⟨57, by omega⟩ = matAt 57 sjMat28 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_57 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 11).any (fun i => sIdx_57 i == r)) ||
         !((List.finRange 11).any (fun i => sIdx_57 i == c))
      then matAt 57 sjMat28 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 11).any (fun i => sIdx_57 i == r)) ||
         !((List.finRange 11).any (fun i => sIdx_57 i == c))
      then sjNum ⟨57, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨57, by omega⟩ = matAt 57 sjMat28 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_57 ∨ c ∉ Set.range sIdx_57) →
      (((sjNum ⟨57, by omega⟩ r c : ℚ) / (sjDen ⟨57, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 11).any (fun i => sIdx_57 i == r)) ||
        !((List.finRange 11).any (fun i => sIdx_57 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_57 hinj _ hsupp hsub

def sIdx_67 : Fin 9 → Fin 34 := fun i => ([⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_67_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_67_r1 : List ℤ := [-1070895252, 4294967296, 0, 0, 0, 0, 0, 0, 0]
def sLZ_67_r2 : List ℤ := [-1876311827, 138536008, 4294967296, 0, 0, 0, 0, 0, 0]
def sLZ_67_r3 : List ℤ := [1816264072, -133969935, -143735228, 4294967296, 0, 0, 0, 0, 0]
def sLZ_67_r4 : List ℤ := [-5749905378, 423811340, 454938659, -2421090361, 4294967296, 0, 0, 0, 0]
def sLZ_67_r5 : List ℤ := [-5338228413, 393816724, 422342425, -2246422318, 974630288, 4294967296, 0, 0, 0]
def sLZ_67_r6 : List ℤ := [-625897775, 46143200, 49472288, -263386743, 114334747, 297282991, 4294967296, 0, 0]
def sLZ_67_r7 : List ℤ := [2072101905, -152595019, -163903245, 872701125, -378870747, -983978722, -16561536, 4294967296, 0]
def sLZ_67_r8 : List ℤ := [1496481103, -110683014, -118595041, 629420617, -273014648, -711233844, -11874681, 81553639, 4294967296]
def sLZ_67_arr : List (List ℤ) := [sLZ_67_r0, sLZ_67_r1, sLZ_67_r2, sLZ_67_r3, sLZ_67_r4, sLZ_67_r5, sLZ_67_r6, sLZ_67_r7, sLZ_67_r8]
def sDZ_67_arr : List ℤ := [3741834, 76095, 122044, 21443, 128613, 34671, 99064, 47707, 166531]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_67 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨67, by omega⟩ r c : ℚ) / (sjDen ⟨67, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 10356046022655388916504839568885010378766090551943099115236184492985432519662138462209080508792458003065969049600000000000000000000 4294967296 4294967296
      (fun i j : Fin 9 => matAt 67 sjMat33 (sIdx_67 i) (sIdx_67 j))
      (fun i j : Fin 9 => (sLZ_67_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => sDZ_67_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨67, by omega⟩) 4294967296 4294967296
      (fun i j : Fin 9 => sjNum ⟨67, by omega⟩ (sIdx_67 i) (sIdx_67 j))
      (fun i j : Fin 9 => (sLZ_67_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => sDZ_67_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨67, by omega⟩ = 10356046022655388916504839568885010378766090551943099115236184492985432519662138462209080508792458003065969049600000000000000000000 := rfl; have h2 : sjNum ⟨67, by omega⟩ = matAt 67 sjMat33 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_67 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 9).any (fun i => sIdx_67 i == r)) ||
         !((List.finRange 9).any (fun i => sIdx_67 i == c))
      then matAt 67 sjMat33 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 9).any (fun i => sIdx_67 i == r)) ||
         !((List.finRange 9).any (fun i => sIdx_67 i == c))
      then sjNum ⟨67, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨67, by omega⟩ = matAt 67 sjMat33 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_67 ∨ c ∉ Set.range sIdx_67) →
      (((sjNum ⟨67, by omega⟩ r c : ℚ) / (sjDen ⟨67, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 9).any (fun i => sIdx_67 i == r)) ||
        !((List.finRange 9).any (fun i => sIdx_67 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_67 hinj _ hsupp hsub

def sIdx_77 : Fin 6 → Fin 34 := fun i => ([⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_77_r0 : List ℤ := [2147483648, 0, 0, 0, 0, 0]
def sLZ_77_r1 : List ℤ := [-3137082068, 2147483648, 0, 0, 0, 0]
def sLZ_77_r2 : List ℤ := [7096381532, -4220902579, 2147483648, 0, 0, 0]
def sLZ_77_r3 : List ℤ := [-15876304027, 9443158141, -3432686601, 2147483648, 0, 0]
def sLZ_77_r4 : List ℤ := [-2736276091, 1627531485, -591625392, 212323037, 2147483648, 0]
def sLZ_77_r5 : List ℤ := [-234855055, 139696214, -50776354, 18225994, 4523294, 2147483648]
def sLZ_77_arr : List (List ℤ) := [sLZ_77_r0, sLZ_77_r1, sLZ_77_r2, sLZ_77_r3, sLZ_77_r4, sLZ_77_r5]
def sDZ_77_arr : List ℤ := [196393, 173593, 141636, 252129, 74954, 34308]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_77 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨77, by omega⟩ r c : ℚ) / (sjDen ⟨77, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 1544131087575092383937554014360958705619363302269794385443667069197543802051412233841497047370301440000000000000000000 2147483648 2147483648
      (fun i j : Fin 6 => matAt 77 sjMat38 (sIdx_77 i) (sIdx_77 j))
      (fun i j : Fin 6 => (sLZ_77_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => sDZ_77_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨77, by omega⟩) 2147483648 2147483648
      (fun i j : Fin 6 => sjNum ⟨77, by omega⟩ (sIdx_77 i) (sIdx_77 j))
      (fun i j : Fin 6 => (sLZ_77_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => sDZ_77_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨77, by omega⟩ = 1544131087575092383937554014360958705619363302269794385443667069197543802051412233841497047370301440000000000000000000 := rfl; have h2 : sjNum ⟨77, by omega⟩ = matAt 77 sjMat38 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_77 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 6).any (fun i => sIdx_77 i == r)) ||
         !((List.finRange 6).any (fun i => sIdx_77 i == c))
      then matAt 77 sjMat38 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 6).any (fun i => sIdx_77 i == r)) ||
         !((List.finRange 6).any (fun i => sIdx_77 i == c))
      then sjNum ⟨77, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨77, by omega⟩ = matAt 77 sjMat38 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_77 ∨ c ∉ Set.range sIdx_77) →
      (((sjNum ⟨77, by omega⟩ r c : ℚ) / (sjDen ⟨77, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 6).any (fun i => sIdx_77 i == r)) ||
        !((List.finRange 6).any (fun i => sIdx_77 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_77 hinj _ hsupp hsub

def sIdx_87 : Fin 4 → Fin 34 := fun i => ([⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_87_r0 : List ℤ := [1073741824, 0, 0, 0]
def sLZ_87_r1 : List ℤ := [15384, 1073741824, 0, 0]
def sLZ_87_r2 : List ℤ := [-12827, 9038, 1073741824, 0]
def sLZ_87_r3 : List ℤ := [-51830, -29629, 4355, 1073741824]
def sLZ_87_arr : List (List ℤ) := [sLZ_87_r0, sLZ_87_r1, sLZ_87_r2, sLZ_87_r3]
def sDZ_87_arr : List ℤ := [31908, 37958, 65578, 24725]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_87 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨87, by omega⟩ r c : ℚ) / (sjDen ⟨87, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 747311899625775195891307378735854900786025959952629946526873812205043189567248319479808000000000000000000 1073741824 1073741824
      (fun i j : Fin 4 => matAt 87 sjMat43 (sIdx_87 i) (sIdx_87 j))
      (fun i j : Fin 4 => (sLZ_87_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => sDZ_87_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨87, by omega⟩) 1073741824 1073741824
      (fun i j : Fin 4 => sjNum ⟨87, by omega⟩ (sIdx_87 i) (sIdx_87 j))
      (fun i j : Fin 4 => (sLZ_87_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => sDZ_87_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨87, by omega⟩ = 747311899625775195891307378735854900786025959952629946526873812205043189567248319479808000000000000000000 := rfl; have h2 : sjNum ⟨87, by omega⟩ = matAt 87 sjMat43 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_87 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 4).any (fun i => sIdx_87 i == r)) ||
         !((List.finRange 4).any (fun i => sIdx_87 i == c))
      then matAt 87 sjMat43 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 4).any (fun i => sIdx_87 i == r)) ||
         !((List.finRange 4).any (fun i => sIdx_87 i == c))
      then sjNum ⟨87, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨87, by omega⟩ = matAt 87 sjMat43 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_87 ∨ c ∉ Set.range sIdx_87) →
      (((sjNum ⟨87, by omega⟩ r c : ℚ) / (sjDen ⟨87, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 4).any (fun i => sIdx_87 i == r)) ||
        !((List.finRange 4).any (fun i => sIdx_87 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_87 hinj _ hsupp hsub

def sIdx_97 : Fin 1 → Fin 34 := fun i => ([⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_97_r0 : List ℤ := [268435456]
def sLZ_97_arr : List (List ℤ) := [sLZ_97_r0]
def sDZ_97_arr : List ℤ := [6734]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_97 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨97, by omega⟩ r c : ℚ) / (sjDen ⟨97, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 93678765107346362764720684379891976650931764041307346056592594862080000000000000000 268435456 268435456
      (fun i j : Fin 1 => matAt 97 sjMat48 (sIdx_97 i) (sIdx_97 j))
      (fun i j : Fin 1 => (sLZ_97_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => sDZ_97_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨97, by omega⟩) 268435456 268435456
      (fun i j : Fin 1 => sjNum ⟨97, by omega⟩ (sIdx_97 i) (sIdx_97 j))
      (fun i j : Fin 1 => (sLZ_97_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => sDZ_97_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨97, by omega⟩ = 93678765107346362764720684379891976650931764041307346056592594862080000000000000000 := rfl; have h2 : sjNum ⟨97, by omega⟩ = matAt 97 sjMat48 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_97 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 1).any (fun i => sIdx_97 i == r)) ||
         !((List.finRange 1).any (fun i => sIdx_97 i == c))
      then matAt 97 sjMat48 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 1).any (fun i => sIdx_97 i == r)) ||
         !((List.finRange 1).any (fun i => sIdx_97 i == c))
      then sjNum ⟨97, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨97, by omega⟩ = matAt 97 sjMat48 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_97 ∨ c ∉ Set.range sIdx_97) →
      (((sjNum ⟨97, by omega⟩ r c : ℚ) / (sjDen ⟨97, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 1).any (fun i => sIdx_97 i == r)) ||
        !((List.finRange 1).any (fun i => sIdx_97 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_97 hinj _ hsupp hsub

end PIQEC.Lower.N33
