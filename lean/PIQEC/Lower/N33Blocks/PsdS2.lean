import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

def sIdx_5 : Fin 3 → Fin 34 := fun i => ([⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_5_r0 : List ℤ := [8589934592, 0, 0]
def sLZ_5_r1 : List ℤ := [-13367565357, 8589934592, 0]
def sLZ_5_r2 : List ℤ := [-6088848661, 3759213777, 8589934592]
def sLZ_5_arr : List (List ℤ) := [sLZ_5_r0, sLZ_5_r1, sLZ_5_r2]
def sDZ_5_arr : List ℤ := [35024, 206508, 19579]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_5 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨5, by omega⟩ r c : ℚ) / (sjDen ⟨5, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 92703189411042986168371129677087680710749328945764673471540811853201408000000000000000000 8589934592 8589934592
      (fun i j : Fin 3 => matAt 5 sjMat2 (sIdx_5 i) (sIdx_5 j))
      (fun i j : Fin 3 => (sLZ_5_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => sDZ_5_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨5, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 3 => sjNum ⟨5, by omega⟩ (sIdx_5 i) (sIdx_5 j))
      (fun i j : Fin 3 => (sLZ_5_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => sDZ_5_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨5, by omega⟩ = 92703189411042986168371129677087680710749328945764673471540811853201408000000000000000000 := rfl; have h2 : sjNum ⟨5, by omega⟩ = matAt 5 sjMat2 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_5 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 3).any (fun i => sIdx_5 i == r)) ||
         !((List.finRange 3).any (fun i => sIdx_5 i == c))
      then matAt 5 sjMat2 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 3).any (fun i => sIdx_5 i == r)) ||
         !((List.finRange 3).any (fun i => sIdx_5 i == c))
      then sjNum ⟨5, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨5, by omega⟩ = matAt 5 sjMat2 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_5 ∨ c ∉ Set.range sIdx_5) →
      (((sjNum ⟨5, by omega⟩ r c : ℚ) / (sjDen ⟨5, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 3).any (fun i => sIdx_5 i == r)) ||
        !((List.finRange 3).any (fun i => sIdx_5 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_5 hinj _ hsupp hsub

def sIdx_15 : Fin 8 → Fin 34 := fun i => ([⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_15_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0]
def sLZ_15_r1 : List ℤ := [-73091979, 8589934592, 0, 0, 0, 0, 0, 0]
def sLZ_15_r2 : List ℤ := [2589007968, -415740372, 8589934592, 0, 0, 0, 0, 0]
def sLZ_15_r3 : List ℤ := [4585648627, 299449348, 2117922246, 8589934592, 0, 0, 0, 0]
def sLZ_15_r4 : List ℤ := [1292328863, -778042188, 4040020665, -1097081524, 8589934592, 0, 0, 0]
def sLZ_15_r5 : List ℤ := [2027894497, 466946063, -403962623, 2382508073, -4063534586, 8589934592, 0, 0]
def sLZ_15_r6 : List ℤ := [5855034697, -850407294, 7613878263, 1530392823, 8418560791, 662903697, 8589934592, 0]
def sLZ_15_r7 : List ℤ := [-2473863115, 30390961, -1907630713, -1447368759, -563051043, -457160623, -651517360, 8589934592]
def sLZ_15_arr : List (List ℤ) := [sLZ_15_r0, sLZ_15_r1, sLZ_15_r2, sLZ_15_r3, sLZ_15_r4, sLZ_15_r5, sLZ_15_r6, sLZ_15_r7]
def sDZ_15_arr : List ℤ := [1371272, 36072, 30256, 64810, 18913, 68488, 76995, 23003]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_15 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨15, by omega⟩ r c : ℚ) / (sjDen ⟨15, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 302494437250933028193010248332979617899376939376740210820385909858706560975426397651557416960000000000000000000000 8589934592 8589934592
      (fun i j : Fin 8 => matAt 15 sjMat7 (sIdx_15 i) (sIdx_15 j))
      (fun i j : Fin 8 => (sLZ_15_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => sDZ_15_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨15, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 8 => sjNum ⟨15, by omega⟩ (sIdx_15 i) (sIdx_15 j))
      (fun i j : Fin 8 => (sLZ_15_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => sDZ_15_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨15, by omega⟩ = 302494437250933028193010248332979617899376939376740210820385909858706560975426397651557416960000000000000000000000 := rfl; have h2 : sjNum ⟨15, by omega⟩ = matAt 15 sjMat7 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_15 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 8).any (fun i => sIdx_15 i == r)) ||
         !((List.finRange 8).any (fun i => sIdx_15 i == c))
      then matAt 15 sjMat7 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 8).any (fun i => sIdx_15 i == r)) ||
         !((List.finRange 8).any (fun i => sIdx_15 i == c))
      then sjNum ⟨15, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨15, by omega⟩ = matAt 15 sjMat7 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_15 ∨ c ∉ Set.range sIdx_15) →
      (((sjNum ⟨15, by omega⟩ r c : ℚ) / (sjDen ⟨15, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 8).any (fun i => sIdx_15 i == r)) ||
        !((List.finRange 8).any (fun i => sIdx_15 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_15 hinj _ hsupp hsub

def sIdx_25 : Fin 13 → Fin 34 := fun i => ([⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_25_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_25_r1 : List ℤ := [1363808895, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_25_r2 : List ℤ := [6639940888, -9067417601, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_25_r3 : List ℤ := [-9849494844, -1542518971, 8974528842, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_25_r4 : List ℤ := [-3572213191, -30758763665, 14587972585, 11577196594, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_25_r5 : List ℤ := [-4987403299, 15894360935, 8462783137, 17669613800, -1365552380, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def sLZ_25_r6 : List ℤ := [120716400, -21601964858, 4135016605, -919780411, 6532872659, -4196943219, 17179869184, 0, 0, 0, 0, 0, 0]
def sLZ_25_r7 : List ℤ := [-6682033283, 3925978326, -2994786898, 1326306822, -1467540323, 60098197, -450705901, 17179869184, 0, 0, 0, 0, 0]
def sLZ_25_r8 : List ℤ := [-8652751495, 17206702823, -18859882131, -13353798001, -9076694928, -5100044474, -1420111049, 4265502569, 17179869184, 0, 0, 0, 0]
def sLZ_25_r9 : List ℤ := [2272488833, -17803668947, -8864238833, -17080657540, 1870807884, -10947927816, 3212722764, 743881776, 3061961697, 17179869184, 0, 0, 0]
def sLZ_25_r10 : List ℤ := [2242924037, -2086905161, 619331141, -1125577533, 577796750, -483184604, 287739050, -585895370, -623799045, 217765895, 17179869184, 0, 0]
def sLZ_25_r11 : List ℤ := [-201963013, -8911520909, 15388993900, 16572708962, 6500084848, 6430398053, 335558920, -1814949789, -4750706672, -2682300649, 578446221, 17179869184, 0]
def sLZ_25_r12 : List ℤ := [3520302958, 1295158284, 8810328840, 9096078224, 1937787933, 5297399523, -718733088, -1951350807, -3737607487, -2356018986, 1386173736, 3029005892, 17179869184]
def sLZ_25_arr : List (List ℤ) := [sLZ_25_r0, sLZ_25_r1, sLZ_25_r2, sLZ_25_r3, sLZ_25_r4, sLZ_25_r5, sLZ_25_r6, sLZ_25_r7, sLZ_25_r8, sLZ_25_r9, sLZ_25_r10, sLZ_25_r11, sLZ_25_r12]
def sDZ_25_arr : List ℤ := [10609867, 2403566, 335957, 3411562, 548687, 513942, 290847, 298575, 487488, 400048, 42927, 204219, 75798]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_25 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨25, by omega⟩ r c : ℚ) / (sjDen ⟨25, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 14961785731235547572890765063030265272475203130588665025568364091150083493977826242127369580020074445116758485033287680000000000000000000000 17179869184 17179869184
      (fun i j : Fin 13 => matAt 25 sjMat12 (sIdx_25 i) (sIdx_25 j))
      (fun i j : Fin 13 => (sLZ_25_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => sDZ_25_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨25, by omega⟩) 17179869184 17179869184
      (fun i j : Fin 13 => sjNum ⟨25, by omega⟩ (sIdx_25 i) (sIdx_25 j))
      (fun i j : Fin 13 => (sLZ_25_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => sDZ_25_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨25, by omega⟩ = 14961785731235547572890765063030265272475203130588665025568364091150083493977826242127369580020074445116758485033287680000000000000000000000 := rfl; have h2 : sjNum ⟨25, by omega⟩ = matAt 25 sjMat12 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_25 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 13).any (fun i => sIdx_25 i == r)) ||
         !((List.finRange 13).any (fun i => sIdx_25 i == c))
      then matAt 25 sjMat12 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 13).any (fun i => sIdx_25 i == r)) ||
         !((List.finRange 13).any (fun i => sIdx_25 i == c))
      then sjNum ⟨25, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨25, by omega⟩ = matAt 25 sjMat12 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_25 ∨ c ∉ Set.range sIdx_25) →
      (((sjNum ⟨25, by omega⟩ r c : ℚ) / (sjDen ⟨25, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 13).any (fun i => sIdx_25 i == r)) ||
        !((List.finRange 13).any (fun i => sIdx_25 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_25 hinj _ hsupp hsub

def sIdx_35 : Fin 17 → Fin 34 := fun i => ([⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_35_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_35_r1 : List ℤ := [-1429061947, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_35_r2 : List ℤ := [-4631514627, -32611215470, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_35_r3 : List ℤ := [-3389363597, -5420203018, 1434826597, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_35_r4 : List ℤ := [-8772454, 8178201137, -6154546005, 6823947545, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_35_r5 : List ℤ := [7660503804, 7281358111, 2750066393, -28223308331, -9653739525, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_35_r6 : List ℤ := [1838861430, -13239077742, 12969736499, -32907328486, -16384799573, 8024401154, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_35_r7 : List ℤ := [-5183185644, -3500921393, 4199249563, 11824739514, 1690782944, -2339771416, -1626343501, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_35_r8 : List ℤ := [-7937019863, -27078258777, 723165042, -30305170890, -12739415060, 7262983578, 13338793096, -9424014623, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_35_r9 : List ℤ := [-2012586729, -11836013094, -457964329, 12647350165, 4194841762, -2843922889, -2915324725, 2709574925, -425435057, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def sLZ_35_r10 : List ℤ := [-1366183996, -5219150315, 2462522710, 40220411572, 13100495989, -9058889532, -11973237517, 12388346099, -7587303187, 5840953965, 17179869184, 0, 0, 0, 0, 0, 0]
def sLZ_35_r11 : List ℤ := [-2719662257, 18122135336, -2777636692, 47598859382, 17698179040, -10922636835, -14866199733, 13057817594, -8321958809, 5501459787, 7039503112, 17179869184, 0, 0, 0, 0, 0]
def sLZ_35_r12 : List ℤ := [-5484002812, 5630469639, -5641541224, -79949569009, -27253615659, 18276260020, 26803826124, -25004189081, 20055548455, -10603576512, -15724654464, -7620253077, 17179869184, 0, 0, 0, 0]
def sLZ_35_r13 : List ℤ := [-4819355047, 20125616750, -1851029243, 3430168149, 1279432283, -686902226, -170351688, 1304314064, 1064398448, -757679879, -640866475, 419048672, 927038204, 17179869184, 0, 0, 0]
def sLZ_35_r14 : List ℤ := [5104632136, 6549410462, 4421192702, -11051026628, -4621952055, 2533828122, 1681876676, -551381615, -2418677051, -2888665929, 335400383, -146147398, -974239921, -4361636198, 17179869184, 0, 0]
def sLZ_35_r15 : List ℤ := [-8581945845, -17641077300, -933380299, 31304259834, 9798889215, -6896073729, -6344244905, 7600506799, -10826945, 6489251810, 2761526032, 1542251952, -274936489, 4870807445, -5688423393, 17179869184, 0]
def sLZ_35_r16 : List ℤ := [3638372233, 9925797356, -12309160260, -4456229755, 3765887417, 361356405, -742209777, -7373742353, 2090982210, -362257374, -2181258584, -521159091, 1182771080, -527601013, -2554745333, -693927137, 17179869184]
def sLZ_35_arr : List (List ℤ) := [sLZ_35_r0, sLZ_35_r1, sLZ_35_r2, sLZ_35_r3, sLZ_35_r4, sLZ_35_r5, sLZ_35_r6, sLZ_35_r7, sLZ_35_r8, sLZ_35_r9, sLZ_35_r10, sLZ_35_r11, sLZ_35_r12, sLZ_35_r13, sLZ_35_r14, sLZ_35_r15, sLZ_35_r16]
def sDZ_35_arr : List ℤ := [23965315, 3624206, 14481381, 95036, 160322, 610518, 506092, 96505, 994996, 89516, 314562, 389047, 725314, 34335, 107668, 68688, 117403]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_35 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨35, by omega⟩ r c : ℚ) / (sjDen ⟨35, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 7733104234137546078608176073727872805724120026454292621776208009818765115697361919173820339851686547882288304065136990613382367112037662720000000000000000000000 17179869184 17179869184
      (fun i j : Fin 17 => matAt 35 sjMat17 (sIdx_35 i) (sIdx_35 j))
      (fun i j : Fin 17 => (sLZ_35_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => sDZ_35_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨35, by omega⟩) 17179869184 17179869184
      (fun i j : Fin 17 => sjNum ⟨35, by omega⟩ (sIdx_35 i) (sIdx_35 j))
      (fun i j : Fin 17 => (sLZ_35_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => sDZ_35_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨35, by omega⟩ = 7733104234137546078608176073727872805724120026454292621776208009818765115697361919173820339851686547882288304065136990613382367112037662720000000000000000000000 := rfl; have h2 : sjNum ⟨35, by omega⟩ = matAt 35 sjMat17 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_35 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 17).any (fun i => sIdx_35 i == r)) ||
         !((List.finRange 17).any (fun i => sIdx_35 i == c))
      then matAt 35 sjMat17 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 17).any (fun i => sIdx_35 i == r)) ||
         !((List.finRange 17).any (fun i => sIdx_35 i == c))
      then sjNum ⟨35, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨35, by omega⟩ = matAt 35 sjMat17 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_35 ∨ c ∉ Set.range sIdx_35) →
      (((sjNum ⟨35, by omega⟩ r c : ℚ) / (sjDen ⟨35, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 17).any (fun i => sIdx_35 i == r)) ||
        !((List.finRange 17).any (fun i => sIdx_35 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_35 hinj _ hsupp hsub

def sIdx_45 : Fin 14 → Fin 34 := fun i => ([⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_45_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_45_r1 : List ℤ := [-3091101284, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_45_r2 : List ℤ := [-7431140909, 8233011318, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_45_r3 : List ℤ := [1790186807, 7203581387, 2936651430, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_45_r4 : List ℤ := [180995850, 15007368458, 2956565055, -796875084, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_45_r5 : List ℤ := [-6559221090, -38104511016, -5873537000, -5690253223, -12857443721, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_45_r6 : List ℤ := [-6212008218, -14180123911, -7028603210, -9453469447, -2150060474, -19547304, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def sLZ_45_r7 : List ℤ := [-3406379162, 22050150226, -1832474636, -2908363815, 6866825814, -8690850290, 9267651454, 8589934592, 0, 0, 0, 0, 0, 0]
def sLZ_45_r8 : List ℤ := [-3484642540, 19253709884, 2600292403, 7398339615, -2143950341, -6822807250, 2973309833, 8901012509, 8589934592, 0, 0, 0, 0, 0]
def sLZ_45_r9 : List ℤ := [-3080571198, -5091588351, 7635257853, 15970917092, -14894105309, 3741421203, -10195973160, 1201131388, 9265444407, 8589934592, 0, 0, 0, 0]
def sLZ_45_r10 : List ℤ := [-1121440536, 23918761643, 4791973734, 8667007986, 732005294, -6190165937, 400172548, 6674049001, 5088123044, 1844277601, 8589934592, 0, 0, 0]
def sLZ_45_r11 : List ℤ := [634705695, 11780706533, -5882301515, -2933735327, 2226329531, -9431275288, 11288999251, 10229410981, 2361323236, -249556868, 1502372078, 8589934592, 0, 0]
def sLZ_45_r12 : List ℤ := [-1412479612, -34348057752, -11096283337, -12313398369, -6160639796, 3762325381, 6522232363, -1179308102, -2660028704, -1411689205, -3899247498, 2945691544, 8589934592, 0]
def sLZ_45_r13 : List ℤ := [-4495855934, 12087129416, 4698839848, 3558958436, 1450816154, -586398070, -2040288612, 436592011, 1165435486, 843250884, 1359713354, -2489351416, -797484477, 8589934592]
def sLZ_45_arr : List (List ℤ) := [sLZ_45_r0, sLZ_45_r1, sLZ_45_r2, sLZ_45_r3, sLZ_45_r4, sLZ_45_r5, sLZ_45_r6, sLZ_45_r7, sLZ_45_r8, sLZ_45_r9, sLZ_45_r10, sLZ_45_r11, sLZ_45_r12, sLZ_45_r13]
def sDZ_45_arr : List ℤ := [13715789, 222711, 490752, 472601, 2750773, 1719092, 804736, 434600, 495861, 529237, 89580, 206096, 342155, 118160]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_45 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨45, by omega⟩ r c : ℚ) / (sjDen ⟨45, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 28389870260095212107624079164707946396714580707361072381526678048330312577531901993641641143207501448859625381584233908142080000000000000000000000 8589934592 8589934592
      (fun i j : Fin 14 => matAt 45 sjMat22 (sIdx_45 i) (sIdx_45 j))
      (fun i j : Fin 14 => (sLZ_45_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => sDZ_45_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨45, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 14 => sjNum ⟨45, by omega⟩ (sIdx_45 i) (sIdx_45 j))
      (fun i j : Fin 14 => (sLZ_45_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => sDZ_45_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨45, by omega⟩ = 28389870260095212107624079164707946396714580707361072381526678048330312577531901993641641143207501448859625381584233908142080000000000000000000000 := rfl; have h2 : sjNum ⟨45, by omega⟩ = matAt 45 sjMat22 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_45 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 14).any (fun i => sIdx_45 i == r)) ||
         !((List.finRange 14).any (fun i => sIdx_45 i == c))
      then matAt 45 sjMat22 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 14).any (fun i => sIdx_45 i == r)) ||
         !((List.finRange 14).any (fun i => sIdx_45 i == c))
      then sjNum ⟨45, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨45, by omega⟩ = matAt 45 sjMat22 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_45 ∨ c ∉ Set.range sIdx_45) →
      (((sjNum ⟨45, by omega⟩ r c : ℚ) / (sjDen ⟨45, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 14).any (fun i => sIdx_45 i == r)) ||
        !((List.finRange 14).any (fun i => sIdx_45 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_45 hinj _ hsupp hsub

def sIdx_55 : Fin 12 → Fin 34 := fun i => ([⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_55_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_55_r1 : List ℤ := [-22353213311, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_55_r2 : List ℤ := [7446554125, -2749876662, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_55_r3 : List ℤ := [10391064991, -3763260188, 2247791243, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_55_r4 : List ℤ := [-12893396054, 4702691711, -2793560633, -3593725816, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def sLZ_55_r5 : List ℤ := [11874930083, -4451327761, 2582198108, 3192178158, -3088376322, 8589934592, 0, 0, 0, 0, 0, 0]
def sLZ_55_r6 : List ℤ := [4958662857, -1964991519, 1087284071, 1229024567, -1250327275, 1635391662, 8589934592, 0, 0, 0, 0, 0]
def sLZ_55_r7 : List ℤ := [-970477579, 179687870, -195912525, -441400806, 321255952, 294362005, 186538519, 8589934592, 0, 0, 0, 0]
def sLZ_55_r8 : List ℤ := [856102087, -245197264, 179558626, 304012691, -250437938, 1057126, -63619060, -225422744, 8589934592, 0, 0, 0]
def sLZ_55_r9 : List ℤ := [-13784646048, 5093124810, -2990333600, -3778447606, 3611739967, -3438684847, -299538753, 101963998, -39721911, 8589934592, 0, 0]
def sLZ_55_r10 : List ℤ := [9936763359, -3603794905, 2151244326, 2789776097, -2630079594, 2273277151, 136033308, -284147328, 60934326, -1063774950, 8589934592, 0]
def sLZ_55_r11 : List ℤ := [-2727926287, 920265591, -584936702, -833352760, 747693945, -417974404, 42385289, 290709277, -49916006, 285142763, -584433774, 8589934592]
def sLZ_55_arr : List (List ℤ) := [sLZ_55_r0, sLZ_55_r1, sLZ_55_r2, sLZ_55_r3, sLZ_55_r4, sLZ_55_r5, sLZ_55_r6, sLZ_55_r7, sLZ_55_r8, sLZ_55_r9, sLZ_55_r10, sLZ_55_r11]
def sDZ_55_arr : List ℤ := [109440, 12639341, 184549, 164911, 142120, 87456, 272967, 132450, 314892, 145506, 63786, 166459]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_55 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨55, by omega⟩ r c : ℚ) / (sjDen ⟨55, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 319759662145200636512388888903710604217616752019376715807402463370285793964688717481429086962429004921795394928640000000000000000000000 8589934592 8589934592
      (fun i j : Fin 12 => matAt 55 sjMat27 (sIdx_55 i) (sIdx_55 j))
      (fun i j : Fin 12 => (sLZ_55_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => sDZ_55_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨55, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 12 => sjNum ⟨55, by omega⟩ (sIdx_55 i) (sIdx_55 j))
      (fun i j : Fin 12 => (sLZ_55_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => sDZ_55_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨55, by omega⟩ = 319759662145200636512388888903710604217616752019376715807402463370285793964688717481429086962429004921795394928640000000000000000000000 := rfl; have h2 : sjNum ⟨55, by omega⟩ = matAt 55 sjMat27 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_55 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 12).any (fun i => sIdx_55 i == r)) ||
         !((List.finRange 12).any (fun i => sIdx_55 i == c))
      then matAt 55 sjMat27 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 12).any (fun i => sIdx_55 i == r)) ||
         !((List.finRange 12).any (fun i => sIdx_55 i == c))
      then sjNum ⟨55, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨55, by omega⟩ = matAt 55 sjMat27 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_55 ∨ c ∉ Set.range sIdx_55) →
      (((sjNum ⟨55, by omega⟩ r c : ℚ) / (sjDen ⟨55, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 12).any (fun i => sIdx_55 i == r)) ||
        !((List.finRange 12).any (fun i => sIdx_55 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_55 hinj _ hsupp hsub

def sIdx_65 : Fin 9 → Fin 34 := fun i => ([⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_65_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_65_r1 : List ℤ := [-6218418431, 4294967296, 0, 0, 0, 0, 0, 0, 0]
def sLZ_65_r2 : List ℤ := [377212973, -13879874094, 4294967296, 0, 0, 0, 0, 0, 0]
def sLZ_65_r3 : List ℤ := [5285462743, -612588036, -315752076, 4294967296, 0, 0, 0, 0, 0]
def sLZ_65_r4 : List ℤ := [-4808114456, 13685034222, -3186335631, -23987477, 4294967296, 0, 0, 0, 0]
def sLZ_65_r5 : List ℤ := [-2270773615, 1176340199, -105935724, -221728943, 231980729, 4294967296, 0, 0, 0]
def sLZ_65_r6 : List ℤ := [-2978870613, -6739848903, 2052712176, -620609894, -1746661542, 8484395670, 4294967296, 0, 0]
def sLZ_65_r7 : List ℤ := [4452901354, 15887492142, -4606336182, 1159092893, 4050079047, -14834536332, -1135042938, 4294967296, 0]
def sLZ_65_r8 : List ℤ := [-2235776116, -2743456967, 928195730, -373610981, -737699625, 5508641755, 246424408, -401219524, 4294967296]
def sLZ_65_arr : List (List ℤ) := [sLZ_65_r0, sLZ_65_r1, sLZ_65_r2, sLZ_65_r3, sLZ_65_r4, sLZ_65_r5, sLZ_65_r6, sLZ_65_r7, sLZ_65_r8]
def sDZ_65_arr : List ℤ := [1016583, 398101, 1092740, 103842, 155374, 1897, 120954, 142571, 30468]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_65 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨65, by omega⟩ r c : ℚ) / (sjDen ⟨65, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 64019193594596949665666280971289155068735832502920976348732776865728128303365946857292497690717013109862354124800000000000000000000 4294967296 4294967296
      (fun i j : Fin 9 => matAt 65 sjMat32 (sIdx_65 i) (sIdx_65 j))
      (fun i j : Fin 9 => (sLZ_65_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => sDZ_65_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨65, by omega⟩) 4294967296 4294967296
      (fun i j : Fin 9 => sjNum ⟨65, by omega⟩ (sIdx_65 i) (sIdx_65 j))
      (fun i j : Fin 9 => (sLZ_65_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => sDZ_65_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨65, by omega⟩ = 64019193594596949665666280971289155068735832502920976348732776865728128303365946857292497690717013109862354124800000000000000000000 := rfl; have h2 : sjNum ⟨65, by omega⟩ = matAt 65 sjMat32 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_65 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 9).any (fun i => sIdx_65 i == r)) ||
         !((List.finRange 9).any (fun i => sIdx_65 i == c))
      then matAt 65 sjMat32 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 9).any (fun i => sIdx_65 i == r)) ||
         !((List.finRange 9).any (fun i => sIdx_65 i == c))
      then sjNum ⟨65, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨65, by omega⟩ = matAt 65 sjMat32 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_65 ∨ c ∉ Set.range sIdx_65) →
      (((sjNum ⟨65, by omega⟩ r c : ℚ) / (sjDen ⟨65, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 9).any (fun i => sIdx_65 i == r)) ||
        !((List.finRange 9).any (fun i => sIdx_65 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_65 hinj _ hsupp hsub

def sIdx_75 : Fin 7 → Fin 34 := fun i => ([⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_75_r0 : List ℤ := [2147483648, 0, 0, 0, 0, 0, 0]
def sLZ_75_r1 : List ℤ := [-1249360715, 2147483648, 0, 0, 0, 0, 0]
def sLZ_75_r2 : List ℤ := [529551624, -772855030, 2147483648, 0, 0, 0, 0]
def sLZ_75_r3 : List ℤ := [-284415156, 415087061, -34868361, 2147483648, 0, 0, 0]
def sLZ_75_r4 : List ℤ := [-1695084176, 2473861900, -208072455, 26741642, 2147483648, 0, 0]
def sLZ_75_r5 : List ℤ := [-627794376, 916232067, -77074157, 9866643, 98027950, 2147483648, 0]
def sLZ_75_r6 : List ℤ := [649128862, -947413942, 79574459, -10255437, -101409118, -36453101, 2147483648]
def sLZ_75_arr : List (List ℤ) := [sLZ_75_r0, sLZ_75_r1, sLZ_75_r2, sLZ_75_r3, sLZ_75_r4, sLZ_75_r5, sLZ_75_r6]
def sDZ_75_arr : List ℤ := [2818325, 22999, 17492, 70945, 42575, 38431, 25571]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_75 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨75, by omega⟩ r c : ℚ) / (sjDen ⟨75, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 4993876523615777437212889192651727572363819032147891284003953470932713542180320254822856885798560805683200000000000000000000 2147483648 2147483648
      (fun i j : Fin 7 => matAt 75 sjMat37 (sIdx_75 i) (sIdx_75 j))
      (fun i j : Fin 7 => (sLZ_75_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => sDZ_75_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨75, by omega⟩) 2147483648 2147483648
      (fun i j : Fin 7 => sjNum ⟨75, by omega⟩ (sIdx_75 i) (sIdx_75 j))
      (fun i j : Fin 7 => (sLZ_75_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => sDZ_75_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨75, by omega⟩ = 4993876523615777437212889192651727572363819032147891284003953470932713542180320254822856885798560805683200000000000000000000 := rfl; have h2 : sjNum ⟨75, by omega⟩ = matAt 75 sjMat37 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_75 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 7).any (fun i => sIdx_75 i == r)) ||
         !((List.finRange 7).any (fun i => sIdx_75 i == c))
      then matAt 75 sjMat37 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 7).any (fun i => sIdx_75 i == r)) ||
         !((List.finRange 7).any (fun i => sIdx_75 i == c))
      then sjNum ⟨75, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨75, by omega⟩ = matAt 75 sjMat37 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_75 ∨ c ∉ Set.range sIdx_75) →
      (((sjNum ⟨75, by omega⟩ r c : ℚ) / (sjDen ⟨75, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 7).any (fun i => sIdx_75 i == r)) ||
        !((List.finRange 7).any (fun i => sIdx_75 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_75 hinj _ hsupp hsub

def sIdx_85 : Fin 4 → Fin 34 := fun i => ([⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_85_r0 : List ℤ := [1073741824, 0, 0, 0]
def sLZ_85_r1 : List ℤ := [-1900653247, 1073741824, 0, 0]
def sLZ_85_r2 : List ℤ := [1685300630, -760177285, 1073741824, 0]
def sLZ_85_r3 : List ℤ := [-36441670, 16457380, -15231137, 1073741824]
def sLZ_85_arr : List (List ℤ) := [sLZ_85_r0, sLZ_85_r1, sLZ_85_r2, sLZ_85_r3]
def sDZ_85_arr : List ℤ := [2938371, 82627, 15977, 48888]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_85 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨85, by omega⟩ r c : ℚ) / (sjDen ⟨85, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 1302957956612909384094839238102708585883074455328921518181689439026803819382381986676736000000000000000000 1073741824 1073741824
      (fun i j : Fin 4 => matAt 85 sjMat42 (sIdx_85 i) (sIdx_85 j))
      (fun i j : Fin 4 => (sLZ_85_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => sDZ_85_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨85, by omega⟩) 1073741824 1073741824
      (fun i j : Fin 4 => sjNum ⟨85, by omega⟩ (sIdx_85 i) (sIdx_85 j))
      (fun i j : Fin 4 => (sLZ_85_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => sDZ_85_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨85, by omega⟩ = 1302957956612909384094839238102708585883074455328921518181689439026803819382381986676736000000000000000000 := rfl; have h2 : sjNum ⟨85, by omega⟩ = matAt 85 sjMat42 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_85 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 4).any (fun i => sIdx_85 i == r)) ||
         !((List.finRange 4).any (fun i => sIdx_85 i == c))
      then matAt 85 sjMat42 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 4).any (fun i => sIdx_85 i == r)) ||
         !((List.finRange 4).any (fun i => sIdx_85 i == c))
      then sjNum ⟨85, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨85, by omega⟩ = matAt 85 sjMat42 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_85 ∨ c ∉ Set.range sIdx_85) →
      (((sjNum ⟨85, by omega⟩ r c : ℚ) / (sjDen ⟨85, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 4).any (fun i => sIdx_85 i == r)) ||
        !((List.finRange 4).any (fun i => sIdx_85 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_85 hinj _ hsupp hsub

def sIdx_95 : Fin 2 → Fin 34 := fun i => ([⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_95_r0 : List ℤ := [536870912, 0]
def sLZ_95_r1 : List ℤ := [-5972, 536870912]
def sLZ_95_arr : List (List ℤ) := [sLZ_95_r0, sLZ_95_r1]
def sDZ_95_arr : List ℤ := [10558, 24124]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_95 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨95, by omega⟩ r c : ℚ) / (sjDen ⟨95, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 19701685177242799493451479043806614822764849219709616068435384839438336000000000000000000 536870912 536870912
      (fun i j : Fin 2 => matAt 95 sjMat47 (sIdx_95 i) (sIdx_95 j))
      (fun i j : Fin 2 => (sLZ_95_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => sDZ_95_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨95, by omega⟩) 536870912 536870912
      (fun i j : Fin 2 => sjNum ⟨95, by omega⟩ (sIdx_95 i) (sIdx_95 j))
      (fun i j : Fin 2 => (sLZ_95_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => sDZ_95_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨95, by omega⟩ = 19701685177242799493451479043806614822764849219709616068435384839438336000000000000000000 := rfl; have h2 : sjNum ⟨95, by omega⟩ = matAt 95 sjMat47 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_95 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 2).any (fun i => sIdx_95 i == r)) ||
         !((List.finRange 2).any (fun i => sIdx_95 i == c))
      then matAt 95 sjMat47 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 2).any (fun i => sIdx_95 i == r)) ||
         !((List.finRange 2).any (fun i => sIdx_95 i == c))
      then sjNum ⟨95, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨95, by omega⟩ = matAt 95 sjMat47 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_95 ∨ c ∉ Set.range sIdx_95) →
      (((sjNum ⟨95, by omega⟩ r c : ℚ) / (sjDen ⟨95, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 2).any (fun i => sIdx_95 i == r)) ||
        !((List.finRange 2).any (fun i => sIdx_95 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_95 hinj _ hsupp hsub

end PIQEC.Lower.N33
