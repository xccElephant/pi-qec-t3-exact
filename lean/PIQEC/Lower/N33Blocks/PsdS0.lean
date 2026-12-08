import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

def sIdx_1 : Fin 1 → Fin 34 := fun i => ([⟨17, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_1_r0 : List ℤ := [134217728]
def sLZ_1_arr : List (List ℤ) := [sLZ_1_r0]
def sDZ_1_arr : List ℤ := [5246]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_1 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨1, by omega⟩ r c : ℚ) / (sjDen ⟨1, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 74255106208552800261704196230575499425108605842019581952000000000000000000 134217728 134217728
      (fun i j : Fin 1 => matAt 1 sjMat0 (sIdx_1 i) (sIdx_1 j))
      (fun i j : Fin 1 => (sLZ_1_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => sDZ_1_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨1, by omega⟩) 134217728 134217728
      (fun i j : Fin 1 => sjNum ⟨1, by omega⟩ (sIdx_1 i) (sIdx_1 j))
      (fun i j : Fin 1 => (sLZ_1_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => sDZ_1_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨1, by omega⟩ = 74255106208552800261704196230575499425108605842019581952000000000000000000 := rfl; have h2 : sjNum ⟨1, by omega⟩ = matAt 1 sjMat0 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_1 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 1).any (fun i => sIdx_1 i == r)) ||
         !((List.finRange 1).any (fun i => sIdx_1 i == c))
      then matAt 1 sjMat0 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 1).any (fun i => sIdx_1 i == r)) ||
         !((List.finRange 1).any (fun i => sIdx_1 i == c))
      then sjNum ⟨1, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨1, by omega⟩ = matAt 1 sjMat0 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_1 ∨ c ∉ Set.range sIdx_1) →
      (((sjNum ⟨1, by omega⟩ r c : ℚ) / (sjDen ⟨1, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 1).any (fun i => sIdx_1 i == r)) ||
        !((List.finRange 1).any (fun i => sIdx_1 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_1 hinj _ hsupp hsub

def sIdx_11 : Fin 6 → Fin 34 := fun i => ([⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_11_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0]
def sLZ_11_r1 : List ℤ := [-74412089961, 17179869184, 0, 0, 0, 0]
def sLZ_11_r2 : List ℤ := [-12005495871, 1834097266, 17179869184, 0, 0, 0]
def sLZ_11_r3 : List ℤ := [55984077858, -8544901323, -10615127363, 17179869184, 0, 0]
def sLZ_11_r4 : List ℤ := [25341330975, -3865667206, -4793164413, 2775810545, 17179869184, 0]
def sLZ_11_r5 : List ℤ := [-29256839789, 4465017546, 5544760163, -3207262551, -1176073677, 17179869184]
def sLZ_11_arr : List (List ℤ) := [sLZ_11_r0, sLZ_11_r1, sLZ_11_r2, sLZ_11_r3, sLZ_11_r4, sLZ_11_r5]
def sDZ_11_arr : List ℤ := [267577, 417928, 18399, 128755, 102119, 65963]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_11 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨11, by omega⟩ r c : ℚ) / (sjDen ⟨11, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 1405036508691480082541073825670568584719027020460158897782635855663897757795359161057280000000000000000000000 17179869184 17179869184
      (fun i j : Fin 6 => matAt 11 sjMat5 (sIdx_11 i) (sIdx_11 j))
      (fun i j : Fin 6 => (sLZ_11_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => sDZ_11_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨11, by omega⟩) 17179869184 17179869184
      (fun i j : Fin 6 => sjNum ⟨11, by omega⟩ (sIdx_11 i) (sIdx_11 j))
      (fun i j : Fin 6 => (sLZ_11_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => sDZ_11_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨11, by omega⟩ = 1405036508691480082541073825670568584719027020460158897782635855663897757795359161057280000000000000000000000 := rfl; have h2 : sjNum ⟨11, by omega⟩ = matAt 11 sjMat5 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_11 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 6).any (fun i => sIdx_11 i == r)) ||
         !((List.finRange 6).any (fun i => sIdx_11 i == c))
      then matAt 11 sjMat5 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 6).any (fun i => sIdx_11 i == r)) ||
         !((List.finRange 6).any (fun i => sIdx_11 i == c))
      then sjNum ⟨11, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨11, by omega⟩ = matAt 11 sjMat5 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_11 ∨ c ∉ Set.range sIdx_11) →
      (((sjNum ⟨11, by omega⟩ r c : ℚ) / (sjDen ⟨11, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 6).any (fun i => sIdx_11 i == r)) ||
        !((List.finRange 6).any (fun i => sIdx_11 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_11 hinj _ hsupp hsub

def sIdx_21 : Fin 11 → Fin 34 := fun i => ([⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_21_r0 : List ℤ := [17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_21_r1 : List ℤ := [-1317304032, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_21_r2 : List ℤ := [5627898092, 2946014428, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_21_r3 : List ℤ := [-12774342920, 10513001120, -14540103424, 17179869184, 0, 0, 0, 0, 0, 0, 0]
def sLZ_21_r4 : List ℤ := [-27979054117, 1811845610, -13471510623, -8776020783, 17179869184, 0, 0, 0, 0, 0, 0]
def sLZ_21_r5 : List ℤ := [-19240237208, 7728557873, 10125477921, -32744740768, 22379443057, 17179869184, 0, 0, 0, 0, 0]
def sLZ_21_r6 : List ℤ := [-34898527384, 2590294000, -21348060856, -3440289124, 15088088797, 2566624304, 17179869184, 0, 0, 0, 0]
def sLZ_21_r7 : List ℤ := [-35712305529, -16360664373, -42932098172, 17408694363, 4043003007, -7838895704, 5353293008, 17179869184, 0, 0, 0]
def sLZ_21_r8 : List ℤ := [-8601095273, -10984737906, 2971064167, -21970412543, 11330935149, 4192229736, 1336854016, 1745506805, 17179869184, 0, 0]
def sLZ_21_r9 : List ℤ := [-36424846057, 5741194495, -12820439901, -16697501887, 21769990014, 7217663798, 3468634951, 1709422058, 2002887440, 17179869184, 0]
def sLZ_21_r10 : List ℤ := [-1627115860, 23003560295, 4370780677, 6791282547, 605908707, 3277737754, -1200448568, -6125485467, -2809403181, 1413277530, 17179869184]
def sLZ_21_arr : List (List ℤ) := [sLZ_21_r0, sLZ_21_r1, sLZ_21_r2, sLZ_21_r3, sLZ_21_r4, sLZ_21_r5, sLZ_21_r6, sLZ_21_r7, sLZ_21_r8, sLZ_21_r9, sLZ_21_r10]
def sDZ_21_arr : List ℤ := [732250, 1255419, 56917, 686862, 557949, 487936, 332955, 318407, 234399, 187962, 133334]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_21 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨21, by omega⟩ r c : ℚ) / (sjDen ⟨21, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 3378460293961831201419334224413562710133860020146665421179244763356441006352299110534720542672208324478640576266240000000000000000000000 17179869184 17179869184
      (fun i j : Fin 11 => matAt 21 sjMat10 (sIdx_21 i) (sIdx_21 j))
      (fun i j : Fin 11 => (sLZ_21_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => sDZ_21_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨21, by omega⟩) 17179869184 17179869184
      (fun i j : Fin 11 => sjNum ⟨21, by omega⟩ (sIdx_21 i) (sIdx_21 j))
      (fun i j : Fin 11 => (sLZ_21_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => sDZ_21_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨21, by omega⟩ = 3378460293961831201419334224413562710133860020146665421179244763356441006352299110534720542672208324478640576266240000000000000000000000 := rfl; have h2 : sjNum ⟨21, by omega⟩ = matAt 21 sjMat10 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_21 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 11).any (fun i => sIdx_21 i == r)) ||
         !((List.finRange 11).any (fun i => sIdx_21 i == c))
      then matAt 21 sjMat10 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 11).any (fun i => sIdx_21 i == r)) ||
         !((List.finRange 11).any (fun i => sIdx_21 i == c))
      then sjNum ⟨21, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨21, by omega⟩ = matAt 21 sjMat10 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_21 ∨ c ∉ Set.range sIdx_21) →
      (((sjNum ⟨21, by omega⟩ r c : ℚ) / (sjDen ⟨21, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 11).any (fun i => sIdx_21 i == r)) ||
        !((List.finRange 11).any (fun i => sIdx_21 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_21 hinj _ hsupp hsub

def sIdx_31 : Fin 16 → Fin 34 := fun i => ([⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_31_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_31_r1 : List ℤ := [2383778472, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_31_r2 : List ℤ := [-2634952393, -1730446146, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_31_r3 : List ℤ := [-4294816391, 599533506, 6028435891, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_31_r4 : List ℤ := [-1290953339, -2020911760, 2428290439, 1184851806, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_31_r5 : List ℤ := [2454753214, 1474551517, -8244220033, -5466485618, 15306425618, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_31_r6 : List ℤ := [6996222365, -1662071472, -6867398759, -4274902497, -18426316159, -12829339265, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_31_r7 : List ℤ := [5798693424, 4294158262, -5468360972, -10330526137, 33553965472, 15546246665, -3534254441, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_31_r8 : List ℤ := [3908207806, 3728804622, 463691902, 4067628537, -7820540043, -15813671446, 8721301519, -1354434214, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def sLZ_31_r9 : List ℤ := [-730575727, 3021606487, -1296468281, -2181624832, 22104642574, 10394283429, -3800541350, 3342463642, -325905106, 8589934592, 0, 0, 0, 0, 0, 0]
def sLZ_31_r10 : List ℤ := [-3325219597, -20085292, -2004542815, 1942048156, -4780684867, -7895648788, 4214867367, -894935181, 3216655229, -813335754, 8589934592, 0, 0, 0, 0, 0]
def sLZ_31_r11 : List ℤ := [353663633, -2773186389, 3126952347, -3765889398, 12099277926, -820549972, 3060082490, 2662709676, 3130765305, 2437603450, 925696923, 8589934592, 0, 0, 0, 0]
def sLZ_31_r12 : List ℤ := [4970411155, -1965463080, 3055991498, -7097163197, 25412825186, 3440134851, 2721834785, 5309801537, 4006831651, 5513526199, 1113811338, 6961508857, 8589934592, 0, 0, 0]
def sLZ_31_r13 : List ℤ := [713850928, -3543639888, -2891167528, -5029880136, 3552647125, -3877913590, 4455247525, 1904949967, 2625171061, -617366961, 863057241, 5508828383, 1284450949, 8589934592, 0, 0]
def sLZ_31_r14 : List ℤ := [-2932662023, 986290172, 1944246408, 3587346369, 12130223761, 1042174866, -348660456, 634009649, 2308888948, 4486982745, 513060896, 591930136, 82983765, -1569383571, 8589934592, 0]
def sLZ_31_r15 : List ℤ := [7165021129, 10128481116, 196810436, -4478483357, -4103497212, -1668066724, 2263734113, 1347567321, 1342330161, -604972092, -226097845, -954253555, 134491137, 635332464, -5199636869, 8589934592]
def sLZ_31_arr : List (List ℤ) := [sLZ_31_r0, sLZ_31_r1, sLZ_31_r2, sLZ_31_r3, sLZ_31_r4, sLZ_31_r5, sLZ_31_r6, sLZ_31_r7, sLZ_31_r8, sLZ_31_r9, sLZ_31_r10, sLZ_31_r11, sLZ_31_r12, sLZ_31_r13, sLZ_31_r14, sLZ_31_r15]
def sDZ_31_arr : List ℤ := [2930953, 2823027, 1722615, 810829, 57654, 1190028, 1326351, 518158, 386534, 40548, 121093, 51087, 131125, 41269, 25980, 169183]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_31 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨31, by omega⟩ r c : ℚ) / (sjDen ⟨31, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 44321075013564443196799098691216465035791971494902214429284535459259788125787865327802194186612651259504458339716606035754310880164514365440000000000000000000000 8589934592 8589934592
      (fun i j : Fin 16 => matAt 31 sjMat15 (sIdx_31 i) (sIdx_31 j))
      (fun i j : Fin 16 => (sLZ_31_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => sDZ_31_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨31, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 16 => sjNum ⟨31, by omega⟩ (sIdx_31 i) (sIdx_31 j))
      (fun i j : Fin 16 => (sLZ_31_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => sDZ_31_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨31, by omega⟩ = 44321075013564443196799098691216465035791971494902214429284535459259788125787865327802194186612651259504458339716606035754310880164514365440000000000000000000000 := rfl; have h2 : sjNum ⟨31, by omega⟩ = matAt 31 sjMat15 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_31 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 16).any (fun i => sIdx_31 i == r)) ||
         !((List.finRange 16).any (fun i => sIdx_31 i == c))
      then matAt 31 sjMat15 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 16).any (fun i => sIdx_31 i == r)) ||
         !((List.finRange 16).any (fun i => sIdx_31 i == c))
      then sjNum ⟨31, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨31, by omega⟩ = matAt 31 sjMat15 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_31 ∨ c ∉ Set.range sIdx_31) →
      (((sjNum ⟨31, by omega⟩ r c : ℚ) / (sjDen ⟨31, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 16).any (fun i => sIdx_31 i == r)) ||
        !((List.finRange 16).any (fun i => sIdx_31 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_31 hinj _ hsupp hsub

def sIdx_41 : Fin 15 → Fin 34 := fun i => ([⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_41_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_41_r1 : List ℤ := [-4485381250, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_41_r2 : List ℤ := [-15492670824, 3250300730, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_41_r3 : List ℤ := [9253238361, -5125507405, -4384836231, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_41_r4 : List ℤ := [6683493231, -17957932196, 303407770, 5324339735, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_41_r5 : List ℤ := [285305987, -4187072472, 6462626306, 8136424940, 2011077142, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_41_r6 : List ℤ := [-3421830323, -4956570834, 6664079226, 3110880733, 3481554020, 4258339439, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_41_r7 : List ℤ := [-6335333605, -4396670775, -2832866389, 4268189845, 443319386, -102580850, -10379929413, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def sLZ_41_r8 : List ℤ := [-1253963983, -3524686856, -4188369246, 1120061182, 116079309, -2033665240, -10916894499, 5876867270, 8589934592, 0, 0, 0, 0, 0, 0]
def sLZ_41_r9 : List ℤ := [6506224862, 23877262824, 2046128736, 9598762428, -12752759839, 12563796610, -17880433870, 721665561, 366368980, 8589934592, 0, 0, 0, 0, 0]
def sLZ_41_r10 : List ℤ := [4578296496, 22890587143, 8624943242, 1060593108, -8678406175, 9761206630, 6399254374, -9373143302, -6666360161, 3786119197, 8589934592, 0, 0, 0, 0]
def sLZ_41_r11 : List ℤ := [-2945874935, 6661851851, -2576994726, 5435271878, -4475487889, 2816739157, -6356090932, 1785635449, -1195965299, 1797324069, 1003169857, 8589934592, 0, 0, 0]
def sLZ_41_r12 : List ℤ := [6462136060, -4851857263, -7284067421, 6456281036, -562906949, 112687578, -10509694768, 5111262737, 2715014820, 529926459, -784973092, 2710383975, 8589934592, 0, 0]
def sLZ_41_r13 : List ℤ := [13293102865, -16140203340, 5143342107, 14884089999, 6895247606, 10530467671, 12610272019, -3863632578, -4614022384, -1084077182, -284451848, 2280510682, 884965790, 8589934592, 0]
def sLZ_41_r14 : List ℤ := [-6601418877, -3437793136, 7258529517, 8398334161, 1849136005, 8015707999, 13242968, 1258486233, -401814766, 303184222, 147471911, 1278427928, -76250414, 373034973, 8589934592]
def sLZ_41_arr : List (List ℤ) := [sLZ_41_r0, sLZ_41_r1, sLZ_41_r2, sLZ_41_r3, sLZ_41_r4, sLZ_41_r5, sLZ_41_r6, sLZ_41_r7, sLZ_41_r8, sLZ_41_r9, sLZ_41_r10, sLZ_41_r11, sLZ_41_r12, sLZ_41_r13, sLZ_41_r14]
def sDZ_41_arr : List ℤ := [2927961, 482549, 1425484, 1189344, 1257122, 257806, 294086, 212399, 82617, 816637, 235413, 87044, 207092, 266839, 164770]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_41 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨41, by omega⟩ r c : ℚ) / (sjDen ⟨41, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 15286482562457712936702048954449114509429703610951114555122890458987568231104869935548922998873972060849465293153322196606648320000000000000000000000 8589934592 8589934592
      (fun i j : Fin 15 => matAt 41 sjMat20 (sIdx_41 i) (sIdx_41 j))
      (fun i j : Fin 15 => (sLZ_41_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => sDZ_41_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨41, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 15 => sjNum ⟨41, by omega⟩ (sIdx_41 i) (sIdx_41 j))
      (fun i j : Fin 15 => (sLZ_41_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 15 => sDZ_41_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨41, by omega⟩ = 15286482562457712936702048954449114509429703610951114555122890458987568231104869935548922998873972060849465293153322196606648320000000000000000000000 := rfl; have h2 : sjNum ⟨41, by omega⟩ = matAt 41 sjMat20 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_41 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 15).any (fun i => sIdx_41 i == r)) ||
         !((List.finRange 15).any (fun i => sIdx_41 i == c))
      then matAt 41 sjMat20 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 15).any (fun i => sIdx_41 i == r)) ||
         !((List.finRange 15).any (fun i => sIdx_41 i == c))
      then sjNum ⟨41, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨41, by omega⟩ = matAt 41 sjMat20 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_41 ∨ c ∉ Set.range sIdx_41) →
      (((sjNum ⟨41, by omega⟩ r c : ℚ) / (sjDen ⟨41, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 15).any (fun i => sIdx_41 i == r)) ||
        !((List.finRange 15).any (fun i => sIdx_41 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_41 hinj _ hsupp hsub

def sIdx_51 : Fin 13 → Fin 34 := fun i => ([⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_51_r0 : List ℤ := [8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_51_r1 : List ℤ := [23359969948, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_51_r2 : List ℤ := [-18323631973, -3282633400, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_51_r3 : List ℤ := [-12679497369, -6822698571, -4160151486, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_51_r4 : List ℤ := [52437587350, 8708699312, -21510104400, 3907314263, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_51_r5 : List ℤ := [-26096916827, -9915660702, -372255299, 3769951046, -286117009, 8589934592, 0, 0, 0, 0, 0, 0, 0]
def sLZ_51_r6 : List ℤ := [-34641571342, -14464182163, -3078245994, 6337206032, 178663360, 8243629107, 8589934592, 0, 0, 0, 0, 0, 0]
def sLZ_51_r7 : List ℤ := [16878314416, -1678438714, -15817893160, 5845664645, 3655808612, 3809910634, 2498784206, 8589934592, 0, 0, 0, 0, 0]
def sLZ_51_r8 : List ℤ := [18715295843, 1637083796, -10596673389, 2900404036, 2553136207, 1086933223, 1019214374, 2680684191, 8589934592, 0, 0, 0, 0]
def sLZ_51_r9 : List ℤ := [-23728109702, -3400768275, 10804812101, -2320396777, -2668505842, -189404170, -628614694, -2690527713, -1978340238, 8589934592, 0, 0, 0]
def sLZ_51_r10 : List ℤ := [-2306752172, 11467809582, 24465967634, -12304555700, -5319938484, -10600546292, -5968459106, -6567560730, -4046324055, 640049628, 8589934592, 0, 0]
def sLZ_51_r11 : List ℤ := [-8129679391, 4682547565, 15307480708, -6782126348, -3422702298, -5310430735, -3142859472, -4046066269, -2586384805, 423565353, 1358942908, 8589934592, 0]
def sLZ_51_r12 : List ℤ := [3833985526, 4159908190, 5419560943, -3321532822, -1117578078, -3208100804, -1705813151, -1494172154, -858778182, 126333978, 589409411, 303525098, 8589934592]
def sLZ_51_arr : List (List ℤ) := [sLZ_51_r0, sLZ_51_r1, sLZ_51_r2, sLZ_51_r3, sLZ_51_r4, sLZ_51_r5, sLZ_51_r6, sLZ_51_r7, sLZ_51_r8, sLZ_51_r9, sLZ_51_r10, sLZ_51_r11, sLZ_51_r12]
def sDZ_51_arr : List ℤ := [250133, 1977855, 260051, 174153, 517054, 84785, 110480, 132741, 67699, 307373, 281692, 221106, 150233]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_51 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨51, by omega⟩ r c : ℚ) / (sjDen ⟨51, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 7513941147543213885729964597633359136618076011108866382617445209113041220769795849068041797641075598298400876333629440000000000000000000000 8589934592 8589934592
      (fun i j : Fin 13 => matAt 51 sjMat25 (sIdx_51 i) (sIdx_51 j))
      (fun i j : Fin 13 => (sLZ_51_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => sDZ_51_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨51, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 13 => sjNum ⟨51, by omega⟩ (sIdx_51 i) (sIdx_51 j))
      (fun i j : Fin 13 => (sLZ_51_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => sDZ_51_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨51, by omega⟩ = 7513941147543213885729964597633359136618076011108866382617445209113041220769795849068041797641075598298400876333629440000000000000000000000 := rfl; have h2 : sjNum ⟨51, by omega⟩ = matAt 51 sjMat25 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_51 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 13).any (fun i => sIdx_51 i == r)) ||
         !((List.finRange 13).any (fun i => sIdx_51 i == c))
      then matAt 51 sjMat25 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 13).any (fun i => sIdx_51 i == r)) ||
         !((List.finRange 13).any (fun i => sIdx_51 i == c))
      then sjNum ⟨51, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨51, by omega⟩ = matAt 51 sjMat25 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_51 ∨ c ∉ Set.range sIdx_51) →
      (((sjNum ⟨51, by omega⟩ r c : ℚ) / (sjDen ⟨51, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 13).any (fun i => sIdx_51 i == r)) ||
        !((List.finRange 13).any (fun i => sIdx_51 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_51 hinj _ hsupp hsub

def sIdx_61 : Fin 10 → Fin 34 := fun i => ([⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_61_r0 : List ℤ := [4294967296, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_61_r1 : List ℤ := [-1740007789, 4294967296, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_61_r2 : List ℤ := [-1232733124, -3630289977, 4294967296, 0, 0, 0, 0, 0, 0, 0]
def sLZ_61_r3 : List ℤ := [1510999060, -2752990308, 601086252, 4294967296, 0, 0, 0, 0, 0, 0]
def sLZ_61_r4 : List ℤ := [-337016984, 4802972190, -2278957648, -801563118, 4294967296, 0, 0, 0, 0, 0]
def sLZ_61_r5 : List ℤ := [-1555977448, 595012770, 527924207, -389173012, 26373406, 4294967296, 0, 0, 0, 0]
def sLZ_61_r6 : List ℤ := [-578763020, 3554665902, -1510325507, -656163001, 656379557, 1244379097, 4294967296, 0, 0, 0]
def sLZ_61_r7 : List ℤ := [-637624196, -1202405767, 956875138, 62469293, -269754012, 1995880152, -1694329475, 4294967296, 0, 0]
def sLZ_61_r8 : List ℤ := [2367318805, 4005518413, -3317741255, -161533253, 912505557, -7354311437, 5756024075, -698116218, 4294967296, 0]
def sLZ_61_r9 : List ℤ := [-670192349, 114721246, 300011671, -145812423, -16149733, 1929220361, -174422261, -65462751, 33782926, 4294967296]
def sLZ_61_arr : List (List ℤ) := [sLZ_61_r0, sLZ_61_r1, sLZ_61_r2, sLZ_61_r3, sLZ_61_r4, sLZ_61_r5, sLZ_61_r6, sLZ_61_r7, sLZ_61_r8, sLZ_61_r9]
def sDZ_61_arr : List ℤ := [9081532, 3197639, 178979, 138561, 207033, 10976, 19446, 4089, 28222, 25749]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_61 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨61, by omega⟩ r c : ℚ) / (sjDen ⟨61, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 1050979688082306705743390481238730629655422294956619526222492224954666202694977689565501400099450693261012762624000000000000000000000 4294967296 4294967296
      (fun i j : Fin 10 => matAt 61 sjMat30 (sIdx_61 i) (sIdx_61 j))
      (fun i j : Fin 10 => (sLZ_61_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => sDZ_61_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨61, by omega⟩) 4294967296 4294967296
      (fun i j : Fin 10 => sjNum ⟨61, by omega⟩ (sIdx_61 i) (sIdx_61 j))
      (fun i j : Fin 10 => (sLZ_61_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => sDZ_61_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨61, by omega⟩ = 1050979688082306705743390481238730629655422294956619526222492224954666202694977689565501400099450693261012762624000000000000000000000 := rfl; have h2 : sjNum ⟨61, by omega⟩ = matAt 61 sjMat30 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_61 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 10).any (fun i => sIdx_61 i == r)) ||
         !((List.finRange 10).any (fun i => sIdx_61 i == c))
      then matAt 61 sjMat30 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 10).any (fun i => sIdx_61 i == r)) ||
         !((List.finRange 10).any (fun i => sIdx_61 i == c))
      then sjNum ⟨61, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨61, by omega⟩ = matAt 61 sjMat30 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_61 ∨ c ∉ Set.range sIdx_61) →
      (((sjNum ⟨61, by omega⟩ r c : ℚ) / (sjDen ⟨61, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 10).any (fun i => sIdx_61 i == r)) ||
        !((List.finRange 10).any (fun i => sIdx_61 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_61 hinj _ hsupp hsub

def sIdx_71 : Fin 8 → Fin 34 := fun i => ([⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_71_r0 : List ℤ := [2147483648, 0, 0, 0, 0, 0, 0, 0]
def sLZ_71_r1 : List ℤ := [-3314379542, 2147483648, 0, 0, 0, 0, 0, 0]
def sLZ_71_r2 : List ℤ := [2317599220, -1442509985, 2147483648, 0, 0, 0, 0, 0]
def sLZ_71_r3 : List ℤ := [2827977681, -1760264602, 25304252, 2147483648, 0, 0, 0, 0]
def sLZ_71_r4 : List ℤ := [14568329246, -9091286128, 127808751, 168227347, 2147483648, 0, 0, 0]
def sLZ_71_r5 : List ℤ := [-2837986125, 1765346426, -25477282, -33473148, -107766881, 2147483648, 0, 0]
def sLZ_71_r6 : List ℤ := [-8430416560, 5257897481, -74284678, -97732904, -331245352, 46153613, 2147483648, 0]
def sLZ_71_r7 : List ℤ := [-795939788, 494157821, -7300298, -9577568, -29485479, 4764385, 50089198, 2147483648]
def sLZ_71_arr : List (List ℤ) := [sLZ_71_r0, sLZ_71_r1, sLZ_71_r2, sLZ_71_r3, sLZ_71_r4, sLZ_71_r5, sLZ_71_r6, sLZ_71_r7]
def sDZ_71_arr : List ℤ := [38328, 30719, 57790, 53085, 81212, 81230, 20547, 30613]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_71 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨71, by omega⟩ r c : ℚ) / (sjDen ⟨71, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 660858792737018061488672194711130542188526799485858427023330091519340663792253580546375257693212410105561088000000000000000000000 2147483648 2147483648
      (fun i j : Fin 8 => matAt 71 sjMat35 (sIdx_71 i) (sIdx_71 j))
      (fun i j : Fin 8 => (sLZ_71_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => sDZ_71_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨71, by omega⟩) 2147483648 2147483648
      (fun i j : Fin 8 => sjNum ⟨71, by omega⟩ (sIdx_71 i) (sIdx_71 j))
      (fun i j : Fin 8 => (sLZ_71_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => sDZ_71_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨71, by omega⟩ = 660858792737018061488672194711130542188526799485858427023330091519340663792253580546375257693212410105561088000000000000000000000 := rfl; have h2 : sjNum ⟨71, by omega⟩ = matAt 71 sjMat35 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_71 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 8).any (fun i => sIdx_71 i == r)) ||
         !((List.finRange 8).any (fun i => sIdx_71 i == c))
      then matAt 71 sjMat35 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 8).any (fun i => sIdx_71 i == r)) ||
         !((List.finRange 8).any (fun i => sIdx_71 i == c))
      then sjNum ⟨71, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨71, by omega⟩ = matAt 71 sjMat35 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_71 ∨ c ∉ Set.range sIdx_71) →
      (((sjNum ⟨71, by omega⟩ r c : ℚ) / (sjDen ⟨71, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 8).any (fun i => sIdx_71 i == r)) ||
        !((List.finRange 8).any (fun i => sIdx_71 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_71 hinj _ hsupp hsub

def sIdx_81 : Fin 5 → Fin 34 := fun i => ([⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_81_r0 : List ℤ := [4294967296, 0, 0, 0, 0]
def sLZ_81_r1 : List ℤ := [-304168, 4294967296, 0, 0, 0]
def sLZ_81_r2 : List ℤ := [-58583, 13169, 4294967296, 0, 0]
def sLZ_81_r3 : List ℤ := [703217, -347949, -17867, 4294967296, 0]
def sLZ_81_r4 : List ℤ := [213077, -115002, 30800, 163393, 4294967296]
def sLZ_81_arr : List (List ℤ) := [sLZ_81_r0, sLZ_81_r1, sLZ_81_r2, sLZ_81_r3, sLZ_81_r4]
def sDZ_81_arr : List ℤ := [71468, 116692, 89454, 157800, 243008]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_81 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨81, by omega⟩ r c : ℚ) / (sjDen ⟨81, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 1899130664891328127630047337089805625765511452730418924470028461976490381667975467077140480000000000000000000 4294967296 4294967296
      (fun i j : Fin 5 => matAt 81 sjMat40 (sIdx_81 i) (sIdx_81 j))
      (fun i j : Fin 5 => (sLZ_81_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => sDZ_81_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨81, by omega⟩) 4294967296 4294967296
      (fun i j : Fin 5 => sjNum ⟨81, by omega⟩ (sIdx_81 i) (sIdx_81 j))
      (fun i j : Fin 5 => (sLZ_81_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 5 => sDZ_81_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨81, by omega⟩ = 1899130664891328127630047337089805625765511452730418924470028461976490381667975467077140480000000000000000000 := rfl; have h2 : sjNum ⟨81, by omega⟩ = matAt 81 sjMat40 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_81 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 5).any (fun i => sIdx_81 i == r)) ||
         !((List.finRange 5).any (fun i => sIdx_81 i == c))
      then matAt 81 sjMat40 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 5).any (fun i => sIdx_81 i == r)) ||
         !((List.finRange 5).any (fun i => sIdx_81 i == c))
      then sjNum ⟨81, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨81, by omega⟩ = matAt 81 sjMat40 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_81 ∨ c ∉ Set.range sIdx_81) →
      (((sjNum ⟨81, by omega⟩ r c : ℚ) / (sjDen ⟨81, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 5).any (fun i => sIdx_81 i == r)) ||
        !((List.finRange 5).any (fun i => sIdx_81 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_81 hinj _ hsupp hsub

def sIdx_91 : Fin 3 → Fin 34 := fun i => ([⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_91_r0 : List ℤ := [2147483648, 0, 0]
def sLZ_91_r1 : List ℤ := [17142, 2147483648, 0]
def sLZ_91_r2 : List ℤ := [-38871, -80051, 2147483648]
def sLZ_91_arr : List (List ℤ) := [sLZ_91_r0, sLZ_91_r1, sLZ_91_r2]
def sDZ_91_arr : List ℤ := [76158, 67653, 43915]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_91 : ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum ⟨91, by omega⟩ r c : ℚ) / (sjDen ⟨91, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 35809636862476125689929224245400644552216485653445144237118828576105049882624000000000000000000 2147483648 2147483648
      (fun i j : Fin 3 => matAt 91 sjMat45 (sIdx_91 i) (sIdx_91 j))
      (fun i j : Fin 3 => (sLZ_91_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => sDZ_91_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨91, by omega⟩) 2147483648 2147483648
      (fun i j : Fin 3 => sjNum ⟨91, by omega⟩ (sIdx_91 i) (sIdx_91 j))
      (fun i j : Fin 3 => (sLZ_91_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => sDZ_91_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨91, by omega⟩ = 35809636862476125689929224245400644552216485653445144237118828576105049882624000000000000000000 := rfl; have h2 : sjNum ⟨91, by omega⟩ = matAt 91 sjMat45 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_91 := by decide
  have hB_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 3).any (fun i => sIdx_91 i == r)) ||
         !((List.finRange 3).any (fun i => sIdx_91 i == c))
      then matAt 91 sjMat45 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 =>
      if !((List.finRange 3).any (fun i => sIdx_91 i == r)) ||
         !((List.finRange 3).any (fun i => sIdx_91 i == c))
      then sjNum ⟨91, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨91, by omega⟩ = matAt 91 sjMat45 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 34, (r ∉ Set.range sIdx_91 ∨ c ∉ Set.range sIdx_91) →
      (((sjNum ⟨91, by omega⟩ r c : ℚ) / (sjDen ⟨91, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 3).any (fun i => sIdx_91 i == r)) ||
        !((List.finRange 3).any (fun i => sIdx_91 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_91 hinj _ hsupp hsub

end PIQEC.Lower.N33
