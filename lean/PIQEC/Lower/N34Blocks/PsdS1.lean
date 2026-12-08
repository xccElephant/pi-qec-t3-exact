import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

def sIdx_2 : Fin 2 → Fin 35 := fun i => ([⟨16, by omega⟩, ⟨18, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_2_r0 : List ℤ := [274877906944, 0]
def sLZ_2_r1 : List ℤ := [59318396, 274877906944]
def sLZ_2_arr : List (List ℤ) := [sLZ_2_r0, sLZ_2_r1]
def sDZ_2_arr : List ℤ := [48909, 15759]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_2 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨2, by omega⟩ r c : ℚ) / (sjDen ⟨2, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 2796536356438144582180893900609485845231900609598397318464274432000000000000000000000 274877906944 274877906944
      (fun i j : Fin 2 => matAt 2 sjMat1 (sIdx_2 i) (sIdx_2 j))
      (fun i j : Fin 2 => (sLZ_2_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => sDZ_2_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨2, by omega⟩) 274877906944 274877906944
      (fun i j : Fin 2 => sjNum ⟨2, by omega⟩ (sIdx_2 i) (sIdx_2 j))
      (fun i j : Fin 2 => (sLZ_2_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => sDZ_2_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨2, by omega⟩ = 2796536356438144582180893900609485845231900609598397318464274432000000000000000000000 := rfl; have h2 : sjNum ⟨2, by omega⟩ = matAt 2 sjMat1 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_2 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 2).any (fun i => sIdx_2 i == r)) ||
         !((List.finRange 2).any (fun i => sIdx_2 i == c))
      then matAt 2 sjMat1 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 2).any (fun i => sIdx_2 i == r)) ||
         !((List.finRange 2).any (fun i => sIdx_2 i == c))
      then sjNum ⟨2, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨2, by omega⟩ = matAt 2 sjMat1 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_2 ∨ c ∉ Set.range sIdx_2) →
      (((sjNum ⟨2, by omega⟩ r c : ℚ) / (sjDen ⟨2, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 2).any (fun i => sIdx_2 i == r)) ||
        !((List.finRange 2).any (fun i => sIdx_2 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_2 hinj _ hsupp hsub

def sIdx_12 : Fin 6 → Fin 35 := fun i => ([⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_12_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0]
def sLZ_12_r1 : List ℤ := [-17253093, 274877906944, 0, 0, 0, 0]
def sLZ_12_r2 : List ℤ := [332973610, -271314441, 274877906944, 0, 0, 0]
def sLZ_12_r3 : List ℤ := [45095880, -623597918, -15667713, 274877906944, 0, 0]
def sLZ_12_r4 : List ℤ := [-770097914, -395852595, -235207512, 117821616, 274877906944, 0]
def sLZ_12_r5 : List ℤ := [-118016576, -353926522, -68644649, 219726826, 164208298, 274877906944]
def sLZ_12_arr : List (List ℤ) := [sLZ_12_r0, sLZ_12_r1, sLZ_12_r2, sLZ_12_r3, sLZ_12_r4, sLZ_12_r5]
def sDZ_12_arr : List ℤ := [59575, 45124, 135727, 125512, 218973, 204190]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_12 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨12, by omega⟩ r c : ℚ) / (sjDen ⟨12, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 8790436638061301673984913199419920520152834135734330912729163192475233395867091897566625792000000000000000000000 274877906944 274877906944
      (fun i j : Fin 6 => matAt 12 sjMat6 (sIdx_12 i) (sIdx_12 j))
      (fun i j : Fin 6 => (sLZ_12_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => sDZ_12_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨12, by omega⟩) 274877906944 274877906944
      (fun i j : Fin 6 => sjNum ⟨12, by omega⟩ (sIdx_12 i) (sIdx_12 j))
      (fun i j : Fin 6 => (sLZ_12_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => sDZ_12_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨12, by omega⟩ = 8790436638061301673984913199419920520152834135734330912729163192475233395867091897566625792000000000000000000000 := rfl; have h2 : sjNum ⟨12, by omega⟩ = matAt 12 sjMat6 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_12 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 6).any (fun i => sIdx_12 i == r)) ||
         !((List.finRange 6).any (fun i => sIdx_12 i == c))
      then matAt 12 sjMat6 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 6).any (fun i => sIdx_12 i == r)) ||
         !((List.finRange 6).any (fun i => sIdx_12 i == c))
      then sjNum ⟨12, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨12, by omega⟩ = matAt 12 sjMat6 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_12 ∨ c ∉ Set.range sIdx_12) →
      (((sjNum ⟨12, by omega⟩ r c : ℚ) / (sjDen ⟨12, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 6).any (fun i => sIdx_12 i == r)) ||
        !((List.finRange 6).any (fun i => sIdx_12 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_12 hinj _ hsupp hsub

def sIdx_22 : Fin 12 → Fin 35 := fun i => ([⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_22_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_22_r1 : List ℤ := [23022860303, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_22_r2 : List ℤ := [100666562309, -54009703205, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_22_r3 : List ℤ := [80749240306, 433939753801, -185731359949, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_22_r4 : List ℤ := [42717906596, -408487593170, 204496797222, -42203824218, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def sLZ_22_r5 : List ℤ := [-56740800156, 77541698876, -406413144444, 220142911051, 241436813533, 137438953472, 0, 0, 0, 0, 0, 0]
def sLZ_22_r6 : List ℤ := [-20293099031, -1225856750722, 289085502492, -157970359001, 280293753533, 125919782192, 137438953472, 0, 0, 0, 0, 0]
def sLZ_22_r7 : List ℤ := [3293910574, -201204586819, -79512194953, 23315872814, 116761700694, 62948720150, 49253960705, 137438953472, 0, 0, 0, 0]
def sLZ_22_r8 : List ℤ := [-84232663167, 139820632366, -153731907777, 32496760865, -2063718297, 2240204942, -15152939714, -21037320810, 137438953472, 0, 0, 0]
def sLZ_22_r9 : List ℤ := [-43679054288, 412159444457, 53953210703, -7047499193, -184233979391, -98399215223, -97696300666, -177779139836, 7351415716, 137438953472, 0, 0]
def sLZ_22_r10 : List ℤ := [64608303083, 496658843217, 151306340357, -69683313627, -281123851232, -143274278125, -52214035142, -49368604655, 1000179062, 16770396606, 137438953472, 0]
def sLZ_22_r11 : List ℤ := [-189135933021, -204850649788, -27137970933, -105135001497, -23383715014, -18152087317, 1486855826, -27300133288, 4410855235, 13156359466, -15232439467, 137438953472]
def sLZ_22_arr : List (List ℤ) := [sLZ_22_r0, sLZ_22_r1, sLZ_22_r2, sLZ_22_r3, sLZ_22_r4, sLZ_22_r5, sLZ_22_r6, sLZ_22_r7, sLZ_22_r8, sLZ_22_r9, sLZ_22_r10, sLZ_22_r11]
def sDZ_22_arr : List ℤ := [10191576, 207387, 243694, 3637014, 236980, 683875, 589065, 42818, 102170, 71614, 39507, 26248]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_22 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨22, by omega⟩ r c : ℚ) / (sjDen ⟨22, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 264730273051729159323738300548134750378767299248222882115916612274413575621233371694351945688067857856886312703046451200000000000000000000000 137438953472 137438953472
      (fun i j : Fin 12 => matAt 22 sjMat11 (sIdx_22 i) (sIdx_22 j))
      (fun i j : Fin 12 => (sLZ_22_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => sDZ_22_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨22, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 12 => sjNum ⟨22, by omega⟩ (sIdx_22 i) (sIdx_22 j))
      (fun i j : Fin 12 => (sLZ_22_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => sDZ_22_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨22, by omega⟩ = 264730273051729159323738300548134750378767299248222882115916612274413575621233371694351945688067857856886312703046451200000000000000000000000 := rfl; have h2 : sjNum ⟨22, by omega⟩ = matAt 22 sjMat11 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_22 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 12).any (fun i => sIdx_22 i == r)) ||
         !((List.finRange 12).any (fun i => sIdx_22 i == c))
      then matAt 22 sjMat11 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 12).any (fun i => sIdx_22 i == r)) ||
         !((List.finRange 12).any (fun i => sIdx_22 i == c))
      then sjNum ⟨22, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨22, by omega⟩ = matAt 22 sjMat11 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_22 ∨ c ∉ Set.range sIdx_22) →
      (((sjNum ⟨22, by omega⟩ r c : ℚ) / (sjDen ⟨22, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 12).any (fun i => sIdx_22 i == r)) ||
        !((List.finRange 12).any (fun i => sIdx_22 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_22 hinj _ hsupp hsub

def sIdx_32 : Fin 16 → Fin 35 := fun i => ([⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_32_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_32_r1 : List ℤ := [-142189742974, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_32_r2 : List ℤ := [19607807835, -105255330392, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_32_r3 : List ℤ := [48151437988, 995769537, -20192697059, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_32_r4 : List ℤ := [116375916367, 22110159445, -67231500361, 142027378627, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_32_r5 : List ℤ := [73515635820, 82620010102, -105685450227, 135575319511, 114283034878, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_32_r6 : List ℤ := [81483605740, 13419943753, -45203733900, 97907005339, 76308236738, 21401427434, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_32_r7 : List ℤ := [-130081145554, -46080230354, 94764659281, -173355313336, -137508850258, -53133216836, -21383661054, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_32_r8 : List ℤ := [4629351789, -49191978120, 43209265261, -28931092443, -27399662260, -37321977737, 1700942641, 3985836328, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def sLZ_32_r9 : List ℤ := [15681814201, -19390948445, 11381660975, 3405040785, 848326891, -12854378835, 3113454518, -385520168, 5856576752, 137438953472, 0, 0, 0, 0, 0, 0]
def sLZ_32_r10 : List ℤ := [50933675106, -9269645364, -11815335963, 50320631867, 35907182644, -151742304, 8484472658, -6769905239, 3631428565, 2859629139, 137438953472, 0, 0, 0, 0, 0]
def sLZ_32_r11 : List ℤ := [-140712902147, 54619628535, 6941940728, -114554555417, -82723068036, 23114796248, -25287332115, 15066384414, -22101628175, -16882564218, -34660531454, 137438953472, 0, 0, 0, 0]
def sLZ_32_r12 : List ℤ := [47605133394, 79250623528, -92129932839, 105089383997, 90591103993, 67427844166, 7102914990, -14141787605, -14486014553, -7361383095, -7427482815, 6645736741, 137438953472, 0, 0, 0]
def sLZ_32_r13 : List ℤ := [-114436366606, -13134425562, 57992774410, -134889026516, -102966764275, -25741004247, -18936970792, 18078872060, -1924710290, -3181238784, -22780229553, 7990595677, -5265083678, 137438953472, 0, 0]
def sLZ_32_r14 : List ℤ := [-150478244580, 8930924779, 52190936319, -159600901212, -118644075078, -13639712449, -25263664352, 21380161427, -8527895065, -7797079910, -34944193496, 14711246784, 594202869, 58806504346, 137438953472, 0]
def sLZ_32_r15 : List ℤ := [236281887728, -18255904589, -78257049065, 246802371190, 183958030294, 18115580220, 39987247132, -33016789921, 15268598270, 13655063069, 53799024868, -24947426612, -2037372868, -90025388147, -10372105692, 137438953472]
def sLZ_32_arr : List (List ℤ) := [sLZ_32_r0, sLZ_32_r1, sLZ_32_r2, sLZ_32_r3, sLZ_32_r4, sLZ_32_r5, sLZ_32_r6, sLZ_32_r7, sLZ_32_r8, sLZ_32_r9, sLZ_32_r10, sLZ_32_r11, sLZ_32_r12, sLZ_32_r13, sLZ_32_r14, sLZ_32_r15]
def sDZ_32_arr : List ℤ := [5758276, 42719013, 396632, 58259, 124654, 84112, 72697, 107217, 102276, 72972, 35438, 212495, 86181, 30493, 275285, 207145]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_32 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨32, by omega⟩ r c : ℚ) / (sjDen ⟨32, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 565219618567871549745543051207019066891108409206295569809824658172207923001879907546886504840068725863396345133488194586650856650734389166080000000000000000000000 137438953472 137438953472
      (fun i j : Fin 16 => matAt 32 sjMat16 (sIdx_32 i) (sIdx_32 j))
      (fun i j : Fin 16 => (sLZ_32_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => sDZ_32_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨32, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 16 => sjNum ⟨32, by omega⟩ (sIdx_32 i) (sIdx_32 j))
      (fun i j : Fin 16 => (sLZ_32_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => sDZ_32_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨32, by omega⟩ = 565219618567871549745543051207019066891108409206295569809824658172207923001879907546886504840068725863396345133488194586650856650734389166080000000000000000000000 := rfl; have h2 : sjNum ⟨32, by omega⟩ = matAt 32 sjMat16 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_32 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 16).any (fun i => sIdx_32 i == r)) ||
         !((List.finRange 16).any (fun i => sIdx_32 i == c))
      then matAt 32 sjMat16 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 16).any (fun i => sIdx_32 i == r)) ||
         !((List.finRange 16).any (fun i => sIdx_32 i == c))
      then sjNum ⟨32, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨32, by omega⟩ = matAt 32 sjMat16 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_32 ∨ c ∉ Set.range sIdx_32) →
      (((sjNum ⟨32, by omega⟩ r c : ℚ) / (sjDen ⟨32, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 16).any (fun i => sIdx_32 i == r)) ||
        !((List.finRange 16).any (fun i => sIdx_32 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_32 hinj _ hsupp hsub

def sIdx_42 : Fin 16 → Fin 35 := fun i => ([⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_42_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_42_r1 : List ℤ := [-5399437069, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_42_r2 : List ℤ := [2662949874, -473282040770, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_42_r3 : List ℤ := [31168748255, 505233499589, -137839564740, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_42_r4 : List ℤ := [-5655977621, -239954585669, 64964724061, -27670854506, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_42_r5 : List ℤ := [-7061480472, -320758433615, 86808710155, -36907649831, 35008667574, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_42_r6 : List ℤ := [5435853428, 1356831594256, -365869039947, 152177908476, -147485292779, -284958674672, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_42_r7 : List ℤ := [-35310014717, -208767391767, 58186457515, -29012259536, 23539141035, 45035276827, -12136076237, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_42_r8 : List ℤ := [-30217462827, -240856190036, 66557366553, -31770459238, 26881372745, 51617516527, -14905984875, 40798000141, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def sLZ_42_r9 : List ℤ := [6255053607, -460361215755, 123689349318, -50315501663, 49829973603, 96402252903, -34001010427, 1003171515, 2985276439, 137438953472, 0, 0, 0, 0, 0, 0]
def sLZ_42_r10 : List ℤ := [-4489365017, -962648649089, 259608084543, -108064468368, 104640778812, 202229561377, -69571593611, 23204541209, 13416113581, 31039029948, 137438953472, 0, 0, 0, 0, 0]
def sLZ_42_r11 : List ℤ := [-29885803617, 708138821870, -189145241497, 74097677791, -76158284732, -147617637672, 54026542502, 22864882723, 3772231469, -29297641750, -39648203552, 137438953472, 0, 0, 0, 0]
def sLZ_42_r12 : List ℤ := [-88589911586, 879177622040, -231990959190, 83621775163, -93295557049, -181424903967, 71522881540, 90241171214, 25851663295, -46445836816, -56347746479, 99655591162, 137438953472, 0, 0, 0]
def sLZ_42_r13 : List ℤ := [-4922314996, -105481976902, 28689514404, -12556944734, 11594559015, 22319876285, -7235941410, 7861198218, 3238525096, 2504996422, 4606182226, -1789204087, 536216484, 137438953472, 0, 0]
def sLZ_42_r14 : List ℤ := [9008010617, -243459903598, 65103532678, -25688063193, 26203189059, 50778505352, -18481771107, -6378936445, -754375266, 9834601581, 13454890882, -17441050613, -5200799842, 305444138, 137438953472, 0]
def sLZ_42_r15 : List ℤ := [-24843107942, 178002152883, -46594198375, 15790109623, -18753300112, -36536250870, 15047351258, 26584985449, 8090548073, -10724284269, -12358133676, 24694709481, 9560339650, 391398581, -1807605129, 137438953472]
def sLZ_42_arr : List (List ℤ) := [sLZ_42_r0, sLZ_42_r1, sLZ_42_r2, sLZ_42_r3, sLZ_42_r4, sLZ_42_r5, sLZ_42_r6, sLZ_42_r7, sLZ_42_r8, sLZ_42_r9, sLZ_42_r10, sLZ_42_r11, sLZ_42_r12, sLZ_42_r13, sLZ_42_r14, sLZ_42_r15]
def sDZ_42_arr : List ℤ := [111841456, 90635, 3297789, 636557, 175190, 98154, 626386, 68758, 109270, 137262, 156485, 94650, 354381, 163245, 177575, 199541]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_42 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨42, by omega⟩ r c : ℚ) / (sjDen ⟨42, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 17903352098495877354454686994832427115821950558694112702426504541531838033586274930199763444757374539857491806156163470100723804508101017600000000000000000000000 137438953472 137438953472
      (fun i j : Fin 16 => matAt 42 sjMat21 (sIdx_42 i) (sIdx_42 j))
      (fun i j : Fin 16 => (sLZ_42_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => sDZ_42_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨42, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 16 => sjNum ⟨42, by omega⟩ (sIdx_42 i) (sIdx_42 j))
      (fun i j : Fin 16 => (sLZ_42_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => sDZ_42_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨42, by omega⟩ = 17903352098495877354454686994832427115821950558694112702426504541531838033586274930199763444757374539857491806156163470100723804508101017600000000000000000000000 := rfl; have h2 : sjNum ⟨42, by omega⟩ = matAt 42 sjMat21 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_42 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 16).any (fun i => sIdx_42 i == r)) ||
         !((List.finRange 16).any (fun i => sIdx_42 i == c))
      then matAt 42 sjMat21 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 16).any (fun i => sIdx_42 i == r)) ||
         !((List.finRange 16).any (fun i => sIdx_42 i == c))
      then sjNum ⟨42, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨42, by omega⟩ = matAt 42 sjMat21 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_42 ∨ c ∉ Set.range sIdx_42) →
      (((sjNum ⟨42, by omega⟩ r c : ℚ) / (sjDen ⟨42, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 16).any (fun i => sIdx_42 i == r)) ||
        !((List.finRange 16).any (fun i => sIdx_42 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_42 hinj _ hsupp hsub

def sIdx_52 : Fin 13 → Fin 35 := fun i => ([⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_52_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_52_r1 : List ℤ := [-30294825505, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_52_r2 : List ℤ := [18419062371, -74256310725, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_52_r3 : List ℤ := [-36920336858, 14854522032, -1937297982, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_52_r4 : List ℤ := [1317653587, -10477625607, 3029565327, -23774531, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_52_r5 : List ℤ := [-40224800401, -56155350102, 19421272240, 16705774457, 22365264869, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def sLZ_52_r6 : List ℤ := [2491991253, -40689618681, 11943298103, 836064326, 12324950200, 10977912123, 68719476736, 0, 0, 0, 0, 0, 0]
def sLZ_52_r7 : List ℤ := [-97032681229, 8311307507, 4056791721, 34204756994, 9352159313, 26078361370, 8640040841, 68719476736, 0, 0, 0, 0, 0]
def sLZ_52_r8 : List ℤ := [-18960297256, -49543650782, 16020598165, 8857978747, 17704873832, 19818188316, 38422036648, 11746797874, 68719476736, 0, 0, 0, 0]
def sLZ_52_r9 : List ℤ := [-24079931376, -68334808871, 21956243770, 11479062446, 24180766423, 26727327117, 52680063235, 15223646094, 18070655338, 68719476736, 0, 0, 0]
def sLZ_52_r10 : List ℤ := [-9713961438, -59314756509, 18305159243, 5981105818, 19600816905, 19917843231, 44043372725, 7898048940, 14560329437, 16773137810, 68719476736, 0, 0]
def sLZ_52_r11 : List ℤ := [2228919384, -4219795283, 1106145424, -615858302, 1056076197, 561855293, 2702527877, -821066469, 737898726, 876106797, 917790709, 68719476736, 0]
def sLZ_52_r12 : List ℤ := [-17232411782, -753621927, 1383326979, 6168614319, 2354118154, 5273138882, 3136476370, 8221537702, 1902157367, 2089069736, 1002341802, -159663605, 68719476736]
def sLZ_52_arr : List (List ℤ) := [sLZ_52_r0, sLZ_52_r1, sLZ_52_r2, sLZ_52_r3, sLZ_52_r4, sLZ_52_r5, sLZ_52_r6, sLZ_52_r7, sLZ_52_r8, sLZ_52_r9, sLZ_52_r10, sLZ_52_r11, sLZ_52_r12]
def sDZ_52_arr : List ℤ := [8018548, 5892673, 259276, 102604, 26320, 213853, 30021, 141102, 71020, 68153, 44901, 50602, 41287]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_52 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨52, by omega⟩ r c : ℚ) / (sjDen ⟨52, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 28270263474353052451638684715666326830687116379305984049636191631756088752083433778037843675225298674969576378408847403909120000000000000000000000 68719476736 68719476736
      (fun i j : Fin 13 => matAt 52 sjMat26 (sIdx_52 i) (sIdx_52 j))
      (fun i j : Fin 13 => (sLZ_52_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => sDZ_52_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨52, by omega⟩) 68719476736 68719476736
      (fun i j : Fin 13 => sjNum ⟨52, by omega⟩ (sIdx_52 i) (sIdx_52 j))
      (fun i j : Fin 13 => (sLZ_52_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 13 => sDZ_52_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨52, by omega⟩ = 28270263474353052451638684715666326830687116379305984049636191631756088752083433778037843675225298674969576378408847403909120000000000000000000000 := rfl; have h2 : sjNum ⟨52, by omega⟩ = matAt 52 sjMat26 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_52 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 13).any (fun i => sIdx_52 i == r)) ||
         !((List.finRange 13).any (fun i => sIdx_52 i == c))
      then matAt 52 sjMat26 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 13).any (fun i => sIdx_52 i == r)) ||
         !((List.finRange 13).any (fun i => sIdx_52 i == c))
      then sjNum ⟨52, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨52, by omega⟩ = matAt 52 sjMat26 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_52 ∨ c ∉ Set.range sIdx_52) →
      (((sjNum ⟨52, by omega⟩ r c : ℚ) / (sjDen ⟨52, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 13).any (fun i => sIdx_52 i == r)) ||
        !((List.finRange 13).any (fun i => sIdx_52 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_52 hinj _ hsupp hsub

def sIdx_62 : Fin 11 → Fin 35 := fun i => ([⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_62_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_62_r1 : List ℤ := [18078081020, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_62_r2 : List ℤ := [-37215389572, -42774697915, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_62_r3 : List ℤ := [44835082323, -12150607506, -24442919578, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def sLZ_62_r4 : List ℤ := [21390134435, 35803142796, -14441419993, 2262772107, 68719476736, 0, 0, 0, 0, 0, 0]
def sLZ_62_r5 : List ℤ := [-94336901836, -79721271147, 58464879118, -22459919049, -29650709911, 68719476736, 0, 0, 0, 0, 0]
def sLZ_62_r6 : List ℤ := [-19300777179, 11414858054, 10108081024, -9019117504, -1414524733, 6375378426, 68719476736, 0, 0, 0, 0]
def sLZ_62_r7 : List ℤ := [-17861355860, 3046433135, 9858722573, -7148103168, -2568009000, 5882523351, 14868557209, 68719476736, 0, 0, 0]
def sLZ_62_r8 : List ℤ := [1989833314, 45378914200, -4153895577, -6501696282, 7957659878, -556598276, 21973709384, 6267533956, 68719476736, 0, 0]
def sLZ_62_r9 : List ℤ := [-2952096743, -74198736606, 6622212943, 10743260899, -12957901993, 810239016, -36150877367, -10329175661, -17620559637, 68719476736, 0]
def sLZ_62_r10 : List ℤ := [-12712137950, -13516117545, 8061415823, -2585284151, -4458801957, 4154952617, 2470329143, 1406722685, -1389474945, 931270481, 68719476736]
def sLZ_62_arr : List (List ℤ) := [sLZ_62_r0, sLZ_62_r1, sLZ_62_r2, sLZ_62_r3, sLZ_62_r4, sLZ_62_r5, sLZ_62_r6, sLZ_62_r7, sLZ_62_r8, sLZ_62_r9, sLZ_62_r10]
def sDZ_62_arr : List ℤ := [60226599, 9673275, 142832, 323385, 93604, 342384, 41472, 62795, 106566, 217547, 222389]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_62 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨62, by omega⟩ r c : ℚ) / (sjDen ⟨62, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 8262242575272594718534418599797369577289441166944011710866308256061415797787609966534987515123198289571911908206082785280000000000000000000000 68719476736 68719476736
      (fun i j : Fin 11 => matAt 62 sjMat31 (sIdx_62 i) (sIdx_62 j))
      (fun i j : Fin 11 => (sLZ_62_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => sDZ_62_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨62, by omega⟩) 68719476736 68719476736
      (fun i j : Fin 11 => sjNum ⟨62, by omega⟩ (sIdx_62 i) (sIdx_62 j))
      (fun i j : Fin 11 => (sLZ_62_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => sDZ_62_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨62, by omega⟩ = 8262242575272594718534418599797369577289441166944011710866308256061415797787609966534987515123198289571911908206082785280000000000000000000000 := rfl; have h2 : sjNum ⟨62, by omega⟩ = matAt 62 sjMat31 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_62 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 11).any (fun i => sIdx_62 i == r)) ||
         !((List.finRange 11).any (fun i => sIdx_62 i == c))
      then matAt 62 sjMat31 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 11).any (fun i => sIdx_62 i == r)) ||
         !((List.finRange 11).any (fun i => sIdx_62 i == c))
      then sjNum ⟨62, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨62, by omega⟩ = matAt 62 sjMat31 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_62 ∨ c ∉ Set.range sIdx_62) →
      (((sjNum ⟨62, by omega⟩ r c : ℚ) / (sjDen ⟨62, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 11).any (fun i => sIdx_62 i == r)) ||
        !((List.finRange 11).any (fun i => sIdx_62 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_62 hinj _ hsupp hsub

def sIdx_72 : Fin 8 → Fin 35 := fun i => ([⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_72_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0]
def sLZ_72_r1 : List ℤ := [-9413077, 68719476736, 0, 0, 0, 0, 0, 0]
def sLZ_72_r2 : List ℤ := [6221582, -5459270, 68719476736, 0, 0, 0, 0, 0]
def sLZ_72_r3 : List ℤ := [-526119, -235652, -569574, 68719476736, 0, 0, 0, 0]
def sLZ_72_r4 : List ℤ := [-5577335, 5469752, -15493574, -333951, 68719476736, 0, 0, 0]
def sLZ_72_r5 : List ℤ := [2637827, -1615603, 6209734, -1714766, -617165, 68719476736, 0, 0]
def sLZ_72_r6 : List ℤ := [1528314, -1516325, 2339750, 3128140, 810728, 1236088, 68719476736, 0]
def sLZ_72_r7 : List ℤ := [1974306, -243339, 4977999, 672909, -1050543, 901204, 242712, 68719476736]
def sLZ_72_arr : List (List ℤ) := [sLZ_72_r0, sLZ_72_r1, sLZ_72_r2, sLZ_72_r3, sLZ_72_r4, sLZ_72_r5, sLZ_72_r6, sLZ_72_r7]
def sDZ_72_arr : List ℤ := [87661, 292441, 66098, 109463, 180748, 310062, 149371, 259009]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_72 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨72, by omega⟩ r c : ℚ) / (sjDen ⟨72, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 170765773253751502939970181631533940846950596357585522674942528265064493778563894116063687142976735898545160192000000000000000000000 68719476736 68719476736
      (fun i j : Fin 8 => matAt 72 sjMat36 (sIdx_72 i) (sIdx_72 j))
      (fun i j : Fin 8 => (sLZ_72_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => sDZ_72_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨72, by omega⟩) 68719476736 68719476736
      (fun i j : Fin 8 => sjNum ⟨72, by omega⟩ (sIdx_72 i) (sIdx_72 j))
      (fun i j : Fin 8 => (sLZ_72_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 8 => sDZ_72_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨72, by omega⟩ = 170765773253751502939970181631533940846950596357585522674942528265064493778563894116063687142976735898545160192000000000000000000000 := rfl; have h2 : sjNum ⟨72, by omega⟩ = matAt 72 sjMat36 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_72 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 8).any (fun i => sIdx_72 i == r)) ||
         !((List.finRange 8).any (fun i => sIdx_72 i == c))
      then matAt 72 sjMat36 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 8).any (fun i => sIdx_72 i == r)) ||
         !((List.finRange 8).any (fun i => sIdx_72 i == c))
      then sjNum ⟨72, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨72, by omega⟩ = matAt 72 sjMat36 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_72 ∨ c ∉ Set.range sIdx_72) →
      (((sjNum ⟨72, by omega⟩ r c : ℚ) / (sjDen ⟨72, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 8).any (fun i => sIdx_72 i == r)) ||
        !((List.finRange 8).any (fun i => sIdx_72 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_72 hinj _ hsupp hsub

def sIdx_82 : Fin 6 → Fin 35 := fun i => ([⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_82_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0]
def sLZ_82_r1 : List ℤ := [-18578585, 68719476736, 0, 0, 0, 0]
def sLZ_82_r2 : List ℤ := [21746707, -10735366, 68719476736, 0, 0, 0]
def sLZ_82_r3 : List ℤ := [-11835843, 5249567, -8640213, 68719476736, 0, 0]
def sLZ_82_r4 : List ℤ := [-12745129, 4153875, -6644518, 2550949, 68719476736, 0]
def sLZ_82_r5 : List ℤ := [-5878068, 2844070, -4389001, 1290907, 2858959, 68719476736]
def sLZ_82_arr : List (List ℤ) := [sLZ_82_r0, sLZ_82_r1, sLZ_82_r2, sLZ_82_r3, sLZ_82_r4, sLZ_82_r5]
def sDZ_82_arr : List ℤ := [79817, 358542, 269027, 362068, 184586, 381211]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_82 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨82, by omega⟩ r c : ℚ) / (sjDen ⟨82, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 617014688014450897911203118491321031343935335717102333750530549848323994256428434740614079685738496000000000000000000000 68719476736 68719476736
      (fun i j : Fin 6 => matAt 82 sjMat41 (sIdx_82 i) (sIdx_82 j))
      (fun i j : Fin 6 => (sLZ_82_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => sDZ_82_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨82, by omega⟩) 68719476736 68719476736
      (fun i j : Fin 6 => sjNum ⟨82, by omega⟩ (sIdx_82 i) (sIdx_82 j))
      (fun i j : Fin 6 => (sLZ_82_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => sDZ_82_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨82, by omega⟩ = 617014688014450897911203118491321031343935335717102333750530549848323994256428434740614079685738496000000000000000000000 := rfl; have h2 : sjNum ⟨82, by omega⟩ = matAt 82 sjMat41 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_82 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 6).any (fun i => sIdx_82 i == r)) ||
         !((List.finRange 6).any (fun i => sIdx_82 i == c))
      then matAt 82 sjMat41 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 6).any (fun i => sIdx_82 i == r)) ||
         !((List.finRange 6).any (fun i => sIdx_82 i == c))
      then sjNum ⟨82, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨82, by omega⟩ = matAt 82 sjMat41 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_82 ∨ c ∉ Set.range sIdx_82) →
      (((sjNum ⟨82, by omega⟩ r c : ℚ) / (sjDen ⟨82, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 6).any (fun i => sIdx_82 i == r)) ||
        !((List.finRange 6).any (fun i => sIdx_82 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_82 hinj _ hsupp hsub

def sIdx_92 : Fin 3 → Fin 35 := fun i => ([⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_92_r0 : List ℤ := [8589934592, 0, 0]
def sLZ_92_r1 : List ℤ := [-455761, 8589934592, 0]
def sLZ_92_r2 : List ℤ := [1001090, -477014, 8589934592]
def sLZ_92_arr : List (List ℤ) := [sLZ_92_r0, sLZ_92_r1, sLZ_92_r2]
def sDZ_92_arr : List ℤ := [32326, 18732, 27807]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_92 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨92, by omega⟩ r c : ℚ) / (sjDen ⟨92, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 23324094298786902181608188734242784544717332446194195497094110671563652225939013632000000000000000000 8589934592 8589934592
      (fun i j : Fin 3 => matAt 92 sjMat46 (sIdx_92 i) (sIdx_92 j))
      (fun i j : Fin 3 => (sLZ_92_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => sDZ_92_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨92, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 3 => sjNum ⟨92, by omega⟩ (sIdx_92 i) (sIdx_92 j))
      (fun i j : Fin 3 => (sLZ_92_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 3 => sDZ_92_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨92, by omega⟩ = 23324094298786902181608188734242784544717332446194195497094110671563652225939013632000000000000000000 := rfl; have h2 : sjNum ⟨92, by omega⟩ = matAt 92 sjMat46 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_92 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 3).any (fun i => sIdx_92 i == r)) ||
         !((List.finRange 3).any (fun i => sIdx_92 i == c))
      then matAt 92 sjMat46 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 3).any (fun i => sIdx_92 i == r)) ||
         !((List.finRange 3).any (fun i => sIdx_92 i == c))
      then sjNum ⟨92, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨92, by omega⟩ = matAt 92 sjMat46 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_92 ∨ c ∉ Set.range sIdx_92) →
      (((sjNum ⟨92, by omega⟩ r c : ℚ) / (sjDen ⟨92, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 3).any (fun i => sIdx_92 i == r)) ||
        !((List.finRange 3).any (fun i => sIdx_92 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_92 hinj _ hsupp hsub

def sIdx_102 : Fin 1 → Fin 35 := fun i => ([⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_102_r0 : List ℤ := [4294967296]
def sLZ_102_arr : List (List ℤ) := [sLZ_102_r0]
def sDZ_102_arr : List ℤ := [8275]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_102 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨102, by omega⟩ r c : ℚ) / (sjDen ⟨102, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 1451438966884638859619938756621304420229061291640233998454800506880000000000000000000 4294967296 4294967296
      (fun i j : Fin 1 => matAt 102 sjMat51 (sIdx_102 i) (sIdx_102 j))
      (fun i j : Fin 1 => (sLZ_102_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => sDZ_102_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨102, by omega⟩) 4294967296 4294967296
      (fun i j : Fin 1 => sjNum ⟨102, by omega⟩ (sIdx_102 i) (sIdx_102 j))
      (fun i j : Fin 1 => (sLZ_102_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => sDZ_102_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨102, by omega⟩ = 1451438966884638859619938756621304420229061291640233998454800506880000000000000000000 := rfl; have h2 : sjNum ⟨102, by omega⟩ = matAt 102 sjMat51 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_102 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 1).any (fun i => sIdx_102 i == r)) ||
         !((List.finRange 1).any (fun i => sIdx_102 i == c))
      then matAt 102 sjMat51 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 1).any (fun i => sIdx_102 i == r)) ||
         !((List.finRange 1).any (fun i => sIdx_102 i == c))
      then sjNum ⟨102, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨102, by omega⟩ = matAt 102 sjMat51 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_102 ∨ c ∉ Set.range sIdx_102) →
      (((sjNum ⟨102, by omega⟩ r c : ℚ) / (sjDen ⟨102, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 1).any (fun i => sIdx_102 i == r)) ||
        !((List.finRange 1).any (fun i => sIdx_102 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_102 hinj _ hsupp hsub

end PIQEC.Lower.N34
