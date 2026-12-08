import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

def sIdx_8 : Fin 4 → Fin 35 := fun i => ([⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_8_r0 : List ℤ := [137438953472, 0, 0, 0]
def sLZ_8_r1 : List ℤ := [146567841758, 137438953472, 0, 0]
def sLZ_8_r2 : List ℤ := [42770468038, 16774028655, 137438953472, 0]
def sLZ_8_r3 : List ℤ := [24846250251, 9750088235, 17103598593, 137438953472]
def sLZ_8_arr : List (List ℤ) := [sLZ_8_r0, sLZ_8_r1, sLZ_8_r2, sLZ_8_r3]
def sDZ_8_arr : List ℤ := [7812871, 119406, 11575, 8824]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_8 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨8, by omega⟩ r c : ℚ) / (sjDen ⟨8, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 8213123800706616804478108621326158138579570009981092294934474479838226427989196800000000000000000000 137438953472 137438953472
      (fun i j : Fin 4 => matAt 8 sjMat4 (sIdx_8 i) (sIdx_8 j))
      (fun i j : Fin 4 => (sLZ_8_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => sDZ_8_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨8, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 4 => sjNum ⟨8, by omega⟩ (sIdx_8 i) (sIdx_8 j))
      (fun i j : Fin 4 => (sLZ_8_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => sDZ_8_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨8, by omega⟩ = 8213123800706616804478108621326158138579570009981092294934474479838226427989196800000000000000000000 := rfl; have h2 : sjNum ⟨8, by omega⟩ = matAt 8 sjMat4 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_8 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 4).any (fun i => sIdx_8 i == r)) ||
         !((List.finRange 4).any (fun i => sIdx_8 i == c))
      then matAt 8 sjMat4 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 4).any (fun i => sIdx_8 i == r)) ||
         !((List.finRange 4).any (fun i => sIdx_8 i == c))
      then sjNum ⟨8, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨8, by omega⟩ = matAt 8 sjMat4 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_8 ∨ c ∉ Set.range sIdx_8) →
      (((sjNum ⟨8, by omega⟩ r c : ℚ) / (sjDen ⟨8, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 4).any (fun i => sIdx_8 i == r)) ||
        !((List.finRange 4).any (fun i => sIdx_8 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_8 hinj _ hsupp hsub

def sIdx_18 : Fin 10 → Fin 35 := fun i => ([⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_18_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_18_r1 : List ℤ := [-236973265265, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_18_r2 : List ℤ := [179916010683, -35671899560, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def sLZ_18_r3 : List ℤ := [-271044352714, 104549089768, -77181619929, 137438953472, 0, 0, 0, 0, 0, 0]
def sLZ_18_r4 : List ℤ := [32306589881, -119614538467, -119516265530, -5643764277, 137438953472, 0, 0, 0, 0, 0]
def sLZ_18_r5 : List ℤ := [86702494574, -159556911671, -130886214741, -11917484232, 132600740075, 137438953472, 0, 0, 0, 0]
def sLZ_18_r6 : List ℤ := [-180616308170, -49250187762, -186479806457, 17910156149, 109324105492, 56483088292, 137438953472, 0, 0, 0]
def sLZ_18_r7 : List ℤ := [-214175618720, 161776370882, 36738321801, 25727267889, -85777046501, -107806946372, 10004557353, 137438953472, 0, 0]
def sLZ_18_r8 : List ℤ := [73265162231, 101141045780, 172569674343, -5755348992, -125613658647, -98721841841, -26548996200, -8496722406, 137438953472, 0]
def sLZ_18_r9 : List ℤ := [83899418162, -70188737795, -23418955383, -10161341007, 41272389045, 53881647130, -5178117838, -1456858352, 70494675659, 137438953472]
def sLZ_18_arr : List (List ℤ) := [sLZ_18_r0, sLZ_18_r1, sLZ_18_r2, sLZ_18_r3, sLZ_18_r4, sLZ_18_r5, sLZ_18_r6, sLZ_18_r7, sLZ_18_r8, sLZ_18_r9]
def sDZ_18_arr : List ℤ := [2706167, 3060905, 101151, 131161, 134638, 35082, 165706, 103319, 6513, 12240]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_18 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨18, by omega⟩ r c : ℚ) / (sjDen ⟨18, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 805920905894503309459844082090747147055527021489278917965829263224359321183305137445505630081790576752066560000000000000000000000 137438953472 137438953472
      (fun i j : Fin 10 => matAt 18 sjMat9 (sIdx_18 i) (sIdx_18 j))
      (fun i j : Fin 10 => (sLZ_18_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => sDZ_18_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨18, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 10 => sjNum ⟨18, by omega⟩ (sIdx_18 i) (sIdx_18 j))
      (fun i j : Fin 10 => (sLZ_18_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => sDZ_18_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨18, by omega⟩ = 805920905894503309459844082090747147055527021489278917965829263224359321183305137445505630081790576752066560000000000000000000000 := rfl; have h2 : sjNum ⟨18, by omega⟩ = matAt 18 sjMat9 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_18 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 10).any (fun i => sIdx_18 i == r)) ||
         !((List.finRange 10).any (fun i => sIdx_18 i == c))
      then matAt 18 sjMat9 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 10).any (fun i => sIdx_18 i == r)) ||
         !((List.finRange 10).any (fun i => sIdx_18 i == c))
      then sjNum ⟨18, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨18, by omega⟩ = matAt 18 sjMat9 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_18 ∨ c ∉ Set.range sIdx_18) →
      (((sjNum ⟨18, by omega⟩ r c : ℚ) / (sjDen ⟨18, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 10).any (fun i => sIdx_18 i == r)) ||
        !((List.finRange 10).any (fun i => sIdx_18 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_18 hinj _ hsupp hsub

def sIdx_28 : Fin 14 → Fin 35 := fun i => ([⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_28_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_28_r1 : List ℤ := [-76277338921, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_28_r2 : List ℤ := [-73353366756, 357740182875, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_28_r3 : List ℤ := [-104170675033, 300574466410, 77708248988, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_28_r4 : List ℤ := [66355455592, 59583957882, 38754649875, -112867488352, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_28_r5 : List ℤ := [2841525773, -202562908905, -76139377559, -69811235687, 4846169406, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_28_r6 : List ℤ := [8732730055, -36873692102, -17703994825, -129094581016, 58252000183, 92241348470, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def sLZ_28_r7 : List ℤ := [-29829455044, -95091405589, -33800473383, 192126114734, -111505663431, -81388354035, -118835583954, 137438953472, 0, 0, 0, 0, 0, 0]
def sLZ_28_r8 : List ℤ := [34343852831, -20939371301, 2569663980, -38106249553, 21802810380, 6371849120, 19627054940, -12247293949, 137438953472, 0, 0, 0, 0, 0]
def sLZ_28_r9 : List ℤ := [59417136976, -181117997852, -65843173371, -374017482089, 164571110144, 263214361479, 186359042613, -95016812276, 12253082500, 137438953472, 0, 0, 0, 0]
def sLZ_28_r10 : List ℤ := [-45885407837, -216425881903, -109836409144, -260868533794, 85165534995, 274843955921, 115991278194, -48650465639, 1013832955, 42914112802, 137438953472, 0, 0, 0]
def sLZ_28_r11 : List ℤ := [-76653594500, 63897950855, 2063184999, 112486095600, -59345298279, -37976730212, -56841168590, 33475537016, -7689810971, -18335681192, 1054947151, 137438953472, 0, 0]
def sLZ_28_r12 : List ℤ := [-60085362356, -141254101419, -77992961550, -92834516186, 12712743634, 149044047548, 31943327719, -6572175594, -3714171003, 14374274401, 24646234013, 7176704667, 137438953472, 0]
def sLZ_28_r13 : List ℤ := [-55870235715, 105867336624, 16089193058, -34381999053, 21103483954, 34751452352, 30117445434, -14794262518, -1371711423, 8523666386, 9971559023, 2976362389, 30846025144, 137438953472]
def sLZ_28_arr : List (List ℤ) := [sLZ_28_r0, sLZ_28_r1, sLZ_28_r2, sLZ_28_r3, sLZ_28_r4, sLZ_28_r5, sLZ_28_r6, sLZ_28_r7, sLZ_28_r8, sLZ_28_r9, sLZ_28_r10, sLZ_28_r11, sLZ_28_r12, sLZ_28_r13]
def sDZ_28_arr : List ℤ := [32179083, 1287342, 409140, 583700, 333702, 70789, 115348, 205393, 141063, 273704, 203605, 162965, 28552, 186346]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_28 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨28, by omega⟩ r c : ℚ) / (sjDen ⟨28, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 62951660036889677596566005341497717338928703102075706857635924551913699363320943073601490694330034271021446215640815220545290240000000000000000000000 137438953472 137438953472
      (fun i j : Fin 14 => matAt 28 sjMat14 (sIdx_28 i) (sIdx_28 j))
      (fun i j : Fin 14 => (sLZ_28_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => sDZ_28_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨28, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 14 => sjNum ⟨28, by omega⟩ (sIdx_28 i) (sIdx_28 j))
      (fun i j : Fin 14 => (sLZ_28_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => sDZ_28_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨28, by omega⟩ = 62951660036889677596566005341497717338928703102075706857635924551913699363320943073601490694330034271021446215640815220545290240000000000000000000000 := rfl; have h2 : sjNum ⟨28, by omega⟩ = matAt 28 sjMat14 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_28 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 14).any (fun i => sIdx_28 i == r)) ||
         !((List.finRange 14).any (fun i => sIdx_28 i == c))
      then matAt 28 sjMat14 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 14).any (fun i => sIdx_28 i == r)) ||
         !((List.finRange 14).any (fun i => sIdx_28 i == c))
      then sjNum ⟨28, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨28, by omega⟩ = matAt 28 sjMat14 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_28 ∨ c ∉ Set.range sIdx_28) →
      (((sjNum ⟨28, by omega⟩ r c : ℚ) / (sjDen ⟨28, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 14).any (fun i => sIdx_28 i == r)) ||
        !((List.finRange 14).any (fun i => sIdx_28 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_28 hinj _ hsupp hsub

def sIdx_38 : Fin 17 → Fin 35 := fun i => ([⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_38_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_38_r1 : List ℤ := [28347424442, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_38_r2 : List ℤ := [-52280475090, -141526873776, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_38_r3 : List ℤ := [7850010288, -82499786701, 84573751065, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_38_r4 : List ℤ := [-231677864, 184849145223, -192016903016, -75841428103, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_38_r5 : List ℤ := [48181133486, 73110648328, -83537394259, -22226467994, 13953672237, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_38_r6 : List ℤ := [54973446653, -201537166503, 200760261350, 91528552298, -50669492854, -15443724206, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_38_r7 : List ℤ := [-124618513254, -127487922761, 152231385489, 32375663433, -21733437220, -24282407311, 15480165173, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_38_r8 : List ℤ := [-71554071373, -48278257421, 61516958439, 8376060380, -6634200930, -11421061466, 165603162, 38729241882, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_38_r9 : List ℤ := [-70848041407, 51499834409, -42302549881, -32491372601, 16621748223, -1202389499, -34524133339, 18917349952, 30722792106, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def sLZ_38_r10 : List ℤ := [65823972259, -73436440436, 65842572951, 40630128773, -21428422515, -1486174594, 40966686266, -12567598524, -25681621813, -20098874526, 274877906944, 0, 0, 0, 0, 0, 0]
def sLZ_38_r11 : List ℤ := [-37709211052, 46780362746, -42719698568, -25292211689, 13365815679, 1280476063, -25162524888, 6259909869, 14212937899, 12089709777, -6722123094, 274877906944, 0, 0, 0, 0, 0]
def sLZ_38_r12 : List ℤ := [-62819288719, 81738712123, -74987669554, -43563944914, 23177920464, 2566691981, -43187006874, 9673390877, 23340955537, 20485804028, -11538814502, 33928542006, 274877906944, 0, 0, 0, 0]
def sLZ_38_r13 : List ℤ := [-145935975214, 45236021624, -23868660588, -41888774916, 20019211737, -8672015542, -49801488015, 50878575945, 69856744549, 31700792363, -16645325900, 47974890607, 55308491078, 274877906944, 0, 0, 0]
def sLZ_38_r14 : List ℤ := [27182605901, 25994544317, -31326062949, -6316305442, 4317691001, 5122584368, -2731215281, -16218452879, -16794518943, -2117842348, 689159170, -1553578569, -1633521051, -7989438078, 274877906944, 0, 0]
def sLZ_38_r15 : List ℤ := [-178597054457, -144184232902, 178290291682, 30719973384, -22065889229, -30859803582, 8653097729, 101289019539, 107348569789, 16876120619, -6328621900, 16108384474, 17456373620, 56170575909, -14598504350, 274877906944, 0]
def sLZ_38_r16 : List ℤ := [-19440650910, 46008054624, -44855891317, -22141691843, 11904563239, 2936870148, -20520043822, -924151039, 4887466072, 8681345723, -4990561006, 14873158402, 17147048929, 14299459291, 752168986, -1011937360, 274877906944]
def sLZ_38_arr : List (List ℤ) := [sLZ_38_r0, sLZ_38_r1, sLZ_38_r2, sLZ_38_r3, sLZ_38_r4, sLZ_38_r5, sLZ_38_r6, sLZ_38_r7, sLZ_38_r8, sLZ_38_r9, sLZ_38_r10, sLZ_38_r11, sLZ_38_r12, sLZ_38_r13, sLZ_38_r14, sLZ_38_r15, sLZ_38_r16]
def sDZ_38_arr : List ℤ := [230191230, 89745279, 285199, 210623, 705154, 441225, 458664, 290782, 104772, 349870, 648842, 127701, 174077, 220390, 236138, 728005, 442928]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_38 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨38, by omega⟩ r c : ℚ) / (sjDen ⟨38, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 37214703795704401613146918064793964276313457628681537238138381864255320521401701186669871531275174778827637037458730145640972772489474751856640000000000000000000000 274877906944 274877906944
      (fun i j : Fin 17 => matAt 38 sjMat19 (sIdx_38 i) (sIdx_38 j))
      (fun i j : Fin 17 => (sLZ_38_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => sDZ_38_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨38, by omega⟩) 274877906944 274877906944
      (fun i j : Fin 17 => sjNum ⟨38, by omega⟩ (sIdx_38 i) (sIdx_38 j))
      (fun i j : Fin 17 => (sLZ_38_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 17 => sDZ_38_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨38, by omega⟩ = 37214703795704401613146918064793964276313457628681537238138381864255320521401701186669871531275174778827637037458730145640972772489474751856640000000000000000000000 := rfl; have h2 : sjNum ⟨38, by omega⟩ = matAt 38 sjMat19 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_38 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 17).any (fun i => sIdx_38 i == r)) ||
         !((List.finRange 17).any (fun i => sIdx_38 i == c))
      then matAt 38 sjMat19 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 17).any (fun i => sIdx_38 i == r)) ||
         !((List.finRange 17).any (fun i => sIdx_38 i == c))
      then sjNum ⟨38, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨38, by omega⟩ = matAt 38 sjMat19 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_38 ∨ c ∉ Set.range sIdx_38) →
      (((sjNum ⟨38, by omega⟩ r c : ℚ) / (sjDen ⟨38, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 17).any (fun i => sIdx_38 i == r)) ||
        !((List.finRange 17).any (fun i => sIdx_38 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_38 hinj _ hsupp hsub

def sIdx_48 : Fin 14 → Fin 35 := fun i => ([⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_48_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_48_r1 : List ℤ := [-29739722551, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_48_r2 : List ℤ := [-23197888119, -20036114421, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_48_r3 : List ℤ := [24692840475, 310782506, -13408000880, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_48_r4 : List ℤ := [12518253431, 198618655776, -212198136359, 24572241816, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_48_r5 : List ℤ := [-30826259080, -343541851656, 378673200461, -43368327936, -110890291353, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_48_r6 : List ℤ := [-49804255462, -361042263248, 402056501894, -55475204301, -119104272913, 53252683622, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def sLZ_48_r7 : List ℤ := [-70594575472, -81896956295, 115262166355, -41660894434, -31525983306, 11181750257, 36426968710, 68719476736, 0, 0, 0, 0, 0, 0]
def sLZ_48_r8 : List ℤ := [-20120740858, 62423846891, -55430388445, -3388796315, 19423442042, -8898125796, -2208320343, 2827509620, 68719476736, 0, 0, 0, 0, 0]
def sLZ_48_r9 : List ℤ := [10890448688, 137802758322, -141325066657, 21220143031, 48540593037, -17730234366, -30410565863, -2027884478, 98776440, 68719476736, 0, 0, 0, 0]
def sLZ_48_r10 : List ℤ := [16166058860, 408952655241, -427693019982, 48297992652, 136613435937, -57429623922, -66034861568, 776159897, 6435460829, 4349200153, 68719476736, 0, 0, 0]
def sLZ_48_r11 : List ℤ := [1601852781, -274402787209, 280797763924, -26800175118, -91187824607, 38391102620, 40910790326, -1747639296, -6507575953, -2835847659, -3158065201, 68719476736, 0, 0]
def sLZ_48_r12 : List ℤ := [-13221576752, -366583590874, 387867904459, -40373558532, -120268566575, 53052525261, 52675934096, -2424457082, -6911690120, -1595942225, -2688719321, 36640568446, 68719476736, 0]
def sLZ_48_r13 : List ℤ := [-9887964164, 39298775185, -29856863298, 2068051219, 15013496991, -3659141630, -9925436849, -537553430, 1626958197, 2820105958, 1912400846, -22684413185, -110911217, 68719476736]
def sLZ_48_arr : List (List ℤ) := [sLZ_48_r0, sLZ_48_r1, sLZ_48_r2, sLZ_48_r3, sLZ_48_r4, sLZ_48_r5, sLZ_48_r6, sLZ_48_r7, sLZ_48_r8, sLZ_48_r9, sLZ_48_r10, sLZ_48_r11, sLZ_48_r12, sLZ_48_r13]
def sDZ_48_arr : List ℤ := [25803715, 109426, 21825, 13463, 400636, 70043, 19516, 125699, 26159, 84184, 143905, 8335, 63856, 134537]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_48 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨48, by omega⟩ r c : ℚ) / (sjDen ⟨48, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 296883323700455592471478217992057883429548830019085228861311398649356470809362405297375269914669551685649966286852056972085166080000000000000000000000 68719476736 68719476736
      (fun i j : Fin 14 => matAt 48 sjMat24 (sIdx_48 i) (sIdx_48 j))
      (fun i j : Fin 14 => (sLZ_48_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => sDZ_48_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨48, by omega⟩) 68719476736 68719476736
      (fun i j : Fin 14 => sjNum ⟨48, by omega⟩ (sIdx_48 i) (sIdx_48 j))
      (fun i j : Fin 14 => (sLZ_48_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => sDZ_48_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨48, by omega⟩ = 296883323700455592471478217992057883429548830019085228861311398649356470809362405297375269914669551685649966286852056972085166080000000000000000000000 := rfl; have h2 : sjNum ⟨48, by omega⟩ = matAt 48 sjMat24 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_48 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 14).any (fun i => sIdx_48 i == r)) ||
         !((List.finRange 14).any (fun i => sIdx_48 i == c))
      then matAt 48 sjMat24 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 14).any (fun i => sIdx_48 i == r)) ||
         !((List.finRange 14).any (fun i => sIdx_48 i == c))
      then sjNum ⟨48, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨48, by omega⟩ = matAt 48 sjMat24 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_48 ∨ c ∉ Set.range sIdx_48) →
      (((sjNum ⟨48, by omega⟩ r c : ℚ) / (sjDen ⟨48, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 14).any (fun i => sIdx_48 i == r)) ||
        !((List.finRange 14).any (fun i => sIdx_48 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_48 hinj _ hsupp hsub

def sIdx_58 : Fin 12 → Fin 35 := fun i => ([⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_58_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_58_r1 : List ℤ := [208894799483, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_58_r2 : List ℤ := [-67542489912, -20959916836, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_58_r3 : List ℤ := [-50669766056, -15727026199, 10460917407, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_58_r4 : List ℤ := [72184060202, 22402165007, -14932239997, -12754322461, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def sLZ_58_r5 : List ℤ := [-91165979983, -28292931603, 18854078334, 16103106637, -20759887328, 68719476736, 0, 0, 0, 0, 0, 0]
def sLZ_58_r6 : List ℤ := [-9713271606, -3012130125, 2031554977, 1696566181, -2223652785, 3503555582, 68719476736, 0, 0, 0, 0, 0]
def sLZ_58_r7 : List ℤ := [-63525163782, -19713327862, 13140985832, 11199175328, -14456154444, 22877613321, 150402121, 68719476736, 0, 0, 0, 0]
def sLZ_58_r8 : List ℤ := [76710061392, 23806210188, -15861325690, -13540375951, 17460572333, -27623535160, -179100265, -2883140929, 68719476736, 0, 0, 0]
def sLZ_58_r9 : List ℤ := [55681748273, 17282103570, -11502886908, -9860446100, 12679949071, -20035817993, -130123762, -2074774965, 795314314, 68719476736, 0, 0]
def sLZ_58_r10 : List ℤ := [-226331155982, -70242956022, 46781183507, 40014970421, -51530958141, 81455690058, 530699081, 8465209967, -3243029063, -7899456739, 68719476736, 0]
def sLZ_58_r11 : List ℤ := [-13492786040, -4187849731, 2773522417, 2388101704, -3061376972, 4857851192, 28226164, 509313593, -195293546, -470725324, 416495239, 68719476736]
def sLZ_58_arr : List (List ℤ) := [sLZ_58_r0, sLZ_58_r1, sLZ_58_r2, sLZ_58_r3, sLZ_58_r4, sLZ_58_r5, sLZ_58_r6, sLZ_58_r7, sLZ_58_r8, sLZ_58_r9, sLZ_58_r10, sLZ_58_r11]
def sDZ_58_arr : List ℤ := [1522642, 1552515, 42645, 29831, 28671, 17426, 147253, 60985, 185680, 54534, 243865, 62957]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_58 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨58, by omega⟩ r c : ℚ) / (sjDen ⟨58, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 653069789278316067570462421127377463144900668035808148039298278392935335038032625069763260660356669050679821550570732257280000000000000000000000 68719476736 68719476736
      (fun i j : Fin 12 => matAt 58 sjMat29 (sIdx_58 i) (sIdx_58 j))
      (fun i j : Fin 12 => (sLZ_58_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => sDZ_58_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨58, by omega⟩) 68719476736 68719476736
      (fun i j : Fin 12 => sjNum ⟨58, by omega⟩ (sIdx_58 i) (sIdx_58 j))
      (fun i j : Fin 12 => (sLZ_58_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 12 => sDZ_58_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨58, by omega⟩ = 653069789278316067570462421127377463144900668035808148039298278392935335038032625069763260660356669050679821550570732257280000000000000000000000 := rfl; have h2 : sjNum ⟨58, by omega⟩ = matAt 58 sjMat29 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_58 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 12).any (fun i => sIdx_58 i == r)) ||
         !((List.finRange 12).any (fun i => sIdx_58 i == c))
      then matAt 58 sjMat29 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 12).any (fun i => sIdx_58 i == r)) ||
         !((List.finRange 12).any (fun i => sIdx_58 i == c))
      then sjNum ⟨58, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨58, by omega⟩ = matAt 58 sjMat29 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_58 ∨ c ∉ Set.range sIdx_58) →
      (((sjNum ⟨58, by omega⟩ r c : ℚ) / (sjDen ⟨58, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 12).any (fun i => sIdx_58 i == r)) ||
        !((List.finRange 12).any (fun i => sIdx_58 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_58 hinj _ hsupp hsub

def sIdx_68 : Fin 9 → Fin 35 := fun i => ([⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_68_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_68_r1 : List ℤ := [-161597370512, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def sLZ_68_r2 : List ℤ := [94784866424, -30524905433, 68719476736, 0, 0, 0, 0, 0, 0]
def sLZ_68_r3 : List ℤ := [11787914961, -3795093194, 3902868777, 68719476736, 0, 0, 0, 0, 0]
def sLZ_68_r4 : List ℤ := [-317464910105, 102238400703, -105322473327, -1796326563, 68719476736, 0, 0, 0, 0]
def sLZ_68_r5 : List ℤ := [-81528731193, 26255768471, -27043116759, -462826331, 9707608859, 68719476736, 0, 0, 0]
def sLZ_68_r6 : List ℤ := [72308689466, -23287125653, 24004319474, 405314749, -8615082971, -4676013890, 68719476736, 0, 0]
def sLZ_68_r7 : List ℤ := [-242031764308, 77947261015, -80319040306, -1363864387, 28827626108, 15682203640, -2875116352, 68719476736, 0]
def sLZ_68_r8 : List ℤ := [-46647829971, 15024585891, -15457066918, -263944572, 5556857223, 3027984194, -550687315, 1996181922, 68719476736]
def sLZ_68_arr : List (List ℤ) := [sLZ_68_r0, sLZ_68_r1, sLZ_68_r2, sLZ_68_r3, sLZ_68_r4, sLZ_68_r5, sLZ_68_r6, sLZ_68_r7, sLZ_68_r8]
def sDZ_68_arr : List ℤ := [763788, 351637, 48602, 191814, 245677, 52134, 233509, 213461, 87824]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_68 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨68, by omega⟩ r c : ℚ) / (sjDen ⟨68, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 177774594555992434191071566477628203462581959964609902388209734642552358218866690465870822823975433232815883288576000000000000000000000 68719476736 68719476736
      (fun i j : Fin 9 => matAt 68 sjMat34 (sIdx_68 i) (sIdx_68 j))
      (fun i j : Fin 9 => (sLZ_68_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => sDZ_68_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨68, by omega⟩) 68719476736 68719476736
      (fun i j : Fin 9 => sjNum ⟨68, by omega⟩ (sIdx_68 i) (sIdx_68 j))
      (fun i j : Fin 9 => (sLZ_68_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => sDZ_68_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨68, by omega⟩ = 177774594555992434191071566477628203462581959964609902388209734642552358218866690465870822823975433232815883288576000000000000000000000 := rfl; have h2 : sjNum ⟨68, by omega⟩ = matAt 68 sjMat34 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_68 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 9).any (fun i => sIdx_68 i == r)) ||
         !((List.finRange 9).any (fun i => sIdx_68 i == c))
      then matAt 68 sjMat34 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 9).any (fun i => sIdx_68 i == r)) ||
         !((List.finRange 9).any (fun i => sIdx_68 i == c))
      then sjNum ⟨68, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨68, by omega⟩ = matAt 68 sjMat34 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_68 ∨ c ∉ Set.range sIdx_68) →
      (((sjNum ⟨68, by omega⟩ r c : ℚ) / (sjDen ⟨68, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 9).any (fun i => sIdx_68 i == r)) ||
        !((List.finRange 9).any (fun i => sIdx_68 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_68 hinj _ hsupp hsub

def sIdx_78 : Fin 7 → Fin 35 := fun i => ([⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_78_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0]
def sLZ_78_r1 : List ℤ := [-3776125, 68719476736, 0, 0, 0, 0, 0]
def sLZ_78_r2 : List ℤ := [2857004, -4245876, 68719476736, 0, 0, 0, 0]
def sLZ_78_r3 : List ℤ := [147537, -240636, 314225, 68719476736, 0, 0, 0]
def sLZ_78_r4 : List ℤ := [-6294516, 7706190, -4062873, 649048, 68719476736, 0, 0]
def sLZ_78_r5 : List ℤ := [-3224857, 4139412, -2151756, -1456926, 1716114, 68719476736, 0]
def sLZ_78_r6 : List ℤ := [-191365, -407446, -1009743, -1085558, -221923, 275732, 68719476736]
def sLZ_78_arr : List (List ℤ) := [sLZ_78_r0, sLZ_78_r1, sLZ_78_r2, sLZ_78_r3, sLZ_78_r4, sLZ_78_r5, sLZ_78_r6]
def sDZ_78_arr : List ℤ := [311670, 114745, 177299, 78986, 271956, 271897, 211086]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_78 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨78, by omega⟩ r c : ℚ) / (sjDen ⟨78, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 214332221495272426098586175957293165728357728466660803256560326472812447910526954127846089221429909808192946176000000000000000000000 68719476736 68719476736
      (fun i j : Fin 7 => matAt 78 sjMat39 (sIdx_78 i) (sIdx_78 j))
      (fun i j : Fin 7 => (sLZ_78_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => sDZ_78_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨78, by omega⟩) 68719476736 68719476736
      (fun i j : Fin 7 => sjNum ⟨78, by omega⟩ (sIdx_78 i) (sIdx_78 j))
      (fun i j : Fin 7 => (sLZ_78_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 7 => sDZ_78_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨78, by omega⟩ = 214332221495272426098586175957293165728357728466660803256560326472812447910526954127846089221429909808192946176000000000000000000000 := rfl; have h2 : sjNum ⟨78, by omega⟩ = matAt 78 sjMat39 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_78 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 7).any (fun i => sIdx_78 i == r)) ||
         !((List.finRange 7).any (fun i => sIdx_78 i == c))
      then matAt 78 sjMat39 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 7).any (fun i => sIdx_78 i == r)) ||
         !((List.finRange 7).any (fun i => sIdx_78 i == c))
      then sjNum ⟨78, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨78, by omega⟩ = matAt 78 sjMat39 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_78 ∨ c ∉ Set.range sIdx_78) →
      (((sjNum ⟨78, by omega⟩ r c : ℚ) / (sjDen ⟨78, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 7).any (fun i => sIdx_78 i == r)) ||
        !((List.finRange 7).any (fun i => sIdx_78 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_78 hinj _ hsupp hsub

def sIdx_88 : Fin 4 → Fin 35 := fun i => ([⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_88_r0 : List ℤ := [8589934592, 0, 0, 0]
def sLZ_88_r1 : List ℤ := [-22757821873, 8589934592, 0, 0]
def sLZ_88_r2 : List ℤ := [21498233657, -7242354805, 8589934592, 0]
def sLZ_88_r3 : List ℤ := [-3141506121, 1058397085, -794738980, 8589934592]
def sLZ_88_arr : List (List ℤ) := [sLZ_88_r0, sLZ_88_r1, sLZ_88_r2, sLZ_88_r3]
def sDZ_88_arr : List ℤ := [9483749, 250425, 33866, 5077]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_88 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨88, by omega⟩ r c : ℚ) / (sjDen ⟨88, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 257328596408513684723971434836083389526084074474097444953080732858732338106980778840604278784000000000000000000 8589934592 8589934592
      (fun i j : Fin 4 => matAt 88 sjMat44 (sIdx_88 i) (sIdx_88 j))
      (fun i j : Fin 4 => (sLZ_88_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => sDZ_88_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨88, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 4 => sjNum ⟨88, by omega⟩ (sIdx_88 i) (sIdx_88 j))
      (fun i j : Fin 4 => (sLZ_88_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => sDZ_88_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨88, by omega⟩ = 257328596408513684723971434836083389526084074474097444953080732858732338106980778840604278784000000000000000000 := rfl; have h2 : sjNum ⟨88, by omega⟩ = matAt 88 sjMat44 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_88 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 4).any (fun i => sIdx_88 i == r)) ||
         !((List.finRange 4).any (fun i => sIdx_88 i == c))
      then matAt 88 sjMat44 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 4).any (fun i => sIdx_88 i == r)) ||
         !((List.finRange 4).any (fun i => sIdx_88 i == c))
      then sjNum ⟨88, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨88, by omega⟩ = matAt 88 sjMat44 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_88 ∨ c ∉ Set.range sIdx_88) →
      (((sjNum ⟨88, by omega⟩ r c : ℚ) / (sjDen ⟨88, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 4).any (fun i => sIdx_88 i == r)) ||
        !((List.finRange 4).any (fun i => sIdx_88 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_88 hinj _ hsupp hsub

def sIdx_98 : Fin 2 → Fin 35 := fun i => ([⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_98_r0 : List ℤ := [8589934592, 0]
def sLZ_98_r1 : List ℤ := [-48329, 8589934592]
def sLZ_98_arr : List (List ℤ) := [sLZ_98_r0, sLZ_98_r1]
def sDZ_98_arr : List ℤ := [49832, 16833]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_98 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨98, by omega⟩ r c : ℚ) / (sjDen ⟨98, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 1025283836190993007365543720101056109471134390030974006049057545246214287360000000000000000000 8589934592 8589934592
      (fun i j : Fin 2 => matAt 98 sjMat49 (sIdx_98 i) (sIdx_98 j))
      (fun i j : Fin 2 => (sLZ_98_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => sDZ_98_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨98, by omega⟩) 8589934592 8589934592
      (fun i j : Fin 2 => sjNum ⟨98, by omega⟩ (sIdx_98 i) (sIdx_98 j))
      (fun i j : Fin 2 => (sLZ_98_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 2 => sDZ_98_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨98, by omega⟩ = 1025283836190993007365543720101056109471134390030974006049057545246214287360000000000000000000 := rfl; have h2 : sjNum ⟨98, by omega⟩ = matAt 98 sjMat49 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_98 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 2).any (fun i => sIdx_98 i == r)) ||
         !((List.finRange 2).any (fun i => sIdx_98 i == c))
      then matAt 98 sjMat49 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 2).any (fun i => sIdx_98 i == r)) ||
         !((List.finRange 2).any (fun i => sIdx_98 i == c))
      then sjNum ⟨98, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨98, by omega⟩ = matAt 98 sjMat49 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_98 ∨ c ∉ Set.range sIdx_98) →
      (((sjNum ⟨98, by omega⟩ r c : ℚ) / (sjDen ⟨98, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 2).any (fun i => sIdx_98 i == r)) ||
        !((List.finRange 2).any (fun i => sIdx_98 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_98 hinj _ hsupp hsub

end PIQEC.Lower.N34
