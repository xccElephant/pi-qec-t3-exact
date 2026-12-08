import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

lemma hS_psd_0 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨0, by omega⟩ r c : ℚ) / (sjDen ⟨0, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have h0_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 => matAt 0 sjMat0 r c == 0)) = true := by decide
  have h0 : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 => sjNum ⟨0, by omega⟩ r c == 0)) = true := by
    have h2 : sjNum ⟨0, by omega⟩ = matAt 0 sjMat0 := rfl; rw [h2]; exact h0_raw
  intro x; refine Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun c _ => ?_))
  have := beq_iff_eq.mp (allFin_true (allFin_true h0 r) c); rw [this]; simp

def sIdx_10 : Fin 6 → Fin 35 := fun i => ([⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_10_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0]
def sLZ_10_r1 : List ℤ := [36644256135, 137438953472, 0, 0, 0, 0]
def sLZ_10_r2 : List ℤ := [-240690609006, -22508451573, 137438953472, 0, 0, 0]
def sLZ_10_r3 : List ℤ := [-170072112291, -15843728283, 91295168172, 137438953472, 0, 0]
def sLZ_10_r4 : List ℤ := [57271364162, 5374558891, -30822986194, -9787357043, 137438953472, 0]
def sLZ_10_r5 : List ℤ := [140338877443, 13125905329, -75399333633, -24457455538, 745110156, 137438953472]
def sLZ_10_arr : List (List ℤ) := [sLZ_10_r0, sLZ_10_r1, sLZ_10_r2, sLZ_10_r3, sLZ_10_r4, sLZ_10_r5]
def sDZ_10_arr : List ℤ := [3239024, 43585, 48424, 6216, 53961, 23607]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_10 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨10, by omega⟩ r c : ℚ) / (sjDen ⟨10, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 50814282937409698411869310490717920002859762543523553201052969047411181191524197233957273600000000000000000000 137438953472 137438953472
      (fun i j : Fin 6 => matAt 10 sjMat5 (sIdx_10 i) (sIdx_10 j))
      (fun i j : Fin 6 => (sLZ_10_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => sDZ_10_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨10, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 6 => sjNum ⟨10, by omega⟩ (sIdx_10 i) (sIdx_10 j))
      (fun i j : Fin 6 => (sLZ_10_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => sDZ_10_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨10, by omega⟩ = 50814282937409698411869310490717920002859762543523553201052969047411181191524197233957273600000000000000000000 := rfl; have h2 : sjNum ⟨10, by omega⟩ = matAt 10 sjMat5 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_10 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 6).any (fun i => sIdx_10 i == r)) ||
         !((List.finRange 6).any (fun i => sIdx_10 i == c))
      then matAt 10 sjMat5 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 6).any (fun i => sIdx_10 i == r)) ||
         !((List.finRange 6).any (fun i => sIdx_10 i == c))
      then sjNum ⟨10, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨10, by omega⟩ = matAt 10 sjMat5 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_10 ∨ c ∉ Set.range sIdx_10) →
      (((sjNum ⟨10, by omega⟩ r c : ℚ) / (sjDen ⟨10, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 6).any (fun i => sIdx_10 i == r)) ||
        !((List.finRange 6).any (fun i => sIdx_10 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_10 hinj _ hsupp hsub

def sIdx_20 : Fin 10 → Fin 35 := fun i => ([⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_20_r0 : List ℤ := [274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_20_r1 : List ℤ := [-343464929280, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_20_r2 : List ℤ := [472199648614, -250652031030, 274877906944, 0, 0, 0, 0, 0, 0, 0]
def sLZ_20_r3 : List ℤ := [-48113390464, -65723439763, 214942015392, 274877906944, 0, 0, 0, 0, 0, 0]
def sLZ_20_r4 : List ℤ := [-15408751436, -81880340700, 229458341088, 228678769406, 274877906944, 0, 0, 0, 0, 0]
def sLZ_20_r5 : List ℤ := [-59149459042, -101051729632, 317689640913, 325794730817, 85361274470, 274877906944, 0, 0, 0, 0]
def sLZ_20_r6 : List ℤ := [379345273315, -234171745240, 291797251814, 193750356987, 56634251571, 79935410540, 274877906944, 0, 0, 0]
def sLZ_20_r7 : List ℤ := [160843064445, -266297125171, 564661092968, 514353529287, 138330697695, 211833857890, 194858926060, 274877906944, 0, 0]
def sLZ_20_r8 : List ℤ := [-288959749125, -38003136405, 349017107448, 412407515100, 105042593026, 169658308007, -258912832, 72945870011, 274877906944, 0]
def sLZ_20_r9 : List ℤ := [57476034752, -148903353465, 343688464189, 322904220360, 86249769887, 132939927957, 105984176691, 52607951148, 41346837365, 274877906944]
def sLZ_20_arr : List (List ℤ) := [sLZ_20_r0, sLZ_20_r1, sLZ_20_r2, sLZ_20_r3, sLZ_20_r4, sLZ_20_r5, sLZ_20_r6, sLZ_20_r7, sLZ_20_r8, sLZ_20_r9]
def sDZ_20_arr : List ℤ := [4291903, 387352, 3728447, 418836, 314536, 222694, 144483, 322032, 277065, 72027]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_20 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨20, by omega⟩ r c : ℚ) / (sjDen ⟨20, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 209999961764510576636393657961931828032754469599492106624238939445890200262621224385800324181312287427967057920000000000000000000000 274877906944 274877906944
      (fun i j : Fin 10 => matAt 20 sjMat10 (sIdx_20 i) (sIdx_20 j))
      (fun i j : Fin 10 => (sLZ_20_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => sDZ_20_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨20, by omega⟩) 274877906944 274877906944
      (fun i j : Fin 10 => sjNum ⟨20, by omega⟩ (sIdx_20 i) (sIdx_20 j))
      (fun i j : Fin 10 => (sLZ_20_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 10 => sDZ_20_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨20, by omega⟩ = 209999961764510576636393657961931828032754469599492106624238939445890200262621224385800324181312287427967057920000000000000000000000 := rfl; have h2 : sjNum ⟨20, by omega⟩ = matAt 20 sjMat10 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_20 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 10).any (fun i => sIdx_20 i == r)) ||
         !((List.finRange 10).any (fun i => sIdx_20 i == c))
      then matAt 20 sjMat10 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 10).any (fun i => sIdx_20 i == r)) ||
         !((List.finRange 10).any (fun i => sIdx_20 i == c))
      then sjNum ⟨20, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨20, by omega⟩ = matAt 20 sjMat10 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_20 ∨ c ∉ Set.range sIdx_20) →
      (((sjNum ⟨20, by omega⟩ r c : ℚ) / (sjDen ⟨20, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 10).any (fun i => sIdx_20 i == r)) ||
        !((List.finRange 10).any (fun i => sIdx_20 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_20 hinj _ hsupp hsub

def sIdx_30 : Fin 16 → Fin 35 := fun i => ([⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_30_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_30_r1 : List ℤ := [68891281942, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_30_r2 : List ℤ := [-267348271758, -209846671820, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_30_r3 : List ℤ := [-4755245439, -577601217715, 357389287285, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_30_r4 : List ℤ := [211951616928, -479158168976, 296369174141, 114563186829, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_30_r5 : List ℤ := [20190544740, -777912305072, 481314288057, 156947087357, 85141255342, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_30_r6 : List ℤ := [-103319218564, 80574753974, -50290073261, -25558288643, -17418005255, -7335123944, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_30_r7 : List ℤ := [-141480213785, 81532679924, -50584704713, -29028014631, -20811345012, -7945368887, 24475840592, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_30_r8 : List ℤ := [13909394434, 81336596651, -50077587145, -14845348480, -7555922287, -5410028022, 1535822430, 830100105, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def sLZ_30_r9 : List ℤ := [45637856097, 112517171405, -69586003039, -18317283298, -8186577825, -7151618195, -697807264, -1221619054, 2123227370, 137438953472, 0, 0, 0, 0, 0, 0]
def sLZ_30_r10 : List ℤ := [-10253655712, -53760827556, 33355732436, 9850374171, 4873846829, 3601280230, -1740358660, -307071126, -820685103, -1310063782, 137438953472, 0, 0, 0, 0, 0]
def sLZ_30_r11 : List ℤ := [38478538831, -26802104138, 16970849735, 8996250634, 6118560321, 2557407707, -8008877351, -3710204039, 93610123, 120604489, 401506856, 137438953472, 0, 0, 0, 0]
def sLZ_30_r12 : List ℤ := [-166433220438, 283945777024, -175920796804, -71687832709, -44604735479, -22479844778, 38972513580, 20722751734, 3610320090, 3030769348, -3018010010, -10205554318, 137438953472, 0, 0, 0]
def sLZ_30_r13 : List ℤ := [-183293980533, -498282526161, 307850878818, 82681441339, 37746825125, 31777695054, 767152086, 4141022398, -9260326306, -14091301786, 7875054588, -661659946, -4950856561, 137438953472, 0, 0]
def sLZ_30_r14 : List ℤ := [-125363006742, 68513639974, -42526154920, -24993617497, -17998619803, -6783514081, 21592756991, 12143109352, 371124180, -812499404, -265010346, -5851535045, 4266823370, 1114096492, 137438953472, 0]
def sLZ_30_r15 : List ℤ := [179688241807, 996539231849, -616739321082, -182628215300, -91437621137, -66743256013, 27561808347, 7629166810, 16893764786, 24828750886, -14927026396, -7623889388, 14474768199, -37505959831, 6574101225, 137438953472]
def sLZ_30_arr : List (List ℤ) := [sLZ_30_r0, sLZ_30_r1, sLZ_30_r2, sLZ_30_r3, sLZ_30_r4, sLZ_30_r5, sLZ_30_r6, sLZ_30_r7, sLZ_30_r8, sLZ_30_r9, sLZ_30_r10, sLZ_30_r11, sLZ_30_r12, sLZ_30_r13, sLZ_30_r14, sLZ_30_r15]
def sDZ_30_arr : List ℤ := [4543032, 222699, 848346, 982300, 301848, 346109, 35250, 69729, 87661, 90689, 67856, 37344, 260545, 252802, 52201, 300741]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_30 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨30, by omega⟩ r c : ℚ) / (sjDen ⟨30, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 200561800136986678941966889137974507606522338750621008642195846448202811387763838161798437201314709177334186982850649692037400747034783252480000000000000000000000 137438953472 137438953472
      (fun i j : Fin 16 => matAt 30 sjMat15 (sIdx_30 i) (sIdx_30 j))
      (fun i j : Fin 16 => (sLZ_30_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => sDZ_30_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨30, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 16 => sjNum ⟨30, by omega⟩ (sIdx_30 i) (sIdx_30 j))
      (fun i j : Fin 16 => (sLZ_30_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => sDZ_30_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨30, by omega⟩ = 200561800136986678941966889137974507606522338750621008642195846448202811387763838161798437201314709177334186982850649692037400747034783252480000000000000000000000 := rfl; have h2 : sjNum ⟨30, by omega⟩ = matAt 30 sjMat15 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_30 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 16).any (fun i => sIdx_30 i == r)) ||
         !((List.finRange 16).any (fun i => sIdx_30 i == c))
      then matAt 30 sjMat15 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 16).any (fun i => sIdx_30 i == r)) ||
         !((List.finRange 16).any (fun i => sIdx_30 i == c))
      then sjNum ⟨30, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨30, by omega⟩ = matAt 30 sjMat15 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_30 ∨ c ∉ Set.range sIdx_30) →
      (((sjNum ⟨30, by omega⟩ r c : ℚ) / (sjDen ⟨30, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 16).any (fun i => sIdx_30 i == r)) ||
        !((List.finRange 16).any (fun i => sIdx_30 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_30 hinj _ hsupp hsub

def sIdx_40 : Fin 16 → Fin 35 := fun i => ([⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_40_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_40_r1 : List ℤ := [-30558723081, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_40_r2 : List ℤ := [-13175080922, -355211651683, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_40_r3 : List ℤ := [33049219521, 335457952082, -68754154946, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_40_r4 : List ℤ := [16379655355, 197653784276, -191908557422, -327315439909, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_40_r5 : List ℤ := [29207842561, -133511370340, 67432617002, 104903451059, -50189832632, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_40_r6 : List ℤ := [-85592743035, -328011982626, 135181238262, -110279232722, 46385073909, -204507369905, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_40_r7 : List ℤ := [-66704120553, 243049851030, -13217422274, 273594182854, -110698326269, 136432642665, -65493843014, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_40_r8 : List ℤ := [-79659679971, 265179369283, -57588244494, -38987492769, 40285519174, -180382134873, 48628850971, -1841239177, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def sLZ_40_r9 : List ℤ := [10153784747, -88322904411, 13179882825, 41972344025, -32975275646, 124687804109, -42344069979, 25768330383, -31014439713, 137438953472, 0, 0, 0, 0, 0, 0]
def sLZ_40_r10 : List ℤ := [-8392058273, 95163102380, -19769934155, -58411678670, 40370334497, -134132425590, 45157234077, -29559551575, 32337801948, -66359461445, 137438953472, 0, 0, 0, 0, 0]
def sLZ_40_r11 : List ℤ := [4113732240, -242619267420, -7957735983, -285266406798, 102429288118, -68800936680, 34327726365, -52279394878, -13826818597, 22498483447, -10182942543, 137438953472, 0, 0, 0, 0]
def sLZ_40_r12 : List ℤ := [94756755293, -304154340407, 98969023133, 80462612306, -50960971250, 138060169881, -28071884935, -14960626389, -44252537404, 53635651304, -32836961847, 2739591602, 137438953472, 0, 0, 0]
def sLZ_40_r13 : List ℤ := [-24736603457, 433983414174, -20086681479, 320967322202, -98420561775, -23552722683, -10019347830, 50223042583, 47293140219, -83245288382, 46858984605, -108422097992, -7738320500, 137438953472, 0, 0]
def sLZ_40_r14 : List ℤ := [41554358945, 27327199983, -36217787503, -56453369349, 23523980465, 7988591866, -3433234573, -16267852306, -6250386696, 1214721182, 256231302, 6212388125, 3973131455, -1583556185, 137438953472, 0]
def sLZ_40_r15 : List ℤ := [31320471217, -32749855702, 13445319781, -26736262096, 16634816644, -46629545666, 22621804326, -28208174153, 6675614313, -29279213768, 17750778809, -929739912, 4127669585, 1677734889, 11290294044, 137438953472]
def sLZ_40_arr : List (List ℤ) := [sLZ_40_r0, sLZ_40_r1, sLZ_40_r2, sLZ_40_r3, sLZ_40_r4, sLZ_40_r5, sLZ_40_r6, sLZ_40_r7, sLZ_40_r8, sLZ_40_r9, sLZ_40_r10, sLZ_40_r11, sLZ_40_r12, sLZ_40_r13, sLZ_40_r14, sLZ_40_r15]
def sDZ_40_arr : List ℤ := [100745592, 1147238, 2010743, 1956383, 3760670, 191601, 974968, 444050, 489857, 108200, 99069, 134596, 414032, 381958, 81973, 178353]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_40 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨40, by omega⟩ r c : ℚ) / (sjDen ⟨40, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 27641002187663371892321741244995135091624117433073675853963954730481855948448423028807749238256843867231896630376092526059233185271644160000000000000000000000 137438953472 137438953472
      (fun i j : Fin 16 => matAt 40 sjMat20 (sIdx_40 i) (sIdx_40 j))
      (fun i j : Fin 16 => (sLZ_40_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => sDZ_40_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨40, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 16 => sjNum ⟨40, by omega⟩ (sIdx_40 i) (sIdx_40 j))
      (fun i j : Fin 16 => (sLZ_40_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 16 => sDZ_40_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨40, by omega⟩ = 27641002187663371892321741244995135091624117433073675853963954730481855948448423028807749238256843867231896630376092526059233185271644160000000000000000000000 := rfl; have h2 : sjNum ⟨40, by omega⟩ = matAt 40 sjMat20 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_40 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 16).any (fun i => sIdx_40 i == r)) ||
         !((List.finRange 16).any (fun i => sIdx_40 i == c))
      then matAt 40 sjMat20 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 16).any (fun i => sIdx_40 i == r)) ||
         !((List.finRange 16).any (fun i => sIdx_40 i == c))
      then sjNum ⟨40, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨40, by omega⟩ = matAt 40 sjMat20 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_40 ∨ c ∉ Set.range sIdx_40) →
      (((sjNum ⟨40, by omega⟩ r c : ℚ) / (sjDen ⟨40, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 16).any (fun i => sIdx_40 i == r)) ||
        !((List.finRange 16).any (fun i => sIdx_40 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_40 hinj _ hsupp hsub

def sIdx_50 : Fin 14 → Fin 35 := fun i => ([⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_50_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_50_r1 : List ℤ := [143334212468, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_50_r2 : List ℤ := [-96799937056, -77272183431, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_50_r3 : List ℤ := [-97177136498, -77585887274, 20677038662, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_50_r4 : List ℤ := [31999790348, 25544968007, -6824812361, -8447374903, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_50_r5 : List ℤ := [-52850399708, -42211681761, 11280852144, 13986782042, -5878010943, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_50_r6 : List ℤ := [-383954117734, -306449740531, 81672551426, 101520920935, -42498785845, 93230184865, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def sLZ_50_r7 : List ℤ := [69646626596, 55614278566, -14787833935, -18471553150, 7657490028, -16906646266, -14088680574, 137438953472, 0, 0, 0, 0, 0, 0]
def sLZ_50_r8 : List ℤ := [87887919539, 70134236444, -18637205093, -23255172911, 9681817142, -21224225613, -17807845625, 7023420323, 137438953472, 0, 0, 0, 0, 0]
def sLZ_50_r9 : List ℤ := [193208472345, 154233138092, -41094881405, -51125131225, 21354519685, -46951893377, -39059672956, 15335874878, 9635704812, 137438953472, 0, 0, 0, 0]
def sLZ_50_r10 : List ℤ := [-120650833071, -96339209496, 25698588350, 31941684474, -13347658584, 29427205880, 24360469946, -9580518359, -5969060644, -8536128861, 137438953472, 0, 0, 0]
def sLZ_50_r11 : List ℤ := [-55462289391, -44269579360, 11793547029, 14671725922, -6123362077, 13459100264, 11213988771, -4413033831, -2778937568, -3924433711, 11505152334, 137438953472, 0, 0]
def sLZ_50_r12 : List ℤ := [-18183331784, -14523509759, 3864578977, 4821708820, -2002462458, 4421260058, 3671131093, -1486135332, -910366366, -1295642178, 3821183509, 1435008663, 137438953472, 0]
def sLZ_50_r13 : List ℤ := [82196419565, 65595876264, -17477637176, -21736243532, 9078153278, -19933547011, -16630705411, 6490307781, 4108407403, 5803531585, -16971996597, -6386436435, -1157473557, 137438953472]
def sLZ_50_arr : List (List ℤ) := [sLZ_50_r0, sLZ_50_r1, sLZ_50_r2, sLZ_50_r3, sLZ_50_r4, sLZ_50_r5, sLZ_50_r6, sLZ_50_r7, sLZ_50_r8, sLZ_50_r9, sLZ_50_r10, sLZ_50_r11, sLZ_50_r12, sLZ_50_r13]
def sDZ_50_arr : List ℤ := [1423243, 766276, 325152, 223381, 142693, 104600, 829106, 167963, 322270, 483198, 92651, 92976, 160662, 207698]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_50 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨50, by omega⟩ r c : ℚ) / (sjDen ⟨50, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 10027998295948293219969507822801587514738896602207152721188597334893244763091974627461894457136126860705548034045784093496442880000000000000000000000 137438953472 137438953472
      (fun i j : Fin 14 => matAt 50 sjMat25 (sIdx_50 i) (sIdx_50 j))
      (fun i j : Fin 14 => (sLZ_50_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => sDZ_50_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨50, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 14 => sjNum ⟨50, by omega⟩ (sIdx_50 i) (sIdx_50 j))
      (fun i j : Fin 14 => (sLZ_50_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 14 => sDZ_50_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨50, by omega⟩ = 10027998295948293219969507822801587514738896602207152721188597334893244763091974627461894457136126860705548034045784093496442880000000000000000000000 := rfl; have h2 : sjNum ⟨50, by omega⟩ = matAt 50 sjMat25 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_50 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 14).any (fun i => sIdx_50 i == r)) ||
         !((List.finRange 14).any (fun i => sIdx_50 i == c))
      then matAt 50 sjMat25 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 14).any (fun i => sIdx_50 i == r)) ||
         !((List.finRange 14).any (fun i => sIdx_50 i == c))
      then sjNum ⟨50, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨50, by omega⟩ = matAt 50 sjMat25 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_50 ∨ c ∉ Set.range sIdx_50) →
      (((sjNum ⟨50, by omega⟩ r c : ℚ) / (sjDen ⟨50, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 14).any (fun i => sIdx_50 i == r)) ||
        !((List.finRange 14).any (fun i => sIdx_50 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_50 hinj _ hsupp hsub

def sIdx_60 : Fin 11 → Fin 35 := fun i => ([⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_60_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_60_r1 : List ℤ := [16118358229, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_60_r2 : List ℤ := [-48643294832, -68444802164, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_60_r3 : List ℤ := [43229281030, 60806636928, -20342585275, 68719476736, 0, 0, 0, 0, 0, 0, 0]
def sLZ_60_r4 : List ℤ := [-28730339132, -40442123142, 13517103603, -14734364672, 68719476736, 0, 0, 0, 0, 0, 0]
def sLZ_60_r5 : List ℤ := [-35055776653, -49292885107, 16494475014, -17987712799, 23065736593, 68719476736, 0, 0, 0, 0, 0]
def sLZ_60_r6 : List ℤ := [11993975847, 16914252878, -5641465965, 6147209129, -7905395883, -1814147732, 68719476736, 0, 0, 0, 0]
def sLZ_60_r7 : List ℤ := [-23308696255, -32795139558, 10966074721, -11955837797, 15343696964, 3534757901, -4869148689, 68719476736, 0, 0, 0]
def sLZ_60_r8 : List ℤ := [1144223079, 1611177777, -538525222, 587398692, -754716636, -171271839, 242281948, -163615394, 68719476736, 0, 0]
def sLZ_60_r9 : List ℤ := [27362082202, 38487491361, -12873799737, 14036373809, -18004990443, -4155079942, 5710639288, -3868021083, 97759502, 68719476736, 0]
def sLZ_60_r10 : List ℤ := [12978891250, 18280550061, -6105889122, 6652639151, -8544486872, -1963884438, 2719774273, -1834568671, 47575811, 3260979437, 68719476736]
def sLZ_60_arr : List (List ℤ) := [sLZ_60_r0, sLZ_60_r1, sLZ_60_r2, sLZ_60_r3, sLZ_60_r4, sLZ_60_r5, sLZ_60_r6, sLZ_60_r7, sLZ_60_r8, sLZ_60_r9, sLZ_60_r10]
def sDZ_60_arr : List ℤ := [18743964, 37016, 223659, 121627, 42671, 163783, 37522, 103864, 189684, 65166, 115646]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_60 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨60, by omega⟩ r c : ℚ) / (sjDen ⟨60, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 137078486336736708741238625791621379516554030816373095736276889889227518667619837485470857450197245965641042917106647040000000000000000000000 68719476736 68719476736
      (fun i j : Fin 11 => matAt 60 sjMat30 (sIdx_60 i) (sIdx_60 j))
      (fun i j : Fin 11 => (sLZ_60_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => sDZ_60_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨60, by omega⟩) 68719476736 68719476736
      (fun i j : Fin 11 => sjNum ⟨60, by omega⟩ (sIdx_60 i) (sIdx_60 j))
      (fun i j : Fin 11 => (sLZ_60_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 11 => sDZ_60_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨60, by omega⟩ = 137078486336736708741238625791621379516554030816373095736276889889227518667619837485470857450197245965641042917106647040000000000000000000000 := rfl; have h2 : sjNum ⟨60, by omega⟩ = matAt 60 sjMat30 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_60 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 11).any (fun i => sIdx_60 i == r)) ||
         !((List.finRange 11).any (fun i => sIdx_60 i == c))
      then matAt 60 sjMat30 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 11).any (fun i => sIdx_60 i == r)) ||
         !((List.finRange 11).any (fun i => sIdx_60 i == c))
      then sjNum ⟨60, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨60, by omega⟩ = matAt 60 sjMat30 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_60 ∨ c ∉ Set.range sIdx_60) →
      (((sjNum ⟨60, by omega⟩ r c : ℚ) / (sjDen ⟨60, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 11).any (fun i => sIdx_60 i == r)) ||
        !((List.finRange 11).any (fun i => sIdx_60 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_60 hinj _ hsupp hsub

def sIdx_70 : Fin 9 → Fin 35 := fun i => ([⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_70_r0 : List ℤ := [137438953472, 0, 0, 0, 0, 0, 0, 0, 0]
def sLZ_70_r1 : List ℤ := [-30717059977, 137438953472, 0, 0, 0, 0, 0, 0, 0]
def sLZ_70_r2 : List ℤ := [-78671330104, 8461782866, 137438953472, 0, 0, 0, 0, 0, 0]
def sLZ_70_r3 : List ℤ := [140480355043, -15120957919, -23923788318, 137438953472, 0, 0, 0, 0, 0]
def sLZ_70_r4 : List ℤ := [-255119011399, 27426303122, 43571117643, -107243812866, 137438953472, 0, 0, 0, 0]
def sLZ_70_r5 : List ℤ := [-211254546321, 22791667144, 35762905078, -88209731194, 42768226513, 137438953472, 0, 0, 0]
def sLZ_70_r6 : List ℤ := [-3288542201, 358763454, 543024894, -1347789293, 645377823, 830611968, 137438953472, 0, 0]
def sLZ_70_r7 : List ℤ := [87383184504, -9378536669, -14979280673, 36838414220, -17989846260, -20976015149, -121815659, 137438953472, 0]
def sLZ_70_r8 : List ℤ := [878512945, -90085046, -176562646, 413989828, -219207724, -160682138, 1853993, 104352551, 137438953472]
def sLZ_70_arr : List (List ℤ) := [sLZ_70_r0, sLZ_70_r1, sLZ_70_r2, sLZ_70_r3, sLZ_70_r4, sLZ_70_r5, sLZ_70_r6, sLZ_70_r7, sLZ_70_r8]
def sDZ_70_arr : List ℤ := [47320042, 374527, 598041, 390584, 834794, 359321, 530896, 347791, 132884]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_70 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨70, by omega⟩ r c : ℚ) / (sjDen ⟨70, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 97181358467668399324520636252294995026640314382062279386512539800198076103799484840938187476838683131671358734336000000000000000000000 137438953472 137438953472
      (fun i j : Fin 9 => matAt 70 sjMat35 (sIdx_70 i) (sIdx_70 j))
      (fun i j : Fin 9 => (sLZ_70_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => sDZ_70_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨70, by omega⟩) 137438953472 137438953472
      (fun i j : Fin 9 => sjNum ⟨70, by omega⟩ (sIdx_70 i) (sIdx_70 j))
      (fun i j : Fin 9 => (sLZ_70_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 9 => sDZ_70_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨70, by omega⟩ = 97181358467668399324520636252294995026640314382062279386512539800198076103799484840938187476838683131671358734336000000000000000000000 := rfl; have h2 : sjNum ⟨70, by omega⟩ = matAt 70 sjMat35 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_70 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 9).any (fun i => sIdx_70 i == r)) ||
         !((List.finRange 9).any (fun i => sIdx_70 i == c))
      then matAt 70 sjMat35 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 9).any (fun i => sIdx_70 i == r)) ||
         !((List.finRange 9).any (fun i => sIdx_70 i == c))
      then sjNum ⟨70, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨70, by omega⟩ = matAt 70 sjMat35 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_70 ∨ c ∉ Set.range sIdx_70) →
      (((sjNum ⟨70, by omega⟩ r c : ℚ) / (sjDen ⟨70, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 9).any (fun i => sIdx_70 i == r)) ||
        !((List.finRange 9).any (fun i => sIdx_70 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_70 hinj _ hsupp hsub

def sIdx_80 : Fin 6 → Fin 35 := fun i => ([⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_80_r0 : List ℤ := [68719476736, 0, 0, 0, 0, 0]
def sLZ_80_r1 : List ℤ := [-1301083, 68719476736, 0, 0, 0, 0]
def sLZ_80_r2 : List ℤ := [2279264, -4462680, 68719476736, 0, 0, 0]
def sLZ_80_r3 : List ℤ := [-2432737, 4290372, -7197940, 68719476736, 0, 0]
def sLZ_80_r4 : List ℤ := [334732, -269671, 256069, 1269803, 68719476736, 0]
def sLZ_80_r5 : List ℤ := [572905, -637653, 1265429, -2137965, 1300684, 68719476736]
def sLZ_80_arr : List (List ℤ) := [sLZ_80_r0, sLZ_80_r1, sLZ_80_r2, sLZ_80_r3, sLZ_80_r4, sLZ_80_r5]
def sDZ_80_arr : List ℤ := [324817, 210659, 295690, 126024, 86543, 264137]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_80 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨80, by omega⟩ r c : ℚ) / (sjDen ⟨80, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 3255722173851190888027554527881549770042981626692881109433763014837530779399891431445295010505818112000000000000000000000 68719476736 68719476736
      (fun i j : Fin 6 => matAt 80 sjMat40 (sIdx_80 i) (sIdx_80 j))
      (fun i j : Fin 6 => (sLZ_80_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => sDZ_80_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨80, by omega⟩) 68719476736 68719476736
      (fun i j : Fin 6 => sjNum ⟨80, by omega⟩ (sIdx_80 i) (sIdx_80 j))
      (fun i j : Fin 6 => (sLZ_80_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 6 => sDZ_80_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨80, by omega⟩ = 3255722173851190888027554527881549770042981626692881109433763014837530779399891431445295010505818112000000000000000000000 := rfl; have h2 : sjNum ⟨80, by omega⟩ = matAt 80 sjMat40 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_80 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 6).any (fun i => sIdx_80 i == r)) ||
         !((List.finRange 6).any (fun i => sIdx_80 i == c))
      then matAt 80 sjMat40 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 6).any (fun i => sIdx_80 i == r)) ||
         !((List.finRange 6).any (fun i => sIdx_80 i == c))
      then sjNum ⟨80, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨80, by omega⟩ = matAt 80 sjMat40 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_80 ∨ c ∉ Set.range sIdx_80) →
      (((sjNum ⟨80, by omega⟩ r c : ℚ) / (sjDen ⟨80, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 6).any (fun i => sIdx_80 i == r)) ||
        !((List.finRange 6).any (fun i => sIdx_80 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_80 hinj _ hsupp hsub

def sIdx_90 : Fin 4 → Fin 35 := fun i => ([⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_90_r0 : List ℤ := [34359738368, 0, 0, 0]
def sLZ_90_r1 : List ℤ := [697946, 34359738368, 0, 0]
def sLZ_90_r2 : List ℤ := [-460472, 415228, 34359738368, 0]
def sLZ_90_r3 : List ℤ := [-4206815, -2648291, 213990, 34359738368]
def sLZ_90_arr : List (List ℤ) := [sLZ_90_r0, sLZ_90_r1, sLZ_90_r2, sLZ_90_r3]
def sDZ_90_arr : List ℤ := [47957, 57247, 95253, 206281]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_90 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨90, by omega⟩ r c : ℚ) / (sjDen ⟨90, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 84086753304805443036487676807249261239486200565300830904369139157329089769480484707764394262528000000000000000000 34359738368 34359738368
      (fun i j : Fin 4 => matAt 90 sjMat45 (sIdx_90 i) (sIdx_90 j))
      (fun i j : Fin 4 => (sLZ_90_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => sDZ_90_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨90, by omega⟩) 34359738368 34359738368
      (fun i j : Fin 4 => sjNum ⟨90, by omega⟩ (sIdx_90 i) (sIdx_90 j))
      (fun i j : Fin 4 => (sLZ_90_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 4 => sDZ_90_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨90, by omega⟩ = 84086753304805443036487676807249261239486200565300830904369139157329089769480484707764394262528000000000000000000 := rfl; have h2 : sjNum ⟨90, by omega⟩ = matAt 90 sjMat45 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_90 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 4).any (fun i => sIdx_90 i == r)) ||
         !((List.finRange 4).any (fun i => sIdx_90 i == c))
      then matAt 90 sjMat45 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 4).any (fun i => sIdx_90 i == r)) ||
         !((List.finRange 4).any (fun i => sIdx_90 i == c))
      then sjNum ⟨90, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨90, by omega⟩ = matAt 90 sjMat45 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_90 ∨ c ∉ Set.range sIdx_90) →
      (((sjNum ⟨90, by omega⟩ r c : ℚ) / (sjDen ⟨90, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 4).any (fun i => sIdx_90 i == r)) ||
        !((List.finRange 4).any (fun i => sIdx_90 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_90 hinj _ hsupp hsub

def sIdx_100 : Fin 1 → Fin 35 := fun i => ([⟨34, by omega⟩]).getD i.1 ⟨0, by omega⟩
def sLZ_100_r0 : List ℤ := [4294967296]
def sLZ_100_arr : List (List ℤ) := [sLZ_100_r0]
def sDZ_100_arr : List ℤ := [4551]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
lemma hS_psd_100 : ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum ⟨100, by omega⟩ r c : ℚ) / (sjDen ⟨100, by omega⟩ : ℚ) : ℚ) : ℝ) * x c := by
  have hchk_raw : checkLdltSddB 7119646870093249738560039049452169348450331767197074266819304325120000000000000000000 4294967296 4294967296
      (fun i j : Fin 1 => matAt 100 sjMat50 (sIdx_100 i) (sIdx_100 j))
      (fun i j : Fin 1 => (sLZ_100_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => sDZ_100_arr.getD k.1 0) = true := by decide
  have hchk : checkLdltSddB (sjDen ⟨100, by omega⟩) 4294967296 4294967296
      (fun i j : Fin 1 => sjNum ⟨100, by omega⟩ (sIdx_100 i) (sIdx_100 j))
      (fun i j : Fin 1 => (sLZ_100_arr.getD i.1 []).getD j.1 0)
      (fun k : Fin 1 => sDZ_100_arr.getD k.1 0) = true := by
    have h1 : sjDen ⟨100, by omega⟩ = 7119646870093249738560039049452169348450331767197074266819304325120000000000000000000 := rfl; have h2 : sjNum ⟨100, by omega⟩ = matAt 100 sjMat50 := rfl; rw [h1, h2]; exact hchk_raw
  have hsub := quadForm_nonneg_of_ldlt_sddB _ _ _ _ _ _ hchk
  have hinj : Function.Injective sIdx_100 := by decide
  have hB_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 1).any (fun i => sIdx_100 i == r)) ||
         !((List.finRange 1).any (fun i => sIdx_100 i == c))
      then matAt 100 sjMat50 r c == 0 else true)) = true := by decide
  have hB : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 =>
      if !((List.finRange 1).any (fun i => sIdx_100 i == r)) ||
         !((List.finRange 1).any (fun i => sIdx_100 i == c))
      then sjNum ⟨100, by omega⟩ r c == 0 else true)) = true := by
    have h2 : sjNum ⟨100, by omega⟩ = matAt 100 sjMat50 := rfl; rw [h2]; exact hB_raw
  have hsupp : ∀ r c : Fin 35, (r ∉ Set.range sIdx_100 ∨ c ∉ Set.range sIdx_100) →
      (((sjNum ⟨100, by omega⟩ r c : ℚ) / (sjDen ⟨100, by omega⟩ : ℚ) : ℚ) : ℝ) = 0 := by
    intro r c hnot
    have h1 := allFin_true (allFin_true hB r) c
    have hnf : (!((List.finRange 1).any (fun i => sIdx_100 i == r)) ||
        !((List.finRange 1).any (fun i => sIdx_100 i == c))) = true := by
      rcases hnot with hr | hc
      · apply Bool.or_eq_true_iff.mpr; left; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hr ⟨i, beq_iff_eq.mp h⟩
      · apply Bool.or_eq_true_iff.mpr; right; rw [Bool.not_eq_true', List.any_eq_false]
        intro i _ h; exact hc ⟨i, beq_iff_eq.mp h⟩
    simp only [hnf, ↓reduceIte, beq_iff_eq] at h1
    rw [h1]; simp
  exact quadForm_nonneg_of_submatrix sIdx_100 hinj _ hsupp hsub

end PIQEC.Lower.N34
