import PIQEC.Lower.N34Blocks.DataS23Rp

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_2_raw : checkS23RpBlockB 34 ⟨2, by omega⟩ 9188741872069141862504192293125 (dNumAt 2 dNumRow1) 21420 (s23NumAt 2 s23D_1 s23U_1 s23L_1) 42840 (rpNumAt 2 rpMat1) = true := by decide
lemma hS23Rp_2 : checkS23RpBlockB 34 ⟨2, by omega⟩ (dDen ⟨2, by omega⟩) (dNum ⟨2, by omega⟩) (s23Den ⟨2, by omega⟩) (s23Num ⟨2, by omega⟩) (rpDen ⟨2, by omega⟩) (rpNum ⟨2, by omega⟩) = true := by
  have h1 : dDen ⟨2, by omega⟩ = 9188741872069141862504192293125 := rfl
  have h2 : dNum ⟨2, by omega⟩ = dNumAt 2 dNumRow1 := rfl
  have h3 : s23Den ⟨2, by omega⟩ = 21420 := rfl
  have h4 : s23Num ⟨2, by omega⟩ = s23NumAt 2 s23D_1 s23U_1 s23L_1 := rfl
  have h5 : rpDen ⟨2, by omega⟩ = 42840 := rfl
  have h6 : rpNum ⟨2, by omega⟩ = rpNumAt 2 rpMat1 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_12_raw : checkS23RpBlockB 34 ⟨12, by omega⟩ 52968292942856926655842036969262679327296514375 (dNumAt 12 dNumRow6) 56068977135728700 (s23NumAt 12 s23D_6 s23U_6 s23L_6) 20209950670619138457600 (rpNumAt 12 rpMat6) = true := by decide
lemma hS23Rp_12 : checkS23RpBlockB 34 ⟨12, by omega⟩ (dDen ⟨12, by omega⟩) (dNum ⟨12, by omega⟩) (s23Den ⟨12, by omega⟩) (s23Num ⟨12, by omega⟩) (rpDen ⟨12, by omega⟩) (rpNum ⟨12, by omega⟩) = true := by
  have h1 : dDen ⟨12, by omega⟩ = 52968292942856926655842036969262679327296514375 := rfl
  have h2 : dNum ⟨12, by omega⟩ = dNumAt 12 dNumRow6 := rfl
  have h3 : s23Den ⟨12, by omega⟩ = 56068977135728700 := rfl
  have h4 : s23Num ⟨12, by omega⟩ = s23NumAt 12 s23D_6 s23U_6 s23L_6 := rfl
  have h5 : rpDen ⟨12, by omega⟩ = 20209950670619138457600 := rfl
  have h6 : rpNum ⟨12, by omega⟩ = rpNumAt 12 rpMat6 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_22_raw : checkS23RpBlockB 34 ⟨22, by omega⟩ 40795351017175249757865884914530794860199148247625915625 (dNumAt 22 dNumRow11) 1313994869800302603513600 (s23NumAt 22 s23D_11 s23U_11 s23L_11) 2116336872339029149872962509209600 (rpNumAt 22 rpMat11) = true := by decide
lemma hS23Rp_22 : checkS23RpBlockB 34 ⟨22, by omega⟩ (dDen ⟨22, by omega⟩) (dNum ⟨22, by omega⟩) (s23Den ⟨22, by omega⟩) (s23Num ⟨22, by omega⟩) (rpDen ⟨22, by omega⟩) (rpNum ⟨22, by omega⟩) = true := by
  have h1 : dDen ⟨22, by omega⟩ = 40795351017175249757865884914530794860199148247625915625 := rfl
  have h2 : dNum ⟨22, by omega⟩ = dNumAt 22 dNumRow11 := rfl
  have h3 : s23Den ⟨22, by omega⟩ = 1313994869800302603513600 := rfl
  have h4 : s23Num ⟨22, by omega⟩ = s23NumAt 22 s23D_11 s23U_11 s23L_11 := rfl
  have h5 : rpDen ⟨22, by omega⟩ = 2116336872339029149872962509209600 := rfl
  have h6 : rpNum ⟨22, by omega⟩ = rpNumAt 22 rpMat11 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_32_raw : checkS23RpBlockB 34 ⟨32, by omega⟩ 4428037851517920661211797780987137213396992235868265100885272011546875 (dNumAt 32 dNumRow16) 4729067536411289070045446400 (s23NumAt 32 s23D_16 s23U_16 s23L_16) 104421759038466946501641276985912219256295266451456000 (rpNumAt 32 rpMat16) = true := by decide
lemma hS23Rp_32 : checkS23RpBlockB 34 ⟨32, by omega⟩ (dDen ⟨32, by omega⟩) (dNum ⟨32, by omega⟩) (s23Den ⟨32, by omega⟩) (s23Num ⟨32, by omega⟩) (rpDen ⟨32, by omega⟩) (rpNum ⟨32, by omega⟩) = true := by
  have h1 : dDen ⟨32, by omega⟩ = 4428037851517920661211797780987137213396992235868265100885272011546875 := rfl
  have h2 : dNum ⟨32, by omega⟩ = dNumAt 32 dNumRow16 := rfl
  have h3 : s23Den ⟨32, by omega⟩ = 4729067536411289070045446400 := rfl
  have h4 : s23Num ⟨32, by omega⟩ = s23NumAt 32 s23D_16 s23U_16 s23L_16 := rfl
  have h5 : rpDen ⟨32, by omega⟩ = 104421759038466946501641276985912219256295266451456000 := rfl
  have h6 : rpNum ⟨32, by omega⟩ = rpNumAt 32 rpMat16 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_42_raw : checkS23RpBlockB 34 ⟨42, by omega⟩ 262611813122747400512976480613991846069907873679563630286764725570671875 (dNumAt 42 dNumRow21) 30175954756148225494575705600 (s23NumAt 42 s23D_21 s23U_21 s23L_21) 10622528812862169052721143725145957959991296000 (rpNumAt 42 rpMat21) = true := by decide
lemma hS23Rp_42 : checkS23RpBlockB 34 ⟨42, by omega⟩ (dDen ⟨42, by omega⟩) (dNum ⟨42, by omega⟩) (s23Den ⟨42, by omega⟩) (s23Num ⟨42, by omega⟩) (rpDen ⟨42, by omega⟩) (rpNum ⟨42, by omega⟩) = true := by
  have h1 : dDen ⟨42, by omega⟩ = 262611813122747400512976480613991846069907873679563630286764725570671875 := rfl
  have h2 : dNum ⟨42, by omega⟩ = dNumAt 42 dNumRow21 := rfl
  have h3 : s23Den ⟨42, by omega⟩ = 30175954756148225494575705600 := rfl
  have h4 : s23Num ⟨42, by omega⟩ = s23NumAt 42 s23D_21 s23U_21 s23L_21 := rfl
  have h5 : rpDen ⟨42, by omega⟩ = 10622528812862169052721143725145957959991296000 := rfl
  have h6 : rpNum ⟨42, by omega⟩ = rpNumAt 42 rpMat21 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_42_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_52_raw : checkS23RpBlockB 34 ⟨52, by omega⟩ 837551646050468743628683337381410549003113567411992496757570475446875 (dNumAt 52 dNumRow26) 39605940617444545961630613600 (s23NumAt 52 s23D_26 s23U_26 s23L_26) 765477988556590673994475603099857715200 (rpNumAt 52 rpMat26) = true := by decide
lemma hS23Rp_52 : checkS23RpBlockB 34 ⟨52, by omega⟩ (dDen ⟨52, by omega⟩) (dNum ⟨52, by omega⟩) (s23Den ⟨52, by omega⟩) (s23Num ⟨52, by omega⟩) (rpDen ⟨52, by omega⟩) (rpNum ⟨52, by omega⟩) = true := by
  have h1 : dDen ⟨52, by omega⟩ = 837551646050468743628683337381410549003113567411992496757570475446875 := rfl
  have h2 : dNum ⟨52, by omega⟩ = dNumAt 52 dNumRow26 := rfl
  have h3 : s23Den ⟨52, by omega⟩ = 39605940617444545961630613600 := rfl
  have h4 : s23Num ⟨52, by omega⟩ = s23NumAt 52 s23D_26 s23U_26 s23L_26 := rfl
  have h5 : rpDen ⟨52, by omega⟩ = 765477988556590673994475603099857715200 := rfl
  have h6 : rpNum ⟨52, by omega⟩ = rpNumAt 52 rpMat26 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_52_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_62_raw : checkS23RpBlockB 34 ⟨62, by omega⟩ 87259015385652007548019839997668553631479826621935797397470301541470865625 (dNumAt 62 dNumRow31) 63369504987911273538608981760 (s23NumAt 62 s23D_31 s23U_31 s23L_31) 431910323404326335153132935776829440 (rpNumAt 62 rpMat31) = true := by decide
lemma hS23Rp_62 : checkS23RpBlockB 34 ⟨62, by omega⟩ (dDen ⟨62, by omega⟩) (dNum ⟨62, by omega⟩) (s23Den ⟨62, by omega⟩) (s23Num ⟨62, by omega⟩) (rpDen ⟨62, by omega⟩) (rpNum ⟨62, by omega⟩) = true := by
  have h1 : dDen ⟨62, by omega⟩ = 87259015385652007548019839997668553631479826621935797397470301541470865625 := rfl
  have h2 : dNum ⟨62, by omega⟩ = dNumAt 62 dNumRow31 := rfl
  have h3 : s23Den ⟨62, by omega⟩ = 63369504987911273538608981760 := rfl
  have h4 : s23Num ⟨62, by omega⟩ = s23NumAt 62 s23D_31 s23U_31 s23L_31 := rfl
  have h5 : rpDen ⟨62, by omega⟩ = 431910323404326335153132935776829440 := rfl
  have h6 : rpNum ⟨62, by omega⟩ = rpNumAt 62 rpMat31 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_62_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_72_raw : checkS23RpBlockB 34 ⟨72, by omega⟩ 39252818437090421748996779126256659303409728574869904362334818507184375 (dNumAt 72 dNumRow36) 11893675861094458246735920 (s23NumAt 72 s23D_36 s23U_36 s23L_36) 1948659853081716039145213132800 (rpNumAt 72 rpMat36) = true := by decide
lemma hS23Rp_72 : checkS23RpBlockB 34 ⟨72, by omega⟩ (dDen ⟨72, by omega⟩) (dNum ⟨72, by omega⟩) (s23Den ⟨72, by omega⟩) (s23Num ⟨72, by omega⟩) (rpDen ⟨72, by omega⟩) (rpNum ⟨72, by omega⟩) = true := by
  have h1 : dDen ⟨72, by omega⟩ = 39252818437090421748996779126256659303409728574869904362334818507184375 := rfl
  have h2 : dNum ⟨72, by omega⟩ = dNumAt 72 dNumRow36 := rfl
  have h3 : s23Den ⟨72, by omega⟩ = 11893675861094458246735920 := rfl
  have h4 : s23Num ⟨72, by omega⟩ = s23NumAt 72 s23D_36 s23U_36 s23L_36 := rfl
  have h5 : rpDen ⟨72, by omega⟩ = 1948659853081716039145213132800 := rfl
  have h6 : rpNum ⟨72, by omega⟩ = rpNumAt 72 rpMat36 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_72_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_82_raw : checkS23RpBlockB 34 ⟨82, by omega⟩ 1625901759430162147933635067146156692493612041393907990347514129534375 (dNumAt 82 dNumRow41) 4585054613054160960 (s23NumAt 82 s23D_41 s23U_41 s23L_41) 440165242853199452160 (rpNumAt 82 rpMat41) = true := by decide
lemma hS23Rp_82 : checkS23RpBlockB 34 ⟨82, by omega⟩ (dDen ⟨82, by omega⟩) (dNum ⟨82, by omega⟩) (s23Den ⟨82, by omega⟩) (s23Num ⟨82, by omega⟩) (rpDen ⟨82, by omega⟩) (rpNum ⟨82, by omega⟩) = true := by
  have h1 : dDen ⟨82, by omega⟩ = 1625901759430162147933635067146156692493612041393907990347514129534375 := rfl
  have h2 : dNum ⟨82, by omega⟩ = dNumAt 82 dNumRow41 := rfl
  have h3 : s23Den ⟨82, by omega⟩ = 4585054613054160960 := rfl
  have h4 : s23Num ⟨82, by omega⟩ = s23NumAt 82 s23D_41 s23U_41 s23L_41 := rfl
  have h5 : rpDen ⟨82, by omega⟩ = 440165242853199452160 := rfl
  have h6 : rpNum ⟨82, by omega⟩ = rpNumAt 82 rpMat41 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_82_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_92_raw : checkS23RpBlockB 34 ⟨92, by omega⟩ 1722980726446181978093800030355647447178470472416623128322975 (dNumAt 92 dNumRow46) 129360170940 (s23NumAt 92 s23D_46 s23U_46 s23L_46) 6209288205120 (rpNumAt 92 rpMat46) = true := by decide
lemma hS23Rp_92 : checkS23RpBlockB 34 ⟨92, by omega⟩ (dDen ⟨92, by omega⟩) (dNum ⟨92, by omega⟩) (s23Den ⟨92, by omega⟩) (s23Num ⟨92, by omega⟩) (rpDen ⟨92, by omega⟩) (rpNum ⟨92, by omega⟩) = true := by
  have h1 : dDen ⟨92, by omega⟩ = 1722980726446181978093800030355647447178470472416623128322975 := rfl
  have h2 : dNum ⟨92, by omega⟩ = dNumAt 92 dNumRow46 := rfl
  have h3 : s23Den ⟨92, by omega⟩ = 129360170940 := rfl
  have h4 : s23Num ⟨92, by omega⟩ = s23NumAt 92 s23D_46 s23U_46 s23L_46 := rfl
  have h5 : rpDen ⟨92, by omega⟩ = 6209288205120 := rfl
  have h6 : rpNum ⟨92, by omega⟩ = rpNumAt 92 rpMat46 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_92_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_102_raw : checkS23RpBlockB 34 ⟨102, by omega⟩ 962074318147795917839227649959936323974699796375 (dNumAt 102 dNumRow51) 1 (s23NumAt 102 s23D_51 s23U_51 s23L_51) 1 (rpNumAt 102 rpMat51) = true := by decide
lemma hS23Rp_102 : checkS23RpBlockB 34 ⟨102, by omega⟩ (dDen ⟨102, by omega⟩) (dNum ⟨102, by omega⟩) (s23Den ⟨102, by omega⟩) (s23Num ⟨102, by omega⟩) (rpDen ⟨102, by omega⟩) (rpNum ⟨102, by omega⟩) = true := by
  have h1 : dDen ⟨102, by omega⟩ = 962074318147795917839227649959936323974699796375 := rfl
  have h2 : dNum ⟨102, by omega⟩ = dNumAt 102 dNumRow51 := rfl
  have h3 : s23Den ⟨102, by omega⟩ = 1 := rfl
  have h4 : s23Num ⟨102, by omega⟩ = s23NumAt 102 s23D_51 s23U_51 s23L_51 := rfl
  have h5 : rpDen ⟨102, by omega⟩ = 1 := rfl
  have h6 : rpNum ⟨102, by omega⟩ = rpNumAt 102 rpMat51 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_102_raw

end PIQEC.Lower.N34
