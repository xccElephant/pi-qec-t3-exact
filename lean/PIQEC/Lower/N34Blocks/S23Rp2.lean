import PIQEC.Lower.N34Blocks.DataS23Rp

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_4_raw : checkS23RpBlockB 34 ⟨4, by omega⟩ 213169622690132022068234757008206875 (dNumAt 4 dNumRow2) 331281720 (s23NumAt 4 s23D_2 s23U_2 s23L_2) 7950761280 (rpNumAt 4 rpMat2) = true := by decide
lemma hS23Rp_4 : checkS23RpBlockB 34 ⟨4, by omega⟩ (dDen ⟨4, by omega⟩) (dNum ⟨4, by omega⟩) (s23Den ⟨4, by omega⟩) (s23Num ⟨4, by omega⟩) (rpDen ⟨4, by omega⟩) (rpNum ⟨4, by omega⟩) = true := by
  have h1 : dDen ⟨4, by omega⟩ = 213169622690132022068234757008206875 := rfl
  have h2 : dNum ⟨4, by omega⟩ = dNumAt 4 dNumRow2 := rfl
  have h3 : s23Den ⟨4, by omega⟩ = 331281720 := rfl
  have h4 : s23Num ⟨4, by omega⟩ = s23NumAt 4 s23D_2 s23U_2 s23L_2 := rfl
  have h5 : rpDen ⟨4, by omega⟩ = 7950761280 := rfl
  have h6 : rpNum ⟨4, by omega⟩ = rpNumAt 4 rpMat2 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_14_raw : checkS23RpBlockB 34 ⟨14, by omega⟩ 146881076330542257616649968515765409774593234361875 (dNumAt 14 dNumRow7) 42163870806067982400 (s23NumAt 14 s23D_7 s23U_7 s23L_7) 11398412178229194090086400 (rpNumAt 14 rpMat7) = true := by decide
lemma hS23Rp_14 : checkS23RpBlockB 34 ⟨14, by omega⟩ (dDen ⟨14, by omega⟩) (dNum ⟨14, by omega⟩) (s23Den ⟨14, by omega⟩) (s23Num ⟨14, by omega⟩) (rpDen ⟨14, by omega⟩) (rpNum ⟨14, by omega⟩) = true := by
  have h1 : dDen ⟨14, by omega⟩ = 146881076330542257616649968515765409774593234361875 := rfl
  have h2 : dNum ⟨14, by omega⟩ = dNumAt 14 dNumRow7 := rfl
  have h3 : s23Den ⟨14, by omega⟩ = 42163870806067982400 := rfl
  have h4 : s23Num ⟨14, by omega⟩ = s23NumAt 14 s23D_7 s23U_7 s23L_7 := rfl
  have h5 : rpDen ⟨14, by omega⟩ = 11398412178229194090086400 := rfl
  have h6 : rpNum ⟨14, by omega⟩ = rpNumAt 14 rpMat7 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_24_raw : checkS23RpBlockB 34 ⟨24, by omega⟩ 3023388792050654620944060581999115574639203542351831746875 (dNumAt 24 dNumRow12) 218999144966717100585600 (s23NumAt 24 s23D_12 s23U_12 s23L_12) 173069326449058383811833378530918400 (rpNumAt 24 rpMat12) = true := by decide
lemma hS23Rp_24 : checkS23RpBlockB 34 ⟨24, by omega⟩ (dDen ⟨24, by omega⟩) (dNum ⟨24, by omega⟩) (s23Den ⟨24, by omega⟩) (s23Num ⟨24, by omega⟩) (rpDen ⟨24, by omega⟩) (rpNum ⟨24, by omega⟩) = true := by
  have h1 : dDen ⟨24, by omega⟩ = 3023388792050654620944060581999115574639203542351831746875 := rfl
  have h2 : dNum ⟨24, by omega⟩ = dNumAt 24 dNumRow12 := rfl
  have h3 : s23Den ⟨24, by omega⟩ = 218999144966717100585600 := rfl
  have h4 : s23Num ⟨24, by omega⟩ = s23NumAt 24 s23D_12 s23U_12 s23L_12 := rfl
  have h5 : rpDen ⟨24, by omega⟩ = 173069326449058383811833378530918400 := rfl
  have h6 : rpNum ⟨24, by omega⟩ = rpNumAt 24 rpMat12 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_34_raw : checkS23RpBlockB 34 ⟨34, by omega⟩ 25464808784925624835624080008676419545312770316945813493087132021995895765625 (dNumAt 34 dNumRow17) 1267390099758225470772179635200 (s23NumAt 34 s23D_17 s23U_17 s23L_17) 12057294818239049066978889763029450501692529193300613136384000 (rpNumAt 34 rpMat17) = true := by decide
lemma hS23Rp_34 : checkS23RpBlockB 34 ⟨34, by omega⟩ (dDen ⟨34, by omega⟩) (dNum ⟨34, by omega⟩) (s23Den ⟨34, by omega⟩) (s23Num ⟨34, by omega⟩) (rpDen ⟨34, by omega⟩) (rpNum ⟨34, by omega⟩) = true := by
  have h1 : dDen ⟨34, by omega⟩ = 25464808784925624835624080008676419545312770316945813493087132021995895765625 := rfl
  have h2 : dNum ⟨34, by omega⟩ = dNumAt 34 dNumRow17 := rfl
  have h3 : s23Den ⟨34, by omega⟩ = 1267390099758225470772179635200 := rfl
  have h4 : s23Num ⟨34, by omega⟩ = s23NumAt 34 s23D_17 s23U_17 s23L_17 := rfl
  have h5 : rpDen ⟨34, by omega⟩ = 12057294818239049066978889763029450501692529193300613136384000 := rfl
  have h6 : rpNum ⟨34, by omega⟩ = rpNumAt 34 rpMat17 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_44_raw : checkS23RpBlockB 34 ⟨44, by omega⟩ 3413953570595716206668694247981893998908802357834327193727941432418734375 (dNumAt 44 dNumRow22) 79211881234889091923261227200 (s23NumAt 44 s23D_22 s23U_22 s23L_22) 9294712711254397921131000759502713214992384000 (rpNumAt 44 rpMat22) = true := by decide
lemma hS23Rp_44 : checkS23RpBlockB 34 ⟨44, by omega⟩ (dDen ⟨44, by omega⟩) (dNum ⟨44, by omega⟩) (s23Den ⟨44, by omega⟩) (s23Num ⟨44, by omega⟩) (rpDen ⟨44, by omega⟩) (rpNum ⟨44, by omega⟩) = true := by
  have h1 : dDen ⟨44, by omega⟩ = 3413953570595716206668694247981893998908802357834327193727941432418734375 := rfl
  have h2 : dNum ⟨44, by omega⟩ = dNumAt 44 dNumRow22 := rfl
  have h3 : s23Den ⟨44, by omega⟩ = 79211881234889091923261227200 := rfl
  have h4 : s23Num ⟨44, by omega⟩ = s23NumAt 44 s23D_22 s23U_22 s23L_22 := rfl
  have h5 : rpDen ⟨44, by omega⟩ = 9294712711254397921131000759502713214992384000 := rfl
  have h6 : rpNum ⟨44, by omega⟩ = rpNumAt 44 rpMat22 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_44_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_54_raw : checkS23RpBlockB 34 ⟨54, by omega⟩ 116812604264594387614484390893799937927014493469793570813213255075596875 (dNumAt 54 dNumRow27) 15087977378074112747287852800 (s23NumAt 54 s23D_27 s23U_27 s23L_27) 6581490642351639392809644735646924800 (rpNumAt 54 rpMat27) = true := by decide
lemma hS23Rp_54 : checkS23RpBlockB 34 ⟨54, by omega⟩ (dDen ⟨54, by omega⟩) (dNum ⟨54, by omega⟩) (s23Den ⟨54, by omega⟩) (s23Num ⟨54, by omega⟩) (rpDen ⟨54, by omega⟩) (rpNum ⟨54, by omega⟩) = true := by
  have h1 : dDen ⟨54, by omega⟩ = 116812604264594387614484390893799937927014493469793570813213255075596875 := rfl
  have h2 : dNum ⟨54, by omega⟩ = dNumAt 54 dNumRow27 := rfl
  have h3 : s23Den ⟨54, by omega⟩ = 15087977378074112747287852800 := rfl
  have h4 : s23Num ⟨54, by omega⟩ = s23NumAt 54 s23D_27 s23U_27 s23L_27 := rfl
  have h5 : rpDen ⟨54, by omega⟩ = 6581490642351639392809644735646924800 := rfl
  have h6 : rpNum ⟨54, by omega⟩ = rpNumAt 54 rpMat27 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_54_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_64_raw : checkS23RpBlockB 34 ⟨64, by omega⟩ 4027339171645477271447069538353933244529838151781652187575552378837116875 (dNumAt 64 dNumRow32) 31684752493955636769304490880 (s23NumAt 64 s23D_32 s23U_32 s23L_32) 99671613093306077343030677486960640 (rpNumAt 64 rpMat32) = true := by decide
lemma hS23Rp_64 : checkS23RpBlockB 34 ⟨64, by omega⟩ (dDen ⟨64, by omega⟩) (dNum ⟨64, by omega⟩) (s23Den ⟨64, by omega⟩) (s23Num ⟨64, by omega⟩) (rpDen ⟨64, by omega⟩) (rpNum ⟨64, by omega⟩) = true := by
  have h1 : dDen ⟨64, by omega⟩ = 4027339171645477271447069538353933244529838151781652187575552378837116875 := rfl
  have h2 : dNum ⟨64, by omega⟩ = dNumAt 64 dNumRow32 := rfl
  have h3 : s23Den ⟨64, by omega⟩ = 31684752493955636769304490880 := rfl
  have h4 : s23Num ⟨64, by omega⟩ = s23NumAt 64 s23D_32 s23U_32 s23L_32 := rfl
  have h5 : rpDen ⟨64, by omega⟩ = 99671613093306077343030677486960640 := rfl
  have h6 : rpNum ⟨64, by omega⟩ = rpNumAt 64 rpMat32 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_64_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_74_raw : checkS23RpBlockB 34 ⟨74, by omega⟩ 8574956609484389405712660021854068391463052524128398198426415352069459375 (dNumAt 74 dNumRow37) 10443227585351231631280320 (s23NumAt 74 s23D_37 s23U_37 s23L_37) 53469325236998305952155238400 (rpNumAt 74 rpMat37) = true := by decide
lemma hS23Rp_74 : checkS23RpBlockB 34 ⟨74, by omega⟩ (dDen ⟨74, by omega⟩) (dNum ⟨74, by omega⟩) (s23Den ⟨74, by omega⟩) (s23Num ⟨74, by omega⟩) (rpDen ⟨74, by omega⟩) (rpNum ⟨74, by omega⟩) = true := by
  have h1 : dDen ⟨74, by omega⟩ = 8574956609484389405712660021854068391463052524128398198426415352069459375 := rfl
  have h2 : dNum ⟨74, by omega⟩ = dNumAt 74 dNumRow37 := rfl
  have h3 : s23Den ⟨74, by omega⟩ = 10443227585351231631280320 := rfl
  have h4 : s23Num ⟨74, by omega⟩ = s23NumAt 74 s23D_37 s23U_37 s23L_37 := rfl
  have h5 : rpDen ⟨74, by omega⟩ = 53469325236998305952155238400 := rfl
  have h6 : rpNum ⟨74, by omega⟩ = rpNumAt 74 rpMat37 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_74_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_84_raw : checkS23RpBlockB 34 ⟨84, by omega⟩ 67926562393971218624782976138550546264177569729345489374518368078325 (dNumAt 84 dNumRow42) 63681314070196680 (s23NumAt 84 s23D_42 s23U_42 s23L_42) 24453624602955525120 (rpNumAt 84 rpMat42) = true := by decide
lemma hS23Rp_84 : checkS23RpBlockB 34 ⟨84, by omega⟩ (dDen ⟨84, by omega⟩) (dNum ⟨84, by omega⟩) (s23Den ⟨84, by omega⟩) (s23Num ⟨84, by omega⟩) (rpDen ⟨84, by omega⟩) (rpNum ⟨84, by omega⟩) = true := by
  have h1 : dDen ⟨84, by omega⟩ = 67926562393971218624782976138550546264177569729345489374518368078325 := rfl
  have h2 : dNum ⟨84, by omega⟩ = dNumAt 84 dNumRow42 := rfl
  have h3 : s23Den ⟨84, by omega⟩ = 63681314070196680 := rfl
  have h4 : s23Num ⟨84, by omega⟩ = s23NumAt 84 s23D_42 s23U_42 s23L_42 := rfl
  have h5 : rpDen ⟨84, by omega⟩ = 24453624602955525120 := rfl
  have h6 : rpNum ⟨84, by omega⟩ = rpNumAt 84 rpMat42 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_84_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_94_raw : checkS23RpBlockB 34 ⟨94, by omega⟩ 84736757038336818594777050673228562975990351102456875163425 (dNumAt 94 dNumRow47) 203583219840 (s23NumAt 94 s23D_47 s23U_47 s23L_47) 2442998638080 (rpNumAt 94 rpMat47) = true := by decide
lemma hS23Rp_94 : checkS23RpBlockB 34 ⟨94, by omega⟩ (dDen ⟨94, by omega⟩) (dNum ⟨94, by omega⟩) (s23Den ⟨94, by omega⟩) (s23Num ⟨94, by omega⟩) (rpDen ⟨94, by omega⟩) (rpNum ⟨94, by omega⟩) = true := by
  have h1 : dDen ⟨94, by omega⟩ = 84736757038336818594777050673228562975990351102456875163425 := rfl
  have h2 : dNum ⟨94, by omega⟩ = dNumAt 94 dNumRow47 := rfl
  have h3 : s23Den ⟨94, by omega⟩ = 203583219840 := rfl
  have h4 : s23Num ⟨94, by omega⟩ = s23NumAt 94 s23D_47 s23U_47 s23L_47 := rfl
  have h5 : rpDen ⟨94, by omega⟩ = 2442998638080 := rfl
  have h6 : rpNum ⟨94, by omega⟩ = rpNumAt 94 rpMat47 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_94_raw

end PIQEC.Lower.N34
