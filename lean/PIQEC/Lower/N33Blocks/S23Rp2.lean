import PIQEC.Lower.N33Blocks.DataS23Rp

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_5_raw : checkS23RpBlockB 33 ⟨5, by omega⟩ 129573692223413582041476028769694375 (dNumAt 5 dNumRow2) 1208203920 (s23NumAt 5 s23D_2 s23U_2 s23L_2) 38662525440 (rpNumAt 5 rpMat2) = true := by decide
lemma hS23Rp_5 : checkS23RpBlockB 33 ⟨5, by omega⟩ (dDen ⟨5, by omega⟩) (dNum ⟨5, by omega⟩) (s23Den ⟨5, by omega⟩) (s23Num ⟨5, by omega⟩) (rpDen ⟨5, by omega⟩) (rpNum ⟨5, by omega⟩) = true := by
  have h1 : dDen ⟨5, by omega⟩ = 129573692223413582041476028769694375 := rfl
  have h2 : dNum ⟨5, by omega⟩ = dNumAt 5 dNumRow2 := rfl
  have h3 : s23Den ⟨5, by omega⟩ = 1208203920 := rfl
  have h4 : s23Num ⟨5, by omega⟩ = s23NumAt 5 s23D_2 s23U_2 s23L_2 := rfl
  have h5 : rpDen ⟨5, by omega⟩ = 38662525440 := rfl
  have h6 : rpNum ⟨5, by omega⟩ = rpNumAt 5 rpMat2 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_15_raw : checkS23RpBlockB 33 ⟨15, by omega⟩ 2516135541237422884940346601058611660237299129375 (dNumAt 15 dNumRow7) 13021195395991582800 (s23NumAt 15 s23D_7 s23U_7 s23L_7) 15360427106490678666854400 (rpNumAt 15 rpMat7) = true := by decide
lemma hS23Rp_15 : checkS23RpBlockB 33 ⟨15, by omega⟩ (dDen ⟨15, by omega⟩) (dNum ⟨15, by omega⟩) (s23Den ⟨15, by omega⟩) (s23Num ⟨15, by omega⟩) (rpDen ⟨15, by omega⟩) (rpNum ⟨15, by omega⟩) = true := by
  have h1 : dDen ⟨15, by omega⟩ = 2516135541237422884940346601058611660237299129375 := rfl
  have h2 : dNum ⟨15, by omega⟩ = dNumAt 15 dNumRow7 := rfl
  have h3 : s23Den ⟨15, by omega⟩ = 13021195395991582800 := rfl
  have h4 : s23Num ⟨15, by omega⟩ = s23NumAt 15 s23D_7 s23U_7 s23L_7 := rfl
  have h5 : rpDen ⟨15, by omega⟩ = 15360427106490678666854400 := rfl
  have h6 : rpNum ⟨15, by omega⟩ = rpNumAt 15 rpMat7 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_25_raw : checkS23RpBlockB 33 ⟨25, by omega⟩ 6224623983633700690178948257057002653668948469547888890625 (dNumAt 25 dNumRow12) 218999144966717100585600 (s23NumAt 25 s23D_12 s23U_12 s23L_12) 5538218446369868281978668112989388800 (rpNumAt 25 rpMat12) = true := by decide
lemma hS23Rp_25 : checkS23RpBlockB 33 ⟨25, by omega⟩ (dDen ⟨25, by omega⟩) (dNum ⟨25, by omega⟩) (s23Den ⟨25, by omega⟩) (s23Num ⟨25, by omega⟩) (rpDen ⟨25, by omega⟩) (rpNum ⟨25, by omega⟩) = true := by
  have h1 : dDen ⟨25, by omega⟩ = 6224623983633700690178948257057002653668948469547888890625 := rfl
  have h2 : dNum ⟨25, by omega⟩ = dNumAt 25 dNumRow12 := rfl
  have h3 : s23Den ⟨25, by omega⟩ = 218999144966717100585600 := rfl
  have h4 : s23Num ⟨25, by omega⟩ = s23NumAt 25 s23D_12 s23U_12 s23L_12 := rfl
  have h5 : rpDen ⟨25, by omega⟩ = 5538218446369868281978668112989388800 := rfl
  have h6 : rpNum ⟨25, by omega⟩ = rpNumAt 25 rpMat12 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_35_raw : checkS23RpBlockB 33 ⟨35, by omega⟩ 4428037851517920661211797780987137213396992235868265100885272011546875 (dNumAt 35 dNumRow17) 4729067536411289070045446400 (s23NumAt 35 s23D_17 s23U_17 s23L_17) 104421759038466946501641276985912219256295266451456000 (rpNumAt 35 rpMat17) = true := by decide
lemma hS23Rp_35 : checkS23RpBlockB 33 ⟨35, by omega⟩ (dDen ⟨35, by omega⟩) (dNum ⟨35, by omega⟩) (s23Den ⟨35, by omega⟩) (s23Num ⟨35, by omega⟩) (rpDen ⟨35, by omega⟩) (rpNum ⟨35, by omega⟩) = true := by
  have h1 : dDen ⟨35, by omega⟩ = 4428037851517920661211797780987137213396992235868265100885272011546875 := rfl
  have h2 : dNum ⟨35, by omega⟩ = dNumAt 35 dNumRow17 := rfl
  have h3 : s23Den ⟨35, by omega⟩ = 4729067536411289070045446400 := rfl
  have h4 : s23Num ⟨35, by omega⟩ = s23NumAt 35 s23D_17 s23U_17 s23L_17 := rfl
  have h5 : rpDen ⟨35, by omega⟩ = 104421759038466946501641276985912219256295266451456000 := rfl
  have h6 : rpNum ⟨35, by omega⟩ = rpNumAt 35 rpMat17 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_35_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_45_raw : checkS23RpBlockB 33 ⟨45, by omega⟩ 94368564158451994819152205119064401921626784739132897644619441921875 (dNumAt 45 dNumRow22) 2364533768205644535022723200 (s23NumAt 45 s23D_22 s23U_22 s23L_22) 19498742793083304730605547700852097024000 (rpNumAt 45 rpMat22) = true := by decide
lemma hS23Rp_45 : checkS23RpBlockB 33 ⟨45, by omega⟩ (dDen ⟨45, by omega⟩) (dNum ⟨45, by omega⟩) (s23Den ⟨45, by omega⟩) (s23Num ⟨45, by omega⟩) (rpDen ⟨45, by omega⟩) (rpNum ⟨45, by omega⟩) = true := by
  have h1 : dDen ⟨45, by omega⟩ = 94368564158451994819152205119064401921626784739132897644619441921875 := rfl
  have h2 : dNum ⟨45, by omega⟩ = dNumAt 45 dNumRow22 := rfl
  have h3 : s23Den ⟨45, by omega⟩ = 2364533768205644535022723200 := rfl
  have h4 : s23Num ⟨45, by omega⟩ = s23NumAt 45 s23D_22 s23U_22 s23L_22 := rfl
  have h5 : rpDen ⟨45, by omega⟩ = 19498742793083304730605547700852097024000 := rfl
  have h6 : rpNum ⟨45, by omega⟩ = rpNumAt 45 rpMat22 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_45_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_55_raw : checkS23RpBlockB 33 ⟨55, by omega⟩ 99960775367841742660287150607601551665130594205155587875411705146875 (dNumAt 55 dNumRow27) 56298423052515346071969600 (s23NumAt 55 s23D_27 s23U_27 s23L_27) 472737667407720366834274855079116800 (rpNumAt 55 rpMat27) = true := by decide
lemma hS23Rp_55 : checkS23RpBlockB 33 ⟨55, by omega⟩ (dDen ⟨55, by omega⟩) (dNum ⟨55, by omega⟩) (s23Den ⟨55, by omega⟩) (s23Num ⟨55, by omega⟩) (rpDen ⟨55, by omega⟩) (rpNum ⟨55, by omega⟩) = true := by
  have h1 : dDen ⟨55, by omega⟩ = 99960775367841742660287150607601551665130594205155587875411705146875 := rfl
  have h2 : dNum ⟨55, by omega⟩ = dNumAt 55 dNumRow27 := rfl
  have h3 : s23Den ⟨55, by omega⟩ = 56298423052515346071969600 := rfl
  have h4 : s23Num ⟨55, by omega⟩ = s23NumAt 55 s23D_27 s23U_27 s23L_27 := rfl
  have h5 : rpDen ⟨55, by omega⟩ = 472737667407720366834274855079116800 := rfl
  have h6 : rpNum ⟨55, by omega⟩ = rpNumAt 55 rpMat27 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_55_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_65_raw : checkS23RpBlockB 33 ⟨65, by omega⟩ 8250329002492929733722413452876070445334757700459925464743595742423125 (dNumAt 65 dNumRow32) 59113344205141113375568080 (s23NumAt 65 s23D_32 s23U_32 s23L_32) 3874052125828128006181229690880 (rpNumAt 65 rpMat32) = true := by decide
lemma hS23Rp_65 : checkS23RpBlockB 33 ⟨65, by omega⟩ (dDen ⟨65, by omega⟩) (dNum ⟨65, by omega⟩) (s23Den ⟨65, by omega⟩) (s23Num ⟨65, by omega⟩) (rpDen ⟨65, by omega⟩) (rpNum ⟨65, by omega⟩) = true := by
  have h1 : dDen ⟨65, by omega⟩ = 8250329002492929733722413452876070445334757700459925464743595742423125 := rfl
  have h2 : dNum ⟨65, by omega⟩ = dNumAt 65 dNumRow32 := rfl
  have h3 : s23Den ⟨65, by omega⟩ = 59113344205141113375568080 := rfl
  have h4 : s23Num ⟨65, by omega⟩ = s23NumAt 65 s23D_32 s23U_32 s23L_32 := rfl
  have h5 : rpDen ⟨65, by omega⟩ = 3874052125828128006181229690880 := rfl
  have h6 : rpNum ⟨65, by omega⟩ = rpNumAt 65 rpMat32 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_65_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_75_raw : checkS23RpBlockB 33 ⟨75, by omega⟩ 12434706391317095053217991567731876508518893184903715413369534252934375 (dNumAt 75 dNumRow37) 1812431028349745163360 (s23NumAt 75 s23D_37 s23U_37 s23L_37) 24359073021020574995558400 (rpNumAt 75 rpMat37) = true := by decide
lemma hS23Rp_75 : checkS23RpBlockB 33 ⟨75, by omega⟩ (dDen ⟨75, by omega⟩) (dNum ⟨75, by omega⟩) (s23Den ⟨75, by omega⟩) (s23Num ⟨75, by omega⟩) (rpDen ⟨75, by omega⟩) (rpNum ⟨75, by omega⟩) = true := by
  have h1 : dDen ⟨75, by omega⟩ = 12434706391317095053217991567731876508518893184903715413369534252934375 := rfl
  have h2 : dNum ⟨75, by omega⟩ = dNumAt 75 dNumRow37 := rfl
  have h3 : s23Den ⟨75, by omega⟩ = 1812431028349745163360 := rfl
  have h4 : s23Num ⟨75, by omega⟩ = s23NumAt 75 s23D_37 s23U_37 s23L_37 := rfl
  have h5 : rpDen ⟨75, by omega⟩ = 24359073021020574995558400 := rfl
  have h6 : rpNum ⟨75, by omega⟩ = rpNumAt 75 rpMat37 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_75_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_85_raw : checkS23RpBlockB 33 ⟨85, by omega⟩ 12891304671906281547141149563968310469571133818097373835376575 (dNumAt 85 dNumRow42) 7384319222280 (s23NumAt 85 s23D_42 s23U_42 s23L_42) 354447322669440 (rpNumAt 85 rpMat42) = true := by decide
lemma hS23Rp_85 : checkS23RpBlockB 33 ⟨85, by omega⟩ (dDen ⟨85, by omega⟩) (dNum ⟨85, by omega⟩) (s23Den ⟨85, by omega⟩) (s23Num ⟨85, by omega⟩) (rpDen ⟨85, by omega⟩) (rpNum ⟨85, by omega⟩) = true := by
  have h1 : dDen ⟨85, by omega⟩ = 12891304671906281547141149563968310469571133818097373835376575 := rfl
  have h2 : dNum ⟨85, by omega⟩ = dNumAt 85 dNumRow42 := rfl
  have h3 : s23Den ⟨85, by omega⟩ = 7384319222280 := rfl
  have h4 : s23Num ⟨85, by omega⟩ = s23NumAt 85 s23D_42 s23U_42 s23L_42 := rfl
  have h5 : rpDen ⟨85, by omega⟩ = 354447322669440 := rfl
  have h6 : rpNum ⟨85, by omega⟩ = rpNumAt 85 rpMat42 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_85_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_95_raw : checkS23RpBlockB 33 ⟨95, by omega⟩ 277472868607749844630292401723188055586034372968925 (dNumAt 95 dNumRow47) 68640 (s23NumAt 95 s23D_47 s23U_47 s23L_47) 274560 (rpNumAt 95 rpMat47) = true := by decide
lemma hS23Rp_95 : checkS23RpBlockB 33 ⟨95, by omega⟩ (dDen ⟨95, by omega⟩) (dNum ⟨95, by omega⟩) (s23Den ⟨95, by omega⟩) (s23Num ⟨95, by omega⟩) (rpDen ⟨95, by omega⟩) (rpNum ⟨95, by omega⟩) = true := by
  have h1 : dDen ⟨95, by omega⟩ = 277472868607749844630292401723188055586034372968925 := rfl
  have h2 : dNum ⟨95, by omega⟩ = dNumAt 95 dNumRow47 := rfl
  have h3 : s23Den ⟨95, by omega⟩ = 68640 := rfl
  have h4 : s23Num ⟨95, by omega⟩ = s23NumAt 95 s23D_47 s23U_47 s23L_47 := rfl
  have h5 : rpDen ⟨95, by omega⟩ = 274560 := rfl
  have h6 : rpNum ⟨95, by omega⟩ = rpNumAt 95 rpMat47 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_95_raw

end PIQEC.Lower.N33
