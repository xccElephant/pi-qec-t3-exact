import PIQEC.Lower.N33Blocks.DataS23Rp

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_9_raw : checkS23RpBlockB 33 ⟨9, by omega⟩ 8201550196055458805533813929558514583165625 (dNumAt 9 dNumRow4) 56025623974320 (s23NumAt 9 s23D_4 s23U_4 s23L_4) 21513839606138880 (rpNumAt 9 rpMat4) = true := by decide
lemma hS23Rp_9 : checkS23RpBlockB 33 ⟨9, by omega⟩ (dDen ⟨9, by omega⟩) (dNum ⟨9, by omega⟩) (s23Den ⟨9, by omega⟩) (s23Num ⟨9, by omega⟩) (rpDen ⟨9, by omega⟩) (rpNum ⟨9, by omega⟩) = true := by
  have h1 : dDen ⟨9, by omega⟩ = 8201550196055458805533813929558514583165625 := rfl
  have h2 : dNum ⟨9, by omega⟩ = dNumAt 9 dNumRow4 := rfl
  have h3 : s23Den ⟨9, by omega⟩ = 56025623974320 := rfl
  have h4 : s23Num ⟨9, by omega⟩ = s23NumAt 9 s23D_4 s23U_4 s23L_4 := rfl
  have h5 : rpDen ⟨9, by omega⟩ = 21513839606138880 := rfl
  have h6 : rpNum ⟨9, by omega⟩ = rpNumAt 9 rpMat4 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_19_raw : checkS23RpBlockB 33 ⟨19, by omega⟩ 320729623003412238111223193283088461629013747046875 (dNumAt 19 dNumRow9) 2066029669497331137600 (s23NumAt 19 s23D_9 s23U_9 s23L_9) 69324452055130671838081843200 (rpNumAt 19 rpMat9) = true := by decide
lemma hS23Rp_19 : checkS23RpBlockB 33 ⟨19, by omega⟩ (dDen ⟨19, by omega⟩) (dNum ⟨19, by omega⟩) (s23Den ⟨19, by omega⟩) (s23Num ⟨19, by omega⟩) (rpDen ⟨19, by omega⟩) (rpNum ⟨19, by omega⟩) = true := by
  have h1 : dDen ⟨19, by omega⟩ = 320729623003412238111223193283088461629013747046875 := rfl
  have h2 : dNum ⟨19, by omega⟩ = dNumAt 19 dNumRow9 := rfl
  have h3 : s23Den ⟨19, by omega⟩ = 2066029669497331137600 := rfl
  have h4 : s23Num ⟨19, by omega⟩ = s23NumAt 19 s23D_9 s23U_9 s23L_9 := rfl
  have h5 : rpDen ⟨19, by omega⟩ = 69324452055130671838081843200 := rfl
  have h6 : rpNum ⟨19, by omega⟩ = rpNumAt 19 rpMat9 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_29_raw : checkS23RpBlockB 33 ⟨29, by omega⟩ 223853622729601188939450537796653542323872982554726930954720058359375 (dNumAt 29 dNumRow14) 4729067536411289070045446400 (s23NumAt 29 s23D_14 s23U_14 s23L_14) 105263869998454583166977093735798608121265389568000 (rpNumAt 29 rpMat14) = true := by decide
lemma hS23Rp_29 : checkS23RpBlockB 33 ⟨29, by omega⟩ (dDen ⟨29, by omega⟩) (dNum ⟨29, by omega⟩) (s23Den ⟨29, by omega⟩) (s23Num ⟨29, by omega⟩) (rpDen ⟨29, by omega⟩) (rpNum ⟨29, by omega⟩) = true := by
  have h1 : dDen ⟨29, by omega⟩ = 223853622729601188939450537796653542323872982554726930954720058359375 := rfl
  have h2 : dNum ⟨29, by omega⟩ = dNumAt 29 dNumRow14 := rfl
  have h3 : s23Den ⟨29, by omega⟩ = 4729067536411289070045446400 := rfl
  have h4 : s23Num ⟨29, by omega⟩ = s23NumAt 29 s23D_14 s23U_14 s23L_14 := rfl
  have h5 : rpDen ⟨29, by omega⟩ = 105263869998454583166977093735798608121265389568000 := rfl
  have h6 : rpNum ⟨29, by omega⟩ = rpNumAt 29 rpMat14 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_39_raw : checkS23RpBlockB 33 ⟨39, by omega⟩ 182164284083602586950726955858815230797969512119433656363962476640625 (dNumAt 39 dNumRow19) 2364533768205644535022723200 (s23NumAt 39 s23D_19 s23U_19 s23L_19) 319627135622837803138594414177526138020036608000 (rpNumAt 39 rpMat19) = true := by decide
lemma hS23Rp_39 : checkS23RpBlockB 33 ⟨39, by omega⟩ (dDen ⟨39, by omega⟩) (dNum ⟨39, by omega⟩) (s23Den ⟨39, by omega⟩) (s23Num ⟨39, by omega⟩) (rpDen ⟨39, by omega⟩) (rpNum ⟨39, by omega⟩) = true := by
  have h1 : dDen ⟨39, by omega⟩ = 182164284083602586950726955858815230797969512119433656363962476640625 := rfl
  have h2 : dNum ⟨39, by omega⟩ = dNumAt 39 dNumRow19 := rfl
  have h3 : s23Den ⟨39, by omega⟩ = 2364533768205644535022723200 := rfl
  have h4 : s23Num ⟨39, by omega⟩ = s23NumAt 39 s23D_19 s23U_19 s23L_19 := rfl
  have h5 : rpDen ⟨39, by omega⟩ = 319627135622837803138594414177526138020036608000 := rfl
  have h6 : rpNum ⟨39, by omega⟩ = rpNumAt 39 rpMat19 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_39_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_49_raw : checkS23RpBlockB 33 ⟨49, by omega⟩ 1497913716800825314589717541572450824152806106970363454676499078125 (dNumAt 49 dNumRow24) 23181703609859260147281600 (s23NumAt 49 s23D_24 s23U_24 s23L_24) 149346988304865998242995922953830400 (rpNumAt 49 rpMat24) = true := by decide
lemma hS23Rp_49 : checkS23RpBlockB 33 ⟨49, by omega⟩ (dDen ⟨49, by omega⟩) (dNum ⟨49, by omega⟩) (s23Den ⟨49, by omega⟩) (s23Num ⟨49, by omega⟩) (rpDen ⟨49, by omega⟩) (rpNum ⟨49, by omega⟩) = true := by
  have h1 : dDen ⟨49, by omega⟩ = 1497913716800825314589717541572450824152806106970363454676499078125 := rfl
  have h2 : dNum ⟨49, by omega⟩ = dNumAt 49 dNumRow24 := rfl
  have h3 : s23Den ⟨49, by omega⟩ = 23181703609859260147281600 := rfl
  have h4 : s23Num ⟨49, by omega⟩ = s23NumAt 49 s23D_24 s23U_24 s23L_24 := rfl
  have h5 : rpDen ⟨49, by omega⟩ = 149346988304865998242995922953830400 := rfl
  have h6 : rpNum ⟨49, by omega⟩ = rpNumAt 49 rpMat24 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_49_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_59_raw : checkS23RpBlockB 33 ⟨59, by omega⟩ 32305505130243399559756438219093046924503569309029828627008055617921875 (dNumAt 59 dNumRow29) 1182266884102822267511361600 (s23NumAt 59 s23D_29 s23U_29 s23L_29) 2014507105430626563214239439257600 (rpNumAt 59 rpMat29) = true := by decide
lemma hS23Rp_59 : checkS23RpBlockB 33 ⟨59, by omega⟩ (dDen ⟨59, by omega⟩) (dNum ⟨59, by omega⟩) (s23Den ⟨59, by omega⟩) (s23Num ⟨59, by omega⟩) (rpDen ⟨59, by omega⟩) (rpNum ⟨59, by omega⟩) = true := by
  have h1 : dDen ⟨59, by omega⟩ = 32305505130243399559756438219093046924503569309029828627008055617921875 := rfl
  have h2 : dNum ⟨59, by omega⟩ = dNumAt 59 dNumRow29 := rfl
  have h3 : s23Den ⟨59, by omega⟩ = 1182266884102822267511361600 := rfl
  have h4 : s23Num ⟨59, by omega⟩ = s23NumAt 59 s23D_29 s23U_29 s23L_29 := rfl
  have h5 : rpDen ⟨59, by omega⟩ = 2014507105430626563214239439257600 := rfl
  have h6 : rpNum ⟨59, by omega⟩ = rpNumAt 59 rpMat29 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_59_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_69_raw : checkS23RpBlockB 33 ⟨69, by omega⟩ 142794155812377630006734078992085834630793883277191017659023772465015625 (dNumAt 69 dNumRow34) 1141184251064500258215600 (s23NumAt 69 s23D_34 s23U_34 s23L_34) 588960627237384325264038297600 (rpNumAt 69 rpMat34) = true := by decide
lemma hS23Rp_69 : checkS23RpBlockB 33 ⟨69, by omega⟩ (dDen ⟨69, by omega⟩) (dNum ⟨69, by omega⟩) (s23Den ⟨69, by omega⟩) (s23Num ⟨69, by omega⟩) (rpDen ⟨69, by omega⟩) (rpNum ⟨69, by omega⟩) = true := by
  have h1 : dDen ⟨69, by omega⟩ = 142794155812377630006734078992085834630793883277191017659023772465015625 := rfl
  have h2 : dNum ⟨69, by omega⟩ = dNumAt 69 dNumRow34 := rfl
  have h3 : s23Den ⟨69, by omega⟩ = 1141184251064500258215600 := rfl
  have h4 : s23Num ⟨69, by omega⟩ = s23NumAt 69 s23D_34 s23U_34 s23L_34 := rfl
  have h5 : rpDen ⟨69, by omega⟩ = 588960627237384325264038297600 := rfl
  have h6 : rpNum ⟨69, by omega⟩ = rpNumAt 69 rpMat34 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_69_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_79_raw : checkS23RpBlockB 33 ⟨79, by omega⟩ 241361655406071412662506849173211030259089978279051374254740765625 (dNumAt 79 dNumRow39) 931458026698399200 (s23NumAt 79 s23D_39 s23U_39 s23L_39) 715359764504370585600 (rpNumAt 79 rpMat39) = true := by decide
lemma hS23Rp_79 : checkS23RpBlockB 33 ⟨79, by omega⟩ (dDen ⟨79, by omega⟩) (dNum ⟨79, by omega⟩) (s23Den ⟨79, by omega⟩) (s23Num ⟨79, by omega⟩) (rpDen ⟨79, by omega⟩) (rpNum ⟨79, by omega⟩) = true := by
  have h1 : dDen ⟨79, by omega⟩ = 241361655406071412662506849173211030259089978279051374254740765625 := rfl
  have h2 : dNum ⟨79, by omega⟩ = dNumAt 79 dNumRow39 := rfl
  have h3 : s23Den ⟨79, by omega⟩ = 931458026698399200 := rfl
  have h4 : s23Num ⟨79, by omega⟩ = s23NumAt 79 s23D_39 s23U_39 s23L_39 := rfl
  have h5 : rpDen ⟨79, by omega⟩ = 715359764504370585600 := rfl
  have h6 : rpNum ⟨79, by omega⟩ = rpNumAt 79 rpMat39 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_79_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_89_raw : checkS23RpBlockB 33 ⟨89, by omega⟩ 517060351237067104212010607191082601186075515830838513622375 (dNumAt 89 dNumRow44) 12537044520 (s23NumAt 89 s23D_44 s23U_44 s23L_44) 1203556273920 (rpNumAt 89 rpMat44) = true := by decide
lemma hS23Rp_89 : checkS23RpBlockB 33 ⟨89, by omega⟩ (dDen ⟨89, by omega⟩) (dNum ⟨89, by omega⟩) (s23Den ⟨89, by omega⟩) (s23Num ⟨89, by omega⟩) (rpDen ⟨89, by omega⟩) (rpNum ⟨89, by omega⟩) = true := by
  have h1 : dDen ⟨89, by omega⟩ = 517060351237067104212010607191082601186075515830838513622375 := rfl
  have h2 : dNum ⟨89, by omega⟩ = dNumAt 89 dNumRow44 := rfl
  have h3 : s23Den ⟨89, by omega⟩ = 12537044520 := rfl
  have h4 : s23Num ⟨89, by omega⟩ = s23NumAt 89 s23D_44 s23U_44 s23L_44 := rfl
  have h5 : rpDen ⟨89, by omega⟩ = 1203556273920 := rfl
  have h6 : rpNum ⟨89, by omega⟩ = rpNumAt 89 rpMat44 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_89_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_99_raw : checkS23RpBlockB 33 ⟨99, by omega⟩ 8908951839043641906358319421911038406507361375 (dNumAt 99 dNumRow49) 1 (s23NumAt 99 s23D_49 s23U_49 s23L_49) 1 (rpNumAt 99 rpMat49) = true := by decide
lemma hS23Rp_99 : checkS23RpBlockB 33 ⟨99, by omega⟩ (dDen ⟨99, by omega⟩) (dNum ⟨99, by omega⟩) (s23Den ⟨99, by omega⟩) (s23Num ⟨99, by omega⟩) (rpDen ⟨99, by omega⟩) (rpNum ⟨99, by omega⟩) = true := by
  have h1 : dDen ⟨99, by omega⟩ = 8908951839043641906358319421911038406507361375 := rfl
  have h2 : dNum ⟨99, by omega⟩ = dNumAt 99 dNumRow49 := rfl
  have h3 : s23Den ⟨99, by omega⟩ = 1 := rfl
  have h4 : s23Num ⟨99, by omega⟩ = s23NumAt 99 s23D_49 s23U_49 s23L_49 := rfl
  have h5 : rpDen ⟨99, by omega⟩ = 1 := rfl
  have h6 : rpNum ⟨99, by omega⟩ = rpNumAt 99 rpMat49 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_99_raw

end PIQEC.Lower.N33
