import PIQEC.Lower.N33Blocks.DataS23Rp

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_1_raw : checkS23RpBlockB 33 ⟨1, by omega⟩ 2490447290846052713781375 (dNumAt 1 dNumRow0) 4 (s23NumAt 1 s23D_0 s23U_0 s23L_0) 4 (rpNumAt 1 rpMat0) = true := by decide
lemma hS23Rp_1 : checkS23RpBlockB 33 ⟨1, by omega⟩ (dDen ⟨1, by omega⟩) (dNum ⟨1, by omega⟩) (s23Den ⟨1, by omega⟩) (s23Num ⟨1, by omega⟩) (rpDen ⟨1, by omega⟩) (rpNum ⟨1, by omega⟩) = true := by
  have h1 : dDen ⟨1, by omega⟩ = 2490447290846052713781375 := rfl
  have h2 : dNum ⟨1, by omega⟩ = dNumAt 1 dNumRow0 := rfl
  have h3 : s23Den ⟨1, by omega⟩ = 4 := rfl
  have h4 : s23Num ⟨1, by omega⟩ = s23NumAt 1 s23D_0 s23U_0 s23L_0 := rfl
  have h5 : rpDen ⟨1, by omega⟩ = 4 := rfl
  have h6 : rpNum ⟨1, by omega⟩ = rpNumAt 1 rpMat0 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_1_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_11_raw : checkS23RpBlockB 33 ⟨11, by omega⟩ 14224221890025517388397477958497650458736915625 (dNumAt 11 dNumRow5) 8030339436319200 (s23NumAt 11 s23D_5 s23U_5 s23L_5) 1085444920928393625600 (rpNumAt 11 rpMat5) = true := by decide
lemma hS23Rp_11 : checkS23RpBlockB 33 ⟨11, by omega⟩ (dDen ⟨11, by omega⟩) (dNum ⟨11, by omega⟩) (s23Den ⟨11, by omega⟩) (s23Num ⟨11, by omega⟩) (rpDen ⟨11, by omega⟩) (rpNum ⟨11, by omega⟩) = true := by
  have h1 : dDen ⟨11, by omega⟩ = 14224221890025517388397477958497650458736915625 := rfl
  have h2 : dNum ⟨11, by omega⟩ = dNumAt 11 dNumRow5 := rfl
  have h3 : s23Den ⟨11, by omega⟩ = 8030339436319200 := rfl
  have h4 : s23Num ⟨11, by omega⟩ = s23NumAt 11 s23D_5 s23U_5 s23L_5 := rfl
  have h5 : rpDen ⟨11, by omega⟩ = 1085444920928393625600 := rfl
  have h6 : rpNum ⟨11, by omega⟩ = rpNumAt 11 rpMat5 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_21_raw : checkS23RpBlockB 33 ⟨21, by omega⟩ 11998632652110367575842907327803174958882102425772328125 (dNumAt 21 dNumRow10) 328498717450075650878400 (s23NumAt 21 s23D_10 s23U_10 s23L_10) 1058168436169514574936481254604800 (rpNumAt 21 rpMat10) = true := by decide
lemma hS23Rp_21 : checkS23RpBlockB 33 ⟨21, by omega⟩ (dDen ⟨21, by omega⟩) (dNum ⟨21, by omega⟩) (s23Den ⟨21, by omega⟩) (s23Num ⟨21, by omega⟩) (rpDen ⟨21, by omega⟩) (rpNum ⟨21, by omega⟩) = true := by
  have h1 : dDen ⟨21, by omega⟩ = 11998632652110367575842907327803174958882102425772328125 := rfl
  have h2 : dNum ⟨21, by omega⟩ = dNumAt 21 dNumRow10 := rfl
  have h3 : s23Den ⟨21, by omega⟩ = 328498717450075650878400 := rfl
  have h4 : s23Num ⟨21, by omega⟩ = s23NumAt 21 s23D_10 s23U_10 s23L_10 := rfl
  have h5 : rpDen ⟨21, by omega⟩ = 1058168436169514574936481254604800 := rfl
  have h6 : rpNum ⟨21, by omega⟩ = rpNumAt 21 rpMat10 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_31_raw : checkS23RpBlockB 33 ⟨31, by omega⟩ 210286736503564753246150505202916964001214013915046510896858236640625 (dNumAt 31 dNumRow15) 788177922735214845007574400 (s23NumAt 31 s23D_15 s23U_15 s23L_15) 104421759038466946501641276985912219256295266451456000 (rpNumAt 31 rpMat15) = true := by decide
lemma hS23Rp_31 : checkS23RpBlockB 33 ⟨31, by omega⟩ (dDen ⟨31, by omega⟩) (dNum ⟨31, by omega⟩) (s23Den ⟨31, by omega⟩) (s23Num ⟨31, by omega⟩) (rpDen ⟨31, by omega⟩) (rpNum ⟨31, by omega⟩) = true := by
  have h1 : dDen ⟨31, by omega⟩ = 210286736503564753246150505202916964001214013915046510896858236640625 := rfl
  have h2 : dNum ⟨31, by omega⟩ = dNumAt 31 dNumRow15 := rfl
  have h3 : s23Den ⟨31, by omega⟩ = 788177922735214845007574400 := rfl
  have h4 : s23Num ⟨31, by omega⟩ = s23NumAt 31 s23D_15 s23U_15 s23L_15 := rfl
  have h5 : rpDen ⟨31, by omega⟩ = 104421759038466946501641276985912219256295266451456000 := rfl
  have h6 : rpNum ⟨31, by omega⟩ = rpNumAt 31 rpMat15 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_41_raw : checkS23RpBlockB 33 ⟨41, by omega⟩ 226906388946241818833361646771506690993962023868066484242830453359375 (dNumAt 41 dNumRow20) 337790538315092076431817600 (s23NumAt 41 s23D_20 s23U_20 s23L_20) 3329449329404560449360358481015897271042048000 (rpNumAt 41 rpMat20) = true := by decide
lemma hS23Rp_41 : checkS23RpBlockB 33 ⟨41, by omega⟩ (dDen ⟨41, by omega⟩) (dNum ⟨41, by omega⟩) (s23Den ⟨41, by omega⟩) (s23Num ⟨41, by omega⟩) (rpDen ⟨41, by omega⟩) (rpNum ⟨41, by omega⟩) = true := by
  have h1 : dDen ⟨41, by omega⟩ = 226906388946241818833361646771506690993962023868066484242830453359375 := rfl
  have h2 : dNum ⟨41, by omega⟩ = dNumAt 41 dNumRow20 := rfl
  have h3 : s23Den ⟨41, by omega⟩ = 337790538315092076431817600 := rfl
  have h4 : s23Num ⟨41, by omega⟩ = s23NumAt 41 s23D_20 s23U_20 s23L_20 := rfl
  have h5 : rpDen ⟨41, by omega⟩ = 3329449329404560449360358481015897271042048000 := rfl
  have h6 : rpNum ⟨41, by omega⟩ = rpNumAt 41 rpMat20 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_41_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_51_raw : checkS23RpBlockB 33 ⟨51, by omega⟩ 283105692475355984457456615357193205764880354217398692933858325765625 (dNumAt 51 dNumRow25) 69545110829577780441844800 (s23NumAt 51 s23D_25 s23U_25 s23L_25) 84007680921487124011685206661529600 (rpNumAt 51 rpMat25) = true := by decide
lemma hS23Rp_51 : checkS23RpBlockB 33 ⟨51, by omega⟩ (dDen ⟨51, by omega⟩) (dNum ⟨51, by omega⟩) (s23Den ⟨51, by omega⟩) (s23Num ⟨51, by omega⟩) (rpDen ⟨51, by omega⟩) (rpNum ⟨51, by omega⟩) = true := by
  have h1 : dDen ⟨51, by omega⟩ = 283105692475355984457456615357193205764880354217398692933858325765625 := rfl
  have h2 : dNum ⟨51, by omega⟩ = dNumAt 51 dNumRow25 := rfl
  have h3 : s23Den ⟨51, by omega⟩ = 69545110829577780441844800 := rfl
  have h4 : s23Num ⟨51, by omega⟩ = s23NumAt 51 s23D_25 s23U_25 s23L_25 := rfl
  have h5 : rpDen ⟨51, by omega⟩ = 84007680921487124011685206661529600 := rfl
  have h6 : rpNum ⟨51, by omega⟩ = rpNumAt 51 rpMat25 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_51_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_61_raw : checkS23RpBlockB 33 ⟨61, by omega⟩ 75379511970567932306098355844550442823841661721069600129685463108484375 (dNumAt 61 dNumRow30) 65681493561267903750631200 (s23NumAt 61 s23D_30 s23U_30 s23L_30) 4700516579338128647499892024934400 (rpNumAt 61 rpMat30) = true := by decide
lemma hS23Rp_61 : checkS23RpBlockB 33 ⟨61, by omega⟩ (dDen ⟨61, by omega⟩) (dNum ⟨61, by omega⟩) (s23Den ⟨61, by omega⟩) (s23Num ⟨61, by omega⟩) (rpDen ⟨61, by omega⟩) (rpNum ⟨61, by omega⟩) = true := by
  have h1 : dDen ⟨61, by omega⟩ = 75379511970567932306098355844550442823841661721069600129685463108484375 := rfl
  have h2 : dNum ⟨61, by omega⟩ = dNumAt 61 dNumRow30 := rfl
  have h3 : s23Den ⟨61, by omega⟩ = 65681493561267903750631200 := rfl
  have h4 : s23Num ⟨61, by omega⟩ = s23NumAt 61 s23D_30 s23U_30 s23L_30 := rfl
  have h5 : rpDen ⟨61, by omega⟩ = 4700516579338128647499892024934400 := rfl
  have h6 : rpNum ⟨61, by omega⟩ = rpNumAt 61 rpMat30 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_61_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_71_raw : checkS23RpBlockB 33 ⟨71, by omega⟩ 10855696055911749649634754543257987428072049605868322979925783871609375 (dNumAt 71 dNumRow35) 15976579514903003615018400 (s23NumAt 71 s23D_35 s23U_35 s23L_35) 65440069693042702807115366400 (rpNumAt 71 rpMat35) = true := by decide
lemma hS23Rp_71 : checkS23RpBlockB 33 ⟨71, by omega⟩ (dDen ⟨71, by omega⟩) (dNum ⟨71, by omega⟩) (s23Den ⟨71, by omega⟩) (s23Num ⟨71, by omega⟩) (rpDen ⟨71, by omega⟩) (rpNum ⟨71, by omega⟩) = true := by
  have h1 : dDen ⟨71, by omega⟩ = 10855696055911749649634754543257987428072049605868322979925783871609375 := rfl
  have h2 : dNum ⟨71, by omega⟩ = dNumAt 71 dNumRow35 := rfl
  have h3 : s23Den ⟨71, by omega⟩ = 15976579514903003615018400 := rfl
  have h4 : s23Num ⟨71, by omega⟩ = s23NumAt 71 s23D_35 s23U_35 s23L_35 := rfl
  have h5 : rpDen ⟨71, by omega⟩ = 65440069693042702807115366400 := rfl
  have h6 : rpNum ⟨71, by omega⟩ = rpNumAt 71 rpMat35 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_71_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_81_raw : checkS23RpBlockB 33 ⟨81, by omega⟩ 74905341332918714274571091122720664563165855327981460975609203125 (dNumAt 81 dNumRow40) 10324042167839400 (s23NumAt 81 s23D_40 s23U_40 s23L_40) 3964432192450329600 (rpNumAt 81 rpMat40) = true := by decide
lemma hS23Rp_81 : checkS23RpBlockB 33 ⟨81, by omega⟩ (dDen ⟨81, by omega⟩) (dNum ⟨81, by omega⟩) (s23Den ⟨81, by omega⟩) (s23Num ⟨81, by omega⟩) (rpDen ⟨81, by omega⟩) (rpNum ⟨81, by omega⟩) = true := by
  have h1 : dDen ⟨81, by omega⟩ = 74905341332918714274571091122720664563165855327981460975609203125 := rfl
  have h2 : dNum ⟨81, by omega⟩ = dNumAt 81 dNumRow40 := rfl
  have h3 : s23Den ⟨81, by omega⟩ = 10324042167839400 := rfl
  have h4 : s23Num ⟨81, by omega⟩ = s23NumAt 81 s23D_40 s23U_40 s23L_40 := rfl
  have h5 : rpDen ⟨81, by omega⟩ = 3964432192450329600 := rfl
  have h6 : rpNum ⟨81, by omega⟩ = rpNumAt 81 rpMat40 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_81_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_91_raw : checkS23RpBlockB 33 ⟨91, by omega⟩ 3713091663846112024331689965566017799718531298322179125 (dNumAt 91 dNumRow45) 908587680 (s23NumAt 91 s23D_45 s23U_45 s23L_45) 1817175360 (rpNumAt 91 rpMat45) = true := by decide
lemma hS23Rp_91 : checkS23RpBlockB 33 ⟨91, by omega⟩ (dDen ⟨91, by omega⟩) (dNum ⟨91, by omega⟩) (s23Den ⟨91, by omega⟩) (s23Num ⟨91, by omega⟩) (rpDen ⟨91, by omega⟩) (rpNum ⟨91, by omega⟩) = true := by
  have h1 : dDen ⟨91, by omega⟩ = 3713091663846112024331689965566017799718531298322179125 := rfl
  have h2 : dNum ⟨91, by omega⟩ = dNumAt 91 dNumRow45 := rfl
  have h3 : s23Den ⟨91, by omega⟩ = 908587680 := rfl
  have h4 : s23Num ⟨91, by omega⟩ = s23NumAt 91 s23D_45 s23U_45 s23L_45 := rfl
  have h5 : rpDen ⟨91, by omega⟩ = 1817175360 := rfl
  have h6 : rpNum ⟨91, by omega⟩ = rpNumAt 91 rpMat45 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_91_raw

end PIQEC.Lower.N33
