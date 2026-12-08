import PIQEC.Lower.N34Blocks.DataS23Rp

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_0_raw : checkS23RpBlockB 34 ⟨0, by omega⟩ 112027040764701333145875 (dNumAt 0 dNumRow0) 1 (s23NumAt 0 s23D_0 s23U_0 s23L_0) 1 (rpNumAt 0 rpMat0) = true := by decide
lemma hS23Rp_0 : checkS23RpBlockB 34 ⟨0, by omega⟩ (dDen ⟨0, by omega⟩) (dNum ⟨0, by omega⟩) (s23Den ⟨0, by omega⟩) (s23Num ⟨0, by omega⟩) (rpDen ⟨0, by omega⟩) (rpNum ⟨0, by omega⟩) = true := by
  have h1 : dDen ⟨0, by omega⟩ = 112027040764701333145875 := rfl
  have h2 : dNum ⟨0, by omega⟩ = dNumAt 0 dNumRow0 := rfl
  have h3 : s23Den ⟨0, by omega⟩ = 1 := rfl
  have h4 : s23Num ⟨0, by omega⟩ = s23NumAt 0 s23D_0 s23U_0 s23L_0 := rfl
  have h5 : rpDen ⟨0, by omega⟩ = 1 := rfl
  have h6 : rpNum ⟨0, by omega⟩ = rpNumAt 0 rpMat0 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_0_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_10_raw : checkS23RpBlockB 34 ⟨10, by omega⟩ 1884247575042341264437068508788000450378136875 (dNumAt 10 dNumRow5) 32763784900182336 (s23NumAt 10 s23D_5 s23U_5 s23L_5) 25162586803340034048 (rpNumAt 10 rpMat5) = true := by decide
lemma hS23Rp_10 : checkS23RpBlockB 34 ⟨10, by omega⟩ (dDen ⟨10, by omega⟩) (dNum ⟨10, by omega⟩) (s23Den ⟨10, by omega⟩) (s23Num ⟨10, by omega⟩) (rpDen ⟨10, by omega⟩) (rpNum ⟨10, by omega⟩) = true := by
  have h1 : dDen ⟨10, by omega⟩ = 1884247575042341264437068508788000450378136875 := rfl
  have h2 : dNum ⟨10, by omega⟩ = dNumAt 10 dNumRow5 := rfl
  have h3 : s23Den ⟨10, by omega⟩ = 32763784900182336 := rfl
  have h4 : s23Num ⟨10, by omega⟩ = s23NumAt 10 s23D_5 s23U_5 s23L_5 := rfl
  have h5 : rpDen ⟨10, by omega⟩ = 25162586803340034048 := rfl
  have h6 : rpNum ⟨10, by omega⟩ = rpNumAt 10 rpMat5 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_20_raw : checkS23RpBlockB 34 ⟨20, by omega⟩ 13598450339058416585955294971510264953399716082541971875 (dNumAt 20 dNumRow10) 32849871745007565087840 (s23NumAt 20 s23D_10 s23U_10 s23L_10) 8818070301412621457804010455040 (rpNumAt 20 rpMat10) = true := by decide
lemma hS23Rp_20 : checkS23RpBlockB 34 ⟨20, by omega⟩ (dDen ⟨20, by omega⟩) (dNum ⟨20, by omega⟩) (s23Den ⟨20, by omega⟩) (s23Num ⟨20, by omega⟩) (rpDen ⟨20, by omega⟩) (rpNum ⟨20, by omega⟩) = true := by
  have h1 : dDen ⟨20, by omega⟩ = 13598450339058416585955294971510264953399716082541971875 := rfl
  have h2 : dNum ⟨20, by omega⟩ = dNumAt 20 dNumRow10 := rfl
  have h3 : s23Den ⟨20, by omega⟩ = 32849871745007565087840 := rfl
  have h4 : s23Num ⟨20, by omega⟩ = s23NumAt 20 s23D_10 s23U_10 s23L_10 := rfl
  have h5 : rpDen ⟨20, by omega⟩ = 8818070301412621457804010455040 := rfl
  have h6 : rpNum ⟨20, by omega⟩ = rpNumAt 20 rpMat10 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_30_raw : checkS23RpBlockB 34 ⟨30, by omega⟩ 220752620163650003638124816060942324421550932579942834941494499109375 (dNumAt 30 dNumRow15) 630542338188171876006059520 (s23NumAt 30 s23D_15 s23U_15 s23L_15) 3508795666615152772232569791193286937375512985600 (rpNumAt 30 rpMat15) = true := by decide
lemma hS23Rp_30 : checkS23RpBlockB 34 ⟨30, by omega⟩ (dDen ⟨30, by omega⟩) (dNum ⟨30, by omega⟩) (s23Den ⟨30, by omega⟩) (s23Num ⟨30, by omega⟩) (rpDen ⟨30, by omega⟩) (rpNum ⟨30, by omega⟩) = true := by
  have h1 : dDen ⟨30, by omega⟩ = 220752620163650003638124816060942324421550932579942834941494499109375 := rfl
  have h2 : dNum ⟨30, by omega⟩ = dNumAt 30 dNumRow15 := rfl
  have h3 : s23Den ⟨30, by omega⟩ = 630542338188171876006059520 := rfl
  have h4 : s23Num ⟨30, by omega⟩ = s23NumAt 30 s23D_15 s23U_15 s23L_15 := rfl
  have h5 : rpDen ⟨30, by omega⟩ = 3508795666615152772232569791193286937375512985600 := rfl
  have h6 : rpNum ⟨30, by omega⟩ = rpNumAt 30 rpMat15 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_40_raw : checkS23RpBlockB 34 ⟨40, by omega⟩ 686728944625958775530328547359011121626211865779219385039722898085671875 (dNumAt 40 dNumRow20) 9052786426844467648372711680 (s23NumAt 40 s23D_20 s23U_20 s23L_20) 75870349792986756242155496942482490133441832550400 (rpNumAt 40 rpMat20) = true := by decide
lemma hS23Rp_40 : checkS23RpBlockB 34 ⟨40, by omega⟩ (dDen ⟨40, by omega⟩) (dNum ⟨40, by omega⟩) (s23Den ⟨40, by omega⟩) (s23Num ⟨40, by omega⟩) (rpDen ⟨40, by omega⟩) (rpNum ⟨40, by omega⟩) = true := by
  have h1 : dDen ⟨40, by omega⟩ = 686728944625958775530328547359011121626211865779219385039722898085671875 := rfl
  have h2 : dNum ⟨40, by omega⟩ = dNumAt 40 dNumRow20 := rfl
  have h3 : s23Den ⟨40, by omega⟩ = 9052786426844467648372711680 := rfl
  have h4 : s23Num ⟨40, by omega⟩ = s23NumAt 40 s23D_20 s23U_20 s23L_20 := rfl
  have h5 : rpDen ⟨40, by omega⟩ = 75870349792986756242155496942482490133441832550400 := rfl
  have h6 : rpNum ⟨40, by omega⟩ = rpNumAt 40 rpMat20 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_40_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_50_raw : checkS23RpBlockB 34 ⟨50, by omega⟩ 1023674234061684019990612967910612893226027693503546384925919469990625 (dNumAt 50 dNumRow25) 31684752493955636769304490880 (s23NumAt 50 s23D_25 s23U_25 s23L_25) 34021243935848474399754471248882565120 (rpNumAt 50 rpMat25) = true := by decide
lemma hS23Rp_50 : checkS23RpBlockB 34 ⟨50, by omega⟩ (dDen ⟨50, by omega⟩) (dNum ⟨50, by omega⟩) (s23Den ⟨50, by omega⟩) (s23Num ⟨50, by omega⟩) (rpDen ⟨50, by omega⟩) (rpNum ⟨50, by omega⟩) = true := by
  have h1 : dDen ⟨50, by omega⟩ = 1023674234061684019990612967910612893226027693503546384925919469990625 := rfl
  have h2 : dNum ⟨50, by omega⟩ = dNumAt 50 dNumRow25 := rfl
  have h3 : s23Den ⟨50, by omega⟩ = 31684752493955636769304490880 := rfl
  have h4 : s23Num ⟨50, by omega⟩ = s23NumAt 50 s23D_25 s23U_25 s23L_25 := rfl
  have h5 : rpDen ⟨50, by omega⟩ = 34021243935848474399754471248882565120 := rfl
  have h6 : rpNum ⟨50, by omega⟩ = rpNumAt 50 rpMat25 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_50_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_60_raw : checkS23RpBlockB 34 ⟨60, by omega⟩ 350437812793783162843453172681399813781043480409380712439639765226790625 (dNumAt 60 dNumRow30) 176026402744197982051691616 (s23NumAt 60 s23D_30 s23U_30 s23L_30) 287940215602884223435421957184552960 (rpNumAt 60 rpMat30) = true := by decide
lemma hS23Rp_60 : checkS23RpBlockB 34 ⟨60, by omega⟩ (dDen ⟨60, by omega⟩) (dNum ⟨60, by omega⟩) (s23Den ⟨60, by omega⟩) (s23Num ⟨60, by omega⟩) (rpDen ⟨60, by omega⟩) (rpNum ⟨60, by omega⟩) = true := by
  have h1 : dDen ⟨60, by omega⟩ = 350437812793783162843453172681399813781043480409380712439639765226790625 := rfl
  have h2 : dNum ⟨60, by omega⟩ = dNumAt 60 dNumRow30 := rfl
  have h3 : s23Den ⟨60, by omega⟩ = 176026402744197982051691616 := rfl
  have h4 : s23Num ⟨60, by omega⟩ = s23NumAt 60 s23D_30 s23U_30 s23L_30 := rfl
  have h5 : rpDen ⟨60, by omega⟩ = 287940215602884223435421957184552960 := rfl
  have h6 : rpNum ⟨60, by omega⟩ = rpNumAt 60 rpMat30 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_60_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_70_raw : checkS23RpBlockB 34 ⟨70, by omega⟩ 60410087574682159071706043075308998667947572276724782813633285682556753125 (dNumAt 70 dNumRow35) 12233495171411442768071232 (s23NumAt 70 s23D_35 s23U_35 s23L_35) 4509755659989114262021778964480 (rpNumAt 70 rpMat35) = true := by decide
lemma hS23Rp_70 : checkS23RpBlockB 34 ⟨70, by omega⟩ (dDen ⟨70, by omega⟩) (dNum ⟨70, by omega⟩) (s23Den ⟨70, by omega⟩) (s23Num ⟨70, by omega⟩) (rpDen ⟨70, by omega⟩) (rpNum ⟨70, by omega⟩) = true := by
  have h1 : dDen ⟨70, by omega⟩ = 60410087574682159071706043075308998667947572276724782813633285682556753125 := rfl
  have h2 : dNum ⟨70, by omega⟩ = dNumAt 70 dNumRow35 := rfl
  have h3 : s23Den ⟨70, by omega⟩ = 12233495171411442768071232 := rfl
  have h4 : s23Num ⟨70, by omega⟩ = s23NumAt 70 s23D_35 s23U_35 s23L_35 := rfl
  have h5 : rpDen ⟨70, by omega⟩ = 4509755659989114262021778964480 := rfl
  have h6 : rpNum ⟨70, by omega⟩ = rpNumAt 70 rpMat35 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_70_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_80_raw : checkS23RpBlockB 34 ⟨80, by omega⟩ 1439016499725545809090688507704069716344921002153228910997225149128125 (dNumAt 80 dNumRow40) 774716124274668576 (s23NumAt 80 s23D_40 s23U_40 s23L_40) 21816006059574667100160 (rpNumAt 80 rpMat40) = true := by decide
lemma hS23Rp_80 : checkS23RpBlockB 34 ⟨80, by omega⟩ (dDen ⟨80, by omega⟩) (dNum ⟨80, by omega⟩) (s23Den ⟨80, by omega⟩) (s23Num ⟨80, by omega⟩) (rpDen ⟨80, by omega⟩) (rpNum ⟨80, by omega⟩) = true := by
  have h1 : dDen ⟨80, by omega⟩ = 1439016499725545809090688507704069716344921002153228910997225149128125 := rfl
  have h2 : dNum ⟨80, by omega⟩ = dNumAt 80 dNumRow40 := rfl
  have h3 : s23Den ⟨80, by omega⟩ = 774716124274668576 := rfl
  have h4 : s23Num ⟨80, by omega⟩ = s23NumAt 80 s23D_40 s23U_40 s23L_40 := rfl
  have h5 : rpDen ⟨80, by omega⟩ = 21816006059574667100160 := rfl
  have h6 : rpNum ⟨80, by omega⟩ = rpNumAt 80 rpMat40 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_80_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_90_raw : checkS23RpBlockB 34 ⟨90, by omega⟩ 118061182823831428740954840356204249988805107845446298434451104725 (dNumAt 90 dNumRow45) 1416545615861376 (s23NumAt 90 s23D_45 s23U_45 s23L_45) 5666182463445504 (rpNumAt 90 rpMat45) = true := by decide
lemma hS23Rp_90 : checkS23RpBlockB 34 ⟨90, by omega⟩ (dDen ⟨90, by omega⟩) (dNum ⟨90, by omega⟩) (s23Den ⟨90, by omega⟩) (s23Num ⟨90, by omega⟩) (rpDen ⟨90, by omega⟩) (rpNum ⟨90, by omega⟩) = true := by
  have h1 : dDen ⟨90, by omega⟩ = 118061182823831428740954840356204249988805107845446298434451104725 := rfl
  have h2 : dNum ⟨90, by omega⟩ = dNumAt 90 dNumRow45 := rfl
  have h3 : s23Den ⟨90, by omega⟩ = 1416545615861376 := rfl
  have h4 : s23Num ⟨90, by omega⟩ = s23NumAt 90 s23D_45 s23U_45 s23L_45 := rfl
  have h5 : rpDen ⟨90, by omega⟩ = 5666182463445504 := rfl
  have h6 : rpNum ⟨90, by omega⟩ = rpNumAt 90 rpMat45 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_90_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_100_raw : checkS23RpBlockB 34 ⟨100, by omega⟩ 2699412407230223497626570784839044637171730496625 (dNumAt 100 dNumRow50) 1 (s23NumAt 100 s23D_50 s23U_50 s23L_50) 2 (rpNumAt 100 rpMat50) = true := by decide
lemma hS23Rp_100 : checkS23RpBlockB 34 ⟨100, by omega⟩ (dDen ⟨100, by omega⟩) (dNum ⟨100, by omega⟩) (s23Den ⟨100, by omega⟩) (s23Num ⟨100, by omega⟩) (rpDen ⟨100, by omega⟩) (rpNum ⟨100, by omega⟩) = true := by
  have h1 : dDen ⟨100, by omega⟩ = 2699412407230223497626570784839044637171730496625 := rfl
  have h2 : dNum ⟨100, by omega⟩ = dNumAt 100 dNumRow50 := rfl
  have h3 : s23Den ⟨100, by omega⟩ = 1 := rfl
  have h4 : s23Num ⟨100, by omega⟩ = s23NumAt 100 s23D_50 s23U_50 s23L_50 := rfl
  have h5 : rpDen ⟨100, by omega⟩ = 2 := rfl
  have h6 : rpNum ⟨100, by omega⟩ = rpNumAt 100 rpMat50 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_100_raw

end PIQEC.Lower.N34
