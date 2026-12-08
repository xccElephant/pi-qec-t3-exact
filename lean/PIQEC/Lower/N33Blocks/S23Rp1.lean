import PIQEC.Lower.N33Blocks.DataS23Rp

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_3_raw : checkS23RpBlockB 33 ⟨3, by omega⟩ 336546594648481333476846110625 (dNumAt 3 dNumRow1) 55440 (s23NumAt 3 s23D_1 s23U_1 s23L_1) 665280 (rpNumAt 3 rpMat1) = true := by decide
lemma hS23Rp_3 : checkS23RpBlockB 33 ⟨3, by omega⟩ (dDen ⟨3, by omega⟩) (dNum ⟨3, by omega⟩) (s23Den ⟨3, by omega⟩) (s23Num ⟨3, by omega⟩) (rpDen ⟨3, by omega⟩) (rpNum ⟨3, by omega⟩) = true := by
  have h1 : dDen ⟨3, by omega⟩ = 336546594648481333476846110625 := rfl
  have h2 : dNum ⟨3, by omega⟩ = dNumAt 3 dNumRow1 := rfl
  have h3 : s23Den ⟨3, by omega⟩ = 55440 := rfl
  have h4 : s23Num ⟨3, by omega⟩ = s23NumAt 3 s23D_1 s23U_1 s23L_1 := rfl
  have h5 : rpDen ⟨3, by omega⟩ = 665280 := rfl
  have h6 : rpNum ⟨3, by omega⟩ = rpNumAt 3 rpMat1 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_13_raw : checkS23RpBlockB 33 ⟨13, by omega⟩ 49569258101604075747445756522037266750143796875 (dNumAt 13 dNumRow6) 92348903517670800 (s23NumAt 13 s23D_6 s23U_6 s23L_6) 45391333057005551616000 (rpNumAt 13 rpMat6) = true := by decide
lemma hS23Rp_13 : checkS23RpBlockB 33 ⟨13, by omega⟩ (dDen ⟨13, by omega⟩) (dNum ⟨13, by omega⟩) (s23Den ⟨13, by omega⟩) (s23Num ⟨13, by omega⟩) (rpDen ⟨13, by omega⟩) (rpNum ⟨13, by omega⟩) = true := by
  have h1 : dDen ⟨13, by omega⟩ = 49569258101604075747445756522037266750143796875 := rfl
  have h2 : dNum ⟨13, by omega⟩ = dNumAt 13 dNumRow6 := rfl
  have h3 : s23Den ⟨13, by omega⟩ = 92348903517670800 := rfl
  have h4 : s23Num ⟨13, by omega⟩ = s23NumAt 13 s23D_6 s23U_6 s23L_6 := rfl
  have h5 : rpDen ⟨13, by omega⟩ = 45391333057005551616000 := rfl
  have h6 : rpNum ⟨13, by omega⟩ = rpNumAt 13 rpMat6 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_23_raw : checkS23RpBlockB 33 ⟨23, by omega⟩ 3219633094982948632851180132960518613966697484248908046875 (dNumAt 23 dNumRow11) 328498717450075650878400 (s23NumAt 23 s23D_11 s23U_11 s23L_11) 649009974183968939294375169490944000 (rpNumAt 23 rpMat11) = true := by decide
lemma hS23Rp_23 : checkS23RpBlockB 33 ⟨23, by omega⟩ (dDen ⟨23, by omega⟩) (dNum ⟨23, by omega⟩) (s23Den ⟨23, by omega⟩) (s23Num ⟨23, by omega⟩) (rpDen ⟨23, by omega⟩) (rpNum ⟨23, by omega⟩) = true := by
  have h1 : dDen ⟨23, by omega⟩ = 3219633094982948632851180132960518613966697484248908046875 := rfl
  have h2 : dNum ⟨23, by omega⟩ = dNumAt 23 dNumRow11 := rfl
  have h3 : s23Den ⟨23, by omega⟩ = 328498717450075650878400 := rfl
  have h4 : s23Num ⟨23, by omega⟩ = s23NumAt 23 s23D_11 s23U_11 s23L_11 := rfl
  have h5 : rpDen ⟨23, by omega⟩ = 649009974183968939294375169490944000 := rfl
  have h6 : rpNum ⟨23, by omega⟩ = rpNumAt 23 rpMat11 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_33_raw : checkS23RpBlockB 33 ⟨33, by omega⟩ 1611030871328507484565382327667645196664160700214771550329584089601041796875 (dNumAt 33 dNumRow16) 18916270145645156280181785600 (s23NumAt 33 s23D_16 s23U_16 s23L_16) 92626277137481720224815878337583574969104153153099530240000 (rpNumAt 33 rpMat16) = true := by decide
lemma hS23Rp_33 : checkS23RpBlockB 33 ⟨33, by omega⟩ (dDen ⟨33, by omega⟩) (dNum ⟨33, by omega⟩) (s23Den ⟨33, by omega⟩) (s23Num ⟨33, by omega⟩) (rpDen ⟨33, by omega⟩) (rpNum ⟨33, by omega⟩) = true := by
  have h1 : dDen ⟨33, by omega⟩ = 1611030871328507484565382327667645196664160700214771550329584089601041796875 := rfl
  have h2 : dNum ⟨33, by omega⟩ = dNumAt 33 dNumRow16 := rfl
  have h3 : s23Den ⟨33, by omega⟩ = 18916270145645156280181785600 := rfl
  have h4 : s23Num ⟨33, by omega⟩ = s23NumAt 33 s23D_16 s23U_16 s23L_16 := rfl
  have h5 : rpDen ⟨33, by omega⟩ = 92626277137481720224815878337583574969104153153099530240000 := rfl
  have h6 : rpNum ⟨33, by omega⟩ = rpNumAt 33 rpMat16 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_43_raw : checkS23RpBlockB 33 ⟨43, by omega⟩ 19059334173203335799442401806625230454842079812083391691484432421875 (dNumAt 43 dNumRow21) 788177922735214845007574400 (s23NumAt 43 s23D_21 s23U_21 s23L_21) 5979614456545546784052367961594643087360000 (rpNumAt 43 rpMat21) = true := by decide
lemma hS23Rp_43 : checkS23RpBlockB 33 ⟨43, by omega⟩ (dDen ⟨43, by omega⟩) (dNum ⟨43, by omega⟩) (s23Den ⟨43, by omega⟩) (s23Num ⟨43, by omega⟩) (rpDen ⟨43, by omega⟩) (rpNum ⟨43, by omega⟩) = true := by
  have h1 : dDen ⟨43, by omega⟩ = 19059334173203335799442401806625230454842079812083391691484432421875 := rfl
  have h2 : dNum ⟨43, by omega⟩ = dNumAt 43 dNumRow21 := rfl
  have h3 : s23Den ⟨43, by omega⟩ = 788177922735214845007574400 := rfl
  have h4 : s23Num ⟨43, by omega⟩ = s23NumAt 43 s23D_21 s23U_21 s23L_21 := rfl
  have h5 : rpDen ⟨43, by omega⟩ = 5979614456545546784052367961594643087360000 := rfl
  have h6 : rpNum ⟨43, by omega⟩ = rpNumAt 43 rpMat21 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_43_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_53_raw : checkS23RpBlockB 33 ⟨53, by omega⟩ 185877474857556959492269494931490488633507303274049646875765567421875 (dNumAt 53 dNumRow26) 1182266884102822267511361600 (s23NumAt 53 s23D_26 s23U_26 s23L_26) 5157138189902404001828452964499456000 (rpNumAt 53 rpMat26) = true := by decide
lemma hS23Rp_53 : checkS23RpBlockB 33 ⟨53, by omega⟩ (dDen ⟨53, by omega⟩) (dNum ⟨53, by omega⟩) (s23Den ⟨53, by omega⟩) (s23Num ⟨53, by omega⟩) (rpDen ⟨53, by omega⟩) (rpNum ⟨53, by omega⟩) = true := by
  have h1 : dDen ⟨53, by omega⟩ = 185877474857556959492269494931490488633507303274049646875765567421875 := rfl
  have h2 : dNum ⟨53, by omega⟩ = dNumAt 53 dNumRow26 := rfl
  have h3 : s23Den ⟨53, by omega⟩ = 1182266884102822267511361600 := rfl
  have h4 : s23Num ⟨53, by omega⟩ = s23NumAt 53 s23D_26 s23U_26 s23L_26 := rfl
  have h5 : rpDen ⟨53, by omega⟩ = 5157138189902404001828452964499456000 := rfl
  have h6 : rpNum ⟨53, by omega⟩ = rpNumAt 53 rpMat26 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_53_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_63_raw : checkS23RpBlockB 33 ⟨63, by omega⟩ 69226082421950141913763796183770814838221934233635347057874404895546875 (dNumAt 63 dNumRow31) 2364533768205644535022723200 (s23NumAt 63 s23D_31 s23U_31 s23L_31) 60435213162918796896427183177728000 (rpNumAt 63 rpMat31) = true := by decide
lemma hS23Rp_63 : checkS23RpBlockB 33 ⟨63, by omega⟩ (dDen ⟨63, by omega⟩) (dNum ⟨63, by omega⟩) (s23Den ⟨63, by omega⟩) (s23Num ⟨63, by omega⟩) (rpDen ⟨63, by omega⟩) (rpNum ⟨63, by omega⟩) = true := by
  have h1 : dDen ⟨63, by omega⟩ = 69226082421950141913763796183770814838221934233635347057874404895546875 := rfl
  have h2 : dNum ⟨63, by omega⟩ = dNumAt 63 dNumRow31 := rfl
  have h3 : s23Den ⟨63, by omega⟩ = 2364533768205644535022723200 := rfl
  have h4 : s23Num ⟨63, by omega⟩ = s23NumAt 63 s23D_31 s23U_31 s23L_31 := rfl
  have h5 : rpDen ⟨63, by omega⟩ = 60435213162918796896427183177728000 := rfl
  have h6 : rpNum ⟨63, by omega⟩ = rpNumAt 63 rpMat31 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_63_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_73_raw : checkS23RpBlockB 33 ⟨73, by omega⟩ 6030942253284305360908196968476659682262249781037957211069879928671875 (dNumAt 73 dNumRow36) 21648481727510845006800 (s23NumAt 73 s23D_36 s23U_36 s23L_36) 110840226444855526434816000 (rpNumAt 73 rpMat36) = true := by decide
lemma hS23Rp_73 : checkS23RpBlockB 33 ⟨73, by omega⟩ (dDen ⟨73, by omega⟩) (dNum ⟨73, by omega⟩) (s23Den ⟨73, by omega⟩) (s23Num ⟨73, by omega⟩) (rpDen ⟨73, by omega⟩) (rpNum ⟨73, by omega⟩) = true := by
  have h1 : dDen ⟨73, by omega⟩ = 6030942253284305360908196968476659682262249781037957211069879928671875 := rfl
  have h2 : dNum ⟨73, by omega⟩ = dNumAt 73 dNumRow36 := rfl
  have h3 : s23Den ⟨73, by omega⟩ = 21648481727510845006800 := rfl
  have h4 : s23Num ⟨73, by omega⟩ = s23NumAt 73 s23D_36 s23U_36 s23L_36 := rfl
  have h5 : rpDen ⟨73, by omega⟩ = 110840226444855526434816000 := rfl
  have h6 : rpNum ⟨73, by omega⟩ = rpNumAt 73 rpMat36 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_73_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_83_raw : checkS23RpBlockB 33 ⟨83, by omega⟩ 666158168920757098948518903718062443515088340050181792943084513125 (dNumAt 83 dNumRow41) 7044640538055120 (s23NumAt 83 s23D_41 s23U_41 s23L_41) 281785621522204800 (rpNumAt 83 rpMat41) = true := by decide
lemma hS23Rp_83 : checkS23RpBlockB 33 ⟨83, by omega⟩ (dDen ⟨83, by omega⟩) (dNum ⟨83, by omega⟩) (s23Den ⟨83, by omega⟩) (s23Num ⟨83, by omega⟩) (rpDen ⟨83, by omega⟩) (rpNum ⟨83, by omega⟩) = true := by
  have h1 : dDen ⟨83, by omega⟩ = 666158168920757098948518903718062443515088340050181792943084513125 := rfl
  have h2 : dNum ⟨83, by omega⟩ = dNumAt 83 dNumRow41 := rfl
  have h3 : s23Den ⟨83, by omega⟩ = 7044640538055120 := rfl
  have h4 : s23Num ⟨83, by omega⟩ = s23NumAt 83 s23D_41 s23U_41 s23L_41 := rfl
  have h5 : rpDen ⟨83, by omega⟩ = 281785621522204800 := rfl
  have h6 : rpNum ⟨83, by omega⟩ = rpNumAt 83 rpMat41 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_83_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_93_raw : checkS23RpBlockB 33 ⟨93, by omega⟩ 10627964008320182941775624065374208325095992863722171725 (dNumAt 93 dNumRow46) 5585580 (s23NumAt 93 s23D_46 s23U_46 s23L_46) 67026960 (rpNumAt 93 rpMat46) = true := by decide
lemma hS23Rp_93 : checkS23RpBlockB 33 ⟨93, by omega⟩ (dDen ⟨93, by omega⟩) (dNum ⟨93, by omega⟩) (s23Den ⟨93, by omega⟩) (s23Num ⟨93, by omega⟩) (rpDen ⟨93, by omega⟩) (rpNum ⟨93, by omega⟩) = true := by
  have h1 : dDen ⟨93, by omega⟩ = 10627964008320182941775624065374208325095992863722171725 := rfl
  have h2 : dNum ⟨93, by omega⟩ = dNumAt 93 dNumRow46 := rfl
  have h3 : s23Den ⟨93, by omega⟩ = 5585580 := rfl
  have h4 : s23Num ⟨93, by omega⟩ = s23NumAt 93 s23D_46 s23U_46 s23L_46 := rfl
  have h5 : rpDen ⟨93, by omega⟩ = 67026960 := rfl
  have h6 : rpNum ⟨93, by omega⟩ = rpNumAt 93 rpMat46 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_93_raw

end PIQEC.Lower.N33
