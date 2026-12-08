import PIQEC.Lower.N34Blocks.DataS23Rp

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_6_raw : checkS23RpBlockB 34 ⟨6, by omega⟩ 9545261993791467210388734119367485625 (dNumAt 6 dNumRow3) 118672473920 (s23NumAt 6 s23D_3 s23U_3 s23L_3) 2848139374080 (rpNumAt 6 rpMat3) = true := by decide
lemma hS23Rp_6 : checkS23RpBlockB 34 ⟨6, by omega⟩ (dDen ⟨6, by omega⟩) (dNum ⟨6, by omega⟩) (s23Den ⟨6, by omega⟩) (s23Num ⟨6, by omega⟩) (rpDen ⟨6, by omega⟩) (rpNum ⟨6, by omega⟩) = true := by
  have h1 : dDen ⟨6, by omega⟩ = 9545261993791467210388734119367485625 := rfl
  have h2 : dNum ⟨6, by omega⟩ = dNumAt 6 dNumRow3 := rfl
  have h3 : s23Den ⟨6, by omega⟩ = 118672473920 := rfl
  have h4 : s23Num ⟨6, by omega⟩ = s23NumAt 6 s23D_3 s23U_3 s23L_3 := rfl
  have h5 : rpDen ⟨6, by omega⟩ = 2848139374080 := rfl
  have h6 : rpNum ⟨6, by omega⟩ = rpNumAt 6 rpMat3 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_16_raw : checkS23RpBlockB 34 ⟨16, by omega⟩ 970647672254282751382756784946841344314619625678125 (dNumAt 16 dNumRow8) 1549522252122998353200 (s23NumAt 16 s23D_8 s23U_8 s23L_8) 913945412836195380677836800 (rpNumAt 16 rpMat8) = true := by decide
lemma hS23Rp_16 : checkS23RpBlockB 34 ⟨16, by omega⟩ (dDen ⟨16, by omega⟩) (dNum ⟨16, by omega⟩) (s23Den ⟨16, by omega⟩) (s23Num ⟨16, by omega⟩) (rpDen ⟨16, by omega⟩) (rpNum ⟨16, by omega⟩) = true := by
  have h1 : dDen ⟨16, by omega⟩ = 970647672254282751382756784946841344314619625678125 := rfl
  have h2 : dNum ⟨16, by omega⟩ = dNumAt 16 dNumRow8 := rfl
  have h3 : s23Den ⟨16, by omega⟩ = 1549522252122998353200 := rfl
  have h4 : s23Num ⟨16, by omega⟩ = s23NumAt 16 s23D_8 s23U_8 s23L_8 := rfl
  have h5 : rpDen ⟨16, by omega⟩ = 913945412836195380677836800 := rfl
  have h6 : rpNum ⟨16, by omega⟩ = rpNumAt 16 rpMat8 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_26_raw : checkS23RpBlockB 34 ⟨26, by omega⟩ 2675699080964829339535493615069217283555695134981371095984375 (dNumAt 26 dNumRow13) 11075099616888264801043200 (s23NumAt 26 s23D_13 s23U_13 s23L_13) 140037809286780955130032036571303116800 (rpNumAt 26 rpMat13) = true := by decide
lemma hS23Rp_26 : checkS23RpBlockB 34 ⟨26, by omega⟩ (dDen ⟨26, by omega⟩) (dNum ⟨26, by omega⟩) (s23Den ⟨26, by omega⟩) (s23Num ⟨26, by omega⟩) (rpDen ⟨26, by omega⟩) (rpNum ⟨26, by omega⟩) = true := by
  have h1 : dDen ⟨26, by omega⟩ = 2675699080964829339535493615069217283555695134981371095984375 := rfl
  have h2 : dNum ⟨26, by omega⟩ = dNumAt 26 dNumRow13 := rfl
  have h3 : s23Den ⟨26, by omega⟩ = 11075099616888264801043200 := rfl
  have h4 : s23Num ⟨26, by omega⟩ = s23NumAt 26 s23D_13 s23U_13 s23L_13 := rfl
  have h5 : rpDen ⟨26, by omega⟩ = 140037809286780955130032036571303116800 := rfl
  have h6 : rpNum ⟨26, by omega⟩ = rpNumAt 26 rpMat13 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_36_raw : checkS23RpBlockB 34 ⟨36, by omega⟩ 18492962080556009321440871465995947382216971907731164482997191010890265625 (dNumAt 36 dNumRow18) 105615841646518789231014969600 (s23NumAt 36 s23D_18 s23U_18 s23L_18) 205223563763600372191225656369646148245038963665928192000 (rpNumAt 36 rpMat18) = true := by decide
lemma hS23Rp_36 : checkS23RpBlockB 34 ⟨36, by omega⟩ (dDen ⟨36, by omega⟩) (dNum ⟨36, by omega⟩) (s23Den ⟨36, by omega⟩) (s23Num ⟨36, by omega⟩) (rpDen ⟨36, by omega⟩) (rpNum ⟨36, by omega⟩) = true := by
  have h1 : dDen ⟨36, by omega⟩ = 18492962080556009321440871465995947382216971907731164482997191010890265625 := rfl
  have h2 : dNum ⟨36, by omega⟩ = dNumAt 36 dNumRow18 := rfl
  have h3 : s23Den ⟨36, by omega⟩ = 105615841646518789231014969600 := rfl
  have h4 : s23Num ⟨36, by omega⟩ = s23NumAt 36 s23D_18 s23U_18 s23L_18 := rfl
  have h5 : rpDen ⟨36, by omega⟩ = 205223563763600372191225656369646148245038963665928192000 := rfl
  have h6 : rpNum ⟨36, by omega⟩ = rpNumAt 36 rpMat18 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_36_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_46_raw : checkS23RpBlockB 34 ⟨46, by omega⟩ 15355113510925260299859194518659193398390415402553195773888792049859375 (dNumAt 46 dNumRow23) 633695049879112735386089817600 (s23NumAt 46 s23D_23 s23U_23 s23L_23) 653207883568290708475285847978545250304000 (rpNumAt 46 rpMat23) = true := by decide
lemma hS23Rp_46 : checkS23RpBlockB 34 ⟨46, by omega⟩ (dDen ⟨46, by omega⟩) (dNum ⟨46, by omega⟩) (s23Den ⟨46, by omega⟩) (s23Num ⟨46, by omega⟩) (rpDen ⟨46, by omega⟩) (rpNum ⟨46, by omega⟩) = true := by
  have h1 : dDen ⟨46, by omega⟩ = 15355113510925260299859194518659193398390415402553195773888792049859375 := rfl
  have h2 : dNum ⟨46, by omega⟩ = dNumAt 46 dNumRow23 := rfl
  have h3 : s23Den ⟨46, by omega⟩ = 633695049879112735386089817600 := rfl
  have h4 : s23Num ⟨46, by omega⟩ = s23NumAt 46 s23D_23 s23U_23 s23L_23 := rfl
  have h5 : rpDen ⟨46, by omega⟩ = 653207883568290708475285847978545250304000 := rfl
  have h6 : rpNum ⟨46, by omega⟩ = rpNumAt 46 rpMat23 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_46_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_56_raw : checkS23RpBlockB 34 ⟨56, by omega⟩ 502802079225862798862345856455921471946714558848241891761222271847134375 (dNumAt 56 dNumRow28) 491999262328503676541995200 (s23NumAt 56 s23D_28 s23U_28 s23L_28) 4721504156469654347015614701659750400 (rpNumAt 56 rpMat28) = true := by decide
lemma hS23Rp_56 : checkS23RpBlockB 34 ⟨56, by omega⟩ (dDen ⟨56, by omega⟩) (dNum ⟨56, by omega⟩) (s23Den ⟨56, by omega⟩) (s23Num ⟨56, by omega⟩) (rpDen ⟨56, by omega⟩) (rpNum ⟨56, by omega⟩) = true := by
  have h1 : dDen ⟨56, by omega⟩ = 502802079225862798862345856455921471946714558848241891761222271847134375 := rfl
  have h2 : dNum ⟨56, by omega⟩ = dNumAt 56 dNumRow28 := rfl
  have h3 : s23Den ⟨56, by omega⟩ = 491999262328503676541995200 := rfl
  have h4 : s23Num ⟨56, by omega⟩ = s23NumAt 56 s23D_28 s23U_28 s23L_28 := rfl
  have h5 : rpDen ⟨56, by omega⟩ = 4721504156469654347015614701659750400 := rfl
  have h6 : rpNum ⟨56, by omega⟩ = rpNumAt 56 rpMat28 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_56_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_66_raw : checkS23RpBlockB 34 ⟨66, by omega⟩ 131612391230244355276048024129213504723197325221622620509004979700559375 (dNumAt 66 dNumRow33) 880132013720989910258458080 (s23NumAt 66 s23D_33 s23U_33 s23L_33) 173040994953656384276094926192640 (rpNumAt 66 rpMat33) = true := by decide
lemma hS23Rp_66 : checkS23RpBlockB 34 ⟨66, by omega⟩ (dDen ⟨66, by omega⟩) (dNum ⟨66, by omega⟩) (s23Den ⟨66, by omega⟩) (s23Num ⟨66, by omega⟩) (rpDen ⟨66, by omega⟩) (rpNum ⟨66, by omega⟩) = true := by
  have h1 : dDen ⟨66, by omega⟩ = 131612391230244355276048024129213504723197325221622620509004979700559375 := rfl
  have h2 : dNum ⟨66, by omega⟩ = dNumAt 66 dNumRow33 := rfl
  have h3 : s23Den ⟨66, by omega⟩ = 880132013720989910258458080 := rfl
  have h4 : s23Num ⟨66, by omega⟩ = s23NumAt 66 s23D_33 s23U_33 s23L_33 := rfl
  have h5 : rpDen ⟨66, by omega⟩ = 173040994953656384276094926192640 := rfl
  have h6 : rpNum ⟨66, by omega⟩ = rpNumAt 66 rpMat33 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_66_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_76_raw : checkS23RpBlockB 34 ⟨76, by omega⟩ 282973568112984850388517780721184256918280733296237140548071706618292159375 (dNumAt 76 dNumRow38) 60716439449716462972560 (s23NumAt 76 s23D_38 s23U_38 s23L_38) 1865209019895289742517043200 (rpNumAt 76 rpMat38) = true := by decide
lemma hS23Rp_76 : checkS23RpBlockB 34 ⟨76, by omega⟩ (dDen ⟨76, by omega⟩) (dNum ⟨76, by omega⟩) (s23Den ⟨76, by omega⟩) (s23Num ⟨76, by omega⟩) (rpDen ⟨76, by omega⟩) (rpNum ⟨76, by omega⟩) = true := by
  have h1 : dDen ⟨76, by omega⟩ = 282973568112984850388517780721184256918280733296237140548071706618292159375 := rfl
  have h2 : dNum ⟨76, by omega⟩ = dNumAt 76 dNumRow38 := rfl
  have h3 : s23Den ⟨76, by omega⟩ = 60716439449716462972560 := rfl
  have h4 : s23Num ⟨76, by omega⟩ = s23NumAt 76 s23D_38 s23U_38 s23L_38 := rfl
  have h5 : rpDen ⟨76, by omega⟩ = 1865209019895289742517043200 := rfl
  have h6 : rpNum ⟨76, by omega⟩ = rpNumAt 76 rpMat38 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_76_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_86_raw : checkS23RpBlockB 34 ⟨86, by omega⟩ 295761519857639558598474496974820956157522074293231448655377509775 (dNumAt 86 dNumRow43) 605573250780738240 (s23NumAt 86 s23D_43 s23U_43 s23L_43) 9689172012491811840 (rpNumAt 86 rpMat43) = true := by decide
lemma hS23Rp_86 : checkS23RpBlockB 34 ⟨86, by omega⟩ (dDen ⟨86, by omega⟩) (dNum ⟨86, by omega⟩) (s23Den ⟨86, by omega⟩) (s23Num ⟨86, by omega⟩) (rpDen ⟨86, by omega⟩) (rpNum ⟨86, by omega⟩) = true := by
  have h1 : dDen ⟨86, by omega⟩ = 295761519857639558598474496974820956157522074293231448655377509775 := rfl
  have h2 : dNum ⟨86, by omega⟩ = dNumAt 86 dNumRow43 := rfl
  have h3 : s23Den ⟨86, by omega⟩ = 605573250780738240 := rfl
  have h4 : s23Num ⟨86, by omega⟩ = s23NumAt 86 s23D_43 s23U_43 s23L_43 := rfl
  have h5 : rpDen ⟨86, by omega⟩ = 9689172012491811840 := rfl
  have h6 : rpNum ⟨86, by omega⟩ = rpNumAt 86 rpMat43 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_86_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_96_raw : checkS23RpBlockB 34 ⟨96, by omega⟩ 143655271520103215015410475255777816051133250368911625 (dNumAt 96 dNumRow48) 4738240 (s23NumAt 96 s23D_48 s23U_48 s23L_48) 18952960 (rpNumAt 96 rpMat48) = true := by decide
lemma hS23Rp_96 : checkS23RpBlockB 34 ⟨96, by omega⟩ (dDen ⟨96, by omega⟩) (dNum ⟨96, by omega⟩) (s23Den ⟨96, by omega⟩) (s23Num ⟨96, by omega⟩) (rpDen ⟨96, by omega⟩) (rpNum ⟨96, by omega⟩) = true := by
  have h1 : dDen ⟨96, by omega⟩ = 143655271520103215015410475255777816051133250368911625 := rfl
  have h2 : dNum ⟨96, by omega⟩ = dNumAt 96 dNumRow48 := rfl
  have h3 : s23Den ⟨96, by omega⟩ = 4738240 := rfl
  have h4 : s23Num ⟨96, by omega⟩ = s23NumAt 96 s23D_48 s23U_48 s23L_48 := rfl
  have h5 : rpDen ⟨96, by omega⟩ = 18952960 := rfl
  have h6 : rpNum ⟨96, by omega⟩ = rpNumAt 96 rpMat48 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_96_raw

end PIQEC.Lower.N34
