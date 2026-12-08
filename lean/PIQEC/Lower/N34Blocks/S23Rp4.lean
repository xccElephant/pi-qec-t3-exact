import PIQEC.Lower.N34Blocks.DataS23Rp

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_8_raw : checkS23RpBlockB 34 ⟨8, by omega⟩ 34047949531854163539456614603783821224375 (dNumAt 8 dNumRow4) 126991414341792 (s23NumAt 8 s23D_4 s23U_4 s23L_4) 4063725258937344 (rpNumAt 8 rpMat4) = true := by decide
lemma hS23Rp_8 : checkS23RpBlockB 34 ⟨8, by omega⟩ (dDen ⟨8, by omega⟩) (dNum ⟨8, by omega⟩) (s23Den ⟨8, by omega⟩) (s23Num ⟨8, by omega⟩) (rpDen ⟨8, by omega⟩) (rpNum ⟨8, by omega⟩) = true := by
  have h1 : dDen ⟨8, by omega⟩ = 34047949531854163539456614603783821224375 := rfl
  have h2 : dNum ⟨8, by omega⟩ = dNumAt 8 dNumRow4 := rfl
  have h3 : s23Den ⟨8, by omega⟩ = 126991414341792 := rfl
  have h4 : s23Num ⟨8, by omega⟩ = s23NumAt 8 s23D_4 s23U_4 s23L_4 := rfl
  have h5 : rpDen ⟨8, by omega⟩ = 4063725258937344 := rfl
  have h6 : rpNum ⟨8, by omega⟩ = rpNumAt 8 rpMat4 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_18_raw : checkS23RpBlockB 34 ⟨18, by omega⟩ 9502760544415385454895384326701792420265350162503125 (dNumAt 18 dNumRow9) 826411867798932455040 (s23NumAt 18 s23D_9 s23U_9 s23L_9) 216638912672283349494005760 (rpNumAt 18 rpMat9) = true := by decide
lemma hS23Rp_18 : checkS23RpBlockB 34 ⟨18, by omega⟩ (dDen ⟨18, by omega⟩) (dNum ⟨18, by omega⟩) (s23Den ⟨18, by omega⟩) (s23Num ⟨18, by omega⟩) (rpDen ⟨18, by omega⟩) (rpNum ⟨18, by omega⟩) = true := by
  have h1 : dDen ⟨18, by omega⟩ = 9502760544415385454895384326701792420265350162503125 := rfl
  have h2 : dNum ⟨18, by omega⟩ = dNumAt 18 dNumRow9 := rfl
  have h3 : s23Den ⟨18, by omega⟩ = 826411867798932455040 := rfl
  have h4 : s23Num ⟨18, by omega⟩ = s23NumAt 18 s23D_9 s23U_9 s23L_9 := rfl
  have h5 : rpDen ⟨18, by omega⟩ = 216638912672283349494005760 := rfl
  have h6 : rpNum ⟨18, by omega⟩ = rpNumAt 18 rpMat9 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_28_raw : checkS23RpBlockB 34 ⟨28, by omega⟩ 591990394566225596884209355853219116334846881529223410873255015625 (dNumAt 28 dNumRow14) 33779053831509207643181760 (s23NumAt 28 s23D_14 s23U_14 s23L_14) 255859160289217453251337893122403928218009600 (rpNumAt 28 rpMat14) = true := by decide
lemma hS23Rp_28 : checkS23RpBlockB 34 ⟨28, by omega⟩ (dDen ⟨28, by omega⟩) (dNum ⟨28, by omega⟩) (s23Den ⟨28, by omega⟩) (s23Num ⟨28, by omega⟩) (rpDen ⟨28, by omega⟩) (rpNum ⟨28, by omega⟩) = true := by
  have h1 : dDen ⟨28, by omega⟩ = 591990394566225596884209355853219116334846881529223410873255015625 := rfl
  have h2 : dNum ⟨28, by omega⟩ = dNumAt 28 dNumRow14 := rfl
  have h3 : s23Den ⟨28, by omega⟩ = 33779053831509207643181760 := rfl
  have h4 : s23Num ⟨28, by omega⟩ = s23NumAt 28 s23D_14 s23U_14 s23L_14 := rfl
  have h5 : rpDen ⟨28, by omega⟩ = 255859160289217453251337893122403928218009600 := rfl
  have h6 : rpNum ⟨28, by omega⟩ = rpNumAt 28 rpMat14 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_38_raw : checkS23RpBlockB 34 ⟨38, by omega⟩ 1449761105321468526119582488869023478988669494422796479528303895958640625 (dNumAt 38 dNumRow19) 253478019951645094154435927040 (s23NumAt 38 s23D_19 s23U_19 s23L_19) 354061632367271529130058985731584953956061885235200 (rpNumAt 38 rpMat19) = true := by decide
lemma hS23Rp_38 : checkS23RpBlockB 34 ⟨38, by omega⟩ (dDen ⟨38, by omega⟩) (dNum ⟨38, by omega⟩) (s23Den ⟨38, by omega⟩) (s23Num ⟨38, by omega⟩) (rpDen ⟨38, by omega⟩) (rpNum ⟨38, by omega⟩) = true := by
  have h1 : dDen ⟨38, by omega⟩ = 1449761105321468526119582488869023478988669494422796479528303895958640625 := rfl
  have h2 : dNum ⟨38, by omega⟩ = dNumAt 38 dNumRow19 := rfl
  have h3 : s23Den ⟨38, by omega⟩ = 253478019951645094154435927040 := rfl
  have h4 : s23Num ⟨38, by omega⟩ = s23NumAt 38 s23D_19 s23U_19 s23L_19 := rfl
  have h5 : rpDen ⟨38, by omega⟩ = 354061632367271529130058985731584953956061885235200 := rfl
  have h6 : rpNum ⟨38, by omega⟩ = rpNumAt 38 rpMat19 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_38_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_48_raw : checkS23RpBlockB 34 ⟨48, by omega⟩ 341224744687228006663537655970204297742009231167848794975306489996875 (dNumAt 48 dNumRow24) 10561584164651878923101496960 (s23NumAt 48 s23D_24 s23U_24 s23L_24) 7257865372981007871947620533094947225600 (rpNumAt 48 rpMat24) = true := by decide
lemma hS23Rp_48 : checkS23RpBlockB 34 ⟨48, by omega⟩ (dDen ⟨48, by omega⟩) (dNum ⟨48, by omega⟩) (s23Den ⟨48, by omega⟩) (s23Num ⟨48, by omega⟩) (rpDen ⟨48, by omega⟩) (rpNum ⟨48, by omega⟩) = true := by
  have h1 : dDen ⟨48, by omega⟩ = 341224744687228006663537655970204297742009231167848794975306489996875 := rfl
  have h2 : dNum ⟨48, by omega⟩ = dNumAt 48 dNumRow24 := rfl
  have h3 : s23Den ⟨48, by omega⟩ = 10561584164651878923101496960 := rfl
  have h4 : s23Num ⟨48, by omega⟩ = s23NumAt 48 s23D_24 s23U_24 s23L_24 := rfl
  have h5 : rpDen ⟨48, by omega⟩ = 7257865372981007871947620533094947225600 := rfl
  have h6 : rpNum ⟨48, by omega⟩ = rpNumAt 48 rpMat24 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_48_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_58_raw : checkS23RpBlockB 34 ⟨58, by omega⟩ 34693343466584533121501864095458581564323304560528690531524336757452271875 (dNumAt 58 dNumRow29) 12673900997582254707721796352 (s23NumAt 58 s23D_29 s23U_29 s23L_29) 28506081344685538120106773761270743040 (rpNumAt 58 rpMat29) = true := by decide
lemma hS23Rp_58 : checkS23RpBlockB 34 ⟨58, by omega⟩ (dDen ⟨58, by omega⟩) (dNum ⟨58, by omega⟩) (s23Den ⟨58, by omega⟩) (s23Num ⟨58, by omega⟩) (rpDen ⟨58, by omega⟩) (rpNum ⟨58, by omega⟩) = true := by
  have h1 : dDen ⟨58, by omega⟩ = 34693343466584533121501864095458581564323304560528690531524336757452271875 := rfl
  have h2 : dNum ⟨58, by omega⟩ = dNumAt 58 dNumRow29 := rfl
  have h3 : s23Den ⟨58, by omega⟩ = 12673900997582254707721796352 := rfl
  have h4 : s23Num ⟨58, by omega⟩ = s23NumAt 58 s23D_29 s23U_29 s23L_29 := rfl
  have h5 : rpDen ⟨58, by omega⟩ = 28506081344685538120106773761270743040 := rfl
  have h6 : rpNum ⟨58, by omega⟩ = rpNumAt 58 rpMat29 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_58_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_68_raw : checkS23RpBlockB 34 ⟨68, by omega⟩ 8777534092047835078794895147694469891924006228242062460100562876952690625 (dNumAt 68 dNumRow34) 56579915167777922802329448 (s23NumAt 68 s23D_34 s23U_34 s23L_34) 630363624474033971291488659701760 (rpNumAt 68 rpMat34) = true := by decide
lemma hS23Rp_68 : checkS23RpBlockB 34 ⟨68, by omega⟩ (dDen ⟨68, by omega⟩) (dNum ⟨68, by omega⟩) (s23Den ⟨68, by omega⟩) (s23Num ⟨68, by omega⟩) (rpDen ⟨68, by omega⟩) (rpNum ⟨68, by omega⟩) = true := by
  have h1 : dDen ⟨68, by omega⟩ = 8777534092047835078794895147694469891924006228242062460100562876952690625 := rfl
  have h2 : dNum ⟨68, by omega⟩ = dNumAt 68 dNumRow34 := rfl
  have h3 : s23Den ⟨68, by omega⟩ = 56579915167777922802329448 := rfl
  have h4 : s23Num ⟨68, by omega⟩ = s23NumAt 68 s23D_34 s23U_34 s23L_34 := rfl
  have h5 : rpDen ⟨68, by omega⟩ = 630363624474033971291488659701760 := rfl
  have h6 : rpNum ⟨68, by omega⟩ = rpNumAt 68 rpMat34 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_68_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_78_raw : checkS23RpBlockB 34 ⟨78, by omega⟩ 345856583249203706030410620881447425122343118473178727336532085866801528125 (dNumAt 78 dNumRow39) 5397016839974796708672 (s23NumAt 78 s23D_39 s23U_39 s23L_39) 455939982641070825948610560 (rpNumAt 78 rpMat39) = true := by decide
lemma hS23Rp_78 : checkS23RpBlockB 34 ⟨78, by omega⟩ (dDen ⟨78, by omega⟩) (dNum ⟨78, by omega⟩) (s23Den ⟨78, by omega⟩) (s23Num ⟨78, by omega⟩) (rpDen ⟨78, by omega⟩) (rpNum ⟨78, by omega⟩) = true := by
  have h1 : dDen ⟨78, by omega⟩ = 345856583249203706030410620881447425122343118473178727336532085866801528125 := rfl
  have h2 : dNum ⟨78, by omega⟩ = dNumAt 78 dNumRow39 := rfl
  have h3 : s23Den ⟨78, by omega⟩ = 5397016839974796708672 := rfl
  have h4 : s23Num ⟨78, by omega⟩ = s23NumAt 78 s23D_39 s23U_39 s23L_39 := rfl
  have h5 : rpDen ⟨78, by omega⟩ = 455939982641070825948610560 := rfl
  have h6 : rpNum ⟨78, by omega⟩ = rpNumAt 78 rpMat39 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_78_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_88_raw : checkS23RpBlockB 34 ⟨88, by omega⟩ 353359044035411659018488048954385849650564007518795040209531075 (dNumAt 88 dNumRow44) 325577016548784 (s23NumAt 88 s23D_44 s23U_44 s23L_44) 31255393588683264 (rpNumAt 88 rpMat44) = true := by decide
lemma hS23Rp_88 : checkS23RpBlockB 34 ⟨88, by omega⟩ (dDen ⟨88, by omega⟩) (dNum ⟨88, by omega⟩) (s23Den ⟨88, by omega⟩) (s23Num ⟨88, by omega⟩) (rpDen ⟨88, by omega⟩) (rpNum ⟨88, by omega⟩) = true := by
  have h1 : dDen ⟨88, by omega⟩ = 353359044035411659018488048954385849650564007518795040209531075 := rfl
  have h2 : dNum ⟨88, by omega⟩ = dNumAt 88 dNumRow44 := rfl
  have h3 : s23Den ⟨88, by omega⟩ = 325577016548784 := rfl
  have h4 : s23Num ⟨88, by omega⟩ = s23NumAt 88 s23D_44 s23U_44 s23L_44 := rfl
  have h5 : rpDen ⟨88, by omega⟩ = 31255393588683264 := rfl
  have h6 : rpNum ⟨88, by omega⟩ = rpNumAt 88 rpMat44 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_88_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_98_raw : checkS23RpBlockB 34 ⟨98, by omega⟩ 36831001536654155049720239540577496992186701806121726625 (dNumAt 98 dNumRow49) 150348 (s23NumAt 98 s23D_49 s23U_49 s23L_49) 300696 (rpNumAt 98 rpMat49) = true := by decide
lemma hS23Rp_98 : checkS23RpBlockB 34 ⟨98, by omega⟩ (dDen ⟨98, by omega⟩) (dNum ⟨98, by omega⟩) (s23Den ⟨98, by omega⟩) (s23Num ⟨98, by omega⟩) (rpDen ⟨98, by omega⟩) (rpNum ⟨98, by omega⟩) = true := by
  have h1 : dDen ⟨98, by omega⟩ = 36831001536654155049720239540577496992186701806121726625 := rfl
  have h2 : dNum ⟨98, by omega⟩ = dNumAt 98 dNumRow49 := rfl
  have h3 : s23Den ⟨98, by omega⟩ = 150348 := rfl
  have h4 : s23Num ⟨98, by omega⟩ = s23NumAt 98 s23D_49 s23U_49 s23L_49 := rfl
  have h5 : rpDen ⟨98, by omega⟩ = 300696 := rfl
  have h6 : rpNum ⟨98, by omega⟩ = rpNumAt 98 rpMat49 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_98_raw

end PIQEC.Lower.N34
