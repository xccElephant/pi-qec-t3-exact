import PIQEC.Lower.N33Blocks.DataS23Rp

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_7_raw : checkS23RpBlockB 33 ⟨7, by omega⟩ 81415469947044867382727438076957965625 (dNumAt 7 dNumRow3) 50610319760 (s23NumAt 7 s23D_3 s23U_3 s23L_3) 2429295348480 (rpNumAt 7 rpMat3) = true := by decide
lemma hS23Rp_7 : checkS23RpBlockB 33 ⟨7, by omega⟩ (dDen ⟨7, by omega⟩) (dNum ⟨7, by omega⟩) (s23Den ⟨7, by omega⟩) (s23Num ⟨7, by omega⟩) (rpDen ⟨7, by omega⟩) (rpNum ⟨7, by omega⟩) = true := by
  have h1 : dDen ⟨7, by omega⟩ = 81415469947044867382727438076957965625 := rfl
  have h2 : dNum ⟨7, by omega⟩ = dNumAt 7 dNumRow3 := rfl
  have h3 : s23Den ⟨7, by omega⟩ = 50610319760 := rfl
  have h4 : s23Num ⟨7, by omega⟩ = s23NumAt 7 s23D_3 s23U_3 s23L_3 := rfl
  have h5 : rpDen ⟨7, by omega⟩ = 2429295348480 := rfl
  have h6 : rpNum ⟨7, by omega⟩ = rpNumAt 7 rpMat3 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_17_raw : checkS23RpBlockB 33 ⟨17, by omega⟩ 31720512165172638934077019115909847853418942015625 (dNumAt 17 dNumRow8) 60765578514627386400 (s23NumAt 17 s23D_8 s23U_8 s23L_8) 95575990884830889482649600 (rpNumAt 17 rpMat8) = true := by decide
lemma hS23Rp_17 : checkS23RpBlockB 33 ⟨17, by omega⟩ (dDen ⟨17, by omega⟩) (dNum ⟨17, by omega⟩) (s23Den ⟨17, by omega⟩) (s23Num ⟨17, by omega⟩) (rpDen ⟨17, by omega⟩) (rpNum ⟨17, by omega⟩) = true := by
  have h1 : dDen ⟨17, by omega⟩ = 31720512165172638934077019115909847853418942015625 := rfl
  have h2 : dNum ⟨17, by omega⟩ = dNumAt 17 dNumRow8 := rfl
  have h3 : s23Den ⟨17, by omega⟩ = 60765578514627386400 := rfl
  have h4 : s23Num ⟨17, by omega⟩ = s23NumAt 17 s23D_8 s23U_8 s23L_8 := rfl
  have h5 : rpDen ⟨17, by omega⟩ = 95575990884830889482649600 := rfl
  have h6 : rpNum ⟨17, by omega⟩ = rpNumAt 17 rpMat8 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_27_raw : checkS23RpBlockB 33 ⟨27, by omega⟩ 12246045117321679221327004748262379455708874116307386948415546875 (dNumAt 27 dNumRow13) 5537549808444132400521600 (s23NumAt 27 s23D_13 s23U_13 s23L_13) 1394642144199423003378194253495070592335872000 (rpNumAt 27 rpMat13) = true := by decide
lemma hS23Rp_27 : checkS23RpBlockB 33 ⟨27, by omega⟩ (dDen ⟨27, by omega⟩) (dNum ⟨27, by omega⟩) (s23Den ⟨27, by omega⟩) (s23Num ⟨27, by omega⟩) (rpDen ⟨27, by omega⟩) (rpNum ⟨27, by omega⟩) = true := by
  have h1 : dDen ⟨27, by omega⟩ = 12246045117321679221327004748262379455708874116307386948415546875 := rfl
  have h2 : dNum ⟨27, by omega⟩ = dNumAt 27 dNumRow13 := rfl
  have h3 : s23Den ⟨27, by omega⟩ = 5537549808444132400521600 := rfl
  have h4 : s23Num ⟨27, by omega⟩ = s23NumAt 27 s23D_13 s23U_13 s23L_13 := rfl
  have h5 : rpDen ⟨27, by omega⟩ = 1394642144199423003378194253495070592335872000 := rfl
  have h6 : rpNum ⟨27, by omega⟩ = rpNumAt 27 rpMat13 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_37_raw : checkS23RpBlockB 33 ⟨37, by omega⟩ 2718970610581179353375665304114908815243767162375250500543588077265625 (dNumAt 37 dNumRow18) 1576355845470429690015148800 (s23NumAt 37 s23D_18 s23U_18 s23L_18) 228995085610673128293072975846298726439244005376000 (rpNumAt 37 rpMat18) = true := by decide
lemma hS23Rp_37 : checkS23RpBlockB 33 ⟨37, by omega⟩ (dDen ⟨37, by omega⟩) (dNum ⟨37, by omega⟩) (s23Den ⟨37, by omega⟩) (s23Num ⟨37, by omega⟩) (rpDen ⟨37, by omega⟩) (rpNum ⟨37, by omega⟩) = true := by
  have h1 : dDen ⟨37, by omega⟩ = 2718970610581179353375665304114908815243767162375250500543588077265625 := rfl
  have h2 : dNum ⟨37, by omega⟩ = dNumAt 37 dNumRow18 := rfl
  have h3 : s23Den ⟨37, by omega⟩ = 1576355845470429690015148800 := rfl
  have h4 : s23Num ⟨37, by omega⟩ = s23NumAt 37 s23D_18 s23U_18 s23L_18 := rfl
  have h5 : rpDen ⟨37, by omega⟩ = 228995085610673128293072975846298726439244005376000 := rfl
  have h6 : rpNum ⟨37, by omega⟩ = rpNumAt 37 rpMat18 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_37_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_47_raw : checkS23RpBlockB 33 ⟨47, by omega⟩ 1100966581848606606223442393055751355752312488623217139187226822421875 (dNumAt 47 dNumRow23) 4729067536411289070045446400 (s23NumAt 47 s23D_23 s23U_23 s23L_23) 2843566657324648606546642373040930816000 (rpNumAt 47 rpMat23) = true := by decide
lemma hS23Rp_47 : checkS23RpBlockB 33 ⟨47, by omega⟩ (dDen ⟨47, by omega⟩) (dNum ⟨47, by omega⟩) (s23Den ⟨47, by omega⟩) (s23Num ⟨47, by omega⟩) (rpDen ⟨47, by omega⟩) (rpNum ⟨47, by omega⟩) = true := by
  have h1 : dDen ⟨47, by omega⟩ = 1100966581848606606223442393055751355752312488623217139187226822421875 := rfl
  have h2 : dNum ⟨47, by omega⟩ = dNumAt 47 dNumRow23 := rfl
  have h3 : s23Den ⟨47, by omega⟩ = 4729067536411289070045446400 := rfl
  have h4 : s23Num ⟨47, by omega⟩ = s23NumAt 47 s23D_23 s23U_23 s23L_23 := rfl
  have h5 : rpDen ⟨47, by omega⟩ = 2843566657324648606546642373040930816000 := rfl
  have h6 : rpNum ⟨47, by omega⟩ = rpNumAt 47 rpMat23 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_47_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_57_raw : checkS23RpBlockB 33 ⟨57, by omega⟩ 4213761538727399942576926724229527859717856866395195038305398558859375 (dNumAt 57 dNumRow28) 25701454002235266685029600 (s23NumAt 57 s23D_28 s23U_28 s23L_28) 2102094370884132065962684632268800 (rpNumAt 57 rpMat28) = true := by decide
lemma hS23Rp_57 : checkS23RpBlockB 33 ⟨57, by omega⟩ (dDen ⟨57, by omega⟩) (dNum ⟨57, by omega⟩) (s23Den ⟨57, by omega⟩) (s23Num ⟨57, by omega⟩) (rpDen ⟨57, by omega⟩) (rpNum ⟨57, by omega⟩) = true := by
  have h1 : dDen ⟨57, by omega⟩ = 4213761538727399942576926724229527859717856866395195038305398558859375 := rfl
  have h2 : dNum ⟨57, by omega⟩ = dNumAt 57 dNumRow28 := rfl
  have h3 : s23Den ⟨57, by omega⟩ = 25701454002235266685029600 := rfl
  have h4 : s23Num ⟨57, by omega⟩ = s23NumAt 57 s23D_28 s23U_28 s23L_28 := rfl
  have h5 : rpDen ⟨57, by omega⟩ = 2102094370884132065962684632268800 := rfl
  have h6 : rpNum ⟨57, by omega⟩ = rpNumAt 57 rpMat28 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_57_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_67_raw : checkS23RpBlockB 33 ⟨67, by omega⟩ 68752741687441081114353445440633920377789647503832712206196631186859375 (dNumAt 67 dNumRow33) 32840746780633951875315600 (s23NumAt 67 s23D_33 s23U_33 s23L_33) 2421282578642580003863268556800 (rpNumAt 67 rpMat33) = true := by decide
lemma hS23Rp_67 : checkS23RpBlockB 33 ⟨67, by omega⟩ (dDen ⟨67, by omega⟩) (dNum ⟨67, by omega⟩) (s23Den ⟨67, by omega⟩) (s23Num ⟨67, by omega⟩) (rpDen ⟨67, by omega⟩) (rpNum ⟨67, by omega⟩) = true := by
  have h1 : dDen ⟨67, by omega⟩ = 68752741687441081114353445440633920377789647503832712206196631186859375 := rfl
  have h2 : dNum ⟨67, by omega⟩ = dNumAt 67 dNumRow33 := rfl
  have h3 : s23Den ⟨67, by omega⟩ = 32840746780633951875315600 := rfl
  have h4 : s23Num ⟨67, by omega⟩ = s23NumAt 67 s23D_33 s23U_33 s23L_33 := rfl
  have h5 : rpDen ⟨67, by omega⟩ = 2421282578642580003863268556800 := rfl
  have h6 : rpNum ⟨67, by omega⟩ = rpNumAt 67 rpMat33 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_67_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_77_raw : checkS23RpBlockB 33 ⟨77, by omega⟩ 4554739902316115531568182013364101296606801384633609227434575318702390625 (dNumAt 77 dNumRow38) 4531077570874362908400 (s23NumAt 77 s23D_38 s23U_38 s23L_38) 12759514439582205950054400 (rpNumAt 77 rpMat38) = true := by decide
lemma hS23Rp_77 : checkS23RpBlockB 33 ⟨77, by omega⟩ (dDen ⟨77, by omega⟩) (dNum ⟨77, by omega⟩) (s23Den ⟨77, by omega⟩) (s23Num ⟨77, by omega⟩) (rpDen ⟨77, by omega⟩) (rpNum ⟨77, by omega⟩) = true := by
  have h1 : dDen ⟨77, by omega⟩ = 4554739902316115531568182013364101296606801384633609227434575318702390625 := rfl
  have h2 : dNum ⟨77, by omega⟩ = dNumAt 77 dNumRow38 := rfl
  have h3 : s23Den ⟨77, by omega⟩ = 4531077570874362908400 := rfl
  have h4 : s23Num ⟨77, by omega⟩ = s23NumAt 77 s23D_38 s23U_38 s23L_38 := rfl
  have h5 : rpDen ⟨77, by omega⟩ = 12759514439582205950054400 := rfl
  have h6 : rpNum ⟨77, by omega⟩ = rpNumAt 77 rpMat38 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_77_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_87_raw : checkS23RpBlockB 33 ⟨87, by omega⟩ 336606288655330684842018905281394773372135160805875872368166125 (dNumAt 87 dNumRow43) 44305915333680 (s23NumAt 87 s23D_43 s23U_43 s23L_43) 2126683936016640 (rpNumAt 87 rpMat43) = true := by decide
lemma hS23Rp_87 : checkS23RpBlockB 33 ⟨87, by omega⟩ (dDen ⟨87, by omega⟩) (dNum ⟨87, by omega⟩) (s23Den ⟨87, by omega⟩) (s23Num ⟨87, by omega⟩) (rpDen ⟨87, by omega⟩) (rpNum ⟨87, by omega⟩) = true := by
  have h1 : dDen ⟨87, by omega⟩ = 336606288655330684842018905281394773372135160805875872368166125 := rfl
  have h2 : dNum ⟨87, by omega⟩ = dNumAt 87 dNumRow43 := rfl
  have h3 : s23Den ⟨87, by omega⟩ = 44305915333680 := rfl
  have h4 : s23Num ⟨87, by omega⟩ = s23NumAt 87 s23D_43 s23U_43 s23L_43 := rfl
  have h5 : rpDen ⟨87, by omega⟩ = 2126683936016640 := rfl
  have h6 : rpNum ⟨87, by omega⟩ = rpNumAt 87 rpMat43 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_87_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hS23Rp_97_raw : checkS23RpBlockB 33 ⟨97, by omega⟩ 388073942108741041440968394018444832987460661495 (dNumAt 97 dNumRow48) 4 (s23NumAt 97 s23D_48 s23U_48 s23L_48) 4 (rpNumAt 97 rpMat48) = true := by decide
lemma hS23Rp_97 : checkS23RpBlockB 33 ⟨97, by omega⟩ (dDen ⟨97, by omega⟩) (dNum ⟨97, by omega⟩) (s23Den ⟨97, by omega⟩) (s23Num ⟨97, by omega⟩) (rpDen ⟨97, by omega⟩) (rpNum ⟨97, by omega⟩) = true := by
  have h1 : dDen ⟨97, by omega⟩ = 388073942108741041440968394018444832987460661495 := rfl
  have h2 : dNum ⟨97, by omega⟩ = dNumAt 97 dNumRow48 := rfl
  have h3 : s23Den ⟨97, by omega⟩ = 4 := rfl
  have h4 : s23Num ⟨97, by omega⟩ = s23NumAt 97 s23D_48 s23U_48 s23L_48 := rfl
  have h5 : rpDen ⟨97, by omega⟩ = 4 := rfl
  have h6 : rpNum ⟨97, by omega⟩ = rpNumAt 97 rpMat48 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hS23Rp_97_raw

end PIQEC.Lower.N33
