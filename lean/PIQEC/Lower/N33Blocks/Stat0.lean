import PIQEC.Lower.N33Blocks.DataS23Rp
import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

def czMult_1 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (20115452181347211529461646303907461773794173502908118644851034679118020204298240000000000000000000, 80770439331456826739313766605070442486675473154094347059200, 4713961279647769324881560761008128, 323922572828855983144960, 647845145657711966289920, 589211727545)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private lemma hStat_1_raw : checkStatBlockB 33 ⟨1, by omega⟩ y0Num roundDen 2490447290846052713781375 mzaDen DW DU 4 74255106208552800261704196230575499425108605842019581952000000000000000000 czMult_1.1 czMult_1.2.1 czMult_1.2.2.1 czMult_1.2.2.2.1 czMult_1.2.2.2.2.1 czMult_1.2.2.2.2.2 (dNumAt 1 dNumRow0) mzaNum (rpNumAt 1 rpMat0) (fun a b => wNum a b ⟨1, by omega⟩) (fun a b => uNum a b ⟨1, by omega⟩) (matAt 1 sjMat0) = true := by decide
lemma hStat_1 : checkStatBlockB 33 ⟨1, by omega⟩ y0Num roundDen (dDen ⟨1, by omega⟩) mzaDen DW DU (rpDen ⟨1, by omega⟩) (sjDen ⟨1, by omega⟩) czMult_1.1 czMult_1.2.1 czMult_1.2.2.1 czMult_1.2.2.2.1 czMult_1.2.2.2.2.1 czMult_1.2.2.2.2.2 (dNum ⟨1, by omega⟩) mzaNum (rpNum ⟨1, by omega⟩) (fun a b => wNum a b ⟨1, by omega⟩) (fun a b => uNum a b ⟨1, by omega⟩) (sjNum ⟨1, by omega⟩) = true := by
  have h1 : dDen ⟨1, by omega⟩ = 2490447290846052713781375 := rfl
  have h2 : dNum ⟨1, by omega⟩ = dNumAt 1 dNumRow0 := rfl
  have h3 : rpDen ⟨1, by omega⟩ = 4 := rfl
  have h4 : rpNum ⟨1, by omega⟩ = rpNumAt 1 rpMat0 := rfl
  have h5 : sjDen ⟨1, by omega⟩ = 74255106208552800261704196230575499425108605842019581952000000000000000000 := rfl
  have h6 : sjNum ⟨1, by omega⟩ = matAt 1 sjMat0 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hStat_1_raw
def czMult_21 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (7454883312982441304857048910980656559205379174917041017507509413083291685367319791397029318445395859210240000000000000000000000, 6213110717804371287639520508082341729744267165699565158400, 362612406126751486529350827769856, 453792644423879560800, 240094526447622611566459316478411864595257800785920000, 218364699728792958527682746060610829404375)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private lemma hStat_21_raw : checkStatBlockB 33 ⟨21, by omega⟩ y0Num roundDen 11998632652110367575842907327803174958882102425772328125 mzaDen DW DU 1058168436169514574936481254604800 3378460293961831201419334224413562710133860020146665421179244763356441006352299110534720542672208324478640576266240000000000000000000000 czMult_21.1 czMult_21.2.1 czMult_21.2.2.1 czMult_21.2.2.2.1 czMult_21.2.2.2.2.1 czMult_21.2.2.2.2.2 (dNumAt 21 dNumRow10) mzaNum (rpNumAt 21 rpMat10) (fun a b => wNum a b ⟨21, by omega⟩) (fun a b => uNum a b ⟨21, by omega⟩) (matAt 21 sjMat10) = true := by decide
lemma hStat_21 : checkStatBlockB 33 ⟨21, by omega⟩ y0Num roundDen (dDen ⟨21, by omega⟩) mzaDen DW DU (rpDen ⟨21, by omega⟩) (sjDen ⟨21, by omega⟩) czMult_21.1 czMult_21.2.1 czMult_21.2.2.1 czMult_21.2.2.2.1 czMult_21.2.2.2.2.1 czMult_21.2.2.2.2.2 (dNum ⟨21, by omega⟩) mzaNum (rpNum ⟨21, by omega⟩) (fun a b => wNum a b ⟨21, by omega⟩) (fun a b => uNum a b ⟨21, by omega⟩) (sjNum ⟨21, by omega⟩) = true := by
  have h1 : dDen ⟨21, by omega⟩ = 11998632652110367575842907327803174958882102425772328125 := rfl
  have h2 : dNum ⟨21, by omega⟩ = dNumAt 21 dNumRow10 := rfl
  have h3 : rpDen ⟨21, by omega⟩ = 1058168436169514574936481254604800 := rfl
  have h4 : rpNum ⟨21, by omega⟩ = rpNumAt 21 rpMat10 := rfl
  have h5 : sjDen ⟨21, by omega⟩ = 3378460293961831201419334224413562710133860020146665421179244763356441006352299110534720542672208324478640576266240000000000000000000000 := rfl
  have h6 : sjNum ⟨21, by omega⟩ = matAt 21 sjMat10 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hStat_21_raw
def czMult_41 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (242779833594380784947601089320877535065618790081091489602661469373752898083201285046886407728023494690078263230228070400000000000000000000000, 10699559176004500649220717259241232594085565823294269030400, 624452560645437918362085764366336, 4696903143683345519925, 7819050511007343288100031020012259762608354849613740468548403200000, 7111385012656085826256486161594020598029924121523200000)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private lemma hStat_41_raw : checkStatBlockB 33 ⟨41, by omega⟩ y0Num roundDen 226906388946241818833361646771506690993962023868066484242830453359375 mzaDen DW DU 3329449329404560449360358481015897271042048000 15286482562457712936702048954449114509429703610951114555122890458987568231104869935548922998873972060849465293153322196606648320000000000000000000000 czMult_41.1 czMult_41.2.1 czMult_41.2.2.1 czMult_41.2.2.2.1 czMult_41.2.2.2.2.1 czMult_41.2.2.2.2.2 (dNumAt 41 dNumRow20) mzaNum (rpNumAt 41 rpMat20) (fun a b => wNum a b ⟨41, by omega⟩) (fun a b => uNum a b ⟨41, by omega⟩) (matAt 41 sjMat20) = true := by decide
lemma hStat_41 : checkStatBlockB 33 ⟨41, by omega⟩ y0Num roundDen (dDen ⟨41, by omega⟩) mzaDen DW DU (rpDen ⟨41, by omega⟩) (sjDen ⟨41, by omega⟩) czMult_41.1 czMult_41.2.1 czMult_41.2.2.1 czMult_41.2.2.2.1 czMult_41.2.2.2.2.1 czMult_41.2.2.2.2.2 (dNum ⟨41, by omega⟩) mzaNum (rpNum ⟨41, by omega⟩) (fun a b => wNum a b ⟨41, by omega⟩) (fun a b => uNum a b ⟨41, by omega⟩) (sjNum ⟨41, by omega⟩) = true := by
  have h1 : dDen ⟨41, by omega⟩ = 226906388946241818833361646771506690993962023868066484242830453359375 := rfl
  have h2 : dNum ⟨41, by omega⟩ = dNumAt 41 dNumRow20 := rfl
  have h3 : rpDen ⟨41, by omega⟩ = 3329449329404560449360358481015897271042048000 := rfl
  have h4 : rpNum ⟨41, by omega⟩ = rpNumAt 41 rpMat20 := rfl
  have h5 : sjDen ⟨41, by omega⟩ = 15286482562457712936702048954449114509429703610951114555122890458987568231104869935548922998873972060849465293153322196606648320000000000000000000000 := rfl
  have h6 : sjNum ⟨41, by omega⟩ = matAt 41 sjMat20 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hStat_41_raw
def czMult_61 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (1707179988638023018009233841070176411340451551772157482143537933780581880226289125318796489457715080932618477240320000000000000000000000, 226477983739745430146839923237336704637629733273600, 13217811551831768405377024, 23394034576256811631529164800, 54982023691652288053259151810818212026595123397701203394560000, 50005859240311372607956538386877775361968018294375)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private lemma hStat_61_raw : checkStatBlockB 33 ⟨61, by omega⟩ y0Num roundDen 75379511970567932306098355844550442823841661721069600129685463108484375 mzaDen DW DU 4700516579338128647499892024934400 1050979688082306705743390481238730629655422294956619526222492224954666202694977689565501400099450693261012762624000000000000000000000 czMult_61.1 czMult_61.2.1 czMult_61.2.2.1 czMult_61.2.2.2.1 czMult_61.2.2.2.2.1 czMult_61.2.2.2.2.2 (dNumAt 61 dNumRow30) mzaNum (rpNumAt 61 rpMat30) (fun a b => wNum a b ⟨61, by omega⟩) (fun a b => uNum a b ⟨61, by omega⟩) (matAt 61 sjMat30) = true := by decide
lemma hStat_61 : checkStatBlockB 33 ⟨61, by omega⟩ y0Num roundDen (dDen ⟨61, by omega⟩) mzaDen DW DU (rpDen ⟨61, by omega⟩) (sjDen ⟨61, by omega⟩) czMult_61.1 czMult_61.2.1 czMult_61.2.2.1 czMult_61.2.2.2.1 czMult_61.2.2.2.2.1 czMult_61.2.2.2.2.2 (dNum ⟨61, by omega⟩) mzaNum (rpNum ⟨61, by omega⟩) (fun a b => wNum a b ⟨61, by omega⟩) (fun a b => uNum a b ⟨61, by omega⟩) (sjNum ⟨61, by omega⟩) = true := by
  have h1 : dDen ⟨61, by omega⟩ = 75379511970567932306098355844550442823841661721069600129685463108484375 := rfl
  have h2 : dNum ⟨61, by omega⟩ = dNumAt 61 dNumRow30 := rfl
  have h3 : rpDen ⟨61, by omega⟩ = 4700516579338128647499892024934400 := rfl
  have h4 : rpNum ⟨61, by omega⟩ = rpNumAt 61 rpMat30 := rfl
  have h5 : sjDen ⟨61, by omega⟩ = 1050979688082306705743390481238730629655422294956619526222492224954666202694977689565501400099450693261012762624000000000000000000000 := rfl
  have h6 : sjNum ⟨61, by omega⟩ = matAt 61 sjMat30 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hStat_61_raw
def czMult_81 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (121486032866177222933189944488417284919516765543549250102092894158667379625796752783442499249666639653765120000000000000000000000, 16218607472360272444521229104176406762326537011200, 946557778654258222071808, 1973861886202685650667557444858675200, 3912620802556328032015915986198928865236133829672960000, 3558507889971522701685822527177996439819375)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private lemma hStat_81_raw : checkStatBlockB 33 ⟨81, by omega⟩ y0Num roundDen 74905341332918714274571091122720664563165855327981460975609203125 mzaDen DW DU 3964432192450329600 1899130664891328127630047337089805625765511452730418924470028461976490381667975467077140480000000000000000000 czMult_81.1 czMult_81.2.1 czMult_81.2.2.1 czMult_81.2.2.2.1 czMult_81.2.2.2.2.1 czMult_81.2.2.2.2.2 (dNumAt 81 dNumRow40) mzaNum (rpNumAt 81 rpMat40) (fun a b => wNum a b ⟨81, by omega⟩) (fun a b => uNum a b ⟨81, by omega⟩) (matAt 81 sjMat40) = true := by decide
lemma hStat_81 : checkStatBlockB 33 ⟨81, by omega⟩ y0Num roundDen (dDen ⟨81, by omega⟩) mzaDen DW DU (rpDen ⟨81, by omega⟩) (sjDen ⟨81, by omega⟩) czMult_81.1 czMult_81.2.1 czMult_81.2.2.1 czMult_81.2.2.2.1 czMult_81.2.2.2.2.1 czMult_81.2.2.2.2.2 (dNum ⟨81, by omega⟩) mzaNum (rpNum ⟨81, by omega⟩) (fun a b => wNum a b ⟨81, by omega⟩) (fun a b => uNum a b ⟨81, by omega⟩) (sjNum ⟨81, by omega⟩) = true := by
  have h1 : dDen ⟨81, by omega⟩ = 74905341332918714274571091122720664563165855327981460975609203125 := rfl
  have h2 : dNum ⟨81, by omega⟩ = dNumAt 81 dNumRow40 := rfl
  have h3 : rpDen ⟨81, by omega⟩ = 3964432192450329600 := rfl
  have h4 : rpNum ⟨81, by omega⟩ = rpNumAt 81 rpMat40 := rfl
  have h5 : sjDen ⟨81, by omega⟩ = 1899130664891328127630047337089805625765511452730418924470028461976490381667975467077140480000000000000000000 := rfl
  have h6 : sjNum ⟨81, by omega⟩ = matAt 81 sjMat40 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hStat_81_raw

end PIQEC.Lower.N33
