import PIQEC.Lower.N33Blocks.DataS23Rp
import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

def czMult_3 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (209100125425104263848753813329118065138590433562729893313226505489431820023680204800000000000000000000, 6213110717804371287639520508082341729744267165699565158400, 362612406126751486529350827769856, 20245160801803498946560, 6734350289111915889583718400, 6124855907830275)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private lemma hStat_3_raw : checkStatBlockB 33 ⟨3, by omega⟩ y0Num roundDen 336546594648481333476846110625 mzaDen DW DU 665280 5589306592896199644402914513325085208566958944186628526424719360000000000000000 czMult_3.1 czMult_3.2.1 czMult_3.2.2.1 czMult_3.2.2.2.1 czMult_3.2.2.2.2.1 czMult_3.2.2.2.2.2 (dNumAt 3 dNumRow1) mzaNum (rpNumAt 3 rpMat1) (fun a b => wNum a b ⟨3, by omega⟩) (fun a b => uNum a b ⟨3, by omega⟩) (matAt 3 sjMat1) = true := by decide
lemma hStat_3 : checkStatBlockB 33 ⟨3, by omega⟩ y0Num roundDen (dDen ⟨3, by omega⟩) mzaDen DW DU (rpDen ⟨3, by omega⟩) (sjDen ⟨3, by omega⟩) czMult_3.1 czMult_3.2.1 czMult_3.2.2.1 czMult_3.2.2.2.1 czMult_3.2.2.2.2.1 czMult_3.2.2.2.2.2 (dNum ⟨3, by omega⟩) mzaNum (rpNum ⟨3, by omega⟩) (fun a b => wNum a b ⟨3, by omega⟩) (fun a b => uNum a b ⟨3, by omega⟩) (sjNum ⟨3, by omega⟩) = true := by
  have h1 : dDen ⟨3, by omega⟩ = 336546594648481333476846110625 := rfl
  have h2 : dNum ⟨3, by omega⟩ = dNumAt 3 dNumRow1 := rfl
  have h3 : rpDen ⟨3, by omega⟩ = 665280 := rfl
  have h4 : rpNum ⟨3, by omega⟩ = rpNumAt 3 rpMat1 := rfl
  have h5 : sjDen ⟨3, by omega⟩ = 5589306592896199644402914513325085208566958944186628526424719360000000000000000 := rfl
  have h6 : sjNum ⟨3, by omega⟩ = matAt 3 sjMat1 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hStat_3_raw
def czMult_23 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (2000393688983621750136641457779809510053443411936072673031181692510683268906897477358202867116181222221414400000000000000000000000, 6213110717804371287639520508082341729744267165699565158400, 362612406126751486529350827769856, 198534281935447307850, 64425364596778734103666583255040516999727509877555200000, 58594527760559443871594870192930572556840625)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private lemma hStat_23_raw : checkStatBlockB 33 ⟨23, by omega⟩ y0Num roundDen 3219633094982948632851180132960518613966697484248908046875 mzaDen DW DU 649009974183968939294375169490944000 778012858024248473790319783277573794168710562790610581329554932739804341686846964590623218161043871146071441221730959360000000000000000000000 czMult_23.1 czMult_23.2.1 czMult_23.2.2.1 czMult_23.2.2.2.1 czMult_23.2.2.2.2.1 czMult_23.2.2.2.2.2 (dNumAt 23 dNumRow11) mzaNum (rpNumAt 23 rpMat11) (fun a b => wNum a b ⟨23, by omega⟩) (fun a b => uNum a b ⟨23, by omega⟩) (matAt 23 sjMat11) = true := by decide
lemma hStat_23 : checkStatBlockB 33 ⟨23, by omega⟩ y0Num roundDen (dDen ⟨23, by omega⟩) mzaDen DW DU (rpDen ⟨23, by omega⟩) (sjDen ⟨23, by omega⟩) czMult_23.1 czMult_23.2.1 czMult_23.2.2.1 czMult_23.2.2.2.1 czMult_23.2.2.2.2.1 czMult_23.2.2.2.2.2 (dNum ⟨23, by omega⟩) mzaNum (rpNum ⟨23, by omega⟩) (fun a b => wNum a b ⟨23, by omega⟩) (fun a b => uNum a b ⟨23, by omega⟩) (sjNum ⟨23, by omega⟩) = true := by
  have h1 : dDen ⟨23, by omega⟩ = 3219633094982948632851180132960518613966697484248908046875 := rfl
  have h2 : dNum ⟨23, by omega⟩ = dNumAt 23 dNumRow11 := rfl
  have h3 : rpDen ⟨23, by omega⟩ = 649009974183968939294375169490944000 := rfl
  have h4 : rpNum ⟨23, by omega⟩ = rpNumAt 23 rpMat11 := rfl
  have h5 : sjDen ⟨23, by omega⟩ = 778012858024248473790319783277573794168710562790610581329554932739804341686846964590623218161043871146071441221730959360000000000000000000000 := rfl
  have h6 : sjNum ⟨23, by omega⟩ = matAt 23 sjMat11 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hStat_23_raw
def czMult_43 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (637270230754480950763210197985283096574761965564315083782406045272616194681258899189163592345331343820662992011264000000000000000000000000, 334361224250140645288147414351288518565173931977945907200, 19514142520169934948815180136448, 6864704594614120375275, 20524143416934615726389891326844735782708712166039603904512000000, 18666599696129756672589693450249556720071916212000000)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private lemma hStat_43_raw : checkStatBlockB 33 ⟨43, by omega⟩ y0Num roundDen 19059334173203335799442401806625230454842079812083391691484432421875 mzaDen DW DU 5979614456545546784052367961594643087360000 68094331414584357627127308978909691905641406994236783018274693862762803938558056985627020631347693725602163578592071603065978880000000000000000000000 czMult_43.1 czMult_43.2.1 czMult_43.2.2.1 czMult_43.2.2.2.1 czMult_43.2.2.2.2.1 czMult_43.2.2.2.2.2 (dNumAt 43 dNumRow21) mzaNum (rpNumAt 43 rpMat21) (fun a b => wNum a b ⟨43, by omega⟩) (fun a b => uNum a b ⟨43, by omega⟩) (matAt 43 sjMat21) = true := by decide
lemma hStat_43 : checkStatBlockB 33 ⟨43, by omega⟩ y0Num roundDen (dDen ⟨43, by omega⟩) mzaDen DW DU (rpDen ⟨43, by omega⟩) (sjDen ⟨43, by omega⟩) czMult_43.1 czMult_43.2.1 czMult_43.2.2.1 czMult_43.2.2.2.1 czMult_43.2.2.2.2.1 czMult_43.2.2.2.2.2 (dNum ⟨43, by omega⟩) mzaNum (rpNum ⟨43, by omega⟩) (fun a b => wNum a b ⟨43, by omega⟩) (fun a b => uNum a b ⟨43, by omega⟩) (sjNum ⟨43, by omega⟩) = true := by
  have h1 : dDen ⟨43, by omega⟩ = 19059334173203335799442401806625230454842079812083391691484432421875 := rfl
  have h2 : dNum ⟨43, by omega⟩ = dNumAt 43 dNumRow21 := rfl
  have h3 : rpDen ⟨43, by omega⟩ = 5979614456545546784052367961594643087360000 := rfl
  have h4 : rpNum ⟨43, by omega⟩ = rpNumAt 43 rpMat21 := rfl
  have h5 : sjDen ⟨43, by omega⟩ = 68094331414584357627127308978909691905641406994236783018274693862762803938558056985627020631347693725602163578592071603065978880000000000000000000000 := rfl
  have h6 : sjNum ⟨43, by omega⟩ = matAt 43 sjMat21 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hStat_43_raw
def czMult_63 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (1567818356912470118579908629554243643067761629178511973397126673880126216534347155905017184195860788611588397465600000000000000000000000, 226477983739745430146839923237336704637629733273600, 13217811551831768405377024, 1671002469732629402252083200, 50493695227027611477482894520139174310138378630541921484800000, 45923748281918607497102943416520405944664506596875)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private lemma hStat_63_raw : checkStatBlockB 33 ⟨63, by omega⟩ y0Num roundDen 69226082421950141913763796183770814838221934233635347057874404895546875 mzaDen DW DU 60435213162918796896427183177728000 39096444396661809453654125902080779423181709372386246375476710768313582740253170051836652083699565789309674769612800000000000000000000 czMult_63.1 czMult_63.2.1 czMult_63.2.2.1 czMult_63.2.2.2.1 czMult_63.2.2.2.2.1 czMult_63.2.2.2.2.2 (dNumAt 63 dNumRow31) mzaNum (rpNumAt 63 rpMat31) (fun a b => wNum a b ⟨63, by omega⟩) (fun a b => uNum a b ⟨63, by omega⟩) (matAt 63 sjMat31) = true := by decide
lemma hStat_63 : checkStatBlockB 33 ⟨63, by omega⟩ y0Num roundDen (dDen ⟨63, by omega⟩) mzaDen DW DU (rpDen ⟨63, by omega⟩) (sjDen ⟨63, by omega⟩) czMult_63.1 czMult_63.2.1 czMult_63.2.2.1 czMult_63.2.2.2.1 czMult_63.2.2.2.2.1 czMult_63.2.2.2.2.2 (dNum ⟨63, by omega⟩) mzaNum (rpNum ⟨63, by omega⟩) (fun a b => wNum a b ⟨63, by omega⟩) (fun a b => uNum a b ⟨63, by omega⟩) (sjNum ⟨63, by omega⟩) = true := by
  have h1 : dDen ⟨63, by omega⟩ = 69226082421950141913763796183770814838221934233635347057874404895546875 := rfl
  have h2 : dNum ⟨63, by omega⟩ = dNumAt 63 dNumRow31 := rfl
  have h3 : rpDen ⟨63, by omega⟩ = 60435213162918796896427183177728000 := rfl
  have h4 : rpNum ⟨63, by omega⟩ = rpNumAt 63 rpMat31 := rfl
  have h5 : sjDen ⟨63, by omega⟩ = 39096444396661809453654125902080779423181709372386246375476710768313582740253170051836652083699565789309674769612800000000000000000000 := rfl
  have h6 : sjNum ⟨63, by omega⟩ = matAt 63 sjMat31 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hStat_63_raw
def czMult_83 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (46974599374921859534166778535521350168879816010172376706142585741351386788641411076264433043204433999455846400000000000000000000, 705156846624359671500923004529408989666371174400, 41154686028446009655296, 10737808660942609939631512500031193088, 1512880043655113505712820847996919161224638414140211200, 1375956384122322111318518043842158623396825)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private lemma hStat_83_raw : checkStatBlockB 33 ⟨83, by omega⟩ y0Num roundDen 666158168920757098948518903718062443515088340050181792943084513125 mzaDen DW DU 281785621522204800 8528001033297725830262545899408031929032749047260881170358270664970621094823337454541635584000000000000000000 czMult_83.1 czMult_83.2.1 czMult_83.2.2.1 czMult_83.2.2.2.1 czMult_83.2.2.2.2.1 czMult_83.2.2.2.2.2 (dNumAt 83 dNumRow41) mzaNum (rpNumAt 83 rpMat41) (fun a b => wNum a b ⟨83, by omega⟩) (fun a b => uNum a b ⟨83, by omega⟩) (matAt 83 sjMat41) = true := by decide
lemma hStat_83 : checkStatBlockB 33 ⟨83, by omega⟩ y0Num roundDen (dDen ⟨83, by omega⟩) mzaDen DW DU (rpDen ⟨83, by omega⟩) (sjDen ⟨83, by omega⟩) czMult_83.1 czMult_83.2.1 czMult_83.2.2.1 czMult_83.2.2.2.1 czMult_83.2.2.2.2.1 czMult_83.2.2.2.2.2 (dNum ⟨83, by omega⟩) mzaNum (rpNum ⟨83, by omega⟩) (fun a b => wNum a b ⟨83, by omega⟩) (fun a b => uNum a b ⟨83, by omega⟩) (sjNum ⟨83, by omega⟩) = true := by
  have h1 : dDen ⟨83, by omega⟩ = 666158168920757098948518903718062443515088340050181792943084513125 := rfl
  have h2 : dNum ⟨83, by omega⟩ = dNumAt 83 dNumRow41 := rfl
  have h3 : rpDen ⟨83, by omega⟩ = 281785621522204800 := rfl
  have h4 : rpNum ⟨83, by omega⟩ = rpNumAt 83 rpMat41 := rfl
  have h5 : sjDen ⟨83, by omega⟩ = 8528001033297725830262545899408031929032749047260881170358270664970621094823337454541635584000000000000000000 := rfl
  have h6 : sjNum ⟨83, by omega⟩ = matAt 83 sjMat41 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hStat_83_raw

end PIQEC.Lower.N33
