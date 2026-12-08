import PIQEC.Lower.N33Blocks.DataS23Rp
import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

def czMult_5 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (80505569589877584256320756085239303219653656629175448647894232469650981883377107756646400000000000000000000, 6213110717804371287639520508082341729744267165699565158400, 362612406126751486529350827769856, 134124190311948180520960, 2592789960027549032676664226611200, 2358128731455098234325)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private lemma hStat_5_raw : checkStatBlockB 33 ⟨5, by omega⟩ y0Num roundDen 129573692223413582041476028769694375 mzaDen DW DU 38662525440 92703189411042986168371129677087680710749328945764673471540811853201408000000000000000000 czMult_5.1 czMult_5.2.1 czMult_5.2.2.1 czMult_5.2.2.2.1 czMult_5.2.2.2.2.1 czMult_5.2.2.2.2.2 (dNumAt 5 dNumRow2) mzaNum (rpNumAt 5 rpMat2) (fun a b => wNum a b ⟨5, by omega⟩) (fun a b => uNum a b ⟨5, by omega⟩) (matAt 5 sjMat2) = true := by decide
lemma hStat_5 : checkStatBlockB 33 ⟨5, by omega⟩ y0Num roundDen (dDen ⟨5, by omega⟩) mzaDen DW DU (rpDen ⟨5, by omega⟩) (sjDen ⟨5, by omega⟩) czMult_5.1 czMult_5.2.1 czMult_5.2.2.1 czMult_5.2.2.2.1 czMult_5.2.2.2.2.1 czMult_5.2.2.2.2.2 (dNum ⟨5, by omega⟩) mzaNum (rpNum ⟨5, by omega⟩) (fun a b => wNum a b ⟨5, by omega⟩) (fun a b => uNum a b ⟨5, by omega⟩) (sjNum ⟨5, by omega⟩) = true := by
  have h1 : dDen ⟨5, by omega⟩ = 129573692223413582041476028769694375 := rfl
  have h2 : dNum ⟨5, by omega⟩ = dNumAt 5 dNumRow2 := rfl
  have h3 : rpDen ⟨5, by omega⟩ = 38662525440 := rfl
  have h4 : rpNum ⟨5, by omega⟩ = rpNumAt 5 rpMat2 := rfl
  have h5 : sjDen ⟨5, by omega⟩ = 92703189411042986168371129677087680710749328945764673471540811853201408000000000000000000 := rfl
  have h6 : sjNum ⟨5, by omega⟩ = matAt 5 sjMat2 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hStat_5_raw
def czMult_25 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (247515379116906797883573769709288430043946064836890058743058214753321876472746781198454968091175489896196341760000000000000000000000, 397639085939479762408929312517269870703633098604772170137600, 23207193992112095137878452977270784, 2878747088063985963825, 7971565112774755366427011901423679970099617222182830080000, 7250096234906555188378671938538609511033080000)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private lemma hStat_25_raw : checkStatBlockB 33 ⟨25, by omega⟩ y0Num roundDen 6224623983633700690178948257057002653668948469547888890625 mzaDen DW DU 5538218446369868281978668112989388800 14961785731235547572890765063030265272475203130588665025568364091150083493977826242127369580020074445116758485033287680000000000000000000000 czMult_25.1 czMult_25.2.1 czMult_25.2.2.1 czMult_25.2.2.2.1 czMult_25.2.2.2.2.1 czMult_25.2.2.2.2.2 (dNumAt 25 dNumRow12) mzaNum (rpNumAt 25 rpMat12) (fun a b => wNum a b ⟨25, by omega⟩) (fun a b => uNum a b ⟨25, by omega⟩) (matAt 25 sjMat12) = true := by decide
lemma hStat_25 : checkStatBlockB 33 ⟨25, by omega⟩ y0Num roundDen (dDen ⟨25, by omega⟩) mzaDen DW DU (rpDen ⟨25, by omega⟩) (sjDen ⟨25, by omega⟩) czMult_25.1 czMult_25.2.1 czMult_25.2.2.1 czMult_25.2.2.2.1 czMult_25.2.2.2.2.1 czMult_25.2.2.2.2.2 (dNum ⟨25, by omega⟩) mzaNum (rpNum ⟨25, by omega⟩) (fun a b => wNum a b ⟨25, by omega⟩) (fun a b => uNum a b ⟨25, by omega⟩) (sjNum ⟨25, by omega⟩) = true := by
  have h1 : dDen ⟨25, by omega⟩ = 6224623983633700690178948257057002653668948469547888890625 := rfl
  have h2 : dNum ⟨25, by omega⟩ = dNumAt 25 dNumRow12 := rfl
  have h3 : rpDen ⟨25, by omega⟩ = 5538218446369868281978668112989388800 := rfl
  have h4 : rpNum ⟨25, by omega⟩ = rpNumAt 25 rpMat12 := rfl
  have h5 : sjDen ⟨25, by omega⟩ = 14961785731235547572890765063030265272475203130588665025568364091150083493977826242127369580020074445116758485033287680000000000000000000000 := rfl
  have h6 : sjNum ⟨25, by omega⟩ = matAt 25 sjMat12 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hStat_25_raw
def czMult_45 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (5402943260744512408644608200310008862264286229784410492937790383833050346210673275734213065536504871523012323573760000000000000000000000, 572536342894076447411211325943987189323927965715660800, 33414627603030710528793116672, 17848231945996712975715, 174009042013141307245479513423248846853399950972944467886080000, 158260301771534893528477835773854937409305376580000)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private lemma hStat_45_raw : checkStatBlockB 33 ⟨45, by omega⟩ y0Num roundDen 94368564158451994819152205119064401921626784739132897644619441921875 mzaDen DW DU 19498742793083304730605547700852097024000 28389870260095212107624079164707946396714580707361072381526678048330312577531901993641641143207501448859625381584233908142080000000000000000000000 czMult_45.1 czMult_45.2.1 czMult_45.2.2.1 czMult_45.2.2.2.1 czMult_45.2.2.2.2.1 czMult_45.2.2.2.2.2 (dNumAt 45 dNumRow22) mzaNum (rpNumAt 45 rpMat22) (fun a b => wNum a b ⟨45, by omega⟩) (fun a b => uNum a b ⟨45, by omega⟩) (matAt 45 sjMat22) = true := by decide
lemma hStat_45 : checkStatBlockB 33 ⟨45, by omega⟩ y0Num roundDen (dDen ⟨45, by omega⟩) mzaDen DW DU (rpDen ⟨45, by omega⟩) (sjDen ⟨45, by omega⟩) czMult_45.1 czMult_45.2.1 czMult_45.2.2.1 czMult_45.2.2.2.1 czMult_45.2.2.2.2.1 czMult_45.2.2.2.2.2 (dNum ⟨45, by omega⟩) mzaNum (rpNum ⟨45, by omega⟩) (fun a b => wNum a b ⟨45, by omega⟩) (fun a b => uNum a b ⟨45, by omega⟩) (sjNum ⟨45, by omega⟩) = true := by
  have h1 : dDen ⟨45, by omega⟩ = 94368564158451994819152205119064401921626784739132897644619441921875 := rfl
  have h2 : dNum ⟨45, by omega⟩ = dNumAt 45 dNumRow22 := rfl
  have h3 : rpDen ⟨45, by omega⟩ = 19498742793083304730605547700852097024000 := rfl
  have h4 : rpNum ⟨45, by omega⟩ = rpNumAt 45 rpMat22 := rfl
  have h5 : sjDen ⟨45, by omega⟩ = 28389870260095212107624079164707946396714580707361072381526678048330312577531901993641641143207501448859625381584233908142080000000000000000000000 := rfl
  have h6 : sjNum ⟨45, by omega⟩ = matAt 45 sjMat22 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hStat_45_raw
def czMult_65 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (2251226358643546836935253416795837025943452595743504372057412659930437644254447198222588777306877029801255134822400000000000000000000, 2728650406502956989720962930570321742622044979200, 159250741588334559100928, 37430455322010898610446663680, 72503767505475544685616463926353686188916646238726861619200, 65941792404806205636865764905772890587210573575)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private lemma hStat_65_raw : checkStatBlockB 33 ⟨65, by omega⟩ y0Num roundDen 8250329002492929733722413452876070445334757700459925464743595742423125 mzaDen DW DU 3874052125828128006181229690880 64019193594596949665666280971289155068735832502920976348732776865728128303365946857292497690717013109862354124800000000000000000000 czMult_65.1 czMult_65.2.1 czMult_65.2.2.1 czMult_65.2.2.2.1 czMult_65.2.2.2.2.1 czMult_65.2.2.2.2.2 (dNumAt 65 dNumRow32) mzaNum (rpNumAt 65 rpMat32) (fun a b => wNum a b ⟨65, by omega⟩) (fun a b => uNum a b ⟨65, by omega⟩) (matAt 65 sjMat32) = true := by decide
lemma hStat_65 : checkStatBlockB 33 ⟨65, by omega⟩ y0Num roundDen (dDen ⟨65, by omega⟩) mzaDen DW DU (rpDen ⟨65, by omega⟩) (sjDen ⟨65, by omega⟩) czMult_65.1 czMult_65.2.1 czMult_65.2.2.1 czMult_65.2.2.2.1 czMult_65.2.2.2.2.1 czMult_65.2.2.2.2.2 (dNum ⟨65, by omega⟩) mzaNum (rpNum ⟨65, by omega⟩) (fun a b => wNum a b ⟨65, by omega⟩) (fun a b => uNum a b ⟨65, by omega⟩) (sjNum ⟨65, by omega⟩) = true := by
  have h1 : dDen ⟨65, by omega⟩ = 8250329002492929733722413452876070445334757700459925464743595742423125 := rfl
  have h2 : dNum ⟨65, by omega⟩ = dNumAt 65 dNumRow32 := rfl
  have h3 : rpDen ⟨65, by omega⟩ = 3874052125828128006181229690880 := rfl
  have h4 : rpNum ⟨65, by omega⟩ = rpNumAt 65 rpMat32 := rfl
  have h5 : sjDen ⟨65, by omega⟩ = 64019193594596949665666280971289155068735832502920976348732776865728128303365946857292497690717013109862354124800000000000000000000 := rfl
  have h6 : sjNum ⟨65, by omega⟩ = matAt 65 sjMat32 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hStat_65_raw
def czMult_85 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (4545195875657654526769886650751944863945797388502407034943646419095441392224616456339083990634197774499840000000000000000000, 3525784233121798357504615022647044948331855872000, 205773430142230048276480, 825985281610969995356270192310091776, 146384135815685873799015079632019270558745855262720, 133135595947975047055492795727349649095)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private lemma hStat_85_raw : checkStatBlockB 33 ⟨85, by omega⟩ y0Num roundDen 12891304671906281547141149563968310469571133818097373835376575 mzaDen DW DU 354447322669440 1302957956612909384094839238102708585883074455328921518181689439026803819382381986676736000000000000000000 czMult_85.1 czMult_85.2.1 czMult_85.2.2.1 czMult_85.2.2.2.1 czMult_85.2.2.2.2.1 czMult_85.2.2.2.2.2 (dNumAt 85 dNumRow42) mzaNum (rpNumAt 85 rpMat42) (fun a b => wNum a b ⟨85, by omega⟩) (fun a b => uNum a b ⟨85, by omega⟩) (matAt 85 sjMat42) = true := by decide
lemma hStat_85 : checkStatBlockB 33 ⟨85, by omega⟩ y0Num roundDen (dDen ⟨85, by omega⟩) mzaDen DW DU (rpDen ⟨85, by omega⟩) (sjDen ⟨85, by omega⟩) czMult_85.1 czMult_85.2.1 czMult_85.2.2.1 czMult_85.2.2.2.1 czMult_85.2.2.2.2.1 czMult_85.2.2.2.2.2 (dNum ⟨85, by omega⟩) mzaNum (rpNum ⟨85, by omega⟩) (fun a b => wNum a b ⟨85, by omega⟩) (fun a b => uNum a b ⟨85, by omega⟩) (sjNum ⟨85, by omega⟩) = true := by
  have h1 : dDen ⟨85, by omega⟩ = 12891304671906281547141149563968310469571133818097373835376575 := rfl
  have h2 : dNum ⟨85, by omega⟩ = dNumAt 85 dNumRow42 := rfl
  have h3 : rpDen ⟨85, by omega⟩ = 354447322669440 := rfl
  have h4 : rpNum ⟨85, by omega⟩ = rpNumAt 85 rpMat42 := rfl
  have h5 : sjDen ⟨85, by omega⟩ = 1302957956612909384094839238102708585883074455328921518181689439026803819382381986676736000000000000000000 := rfl
  have h6 : sjNum ⟨85, by omega⟩ = matAt 85 sjMat42 := rfl
  rw [h1, h2, h3, h4, h5, h6]; exact hStat_85_raw

end PIQEC.Lower.N33
