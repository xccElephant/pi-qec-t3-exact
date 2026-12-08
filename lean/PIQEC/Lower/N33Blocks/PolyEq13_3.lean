import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_1_2_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] (vecAt 1 2 wVec3) = true := by decide
lemma hEq13_1_2 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] (wNum ⟨1, by omega⟩ ⟨2, by omega⟩) = true := by
  have h1 : wNum ⟨1, by omega⟩ ⟨2, by omega⟩ = vecAt 1 2 wVec3 := rfl
  rw [h1]; exact hEq13_1_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_1_6_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 1 6 wVec7) = true := by decide
lemma hEq13_1_6 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨1, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨1, by omega⟩ ⟨6, by omega⟩ = vecAt 1 6 wVec7 := rfl
  rw [h1]; exact hEq13_1_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_2_5_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 2 5 wVec11) = true := by decide
lemma hEq13_2_5 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨2, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨2, by omega⟩ ⟨5, by omega⟩ = vecAt 2 5 wVec11 := rfl
  rw [h1]; exact hEq13_2_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_3_2_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] (vecAt 3 2 wVec15) = true := by decide
lemma hEq13_3_2 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] (wNum ⟨3, by omega⟩ ⟨2, by omega⟩) = true := by
  have h1 : wNum ⟨3, by omega⟩ ⟨2, by omega⟩ = vecAt 3 2 wVec15 := rfl
  rw [h1]; exact hEq13_3_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_3_6_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 3 6 wVec19) = true := by decide
lemma hEq13_3_6 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨3, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨3, by omega⟩ ⟨6, by omega⟩ = vecAt 3 6 wVec19 := rfl
  rw [h1]; exact hEq13_3_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_4_7_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 4 7 wVec23) = true := by decide
lemma hEq13_4_7 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨4, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨4, by omega⟩ ⟨7, by omega⟩ = vecAt 4 7 wVec23 := rfl
  rw [h1]; exact hEq13_4_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_5_4_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 5 4 wVec27) = true := by decide
lemma hEq13_5_4 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨5, by omega⟩ ⟨4, by omega⟩) = true := by
  have h1 : wNum ⟨5, by omega⟩ ⟨4, by omega⟩ = vecAt 5 4 wVec27 := rfl
  rw [h1]; exact hEq13_5_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_5_8_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 5 8 wVec31) = true := by decide
lemma hEq13_5_8 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨5, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨5, by omega⟩ ⟨8, by omega⟩ = vecAt 5 8 wVec31 := rfl
  rw [h1]; exact hEq13_5_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_3_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 3 wVec35) = true := by decide
lemma hEq13_6_3 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨3, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨3, by omega⟩ = vecAt 6 3 wVec35 := rfl
  rw [h1]; exact hEq13_6_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_11_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 11 wVec39) = true := by decide
lemma hEq13_6_11 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨11, by omega⟩ = vecAt 6 11 wVec39 := rfl
  rw [h1]; exact hEq13_6_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_7_7_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 7 7 wVec43) = true := by decide
lemma hEq13_7_7 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨7, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨7, by omega⟩ ⟨7, by omega⟩ = vecAt 7 7 wVec43 := rfl
  rw [h1]; exact hEq13_7_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_7_11_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 7 11 wVec47) = true := by decide
lemma hEq13_7_11 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨7, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨7, by omega⟩ ⟨11, by omega⟩ = vecAt 7 11 wVec47 := rfl
  rw [h1]; exact hEq13_7_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_7_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 7 wVec51) = true := by decide
lemma hEq13_8_7 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨7, by omega⟩ = vecAt 8 7 wVec51 := rfl
  rw [h1]; exact hEq13_8_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_5_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 9 5 wVec55) = true := by decide
lemma hEq13_9_5 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨5, by omega⟩ = vecAt 9 5 wVec55 := rfl
  rw [h1]; exact hEq13_9_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_9_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 9 9 wVec59) = true := by decide
lemma hEq13_9_9 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨9, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨9, by omega⟩ = vecAt 9 9 wVec59 := rfl
  rw [h1]; exact hEq13_9_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_14_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 9 14 wVec63) = true := by decide
lemma hEq13_9_14 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨14, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨14, by omega⟩ = vecAt 9 14 wVec63 := rfl
  rw [h1]; exact hEq13_9_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_10_11_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 10 11 wVec67) = true := by decide
lemma hEq13_10_11 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨10, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨10, by omega⟩ ⟨11, by omega⟩ = vecAt 10 11 wVec67 := rfl
  rw [h1]; exact hEq13_10_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_7_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 7 wVec71) = true := by decide
lemma hEq13_11_7 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨7, by omega⟩ = vecAt 11 7 wVec71 := rfl
  rw [h1]; exact hEq13_11_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_11_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 11 wVec75) = true := by decide
lemma hEq13_11_11 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨11, by omega⟩ = vecAt 11 11 wVec75 := rfl
  rw [h1]; exact hEq13_11_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_15_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 15 wVec79) = true := by decide
lemma hEq13_11_15 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨15, by omega⟩ = vecAt 11 15 wVec79 := rfl
  rw [h1]; exact hEq13_11_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_13_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 13 wVec83) = true := by decide
lemma hEq13_12_13 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨13, by omega⟩ = vecAt 12 13 wVec83 := rfl
  rw [h1]; exact hEq13_12_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_9_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 9 wVec87) = true := by decide
lemma hEq13_13_9 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨9, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨9, by omega⟩ = vecAt 13 9 wVec87 := rfl
  rw [h1]; exact hEq13_13_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_13_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 13 wVec91) = true := by decide
lemma hEq13_13_13 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨13, by omega⟩ = vecAt 13 13 wVec91 := rfl
  rw [h1]; exact hEq13_13_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_17_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 17 wVec95) = true := by decide
lemma hEq13_13_17 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨17, by omega⟩ = vecAt 13 17 wVec95 := rfl
  rw [h1]; exact hEq13_13_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_14_15_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 14 15 wVec99) = true := by decide
lemma hEq13_14_15 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨14, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨14, by omega⟩ ⟨15, by omega⟩ = vecAt 14 15 wVec99 := rfl
  rw [h1]; exact hEq13_14_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_15_13_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 15 13 wVec103) = true := by decide
lemma hEq13_15_13 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨15, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨15, by omega⟩ ⟨13, by omega⟩ = vecAt 15 13 wVec103 := rfl
  rw [h1]; exact hEq13_15_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_15_17_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 15 17 wVec107) = true := by decide
lemma hEq13_15_17 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨15, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨15, by omega⟩ ⟨17, by omega⟩ = vecAt 15 17 wVec107 := rfl
  rw [h1]; exact hEq13_15_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_15_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 15 wVec111) = true := by decide
lemma hEq13_16_15 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨15, by omega⟩ = vecAt 16 15 wVec111 := rfl
  rw [h1]; exact hEq13_16_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_13_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 17 13 wVec115) = true := by decide
lemma hEq13_17_13 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨13, by omega⟩ = vecAt 17 13 wVec115 := rfl
  rw [h1]; exact hEq13_17_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_17_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 17 17 wVec119) = true := by decide
lemma hEq13_17_17 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨17, by omega⟩ = vecAt 17 17 wVec119 := rfl
  rw [h1]; exact hEq13_17_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_22_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 17 22 wVec123) = true := by decide
lemma hEq13_17_22 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨22, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨22, by omega⟩ = vecAt 17 22 wVec123 := rfl
  rw [h1]; exact hEq13_17_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_17_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 17 wVec127) = true := by decide
lemma hEq13_18_17 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨17, by omega⟩ = vecAt 18 17 wVec127 := rfl
  rw [h1]; exact hEq13_18_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_19_14_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 19 14 wVec131) = true := by decide
lemma hEq13_19_14 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨19, by omega⟩ ⟨14, by omega⟩) = true := by
  have h1 : wNum ⟨19, by omega⟩ ⟨14, by omega⟩ = vecAt 19 14 wVec131 := rfl
  rw [h1]; exact hEq13_19_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_19_19_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 19 19 wVec135) = true := by decide
lemma hEq13_19_19 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨19, by omega⟩ ⟨19, by omega⟩) = true := by
  have h1 : wNum ⟨19, by omega⟩ ⟨19, by omega⟩ = vecAt 19 19 wVec135 := rfl
  rw [h1]; exact hEq13_19_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_19_24_raw : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 19 24 wVec139) = true := by decide
lemma hEq13_19_24 : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨19, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨19, by omega⟩ ⟨24, by omega⟩ = vecAt 19 24 wVec139 := rfl
  rw [h1]; exact hEq13_19_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_19_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 19 wVec143) = true := by decide
lemma hEq13_20_19 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨19, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨19, by omega⟩ = vecAt 20 19 wVec143 := rfl
  rw [h1]; exact hEq13_20_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_16_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 21 16 wVec147) = true := by decide
lemma hEq13_21_16 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨16, by omega⟩ = vecAt 21 16 wVec147 := rfl
  rw [h1]; exact hEq13_21_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_21_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 21 21 wVec151) = true := by decide
lemma hEq13_21_21 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨21, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨21, by omega⟩ = vecAt 21 21 wVec151 := rfl
  rw [h1]; exact hEq13_21_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_25_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 21 25 wVec155) = true := by decide
lemma hEq13_21_25 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨25, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨25, by omega⟩ = vecAt 21 25 wVec155 := rfl
  rw [h1]; exact hEq13_21_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_21_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 22 21 wVec159) = true := by decide
lemma hEq13_22_21 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨21, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨21, by omega⟩ = vecAt 22 21 wVec159 := rfl
  rw [h1]; exact hEq13_22_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_23_19_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 23 19 wVec163) = true := by decide
lemma hEq13_23_19 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨23, by omega⟩ ⟨19, by omega⟩) = true := by
  have h1 : wNum ⟨23, by omega⟩ ⟨19, by omega⟩ = vecAt 23 19 wVec163 := rfl
  rw [h1]; exact hEq13_23_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_23_23_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 23 23 wVec167) = true := by decide
lemma hEq13_23_23 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨23, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨23, by omega⟩ ⟨23, by omega⟩ = vecAt 23 23 wVec167 := rfl
  rw [h1]; exact hEq13_23_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_23_27_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 23 27 wVec171) = true := by decide
lemma hEq13_23_27 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨23, by omega⟩ ⟨27, by omega⟩) = true := by
  have h1 : wNum ⟨23, by omega⟩ ⟨27, by omega⟩ = vecAt 23 27 wVec171 := rfl
  rw [h1]; exact hEq13_23_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_20_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 25 20 wVec175) = true := by decide
lemma hEq13_25_20 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨20, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨20, by omega⟩ = vecAt 25 20 wVec175 := rfl
  rw [h1]; exact hEq13_25_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_25_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 25 25 wVec179) = true := by decide
lemma hEq13_25_25 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨25, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨25, by omega⟩ = vecAt 25 25 wVec179 := rfl
  rw [h1]; exact hEq13_25_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_29_raw : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 25 29 wVec183) = true := by decide
lemma hEq13_25_29 : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨29, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨29, by omega⟩ = vecAt 25 29 wVec183 := rfl
  rw [h1]; exact hEq13_25_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_23_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 23 wVec187) = true := by decide
lemma hEq13_26_23 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨23, by omega⟩ = vecAt 26 23 wVec187 := rfl
  rw [h1]; exact hEq13_26_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_31_raw : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 31 wVec191) = true := by decide
lemma hEq13_26_31 : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨31, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨31, by omega⟩ = vecAt 26 31 wVec191 := rfl
  rw [h1]; exact hEq13_26_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_25_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 27 25 wVec195) = true := by decide
lemma hEq13_27_25 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨25, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨25, by omega⟩ = vecAt 27 25 wVec195 := rfl
  rw [h1]; exact hEq13_27_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_29_raw : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 27 29 wVec199) = true := by decide
lemma hEq13_27_29 : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨29, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨29, by omega⟩ = vecAt 27 29 wVec199 := rfl
  rw [h1]; exact hEq13_27_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_23_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 23 wVec203) = true := by decide
lemma hEq13_28_23 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨23, by omega⟩ = vecAt 28 23 wVec203 := rfl
  rw [h1]; exact hEq13_28_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_31_raw : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 31 wVec207) = true := by decide
lemma hEq13_28_31 : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨31, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨31, by omega⟩ = vecAt 28 31 wVec207 := rfl
  rw [h1]; exact hEq13_28_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_29_26_raw : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 29 26 wVec211) = true := by decide
lemma hEq13_29_26 : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨29, by omega⟩ ⟨26, by omega⟩) = true := by
  have h1 : wNum ⟨29, by omega⟩ ⟨26, by omega⟩ = vecAt 29 26 wVec211 := rfl
  rw [h1]; exact hEq13_29_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_29_31_raw : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 29 31 wVec215) = true := by decide
lemma hEq13_29_31 : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨29, by omega⟩ ⟨31, by omega⟩) = true := by
  have h1 : wNum ⟨29, by omega⟩ ⟨31, by omega⟩ = vecAt 29 31 wVec215 := rfl
  rw [h1]; exact hEq13_29_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_30_29_raw : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 30 29 wVec219) = true := by decide
lemma hEq13_30_29 : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨30, by omega⟩ ⟨29, by omega⟩) = true := by
  have h1 : wNum ⟨30, by omega⟩ ⟨29, by omega⟩ = vecAt 30 29 wVec219 := rfl
  rw [h1]; exact hEq13_30_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_31_32_raw : checkPolyL3LinB 33 ⟨32, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 31 32 wVec223) = true := by decide
lemma hEq13_31_32 : checkPolyL3LinB 33 ⟨32, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨31, by omega⟩ ⟨32, by omega⟩) = true := by
  have h1 : wNum ⟨31, by omega⟩ ⟨32, by omega⟩ = vecAt 31 32 wVec223 := rfl
  rw [h1]; exact hEq13_31_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_33_31_raw : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 33 31 wVec227) = true := by decide
lemma hEq13_33_31 : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨33, by omega⟩ ⟨31, by omega⟩) = true := by
  have h1 : wNum ⟨33, by omega⟩ ⟨31, by omega⟩ = vecAt 33 31 wVec227 := rfl
  rw [h1]; exact hEq13_33_31_raw

end PIQEC.Lower.N33
