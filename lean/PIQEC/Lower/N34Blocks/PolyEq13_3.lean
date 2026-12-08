import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_0_6_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 0 6 wVec3) = true := by decide
lemma hEq13_0_6 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨0, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨0, by omega⟩ ⟨6, by omega⟩ = vecAt 0 6 wVec3 := rfl
  rw [h1]; exact hEq13_0_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_1_6_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 1 6 wVec7) = true := by decide
lemma hEq13_1_6 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨1, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨1, by omega⟩ ⟨6, by omega⟩ = vecAt 1 6 wVec7 := rfl
  rw [h1]; exact hEq13_1_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_2_4_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 2 4 wVec11) = true := by decide
lemma hEq13_2_4 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨2, by omega⟩ ⟨4, by omega⟩) = true := by
  have h1 : wNum ⟨2, by omega⟩ ⟨4, by omega⟩ = vecAt 2 4 wVec11 := rfl
  rw [h1]; exact hEq13_2_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_2_8_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 2 8 wVec15) = true := by decide
lemma hEq13_2_8 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨2, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨2, by omega⟩ ⟨8, by omega⟩ = vecAt 2 8 wVec15 := rfl
  rw [h1]; exact hEq13_2_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_3_6_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 3 6 wVec19) = true := by decide
lemma hEq13_3_6 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨3, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨3, by omega⟩ ⟨6, by omega⟩ = vecAt 3 6 wVec19 := rfl
  rw [h1]; exact hEq13_3_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_4_4_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 4 4 wVec23) = true := by decide
lemma hEq13_4_4 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨4, by omega⟩ ⟨4, by omega⟩) = true := by
  have h1 : wNum ⟨4, by omega⟩ ⟨4, by omega⟩ = vecAt 4 4 wVec23 := rfl
  rw [h1]; exact hEq13_4_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_4_8_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 4 8 wVec27) = true := by decide
lemma hEq13_4_8 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨4, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨4, by omega⟩ ⟨8, by omega⟩ = vecAt 4 8 wVec27 := rfl
  rw [h1]; exact hEq13_4_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_5_4_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 5 4 wVec31) = true := by decide
lemma hEq13_5_4 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨5, by omega⟩ ⟨4, by omega⟩) = true := by
  have h1 : wNum ⟨5, by omega⟩ ⟨4, by omega⟩ = vecAt 5 4 wVec31 := rfl
  rw [h1]; exact hEq13_5_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_2_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 2 wVec35) = true := by decide
lemma hEq13_6_2 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨2, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨2, by omega⟩ = vecAt 6 2 wVec35 := rfl
  rw [h1]; exact hEq13_6_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_6_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 6 wVec39) = true := by decide
lemma hEq13_6_6 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨6, by omega⟩ = vecAt 6 6 wVec39 := rfl
  rw [h1]; exact hEq13_6_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_10_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 10 wVec43) = true := by decide
lemma hEq13_6_10 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨10, by omega⟩ = vecAt 6 10 wVec43 := rfl
  rw [h1]; exact hEq13_6_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_7_6_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 7 6 wVec47) = true := by decide
lemma hEq13_7_6 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨7, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨7, by omega⟩ ⟨6, by omega⟩ = vecAt 7 6 wVec47 := rfl
  rw [h1]; exact hEq13_7_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_3_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 3 wVec51) = true := by decide
lemma hEq13_8_3 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨3, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨3, by omega⟩ = vecAt 8 3 wVec51 := rfl
  rw [h1]; exact hEq13_8_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_7_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 7 wVec55) = true := by decide
lemma hEq13_8_7 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨7, by omega⟩ = vecAt 8 7 wVec55 := rfl
  rw [h1]; exact hEq13_8_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_11_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 11 wVec59) = true := by decide
lemma hEq13_8_11 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨11, by omega⟩ = vecAt 8 11 wVec59 := rfl
  rw [h1]; exact hEq13_8_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_6_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 9 6 wVec63) = true := by decide
lemma hEq13_9_6 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨6, by omega⟩ = vecAt 9 6 wVec63 := rfl
  rw [h1]; exact hEq13_9_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_14_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 9 14 wVec67) = true := by decide
lemma hEq13_9_14 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨14, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨14, by omega⟩ = vecAt 9 14 wVec67 := rfl
  rw [h1]; exact hEq13_9_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_10_8_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 10 8 wVec71) = true := by decide
lemma hEq13_10_8 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨10, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨10, by omega⟩ ⟨8, by omega⟩ = vecAt 10 8 wVec71 := rfl
  rw [h1]; exact hEq13_10_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_10_12_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 10 12 wVec75) = true := by decide
lemma hEq13_10_12 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨10, by omega⟩ ⟨12, by omega⟩) = true := by
  have h1 : wNum ⟨10, by omega⟩ ⟨12, by omega⟩ = vecAt 10 12 wVec75 := rfl
  rw [h1]; exact hEq13_10_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_6_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 6 wVec79) = true := by decide
lemma hEq13_11_6 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨6, by omega⟩ = vecAt 11 6 wVec79 := rfl
  rw [h1]; exact hEq13_11_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_14_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 14 wVec83) = true := by decide
lemma hEq13_11_14 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨14, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨14, by omega⟩ = vecAt 11 14 wVec83 := rfl
  rw [h1]; exact hEq13_11_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_8_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 8 wVec87) = true := by decide
lemma hEq13_12_8 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨8, by omega⟩ = vecAt 12 8 wVec87 := rfl
  rw [h1]; exact hEq13_12_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_12_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 12 wVec91) = true := by decide
lemma hEq13_12_12 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨12, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨12, by omega⟩ = vecAt 12 12 wVec91 := rfl
  rw [h1]; exact hEq13_12_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_16_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 16 wVec95) = true := by decide
lemma hEq13_12_16 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨16, by omega⟩ = vecAt 12 16 wVec95 := rfl
  rw [h1]; exact hEq13_12_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_10_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 10 wVec99) = true := by decide
lemma hEq13_13_10 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨10, by omega⟩ = vecAt 13 10 wVec99 := rfl
  rw [h1]; exact hEq13_13_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_18_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 18 wVec103) = true := by decide
lemma hEq13_13_18 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨18, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨18, by omega⟩ = vecAt 13 18 wVec103 := rfl
  rw [h1]; exact hEq13_13_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_14_12_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 14 12 wVec107) = true := by decide
lemma hEq13_14_12 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨14, by omega⟩ ⟨12, by omega⟩) = true := by
  have h1 : wNum ⟨14, by omega⟩ ⟨12, by omega⟩ = vecAt 14 12 wVec107 := rfl
  rw [h1]; exact hEq13_14_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_14_16_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 14 16 wVec111) = true := by decide
lemma hEq13_14_16 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨14, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨14, by omega⟩ ⟨16, by omega⟩ = vecAt 14 16 wVec111 := rfl
  rw [h1]; exact hEq13_14_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_15_10_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 15 10 wVec115) = true := by decide
lemma hEq13_15_10 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨15, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨15, by omega⟩ ⟨10, by omega⟩ = vecAt 15 10 wVec115 := rfl
  rw [h1]; exact hEq13_15_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_15_18_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 15 18 wVec119) = true := by decide
lemma hEq13_15_18 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨15, by omega⟩ ⟨18, by omega⟩) = true := by
  have h1 : wNum ⟨15, by omega⟩ ⟨18, by omega⟩ = vecAt 15 18 wVec119 := rfl
  rw [h1]; exact hEq13_15_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_14_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 14 wVec123) = true := by decide
lemma hEq13_16_14 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨14, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨14, by omega⟩ = vecAt 16 14 wVec123 := rfl
  rw [h1]; exact hEq13_16_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_18_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 18 wVec127) = true := by decide
lemma hEq13_16_18 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨18, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨18, by omega⟩ = vecAt 16 18 wVec127 := rfl
  rw [h1]; exact hEq13_16_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_12_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 17 12 wVec131) = true := by decide
lemma hEq13_17_12 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨12, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨12, by omega⟩ = vecAt 17 12 wVec131 := rfl
  rw [h1]; exact hEq13_17_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_20_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 17 20 wVec135) = true := by decide
lemma hEq13_17_20 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨20, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨20, by omega⟩ = vecAt 17 20 wVec135 := rfl
  rw [h1]; exact hEq13_17_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_16_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 16 wVec139) = true := by decide
lemma hEq13_18_16 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨16, by omega⟩ = vecAt 18 16 wVec139 := rfl
  rw [h1]; exact hEq13_18_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_20_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 20 wVec143) = true := by decide
lemma hEq13_18_20 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨20, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨20, by omega⟩ = vecAt 18 20 wVec143 := rfl
  rw [h1]; exact hEq13_18_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_24_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 18 24 wVec147) = true := by decide
lemma hEq13_18_24 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨24, by omega⟩ = vecAt 18 24 wVec147 := rfl
  rw [h1]; exact hEq13_18_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_19_22_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 19 22 wVec151) = true := by decide
lemma hEq13_19_22 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨19, by omega⟩ ⟨22, by omega⟩) = true := by
  have h1 : wNum ⟨19, by omega⟩ ⟨22, by omega⟩ = vecAt 19 22 wVec151 := rfl
  rw [h1]; exact hEq13_19_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_17_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 17 wVec155) = true := by decide
lemma hEq13_20_17 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨17, by omega⟩ = vecAt 20 17 wVec155 := rfl
  rw [h1]; exact hEq13_20_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_21_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 21 wVec159) = true := by decide
lemma hEq13_20_21 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨21, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨21, by omega⟩ = vecAt 20 21 wVec159 := rfl
  rw [h1]; exact hEq13_20_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_25_raw : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 25 wVec163) = true := by decide
lemma hEq13_20_25 : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨25, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨25, by omega⟩ = vecAt 20 25 wVec163 := rfl
  rw [h1]; exact hEq13_20_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_24_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 21 24 wVec167) = true := by decide
lemma hEq13_21_24 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨24, by omega⟩ = vecAt 21 24 wVec167 := rfl
  rw [h1]; exact hEq13_21_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_18_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 22 18 wVec171) = true := by decide
lemma hEq13_22_18 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨18, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨18, by omega⟩ = vecAt 22 18 wVec171 := rfl
  rw [h1]; exact hEq13_22_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_22_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 22 22 wVec175) = true := by decide
lemma hEq13_22_22 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨22, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨22, by omega⟩ = vecAt 22 22 wVec175 := rfl
  rw [h1]; exact hEq13_22_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_28_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 22 28 wVec179) = true := by decide
lemma hEq13_22_28 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨28, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨28, by omega⟩ = vecAt 22 28 wVec179 := rfl
  rw [h1]; exact hEq13_22_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_23_24_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 23 24 wVec183) = true := by decide
lemma hEq13_23_24 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨23, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨23, by omega⟩ ⟨24, by omega⟩ = vecAt 23 24 wVec183 := rfl
  rw [h1]; exact hEq13_23_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_24_23_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 24 23 wVec187) = true := by decide
lemma hEq13_24_23 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨24, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨24, by omega⟩ ⟨23, by omega⟩ = vecAt 24 23 wVec187 := rfl
  rw [h1]; exact hEq13_24_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_24_27_raw : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 24 27 wVec191) = true := by decide
lemma hEq13_24_27 : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨24, by omega⟩ ⟨27, by omega⟩) = true := by
  have h1 : wNum ⟨24, by omega⟩ ⟨27, by omega⟩ = vecAt 24 27 wVec191 := rfl
  rw [h1]; exact hEq13_24_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_24_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 25 24 wVec195) = true := by decide
lemma hEq13_25_24 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨24, by omega⟩ = vecAt 25 24 wVec195 := rfl
  rw [h1]; exact hEq13_25_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_20_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 26 20 wVec199) = true := by decide
lemma hEq13_26_20 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨20, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨20, by omega⟩ = vecAt 26 20 wVec199 := rfl
  rw [h1]; exact hEq13_26_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_24_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 24 wVec203) = true := by decide
lemma hEq13_26_24 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨24, by omega⟩ = vecAt 26 24 wVec203 := rfl
  rw [h1]; exact hEq13_26_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_28_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 28 wVec207) = true := by decide
lemma hEq13_26_28 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨28, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨28, by omega⟩ = vecAt 26 28 wVec207 := rfl
  rw [h1]; exact hEq13_26_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_22_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 27 22 wVec211) = true := by decide
lemma hEq13_27_22 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨22, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨22, by omega⟩ = vecAt 27 22 wVec211 := rfl
  rw [h1]; exact hEq13_27_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_30_raw : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 27 30 wVec215) = true := by decide
lemma hEq13_27_30 : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨30, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨30, by omega⟩ = vecAt 27 30 wVec215 := rfl
  rw [h1]; exact hEq13_27_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_27_raw : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 27 wVec219) = true := by decide
lemma hEq13_28_27 : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨27, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨27, by omega⟩ = vecAt 28 27 wVec219 := rfl
  rw [h1]; exact hEq13_28_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_31_raw : checkPolyL3LinB 34 ⟨31, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 31 wVec223) = true := by decide
lemma hEq13_28_31 : checkPolyL3LinB 34 ⟨31, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨31, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨31, by omega⟩ = vecAt 28 31 wVec223 := rfl
  rw [h1]; exact hEq13_28_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_29_24_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 29 24 wVec227) = true := by decide
lemma hEq13_29_24 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨29, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨29, by omega⟩ ⟨24, by omega⟩ = vecAt 29 24 wVec227 := rfl
  rw [h1]; exact hEq13_29_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_29_32_raw : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 29 32 wVec231) = true := by decide
lemma hEq13_29_32 : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨29, by omega⟩ ⟨32, by omega⟩) = true := by
  have h1 : wNum ⟨29, by omega⟩ ⟨32, by omega⟩ = vecAt 29 32 wVec231 := rfl
  rw [h1]; exact hEq13_29_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_30_29_raw : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 30 29 wVec235) = true := by decide
lemma hEq13_30_29 : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨30, by omega⟩ ⟨29, by omega⟩) = true := by
  have h1 : wNum ⟨30, by omega⟩ ⟨29, by omega⟩ = vecAt 30 29 wVec235 := rfl
  rw [h1]; exact hEq13_30_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_31_32_raw : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 31 32 wVec239) = true := by decide
lemma hEq13_31_32 : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨31, by omega⟩ ⟨32, by omega⟩) = true := by
  have h1 : wNum ⟨31, by omega⟩ ⟨32, by omega⟩ = vecAt 31 32 wVec239 := rfl
  rw [h1]; exact hEq13_31_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_32_30_raw : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 32 30 wVec243) = true := by decide
lemma hEq13_32_30 : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨32, by omega⟩ ⟨30, by omega⟩) = true := by
  have h1 : wNum ⟨32, by omega⟩ ⟨30, by omega⟩ = vecAt 32 30 wVec243 := rfl
  rw [h1]; exact hEq13_32_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_33_30_raw : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 33 30 wVec247) = true := by decide
lemma hEq13_33_30 : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨33, by omega⟩ ⟨30, by omega⟩) = true := by
  have h1 : wNum ⟨33, by omega⟩ ⟨30, by omega⟩ = vecAt 33 30 wVec247 := rfl
  rw [h1]; exact hEq13_33_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_34_34_raw : checkPolyL3LinB 34 ⟨34, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 34 34 wVec251) = true := by decide
lemma hEq13_34_34 : checkPolyL3LinB 34 ⟨34, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨34, by omega⟩ ⟨34, by omega⟩) = true := by
  have h1 : wNum ⟨34, by omega⟩ ⟨34, by omega⟩ = vecAt 34 34 wVec251 := rfl
  rw [h1]; exact hEq13_34_34_raw

end PIQEC.Lower.N34
