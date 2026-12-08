import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_0_1_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩] (vecAt 0 1 wVec0) = true := by decide
lemma hEq13_0_1 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩] (wNum ⟨0, by omega⟩ ⟨1, by omega⟩) = true := by
  have h1 : wNum ⟨0, by omega⟩ ⟨1, by omega⟩ = vecAt 0 1 wVec0 := rfl
  rw [h1]; exact hEq13_0_1_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_1_3_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] (vecAt 1 3 wVec4) = true := by decide
lemma hEq13_1_3 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] (wNum ⟨1, by omega⟩ ⟨3, by omega⟩) = true := by
  have h1 : wNum ⟨1, by omega⟩ ⟨3, by omega⟩ = vecAt 1 3 wVec4 := rfl
  rw [h1]; exact hEq13_1_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_1_7_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 1 7 wVec8) = true := by decide
lemma hEq13_1_7 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨1, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨1, by omega⟩ ⟨7, by omega⟩ = vecAt 1 7 wVec8 := rfl
  rw [h1]; exact hEq13_1_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_2_7_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 2 7 wVec12) = true := by decide
lemma hEq13_2_7 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨2, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨2, by omega⟩ ⟨7, by omega⟩ = vecAt 2 7 wVec12 := rfl
  rw [h1]; exact hEq13_2_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_3_3_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 3 3 wVec16) = true := by decide
lemma hEq13_3_3 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨3, by omega⟩ ⟨3, by omega⟩) = true := by
  have h1 : wNum ⟨3, by omega⟩ ⟨3, by omega⟩ = vecAt 3 3 wVec16 := rfl
  rw [h1]; exact hEq13_3_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_3_7_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 3 7 wVec20) = true := by decide
lemma hEq13_3_7 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨3, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨3, by omega⟩ ⟨7, by omega⟩ = vecAt 3 7 wVec20 := rfl
  rw [h1]; exact hEq13_3_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_4_9_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 4 9 wVec24) = true := by decide
lemma hEq13_4_9 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨4, by omega⟩ ⟨9, by omega⟩) = true := by
  have h1 : wNum ⟨4, by omega⟩ ⟨9, by omega⟩ = vecAt 4 9 wVec24 := rfl
  rw [h1]; exact hEq13_4_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_5_5_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 5 5 wVec28) = true := by decide
lemma hEq13_5_5 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨5, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨5, by omega⟩ ⟨5, by omega⟩ = vecAt 5 5 wVec28 := rfl
  rw [h1]; exact hEq13_5_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_5_9_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 5 9 wVec32) = true := by decide
lemma hEq13_5_9 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨5, by omega⟩ ⟨9, by omega⟩) = true := by
  have h1 : wNum ⟨5, by omega⟩ ⟨9, by omega⟩ = vecAt 5 9 wVec32 := rfl
  rw [h1]; exact hEq13_5_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_5_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 5 wVec36) = true := by decide
lemma hEq13_6_5 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨5, by omega⟩ = vecAt 6 5 wVec36 := rfl
  rw [h1]; exact hEq13_6_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_7_4_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 7 4 wVec40) = true := by decide
lemma hEq13_7_4 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨7, by omega⟩ ⟨4, by omega⟩) = true := by
  have h1 : wNum ⟨7, by omega⟩ ⟨4, by omega⟩ = vecAt 7 4 wVec40 := rfl
  rw [h1]; exact hEq13_7_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_7_8_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 7 8 wVec44) = true := by decide
lemma hEq13_7_8 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨7, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨7, by omega⟩ ⟨8, by omega⟩ = vecAt 7 8 wVec44 := rfl
  rw [h1]; exact hEq13_7_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_7_13_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 7 13 wVec48) = true := by decide
lemma hEq13_7_13 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨7, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨7, by omega⟩ ⟨13, by omega⟩ = vecAt 7 13 wVec48 := rfl
  rw [h1]; exact hEq13_7_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_9_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 9 wVec52) = true := by decide
lemma hEq13_8_9 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨9, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨9, by omega⟩ = vecAt 8 9 wVec52 := rfl
  rw [h1]; exact hEq13_8_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_6_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 9 6 wVec56) = true := by decide
lemma hEq13_9_6 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨6, by omega⟩ = vecAt 9 6 wVec56 := rfl
  rw [h1]; exact hEq13_9_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_10_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 9 10 wVec60) = true := by decide
lemma hEq13_9_10 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨10, by omega⟩ = vecAt 9 10 wVec60 := rfl
  rw [h1]; exact hEq13_9_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_15_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 9 15 wVec64) = true := by decide
lemma hEq13_9_15 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨15, by omega⟩ = vecAt 9 15 wVec64 := rfl
  rw [h1]; exact hEq13_9_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_10_13_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 10 13 wVec68) = true := by decide
lemma hEq13_10_13 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨10, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨10, by omega⟩ ⟨13, by omega⟩ = vecAt 10 13 wVec68 := rfl
  rw [h1]; exact hEq13_10_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_8_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 8 wVec72) = true := by decide
lemma hEq13_11_8 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨8, by omega⟩ = vecAt 11 8 wVec72 := rfl
  rw [h1]; exact hEq13_11_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_12_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 12 wVec76) = true := by decide
lemma hEq13_11_12 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨12, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨12, by omega⟩ = vecAt 11 12 wVec76 := rfl
  rw [h1]; exact hEq13_11_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_17_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 11 17 wVec80) = true := by decide
lemma hEq13_11_17 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨17, by omega⟩ = vecAt 11 17 wVec80 := rfl
  rw [h1]; exact hEq13_11_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_15_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 15 wVec84) = true := by decide
lemma hEq13_12_15 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨15, by omega⟩ = vecAt 12 15 wVec84 := rfl
  rw [h1]; exact hEq13_12_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_10_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 10 wVec88) = true := by decide
lemma hEq13_13_10 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨10, by omega⟩ = vecAt 13 10 wVec88 := rfl
  rw [h1]; exact hEq13_13_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_14_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 14 wVec92) = true := by decide
lemma hEq13_13_14 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨14, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨14, by omega⟩ = vecAt 13 14 wVec92 := rfl
  rw [h1]; exact hEq13_13_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_19_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 13 19 wVec96) = true := by decide
lemma hEq13_13_19 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨19, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨19, by omega⟩ = vecAt 13 19 wVec96 := rfl
  rw [h1]; exact hEq13_13_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_14_17_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 14 17 wVec100) = true := by decide
lemma hEq13_14_17 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨14, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨14, by omega⟩ ⟨17, by omega⟩ = vecAt 14 17 wVec100 := rfl
  rw [h1]; exact hEq13_14_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_15_14_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 15 14 wVec104) = true := by decide
lemma hEq13_15_14 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨15, by omega⟩ ⟨14, by omega⟩) = true := by
  have h1 : wNum ⟨15, by omega⟩ ⟨14, by omega⟩ = vecAt 15 14 wVec104 := rfl
  rw [h1]; exact hEq13_15_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_15_20_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 15 20 wVec108) = true := by decide
lemma hEq13_15_20 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨15, by omega⟩ ⟨20, by omega⟩) = true := by
  have h1 : wNum ⟨15, by omega⟩ ⟨20, by omega⟩ = vecAt 15 20 wVec108 := rfl
  rw [h1]; exact hEq13_15_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_17_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 17 wVec112) = true := by decide
lemma hEq13_16_17 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨17, by omega⟩ = vecAt 16 17 wVec112 := rfl
  rw [h1]; exact hEq13_16_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_14_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 17 14 wVec116) = true := by decide
lemma hEq13_17_14 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨14, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨14, by omega⟩ = vecAt 17 14 wVec116 := rfl
  rw [h1]; exact hEq13_17_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_18_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 17 18 wVec120) = true := by decide
lemma hEq13_17_18 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨18, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨18, by omega⟩ = vecAt 17 18 wVec120 := rfl
  rw [h1]; exact hEq13_17_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_23_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 17 23 wVec124) = true := by decide
lemma hEq13_17_23 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨23, by omega⟩ = vecAt 17 23 wVec124 := rfl
  rw [h1]; exact hEq13_17_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_19_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 19 wVec128) = true := by decide
lemma hEq13_18_19 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨19, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨19, by omega⟩ = vecAt 18 19 wVec128 := rfl
  rw [h1]; exact hEq13_18_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_19_15_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 19 15 wVec132) = true := by decide
lemma hEq13_19_15 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨19, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨19, by omega⟩ ⟨15, by omega⟩ = vecAt 19 15 wVec132 := rfl
  rw [h1]; exact hEq13_19_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_19_20_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 19 20 wVec136) = true := by decide
lemma hEq13_19_20 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨19, by omega⟩ ⟨20, by omega⟩) = true := by
  have h1 : wNum ⟨19, by omega⟩ ⟨20, by omega⟩ = vecAt 19 20 wVec136 := rfl
  rw [h1]; exact hEq13_19_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_19_25_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 19 25 wVec140) = true := by decide
lemma hEq13_19_25 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨19, by omega⟩ ⟨25, by omega⟩) = true := by
  have h1 : wNum ⟨19, by omega⟩ ⟨25, by omega⟩ = vecAt 19 25 wVec140 := rfl
  rw [h1]; exact hEq13_19_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_21_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 21 wVec144) = true := by decide
lemma hEq13_20_21 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨21, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨21, by omega⟩ = vecAt 20 21 wVec144 := rfl
  rw [h1]; exact hEq13_20_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_18_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 21 18 wVec148) = true := by decide
lemma hEq13_21_18 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨18, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨18, by omega⟩ = vecAt 21 18 wVec148 := rfl
  rw [h1]; exact hEq13_21_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_22_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 21 22 wVec152) = true := by decide
lemma hEq13_21_22 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨22, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨22, by omega⟩ = vecAt 21 22 wVec152 := rfl
  rw [h1]; exact hEq13_21_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_26_raw : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 21 26 wVec156) = true := by decide
lemma hEq13_21_26 : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨26, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨26, by omega⟩ = vecAt 21 26 wVec156 := rfl
  rw [h1]; exact hEq13_21_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_23_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 22 23 wVec160) = true := by decide
lemma hEq13_22_23 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨23, by omega⟩ = vecAt 22 23 wVec160 := rfl
  rw [h1]; exact hEq13_22_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_23_20_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 23 20 wVec164) = true := by decide
lemma hEq13_23_20 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨23, by omega⟩ ⟨20, by omega⟩) = true := by
  have h1 : wNum ⟨23, by omega⟩ ⟨20, by omega⟩ = vecAt 23 20 wVec164 := rfl
  rw [h1]; exact hEq13_23_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_23_24_raw : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 23 24 wVec168) = true := by decide
lemma hEq13_23_24 : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨23, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨23, by omega⟩ ⟨24, by omega⟩ = vecAt 23 24 wVec168 := rfl
  rw [h1]; exact hEq13_23_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_24_21_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 24 21 wVec172) = true := by decide
lemma hEq13_24_21 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨24, by omega⟩ ⟨21, by omega⟩) = true := by
  have h1 : wNum ⟨24, by omega⟩ ⟨21, by omega⟩ = vecAt 24 21 wVec172 := rfl
  rw [h1]; exact hEq13_24_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_21_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 25 21 wVec176) = true := by decide
lemma hEq13_25_21 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨21, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨21, by omega⟩ = vecAt 25 21 wVec176 := rfl
  rw [h1]; exact hEq13_25_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_26_raw : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 25 26 wVec180) = true := by decide
lemma hEq13_25_26 : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨26, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨26, by omega⟩ = vecAt 25 26 wVec180 := rfl
  rw [h1]; exact hEq13_25_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_30_raw : checkPolyL3LinB 33 ⟨30, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 25 30 wVec184) = true := by decide
lemma hEq13_25_30 : checkPolyL3LinB 33 ⟨30, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨30, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨30, by omega⟩ = vecAt 25 30 wVec184 := rfl
  rw [h1]; exact hEq13_25_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_25_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 25 wVec188) = true := by decide
lemma hEq13_26_25 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨25, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨25, by omega⟩ = vecAt 26 25 wVec188 := rfl
  rw [h1]; exact hEq13_26_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_22_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 27 22 wVec192) = true := by decide
lemma hEq13_27_22 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨22, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨22, by omega⟩ = vecAt 27 22 wVec192 := rfl
  rw [h1]; exact hEq13_27_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_26_raw : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 27 26 wVec196) = true := by decide
lemma hEq13_27_26 : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨26, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨26, by omega⟩ = vecAt 27 26 wVec196 := rfl
  rw [h1]; exact hEq13_27_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_31_raw : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 27 31 wVec200) = true := by decide
lemma hEq13_27_31 : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨31, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨31, by omega⟩ = vecAt 27 31 wVec200 := rfl
  rw [h1]; exact hEq13_27_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_25_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 25 wVec204) = true := by decide
lemma hEq13_28_25 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨25, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨25, by omega⟩ = vecAt 28 25 wVec204 := rfl
  rw [h1]; exact hEq13_28_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_33_raw : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 33 wVec208) = true := by decide
lemma hEq13_28_33 : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨33, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨33, by omega⟩ = vecAt 28 33 wVec208 := rfl
  rw [h1]; exact hEq13_28_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_29_27_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 29 27 wVec212) = true := by decide
lemma hEq13_29_27 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨29, by omega⟩ ⟨27, by omega⟩) = true := by
  have h1 : wNum ⟨29, by omega⟩ ⟨27, by omega⟩ = vecAt 29 27 wVec212 := rfl
  rw [h1]; exact hEq13_29_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_29_33_raw : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 29 33 wVec216) = true := by decide
lemma hEq13_29_33 : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨29, by omega⟩ ⟨33, by omega⟩) = true := by
  have h1 : wNum ⟨29, by omega⟩ ⟨33, by omega⟩ = vecAt 29 33 wVec216 := rfl
  rw [h1]; exact hEq13_29_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_30_33_raw : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 30 33 wVec220) = true := by decide
lemma hEq13_30_33 : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨30, by omega⟩ ⟨33, by omega⟩) = true := by
  have h1 : wNum ⟨30, by omega⟩ ⟨33, by omega⟩ = vecAt 30 33 wVec220 := rfl
  rw [h1]; exact hEq13_30_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_32_29_raw : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 32 29 wVec224) = true := by decide
lemma hEq13_32_29 : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨32, by omega⟩ ⟨29, by omega⟩) = true := by
  have h1 : wNum ⟨32, by omega⟩ ⟨29, by omega⟩ = vecAt 32 29 wVec224 := rfl
  rw [h1]; exact hEq13_32_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_33_33_raw : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 33 33 wVec228) = true := by decide
lemma hEq13_33_33 : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨33, by omega⟩ ⟨33, by omega⟩) = true := by
  have h1 : wNum ⟨33, by omega⟩ ⟨33, by omega⟩ = vecAt 33 33 wVec228 := rfl
  rw [h1]; exact hEq13_33_33_raw

end PIQEC.Lower.N33
