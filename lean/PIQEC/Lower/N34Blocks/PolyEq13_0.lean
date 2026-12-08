import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_0_0_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩] (vecAt 0 0 wVec0) = true := by decide
lemma hEq13_0_0 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩] (wNum ⟨0, by omega⟩ ⟨0, by omega⟩) = true := by
  have h1 : wNum ⟨0, by omega⟩ ⟨0, by omega⟩ = vecAt 0 0 wVec0 := rfl
  rw [h1]; exact hEq13_0_0_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_1_0_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩] (vecAt 1 0 wVec4) = true := by decide
lemma hEq13_1_0 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩] (wNum ⟨1, by omega⟩ ⟨0, by omega⟩) = true := by
  have h1 : wNum ⟨1, by omega⟩ ⟨0, by omega⟩ = vecAt 1 0 wVec4 := rfl
  rw [h1]; exact hEq13_1_0_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_2_1_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] (vecAt 2 1 wVec8) = true := by decide
lemma hEq13_2_1 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] (wNum ⟨2, by omega⟩ ⟨1, by omega⟩) = true := by
  have h1 : wNum ⟨2, by omega⟩ ⟨1, by omega⟩ = vecAt 2 1 wVec8 := rfl
  rw [h1]; exact hEq13_2_1_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_2_5_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 2 5 wVec12) = true := by decide
lemma hEq13_2_5 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨2, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨2, by omega⟩ ⟨5, by omega⟩ = vecAt 2 5 wVec12 := rfl
  rw [h1]; exact hEq13_2_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_3_0_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩] (vecAt 3 0 wVec16) = true := by decide
lemma hEq13_3_0 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩] (wNum ⟨3, by omega⟩ ⟨0, by omega⟩) = true := by
  have h1 : wNum ⟨3, by omega⟩ ⟨0, by omega⟩ = vecAt 3 0 wVec16 := rfl
  rw [h1]; exact hEq13_3_0_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_4_0_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩] (vecAt 4 0 wVec20) = true := by decide
lemma hEq13_4_0 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩] (wNum ⟨4, by omega⟩ ⟨0, by omega⟩) = true := by
  have h1 : wNum ⟨4, by omega⟩ ⟨0, by omega⟩ = vecAt 4 0 wVec20 := rfl
  rw [h1]; exact hEq13_4_0_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_4_5_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 4 5 wVec24) = true := by decide
lemma hEq13_4_5 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨4, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨4, by omega⟩ ⟨5, by omega⟩ = vecAt 4 5 wVec24 := rfl
  rw [h1]; exact hEq13_4_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_4_9_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 4 9 wVec28) = true := by decide
lemma hEq13_4_9 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨4, by omega⟩ ⟨9, by omega⟩) = true := by
  have h1 : wNum ⟨4, by omega⟩ ⟨9, by omega⟩ = vecAt 4 9 wVec28 := rfl
  rw [h1]; exact hEq13_4_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_5_6_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 5 6 wVec32) = true := by decide
lemma hEq13_5_6 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨5, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨5, by omega⟩ ⟨6, by omega⟩ = vecAt 5 6 wVec32 := rfl
  rw [h1]; exact hEq13_5_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_3_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 3 wVec36) = true := by decide
lemma hEq13_6_3 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨3, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨3, by omega⟩ = vecAt 6 3 wVec36 := rfl
  rw [h1]; exact hEq13_6_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_7_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 7 wVec40) = true := by decide
lemma hEq13_6_7 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨7, by omega⟩ = vecAt 6 7 wVec40 := rfl
  rw [h1]; exact hEq13_6_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_11_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 11 wVec44) = true := by decide
lemma hEq13_6_11 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨11, by omega⟩ = vecAt 6 11 wVec44 := rfl
  rw [h1]; exact hEq13_6_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_7_8_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 7 8 wVec48) = true := by decide
lemma hEq13_7_8 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨7, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨7, by omega⟩ ⟨8, by omega⟩ = vecAt 7 8 wVec48 := rfl
  rw [h1]; exact hEq13_7_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_4_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 4 wVec52) = true := by decide
lemma hEq13_8_4 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨4, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨4, by omega⟩ = vecAt 8 4 wVec52 := rfl
  rw [h1]; exact hEq13_8_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_8_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 8 wVec56) = true := by decide
lemma hEq13_8_8 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨8, by omega⟩ = vecAt 8 8 wVec56 := rfl
  rw [h1]; exact hEq13_8_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_12_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 12 wVec60) = true := by decide
lemma hEq13_8_12 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨12, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨12, by omega⟩ = vecAt 8 12 wVec60 := rfl
  rw [h1]; exact hEq13_8_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_8_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 9 8 wVec64) = true := by decide
lemma hEq13_9_8 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨8, by omega⟩ = vecAt 9 8 wVec64 := rfl
  rw [h1]; exact hEq13_9_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_10_5_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 10 5 wVec68) = true := by decide
lemma hEq13_10_5 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨10, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨10, by omega⟩ ⟨5, by omega⟩ = vecAt 10 5 wVec68 := rfl
  rw [h1]; exact hEq13_10_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_10_9_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 10 9 wVec72) = true := by decide
lemma hEq13_10_9 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨10, by omega⟩ ⟨9, by omega⟩) = true := by
  have h1 : wNum ⟨10, by omega⟩ ⟨9, by omega⟩ = vecAt 10 9 wVec72 := rfl
  rw [h1]; exact hEq13_10_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_10_13_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 10 13 wVec76) = true := by decide
lemma hEq13_10_13 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨10, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨10, by omega⟩ ⟨13, by omega⟩ = vecAt 10 13 wVec76 := rfl
  rw [h1]; exact hEq13_10_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_8_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 8 wVec80) = true := by decide
lemma hEq13_11_8 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨8, by omega⟩ = vecAt 11 8 wVec80 := rfl
  rw [h1]; exact hEq13_11_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_16_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 16 wVec84) = true := by decide
lemma hEq13_11_16 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨16, by omega⟩ = vecAt 11 16 wVec84 := rfl
  rw [h1]; exact hEq13_11_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_9_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 9 wVec88) = true := by decide
lemma hEq13_12_9 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨9, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨9, by omega⟩ = vecAt 12 9 wVec88 := rfl
  rw [h1]; exact hEq13_12_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_13_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 13 wVec92) = true := by decide
lemma hEq13_12_13 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨13, by omega⟩ = vecAt 12 13 wVec92 := rfl
  rw [h1]; exact hEq13_12_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_17_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 17 wVec96) = true := by decide
lemma hEq13_12_17 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨17, by omega⟩ = vecAt 12 17 wVec96 := rfl
  rw [h1]; exact hEq13_12_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_12_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 12 wVec100) = true := by decide
lemma hEq13_13_12 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨12, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨12, by omega⟩ = vecAt 13 12 wVec100 := rfl
  rw [h1]; exact hEq13_13_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_14_8_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 14 8 wVec104) = true := by decide
lemma hEq13_14_8 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨14, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨14, by omega⟩ ⟨8, by omega⟩ = vecAt 14 8 wVec104 := rfl
  rw [h1]; exact hEq13_14_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_14_13_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 14 13 wVec108) = true := by decide
lemma hEq13_14_13 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨14, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨14, by omega⟩ ⟨13, by omega⟩ = vecAt 14 13 wVec108 := rfl
  rw [h1]; exact hEq13_14_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_14_17_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 14 17 wVec112) = true := by decide
lemma hEq13_14_17 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨14, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨14, by omega⟩ ⟨17, by omega⟩ = vecAt 14 17 wVec112 := rfl
  rw [h1]; exact hEq13_14_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_15_12_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 15 12 wVec116) = true := by decide
lemma hEq13_15_12 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨15, by omega⟩ ⟨12, by omega⟩) = true := by
  have h1 : wNum ⟨15, by omega⟩ ⟨12, by omega⟩ = vecAt 15 12 wVec116 := rfl
  rw [h1]; exact hEq13_15_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_11_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 11 wVec120) = true := by decide
lemma hEq13_16_11 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨11, by omega⟩ = vecAt 16 11 wVec120 := rfl
  rw [h1]; exact hEq13_16_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_15_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 15 wVec124) = true := by decide
lemma hEq13_16_15 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨15, by omega⟩ = vecAt 16 15 wVec124 := rfl
  rw [h1]; exact hEq13_16_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_19_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 19 wVec128) = true := by decide
lemma hEq13_16_19 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨19, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨19, by omega⟩ = vecAt 16 19 wVec128 := rfl
  rw [h1]; exact hEq13_16_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_14_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 17 14 wVec132) = true := by decide
lemma hEq13_17_14 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨14, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨14, by omega⟩ = vecAt 17 14 wVec132 := rfl
  rw [h1]; exact hEq13_17_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_13_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 13 wVec136) = true := by decide
lemma hEq13_18_13 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨13, by omega⟩ = vecAt 18 13 wVec136 := rfl
  rw [h1]; exact hEq13_18_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_17_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 17 wVec140) = true := by decide
lemma hEq13_18_17 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨17, by omega⟩ = vecAt 18 17 wVec140 := rfl
  rw [h1]; exact hEq13_18_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_21_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 21 wVec144) = true := by decide
lemma hEq13_18_21 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨21, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨21, by omega⟩ = vecAt 18 21 wVec144 := rfl
  rw [h1]; exact hEq13_18_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_19_16_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 19 16 wVec148) = true := by decide
lemma hEq13_19_16 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨19, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨19, by omega⟩ ⟨16, by omega⟩ = vecAt 19 16 wVec148 := rfl
  rw [h1]; exact hEq13_19_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_19_24_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 19 24 wVec152) = true := by decide
lemma hEq13_19_24 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨19, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨19, by omega⟩ ⟨24, by omega⟩ = vecAt 19 24 wVec152 := rfl
  rw [h1]; exact hEq13_19_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_18_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 18 wVec156) = true := by decide
lemma hEq13_20_18 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨18, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨18, by omega⟩ = vecAt 20 18 wVec156 := rfl
  rw [h1]; exact hEq13_20_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_22_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 22 wVec160) = true := by decide
lemma hEq13_20_22 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨22, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨22, by omega⟩ = vecAt 20 22 wVec160 := rfl
  rw [h1]; exact hEq13_20_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_18_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 21 18 wVec164) = true := by decide
lemma hEq13_21_18 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨18, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨18, by omega⟩ = vecAt 21 18 wVec164 := rfl
  rw [h1]; exact hEq13_21_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_26_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 21 26 wVec168) = true := by decide
lemma hEq13_21_26 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨26, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨26, by omega⟩ = vecAt 21 26 wVec168 := rfl
  rw [h1]; exact hEq13_21_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_19_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 22 19 wVec172) = true := by decide
lemma hEq13_22_19 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨19, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨19, by omega⟩ = vecAt 22 19 wVec172 := rfl
  rw [h1]; exact hEq13_22_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_24_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 22 24 wVec176) = true := by decide
lemma hEq13_22_24 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨24, by omega⟩ = vecAt 22 24 wVec176 := rfl
  rw [h1]; exact hEq13_22_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_23_18_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 23 18 wVec180) = true := by decide
lemma hEq13_23_18 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨23, by omega⟩ ⟨18, by omega⟩) = true := by
  have h1 : wNum ⟨23, by omega⟩ ⟨18, by omega⟩ = vecAt 23 18 wVec180 := rfl
  rw [h1]; exact hEq13_23_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_23_26_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 23 26 wVec184) = true := by decide
lemma hEq13_23_26 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨23, by omega⟩ ⟨26, by omega⟩) = true := by
  have h1 : wNum ⟨23, by omega⟩ ⟨26, by omega⟩ = vecAt 23 26 wVec184 := rfl
  rw [h1]; exact hEq13_23_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_24_24_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 24 24 wVec188) = true := by decide
lemma hEq13_24_24 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨24, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨24, by omega⟩ ⟨24, by omega⟩ = vecAt 24 24 wVec188 := rfl
  rw [h1]; exact hEq13_24_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_24_28_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 24 28 wVec192) = true := by decide
lemma hEq13_24_28 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨24, by omega⟩ ⟨28, by omega⟩) = true := by
  have h1 : wNum ⟨24, by omega⟩ ⟨28, by omega⟩ = vecAt 24 28 wVec192 := rfl
  rw [h1]; exact hEq13_24_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_26_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 25 26 wVec196) = true := by decide
lemma hEq13_25_26 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨26, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨26, by omega⟩ = vecAt 25 26 wVec196 := rfl
  rw [h1]; exact hEq13_25_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_21_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 21 wVec200) = true := by decide
lemma hEq13_26_21 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨21, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨21, by omega⟩ = vecAt 26 21 wVec200 := rfl
  rw [h1]; exact hEq13_26_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_25_raw : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 25 wVec204) = true := by decide
lemma hEq13_26_25 : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨25, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨25, by omega⟩ = vecAt 26 25 wVec204 := rfl
  rw [h1]; exact hEq13_26_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_29_raw : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 29 wVec208) = true := by decide
lemma hEq13_26_29 : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨29, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨29, by omega⟩ = vecAt 26 29 wVec208 := rfl
  rw [h1]; exact hEq13_26_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_24_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 27 24 wVec212) = true := by decide
lemma hEq13_27_24 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨24, by omega⟩ = vecAt 27 24 wVec212 := rfl
  rw [h1]; exact hEq13_27_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_23_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 23 wVec216) = true := by decide
lemma hEq13_28_23 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨23, by omega⟩ = vecAt 28 23 wVec216 := rfl
  rw [h1]; exact hEq13_28_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_28_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 28 wVec220) = true := by decide
lemma hEq13_28_28 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨28, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨28, by omega⟩ = vecAt 28 28 wVec220 := rfl
  rw [h1]; exact hEq13_28_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_32_raw : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 32 wVec224) = true := by decide
lemma hEq13_28_32 : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨32, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨32, by omega⟩ = vecAt 28 32 wVec224 := rfl
  rw [h1]; exact hEq13_28_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_29_26_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 29 26 wVec228) = true := by decide
lemma hEq13_29_26 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨29, by omega⟩ ⟨26, by omega⟩) = true := by
  have h1 : wNum ⟨29, by omega⟩ ⟨26, by omega⟩ = vecAt 29 26 wVec228 := rfl
  rw [h1]; exact hEq13_29_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_30_24_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 30 24 wVec232) = true := by decide
lemma hEq13_30_24 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨30, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨30, by omega⟩ ⟨24, by omega⟩ = vecAt 30 24 wVec232 := rfl
  rw [h1]; exact hEq13_30_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_30_30_raw : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 30 30 wVec236) = true := by decide
lemma hEq13_30_30 : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨30, by omega⟩ ⟨30, by omega⟩) = true := by
  have h1 : wNum ⟨30, by omega⟩ ⟨30, by omega⟩ = vecAt 30 30 wVec236 := rfl
  rw [h1]; exact hEq13_30_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_31_34_raw : checkPolyL3LinB 34 ⟨34, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 31 34 wVec240) = true := by decide
lemma hEq13_31_34 : checkPolyL3LinB 34 ⟨34, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨31, by omega⟩ ⟨34, by omega⟩) = true := by
  have h1 : wNum ⟨31, by omega⟩ ⟨34, by omega⟩ = vecAt 31 34 wVec240 := rfl
  rw [h1]; exact hEq13_31_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_32_31_raw : checkPolyL3LinB 34 ⟨31, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 32 31 wVec244) = true := by decide
lemma hEq13_32_31 : checkPolyL3LinB 34 ⟨31, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨32, by omega⟩ ⟨31, by omega⟩) = true := by
  have h1 : wNum ⟨32, by omega⟩ ⟨31, by omega⟩ = vecAt 32 31 wVec244 := rfl
  rw [h1]; exact hEq13_32_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_33_34_raw : checkPolyL3LinB 34 ⟨34, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 33 34 wVec248) = true := by decide
lemma hEq13_33_34 : checkPolyL3LinB 34 ⟨34, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨33, by omega⟩ ⟨34, by omega⟩) = true := by
  have h1 : wNum ⟨33, by omega⟩ ⟨34, by omega⟩ = vecAt 33 34 wVec248 := rfl
  rw [h1]; exact hEq13_33_34_raw

end PIQEC.Lower.N34
