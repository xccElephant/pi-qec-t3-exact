import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_1_1_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] (vecAt 1 1 wVec2) = true := by decide
lemma hEq13_1_1 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] (wNum ⟨1, by omega⟩ ⟨1, by omega⟩) = true := by
  have h1 : wNum ⟨1, by omega⟩ ⟨1, by omega⟩ = vecAt 1 1 wVec2 := rfl
  rw [h1]; exact hEq13_1_1_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_1_5_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 1 5 wVec6) = true := by decide
lemma hEq13_1_5 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨1, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨1, by omega⟩ ⟨5, by omega⟩ = vecAt 1 5 wVec6 := rfl
  rw [h1]; exact hEq13_1_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_2_3_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] (vecAt 2 3 wVec10) = true := by decide
lemma hEq13_2_3 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] (wNum ⟨2, by omega⟩ ⟨3, by omega⟩) = true := by
  have h1 : wNum ⟨2, by omega⟩ ⟨3, by omega⟩ = vecAt 2 3 wVec10 := rfl
  rw [h1]; exact hEq13_2_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_3_1_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] (vecAt 3 1 wVec14) = true := by decide
lemma hEq13_3_1 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] (wNum ⟨3, by omega⟩ ⟨1, by omega⟩) = true := by
  have h1 : wNum ⟨3, by omega⟩ ⟨1, by omega⟩ = vecAt 3 1 wVec14 := rfl
  rw [h1]; exact hEq13_3_1_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_3_5_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 3 5 wVec18) = true := by decide
lemma hEq13_3_5 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨3, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨3, by omega⟩ ⟨5, by omega⟩ = vecAt 3 5 wVec18 := rfl
  rw [h1]; exact hEq13_3_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_4_5_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 4 5 wVec22) = true := by decide
lemma hEq13_4_5 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨4, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨4, by omega⟩ ⟨5, by omega⟩ = vecAt 4 5 wVec22 := rfl
  rw [h1]; exact hEq13_4_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_5_3_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 5 3 wVec26) = true := by decide
lemma hEq13_5_3 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨5, by omega⟩ ⟨3, by omega⟩) = true := by
  have h1 : wNum ⟨5, by omega⟩ ⟨3, by omega⟩ = vecAt 5 3 wVec26 := rfl
  rw [h1]; exact hEq13_5_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_5_7_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 5 7 wVec30) = true := by decide
lemma hEq13_5_7 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨5, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨5, by omega⟩ ⟨7, by omega⟩ = vecAt 5 7 wVec30 := rfl
  rw [h1]; exact hEq13_5_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_1_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 1 wVec34) = true := by decide
lemma hEq13_6_1 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨1, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨1, by omega⟩ = vecAt 6 1 wVec34 := rfl
  rw [h1]; exact hEq13_6_1_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_9_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 9 wVec38) = true := by decide
lemma hEq13_6_9 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨9, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨9, by omega⟩ = vecAt 6 9 wVec38 := rfl
  rw [h1]; exact hEq13_6_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_7_6_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 7 6 wVec42) = true := by decide
lemma hEq13_7_6 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨7, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨7, by omega⟩ ⟨6, by omega⟩ = vecAt 7 6 wVec42 := rfl
  rw [h1]; exact hEq13_7_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_7_10_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 7 10 wVec46) = true := by decide
lemma hEq13_7_10 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨7, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨7, by omega⟩ ⟨10, by omega⟩ = vecAt 7 10 wVec46 := rfl
  rw [h1]; exact hEq13_7_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_5_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 5 wVec50) = true := by decide
lemma hEq13_8_5 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨5, by omega⟩ = vecAt 8 5 wVec50 := rfl
  rw [h1]; exact hEq13_8_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_3_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 9 3 wVec54) = true := by decide
lemma hEq13_9_3 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨3, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨3, by omega⟩ = vecAt 9 3 wVec54 := rfl
  rw [h1]; exact hEq13_9_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_8_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 9 8 wVec58) = true := by decide
lemma hEq13_9_8 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨8, by omega⟩ = vecAt 9 8 wVec58 := rfl
  rw [h1]; exact hEq13_9_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_12_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 9 12 wVec62) = true := by decide
lemma hEq13_9_12 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨12, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨12, by omega⟩ = vecAt 9 12 wVec62 := rfl
  rw [h1]; exact hEq13_9_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_10_9_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 10 9 wVec66) = true := by decide
lemma hEq13_10_9 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨10, by omega⟩ ⟨9, by omega⟩) = true := by
  have h1 : wNum ⟨10, by omega⟩ ⟨9, by omega⟩ = vecAt 10 9 wVec66 := rfl
  rw [h1]; exact hEq13_10_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_6_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 6 wVec70) = true := by decide
lemma hEq13_11_6 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨6, by omega⟩ = vecAt 11 6 wVec70 := rfl
  rw [h1]; exact hEq13_11_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_10_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 10 wVec74) = true := by decide
lemma hEq13_11_10 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨10, by omega⟩ = vecAt 11 10 wVec74 := rfl
  rw [h1]; exact hEq13_11_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_14_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 14 wVec78) = true := by decide
lemma hEq13_11_14 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨14, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨14, by omega⟩ = vecAt 11 14 wVec78 := rfl
  rw [h1]; exact hEq13_11_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_11_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 11 wVec82) = true := by decide
lemma hEq13_12_11 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨11, by omega⟩ = vecAt 12 11 wVec82 := rfl
  rw [h1]; exact hEq13_12_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_8_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 8 wVec86) = true := by decide
lemma hEq13_13_8 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨8, by omega⟩ = vecAt 13 8 wVec86 := rfl
  rw [h1]; exact hEq13_13_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_12_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 12 wVec90) = true := by decide
lemma hEq13_13_12 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨12, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨12, by omega⟩ = vecAt 13 12 wVec90 := rfl
  rw [h1]; exact hEq13_13_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_16_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 16 wVec94) = true := by decide
lemma hEq13_13_16 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨16, by omega⟩ = vecAt 13 16 wVec94 := rfl
  rw [h1]; exact hEq13_13_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_14_13_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 14 13 wVec98) = true := by decide
lemma hEq13_14_13 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨14, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨14, by omega⟩ ⟨13, by omega⟩ = vecAt 14 13 wVec98 := rfl
  rw [h1]; exact hEq13_14_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_15_11_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 15 11 wVec102) = true := by decide
lemma hEq13_15_11 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨15, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨15, by omega⟩ ⟨11, by omega⟩ = vecAt 15 11 wVec102 := rfl
  rw [h1]; exact hEq13_15_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_15_16_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 15 16 wVec106) = true := by decide
lemma hEq13_15_16 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨15, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨15, by omega⟩ ⟨16, by omega⟩ = vecAt 15 16 wVec106 := rfl
  rw [h1]; exact hEq13_15_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_13_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 13 wVec110) = true := by decide
lemma hEq13_16_13 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨13, by omega⟩ = vecAt 16 13 wVec110 := rfl
  rw [h1]; exact hEq13_16_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_12_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 17 12 wVec114) = true := by decide
lemma hEq13_17_12 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨12, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨12, by omega⟩ = vecAt 17 12 wVec114 := rfl
  rw [h1]; exact hEq13_17_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_16_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 17 16 wVec118) = true := by decide
lemma hEq13_17_16 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨16, by omega⟩ = vecAt 17 16 wVec118 := rfl
  rw [h1]; exact hEq13_17_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_21_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 17 21 wVec122) = true := by decide
lemma hEq13_17_21 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨21, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨21, by omega⟩ = vecAt 17 21 wVec122 := rfl
  rw [h1]; exact hEq13_17_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_15_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 15 wVec126) = true := by decide
lemma hEq13_18_15 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨15, by omega⟩ = vecAt 18 15 wVec126 := rfl
  rw [h1]; exact hEq13_18_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_23_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 23 wVec130) = true := by decide
lemma hEq13_18_23 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨23, by omega⟩ = vecAt 18 23 wVec130 := rfl
  rw [h1]; exact hEq13_18_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_19_18_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 19 18 wVec134) = true := by decide
lemma hEq13_19_18 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨19, by omega⟩ ⟨18, by omega⟩) = true := by
  have h1 : wNum ⟨19, by omega⟩ ⟨18, by omega⟩ = vecAt 19 18 wVec134 := rfl
  rw [h1]; exact hEq13_19_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_19_23_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 19 23 wVec138) = true := by decide
lemma hEq13_19_23 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨19, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨19, by omega⟩ ⟨23, by omega⟩ = vecAt 19 23 wVec138 := rfl
  rw [h1]; exact hEq13_19_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_17_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 17 wVec142) = true := by decide
lemma hEq13_20_17 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨17, by omega⟩ = vecAt 20 17 wVec142 := rfl
  rw [h1]; exact hEq13_20_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_15_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 21 15 wVec146) = true := by decide
lemma hEq13_21_15 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨15, by omega⟩ = vecAt 21 15 wVec146 := rfl
  rw [h1]; exact hEq13_21_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_20_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 21 20 wVec150) = true := by decide
lemma hEq13_21_20 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨20, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨20, by omega⟩ = vecAt 21 20 wVec150 := rfl
  rw [h1]; exact hEq13_21_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_24_raw : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 21 24 wVec154) = true := by decide
lemma hEq13_21_24 : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨24, by omega⟩ = vecAt 21 24 wVec154 := rfl
  rw [h1]; exact hEq13_21_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_19_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 22 19 wVec158) = true := by decide
lemma hEq13_22_19 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨19, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨19, by omega⟩ = vecAt 22 19 wVec158 := rfl
  rw [h1]; exact hEq13_22_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_27_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 22 27 wVec162) = true := by decide
lemma hEq13_22_27 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨27, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨27, by omega⟩ = vecAt 22 27 wVec162 := rfl
  rw [h1]; exact hEq13_22_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_23_22_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 23 22 wVec166) = true := by decide
lemma hEq13_23_22 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨23, by omega⟩ ⟨22, by omega⟩) = true := by
  have h1 : wNum ⟨23, by omega⟩ ⟨22, by omega⟩ = vecAt 23 22 wVec166 := rfl
  rw [h1]; exact hEq13_23_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_23_26_raw : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 23 26 wVec170) = true := by decide
lemma hEq13_23_26 : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨23, by omega⟩ ⟨26, by omega⟩) = true := by
  have h1 : wNum ⟨23, by omega⟩ ⟨26, by omega⟩ = vecAt 23 26 wVec170 := rfl
  rw [h1]; exact hEq13_23_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_24_29_raw : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 24 29 wVec174) = true := by decide
lemma hEq13_24_29 : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨24, by omega⟩ ⟨29, by omega⟩) = true := by
  have h1 : wNum ⟨24, by omega⟩ ⟨29, by omega⟩ = vecAt 24 29 wVec174 := rfl
  rw [h1]; exact hEq13_24_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_24_raw : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 25 24 wVec178) = true := by decide
lemma hEq13_25_24 : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨24, by omega⟩ = vecAt 25 24 wVec178 := rfl
  rw [h1]; exact hEq13_25_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_28_raw : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 25 28 wVec182) = true := by decide
lemma hEq13_25_28 : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨28, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨28, by omega⟩ = vecAt 25 28 wVec182 := rfl
  rw [h1]; exact hEq13_25_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_21_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 21 wVec186) = true := by decide
lemma hEq13_26_21 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨21, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨21, by omega⟩ = vecAt 26 21 wVec186 := rfl
  rw [h1]; exact hEq13_26_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_29_raw : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 29 wVec190) = true := by decide
lemma hEq13_26_29 : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨29, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨29, by omega⟩ = vecAt 26 29 wVec190 := rfl
  rw [h1]; exact hEq13_26_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_24_raw : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 27 24 wVec194) = true := by decide
lemma hEq13_27_24 : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨24, by omega⟩ = vecAt 27 24 wVec194 := rfl
  rw [h1]; exact hEq13_27_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_28_raw : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 27 28 wVec198) = true := by decide
lemma hEq13_27_28 : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨28, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨28, by omega⟩ = vecAt 27 28 wVec198 := rfl
  rw [h1]; exact hEq13_27_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_33_raw : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 27 33 wVec202) = true := by decide
lemma hEq13_27_33 : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨33, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨33, by omega⟩ = vecAt 27 33 wVec202 := rfl
  rw [h1]; exact hEq13_27_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_29_raw : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 29 wVec206) = true := by decide
lemma hEq13_28_29 : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨29, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨29, by omega⟩ = vecAt 28 29 wVec206 := rfl
  rw [h1]; exact hEq13_28_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_29_25_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 29 25 wVec210) = true := by decide
lemma hEq13_29_25 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨29, by omega⟩ ⟨25, by omega⟩) = true := by
  have h1 : wNum ⟨29, by omega⟩ ⟨25, by omega⟩ = vecAt 29 25 wVec210 := rfl
  rw [h1]; exact hEq13_29_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_29_29_raw : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 29 29 wVec214) = true := by decide
lemma hEq13_29_29 : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨29, by omega⟩ ⟨29, by omega⟩) = true := by
  have h1 : wNum ⟨29, by omega⟩ ⟨29, by omega⟩ = vecAt 29 29 wVec214 := rfl
  rw [h1]; exact hEq13_29_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_30_27_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 30 27 wVec218) = true := by decide
lemma hEq13_30_27 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨30, by omega⟩ ⟨27, by omega⟩) = true := by
  have h1 : wNum ⟨30, by omega⟩ ⟨27, by omega⟩ = vecAt 30 27 wVec218 := rfl
  rw [h1]; exact hEq13_30_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_31_31_raw : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 31 31 wVec222) = true := by decide
lemma hEq13_31_31 : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨31, by omega⟩ ⟨31, by omega⟩) = true := by
  have h1 : wNum ⟨31, by omega⟩ ⟨31, by omega⟩ = vecAt 31 31 wVec222 := rfl
  rw [h1]; exact hEq13_31_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_33_28_raw : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 33 28 wVec226) = true := by decide
lemma hEq13_33_28 : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨33, by omega⟩ ⟨28, by omega⟩) = true := by
  have h1 : wNum ⟨33, by omega⟩ ⟨28, by omega⟩ = vecAt 33 28 wVec226 := rfl
  rw [h1]; exact hEq13_33_28_raw

end PIQEC.Lower.N33
