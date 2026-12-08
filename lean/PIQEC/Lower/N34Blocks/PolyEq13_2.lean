import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_0_5_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩] (vecAt 0 5 wVec2) = true := by decide
lemma hEq13_0_5 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩] (wNum ⟨0, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨0, by omega⟩ ⟨5, by omega⟩ = vecAt 0 5 wVec2 := rfl
  rw [h1]; exact hEq13_0_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_1_4_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] (vecAt 1 4 wVec6) = true := by decide
lemma hEq13_1_4 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] (wNum ⟨1, by omega⟩ ⟨4, by omega⟩) = true := by
  have h1 : wNum ⟨1, by omega⟩ ⟨4, by omega⟩ = vecAt 1 4 wVec6 := rfl
  rw [h1]; exact hEq13_1_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_2_3_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] (vecAt 2 3 wVec10) = true := by decide
lemma hEq13_2_3 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] (wNum ⟨2, by omega⟩ ⟨3, by omega⟩) = true := by
  have h1 : wNum ⟨2, by omega⟩ ⟨3, by omega⟩ = vecAt 2 3 wVec10 := rfl
  rw [h1]; exact hEq13_2_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_2_7_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 2 7 wVec14) = true := by decide
lemma hEq13_2_7 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨2, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨2, by omega⟩ ⟨7, by omega⟩ = vecAt 2 7 wVec14 := rfl
  rw [h1]; exact hEq13_2_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_3_4_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 3 4 wVec18) = true := by decide
lemma hEq13_3_4 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨3, by omega⟩ ⟨4, by omega⟩) = true := by
  have h1 : wNum ⟨3, by omega⟩ ⟨4, by omega⟩ = vecAt 3 4 wVec18 := rfl
  rw [h1]; exact hEq13_3_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_4_2_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 4 2 wVec22) = true := by decide
lemma hEq13_4_2 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨4, by omega⟩ ⟨2, by omega⟩) = true := by
  have h1 : wNum ⟨4, by omega⟩ ⟨2, by omega⟩ = vecAt 4 2 wVec22 := rfl
  rw [h1]; exact hEq13_4_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_4_7_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 4 7 wVec26) = true := by decide
lemma hEq13_4_7 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨4, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨4, by omega⟩ ⟨7, by omega⟩ = vecAt 4 7 wVec26 := rfl
  rw [h1]; exact hEq13_4_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_5_2_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 5 2 wVec30) = true := by decide
lemma hEq13_5_2 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨5, by omega⟩ ⟨2, by omega⟩) = true := by
  have h1 : wNum ⟨5, by omega⟩ ⟨2, by omega⟩ = vecAt 5 2 wVec30 := rfl
  rw [h1]; exact hEq13_5_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_1_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 1 wVec34) = true := by decide
lemma hEq13_6_1 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨1, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨1, by omega⟩ = vecAt 6 1 wVec34 := rfl
  rw [h1]; exact hEq13_6_1_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_5_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 5 wVec38) = true := by decide
lemma hEq13_6_5 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨5, by omega⟩ = vecAt 6 5 wVec38 := rfl
  rw [h1]; exact hEq13_6_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_9_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 9 wVec42) = true := by decide
lemma hEq13_6_9 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨9, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨9, by omega⟩ = vecAt 6 9 wVec42 := rfl
  rw [h1]; exact hEq13_6_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_7_4_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 7 4 wVec46) = true := by decide
lemma hEq13_7_4 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨7, by omega⟩ ⟨4, by omega⟩) = true := by
  have h1 : wNum ⟨7, by omega⟩ ⟨4, by omega⟩ = vecAt 7 4 wVec46 := rfl
  rw [h1]; exact hEq13_7_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_7_12_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 7 12 wVec50) = true := by decide
lemma hEq13_7_12 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨7, by omega⟩ ⟨12, by omega⟩) = true := by
  have h1 : wNum ⟨7, by omega⟩ ⟨12, by omega⟩ = vecAt 7 12 wVec50 := rfl
  rw [h1]; exact hEq13_7_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_6_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 6 wVec54) = true := by decide
lemma hEq13_8_6 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨6, by omega⟩ = vecAt 8 6 wVec54 := rfl
  rw [h1]; exact hEq13_8_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_10_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 10 wVec58) = true := by decide
lemma hEq13_8_10 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨10, by omega⟩ = vecAt 8 10 wVec58 := rfl
  rw [h1]; exact hEq13_8_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_4_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 9 4 wVec62) = true := by decide
lemma hEq13_9_4 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨4, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨4, by omega⟩ = vecAt 9 4 wVec62 := rfl
  rw [h1]; exact hEq13_9_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_12_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 9 12 wVec66) = true := by decide
lemma hEq13_9_12 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨12, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨12, by omega⟩ = vecAt 9 12 wVec66 := rfl
  rw [h1]; exact hEq13_9_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_10_7_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 10 7 wVec70) = true := by decide
lemma hEq13_10_7 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨10, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨10, by omega⟩ ⟨7, by omega⟩ = vecAt 10 7 wVec70 := rfl
  rw [h1]; exact hEq13_10_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_10_11_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 10 11 wVec74) = true := by decide
lemma hEq13_10_11 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨10, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨10, by omega⟩ ⟨11, by omega⟩ = vecAt 10 11 wVec74 := rfl
  rw [h1]; exact hEq13_10_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_10_16_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 10 16 wVec78) = true := by decide
lemma hEq13_10_16 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨10, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨10, by omega⟩ ⟨16, by omega⟩ = vecAt 10 16 wVec78 := rfl
  rw [h1]; exact hEq13_10_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_12_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 12 wVec82) = true := by decide
lemma hEq13_11_12 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨12, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨12, by omega⟩ = vecAt 11 12 wVec82 := rfl
  rw [h1]; exact hEq13_11_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_7_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 7 wVec86) = true := by decide
lemma hEq13_12_7 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨7, by omega⟩ = vecAt 12 7 wVec86 := rfl
  rw [h1]; exact hEq13_12_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_11_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 11 wVec90) = true := by decide
lemma hEq13_12_11 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨11, by omega⟩ = vecAt 12 11 wVec90 := rfl
  rw [h1]; exact hEq13_12_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_15_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 15 wVec94) = true := by decide
lemma hEq13_12_15 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨15, by omega⟩ = vecAt 12 15 wVec94 := rfl
  rw [h1]; exact hEq13_12_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_8_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 8 wVec98) = true := by decide
lemma hEq13_13_8 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨8, by omega⟩ = vecAt 13 8 wVec98 := rfl
  rw [h1]; exact hEq13_13_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_16_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 16 wVec102) = true := by decide
lemma hEq13_13_16 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨16, by omega⟩ = vecAt 13 16 wVec102 := rfl
  rw [h1]; exact hEq13_13_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_14_11_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 14 11 wVec106) = true := by decide
lemma hEq13_14_11 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨14, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨14, by omega⟩ ⟨11, by omega⟩ = vecAt 14 11 wVec106 := rfl
  rw [h1]; exact hEq13_14_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_14_15_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 14 15 wVec110) = true := by decide
lemma hEq13_14_15 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨14, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨14, by omega⟩ ⟨15, by omega⟩ = vecAt 14 15 wVec110 := rfl
  rw [h1]; exact hEq13_14_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_14_20_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 14 20 wVec114) = true := by decide
lemma hEq13_14_20 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨14, by omega⟩ ⟨20, by omega⟩) = true := by
  have h1 : wNum ⟨14, by omega⟩ ⟨20, by omega⟩ = vecAt 14 20 wVec114 := rfl
  rw [h1]; exact hEq13_14_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_15_16_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 15 16 wVec118) = true := by decide
lemma hEq13_15_16 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨15, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨15, by omega⟩ ⟨16, by omega⟩ = vecAt 15 16 wVec118 := rfl
  rw [h1]; exact hEq13_15_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_13_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 13 wVec122) = true := by decide
lemma hEq13_16_13 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨13, by omega⟩ = vecAt 16 13 wVec122 := rfl
  rw [h1]; exact hEq13_16_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_17_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 17 wVec126) = true := by decide
lemma hEq13_16_17 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨17, by omega⟩ = vecAt 16 17 wVec126 := rfl
  rw [h1]; exact hEq13_16_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_21_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 21 wVec130) = true := by decide
lemma hEq13_16_21 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨21, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨21, by omega⟩ = vecAt 16 21 wVec130 := rfl
  rw [h1]; exact hEq13_16_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_18_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 17 18 wVec134) = true := by decide
lemma hEq13_17_18 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨18, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨18, by omega⟩ = vecAt 17 18 wVec134 := rfl
  rw [h1]; exact hEq13_17_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_15_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 15 wVec138) = true := by decide
lemma hEq13_18_15 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨15, by omega⟩ = vecAt 18 15 wVec138 := rfl
  rw [h1]; exact hEq13_18_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_19_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 19 wVec142) = true := by decide
lemma hEq13_18_19 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨19, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨19, by omega⟩ = vecAt 18 19 wVec142 := rfl
  rw [h1]; exact hEq13_18_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_23_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 23 wVec146) = true := by decide
lemma hEq13_18_23 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨23, by omega⟩ = vecAt 18 23 wVec146 := rfl
  rw [h1]; exact hEq13_18_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_19_20_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 19 20 wVec150) = true := by decide
lemma hEq13_19_20 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨19, by omega⟩ ⟨20, by omega⟩) = true := by
  have h1 : wNum ⟨19, by omega⟩ ⟨20, by omega⟩ = vecAt 19 20 wVec150 := rfl
  rw [h1]; exact hEq13_19_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_16_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 16 wVec154) = true := by decide
lemma hEq13_20_16 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨16, by omega⟩ = vecAt 20 16 wVec154 := rfl
  rw [h1]; exact hEq13_20_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_20_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 20 wVec158) = true := by decide
lemma hEq13_20_20 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨20, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨20, by omega⟩ = vecAt 20 20 wVec158 := rfl
  rw [h1]; exact hEq13_20_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_24_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 24 wVec162) = true := by decide
lemma hEq13_20_24 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨24, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨24, by omega⟩ = vecAt 20 24 wVec162 := rfl
  rw [h1]; exact hEq13_20_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_22_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 21 22 wVec166) = true := by decide
lemma hEq13_21_22 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨22, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨22, by omega⟩ = vecAt 21 22 wVec166 := rfl
  rw [h1]; exact hEq13_21_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_17_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 22 17 wVec170) = true := by decide
lemma hEq13_22_17 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨17, by omega⟩ = vecAt 22 17 wVec170 := rfl
  rw [h1]; exact hEq13_22_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_21_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 22 21 wVec174) = true := by decide
lemma hEq13_22_21 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨21, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨21, by omega⟩ = vecAt 22 21 wVec174 := rfl
  rw [h1]; exact hEq13_22_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_26_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 22 26 wVec178) = true := by decide
lemma hEq13_22_26 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨26, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨26, by omega⟩ = vecAt 22 26 wVec178 := rfl
  rw [h1]; exact hEq13_22_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_23_22_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 23 22 wVec182) = true := by decide
lemma hEq13_23_22 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨23, by omega⟩ ⟨22, by omega⟩) = true := by
  have h1 : wNum ⟨23, by omega⟩ ⟨22, by omega⟩ = vecAt 23 22 wVec182 := rfl
  rw [h1]; exact hEq13_23_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_24_22_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 24 22 wVec186) = true := by decide
lemma hEq13_24_22 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨24, by omega⟩ ⟨22, by omega⟩) = true := by
  have h1 : wNum ⟨24, by omega⟩ ⟨22, by omega⟩ = vecAt 24 22 wVec186 := rfl
  rw [h1]; exact hEq13_24_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_24_26_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 24 26 wVec190) = true := by decide
lemma hEq13_24_26 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨24, by omega⟩ ⟨26, by omega⟩) = true := by
  have h1 : wNum ⟨24, by omega⟩ ⟨26, by omega⟩ = vecAt 24 26 wVec190 := rfl
  rw [h1]; exact hEq13_24_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_22_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 25 22 wVec194) = true := by decide
lemma hEq13_25_22 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨22, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨22, by omega⟩ = vecAt 25 22 wVec194 := rfl
  rw [h1]; exact hEq13_25_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_30_raw : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 25 30 wVec198) = true := by decide
lemma hEq13_25_30 : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨30, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨30, by omega⟩ = vecAt 25 30 wVec198 := rfl
  rw [h1]; exact hEq13_25_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_23_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 23 wVec202) = true := by decide
lemma hEq13_26_23 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨23, by omega⟩ = vecAt 26 23 wVec202 := rfl
  rw [h1]; exact hEq13_26_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_27_raw : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 27 wVec206) = true := by decide
lemma hEq13_26_27 : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨27, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨27, by omega⟩ = vecAt 26 27 wVec206 := rfl
  rw [h1]; exact hEq13_26_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_32_raw : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 26 32 wVec210) = true := by decide
lemma hEq13_26_32 : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨32, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨32, by omega⟩ = vecAt 26 32 wVec210 := rfl
  rw [h1]; exact hEq13_26_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_28_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 27 28 wVec214) = true := by decide
lemma hEq13_27_28 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨28, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨28, by omega⟩ = vecAt 27 28 wVec214 := rfl
  rw [h1]; exact hEq13_27_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_26_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 26 wVec218) = true := by decide
lemma hEq13_28_26 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨26, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨26, by omega⟩ = vecAt 28 26 wVec218 := rfl
  rw [h1]; exact hEq13_28_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_30_raw : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 30 wVec222) = true := by decide
lemma hEq13_28_30 : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨30, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨30, by omega⟩ = vecAt 28 30 wVec222 := rfl
  rw [h1]; exact hEq13_28_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_34_raw : checkPolyL3LinB 34 ⟨34, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 28 34 wVec226) = true := by decide
lemma hEq13_28_34 : checkPolyL3LinB 34 ⟨34, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨34, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨34, by omega⟩ = vecAt 28 34 wVec226 := rfl
  rw [h1]; exact hEq13_28_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_29_30_raw : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 29 30 wVec230) = true := by decide
lemma hEq13_29_30 : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨29, by omega⟩ ⟨30, by omega⟩) = true := by
  have h1 : wNum ⟨29, by omega⟩ ⟨30, by omega⟩ = vecAt 29 30 wVec230 := rfl
  rw [h1]; exact hEq13_29_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_30_28_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 30 28 wVec234) = true := by decide
lemma hEq13_30_28 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨30, by omega⟩ ⟨28, by omega⟩) = true := by
  have h1 : wNum ⟨30, by omega⟩ ⟨28, by omega⟩ = vecAt 30 28 wVec234 := rfl
  rw [h1]; exact hEq13_30_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_31_30_raw : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 31 30 wVec238) = true := by decide
lemma hEq13_31_30 : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨31, by omega⟩ ⟨30, by omega⟩) = true := by
  have h1 : wNum ⟨31, by omega⟩ ⟨30, by omega⟩ = vecAt 31 30 wVec238 := rfl
  rw [h1]; exact hEq13_31_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_32_28_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 32 28 wVec242) = true := by decide
lemma hEq13_32_28 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨32, by omega⟩ ⟨28, by omega⟩) = true := by
  have h1 : wNum ⟨32, by omega⟩ ⟨28, by omega⟩ = vecAt 32 28 wVec242 := rfl
  rw [h1]; exact hEq13_32_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_32_34_raw : checkPolyL3LinB 34 ⟨34, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 32 34 wVec246) = true := by decide
lemma hEq13_32_34 : checkPolyL3LinB 34 ⟨34, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨32, by omega⟩ ⟨34, by omega⟩) = true := by
  have h1 : wNum ⟨32, by omega⟩ ⟨34, by omega⟩ = vecAt 32 34 wVec246 := rfl
  rw [h1]; exact hEq13_32_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_34_30_raw : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 34 30 wVec250) = true := by decide
lemma hEq13_34_30 : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨34, by omega⟩ ⟨30, by omega⟩) = true := by
  have h1 : wNum ⟨34, by omega⟩ ⟨30, by omega⟩ = vecAt 34 30 wVec250 := rfl
  rw [h1]; exact hEq13_34_30_raw

end PIQEC.Lower.N34
