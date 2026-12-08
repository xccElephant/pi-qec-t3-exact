import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_0_2_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩] (vecAt 0 2 wVec1) = true := by decide
lemma hEq13_0_2 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩] (wNum ⟨0, by omega⟩ ⟨2, by omega⟩) = true := by
  have h1 : wNum ⟨0, by omega⟩ ⟨2, by omega⟩ = vecAt 0 2 wVec1 := rfl
  rw [h1]; exact hEq13_0_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_1_2_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] (vecAt 1 2 wVec5) = true := by decide
lemma hEq13_1_2 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] (wNum ⟨1, by omega⟩ ⟨2, by omega⟩) = true := by
  have h1 : wNum ⟨1, by omega⟩ ⟨2, by omega⟩ = vecAt 1 2 wVec5 := rfl
  rw [h1]; exact hEq13_1_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_2_2_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] (vecAt 2 2 wVec9) = true := by decide
lemma hEq13_2_2 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] (wNum ⟨2, by omega⟩ ⟨2, by omega⟩) = true := by
  have h1 : wNum ⟨2, by omega⟩ ⟨2, by omega⟩ = vecAt 2 2 wVec9 := rfl
  rw [h1]; exact hEq13_2_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_2_6_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 2 6 wVec13) = true := by decide
lemma hEq13_2_6 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨2, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨2, by omega⟩ ⟨6, by omega⟩ = vecAt 2 6 wVec13 := rfl
  rw [h1]; exact hEq13_2_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_3_2_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] (vecAt 3 2 wVec17) = true := by decide
lemma hEq13_3_2 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] (wNum ⟨3, by omega⟩ ⟨2, by omega⟩) = true := by
  have h1 : wNum ⟨3, by omega⟩ ⟨2, by omega⟩ = vecAt 3 2 wVec17 := rfl
  rw [h1]; exact hEq13_3_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_4_1_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] (vecAt 4 1 wVec21) = true := by decide
lemma hEq13_4_1 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] (wNum ⟨4, by omega⟩ ⟨1, by omega⟩) = true := by
  have h1 : wNum ⟨4, by omega⟩ ⟨1, by omega⟩ = vecAt 4 1 wVec21 := rfl
  rw [h1]; exact hEq13_4_1_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_4_6_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 4 6 wVec25) = true := by decide
lemma hEq13_4_6 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨4, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨4, by omega⟩ ⟨6, by omega⟩ = vecAt 4 6 wVec25 := rfl
  rw [h1]; exact hEq13_4_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_4_10_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 4 10 wVec29) = true := by decide
lemma hEq13_4_10 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨4, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨4, by omega⟩ ⟨10, by omega⟩ = vecAt 4 10 wVec29 := rfl
  rw [h1]; exact hEq13_4_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_5_8_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 5 8 wVec33) = true := by decide
lemma hEq13_5_8 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨5, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨5, by omega⟩ ⟨8, by omega⟩ = vecAt 5 8 wVec33 := rfl
  rw [h1]; exact hEq13_5_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_4_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 4 wVec37) = true := by decide
lemma hEq13_6_4 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨4, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨4, by omega⟩ = vecAt 6 4 wVec37 := rfl
  rw [h1]; exact hEq13_6_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_8_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 8 wVec41) = true := by decide
lemma hEq13_6_8 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨8, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨8, by omega⟩ = vecAt 6 8 wVec41 := rfl
  rw [h1]; exact hEq13_6_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_7_2_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 7 2 wVec45) = true := by decide
lemma hEq13_7_2 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨7, by omega⟩ ⟨2, by omega⟩) = true := by
  have h1 : wNum ⟨7, by omega⟩ ⟨2, by omega⟩ = vecAt 7 2 wVec45 := rfl
  rw [h1]; exact hEq13_7_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_7_10_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 7 10 wVec49) = true := by decide
lemma hEq13_7_10 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨7, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨7, by omega⟩ ⟨10, by omega⟩ = vecAt 7 10 wVec49 := rfl
  rw [h1]; exact hEq13_7_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_5_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 5 wVec53) = true := by decide
lemma hEq13_8_5 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨5, by omega⟩ = vecAt 8 5 wVec53 := rfl
  rw [h1]; exact hEq13_8_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_9_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 9 wVec57) = true := by decide
lemma hEq13_8_9 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨9, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨9, by omega⟩ = vecAt 8 9 wVec57 := rfl
  rw [h1]; exact hEq13_8_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_13_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 13 wVec61) = true := by decide
lemma hEq13_8_13 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨13, by omega⟩ = vecAt 8 13 wVec61 := rfl
  rw [h1]; exact hEq13_8_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_10_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 9 10 wVec65) = true := by decide
lemma hEq13_9_10 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨10, by omega⟩ = vecAt 9 10 wVec65 := rfl
  rw [h1]; exact hEq13_9_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_10_6_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 10 6 wVec69) = true := by decide
lemma hEq13_10_6 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨10, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨10, by omega⟩ ⟨6, by omega⟩ = vecAt 10 6 wVec69 := rfl
  rw [h1]; exact hEq13_10_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_10_10_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 10 10 wVec73) = true := by decide
lemma hEq13_10_10 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨10, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨10, by omega⟩ ⟨10, by omega⟩ = vecAt 10 10 wVec73 := rfl
  rw [h1]; exact hEq13_10_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_10_15_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 10 15 wVec77) = true := by decide
lemma hEq13_10_15 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨10, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨10, by omega⟩ ⟨15, by omega⟩ = vecAt 10 15 wVec77 := rfl
  rw [h1]; exact hEq13_10_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_10_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 10 wVec81) = true := by decide
lemma hEq13_11_10 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨10, by omega⟩ = vecAt 11 10 wVec81 := rfl
  rw [h1]; exact hEq13_11_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_6_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 12 6 wVec85) = true := by decide
lemma hEq13_12_6 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨6, by omega⟩ = vecAt 12 6 wVec85 := rfl
  rw [h1]; exact hEq13_12_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_10_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 10 wVec89) = true := by decide
lemma hEq13_12_10 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨10, by omega⟩ = vecAt 12 10 wVec89 := rfl
  rw [h1]; exact hEq13_12_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_14_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 14 wVec93) = true := by decide
lemma hEq13_12_14 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨14, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨14, by omega⟩ = vecAt 12 14 wVec93 := rfl
  rw [h1]; exact hEq13_12_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_18_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 12 18 wVec97) = true := by decide
lemma hEq13_12_18 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨18, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨18, by omega⟩ = vecAt 12 18 wVec97 := rfl
  rw [h1]; exact hEq13_12_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_14_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 14 wVec101) = true := by decide
lemma hEq13_13_14 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨14, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨14, by omega⟩ = vecAt 13 14 wVec101 := rfl
  rw [h1]; exact hEq13_13_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_14_10_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 14 10 wVec105) = true := by decide
lemma hEq13_14_10 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨14, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨14, by omega⟩ ⟨10, by omega⟩ = vecAt 14 10 wVec105 := rfl
  rw [h1]; exact hEq13_14_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_14_14_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 14 14 wVec109) = true := by decide
lemma hEq13_14_14 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨14, by omega⟩ ⟨14, by omega⟩) = true := by
  have h1 : wNum ⟨14, by omega⟩ ⟨14, by omega⟩ = vecAt 14 14 wVec109 := rfl
  rw [h1]; exact hEq13_14_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_14_19_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 14 19 wVec113) = true := by decide
lemma hEq13_14_19 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨14, by omega⟩ ⟨19, by omega⟩) = true := by
  have h1 : wNum ⟨14, by omega⟩ ⟨19, by omega⟩ = vecAt 14 19 wVec113 := rfl
  rw [h1]; exact hEq13_14_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_15_14_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 15 14 wVec117) = true := by decide
lemma hEq13_15_14 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨15, by omega⟩ ⟨14, by omega⟩) = true := by
  have h1 : wNum ⟨15, by omega⟩ ⟨14, by omega⟩ = vecAt 15 14 wVec117 := rfl
  rw [h1]; exact hEq13_15_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_12_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 12 wVec121) = true := by decide
lemma hEq13_16_12 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨12, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨12, by omega⟩ = vecAt 16 12 wVec121 := rfl
  rw [h1]; exact hEq13_16_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_16_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 16 wVec125) = true := by decide
lemma hEq13_16_16 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨16, by omega⟩ = vecAt 16 16 wVec125 := rfl
  rw [h1]; exact hEq13_16_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_20_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 20 wVec129) = true := by decide
lemma hEq13_16_20 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨20, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨20, by omega⟩ = vecAt 16 20 wVec129 := rfl
  rw [h1]; exact hEq13_16_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_16_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 17 16 wVec133) = true := by decide
lemma hEq13_17_16 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨16, by omega⟩ = vecAt 17 16 wVec133 := rfl
  rw [h1]; exact hEq13_17_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_14_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 14 wVec137) = true := by decide
lemma hEq13_18_14 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨14, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨14, by omega⟩ = vecAt 18 14 wVec137 := rfl
  rw [h1]; exact hEq13_18_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_18_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 18 wVec141) = true := by decide
lemma hEq13_18_18 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨18, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨18, by omega⟩ = vecAt 18 18 wVec141 := rfl
  rw [h1]; exact hEq13_18_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_22_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 22 wVec145) = true := by decide
lemma hEq13_18_22 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨22, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨22, by omega⟩ = vecAt 18 22 wVec145 := rfl
  rw [h1]; exact hEq13_18_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_19_18_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 19 18 wVec149) = true := by decide
lemma hEq13_19_18 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨19, by omega⟩ ⟨18, by omega⟩) = true := by
  have h1 : wNum ⟨19, by omega⟩ ⟨18, by omega⟩ = vecAt 19 18 wVec149 := rfl
  rw [h1]; exact hEq13_19_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_15_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 15 wVec153) = true := by decide
lemma hEq13_20_15 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨15, by omega⟩ = vecAt 20 15 wVec153 := rfl
  rw [h1]; exact hEq13_20_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_19_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 19 wVec157) = true := by decide
lemma hEq13_20_19 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨19, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨19, by omega⟩ = vecAt 20 19 wVec157 := rfl
  rw [h1]; exact hEq13_20_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_23_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 23 wVec161) = true := by decide
lemma hEq13_20_23 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨23, by omega⟩ = vecAt 20 23 wVec161 := rfl
  rw [h1]; exact hEq13_20_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_20_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 21 20 wVec165) = true := by decide
lemma hEq13_21_20 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨20, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨20, by omega⟩ = vecAt 21 20 wVec165 := rfl
  rw [h1]; exact hEq13_21_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_16_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 22 16 wVec169) = true := by decide
lemma hEq13_22_16 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨16, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨16, by omega⟩ = vecAt 22 16 wVec169 := rfl
  rw [h1]; exact hEq13_22_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_20_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 22 20 wVec173) = true := by decide
lemma hEq13_22_20 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨20, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨20, by omega⟩ = vecAt 22 20 wVec173 := rfl
  rw [h1]; exact hEq13_22_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_25_raw : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 22 25 wVec177) = true := by decide
lemma hEq13_22_25 : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨25, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨25, by omega⟩ = vecAt 22 25 wVec177 := rfl
  rw [h1]; exact hEq13_22_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_23_20_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 23 20 wVec181) = true := by decide
lemma hEq13_23_20 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨23, by omega⟩ ⟨20, by omega⟩) = true := by
  have h1 : wNum ⟨23, by omega⟩ ⟨20, by omega⟩ = vecAt 23 20 wVec181 := rfl
  rw [h1]; exact hEq13_23_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_24_21_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 24 21 wVec185) = true := by decide
lemma hEq13_24_21 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨24, by omega⟩ ⟨21, by omega⟩) = true := by
  have h1 : wNum ⟨24, by omega⟩ ⟨21, by omega⟩ = vecAt 24 21 wVec185 := rfl
  rw [h1]; exact hEq13_24_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_24_25_raw : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 24 25 wVec189) = true := by decide
lemma hEq13_24_25 : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨24, by omega⟩ ⟨25, by omega⟩) = true := by
  have h1 : wNum ⟨24, by omega⟩ ⟨25, by omega⟩ = vecAt 24 25 wVec189 := rfl
  rw [h1]; exact hEq13_24_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_24_29_raw : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 24 29 wVec193) = true := by decide
lemma hEq13_24_29 : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨24, by omega⟩ ⟨29, by omega⟩) = true := by
  have h1 : wNum ⟨24, by omega⟩ ⟨29, by omega⟩ = vecAt 24 29 wVec193 := rfl
  rw [h1]; exact hEq13_24_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_28_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 25 28 wVec197) = true := by decide
lemma hEq13_25_28 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨28, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨28, by omega⟩ = vecAt 25 28 wVec197 := rfl
  rw [h1]; exact hEq13_25_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_22_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 22 wVec201) = true := by decide
lemma hEq13_26_22 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨22, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨22, by omega⟩ = vecAt 26 22 wVec201 := rfl
  rw [h1]; exact hEq13_26_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_26_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 26 wVec205) = true := by decide
lemma hEq13_26_26 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨26, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨26, by omega⟩ = vecAt 26 26 wVec205 := rfl
  rw [h1]; exact hEq13_26_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_31_raw : checkPolyL3LinB 34 ⟨31, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 31 wVec209) = true := by decide
lemma hEq13_26_31 : checkPolyL3LinB 34 ⟨31, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨31, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨31, by omega⟩ = vecAt 26 31 wVec209 := rfl
  rw [h1]; exact hEq13_26_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_26_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 27 26 wVec213) = true := by decide
lemma hEq13_27_26 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨26, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨26, by omega⟩ = vecAt 27 26 wVec213 := rfl
  rw [h1]; exact hEq13_27_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_25_raw : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 25 wVec217) = true := by decide
lemma hEq13_28_25 : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨25, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨25, by omega⟩ = vecAt 28 25 wVec217 := rfl
  rw [h1]; exact hEq13_28_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_29_raw : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 29 wVec221) = true := by decide
lemma hEq13_28_29 : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨29, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨29, by omega⟩ = vecAt 28 29 wVec221 := rfl
  rw [h1]; exact hEq13_28_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_33_raw : checkPolyL3LinB 34 ⟨33, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 33 wVec225) = true := by decide
lemma hEq13_28_33 : checkPolyL3LinB 34 ⟨33, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨33, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨33, by omega⟩ = vecAt 28 33 wVec225 := rfl
  rw [h1]; exact hEq13_28_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_29_28_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 29 28 wVec229) = true := by decide
lemma hEq13_29_28 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨29, by omega⟩ ⟨28, by omega⟩) = true := by
  have h1 : wNum ⟨29, by omega⟩ ⟨28, by omega⟩ = vecAt 29 28 wVec229 := rfl
  rw [h1]; exact hEq13_29_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_30_26_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 30 26 wVec233) = true := by decide
lemma hEq13_30_26 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨30, by omega⟩ ⟨26, by omega⟩) = true := by
  have h1 : wNum ⟨30, by omega⟩ ⟨26, by omega⟩ = vecAt 30 26 wVec233 := rfl
  rw [h1]; exact hEq13_30_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_30_32_raw : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 30 32 wVec237) = true := by decide
lemma hEq13_30_32 : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨30, by omega⟩ ⟨32, by omega⟩) = true := by
  have h1 : wNum ⟨30, by omega⟩ ⟨32, by omega⟩ = vecAt 30 32 wVec237 := rfl
  rw [h1]; exact hEq13_30_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_32_27_raw : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 32 27 wVec241) = true := by decide
lemma hEq13_32_27 : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨32, by omega⟩ ⟨27, by omega⟩) = true := by
  have h1 : wNum ⟨32, by omega⟩ ⟨27, by omega⟩ = vecAt 32 27 wVec241 := rfl
  rw [h1]; exact hEq13_32_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_32_32_raw : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 32 32 wVec245) = true := by decide
lemma hEq13_32_32 : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨32, by omega⟩ ⟨32, by omega⟩) = true := by
  have h1 : wNum ⟨32, by omega⟩ ⟨32, by omega⟩ = vecAt 32 32 wVec245 := rfl
  rw [h1]; exact hEq13_32_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_34_29_raw : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 34 29 wVec249) = true := by decide
lemma hEq13_34_29 : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨34, by omega⟩ ⟨29, by omega⟩) = true := by
  have h1 : wNum ⟨34, by omega⟩ ⟨29, by omega⟩ = vecAt 34 29 wVec249 := rfl
  rw [h1]; exact hEq13_34_29_raw

end PIQEC.Lower.N34
