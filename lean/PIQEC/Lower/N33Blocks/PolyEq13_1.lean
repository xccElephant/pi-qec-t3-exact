import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_0_5_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩] (vecAt 0 5 wVec1) = true := by decide
lemma hEq13_0_5 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩] (wNum ⟨0, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨0, by omega⟩ ⟨5, by omega⟩ = vecAt 0 5 wVec1 := rfl
  rw [h1]; exact hEq13_0_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_1_4_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] (vecAt 1 4 wVec5) = true := by decide
lemma hEq13_1_4 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] (wNum ⟨1, by omega⟩ ⟨4, by omega⟩) = true := by
  have h1 : wNum ⟨1, by omega⟩ ⟨4, by omega⟩ = vecAt 1 4 wVec5 := rfl
  rw [h1]; exact hEq13_1_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_2_1_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] (vecAt 2 1 wVec9) = true := by decide
lemma hEq13_2_1 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] (wNum ⟨2, by omega⟩ ⟨1, by omega⟩) = true := by
  have h1 : wNum ⟨2, by omega⟩ ⟨1, by omega⟩ = vecAt 2 1 wVec9 := rfl
  rw [h1]; exact hEq13_2_1_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_3_0_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩] (vecAt 3 0 wVec13) = true := by decide
lemma hEq13_3_0 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩] (wNum ⟨3, by omega⟩ ⟨0, by omega⟩) = true := by
  have h1 : wNum ⟨3, by omega⟩ ⟨0, by omega⟩ = vecAt 3 0 wVec13 := rfl
  rw [h1]; exact hEq13_3_0_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_3_4_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 3 4 wVec17) = true := by decide
lemma hEq13_3_4 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨3, by omega⟩ ⟨4, by omega⟩) = true := by
  have h1 : wNum ⟨3, by omega⟩ ⟨4, by omega⟩ = vecAt 3 4 wVec17 := rfl
  rw [h1]; exact hEq13_3_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_4_3_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 4 3 wVec21) = true := by decide
lemma hEq13_4_3 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨4, by omega⟩ ⟨3, by omega⟩) = true := by
  have h1 : wNum ⟨4, by omega⟩ ⟨3, by omega⟩ = vecAt 4 3 wVec21 := rfl
  rw [h1]; exact hEq13_4_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_5_2_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 5 2 wVec25) = true := by decide
lemma hEq13_5_2 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨5, by omega⟩ ⟨2, by omega⟩) = true := by
  have h1 : wNum ⟨5, by omega⟩ ⟨2, by omega⟩ = vecAt 5 2 wVec25 := rfl
  rw [h1]; exact hEq13_5_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_5_6_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 5 6 wVec29) = true := by decide
lemma hEq13_5_6 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨5, by omega⟩ ⟨6, by omega⟩) = true := by
  have h1 : wNum ⟨5, by omega⟩ ⟨6, by omega⟩ = vecAt 5 6 wVec29 := rfl
  rw [h1]; exact hEq13_5_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_5_10_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 5 10 wVec33) = true := by decide
lemma hEq13_5_10 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨5, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨5, by omega⟩ ⟨10, by omega⟩ = vecAt 5 10 wVec33 := rfl
  rw [h1]; exact hEq13_5_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_6_7_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 6 7 wVec37) = true := by decide
lemma hEq13_6_7 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨6, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨6, by omega⟩ ⟨7, by omega⟩ = vecAt 6 7 wVec37 := rfl
  rw [h1]; exact hEq13_6_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_7_5_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 7 5 wVec41) = true := by decide
lemma hEq13_7_5 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨7, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨7, by omega⟩ ⟨5, by omega⟩ = vecAt 7 5 wVec41 := rfl
  rw [h1]; exact hEq13_7_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_7_9_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 7 9 wVec45) = true := by decide
lemma hEq13_7_9 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨7, by omega⟩ ⟨9, by omega⟩) = true := by
  have h1 : wNum ⟨7, by omega⟩ ⟨9, by omega⟩ = vecAt 7 9 wVec45 := rfl
  rw [h1]; exact hEq13_7_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_3_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 3 wVec49) = true := by decide
lemma hEq13_8_3 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨3, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨3, by omega⟩ = vecAt 8 3 wVec49 := rfl
  rw [h1]; exact hEq13_8_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_8_11_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 8 11 wVec53) = true := by decide
lemma hEq13_8_11 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨8, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨8, by omega⟩ ⟨11, by omega⟩ = vecAt 8 11 wVec53 := rfl
  rw [h1]; exact hEq13_8_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_7_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 9 7 wVec57) = true := by decide
lemma hEq13_9_7 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨7, by omega⟩ = vecAt 9 7 wVec57 := rfl
  rw [h1]; exact hEq13_9_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_9_11_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 9 11 wVec61) = true := by decide
lemma hEq13_9_11 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨9, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨9, by omega⟩ ⟨11, by omega⟩ = vecAt 9 11 wVec61 := rfl
  rw [h1]; exact hEq13_9_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_10_5_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 10 5 wVec65) = true := by decide
lemma hEq13_10_5 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨10, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨10, by omega⟩ ⟨5, by omega⟩ = vecAt 10 5 wVec65 := rfl
  rw [h1]; exact hEq13_10_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_5_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 11 5 wVec69) = true := by decide
lemma hEq13_11_5 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨5, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨5, by omega⟩ = vecAt 11 5 wVec69 := rfl
  rw [h1]; exact hEq13_11_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_9_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 9 wVec73) = true := by decide
lemma hEq13_11_9 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨9, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨9, by omega⟩ = vecAt 11 9 wVec73 := rfl
  rw [h1]; exact hEq13_11_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_11_13_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 11 13 wVec77) = true := by decide
lemma hEq13_11_13 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨11, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨11, by omega⟩ ⟨13, by omega⟩ = vecAt 11 13 wVec77 := rfl
  rw [h1]; exact hEq13_11_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_7_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 7 wVec81) = true := by decide
lemma hEq13_12_7 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨7, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨7, by omega⟩ = vecAt 12 7 wVec81 := rfl
  rw [h1]; exact hEq13_12_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_12_17_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 12 17 wVec85) = true := by decide
lemma hEq13_12_17 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨12, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨12, by omega⟩ ⟨17, by omega⟩ = vecAt 12 17 wVec85 := rfl
  rw [h1]; exact hEq13_12_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_11_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 11 wVec89) = true := by decide
lemma hEq13_13_11 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨11, by omega⟩ = vecAt 13 11 wVec89 := rfl
  rw [h1]; exact hEq13_13_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_13_15_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 13 15 wVec93) = true := by decide
lemma hEq13_13_15 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨13, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨13, by omega⟩ ⟨15, by omega⟩ = vecAt 13 15 wVec93 := rfl
  rw [h1]; exact hEq13_13_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_14_9_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 14 9 wVec97) = true := by decide
lemma hEq13_14_9 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨14, by omega⟩ ⟨9, by omega⟩) = true := by
  have h1 : wNum ⟨14, by omega⟩ ⟨9, by omega⟩ = vecAt 14 9 wVec97 := rfl
  rw [h1]; exact hEq13_14_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_15_10_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 15 10 wVec101) = true := by decide
lemma hEq13_15_10 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨15, by omega⟩ ⟨10, by omega⟩) = true := by
  have h1 : wNum ⟨15, by omega⟩ ⟨10, by omega⟩ = vecAt 15 10 wVec101 := rfl
  rw [h1]; exact hEq13_15_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_15_15_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 15 15 wVec105) = true := by decide
lemma hEq13_15_15 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨15, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨15, by omega⟩ ⟨15, by omega⟩ = vecAt 15 15 wVec105 := rfl
  rw [h1]; exact hEq13_15_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_11_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 11 wVec109) = true := by decide
lemma hEq13_16_11 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨11, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨11, by omega⟩ = vecAt 16 11 wVec109 := rfl
  rw [h1]; exact hEq13_16_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_16_19_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 16 19 wVec113) = true := by decide
lemma hEq13_16_19 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨16, by omega⟩ ⟨19, by omega⟩) = true := by
  have h1 : wNum ⟨16, by omega⟩ ⟨19, by omega⟩ = vecAt 16 19 wVec113 := rfl
  rw [h1]; exact hEq13_16_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_15_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 17 15 wVec117) = true := by decide
lemma hEq13_17_15 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨15, by omega⟩ = vecAt 17 15 wVec117 := rfl
  rw [h1]; exact hEq13_17_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_17_19_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 17 19 wVec121) = true := by decide
lemma hEq13_17_19 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨17, by omega⟩ ⟨19, by omega⟩) = true := by
  have h1 : wNum ⟨17, by omega⟩ ⟨19, by omega⟩ = vecAt 17 19 wVec121 := rfl
  rw [h1]; exact hEq13_17_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_13_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 13 wVec125) = true := by decide
lemma hEq13_18_13 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨13, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨13, by omega⟩ = vecAt 18 13 wVec125 := rfl
  rw [h1]; exact hEq13_18_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_18_21_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 18 21 wVec129) = true := by decide
lemma hEq13_18_21 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨18, by omega⟩ ⟨21, by omega⟩) = true := by
  have h1 : wNum ⟨18, by omega⟩ ⟨21, by omega⟩ = vecAt 18 21 wVec129 := rfl
  rw [h1]; exact hEq13_18_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_19_17_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 19 17 wVec133) = true := by decide
lemma hEq13_19_17 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨19, by omega⟩ ⟨17, by omega⟩) = true := by
  have h1 : wNum ⟨19, by omega⟩ ⟨17, by omega⟩ = vecAt 19 17 wVec133 := rfl
  rw [h1]; exact hEq13_19_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_19_22_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 19 22 wVec137) = true := by decide
lemma hEq13_19_22 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨19, by omega⟩ ⟨22, by omega⟩) = true := by
  have h1 : wNum ⟨19, by omega⟩ ⟨22, by omega⟩ = vecAt 19 22 wVec137 := rfl
  rw [h1]; exact hEq13_19_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_15_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 15 wVec141) = true := by decide
lemma hEq13_20_15 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨15, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨15, by omega⟩ = vecAt 20 15 wVec141 := rfl
  rw [h1]; exact hEq13_20_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_20_23_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 20 23 wVec145) = true := by decide
lemma hEq13_20_23 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨20, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨20, by omega⟩ ⟨23, by omega⟩ = vecAt 20 23 wVec145 := rfl
  rw [h1]; exact hEq13_20_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_19_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 21 19 wVec149) = true := by decide
lemma hEq13_21_19 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨19, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨19, by omega⟩ = vecAt 21 19 wVec149 := rfl
  rw [h1]; exact hEq13_21_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_23_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 21 23 wVec153) = true := by decide
lemma hEq13_21_23 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨23, by omega⟩ = vecAt 21 23 wVec153 := rfl
  rw [h1]; exact hEq13_21_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_21_27_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 21 27 wVec157) = true := by decide
lemma hEq13_21_27 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨21, by omega⟩ ⟨27, by omega⟩) = true := by
  have h1 : wNum ⟨21, by omega⟩ ⟨27, by omega⟩ = vecAt 21 27 wVec157 := rfl
  rw [h1]; exact hEq13_21_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_22_25_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 22 25 wVec161) = true := by decide
lemma hEq13_22_25 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨22, by omega⟩ ⟨25, by omega⟩) = true := by
  have h1 : wNum ⟨22, by omega⟩ ⟨25, by omega⟩ = vecAt 22 25 wVec161 := rfl
  rw [h1]; exact hEq13_22_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_23_21_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 23 21 wVec165) = true := by decide
lemma hEq13_23_21 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨23, by omega⟩ ⟨21, by omega⟩) = true := by
  have h1 : wNum ⟨23, by omega⟩ ⟨21, by omega⟩ = vecAt 23 21 wVec165 := rfl
  rw [h1]; exact hEq13_23_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_23_25_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 23 25 wVec169) = true := by decide
lemma hEq13_23_25 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨23, by omega⟩ ⟨25, by omega⟩) = true := by
  have h1 : wNum ⟨23, by omega⟩ ⟨25, by omega⟩ = vecAt 23 25 wVec169 := rfl
  rw [h1]; exact hEq13_23_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_24_23_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 24 23 wVec173) = true := by decide
lemma hEq13_24_23 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨24, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨24, by omega⟩ ⟨23, by omega⟩ = vecAt 24 23 wVec173 := rfl
  rw [h1]; exact hEq13_24_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_23_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 25 23 wVec177) = true := by decide
lemma hEq13_25_23 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨23, by omega⟩ = vecAt 25 23 wVec177 := rfl
  rw [h1]; exact hEq13_25_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_27_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 25 27 wVec181) = true := by decide
lemma hEq13_25_27 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨27, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨27, by omega⟩ = vecAt 25 27 wVec181 := rfl
  rw [h1]; exact hEq13_25_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_25_31_raw : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 25 31 wVec185) = true := by decide
lemma hEq13_25_31 : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨25, by omega⟩ ⟨31, by omega⟩) = true := by
  have h1 : wNum ⟨25, by omega⟩ ⟨31, by omega⟩ = vecAt 25 31 wVec185 := rfl
  rw [h1]; exact hEq13_25_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_26_27_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 26 27 wVec189) = true := by decide
lemma hEq13_26_27 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨26, by omega⟩ ⟨27, by omega⟩) = true := by
  have h1 : wNum ⟨26, by omega⟩ ⟨27, by omega⟩ = vecAt 26 27 wVec189 := rfl
  rw [h1]; exact hEq13_26_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_23_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 27 23 wVec193) = true := by decide
lemma hEq13_27_23 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨23, by omega⟩ = vecAt 27 23 wVec193 := rfl
  rw [h1]; exact hEq13_27_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_27_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 27 27 wVec197) = true := by decide
lemma hEq13_27_27 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨27, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨27, by omega⟩ = vecAt 27 27 wVec197 := rfl
  rw [h1]; exact hEq13_27_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_27_32_raw : checkPolyL3LinB 33 ⟨32, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 27 32 wVec201) = true := by decide
lemma hEq13_27_32 : checkPolyL3LinB 33 ⟨32, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨27, by omega⟩ ⟨32, by omega⟩) = true := by
  have h1 : wNum ⟨27, by omega⟩ ⟨32, by omega⟩ = vecAt 27 32 wVec201 := rfl
  rw [h1]; exact hEq13_27_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_28_27_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 28 27 wVec205) = true := by decide
lemma hEq13_28_27 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨28, by omega⟩ ⟨27, by omega⟩) = true := by
  have h1 : wNum ⟨28, by omega⟩ ⟨27, by omega⟩ = vecAt 28 27 wVec205 := rfl
  rw [h1]; exact hEq13_28_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_29_23_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (vecAt 29 23 wVec209) = true := by decide
lemma hEq13_29_23 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (wNum ⟨29, by omega⟩ ⟨23, by omega⟩) = true := by
  have h1 : wNum ⟨29, by omega⟩ ⟨23, by omega⟩ = vecAt 29 23 wVec209 := rfl
  rw [h1]; exact hEq13_29_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_29_28_raw : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 29 28 wVec213) = true := by decide
lemma hEq13_29_28 : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨29, by omega⟩ ⟨28, by omega⟩) = true := by
  have h1 : wNum ⟨29, by omega⟩ ⟨28, by omega⟩ = vecAt 29 28 wVec213 := rfl
  rw [h1]; exact hEq13_29_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_30_25_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 30 25 wVec217) = true := by decide
lemma hEq13_30_25 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨30, by omega⟩ ⟨25, by omega⟩) = true := by
  have h1 : wNum ⟨30, by omega⟩ ⟨25, by omega⟩ = vecAt 30 25 wVec217 := rfl
  rw [h1]; exact hEq13_30_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_31_29_raw : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 31 29 wVec221) = true := by decide
lemma hEq13_31_29 : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨31, by omega⟩ ⟨29, by omega⟩) = true := by
  have h1 : wNum ⟨31, by omega⟩ ⟨29, by omega⟩ = vecAt 31 29 wVec221 := rfl
  rw [h1]; exact hEq13_31_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma hEq13_32_33_raw : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (vecAt 32 33 wVec225) = true := by decide
lemma hEq13_32_33 : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] (wNum ⟨32, by omega⟩ ⟨33, by omega⟩) = true := by
  have h1 : wNum ⟨32, by omega⟩ ⟨33, by omega⟩ = vecAt 32 33 wVec225 := rfl
  rw [h1]; exact hEq13_32_33_raw

end PIQEC.Lower.N33
