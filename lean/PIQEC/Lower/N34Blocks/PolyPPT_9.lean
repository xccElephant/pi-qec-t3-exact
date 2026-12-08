import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_18_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨18, by omega⟩ + vecAt 0 18 uVec9 J) = true := by decide
lemma hPPT_even_0_18 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨18, by omega⟩ + uNum ⟨0, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨18, by omega⟩ = vecAt 0 18 uVec9 := rfl
  rw [h1]; exact hPPT_even_0_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_18_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨18, by omega⟩ - vecAt 0 18 uVec9 J) = true := by decide
lemma hPPT_odd_0_18 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨18, by omega⟩ - uNum ⟨0, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨18, by omega⟩ = vecAt 0 18 uVec9 := rfl
  rw [h1]; exact hPPT_odd_0_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_7_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨7, by omega⟩ + vecAt 1 7 uVec21 J) = true := by decide
lemma hPPT_even_1_7 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨7, by omega⟩ + uNum ⟨1, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨7, by omega⟩ = vecAt 1 7 uVec21 := rfl
  rw [h1]; exact hPPT_even_1_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_7_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨7, by omega⟩ - vecAt 1 7 uVec21 J) = true := by decide
lemma hPPT_odd_1_7 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨7, by omega⟩ - uNum ⟨1, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨7, by omega⟩ = vecAt 1 7 uVec21 := rfl
  rw [h1]; exact hPPT_odd_1_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_31_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨31, by omega⟩ + vecAt 1 31 uVec33 J) = true := by decide
lemma hPPT_even_1_31 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨31, by omega⟩ + uNum ⟨1, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨31, by omega⟩ = vecAt 1 31 uVec33 := rfl
  rw [h1]; exact hPPT_even_1_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_31_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨31, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨31, by omega⟩ - vecAt 1 31 uVec33 J) = true := by decide
lemma hPPT_odd_1_31 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨31, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨31, by omega⟩ - uNum ⟨1, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨31, by omega⟩ = vecAt 1 31 uVec33 := rfl
  rw [h1]; exact hPPT_odd_1_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_22_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨22, by omega⟩ + vecAt 2 22 uVec45 J) = true := by decide
lemma hPPT_even_2_22 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨22, by omega⟩ + uNum ⟨2, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨22, by omega⟩ = vecAt 2 22 uVec45 := rfl
  rw [h1]; exact hPPT_even_2_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_22_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨22, by omega⟩ - vecAt 2 22 uVec45 J) = true := by decide
lemma hPPT_odd_2_22 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨22, by omega⟩ - uNum ⟨2, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨22, by omega⟩ = vecAt 2 22 uVec45 := rfl
  rw [h1]; exact hPPT_odd_2_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_13_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨13, by omega⟩ + vecAt 3 13 uVec57 J) = true := by decide
lemma hPPT_even_3_13 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨13, by omega⟩ + uNum ⟨3, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨13, by omega⟩ = vecAt 3 13 uVec57 := rfl
  rw [h1]; exact hPPT_even_3_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_13_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨13, by omega⟩ - vecAt 3 13 uVec57 J) = true := by decide
lemma hPPT_odd_3_13 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨13, by omega⟩ - uNum ⟨3, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨13, by omega⟩ = vecAt 3 13 uVec57 := rfl
  rw [h1]; exact hPPT_odd_3_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_6_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨6, by omega⟩ + vecAt 4 6 uVec69 J) = true := by decide
lemma hPPT_even_4_6 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨6, by omega⟩ + uNum ⟨4, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨6, by omega⟩ = vecAt 4 6 uVec69 := rfl
  rw [h1]; exact hPPT_even_4_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_6_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨6, by omega⟩ - vecAt 4 6 uVec69 J) = true := by decide
lemma hPPT_odd_4_6 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨6, by omega⟩ - uNum ⟨4, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨6, by omega⟩ = vecAt 4 6 uVec69 := rfl
  rw [h1]; exact hPPT_odd_4_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_30_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨30, by omega⟩ + vecAt 4 30 uVec81 J) = true := by decide
lemma hPPT_even_4_30 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨30, by omega⟩ + uNum ⟨4, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨30, by omega⟩ = vecAt 4 30 uVec81 := rfl
  rw [h1]; exact hPPT_even_4_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_30_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨30, by omega⟩ - vecAt 4 30 uVec81 J) = true := by decide
lemma hPPT_odd_4_30 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨30, by omega⟩ - uNum ⟨4, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨30, by omega⟩ = vecAt 4 30 uVec81 := rfl
  rw [h1]; exact hPPT_odd_4_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_23_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨23, by omega⟩ + vecAt 5 23 uVec93 J) = true := by decide
lemma hPPT_even_5_23 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨23, by omega⟩ + uNum ⟨5, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨23, by omega⟩ = vecAt 5 23 uVec93 := rfl
  rw [h1]; exact hPPT_even_5_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_23_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨23, by omega⟩ - vecAt 5 23 uVec93 J) = true := by decide
lemma hPPT_odd_5_23 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨23, by omega⟩ - uNum ⟨5, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨23, by omega⟩ = vecAt 5 23 uVec93 := rfl
  rw [h1]; exact hPPT_odd_5_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_18_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨18, by omega⟩ + vecAt 6 18 uVec105 J) = true := by decide
lemma hPPT_even_6_18 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨18, by omega⟩ + uNum ⟨6, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨18, by omega⟩ = vecAt 6 18 uVec105 := rfl
  rw [h1]; exact hPPT_even_6_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_18_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨18, by omega⟩ - vecAt 6 18 uVec105 J) = true := by decide
lemma hPPT_odd_6_18 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨18, by omega⟩ - uNum ⟨6, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨18, by omega⟩ = vecAt 6 18 uVec105 := rfl
  rw [h1]; exact hPPT_odd_6_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_13_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨13, by omega⟩ + vecAt 7 13 uVec117 J) = true := by decide
lemma hPPT_even_7_13 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨13, by omega⟩ + uNum ⟨7, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨13, by omega⟩ = vecAt 7 13 uVec117 := rfl
  rw [h1]; exact hPPT_even_7_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_13_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨13, by omega⟩ - vecAt 7 13 uVec117 J) = true := by decide
lemma hPPT_odd_7_13 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨13, by omega⟩ - uNum ⟨7, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨13, by omega⟩ = vecAt 7 13 uVec117 := rfl
  rw [h1]; exact hPPT_odd_7_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_10_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨10, by omega⟩ + vecAt 8 10 uVec129 J) = true := by decide
lemma hPPT_even_8_10 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨10, by omega⟩ + uNum ⟨8, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨10, by omega⟩ = vecAt 8 10 uVec129 := rfl
  rw [h1]; exact hPPT_even_8_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_10_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨10, by omega⟩ - vecAt 8 10 uVec129 J) = true := by decide
lemma hPPT_odd_8_10 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨10, by omega⟩ - uNum ⟨8, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨10, by omega⟩ = vecAt 8 10 uVec129 := rfl
  rw [h1]; exact hPPT_odd_8_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_34_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨34, by omega⟩ + vecAt 8 34 uVec141 J) = true := by decide
lemma hPPT_even_8_34 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨34, by omega⟩ + uNum ⟨8, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨34, by omega⟩ = vecAt 8 34 uVec141 := rfl
  rw [h1]; exact hPPT_even_8_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_34_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨34, by omega⟩ - vecAt 8 34 uVec141 J) = true := by decide
lemma hPPT_odd_8_34 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨34, by omega⟩ - uNum ⟨8, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨34, by omega⟩ = vecAt 8 34 uVec141 := rfl
  rw [h1]; exact hPPT_odd_8_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_31_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨31, by omega⟩ + vecAt 9 31 uVec153 J) = true := by decide
lemma hPPT_even_9_31 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨31, by omega⟩ + uNum ⟨9, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨31, by omega⟩ = vecAt 9 31 uVec153 := rfl
  rw [h1]; exact hPPT_even_9_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_31_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨31, by omega⟩ - vecAt 9 31 uVec153 J) = true := by decide
lemma hPPT_odd_9_31 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨31, by omega⟩ - uNum ⟨9, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨31, by omega⟩ = vecAt 9 31 uVec153 := rfl
  rw [h1]; exact hPPT_odd_9_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_30_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨30, by omega⟩ + vecAt 10 30 uVec165 J) = true := by decide
lemma hPPT_even_10_30 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨30, by omega⟩ + uNum ⟨10, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨30, by omega⟩ = vecAt 10 30 uVec165 := rfl
  rw [h1]; exact hPPT_even_10_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_30_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨30, by omega⟩ - vecAt 10 30 uVec165 J) = true := by decide
lemma hPPT_odd_10_30 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨30, by omega⟩ - uNum ⟨10, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨30, by omega⟩ = vecAt 10 30 uVec165 := rfl
  rw [h1]; exact hPPT_odd_10_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_29_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨29, by omega⟩ + vecAt 11 29 uVec177 J) = true := by decide
lemma hPPT_even_11_29 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨29, by omega⟩ + uNum ⟨11, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨29, by omega⟩ = vecAt 11 29 uVec177 := rfl
  rw [h1]; exact hPPT_even_11_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_29_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨29, by omega⟩ - vecAt 11 29 uVec177 J) = true := by decide
lemma hPPT_odd_11_29 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨29, by omega⟩ - uNum ⟨11, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨29, by omega⟩ = vecAt 11 29 uVec177 := rfl
  rw [h1]; exact hPPT_odd_11_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_30_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨30, by omega⟩ + vecAt 12 30 uVec189 J) = true := by decide
lemma hPPT_even_12_30 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨30, by omega⟩ + uNum ⟨12, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨30, by omega⟩ = vecAt 12 30 uVec189 := rfl
  rw [h1]; exact hPPT_even_12_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_30_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨30, by omega⟩ - vecAt 12 30 uVec189 J) = true := by decide
lemma hPPT_odd_12_30 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨30, by omega⟩ - uNum ⟨12, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨30, by omega⟩ = vecAt 12 30 uVec189 := rfl
  rw [h1]; exact hPPT_odd_12_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_31_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨31, by omega⟩ + vecAt 13 31 uVec201 J) = true := by decide
lemma hPPT_even_13_31 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨31, by omega⟩ + uNum ⟨13, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨31, by omega⟩ = vecAt 13 31 uVec201 := rfl
  rw [h1]; exact hPPT_even_13_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_31_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨31, by omega⟩ - vecAt 13 31 uVec201 J) = true := by decide
lemma hPPT_odd_13_31 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨31, by omega⟩ - uNum ⟨13, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨31, by omega⟩ = vecAt 13 31 uVec201 := rfl
  rw [h1]; exact hPPT_odd_13_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_34_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨34, by omega⟩ + vecAt 14 34 uVec213 J) = true := by decide
lemma hPPT_even_14_34 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨34, by omega⟩ + uNum ⟨14, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨34, by omega⟩ = vecAt 14 34 uVec213 := rfl
  rw [h1]; exact hPPT_even_14_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_34_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨34, by omega⟩ - vecAt 14 34 uVec213 J) = true := by decide
lemma hPPT_odd_14_34 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨34, by omega⟩ - uNum ⟨14, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨34, by omega⟩ = vecAt 14 34 uVec213 := rfl
  rw [h1]; exact hPPT_odd_14_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_18_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨18, by omega⟩ + vecAt 16 18 uVec225 J) = true := by decide
lemma hPPT_even_16_18 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨18, by omega⟩ + uNum ⟨16, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨18, by omega⟩ = vecAt 16 18 uVec225 := rfl
  rw [h1]; exact hPPT_even_16_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_18_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨18, by omega⟩ - vecAt 16 18 uVec225 J) = true := by decide
lemma hPPT_odd_16_18 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨18, by omega⟩ - uNum ⟨16, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨18, by omega⟩ = vecAt 16 18 uVec225 := rfl
  rw [h1]; exact hPPT_odd_16_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_23_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨23, by omega⟩ + vecAt 17 23 uVec237 J) = true := by decide
lemma hPPT_even_17_23 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨23, by omega⟩ + uNum ⟨17, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨23, by omega⟩ = vecAt 17 23 uVec237 := rfl
  rw [h1]; exact hPPT_even_17_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_23_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨23, by omega⟩ - vecAt 17 23 uVec237 J) = true := by decide
lemma hPPT_odd_17_23 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨23, by omega⟩ - uNum ⟨17, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨23, by omega⟩ = vecAt 17 23 uVec237 := rfl
  rw [h1]; exact hPPT_odd_17_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_30_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨30, by omega⟩ + vecAt 18 30 uVec249 J) = true := by decide
lemma hPPT_even_18_30 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨30, by omega⟩ + uNum ⟨18, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨30, by omega⟩ = vecAt 18 30 uVec249 := rfl
  rw [h1]; exact hPPT_even_18_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_30_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨30, by omega⟩ - vecAt 18 30 uVec249 J) = true := by decide
lemma hPPT_odd_18_30 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨30, by omega⟩ - uNum ⟨18, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨30, by omega⟩ = vecAt 18 30 uVec249 := rfl
  rw [h1]; exact hPPT_odd_18_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_20_22_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨22, by omega⟩ + vecAt 20 22 uVec261 J) = true := by decide
lemma hPPT_even_20_22 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨22, by omega⟩ + uNum ⟨20, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨22, by omega⟩ = vecAt 20 22 uVec261 := rfl
  rw [h1]; exact hPPT_even_20_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_20_22_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨22, by omega⟩ - vecAt 20 22 uVec261 J) = true := by decide
lemma hPPT_odd_20_22 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨22, by omega⟩ - uNum ⟨20, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨22, by omega⟩ = vecAt 20 22 uVec261 := rfl
  rw [h1]; exact hPPT_odd_20_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_21_31_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨31, by omega⟩ + vecAt 21 31 uVec273 J) = true := by decide
lemma hPPT_even_21_31 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨31, by omega⟩ + uNum ⟨21, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨31, by omega⟩ = vecAt 21 31 uVec273 := rfl
  rw [h1]; exact hPPT_even_21_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_21_31_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨31, by omega⟩ - vecAt 21 31 uVec273 J) = true := by decide
lemma hPPT_odd_21_31 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨31, by omega⟩ - uNum ⟨21, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨31, by omega⟩ = vecAt 21 31 uVec273 := rfl
  rw [h1]; exact hPPT_odd_21_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_23_29_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨29, by omega⟩ + vecAt 23 29 uVec285 J) = true := by decide
lemma hPPT_even_23_29 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨29, by omega⟩ + uNum ⟨23, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨29, by omega⟩ = vecAt 23 29 uVec285 := rfl
  rw [h1]; exact hPPT_even_23_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_23_29_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨29, by omega⟩ - vecAt 23 29 uVec285 J) = true := by decide
lemma hPPT_odd_23_29 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨29, by omega⟩ - uNum ⟨23, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨29, by omega⟩ = vecAt 23 29 uVec285 := rfl
  rw [h1]; exact hPPT_odd_23_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_25_31_raw : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨31, by omega⟩ + vecAt 25 31 uVec297 J) = true := by decide
lemma hPPT_even_25_31 : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨31, by omega⟩ + uNum ⟨25, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨31, by omega⟩ = vecAt 25 31 uVec297 := rfl
  rw [h1]; exact hPPT_even_25_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_25_31_raw : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨31, by omega⟩ - vecAt 25 31 uVec297 J) = true := by decide
lemma hPPT_odd_25_31 : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨31, by omega⟩ - uNum ⟨25, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨31, by omega⟩ = vecAt 25 31 uVec297 := rfl
  rw [h1]; exact hPPT_odd_25_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_28_30_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨30, by omega⟩ + vecAt 28 30 uVec309 J) = true := by decide
lemma hPPT_even_28_30 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨30, by omega⟩ + uNum ⟨28, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨28, by omega⟩ ⟨30, by omega⟩ = vecAt 28 30 uVec309 := rfl
  rw [h1]; exact hPPT_even_28_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_28_30_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨30, by omega⟩ - vecAt 28 30 uVec309 J) = true := by decide
lemma hPPT_odd_28_30 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨30, by omega⟩ - uNum ⟨28, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨28, by omega⟩ ⟨30, by omega⟩ = vecAt 28 30 uVec309 := rfl
  rw [h1]; exact hPPT_odd_28_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_32_34_raw : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨32, by omega⟩ ⟨34, by omega⟩ + vecAt 32 34 uVec321 J) = true := by decide
lemma hPPT_even_32_34 : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨32, by omega⟩ ⟨34, by omega⟩ + uNum ⟨32, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨32, by omega⟩ ⟨34, by omega⟩ = vecAt 32 34 uVec321 := rfl
  rw [h1]; exact hPPT_even_32_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_32_34_raw : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨32, by omega⟩ ⟨34, by omega⟩ - vecAt 32 34 uVec321 J) = true := by decide
lemma hPPT_odd_32_34 : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨32, by omega⟩ ⟨34, by omega⟩ - uNum ⟨32, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨32, by omega⟩ ⟨34, by omega⟩ = vecAt 32 34 uVec321 := rfl
  rw [h1]; exact hPPT_odd_32_34_raw

end PIQEC.Lower.N34
