import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_2_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨2, by omega⟩ + vecAt 0 2 uVec1 J) = true := by decide
lemma hPPT_even_0_2 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨2, by omega⟩ + uNum ⟨0, by omega⟩ ⟨2, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨2, by omega⟩ = vecAt 0 2 uVec1 := rfl
  rw [h1]; exact hPPT_even_0_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_2_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨2, by omega⟩ - vecAt 0 2 uVec1 J) = true := by decide
lemma hPPT_odd_0_2 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨2, by omega⟩ - uNum ⟨0, by omega⟩ ⟨2, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨2, by omega⟩ = vecAt 0 2 uVec1 := rfl
  rw [h1]; exact hPPT_odd_0_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_26_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨26, by omega⟩ + vecAt 0 26 uVec13 J) = true := by decide
lemma hPPT_even_0_26 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨26, by omega⟩ + uNum ⟨0, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨26, by omega⟩ = vecAt 0 26 uVec13 := rfl
  rw [h1]; exact hPPT_even_0_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_26_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨26, by omega⟩ - vecAt 0 26 uVec13 J) = true := by decide
lemma hPPT_odd_0_26 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨26, by omega⟩ - uNum ⟨0, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨26, by omega⟩ = vecAt 0 26 uVec13 := rfl
  rw [h1]; exact hPPT_odd_0_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_15_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨15, by omega⟩ + vecAt 1 15 uVec25 J) = true := by decide
lemma hPPT_even_1_15 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨15, by omega⟩ + uNum ⟨1, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨15, by omega⟩ = vecAt 1 15 uVec25 := rfl
  rw [h1]; exact hPPT_even_1_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_15_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨15, by omega⟩ - vecAt 1 15 uVec25 J) = true := by decide
lemma hPPT_odd_1_15 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨15, by omega⟩ - uNum ⟨1, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨15, by omega⟩ = vecAt 1 15 uVec25 := rfl
  rw [h1]; exact hPPT_odd_1_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_6_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨6, by omega⟩ + vecAt 2 6 uVec37 J) = true := by decide
lemma hPPT_even_2_6 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨6, by omega⟩ + uNum ⟨2, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨6, by omega⟩ = vecAt 2 6 uVec37 := rfl
  rw [h1]; exact hPPT_even_2_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_6_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨6, by omega⟩ - vecAt 2 6 uVec37 J) = true := by decide
lemma hPPT_odd_2_6 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨6, by omega⟩ - uNum ⟨2, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨6, by omega⟩ = vecAt 2 6 uVec37 := rfl
  rw [h1]; exact hPPT_odd_2_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_30_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨30, by omega⟩ + vecAt 2 30 uVec49 J) = true := by decide
lemma hPPT_even_2_30 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨30, by omega⟩ + uNum ⟨2, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨30, by omega⟩ = vecAt 2 30 uVec49 := rfl
  rw [h1]; exact hPPT_even_2_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_30_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨30, by omega⟩ - vecAt 2 30 uVec49 J) = true := by decide
lemma hPPT_odd_2_30 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨30, by omega⟩ - uNum ⟨2, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨30, by omega⟩ = vecAt 2 30 uVec49 := rfl
  rw [h1]; exact hPPT_odd_2_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_21_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨21, by omega⟩ + vecAt 3 21 uVec61 J) = true := by decide
lemma hPPT_even_3_21 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨21, by omega⟩ + uNum ⟨3, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨21, by omega⟩ = vecAt 3 21 uVec61 := rfl
  rw [h1]; exact hPPT_even_3_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_21_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨21, by omega⟩ - vecAt 3 21 uVec61 J) = true := by decide
lemma hPPT_odd_3_21 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨21, by omega⟩ - uNum ⟨3, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨21, by omega⟩ = vecAt 3 21 uVec61 := rfl
  rw [h1]; exact hPPT_odd_3_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_14_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨14, by omega⟩ + vecAt 4 14 uVec73 J) = true := by decide
lemma hPPT_even_4_14 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨14, by omega⟩ + uNum ⟨4, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨14, by omega⟩ = vecAt 4 14 uVec73 := rfl
  rw [h1]; exact hPPT_even_4_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_14_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨14, by omega⟩ - vecAt 4 14 uVec73 J) = true := by decide
lemma hPPT_odd_4_14 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨14, by omega⟩ - uNum ⟨4, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨14, by omega⟩ = vecAt 4 14 uVec73 := rfl
  rw [h1]; exact hPPT_odd_4_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_7_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨7, by omega⟩ + vecAt 5 7 uVec85 J) = true := by decide
lemma hPPT_even_5_7 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨7, by omega⟩ + uNum ⟨5, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨7, by omega⟩ = vecAt 5 7 uVec85 := rfl
  rw [h1]; exact hPPT_even_5_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_7_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨7, by omega⟩ - vecAt 5 7 uVec85 J) = true := by decide
lemma hPPT_odd_5_7 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨7, by omega⟩ - uNum ⟨5, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨7, by omega⟩ = vecAt 5 7 uVec85 := rfl
  rw [h1]; exact hPPT_odd_5_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_31_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨31, by omega⟩ + vecAt 5 31 uVec97 J) = true := by decide
lemma hPPT_even_5_31 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨31, by omega⟩ + uNum ⟨5, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨31, by omega⟩ = vecAt 5 31 uVec97 := rfl
  rw [h1]; exact hPPT_even_5_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_31_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨31, by omega⟩ - vecAt 5 31 uVec97 J) = true := by decide
lemma hPPT_odd_5_31 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨31, by omega⟩ - uNum ⟨5, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨31, by omega⟩ = vecAt 5 31 uVec97 := rfl
  rw [h1]; exact hPPT_odd_5_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_26_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨26, by omega⟩ + vecAt 6 26 uVec109 J) = true := by decide
lemma hPPT_even_6_26 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨26, by omega⟩ + uNum ⟨6, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨26, by omega⟩ = vecAt 6 26 uVec109 := rfl
  rw [h1]; exact hPPT_even_6_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_26_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨26, by omega⟩ - vecAt 6 26 uVec109 J) = true := by decide
lemma hPPT_odd_6_26 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨26, by omega⟩ - uNum ⟨6, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨26, by omega⟩ = vecAt 6 26 uVec109 := rfl
  rw [h1]; exact hPPT_odd_6_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_21_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨21, by omega⟩ + vecAt 7 21 uVec121 J) = true := by decide
lemma hPPT_even_7_21 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨21, by omega⟩ + uNum ⟨7, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨21, by omega⟩ = vecAt 7 21 uVec121 := rfl
  rw [h1]; exact hPPT_even_7_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_21_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨21, by omega⟩ - vecAt 7 21 uVec121 J) = true := by decide
lemma hPPT_odd_7_21 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨21, by omega⟩ - uNum ⟨7, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨21, by omega⟩ = vecAt 7 21 uVec121 := rfl
  rw [h1]; exact hPPT_odd_7_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_18_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨18, by omega⟩ + vecAt 8 18 uVec133 J) = true := by decide
lemma hPPT_even_8_18 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨18, by omega⟩ + uNum ⟨8, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨18, by omega⟩ = vecAt 8 18 uVec133 := rfl
  rw [h1]; exact hPPT_even_8_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_18_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨18, by omega⟩ - vecAt 8 18 uVec133 J) = true := by decide
lemma hPPT_odd_8_18 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨18, by omega⟩ - uNum ⟨8, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨18, by omega⟩ = vecAt 8 18 uVec133 := rfl
  rw [h1]; exact hPPT_odd_8_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_15_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨15, by omega⟩ + vecAt 9 15 uVec145 J) = true := by decide
lemma hPPT_even_9_15 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨15, by omega⟩ + uNum ⟨9, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨15, by omega⟩ = vecAt 9 15 uVec145 := rfl
  rw [h1]; exact hPPT_even_9_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_15_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨15, by omega⟩ - vecAt 9 15 uVec145 J) = true := by decide
lemma hPPT_odd_9_15 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨15, by omega⟩ - uNum ⟨9, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨15, by omega⟩ = vecAt 9 15 uVec145 := rfl
  rw [h1]; exact hPPT_odd_9_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_14_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨14, by omega⟩ + vecAt 10 14 uVec157 J) = true := by decide
lemma hPPT_even_10_14 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨14, by omega⟩ + uNum ⟨10, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨14, by omega⟩ = vecAt 10 14 uVec157 := rfl
  rw [h1]; exact hPPT_even_10_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_14_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨14, by omega⟩ - vecAt 10 14 uVec157 J) = true := by decide
lemma hPPT_odd_10_14 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨14, by omega⟩ - uNum ⟨10, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨14, by omega⟩ = vecAt 10 14 uVec157 := rfl
  rw [h1]; exact hPPT_odd_10_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_13_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨13, by omega⟩ + vecAt 11 13 uVec169 J) = true := by decide
lemma hPPT_even_11_13 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨13, by omega⟩ + uNum ⟨11, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨13, by omega⟩ = vecAt 11 13 uVec169 := rfl
  rw [h1]; exact hPPT_even_11_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_13_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨13, by omega⟩ - vecAt 11 13 uVec169 J) = true := by decide
lemma hPPT_odd_11_13 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨13, by omega⟩ - uNum ⟨11, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨13, by omega⟩ = vecAt 11 13 uVec169 := rfl
  rw [h1]; exact hPPT_odd_11_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_14_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨14, by omega⟩ + vecAt 12 14 uVec181 J) = true := by decide
lemma hPPT_even_12_14 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨14, by omega⟩ + uNum ⟨12, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨14, by omega⟩ = vecAt 12 14 uVec181 := rfl
  rw [h1]; exact hPPT_even_12_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_14_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨14, by omega⟩ - vecAt 12 14 uVec181 J) = true := by decide
lemma hPPT_odd_12_14 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨14, by omega⟩ - uNum ⟨12, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨14, by omega⟩ = vecAt 12 14 uVec181 := rfl
  rw [h1]; exact hPPT_odd_12_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_15_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨15, by omega⟩ + vecAt 13 15 uVec193 J) = true := by decide
lemma hPPT_even_13_15 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨15, by omega⟩ + uNum ⟨13, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨15, by omega⟩ = vecAt 13 15 uVec193 := rfl
  rw [h1]; exact hPPT_even_13_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_15_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨15, by omega⟩ - vecAt 13 15 uVec193 J) = true := by decide
lemma hPPT_odd_13_15 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨15, by omega⟩ - uNum ⟨13, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨15, by omega⟩ = vecAt 13 15 uVec193 := rfl
  rw [h1]; exact hPPT_odd_13_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_18_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨18, by omega⟩ + vecAt 14 18 uVec205 J) = true := by decide
lemma hPPT_even_14_18 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨18, by omega⟩ + uNum ⟨14, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨18, by omega⟩ = vecAt 14 18 uVec205 := rfl
  rw [h1]; exact hPPT_even_14_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_18_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨18, by omega⟩ - vecAt 14 18 uVec205 J) = true := by decide
lemma hPPT_odd_14_18 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨18, by omega⟩ - uNum ⟨14, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨18, by omega⟩ = vecAt 14 18 uVec205 := rfl
  rw [h1]; exact hPPT_odd_14_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_21_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨21, by omega⟩ + vecAt 15 21 uVec217 J) = true := by decide
lemma hPPT_even_15_21 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨21, by omega⟩ + uNum ⟨15, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨21, by omega⟩ = vecAt 15 21 uVec217 := rfl
  rw [h1]; exact hPPT_even_15_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_21_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨21, by omega⟩ - vecAt 15 21 uVec217 J) = true := by decide
lemma hPPT_odd_15_21 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨21, by omega⟩ - uNum ⟨15, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨21, by omega⟩ = vecAt 15 21 uVec217 := rfl
  rw [h1]; exact hPPT_odd_15_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_26_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨26, by omega⟩ + vecAt 16 26 uVec229 J) = true := by decide
lemma hPPT_even_16_26 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨26, by omega⟩ + uNum ⟨16, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨26, by omega⟩ = vecAt 16 26 uVec229 := rfl
  rw [h1]; exact hPPT_even_16_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_26_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨26, by omega⟩ - vecAt 16 26 uVec229 J) = true := by decide
lemma hPPT_odd_16_26 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨26, by omega⟩ - uNum ⟨16, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨26, by omega⟩ = vecAt 16 26 uVec229 := rfl
  rw [h1]; exact hPPT_odd_16_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_31_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨31, by omega⟩ + vecAt 17 31 uVec241 J) = true := by decide
lemma hPPT_even_17_31 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨31, by omega⟩ + uNum ⟨17, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨31, by omega⟩ = vecAt 17 31 uVec241 := rfl
  rw [h1]; exact hPPT_even_17_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_31_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨31, by omega⟩ - vecAt 17 31 uVec241 J) = true := by decide
lemma hPPT_odd_17_31 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨31, by omega⟩ - uNum ⟨17, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨31, by omega⟩ = vecAt 17 31 uVec241 := rfl
  rw [h1]; exact hPPT_odd_17_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_21_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨21, by omega⟩ + vecAt 19 21 uVec253 J) = true := by decide
lemma hPPT_even_19_21 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨21, by omega⟩ + uNum ⟨19, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨21, by omega⟩ = vecAt 19 21 uVec253 := rfl
  rw [h1]; exact hPPT_even_19_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_21_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨21, by omega⟩ - vecAt 19 21 uVec253 J) = true := by decide
lemma hPPT_odd_19_21 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨21, by omega⟩ - uNum ⟨19, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨21, by omega⟩ = vecAt 19 21 uVec253 := rfl
  rw [h1]; exact hPPT_odd_19_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_20_30_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨30, by omega⟩ + vecAt 20 30 uVec265 J) = true := by decide
lemma hPPT_even_20_30 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨30, by omega⟩ + uNum ⟨20, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨30, by omega⟩ = vecAt 20 30 uVec265 := rfl
  rw [h1]; exact hPPT_even_20_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_20_30_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨30, by omega⟩ - vecAt 20 30 uVec265 J) = true := by decide
lemma hPPT_odd_20_30 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨30, by omega⟩ - uNum ⟨20, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨30, by omega⟩ = vecAt 20 30 uVec265 := rfl
  rw [h1]; exact hPPT_odd_20_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_22_26_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨26, by omega⟩ + vecAt 22 26 uVec277 J) = true := by decide
lemma hPPT_even_22_26 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨26, by omega⟩ + uNum ⟨22, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨26, by omega⟩ = vecAt 22 26 uVec277 := rfl
  rw [h1]; exact hPPT_even_22_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_22_26_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨26, by omega⟩ - vecAt 22 26 uVec277 J) = true := by decide
lemma hPPT_odd_22_26 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨26, by omega⟩ - uNum ⟨22, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨26, by omega⟩ = vecAt 22 26 uVec277 := rfl
  rw [h1]; exact hPPT_odd_22_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_24_26_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨26, by omega⟩ + vecAt 24 26 uVec289 J) = true := by decide
lemma hPPT_even_24_26 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨26, by omega⟩ + uNum ⟨24, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨26, by omega⟩ = vecAt 24 26 uVec289 := rfl
  rw [h1]; exact hPPT_even_24_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_24_26_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨26, by omega⟩ - vecAt 24 26 uVec289 J) = true := by decide
lemma hPPT_odd_24_26 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨26, by omega⟩ - uNum ⟨24, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨26, by omega⟩ = vecAt 24 26 uVec289 := rfl
  rw [h1]; exact hPPT_odd_24_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_26_30_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨30, by omega⟩ + vecAt 26 30 uVec301 J) = true := by decide
lemma hPPT_even_26_30 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨30, by omega⟩ + uNum ⟨26, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨30, by omega⟩ = vecAt 26 30 uVec301 := rfl
  rw [h1]; exact hPPT_even_26_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_26_30_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨30, by omega⟩ - vecAt 26 30 uVec301 J) = true := by decide
lemma hPPT_odd_26_30 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨30, by omega⟩ - uNum ⟨26, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨30, by omega⟩ = vecAt 26 30 uVec301 := rfl
  rw [h1]; exact hPPT_odd_26_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_29_31_raw : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨31, by omega⟩ + vecAt 29 31 uVec313 J) = true := by decide
lemma hPPT_even_29_31 : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨31, by omega⟩ + uNum ⟨29, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨29, by omega⟩ ⟨31, by omega⟩ = vecAt 29 31 uVec313 := rfl
  rw [h1]; exact hPPT_even_29_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_29_31_raw : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨31, by omega⟩ - vecAt 29 31 uVec313 J) = true := by decide
lemma hPPT_odd_29_31 : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨31, by omega⟩ - uNum ⟨29, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨29, by omega⟩ ⟨31, by omega⟩ = vecAt 29 31 uVec313 := rfl
  rw [h1]; exact hPPT_odd_29_31_raw

end PIQEC.Lower.N34
